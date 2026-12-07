import PNP.PV1ToExtendedFregeVectorAlgebra

/-!
# Uniform Propositional Congruence, Renaming, and Substitution for `PV₁` Circuits

Builds the uniform polynomial-size `EF0` circuit congruence, variable-renaming, and simultaneous
term-substitution theorems on top of `PNP.PV1ToExtendedFregeVectorAlgebra`:

1. **`ef_func_congr`:** For every pure Cobham function `f : PV1Func false k` (including arbitrary
   nested composition `.comp` and bounded recursion on notation `.lrn`) instantiated at two
   possibly distinct bit-widths `w₁` and `w₂`, equivalent input bit-vectors yield `EF0`-provably
   equivalent output bit-vectors within explicit polynomial bound `(funcCongrPoly f)`.
2. **`ef_term_subst`, `ef_term_rename`, `ef_term_congr`:** Lifts `ef_func_congr` to arbitrary
   `PV1Term false ctx` terms under simultaneous substitutions, variable renamings, and width changes.
3. **`ef_qf_subst`, `ef_qf_rename`, `ef_qf_congr`:** Lifts term substitution, renaming, and
   congruence structurally across all eight connectives of `PV1QFFormula false ctx` (`qfCircuit`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.PV1ToExtendedFregeCongruence

open PNP.PV1BoundedArithmetic
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open PNP.PV1ToExtendedFregeCore
open PNP.PV1ToExtendedFregeAxioms
open PNP.PV1ToExtendedFregeVectorAlgebra

/-! ## Section 1: Function-Level Circuit Congruence (`ef_func_congr`) -/

private def pId : PolyBound := PolyBound.id
private def pId2 : PolyBound := pId.mul pId
private def pId3 : PolyBound := pId2.mul pId
private def pId5 : PolyBound := pId3.mul pId2
private def pId6 : PolyBound := pId3.mul pId3

private def lrnBodyPoly (S_base K_base S_st0 K_st0 S_st1 K_st1 S_bnd K_bnd
    P_base P_bnd P_st0 P_st1 : PolyBound) : PolyBound × PolyBound :=
  let P_out := P_base.max P_bnd
  let P_st := pId.max P_out
  let P_box := (((P_st.add (P_st0.comp P_st)).add (P_st1.comp P_st)).add P_bnd).add P_out
  let S_stIn := P_st
  let K_stIn := pScale (25 * coreC + 40) (P_st.mul P_st)
  let S0 := (S_st0.comp P_st).mul S_stIn
  let K0 := ((S_st0.comp P_st).mul K_stIn).add
    ((K_st0.comp P_st).add (pScale (12 * coreC + 15) P_box))
  let S1 := (S_st1.comp P_st).mul S_stIn
  let K1 := ((S_st1.comp P_st).mul K_stIn).add
    ((K_st1.comp P_st).add (pScale (12 * coreC + 15) P_box))
  let S_bd := S_bnd.mul pId
  let K_bd := (S_bnd.mul (pScale (12 * coreC + 15) pId2)).add
    (K_bnd.add (pScale (12 * coreC + 15) P_box))
  let S_bs := P_out.mul S_base
  let K_bs := (P_out.mul K_base).add (pScale (20 * coreC + 20) (P_out.mul P_out))
  let S_step := pScale 650 ((P_box.mul P_box).mul (((pId.add S_bd).add (S0.add S1)).add S_bs))
  let K_step := pScale 650 ((P_box.mul P_box).mul
    (((K0.add K1).add (K_bd.add K_bs)).add (pScale (1400 * coreC + 400) P_box)))
  let S_tot := (pId.mul S_step).add ((P_out.mul pId).add (P_out.mul S_base))
  let K_body := ((pId.mul K_step).add (P_out.mul K_base)).add
    (pScale (400 * coreC + 120) ((P_box.mul P_box).mul pId))
  (S_tot, K_body)

private def lrnTotalPoly (S_base K_base S_st0 K_st0 S_st1 K_st1 S_bnd K_bnd
    P_base P_bnd P_st0 P_st1 : PolyBound) : PolyBound × PolyBound :=
  let P_out := P_base.max P_bnd
  let B := lrnBodyPoly S_base K_base S_st0 K_st0 S_st1 K_st1 S_bnd K_bnd P_base P_bnd P_st0 P_st1
  let K_tot := B.2.add
    ((B.1.mul (pScale (28 * coreC + 5) pId)).add (pScale (28 * coreC + 5) P_out))
  (B.1, K_tot)

/--
Computes the `(slope, base)` pair of polynomials bounding the `EF0` congruence cost for any
pure `PV₁` function symbol across two possibly distinct bit-widths `w₁, w₂`.
-/
def funcCongrPoly {k : ℕ} : PV1Func false k → PolyBound × PolyBound
  | .zero _ => (PolyBound.const 0, pScale (10 * coreC) pId)
  | .proj _ | .s0 | .s1 | .half => (pId, pScale (15 * coreC + 10) pId2)
  | .cond => (pScale 10 pId2, pScale (1300 * coreC + 200) pId3)
  | .smash => (pScale 16 pId5, pScale (4500 * coreC + 900) pId6)
  | .eqB | .leB => (pScale 50 pId, pScale (3500 * coreC + 800) pId2)
  | .comp gF hsF =>
      let pMid := maxPolyFin fun j => lenPoly (hsF j)
      let pOut := lenPoly (gF.comp hsF)
      let gPair := funcCongrPoly gF
      let Shs := maxPolyFin fun j => (funcCongrPoly (hsF j)).1
      let Khs := maxPolyFin fun j => (funcCongrPoly (hsF j)).2
      let S_comp := (pOut.mul (gPair.1.comp pMid)).mul (pMid.mul Shs)
      let K_comp := ((pOut.mul (gPair.1.comp pMid)).mul
          ((pMid.mul Khs).add (pScale (12 * coreC + 8) (pMid.mul pMid)))).add
        ((pOut.mul (gPair.2.comp pMid)).add (pScale (12 * coreC + 10) (pOut.mul pOut)))
      (S_comp, K_comp)
  | .lrn base step0 step1 bound =>
      let bP := funcCongrPoly base
      let s0P := funcCongrPoly step0
      let s1P := funcCongrPoly step1
      let bdP := funcCongrPoly bound
      lrnTotalPoly bP.1 bP.2 s0P.1 s0P.2 s1P.1 s1P.2 bdP.1 bdP.2
        (lenPoly base) (lenPoly bound) (lenPoly step0) (lenPoly step1)
  | .oracleF hb => False.elim (Bool.false_ne_true hb)
  | .oracleG hb => False.elim (Bool.false_ne_true hb)

/--
Slope polynomial coefficient of the `B_in` input-equivalence bound in `ef_func_congr`.
-/
def funcCongrSlope {k : ℕ} (f : PV1Func false k) : PolyBound := (funcCongrPoly f).1

/--
Additive base polynomial term of `ef_func_congr`.
-/
def funcCongrBase {k : ℕ} (f : PV1Func false k) : PolyBound := (funcCongrPoly f).2

private def efFuncCongr_succBit {M n₁ n₂ w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    (bit0 : FregeFormula M)
    {out₁ : Fin n₁ → FregeFormula M} {out₂ : Fin n₂ → FregeFormula M}
    {x₁ : Fin w₁ → FregeFormula M} {x₂ : Fin w₂ → FregeFormula M} {B_in : ℕ}
    (hx : EF0 hyps (vecEqFormula x₁ x₂) B_in)
    (hn₁ : n₁ = w₁ + 1) (hn₂ : n₂ = w₂ + 1)
    (h0₁ : out₁ ⟨0, by omega⟩ = bit0)
    (hS₁ : ∀ r : Fin w₁, out₁ ⟨r.val + 1, by omega⟩ = vecPadF x₁ r.val)
    (h0₂ : out₂ ⟨0, by omega⟩ = bit0)
    (hS₂ : ∀ r : Fin w₂, out₂ ⟨r.val + 1, by omega⟩ = vecPadF x₂ r.val) :
    EF0 hyps (vecEqFormula out₁ out₂)
      (pId.eval (max w₁ w₂) * B_in + (pScale (15 * coreC + 10) pId2).eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  let hbit : ∀ j : ℕ, j < max n₁ n₂ →
      EF0 hyps (fregeIff (vecPadF out₁ j) (vecPadF out₂ j))
        (B_in + W * (5 * coreC) + coreC + 5) := fun j _ =>
    match j with
    | 0 =>
        let eq1 := vecPadF_eq_of_s0 bit0 out₁ x₁ hn₁ h0₁ hS₁ 0
        let eq2 := vecPadF_eq_of_s0 bit0 out₂ x₂ hn₂ h0₂ hS₂ 0
        EF0.le (by omega) (EF0.retype (fregeIff (vecPadF out₁ 0) (vecPadF out₂ 0))
          (EF0.iffRefl hyps bit0) (by rw [eq1, eq2]))
    | j' + 1 =>
        let eq1 := vecPadF_eq_of_s0 bit0 out₁ x₁ hn₁ h0₁ hS₁ (j' + 1)
        let eq2 := vecPadF_eq_of_s0 bit0 out₂ x₂ hn₂ h0₂ hS₂ (j' + 1)
        EF0.retype (fregeIff (vecPadF out₁ (j' + 1)) (vecPadF out₂ (j' + 1)))
          (EF0.vecEqFormula_to_padEq hx j') (by rw [eq1, eq2])
  let d := EF0.vecEqFormula_of_padEq hbit
  EF0.le (by
    have hmax : max n₁ n₂ = W + 1 := by
      dsimp only [W]
      omega
    have hp1 : pId.eval W = W + 1 := PolyBound.eval_id W
    have hp2 : (pScale (15 * coreC + 10) pId2).eval W = (15 * coreC + 11) * ((W + 1) * (W + 1)) := by
      dsimp only [pScale, pId2, pId]
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul, PolyBound.eval_id]
    rw [hmax, hp1, hp2]
    have hc := coreC_ge
    generalize coreC = C at hc ⊢
    have hW1 : (W + 1) * (W * (5 * C) + 5 * C + 5) + C ≤
        (15 * C + 11) * ((W + 1) * (W + 1)) := by
      have h1 : W * (5 * C) + 5 * C + 5 ≤ (W + 1) * (6 * C + 5) := by
        rw [Nat.succ_mul W (6 * C + 5)]
        have hm := Nat.mul_le_mul_left W (show 5 * C ≤ 6 * C + 5 by omega)
        omega
      have h2 := Nat.mul_le_mul_left (W + 1) h1
      have h3 : (W + 1) * ((W + 1) * (6 * C + 5)) = (6 * C + 5) * ((W + 1) * (W + 1)) := by
        rw [Nat.mul_comm (6 * C + 5), Nat.mul_assoc]
      have h4 : (6 * C + 5) * ((W + 1) * (W + 1)) + C ≤
          (15 * C + 11) * ((W + 1) * (W + 1)) := by
        have hpos : 1 ≤ (W + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
        have ha := Nat.mul_le_mul_right ((W + 1) * (W + 1)) (show 6 * C + 5 ≤ 14 * C + 10 by omega)
        have hmul2 : C ≤ C * ((W + 1) * (W + 1)) := Nat.le_mul_of_pos_right C hpos
        have hsum := Nat.add_le_add ha hmul2
        rw [← Nat.add_mul] at hsum
        exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega))
      omega
    have heq : (W + 1) * (B_in + W * (5 * C) + C + 5 + 4 * C) + C =
        (W + 1) * B_in + ((W + 1) * (W * (5 * C) + 5 * C + 5) + C) := by
      have hin : B_in + W * (5 * C) + C + 5 + 4 * C = B_in + (W * (5 * C) + 5 * C + 5) := by omega
      rw [hin, Nat.mul_add, Nat.add_assoc]
    omega) d

private theorem lrn_stage_c1 (a c : ℕ) :
    4 * (a + 95 * c + 15) + 200 * c + (40 * c + 40) = 4 * a + 620 * c + 100 := by omega

private theorem lrn_stage_c2 (a c : ℕ) :
    12 * (6 * a + 870 * c + 150) + 2400 * c + (20 * c + 20) ≤ 72 * a + 13000 * c + 2000 := by omega

private theorem lrn_stage_c3 (a c : ℕ) :
    (110 * a + 16000 * c + 3200) + c ≤ 120 * (a + 1100 * c + 250) := by omega

private theorem lrn_stage_c4 (a c : ℕ) :
    (4 * a + 620 * c + 100) + (72 * a + 13000 * c + 2000) + (5 * a + 700 * c + 200) ≤
      110 * a + 16000 * c + 3200 := by omega

private theorem add_assoc7 (a b c d e f g h : ℕ) :
    a + b + c + d + e + f + g + h = a + (b + c + d + e + f + g + h) := by omega

private theorem add_rearr5 (X K1 K2 Y K3 : ℕ) :
    (X + (K1 + K2)) + (Y + K3) = (Y + X) + (K3 + K1 + K2) := by omega

private theorem lrn_stage_congr_arith
    {Pbox WrawMax WbndMax Wmax Wout₂ Mle B_pref B_st0 B_st1 B_bnd B_s0 : ℕ}
    (h1 : WrawMax ≤ Pbox) (h2 : WbndMax ≤ Pbox) (h3 : Wmax ≤ Pbox) (h4 : Wout₂ ≤ Pbox)
    (hM : Mle ≤ 2 * Pbox) (hP : 1 ≤ Pbox) :
    (let B_lsb := B_pref + coreC
     let B_raw := 2 * B_lsb + B_st1 + B_st0 + 190 * coreC + 30
     let B_le := 2 * (WrawMax + WbndMax + 1) * (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
       (Mle + 1) * (400 * coreC) + 10 * coreC + 10
     let B_nz := (Wmax + 1) * (B_pref + 95 * coreC + 15) +
       (Wmax + 1) * (50 * coreC) + 10 * coreC + 10
     let B_bit := 2 * B_nz + 2 * B_le + (Mle + 1) * (B_bnd + 25 * coreC + 10) +
       B_raw + B_bnd + B_s0 + 350 * coreC + 80
     Wout₂ * (B_bit + 4 * coreC) + coreC) ≤
    120 * (Pbox * Pbox) * (B_pref + B_st0 + B_st1 + B_bnd + B_s0 + 1100 * coreC + 250) := by
  dsimp only
  have hc := coreC_ge
  generalize coreC = C at hc ⊢
  set S := B_pref + B_st0 + B_st1 + B_bnd + B_s0
  have hP_nz : 2 * ((Wmax + 1) * (B_pref + 95 * C + 15) + (Wmax + 1) * (50 * C) + 10 * C + 10) ≤
      Pbox * (4 * S + 620 * C + 100) := by
    have hWmax1 : Wmax + 1 ≤ 2 * Pbox := by omega
    have hnz1 : (Wmax + 1) * (B_pref + 95 * C + 15) ≤ 2 * Pbox * (S + 95 * C + 15) :=
      Nat.mul_le_mul hWmax1 (by omega)
    have hnz2 : (Wmax + 1) * (50 * C) ≤ 2 * Pbox * (50 * C) := Nat.mul_le_mul_right _ hWmax1
    have hnz3 : 10 * C + 10 ≤ Pbox * (20 * C + 20) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (20 * C + 20) hP)
    have hsum := Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add hnz1 hnz2) hnz3)
    have hre : (Wmax + 1) * (B_pref + 95 * C + 15) + (Wmax + 1) * (50 * C) + 10 * C + 10 =
        ((Wmax + 1) * (B_pref + 95 * C + 15) + (Wmax + 1) * (50 * C)) + (10 * C + 10) :=
      Nat.add_assoc _ (10 * C) 10
    have ha : 2 * ((2 * Pbox * (S + 95 * C + 15) + 2 * Pbox * (50 * C)) + Pbox * (20 * C + 20)) =
        Pbox * (4 * S + 620 * C + 100) := by
      rw [Nat.mul_add 2 _ (Pbox * (20 * C + 20)), Nat.mul_add 2 (2 * Pbox * (S + 95 * C + 15))]
      have e1 : 2 * (2 * Pbox * (S + 95 * C + 15)) = Pbox * (4 * (S + 95 * C + 15)) := by
        rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2 2 Pbox, Nat.mul_comm (2 * 2) Pbox, Nat.mul_assoc Pbox]
      have e2 : 2 * (2 * Pbox * (50 * C)) = Pbox * (200 * C) := by
        rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2 2 Pbox, Nat.mul_comm (2 * 2) Pbox, Nat.mul_assoc Pbox,
          ← Nat.mul_assoc (2 * 2) 50 C]
      have e3 : 2 * (Pbox * (20 * C + 20)) = Pbox * (40 * C + 40) := by
        rw [Nat.mul_left_comm 2 Pbox]
        exact congrArg (Pbox * ·) (by clear h1 h2 h3 h4 hM hP hWmax1 hnz1 hnz2 hnz3 hsum hre; omega)
      rw [e1, e2, e3, ← Nat.mul_add Pbox, ← Nat.mul_add Pbox]
      exact congrArg (Pbox * ·) (lrn_stage_c1 S C)
    rw [hre]; exact Nat.le_trans hsum (Nat.le_of_eq ha)
  have hP_le : 2 * (2 * (WrawMax + WbndMax + 1) *
      (3 * (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + 3 * B_bnd + 280 * C + 60) +
      (Mle + 1) * (400 * C) + 10 * C + 10) ≤
      Pbox * (72 * S + 13000 * C + 2000) := by
    have hle1 : 2 * (WrawMax + WbndMax + 1) *
        (3 * (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + 3 * B_bnd + 280 * C + 60) ≤
        6 * Pbox * (6 * S + 870 * C + 150) :=
      Nat.mul_le_mul (by omega) (by dsimp only [S]; omega)
    have hle2 : (Mle + 1) * (400 * C) ≤ 3 * Pbox * (400 * C) :=
      Nat.mul_le_mul_right _ (by omega)
    have hle3 : 10 * C + 10 ≤ Pbox * (10 * C + 10) := Nat.le_mul_of_pos_left _ hP
    have hsum := Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add hle1 hle2) hle3)
    have hre : 2 * (WrawMax + WbndMax + 1) *
        (3 * (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + 3 * B_bnd + 280 * C + 60) +
        (Mle + 1) * (400 * C) + 10 * C + 10 =
        (2 * (WrawMax + WbndMax + 1) *
          (3 * (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + 3 * B_bnd + 280 * C + 60) +
          (Mle + 1) * (400 * C)) + (10 * C + 10) := Nat.add_assoc _ (10 * C) 10
    have ha : 2 * ((6 * Pbox * (6 * S + 870 * C + 150) + 3 * Pbox * (400 * C)) + Pbox * (10 * C + 10)) ≤
        Pbox * (72 * S + 13000 * C + 2000) := by
      rw [Nat.mul_add 2 _ (Pbox * (10 * C + 10)), Nat.mul_add 2 (6 * Pbox * (6 * S + 870 * C + 150))]
      have e1 : 2 * (6 * Pbox * (6 * S + 870 * C + 150)) = Pbox * (12 * (6 * S + 870 * C + 150)) := by
        rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2 6 Pbox, Nat.mul_comm (2 * 6) Pbox, Nat.mul_assoc Pbox]
      have e2 : 2 * (3 * Pbox * (400 * C)) = Pbox * (2400 * C) := by
        rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2 3 Pbox, Nat.mul_comm (2 * 3) Pbox, Nat.mul_assoc Pbox,
          ← Nat.mul_assoc (2 * 3) 400 C]
      have e3 : 2 * (Pbox * (10 * C + 10)) = Pbox * (20 * C + 20) := by
        rw [Nat.mul_left_comm 2 Pbox]
        exact congrArg (Pbox * ·) (by clear h1 h2 h3 h4 hM hP hP_nz hle1 hle2 hle3 hsum hre; omega)
      rw [e1, e2, e3, ← Nat.mul_add Pbox, ← Nat.mul_add Pbox]
      exact Nat.mul_le_mul_left Pbox (lrn_stage_c2 S C)
    rw [hre]; exact Nat.le_trans hsum ha
  have hP_tail : (Mle + 1) * (B_bnd + 25 * C + 10) +
      (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + B_bnd + B_s0 + 350 * C + 80 + 4 * C ≤
      Pbox * (5 * S + 700 * C + 200) := by
    have hMbnd : (Mle + 1) * (B_bnd + 25 * C + 10) ≤ 3 * Pbox * (S + 25 * C + 10) :=
      Nat.mul_le_mul (by omega) (by dsimp only [S]; omega)
    have ha : (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + B_bnd + B_s0 + 350 * C + 80 + 4 * C ≤
        Pbox * (2 * S + 600 * C + 150) :=
      Nat.le_trans (by dsimp only [S]; omega) (Nat.le_mul_of_pos_left _ hP)
    have hre : (Mle + 1) * (B_bnd + 25 * C + 10) +
        (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + B_bnd + B_s0 + 350 * C + 80 + 4 * C =
        (Mle + 1) * (B_bnd + 25 * C + 10) +
        ((2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + B_bnd + B_s0 + 350 * C + 80 + 4 * C) := by
      have : ∀ a b c d e f g : ℕ,
          a + b + c + d + e + f + g = a + (b + c + d + e + f + g) :=
        fun _ _ _ _ _ _ _ => by omega
      exact this _ _ _ _ _ _ _
    have heq : 3 * Pbox * (S + 25 * C + 10) + Pbox * (2 * S + 600 * C + 150) =
        Pbox * (3 * (S + 25 * C + 10) + (2 * S + 600 * C + 150)) := by
      rw [Nat.mul_comm 3 Pbox, Nat.mul_assoc Pbox 3, ← Nat.mul_add Pbox]
    rw [hre]
    exact Nat.le_trans (Nat.add_le_add hMbnd ha)
      (Nat.le_trans (Nat.le_of_eq heq) (Nat.mul_le_mul_left Pbox
        (by clear h1 h2 h3 h4 hM hP hP_nz hP_le hMbnd ha hre heq; omega)))
  have hsumBit :
      2 * ((Wmax + 1) * (B_pref + 95 * C + 15) + (Wmax + 1) * (50 * C) + 10 * C + 10) +
        2 * (2 * (WrawMax + WbndMax + 1) *
          (3 * (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + 3 * B_bnd + 280 * C + 60) +
          (Mle + 1) * (400 * C) + 10 * C + 10) +
        (Mle + 1) * (B_bnd + 25 * C + 10) +
        (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + B_bnd + B_s0 + 350 * C + 80 + 4 * C ≤
      Pbox * (110 * S + 16000 * C + 3200) := by
    have hre : 2 * ((Wmax + 1) * (B_pref + 95 * C + 15) + (Wmax + 1) * (50 * C) + 10 * C + 10) +
        2 * (2 * (WrawMax + WbndMax + 1) *
          (3 * (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + 3 * B_bnd + 280 * C + 60) +
          (Mle + 1) * (400 * C) + 10 * C + 10) +
        (Mle + 1) * (B_bnd + 25 * C + 10) +
        (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + B_bnd + B_s0 + 350 * C + 80 + 4 * C =
      (2 * ((Wmax + 1) * (B_pref + 95 * C + 15) + (Wmax + 1) * (50 * C) + 10 * C + 10) +
        2 * (2 * (WrawMax + WbndMax + 1) *
          (3 * (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + 3 * B_bnd + 280 * C + 60) +
          (Mle + 1) * (400 * C) + 10 * C + 10)) +
      ((Mle + 1) * (B_bnd + 25 * C + 10) +
        (2 * (B_pref + C) + B_st1 + B_st0 + 190 * C + 30) + B_bnd + B_s0 + 350 * C + 80 + 4 * C) :=
      add_assoc7 _ _ _ _ _ _ _ _
    have hsumAll := Nat.add_le_add (Nat.add_le_add hP_nz hP_le) hP_tail
    rw [← Nat.mul_add Pbox, ← Nat.mul_add Pbox] at hsumAll
    rw [hre]
    exact Nat.le_trans hsumAll (Nat.mul_le_mul_left Pbox (lrn_stage_c4 S C))
  have houter := Nat.mul_le_mul h4 hsumBit
  have hmul : Pbox * (Pbox * (110 * S + 16000 * C + 3200)) =
      (Pbox * Pbox) * (110 * S + 16000 * C + 3200) := (Nat.mul_assoc Pbox Pbox _).symm
  have hcore : C ≤ (Pbox * Pbox) * C := Nat.le_mul_of_pos_left C (Nat.mul_pos hP hP)
  have htot := Nat.add_le_add (Nat.le_trans houter (Nat.le_of_eq hmul)) hcore
  rw [← Nat.mul_add (Pbox * Pbox)] at htot
  have hfin := Nat.le_trans htot (Nat.mul_le_mul_left (Pbox * Pbox) (lrn_stage_c3 S C))
  have heq : (Pbox * Pbox) * (120 * (S + 1100 * C + 250)) =
      120 * (Pbox * Pbox) * (S + 1100 * C + 250) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (Pbox * Pbox) 120]
  exact Nat.le_trans hfin (Nat.le_of_eq heq)

private theorem lrn_body_arith
    {S_base K_base S_st0 K_st0 S_st1 K_st1 S_bnd K_bnd P_base P_bnd P_st0 P_st1 : PolyBound}
    {w₁ w₂ B_in : ℕ} (hw12 : w₁ ≤ w₂) :
    (let P_out := P_base.max P_bnd
     let P_st := pId.max P_out
     let P_box := (((P_st.add (P_st0.comp P_st)).add (P_st1.comp P_st)).add P_bnd).add P_out
     let Wout₂ := P_out.eval w₂
     let Pbox := P_box.eval w₂
     let B_base_out := S_base.eval w₂ * B_in + K_base.eval w₂
     let B_start := Wout₂ * (B_base_out + Wout₂ * (5 * coreC) +
       (w₂ + 1) * (B_in + w₂ * (5 * coreC) + 125 * coreC + 30) + 95 * coreC + 25) + coreC
     let S_stIn := P_st.eval w₂
     let K_stIn := (pScale (25 * coreC + 40) (P_st.mul P_st)).eval w₂
     let S0 := (S_st0.comp P_st).eval w₂ * S_stIn
     let K0 := (S_st0.comp P_st).eval w₂ * K_stIn + (K_st0.comp P_st).eval w₂ +
       (pScale (12 * coreC + 15) P_box).eval w₂
     let S1 := (S_st1.comp P_st).eval w₂ * S_stIn
     let K1 := (S_st1.comp P_st).eval w₂ * K_stIn + (K_st1.comp P_st).eval w₂ +
       (pScale (12 * coreC + 15) P_box).eval w₂
     let S_bndv := S_bnd.eval w₂
     let K_bndv := K_bnd.eval w₂ + (pScale (12 * coreC + 15) P_box).eval w₂
     let S_bd := S_bndv * (w₂ + 1)
     let K_bd := S_bndv * ((12 * coreC + 16) * ((w₂ + 1) * (w₂ + 1))) + K_bndv
     let S_bs := Wout₂ * S_base.eval w₂
     let K_bs := Wout₂ * K_base.eval w₂ + (20 * coreC + 21) * (Wout₂ * Wout₂)
     let B_step_raw := 120 * (Pbox * Pbox) *
       ((B_in + w₂ * (5 * coreC) + coreC + 5) +
         (S0 * B_in + K0) + (S1 * B_in + K1) + (S_bd * B_in + K_bd) + (S_bs * B_in + K_bs) +
         1100 * coreC + 250)
     let p := lrnBodyPoly S_base K_base S_st0 K_st0 S_st1 K_st1 S_bnd K_bnd P_base P_bnd P_st0 P_st1
     B_start + w₁ * (5 * B_step_raw + 1) ≤ p.1.eval w₂ * B_in + p.2.eval w₂) := by
  dsimp only [lrnBodyPoly]
  have hc := coreC_ge
  generalize coreC = C at hc ⊢
  set P_out := P_base.max P_bnd
  set P_st := pId.max P_out
  set P_box := (((P_st.add (P_st0.comp P_st)).add (P_st1.comp P_st)).add P_bnd).add P_out
  set K_stIn := pScale (25 * C + 40) (P_st.mul P_st)
  set S0_p := (S_st0.comp P_st).mul P_st
  set K0_p := ((S_st0.comp P_st).mul K_stIn).add ((K_st0.comp P_st).add (pScale (12 * C + 15) P_box))
  set S1_p := (S_st1.comp P_st).mul P_st
  set K1_p := ((S_st1.comp P_st).mul K_stIn).add ((K_st1.comp P_st).add (pScale (12 * C + 15) P_box))
  set S_bd_p := S_bnd.mul pId
  set K_bd_p := (S_bnd.mul (pScale (12 * C + 15) pId2)).add (K_bnd.add (pScale (12 * C + 15) P_box))
  set S_bs_p := P_out.mul S_base
  set K_bs_p := (P_out.mul K_base).add (pScale (20 * C + 20) (P_out.mul P_out))
  set S_step := pScale 650 ((P_box.mul P_box).mul (((pId.add S_bd_p).add (S0_p.add S1_p)).add S_bs_p))
  set K_step := pScale 650 ((P_box.mul P_box).mul
    (((K0_p.add K1_p).add (K_bd_p.add K_bs_p)).add (pScale (1400 * C + 400) P_box)))
  set S_tot := (pId.mul S_step).add ((P_out.mul pId).add (P_out.mul S_base))
  set K_body := ((pId.mul K_step).add (P_out.mul K_base)).add
    (pScale (400 * C + 120) ((P_box.mul P_box).mul pId))
  have hPbox : 1 ≤ P_box.eval w₂ := P_box.eval_pos w₂
  have hOut_le : P_out.eval w₂ ≤ P_box.eval w₂ := PolyBound.le_eval_add_right _ _ w₂
  have hWst_le : P_st.eval w₂ ≤ P_box.eval w₂ :=
    Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂) (Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂)
      (Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂) (PolyBound.le_eval_add_left _ _ w₂)))
  have hW_le : w₂ ≤ P_box.eval w₂ := by
    have h1 := PolyBound.le_eval_max_left PolyBound.id P_out w₂
    rw [PolyBound.eval_id] at h1
    exact Nat.le_trans (Nat.le_succ w₂) (Nat.le_trans h1 hWst_le)
  have hK0 : (S_st0.comp P_st).eval w₂ * K_stIn.eval w₂ +
      (K_st0.comp P_st).eval w₂ + (pScale (12 * C + 15) P_box).eval w₂ ≤ K0_p.eval w₂ := by
    have h1 := PolyBound.le_eval_add (K_st0.comp P_st) (pScale (12 * C + 15) P_box) w₂
    have h2 : (S_st0.comp P_st).eval w₂ * K_stIn.eval w₂ +
        ((K_st0.comp P_st).add (pScale (12 * C + 15) P_box)).eval w₂ ≤ K0_p.eval w₂ := by
      simpa only [K0_p, PolyBound.eval_mul] using
        PolyBound.le_eval_add ((S_st0.comp P_st).mul K_stIn)
          ((K_st0.comp P_st).add (pScale (12 * C + 15) P_box)) w₂
    omega
  have hK1 : (S_st1.comp P_st).eval w₂ * K_stIn.eval w₂ +
      (K_st1.comp P_st).eval w₂ + (pScale (12 * C + 15) P_box).eval w₂ ≤ K1_p.eval w₂ := by
    have h1 := PolyBound.le_eval_add (K_st1.comp P_st) (pScale (12 * C + 15) P_box) w₂
    have h2 : (S_st1.comp P_st).eval w₂ * K_stIn.eval w₂ +
        ((K_st1.comp P_st).add (pScale (12 * C + 15) P_box)).eval w₂ ≤ K1_p.eval w₂ := by
      simpa only [K1_p, PolyBound.eval_mul] using
        PolyBound.le_eval_add ((S_st1.comp P_st).mul K_stIn)
          ((K_st1.comp P_st).add (pScale (12 * C + 15) P_box)) w₂
    omega
  have hKbd : S_bnd.eval w₂ * ((12 * C + 16) * ((w₂ + 1) * (w₂ + 1))) +
      (K_bnd.eval w₂ + (pScale (12 * C + 15) P_box).eval w₂) ≤ K_bd_p.eval w₂ := by
    have hsc : (12 * C + 16) * ((w₂ + 1) * (w₂ + 1)) = (pScale (12 * C + 15) pId2).eval w₂ := by
      dsimp only [pScale, pId2, pId]
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul, PolyBound.eval_id]
    have h1 := PolyBound.le_eval_add K_bnd (pScale (12 * C + 15) P_box) w₂
    have h2 : S_bnd.eval w₂ * ((12 * C + 16) * ((w₂ + 1) * (w₂ + 1))) +
        (K_bnd.add (pScale (12 * C + 15) P_box)).eval w₂ ≤ K_bd_p.eval w₂ := by
      simpa only [K_bd_p, PolyBound.eval_mul, ← hsc] using
        PolyBound.le_eval_add (S_bnd.mul (pScale (12 * C + 15) pId2))
          (K_bnd.add (pScale (12 * C + 15) P_box)) w₂
    omega
  have hKbs : P_out.eval w₂ * K_base.eval w₂ +
      (20 * C + 21) * (P_out.eval w₂ * P_out.eval w₂) ≤ K_bs_p.eval w₂ := by
    have hsc : (20 * C + 21) * (P_out.eval w₂ * P_out.eval w₂) =
        (pScale (20 * C + 20) (P_out.mul P_out)).eval w₂ := by
      dsimp only [pScale]; rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul]
    simpa only [K_bs_p, PolyBound.eval_mul, ← hsc] using
      PolyBound.le_eval_add (P_out.mul K_base) (pScale (20 * C + 20) (P_out.mul P_out)) w₂
  have hS_sum : 1 + S_bnd.eval w₂ * (w₂ + 1) +
      ((S_st0.comp P_st).eval w₂ * P_st.eval w₂ + (S_st1.comp P_st).eval w₂ * P_st.eval w₂) +
      P_out.eval w₂ * S_base.eval w₂ ≤
      (((pId.add S_bd_p).add (S0_p.add S1_p)).add S_bs_p).eval w₂ := by
    have h0 : 1 ≤ pId.eval w₂ := by dsimp only [pId]; rw [PolyBound.eval_id]; omega
    have hs0 : (S_st0.comp P_st).eval w₂ * P_st.eval w₂ = S0_p.eval w₂ := (PolyBound.eval_mul _ _ _).symm
    have hs1 : (S_st1.comp P_st).eval w₂ * P_st.eval w₂ = S1_p.eval w₂ := (PolyBound.eval_mul _ _ _).symm
    have hsbd : S_bnd.eval w₂ * (w₂ + 1) = S_bd_p.eval w₂ := by
      dsimp only [S_bd_p, pId]; rw [PolyBound.eval_mul, PolyBound.eval_id]
    have hsbs : P_out.eval w₂ * S_base.eval w₂ = S_bs_p.eval w₂ := (PolyBound.eval_mul _ _ _).symm
    have h2 := PolyBound.le_eval_add pId S_bd_p w₂
    have h3 := PolyBound.le_eval_add S0_p S1_p w₂
    have h4 := PolyBound.le_eval_add (pId.add S_bd_p) (S0_p.add S1_p) w₂
    have h5 := PolyBound.le_eval_add ((pId.add S_bd_p).add (S0_p.add S1_p)) S_bs_p w₂
    omega
  have hK_const : w₂ * (5 * C) + C + 5 + 1100 * C + 250 ≤ (pScale (1400 * C + 400) P_box).eval w₂ := by
    have hsc : (pScale (1400 * C + 400) P_box).eval w₂ = (1400 * C + 401) * P_box.eval w₂ := by
      dsimp only [pScale]; rw [PolyBound.eval_mul, PolyBound.eval_const]
    rw [hsc]
    have h1 := Nat.mul_le_mul_right (5 * C) hW_le
    have h2 := Nat.le_mul_of_pos_left (1101 * C + 255) hPbox
    have h3 : P_box.eval w₂ * (5 * C) + P_box.eval w₂ * (1101 * C + 255) =
        (1106 * C + 255) * P_box.eval w₂ := by
      rw [← Nat.mul_add, Nat.mul_comm (P_box.eval w₂)]; exact congrArg (· * P_box.eval w₂) (by omega)
    have h4 := Nat.mul_le_mul_right (P_box.eval w₂) (show 1106 * C + 255 ≤ 1400 * C + 401 by omega)
    omega
  set Sin_rhs := (((pId.add S_bd_p).add (S0_p.add S1_p)).add S_bs_p).eval w₂
  set Kin_rhs := (((K0_p.add K1_p).add (K_bd_p.add K_bs_p)).add (pScale (1400 * C + 400) P_box)).eval w₂
  set B_in_sum := (B_in + w₂ * (5 * C) + C + 5) +
    ((S_st0.comp P_st).eval w₂ * P_st.eval w₂ * B_in +
      ((S_st0.comp P_st).eval w₂ * K_stIn.eval w₂ + (K_st0.comp P_st).eval w₂ +
        (pScale (12 * C + 15) P_box).eval w₂)) +
    ((S_st1.comp P_st).eval w₂ * P_st.eval w₂ * B_in +
      ((S_st1.comp P_st).eval w₂ * K_stIn.eval w₂ + (K_st1.comp P_st).eval w₂ +
        (pScale (12 * C + 15) P_box).eval w₂)) +
    (S_bnd.eval w₂ * (w₂ + 1) * B_in +
      (S_bnd.eval w₂ * ((12 * C + 16) * ((w₂ + 1) * (w₂ + 1))) +
        (K_bnd.eval w₂ + (pScale (12 * C + 15) P_box).eval w₂))) +
    (P_out.eval w₂ * S_base.eval w₂ * B_in +
      (P_out.eval w₂ * K_base.eval w₂ + (20 * C + 21) * (P_out.eval w₂ * P_out.eval w₂))) +
    1100 * C + 250
  have hInner : B_in_sum ≤ Sin_rhs * B_in + Kin_rhs := by
    have hK_all :
        ((S_st0.comp P_st).eval w₂ * K_stIn.eval w₂ + (K_st0.comp P_st).eval w₂ +
          (pScale (12 * C + 15) P_box).eval w₂) +
        ((S_st1.comp P_st).eval w₂ * K_stIn.eval w₂ + (K_st1.comp P_st).eval w₂ +
          (pScale (12 * C + 15) P_box).eval w₂) +
        ((S_bnd.eval w₂ * ((12 * C + 16) * ((w₂ + 1) * (w₂ + 1))) +
            (K_bnd.eval w₂ + (pScale (12 * C + 15) P_box).eval w₂)) +
          (P_out.eval w₂ * K_base.eval w₂ + (20 * C + 21) * (P_out.eval w₂ * P_out.eval w₂))) +
        (w₂ * (5 * C) + C + 5 + 1100 * C + 250) ≤ Kin_rhs := by
      have ha1 := Nat.le_trans (Nat.add_le_add hK0 hK1) (PolyBound.le_eval_add K0_p K1_p w₂)
      have ha2 := Nat.le_trans (Nat.add_le_add hKbd hKbs) (PolyBound.le_eval_add K_bd_p K_bs_p w₂)
      have ha3 := Nat.le_trans (Nat.add_le_add ha1 ha2) (PolyBound.le_eval_add (K0_p.add K1_p) (K_bd_p.add K_bs_p) w₂)
      exact Nat.le_trans (Nat.add_le_add ha3 hK_const)
        (PolyBound.le_eval_add ((K0_p.add K1_p).add (K_bd_p.add K_bs_p)) (pScale (1400 * C + 400) P_box) w₂)
    have hSmul := Nat.mul_le_mul_right B_in hS_sum
    repeat rw [Nat.add_mul] at hSmul
    rw [Nat.one_mul] at hSmul
    have hre : B_in_sum =
        (B_in + S_bnd.eval w₂ * (w₂ + 1) * B_in +
          ((S_st0.comp P_st).eval w₂ * P_st.eval w₂ * B_in +
            (S_st1.comp P_st).eval w₂ * P_st.eval w₂ * B_in) +
          P_out.eval w₂ * S_base.eval w₂ * B_in) +
        (((S_st0.comp P_st).eval w₂ * K_stIn.eval w₂ + (K_st0.comp P_st).eval w₂ +
            (pScale (12 * C + 15) P_box).eval w₂) +
          ((S_st1.comp P_st).eval w₂ * K_stIn.eval w₂ + (K_st1.comp P_st).eval w₂ +
            (pScale (12 * C + 15) P_box).eval w₂) +
          ((S_bnd.eval w₂ * ((12 * C + 16) * ((w₂ + 1) * (w₂ + 1))) +
              (K_bnd.eval w₂ + (pScale (12 * C + 15) P_box).eval w₂)) +
            (P_out.eval w₂ * K_base.eval w₂ + (20 * C + 21) * (P_out.eval w₂ * P_out.eval w₂))) +
          (w₂ * (5 * C) + C + 5 + 1100 * C + 250)) := by dsimp only [B_in_sum]; ac_rfl
    rw [hre]; exact Nat.add_le_add hSmul hK_all
  have hStep_le : 5 * (120 * (P_box.eval w₂ * P_box.eval w₂) * B_in_sum) + 1 ≤
      S_step.eval w₂ * B_in + K_step.eval w₂ := by
    have h600 : 5 * (120 * (P_box.eval w₂ * P_box.eval w₂) * B_in_sum) ≤
        600 * (P_box.eval w₂ * P_box.eval w₂) * (Sin_rhs * B_in + Kin_rhs) := by
      have hm := Nat.mul_le_mul_left (600 * (P_box.eval w₂ * P_box.eval w₂)) hInner
      have heq : 5 * (120 * (P_box.eval w₂ * P_box.eval w₂) * B_in_sum) =
          600 * (P_box.eval w₂ * P_box.eval w₂) * B_in_sum := by
        rw [← Nat.mul_assoc 5, ← Nat.mul_assoc 5 120]
      exact Nat.le_trans (Nat.le_of_eq heq) hm
    have hKinPos : 1 ≤ Kin_rhs :=
      (((K0_p.add K1_p).add (K_bd_p.add K_bs_p)).add (pScale (1400 * C + 400) P_box)).eval_pos w₂
    have hP2Pos : 1 ≤ P_box.eval w₂ * P_box.eval w₂ := Nat.mul_pos hPbox hPbox
    have h1_le : 1 ≤ 51 * (P_box.eval w₂ * P_box.eval w₂) * (Sin_rhs * B_in + Kin_rhs) :=
      Nat.le_trans (show 1 ≤ 51 * 1 by decide)
        (Nat.mul_le_mul (Nat.le_mul_of_pos_right 51 hP2Pos)
          (Nat.le_trans hKinPos (Nat.le_add_left Kin_rhs (Sin_rhs * B_in))))
    have h651 : 600 * (P_box.eval w₂ * P_box.eval w₂) * (Sin_rhs * B_in + Kin_rhs) +
        51 * (P_box.eval w₂ * P_box.eval w₂) * (Sin_rhs * B_in + Kin_rhs) =
        651 * (P_box.eval w₂ * P_box.eval w₂) * (Sin_rhs * B_in + Kin_rhs) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    have hSval : S_step.eval w₂ = 651 * (P_box.eval w₂ * P_box.eval w₂) * Sin_rhs := by
      dsimp only [S_step, pScale]
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul, PolyBound.eval_mul, ← Nat.mul_assoc]
    have hKval : K_step.eval w₂ = 651 * (P_box.eval w₂ * P_box.eval w₂) * Kin_rhs := by
      dsimp only [K_step, Kin_rhs, pScale]
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul, PolyBound.eval_mul, ← Nat.mul_assoc]
    have hRhs : 651 * (P_box.eval w₂ * P_box.eval w₂) * (Sin_rhs * B_in + Kin_rhs) =
        S_step.eval w₂ * B_in + K_step.eval w₂ := by
      rw [Nat.mul_add, ← Nat.mul_assoc, hSval, hKval]
    exact Nat.le_trans (Nat.add_le_add h600 h1_le) (Nat.le_of_eq (h651.trans hRhs))
  have hw1_step : w₁ * (5 * (120 * (P_box.eval w₂ * P_box.eval w₂) * B_in_sum) + 1) ≤
      (pId.mul S_step).eval w₂ * B_in + (pId.mul K_step).eval w₂ := by
    have h1 := Nat.mul_le_mul (show w₁ ≤ w₂ + 1 by omega) hStep_le
    rw [Nat.mul_add (w₂ + 1) (S_step.eval w₂ * B_in), ← Nat.mul_assoc (w₂ + 1) (S_step.eval w₂) B_in] at h1
    have hse : (pId.mul S_step).eval w₂ = (w₂ + 1) * S_step.eval w₂ := by
      dsimp only [pId]; rw [PolyBound.eval_mul, PolyBound.eval_id]
    have hke : (pId.mul K_step).eval w₂ = (w₂ + 1) * K_step.eval w₂ := by
      dsimp only [pId]; rw [PolyBound.eval_mul, PolyBound.eval_id]
    rw [hse, hke]; exact h1
  have hStart_tail :
      P_out.eval w₂ * (P_out.eval w₂ * (5 * C)) +
        P_out.eval w₂ * ((w₂ + 1) * (w₂ * (5 * C) + 125 * C + 30)) +
        P_out.eval w₂ * (95 * C + 25) + C ≤
      (pScale (400 * C + 120) ((P_box.mul P_box).mul pId)).eval w₂ := by
    have hsc : (pScale (400 * C + 120) ((P_box.mul P_box).mul pId)).eval w₂ =
        (400 * C + 121) * ((P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1)) := by
      dsimp only [pScale, pId]
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_id]
    rw [hsc]
    have hBoxWPos : 1 ≤ (P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1) :=
      Nat.mul_pos (Nat.mul_pos hPbox hPbox) (Nat.succ_pos w₂)
    have ht1 : P_out.eval w₂ * (P_out.eval w₂ * (5 * C)) ≤
        (5 * C) * ((P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1)) := by
      have hm := Nat.mul_le_mul hOut_le (Nat.mul_le_mul_right (5 * C) hOut_le)
      have hm2 := Nat.le_mul_of_pos_right (P_box.eval w₂ * (P_box.eval w₂ * (5 * C))) (Nat.succ_pos w₂)
      have heq : P_box.eval w₂ * (P_box.eval w₂ * (5 * C)) * (w₂ + 1) =
          (5 * C) * ((P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1)) := by
        rw [← Nat.mul_assoc (P_box.eval w₂) (P_box.eval w₂) (5 * C),
          Nat.mul_comm (P_box.eval w₂ * P_box.eval w₂) (5 * C), Nat.mul_assoc (5 * C)]
      exact Nat.le_trans (Nat.le_trans hm hm2) (Nat.le_of_eq heq)
    have ht2 : P_out.eval w₂ * ((w₂ + 1) * (w₂ * (5 * C) + 125 * C + 30)) ≤
        (130 * C + 30) * ((P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1)) := by
      have hmid : w₂ * (5 * C) + 125 * C + 30 ≤ (130 * C + 30) * P_box.eval w₂ := by
        have hm1 := Nat.mul_le_mul_right (5 * C) hW_le
        have hm2 := Nat.le_mul_of_pos_left (125 * C + 30) hPbox
        have hre : w₂ * (5 * C) + 125 * C + 30 = w₂ * (5 * C) + (125 * C + 30) :=
          Nat.add_assoc (w₂ * (5 * C)) (125 * C) 30
        have hmul : P_box.eval w₂ * (5 * C) + P_box.eval w₂ * (125 * C + 30) =
            (130 * C + 30) * P_box.eval w₂ := by
          rw [← Nat.mul_add, Nat.mul_comm (P_box.eval w₂)]
          exact congrArg (· * P_box.eval w₂) (by omega)
        rw [hre]; exact Nat.le_trans (Nat.add_le_add hm1 hm2) (Nat.le_of_eq hmul)
      have hm := Nat.mul_le_mul hOut_le (Nat.mul_le_mul_left (w₂ + 1) hmid)
      have heq : P_box.eval w₂ * ((w₂ + 1) * ((130 * C + 30) * P_box.eval w₂)) =
          (130 * C + 30) * ((P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1)) := by
        rw [Nat.mul_left_comm (w₂ + 1) (130 * C + 30) (P_box.eval w₂),
          Nat.mul_left_comm (P_box.eval w₂) (130 * C + 30),
          Nat.mul_left_comm (P_box.eval w₂) (w₂ + 1) (P_box.eval w₂),
          Nat.mul_comm (w₂ + 1) (P_box.eval w₂ * P_box.eval w₂)]
      exact Nat.le_trans hm (Nat.le_of_eq heq)
    have ht3 : P_out.eval w₂ * (95 * C + 25) ≤
        (95 * C + 25) * ((P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1)) := by
      have hm1 : P_out.eval w₂ ≤ (P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1) :=
        Nat.le_trans hOut_le (Nat.le_trans (Nat.le_mul_of_pos_right _ hPbox)
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos w₂)))
      rw [Nat.mul_comm (P_out.eval w₂) (95 * C + 25)]
      exact Nat.mul_le_mul_left (95 * C + 25) hm1
    have ht4 : C ≤ C * ((P_box.eval w₂ * P_box.eval w₂) * (w₂ + 1)) :=
      Nat.le_mul_of_pos_right C hBoxWPos
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3) ht4
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  have hStart_le :
      P_out.eval w₂ * (S_base.eval w₂ * B_in + K_base.eval w₂ + P_out.eval w₂ * (5 * C) +
        (w₂ + 1) * (B_in + w₂ * (5 * C) + 125 * C + 30) + 95 * C + 25) + C ≤
      ((P_out.mul pId).eval w₂ + (P_out.mul S_base).eval w₂) * B_in +
        (P_out.eval w₂ * K_base.eval w₂ +
          (pScale (400 * C + 120) ((P_box.mul P_box).mul pId)).eval w₂) := by
    have hEx : P_out.eval w₂ * (S_base.eval w₂ * B_in + K_base.eval w₂ + P_out.eval w₂ * (5 * C) +
          (w₂ + 1) * (B_in + w₂ * (5 * C) + 125 * C + 30) + 95 * C + 25) + C =
        (P_out.eval w₂ * (w₂ + 1) + P_out.eval w₂ * S_base.eval w₂) * B_in +
          (P_out.eval w₂ * K_base.eval w₂ +
            (P_out.eval w₂ * (P_out.eval w₂ * (5 * C)) +
              P_out.eval w₂ * ((w₂ + 1) * (w₂ * (5 * C) + 125 * C + 30)) +
              P_out.eval w₂ * (95 * C + 25) + C)) := by
      have hin1 : B_in + w₂ * (5 * C) + 125 * C + 30 = B_in + (w₂ * (5 * C) + 125 * C + 30) := by
        rw [Nat.add_assoc B_in, Nat.add_assoc B_in]
      have hin2 : S_base.eval w₂ * B_in + K_base.eval w₂ + P_out.eval w₂ * (5 * C) +
          (w₂ + 1) * (B_in + (w₂ * (5 * C) + 125 * C + 30)) + 95 * C + 25 =
          (S_base.eval w₂ * B_in + K_base.eval w₂ + P_out.eval w₂ * (5 * C) +
            (w₂ + 1) * (B_in + (w₂ * (5 * C) + 125 * C + 30))) + (95 * C + 25) :=
        Nat.add_assoc _ (95 * C) 25
      rw [hin1, hin2, Nat.mul_add (w₂ + 1) B_in]
      rw [Nat.mul_add (P_out.eval w₂) _ (95 * C + 25),
        Nat.mul_add (P_out.eval w₂) _ ((w₂ + 1) * B_in + _),
        Nat.mul_add (P_out.eval w₂) ((w₂ + 1) * B_in),
        Nat.mul_add (P_out.eval w₂) _ (P_out.eval w₂ * (5 * C)),
        Nat.mul_add (P_out.eval w₂) (S_base.eval w₂ * B_in),
        Nat.add_mul (P_out.eval w₂ * (w₂ + 1)) (P_out.eval w₂ * S_base.eval w₂) B_in]
      have m1 : P_out.eval w₂ * (S_base.eval w₂ * B_in) = P_out.eval w₂ * S_base.eval w₂ * B_in :=
        (Nat.mul_assoc _ _ _).symm
      have m2 : P_out.eval w₂ * ((w₂ + 1) * B_in) = P_out.eval w₂ * (w₂ + 1) * B_in :=
        (Nat.mul_assoc _ _ _).symm
      rw [m1, m2]; ac_rfl
    have he1 : (P_out.mul pId).eval w₂ = P_out.eval w₂ * (w₂ + 1) := by
      dsimp only [pId]; rw [PolyBound.eval_mul, PolyBound.eval_id]
    have he2 : (P_out.mul S_base).eval w₂ = P_out.eval w₂ * S_base.eval w₂ := PolyBound.eval_mul _ _ _
    rw [hEx, he1, he2]
    exact Nat.add_le_add_left (Nat.add_le_add_left hStart_tail _) _
  have hS_tot : (pId.mul S_step).eval w₂ + ((P_out.mul pId).eval w₂ + (P_out.mul S_base).eval w₂) ≤
      S_tot.eval w₂ := by
    have h1 := PolyBound.le_eval_add (P_out.mul pId) (P_out.mul S_base) w₂
    exact Nat.le_trans (Nat.add_le_add_left h1 _)
      (PolyBound.le_eval_add (pId.mul S_step) ((P_out.mul pId).add (P_out.mul S_base)) w₂)
  have hK_tot : (pId.mul K_step).eval w₂ + P_out.eval w₂ * K_base.eval w₂ +
      (pScale (400 * C + 120) ((P_box.mul P_box).mul pId)).eval w₂ ≤ K_body.eval w₂ := by
    have h1 : (pId.mul K_step).eval w₂ + P_out.eval w₂ * K_base.eval w₂ ≤
        ((pId.mul K_step).add (P_out.mul K_base)).eval w₂ := by
      simpa only [PolyBound.eval_mul] using PolyBound.le_eval_add (pId.mul K_step) (P_out.mul K_base) w₂
    exact Nat.le_trans (Nat.add_le_add_right h1 _)
      (PolyBound.le_eval_add ((pId.mul K_step).add (P_out.mul K_base))
        (pScale (400 * C + 120) ((P_box.mul P_box).mul pId)) w₂)
  have hBoth := Nat.add_le_add hStart_le hw1_step
  have hS_tot_mul := Nat.mul_le_mul_right B_in hS_tot
  rw [Nat.add_mul] at hS_tot_mul
  have hre :
      (((P_out.mul pId).eval w₂ + (P_out.mul S_base).eval w₂) * B_in +
        (P_out.eval w₂ * K_base.eval w₂ + (pScale (400 * C + 120) ((P_box.mul P_box).mul pId)).eval w₂)) +
      ((pId.mul S_step).eval w₂ * B_in + (pId.mul K_step).eval w₂) =
      ((pId.mul S_step).eval w₂ * B_in + ((P_out.mul pId).eval w₂ + (P_out.mul S_base).eval w₂) * B_in) +
      ((pId.mul K_step).eval w₂ + P_out.eval w₂ * K_base.eval w₂ +
        (pScale (400 * C + 120) ((P_box.mul P_box).mul pId)).eval w₂) := add_rearr5 _ _ _ _ _
  exact Nat.le_trans hBoth (Nat.le_trans (Nat.le_of_eq hre) (Nat.add_le_add hS_tot_mul hK_tot))









private theorem lrn_base_zero_arith {Wout₁ Wout₂ Lbase1 Lbase2 w₂ B_base_out B_in : ℕ}
    (hW : Wout₁ ≤ Wout₂) (hL : max Lbase1 Lbase2 ≤ Wout₂) :
    max Wout₁ Wout₂ * (B_base_out + max Lbase1 Lbase2 * (5 * coreC) + 5 * coreC + 5) + coreC ≤
      Wout₂ * (B_base_out + Wout₂ * (5 * coreC) +
        (w₂ + 1) * (B_in + w₂ * (5 * coreC) + 125 * coreC + 30) + 95 * coreC + 25) + coreC := by
  generalize coreC = C
  rw [max_eq_right hW]
  have hm := Nat.mul_le_mul_right (5 * C) hL
  exact Nat.add_le_add_right (Nat.mul_le_mul_left Wout₂ (by omega)) C

private theorem lrn_base_nz_bit_arith {Wout₂ Lbase1 Lbase2 w₂ B_base_out B_in : ℕ}
    (hL : max Lbase1 Lbase2 ≤ Wout₂) :
    (let B_pad0 := B_in + w₂ * (5 * coreC) + 2 * coreC + 6
     (B_base_out + max Lbase1 Lbase2 * (5 * coreC) + coreC + 5) +
       (((max w₂ 0 + 1) * (B_pad0 + 95 * coreC + 15) + coreC + 1 +
         (w₂ + 1) * (25 * coreC) + 60 * coreC + 10) + coreC + 1) + coreC + 2 ≤
     B_base_out + Wout₂ * (5 * coreC) +
       (w₂ + 1) * (B_in + w₂ * (5 * coreC) + 125 * coreC + 30) + 91 * coreC + 25) := by
  dsimp only; generalize coreC = C; rw [max_eq_left (Nat.zero_le w₂)]
  have hm := Nat.mul_le_mul_right (5 * C) hL
  have hcomb : (w₂ + 1) * (B_in + w₂ * (5 * C) + 2 * C + 6 + 95 * C + 15) + (w₂ + 1) * (25 * C) ≤
      (w₂ + 1) * (B_in + w₂ * (5 * C) + 125 * C + 30) := by
    rw [← Nat.mul_add (w₂ + 1)]
    exact Nat.mul_le_mul_left (w₂ + 1) (by omega)
  omega

private theorem lrn_base_nz_vec_arith {Wout₁ Wout₂ w₂ B_base_out B_in : ℕ}
    (hW : Wout₁ ≤ Wout₂) :
    max Wout₁ Wout₂ * (B_base_out + Wout₂ * (5 * coreC) +
        (w₂ + 1) * (B_in + w₂ * (5 * coreC) + 125 * coreC + 30) + 91 * coreC + 25 + 4 * coreC) +
      coreC ≤
      Wout₂ * (B_base_out + Wout₂ * (5 * coreC) +
        (w₂ + 1) * (B_in + w₂ * (5 * coreC) + 125 * coreC + 30) + 95 * coreC + 25) + coreC := by
  generalize coreC = C; rw [max_eq_right hW]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left Wout₂ (by omega)) C

private theorem lrn_step_stin_arith {Wst₁ Wst₂ Wout₂ w₂ B_in : ℕ}
    (hWst : Wst₁ ≤ Wst₂) (hwo : Wout₂ ≤ Wst₂) (hwst : w₂ ≤ Wst₂) (hpos : 1 ≤ Wst₂) :
    max Wst₁ Wst₂ * (B_in + Wout₂ * (5 * coreC) + w₂ * (5 * coreC) + coreC + 10 + 4 * coreC) +
      coreC ≤
      Wst₂ * B_in + (25 * coreC + 41) * (Wst₂ * Wst₂) := by
  generalize coreC = C; rw [max_eq_right hWst]
  have h1 := Nat.mul_le_mul_right (5 * C) hwo
  have h2 := Nat.mul_le_mul_right (5 * C) hwst
  have h3 : 5 * C + 10 ≤ Wst₂ * (10 * C + 20) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (10 * C + 20) hpos)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have h4 : Wst₂ * (5 * C) + Wst₂ * (5 * C) + Wst₂ * (10 * C + 20) = Wst₂ * (20 * C + 20) := by
    rw [← Nat.mul_add Wst₂, ← Nat.mul_add Wst₂]
    exact congrArg (Wst₂ * ·) (by omega)
  have hstep1 : B_in + Wout₂ * (5 * C) + w₂ * (5 * C) + C + 10 + 4 * C ≤
      B_in + Wst₂ * (20 * C + 20) := by omega
  have hstep2 := Nat.mul_le_mul_left Wst₂ hstep1
  rw [Nat.mul_add Wst₂ B_in] at hstep2
  have hm20 : Wst₂ * (Wst₂ * (20 * C + 20)) = (20 * C + 20) * (Wst₂ * Wst₂) := by ac_rfl
  have hcore : C ≤ C * (Wst₂ * Wst₂) := Nat.le_mul_of_pos_right C (Nat.mul_pos hpos hpos)
  have hsum2 := Nat.add_le_add (le_refl ((20 * C + 20) * (Wst₂ * Wst₂))) hcore
  rw [← Nat.add_mul] at hsum2
  have hfin := Nat.le_trans hsum2
    (Nat.mul_le_mul_right (Wst₂ * Wst₂) (show 20 * C + 20 + C ≤ 25 * C + 41 by omega))
  omega

private theorem lrn_step_pad_arith
    {w₂ B_in Wout₁ Wout₂ Wst₂ PboxV LbaseMax Lst0Max Lst1Max LbndMax : ℕ}
    {Sb1 Sb2 Ss01 Ss02 Ss11 Ss12 Sbd1 Sbd2 Ss01_raw Ss02_raw Ss11_raw Ss12_raw : ℕ}
    (hWout : Wout₁ ≤ Wout₂) (hLbase : LbaseMax ≤ Wout₂) (hOutPos : 1 ≤ Wout₂)
    (hPbox1 : 1 ≤ PboxV) (hSt0 : Lst0Max ≤ PboxV) (hSt1 : Lst1Max ≤ PboxV)
    (hBnd : LbndMax ≤ PboxV)
    (hs01 : Ss01_raw ≤ Ss01) (hs02 : Ss02_raw ≤ Ss02)
    (hs11 : Ss11_raw ≤ Ss11) (hs12 : Ss12_raw ≤ Ss12) :
    (let B_pref := B_in + w₂ * (5 * coreC) + coreC + 5
     let K_stIn := (25 * coreC + 41) * (Wst₂ * Wst₂)
     let B_st_in := Wst₂ * B_in + K_stIn
     let S0 := Ss01 * Wst₂
     let K0 := Ss01 * K_stIn + Ss02 + (12 * coreC + 16) * PboxV
     let S1 := Ss11 * Wst₂
     let K1 := Ss11 * K_stIn + Ss12 + (12 * coreC + 16) * PboxV
     let S_bd := Sbd1 * (w₂ + 1)
     let K_bd := Sbd1 * ((12 * coreC + 16) * ((w₂ + 1) * (w₂ + 1))) +
       (Sbd2 + (12 * coreC + 16) * PboxV)
     let S_bs := Wout₂ * Sb1
     let K_bs := Wout₂ * Sb2 + (20 * coreC + 21) * (Wout₂ * Wout₂)
     B_pref +
       ((Ss01_raw * B_st_in + Ss02_raw) + Lst0Max * (5 * coreC) + coreC + 5) +
       ((Ss11_raw * B_st_in + Ss12_raw) + Lst1Max * (5 * coreC) + coreC + 5) +
       ((Sbd1 * ((w₂ + 1) * (B_pref + 4 * coreC) + coreC) + Sbd2) +
         LbndMax * (5 * coreC) + coreC + 5) +
       ((max Wout₁ Wout₂ * ((Sb1 * B_in + Sb2) + LbaseMax * (5 * coreC) + 5 * coreC + 5) +
           coreC) +
         max Wout₁ Wout₂ * (5 * coreC) + coreC + 5) +
       1100 * coreC + 250 ≤
     B_pref + (S0 * B_in + K0) + (S1 * B_in + K1) + (S_bd * B_in + K_bd) + (S_bs * B_in + K_bs) +
       1100 * coreC + 250) := by
  dsimp only; generalize coreC = C; rw [max_eq_right hWout]
  set B_pref := B_in + w₂ * (5 * C) + C + 5
  set K_stIn := (25 * C + 41) * (Wst₂ * Wst₂)
  set B_st_in := Wst₂ * B_in + K_stIn
  have htailBox : ∀ L, L ≤ PboxV → L * (5 * C) + C + 5 ≤ (12 * C + 16) * PboxV := fun L hL => by
    have h1 := Nat.mul_le_mul_right (5 * C) hL
    have h2 : C + 5 ≤ (C + 5) * PboxV := Nat.le_mul_of_pos_right (C + 5) hPbox1
    have h3 : PboxV * (5 * C) = (5 * C) * PboxV := Nat.mul_comm _ _
    have hsum := Nat.add_le_add h1 h2
    rw [h3, ← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right PboxV (by omega))
  have hst0 : (Ss01_raw * B_st_in + Ss02_raw) + Lst0Max * (5 * C) + C + 5 ≤
      (Ss01 * Wst₂) * B_in + (Ss01 * K_stIn + Ss02 + (12 * C + 16) * PboxV) := by
    have h1 := Nat.mul_le_mul_right B_st_in hs01
    have h2 := htailBox Lst0Max hSt0
    have hexp : Ss01 * B_st_in = (Ss01 * Wst₂) * B_in + Ss01 * K_stIn := by
      dsimp only [B_st_in]; rw [Nat.mul_add Ss01 (Wst₂ * B_in), ← Nat.mul_assoc]
    omega
  have hst1 : (Ss11_raw * B_st_in + Ss12_raw) + Lst1Max * (5 * C) + C + 5 ≤
      (Ss11 * Wst₂) * B_in + (Ss11 * K_stIn + Ss12 + (12 * C + 16) * PboxV) := by
    have h1 := Nat.mul_le_mul_right B_st_in hs11
    have h2 := htailBox Lst1Max hSt1
    have hexp : Ss11 * B_st_in = (Ss11 * Wst₂) * B_in + Ss11 * K_stIn := by
      dsimp only [B_st_in]; rw [Nat.mul_add Ss11 (Wst₂ * B_in), ← Nat.mul_assoc]
    omega
  have hbnd : (Sbd1 * ((w₂ + 1) * (B_pref + 4 * C) + C) + Sbd2) + LbndMax * (5 * C) + C + 5 ≤
      (Sbd1 * (w₂ + 1)) * B_in +
        (Sbd1 * ((12 * C + 16) * ((w₂ + 1) * (w₂ + 1))) + (Sbd2 + (12 * C + 16) * PboxV)) := by
    have hbd_in : (w₂ + 1) * (B_pref + 4 * C) + C ≤
        (w₂ + 1) * B_in + (12 * C + 16) * ((w₂ + 1) * (w₂ + 1)) := by
      have hpos : 1 ≤ (w₂ + 1) * (w₂ + 1) := Nat.mul_pos (Nat.succ_pos w₂) (Nat.succ_pos w₂)
      have h1 : w₂ * (5 * C) + C + 5 + 4 * C ≤ (w₂ + 1) * (6 * C + 5) := by
        rw [Nat.succ_mul w₂ (6 * C + 5)]
        have := Nat.mul_le_mul_left w₂ (show 5 * C ≤ 6 * C + 5 by omega); omega
      have h2 := Nat.mul_le_mul_left (w₂ + 1) h1
      have h3 : (w₂ + 1) * ((w₂ + 1) * (6 * C + 5)) = (6 * C + 5) * ((w₂ + 1) * (w₂ + 1)) := by
        ac_rfl
      have h4 := Nat.le_mul_of_pos_right C hpos
      have hsum := Nat.add_le_add (le_refl ((6 * C + 5) * ((w₂ + 1) * (w₂ + 1)))) h4
      rw [← Nat.add_mul] at hsum
      have h5 := Nat.le_trans hsum
        (Nat.mul_le_mul_right ((w₂ + 1) * (w₂ + 1)) (show 6 * C + 5 + C ≤ 12 * C + 16 by omega))
      have heq : (w₂ + 1) * (B_pref + 4 * C) =
          (w₂ + 1) * B_in + (w₂ + 1) * (w₂ * (5 * C) + C + 5 + 4 * C) := by
        have hi : B_pref + 4 * C = B_in + (w₂ * (5 * C) + C + 5 + 4 * C) := by
          dsimp only [B_pref]; omega
        rw [hi, Nat.mul_add (w₂ + 1) B_in]
      omega
    have hm := Nat.mul_le_mul_left Sbd1 hbd_in
    rw [Nat.mul_add Sbd1 ((w₂ + 1) * B_in), ← Nat.mul_assoc Sbd1 (w₂ + 1) B_in] at hm
    have ht := htailBox LbndMax hBnd
    omega
  have hbase : (Wout₂ * ((Sb1 * B_in + Sb2) + LbaseMax * (5 * C) + 5 * C + 5) + C) +
        Wout₂ * (5 * C) + C + 5 ≤
      (Wout₂ * Sb1) * B_in + (Wout₂ * Sb2 + (20 * C + 21) * (Wout₂ * Wout₂)) := by
    have hpos2 : 1 ≤ Wout₂ * Wout₂ := Nat.mul_pos hOutPos hOutPos
    have hL := Nat.mul_le_mul_right (5 * C) hLbase
    have hstep : Wout₂ * ((Sb1 * B_in + Sb2) + LbaseMax * (5 * C) + 5 * C + 5) ≤
        Wout₂ * (Sb1 * B_in + Sb2) + Wout₂ * (Wout₂ * (5 * C) + 5 * C + 5) := by
      rw [← Nat.mul_add Wout₂]
      exact Nat.mul_le_mul_left Wout₂ (by omega)
    have hB : Wout₂ * (Sb1 * B_in + Sb2) = (Wout₂ * Sb1) * B_in + Wout₂ * Sb2 := by
      rw [Nat.mul_add Wout₂ (Sb1 * B_in) Sb2, ← Nat.mul_assoc]
    have hrest : Wout₂ * (Wout₂ * (5 * C) + 5 * C + 5) + C + Wout₂ * (5 * C) + C + 5 ≤
        (20 * C + 21) * (Wout₂ * Wout₂) := by
      have h1 : Wout₂ * (Wout₂ * (5 * C) + 5 * C + 5) + Wout₂ * (5 * C) =
          (5 * C) * (Wout₂ * Wout₂) + (10 * C + 5) * Wout₂ := by
        rw [Nat.mul_add Wout₂ (Wout₂ * (5 * C) + 5 * C) 5,
          Nat.mul_add Wout₂ (Wout₂ * (5 * C)) (5 * C)]
        have e1 : Wout₂ * (Wout₂ * (5 * C)) = (5 * C) * (Wout₂ * Wout₂) := by ac_rfl
        have e2 : Wout₂ * (5 * C) + Wout₂ * 5 + Wout₂ * (5 * C) = (10 * C + 5) * Wout₂ := by
          rw [Nat.mul_comm Wout₂ (5 * C), Nat.mul_comm Wout₂ 5, ← Nat.add_mul, ← Nat.add_mul]
          exact congrArg (· * Wout₂) (by omega)
        rw [e1]; omega
      have h2 := Nat.mul_le_mul_left (10 * C + 5) (Nat.le_mul_of_pos_right Wout₂ hOutPos)
      have h3 : 2 * C + 5 ≤ (5 * C + 16) * (Wout₂ * Wout₂) :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (5 * C + 16) hpos2)
      have hsum := Nat.add_le_add (Nat.add_le_add (le_refl ((5 * C) * (Wout₂ * Wout₂))) h2) h3
      rw [← Nat.add_mul, ← Nat.add_mul] at hsum
      exact Nat.le_trans (by omega)
        (Nat.le_trans hsum (Nat.mul_le_mul_right (Wout₂ * Wout₂)
          (show 5 * C + (10 * C + 5) + (5 * C + 16) ≤ 20 * C + 21 by omega)))
    omega
  exact Nat.add_le_add_right
    (Nat.add_le_add_right
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add_left hst0 B_pref) hst1) hbnd) hbase)
      (1100 * C)) 250

private theorem lrn_step_bound_arith {k' : ℕ}
    (base : PV1Func false k') (step0 step1 : PV1Func false (k' + 2))
    (bound : PV1Func false (k' + 1)) (w₁ w₂ B_in : ℕ) (hw12 : w₁ ≤ w₂) :
    (let P_out := (lenPoly base).max (lenPoly bound)
     let P_st := PolyBound.id.max P_out
     let P_box := (((P_st.add ((lenPoly step0).comp P_st)).add ((lenPoly step1).comp P_st)).add
       (lenPoly bound)).add P_out
     let Wout₁ := P_out.eval w₁
     let Wout₂ := P_out.eval w₂
     let Wst₁ := P_st.eval w₁
     let Wst₂ := P_st.eval w₂
     let WrawMax := max (max ((lenPoly step0).eval Wst₁) ((lenPoly step1).eval Wst₁))
       (max ((lenPoly step0).eval Wst₂) ((lenPoly step1).eval Wst₂))
     let WbndMax := max ((lenPoly bound).eval w₁) ((lenPoly bound).eval w₂)
     let Mle := max (WrawMax + WbndMax) (max w₁ w₂)
     let B_pref := B_in + w₂ * (5 * coreC) + coreC + 5
     let K_stIn := (pScale (25 * coreC + 40) (P_st.mul P_st)).eval w₂
     let B_st_in := Wst₂ * B_in + K_stIn
     let B_st0 := ((funcCongrPoly step0).1.eval (max Wst₁ Wst₂) * B_st_in +
         (funcCongrPoly step0).2.eval (max Wst₁ Wst₂)) +
       max ((lenPoly step0).eval Wst₁) ((lenPoly step0).eval Wst₂) * (5 * coreC) + coreC + 5
     let B_st1 := ((funcCongrPoly step1).1.eval (max Wst₁ Wst₂) * B_st_in +
         (funcCongrPoly step1).2.eval (max Wst₁ Wst₂)) +
       max ((lenPoly step1).eval Wst₁) ((lenPoly step1).eval Wst₂) * (5 * coreC) + coreC + 5
     let B_bnd := ((funcCongrPoly bound).1.eval (max w₁ w₂) *
           ((w₂ + 1) * (B_pref + 4 * coreC) + coreC) +
         (funcCongrPoly bound).2.eval (max w₁ w₂)) +
       WbndMax * (5 * coreC) + coreC + 5
     let B_s0 := (max Wout₁ Wout₂ *
           (((funcCongrPoly base).1.eval w₂ * B_in + (funcCongrPoly base).2.eval w₂) +
             max ((lenPoly base).eval w₁) ((lenPoly base).eval w₂) * (5 * coreC) + 5 * coreC + 5) +
         coreC) + max Wout₁ Wout₂ * (5 * coreC) + coreC + 5
     let B_lsb := B_pref + coreC
     let B_raw := 2 * B_lsb + B_st1 + B_st0 + 190 * coreC + 30
     let B_le := 2 * (WrawMax + WbndMax + 1) * (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
       (Mle + 1) * (400 * coreC) + 10 * coreC + 10
     let B_nz := (max w₁ w₂ + 1) * (B_pref + 95 * coreC + 15) +
       (max w₁ w₂ + 1) * (50 * coreC) + 10 * coreC + 10
     let B_bit := 2 * B_nz + 2 * B_le + (Mle + 1) * (B_bnd + 25 * coreC + 10) +
       B_raw + B_bnd + B_s0 + 350 * coreC + 80
     let S0 := ((funcCongrPoly step0).1.comp P_st).eval w₂ * Wst₂
     let K0 := ((funcCongrPoly step0).1.comp P_st).eval w₂ * K_stIn +
       ((funcCongrPoly step0).2.comp P_st).eval w₂ + (pScale (12 * coreC + 15) P_box).eval w₂
     let S1 := ((funcCongrPoly step1).1.comp P_st).eval w₂ * Wst₂
     let K1 := ((funcCongrPoly step1).1.comp P_st).eval w₂ * K_stIn +
       ((funcCongrPoly step1).2.comp P_st).eval w₂ + (pScale (12 * coreC + 15) P_box).eval w₂
     let S_bnd := (funcCongrPoly bound).1.eval w₂
     let K_bnd := (funcCongrPoly bound).2.eval w₂ + (pScale (12 * coreC + 15) P_box).eval w₂
     let S_bd := S_bnd * (w₂ + 1)
     let K_bd := S_bnd * ((12 * coreC + 16) * ((w₂ + 1) * (w₂ + 1))) + K_bnd
     let S_bs := Wout₂ * (funcCongrPoly base).1.eval w₂
     let K_bs := Wout₂ * (funcCongrPoly base).2.eval w₂ + (20 * coreC + 21) * (Wout₂ * Wout₂)
     Wout₂ * (B_bit + 4 * coreC) + coreC ≤
       120 * (P_box.eval w₂ * P_box.eval w₂) *
         (B_pref + (S0 * B_in + K0) + (S1 * B_in + K1) + (S_bd * B_in + K_bd) +
           (S_bs * B_in + K_bs) + 1100 * coreC + 250)) := by
  intro P_out P_st P_box Wout₁ Wout₂ Wst₁ Wst₂ WrawMax WbndMax Mle B_pref K_stIn B_st_in
    B_st0 B_st1 B_bnd B_s0 B_lsb B_raw B_le B_nz B_bit S0 K0 S1 K1 S_bnd K_bnd S_bd K_bd S_bs K_bs
  have hPbox1 : 1 ≤ P_box.eval w₂ := P_box.eval_pos w₂
  have hWst_le : Wst₂ ≤ P_box.eval w₂ := by
    dsimp only [Wst₂, P_box]
    exact Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂)
      (Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂)
        (Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂) (PolyBound.le_eval_add_left _ _ w₂)))
  have hw2_st : w₂ ≤ Wst₂ := by
    have h1 := PolyBound.le_eval_max_left PolyBound.id P_out w₂
    rw [PolyBound.eval_id] at h1; exact Nat.le_trans (Nat.le_succ _) h1
  have hW_le_box : max w₁ w₂ ≤ P_box.eval w₂ := by
    rw [max_eq_right hw12]; exact Nat.le_trans hw2_st hWst_le
  have hSt0_le : max ((lenPoly step0).eval Wst₁) ((lenPoly step0).eval Wst₂) ≤ P_box.eval w₂ := by
    rw [max_eq_right ((lenPoly step0).eval_mono (P_st.eval_mono hw12))]
    refine Nat.le_trans ((lenPoly step0).le_eval_comp P_st w₂) ?_
    dsimp only [P_box]
    exact Nat.le_trans (PolyBound.le_eval_add_right _ _ w₂)
      (Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂)
        (Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂) (PolyBound.le_eval_add_left _ _ w₂)))
  have hSt1_le : max ((lenPoly step1).eval Wst₁) ((lenPoly step1).eval Wst₂) ≤ P_box.eval w₂ := by
    rw [max_eq_right ((lenPoly step1).eval_mono (P_st.eval_mono hw12))]
    refine Nat.le_trans ((lenPoly step1).le_eval_comp P_st w₂) ?_
    dsimp only [P_box]
    exact Nat.le_trans (PolyBound.le_eval_add_right _ _ w₂)
      (Nat.le_trans (PolyBound.le_eval_add_left _ _ w₂) (PolyBound.le_eval_add_left _ _ w₂))
  have hBnd_le : WbndMax ≤ P_box.eval w₂ := by
    dsimp only [WbndMax]; rw [max_eq_right ((lenPoly bound).eval_mono hw12)]
    dsimp only [P_box]
    exact Nat.le_trans (PolyBound.le_eval_add_right _ _ w₂) (PolyBound.le_eval_add_left _ _ w₂)
  have hOut_le : Wout₂ ≤ P_box.eval w₂ := by
    dsimp only [Wout₂, P_box]; exact PolyBound.le_eval_add_right _ _ w₂
  have hWraw : WrawMax ≤ P_box.eval w₂ :=
    Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.le_trans (Nat.le_max_left _ _) hSt0_le,
      Nat.le_trans (Nat.le_max_left _ _) hSt1_le⟩,
      Nat.max_le.2 ⟨Nat.le_trans (Nat.le_max_right _ _) hSt0_le,
      Nat.le_trans (Nat.le_max_right _ _) hSt1_le⟩⟩
  have hMle : Mle ≤ 2 * P_box.eval w₂ := by
    have h2 : P_box.eval w₂ + P_box.eval w₂ = 2 * P_box.eval w₂ := by rw [Nat.two_mul]
    exact Nat.max_le.2 ⟨h2 ▸ Nat.add_le_add hWraw hBnd_le,
      Nat.le_trans hW_le_box (h2 ▸ Nat.le_add_right _ _)⟩
  have harith := lrn_stage_congr_arith (B_pref := B_pref) (B_st0 := B_st0) (B_st1 := B_st1)
    (B_bnd := B_bnd) (B_s0 := B_s0) hWraw hBnd_le hW_le_box hOut_le hMle hPbox1
  have hLbase : max ((lenPoly base).eval w₁) ((lenPoly base).eval w₂) ≤ Wout₂ :=
    Nat.max_le.2 ⟨Nat.le_trans (PolyBound.le_eval_max_left _ _ w₁) (P_out.eval_mono hw12),
      PolyBound.le_eval_max_left _ _ w₂⟩
  have hKst : K_stIn = (25 * coreC + 41) * (Wst₂ * Wst₂) := by
    dsimp only [K_stIn]; rw [eval_pScale_add, PolyBound.eval_mul]
  have hPsc : (pScale (12 * coreC + 15) P_box).eval w₂ = (12 * coreC + 16) * P_box.eval w₂ :=
    eval_pScale_add (12 * coreC) 15 P_box w₂
  have hmid := lrn_step_pad_arith (w₂ := w₂) (B_in := B_in) (Wst₂ := Wst₂)
    (Sb1 := (funcCongrPoly base).1.eval w₂) (Sb2 := (funcCongrPoly base).2.eval w₂)
    (Sbd1 := (funcCongrPoly bound).1.eval w₂) (Sbd2 := (funcCongrPoly bound).2.eval w₂)
    (P_out.eval_mono hw12) hLbase (P_out.eval_pos w₂) hPbox1 hSt0_le hSt1_le hBnd_le
    ((funcCongrPoly step0).1.le_eval_comp P_st w₂)
    ((funcCongrPoly step0).2.le_eval_comp P_st w₂)
    ((funcCongrPoly step1).1.le_eval_comp P_st w₂)
    ((funcCongrPoly step1).2.le_eval_comp P_st w₂)
  refine Nat.le_trans harith (Nat.mul_le_mul_left (120 * (P_box.eval w₂ * P_box.eval w₂)) ?_)
  dsimp only [B_st0, B_st1, B_bnd, B_s0, B_pref, B_st_in, WbndMax,
    S0, K0, S1, K1, S_bd, K_bd, S_bnd, K_bnd, S_bs, K_bs]
  rw [max_eq_right (P_st.eval_mono hw12), max_eq_right hw12, hKst, hPsc]
  exact hmid

private def efFuncCongr_lrn_base {k' M : ℕ}
    (base : PV1Func false k') (step0 step1 : PV1Func false (k' + 2))
    (bound : PV1Func false (k' + 1)) (w₁ w₂ : ℕ) (hw12 : w₁ ≤ w₂)
    {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin ((k' + 1) * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin ((k' + 1) * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    {B_in : ℕ}
    (h_in : ∀ i : Fin (k' + 1), EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in)
    (sp1 : PV1FuncEFSpec (base.lrn step0 step1 bound) w₁ hyps inF₁ inNeg₁ g₁)
    (sp2 : PV1FuncEFSpec (base.lrn step0 step1 bound) w₂ hyps inF₂ inNeg₂ g₂)
    (hBaseOut : EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit base w₁) (packVecsF fun i : Fin k' => argVecF inF₁ i.succ)
          (fun v => g₁ (sp1.1.offBase + v.val)) (fun idx => g₁ (sp1.1.offBase + k' * w₁ + idx)))
        (outVecF (pv1FuncCircuit base w₂) (packVecsF fun i : Fin k' => argVecF inF₂ i.succ)
          (fun v => g₂ (sp2.1.offBase + v.val)) (fun idx => g₂ (sp2.1.offBase + k' * w₂ + idx))))
      ((funcCongrPoly base).1.eval w₂ * B_in + (funcCongrPoly base).2.eval w₂)) :
    (let P_out := (lenPoly base).max (lenPoly bound)
     let Wout₂ := P_out.eval w₂
     let B_base_out := (funcCongrPoly base).1.eval w₂ * B_in + (funcCongrPoly base).2.eval w₂
     let stageF₁ := fun j r => wireFormula inF₁ inNeg₁ g₁ (sp1.1.stageValWires j r)
     let stageF₂ := fun j r => wireFormula inF₂ inNeg₂ g₂ (sp2.1.stageValWires j r)
     EF0 hyps (vecEqFormula (stageF₁ 0) (stageF₂ ⟨w₂ - w₁, by omega⟩))
       (Wout₂ * (B_base_out + Wout₂ * (5 * coreC) +
         (w₂ + 1) * (B_in + w₂ * (5 * coreC) + 125 * coreC + 30) + 95 * coreC + 25) + coreC)) :=
  let P_out := (lenPoly base).max (lenPoly bound)
  let Wout₂ := P_out.eval w₂
  let h0₁ := sp1.2.2.1
  let h0₂ := sp2.2.2.1
  let hStg₂ := sp2.2.2.2.2
  let xF₁ := argVecF inF₁ ⟨0, Nat.succ_pos k'⟩
  let xF₂ := argVecF inF₂ ⟨0, Nat.succ_pos k'⟩
  let stageF₁ := fun j r => wireFormula inF₁ inNeg₁ g₁ (sp1.1.stageValWires j r)
  let stageF₂ := fun j r => wireFormula inF₂ inNeg₂ g₂ (sp2.1.stageValWires j r)
  let d := w₂ - w₁
  let B_base_out := (funcCongrPoly base).1.eval w₂ * B_in + (funcCongrPoly base).2.eval w₂
  have hLbase : max ((lenPoly base).eval w₁) ((lenPoly base).eval w₂) ≤ Wout₂ :=
    Nat.max_le.2 ⟨Nat.le_trans (PolyBound.le_eval_max_left _ _ w₁) (P_out.eval_mono hw12),
      PolyBound.le_eval_max_left _ _ w₂⟩
  have hWout : P_out.eval w₁ ≤ Wout₂ := P_out.eval_mono hw12
  if hd0 : d = 0 then
    let hStage0Eq := efAlignedVecEqCongr hBaseOut
      (vecPadF_eq_of_eq_vecPadF (stageF₁ 0) _ h0₁ (PolyBound.le_eval_max_left _ _ w₁))
      (vecPadF_eq_of_eq_vecPadF (stageF₂ 0) _ h0₂ (PolyBound.le_eval_max_left _ _ w₂))
    EF0.le (lrn_base_zero_arith hWout hLbase) (EF0.retype _ hStage0Eq (by
      congr 2; exact Fin.ext (by change 0 = w₂ - w₁; dsimp only [d] at hd0; omega)))
  else
    let d' := d - 1
    let jd : Fin w₂ := ⟨d', by omega⟩
    let ed_d := LrnStageHasGates.efData (hStg₂ jd)
    let B_pad0 := B_in + w₂ * (5 * coreC) + 2 * coreC + 6
    let hpref0 : ∀ j : ℕ, j < max w₂ 0 →
        EF0 hyps (fregeIff (vecPadF ed_d.prefF j)
          (vecPadF (Fin.elim0 : Fin 0 → FregeFormula M) j)) B_pad0 :=
      fun j hj =>
        have hjw2 : j < w₂ := by simpa using hj
        have hsh : w₂ - (d' + 1) = w₁ := by omega
        have heq1 : vecPadF ed_d.prefF j = vecPadF xF₂ (w₁ + j) := by
          dsimp only [vecPadF]; rw [dite_eq_left hjw2]
          show vecPadF xF₂ (w₂ - (d' + 1) + j) = vecPadF xF₂ (w₁ + j); rw [hsh]
        have heq2 : vecPadF (Fin.elim0 : Fin 0 → FregeFormula M) j = vecPadF xF₁ (w₁ + j) := by
          rw [vecPadF_eq_falsum _ (Nat.zero_le j), vecPadF_eq_falsum _ (Nat.le_add_right w₁ j)]
        EF0.le (by rw [max_eq_right hw12]; dsimp only [B_pad0]; generalize coreC = C; omega)
          (EF0.retype _
            (EF0.iffSymm (EF0.vecEqFormula_to_padEq (h_in ⟨0, Nat.succ_pos k'⟩) (w₁ + j)))
            (by rw [heq1, heq2]))
    let hnz0_iff := EF0.vecDisjF_congr_wide hpref0
    let hnz0 := EF0.iffBotE (EF0.retype (fregeIff (vecDisjF ed_d.prefF w₂) FregeFormula.falsum)
      hnz0_iff rfl)
    let hstage2_bit : ∀ r : ℕ, r < max (P_out.eval w₁) Wout₂ →
        EF0 hyps (fregeIff (vecPadF (stageF₁ 0) r) (vecPadF (stageF₂ ⟨d, by omega⟩) r))
          (B_base_out + Wout₂ * (5 * coreC) +
            (w₂ + 1) * (B_in + w₂ * (5 * coreC) + 125 * coreC + 30) + 91 * coreC + 25) :=
      fun r hr =>
        have hr2 : r < Wout₂ := by rw [max_eq_right hWout] at hr; exact hr
        let h0eq := EF0.vecEqFormula_to_padEq hBaseOut r
        have he1 : vecPadF (stageF₁ 0) r =
            vecPadF (outVecF (pv1FuncCircuit base w₁)
              (packVecsF fun i : Fin k' => argVecF inF₁ i.succ)
              (fun v => g₁ (sp1.1.offBase + v.val))
              (fun idx => g₁ (sp1.1.offBase + k' * w₁ + idx))) r :=
          vecPadF_eq_of_eq_vecPadF (stageF₁ 0) _ h0₁ (PolyBound.le_eval_max_left _ _ w₁) r
        have he2 : stageF₂ 0 ⟨r, hr2⟩ =
            vecPadF (outVecF (pv1FuncCircuit base w₂)
              (packVecsF fun i : Fin k' => argVecF inF₂ i.succ)
              (fun v => g₂ (sp2.1.offBase + v.val))
              (fun idx => g₂ (sp2.1.offBase + k' * w₂ + idx))) r := by
          have := vecPadF_eq_of_eq_vecPadF (stageF₂ 0) _ h0₂ (PolyBound.le_eval_max_left _ _ w₂) r
          dsimp only [vecPadF] at this; rw [dite_eq_left hr2] at this; exact this
        let h01 := EF0.retype (fregeIff (vecPadF (stageF₁ 0) r) (stageF₂ 0 ⟨r, hr2⟩)) h0eq
          (by rw [he1, he2])
        let hc := ed_d.cur_eq_s0_of_nzFalse hnz0 ⟨r, hr2⟩
        let hc' := EF0.iffSymm
          (EF0.retype (fregeIff (stageF₂ ⟨d, by omega⟩ ⟨r, hr2⟩) (stageF₂ 0 ⟨r, hr2⟩)) hc (by
            congr 1
            exact congrArg (fun idx => stageF₂ idx ⟨r, hr2⟩)
              (Fin.ext (by change d' + 1 = d; dsimp only [d']; omega))))
        let htot := EF0.iffTrans h01 hc'
        EF0.le (lrn_base_nz_bit_arith hLbase)
          (EF0.retype (fregeIff (vecPadF (stageF₁ 0) r) (vecPadF (stageF₂ ⟨d, by omega⟩) r))
            htot (by dsimp only [vecPadF]; rw [dite_eq_left hr2]))
    EF0.le (lrn_base_nz_vec_arith hWout) (EF0.vecEqFormula_of_padEq hstage2_bit)

private def efFuncCongr_lrn_step {k' M : ℕ}
    (base : PV1Func false k') (step0 step1 : PV1Func false (k' + 2))
    (bound : PV1Func false (k' + 1)) (w₁ w₂ : ℕ) (hw12 : w₁ ≤ w₂)
    {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin ((k' + 1) * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin ((k' + 1) * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    {B_in : ℕ}
    (h_in : ∀ i : Fin (k' + 1), EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in)
    (sp1 : PV1FuncEFSpec (base.lrn step0 step1 bound) w₁ hyps inF₁ inNeg₁ g₁)
    (sp2 : PV1FuncEFSpec (base.lrn step0 step1 bound) w₂ hyps inF₂ inNeg₂ g₂)
    (hStage0Eq : EF0 hyps
      (vecEqFormula
        (fun r => wireFormula inF₁ inNeg₁ g₁ (sp1.1.stageValWires 0 r))
        (fun r => wireFormula inF₂ inNeg₂ g₂ (sp2.1.stageValWires 0 r)))
      (max (((lenPoly base).max (lenPoly bound)).eval w₁)
          (((lenPoly base).max (lenPoly bound)).eval w₂) *
        (((funcCongrPoly base).1.eval w₂ * B_in + (funcCongrPoly base).2.eval w₂) +
          max ((lenPoly base).eval w₁) ((lenPoly base).eval w₂) * (5 * coreC) + 5 * coreC + 5) +
        coreC))
    (ihSt0 : ∀ {hyps' : List (FregeFormula M)} {ws₁ ws₂ : ℕ}
      {a₁ b₁ : Fin ((k' + 2) * ws₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin ((k' + 2) * ws₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit step0 ws₁).gates a₁ b₁ ga₁ →
      HasGates hyps' (pv1FuncCircuit step0 ws₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin (k' + 2), EF0 hyps' (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps' (vecEqFormula (outVecF (pv1FuncCircuit step0 ws₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit step0 ws₂) a₂ b₂ ga₂))
        ((funcCongrPoly step0).1.eval (max ws₁ ws₂) * B + (funcCongrPoly step0).2.eval (max ws₁ ws₂)))
    (ihSt1 : ∀ {hyps' : List (FregeFormula M)} {ws₁ ws₂ : ℕ}
      {a₁ b₁ : Fin ((k' + 2) * ws₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin ((k' + 2) * ws₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit step1 ws₁).gates a₁ b₁ ga₁ →
      HasGates hyps' (pv1FuncCircuit step1 ws₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin (k' + 2), EF0 hyps' (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps' (vecEqFormula (outVecF (pv1FuncCircuit step1 ws₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit step1 ws₂) a₂ b₂ ga₂))
        ((funcCongrPoly step1).1.eval (max ws₁ ws₂) * B + (funcCongrPoly step1).2.eval (max ws₁ ws₂)))
    (ihBnd : ∀ {hyps' : List (FregeFormula M)}
      {a₁ b₁ : Fin ((k' + 1) * w₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin ((k' + 1) * w₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit bound w₁).gates a₁ b₁ ga₁ →
      HasGates hyps' (pv1FuncCircuit bound w₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin (k' + 1), EF0 hyps' (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps' (vecEqFormula (outVecF (pv1FuncCircuit bound w₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit bound w₂) a₂ b₂ ga₂))
        ((funcCongrPoly bound).1.eval (max w₁ w₂) * B + (funcCongrPoly bound).2.eval (max w₁ w₂)))
    (s : Fin w₁) :
    (let P_out := (lenPoly base).max (lenPoly bound)
     let P_st := pId.max P_out
     let P_box := (((P_st.add ((lenPoly step0).comp P_st)).add ((lenPoly step1).comp P_st)).add
       (lenPoly bound)).add P_out
     let Wout₂ := P_out.eval w₂
     let S_stIn := P_st.eval w₂
     let K_stIn := (pScale (25 * coreC + 40) (P_st.mul P_st)).eval w₂
     let S0 := ((funcCongrPoly step0).1.comp P_st).eval w₂ * S_stIn
     let K0 := ((funcCongrPoly step0).1.comp P_st).eval w₂ * K_stIn +
       ((funcCongrPoly step0).2.comp P_st).eval w₂ +
       (pScale (12 * coreC + 15) P_box).eval w₂
     let S1 := ((funcCongrPoly step1).1.comp P_st).eval w₂ * S_stIn
     let K1 := ((funcCongrPoly step1).1.comp P_st).eval w₂ * K_stIn +
       ((funcCongrPoly step1).2.comp P_st).eval w₂ +
       (pScale (12 * coreC + 15) P_box).eval w₂
     let S_bnd := (funcCongrPoly bound).1.eval w₂
     let K_bnd := (funcCongrPoly bound).2.eval w₂ + (pScale (12 * coreC + 15) P_box).eval w₂
     let S_bd := S_bnd * (w₂ + 1)
     let K_bd := S_bnd * ((12 * coreC + 16) * ((w₂ + 1) * (w₂ + 1))) + K_bnd
     let S_bs := Wout₂ * (funcCongrPoly base).1.eval w₂
     let K_bs := Wout₂ * (funcCongrPoly base).2.eval w₂ + (20 * coreC + 21) * (Wout₂ * Wout₂)
     let B_step_raw := 120 * (P_box.eval w₂ * P_box.eval w₂) *
       ((B_in + w₂ * (5 * coreC) + coreC + 5) +
         (S0 * B_in + K0) + (S1 * B_in + K1) + (S_bd * B_in + K_bd) + (S_bs * B_in + K_bs) +
         1100 * coreC + 250)
     let stageF₁ := fun j r => wireFormula inF₁ inNeg₁ g₁ (sp1.1.stageValWires j r)
     let stageF₂ := fun j r => wireFormula inF₂ inNeg₂ g₂ (sp2.1.stageValWires j r)
     let I : Fin (w₁ + 1) → FregeFormula M := fun t =>
       vecEqFormula (stageF₁ t) (stageF₂ ⟨(w₂ - w₁) + t.val, by have ht := t.isLt; omega⟩)
     EF0 hyps ((I s.castSucc).imp (I s.succ)) (5 * B_step_raw)) :=
  let P_out := (lenPoly base).max (lenPoly bound)
  let P_st := pId.max P_out
  let P_box := (((P_st.add ((lenPoly step0).comp P_st)).add ((lenPoly step1).comp P_st)).add
    (lenPoly bound)).add P_out
  let Wout₁ := P_out.eval w₁
  let Wout₂ := P_out.eval w₂
  let Wst₁ := P_st.eval w₁
  let Wst₂ := P_st.eval w₂
  let xF₁ := argVecF inF₁ ⟨0, Nat.succ_pos k'⟩
  let ysF₁ := fun i : Fin k' => argVecF inF₁ i.succ
  let stageF₁ := fun j r => wireFormula inF₁ inNeg₁ g₁ (sp1.1.stageValWires j r)
  let xF₂ := argVecF inF₂ ⟨0, Nat.succ_pos k'⟩
  let ysF₂ := fun i : Fin k' => argVecF inF₂ i.succ
  let stageF₂ := fun j r => wireFormula inF₂ inNeg₂ g₂ (sp2.1.stageValWires j r)
  let d := w₂ - w₁
  let I : Fin (w₁ + 1) → FregeFormula M := fun t =>
    vecEqFormula (stageF₁ t) (stageF₂ ⟨d + t.val, by have ht := t.isLt; omega⟩)
  let hyps' := I s.castSucc :: hyps
  let hsub : ∀ φ ∈ hyps, φ ∈ hyps' := List.subset_cons_self _ _
  let j2 : Fin w₂ := ⟨d + s.val, by have hs := s.isLt; omega⟩
  let h_in' : ∀ i : Fin (k' + 1), EF0 hyps' (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in :=
    fun i => EF0.weaken hsub (h_in i)
  let ed₁ := LrnStageHasGates.efData (LrnStageHasGates.weaken hsub (sp1.2.2.2.2 s))
  let ed₂ := LrnStageHasGates.efData (LrnStageHasGates.weaken hsub (sp2.2.2.2.2 j2))
  have hsh : w₁ - (s.val + 1) = w₂ - (j2.val + 1) := by dsimp only [j2, d]; omega
  let B_pref := B_in + w₂ * (5 * coreC) + coreC + 5
  let hpref : ∀ j : ℕ, j < max w₁ w₂ →
      EF0 hyps' (fregeIff (vecPadF ed₁.prefF j) (vecPadF ed₂.prefF j)) B_pref := fun j hj =>
    have hj2 : j < w₂ := by rw [max_eq_right hw12] at hj; exact hj
    have he1 : vecPadF ed₁.prefF j = vecPadF xF₁ (w₁ - (s.val + 1) + j) :=
      if hj1 : j < w₁ then by dsimp only [vecPadF]; rw [dite_eq_left hj1]; rfl
      else by
        have hge1 : w₁ ≤ j := Nat.le_of_not_lt hj1
        rw [vecPadF_eq_falsum _ hge1, vecPadF_eq_falsum _ (by omega)]
    have he2 : vecPadF ed₂.prefF j = vecPadF xF₂ (w₁ - (s.val + 1) + j) := by
      dsimp only [vecPadF]; rw [dite_eq_left hj2]
      show vecPadF xF₂ (w₂ - (j2.val + 1) + j) = vecPadF xF₂ (w₁ - (s.val + 1) + j); rw [hsh]
    EF0.le (by rw [max_eq_right hw12])
      (EF0.retype _ (EF0.vecEqFormula_to_padEq (h_in' ⟨0, Nat.succ_pos k'⟩) (w₁ - (s.val + 1) + j))
        (by rw [he1, he2]))
  let hPrevEq : EF0 hyps' (vecEqFormula (stageF₁ s.castSucc) (stageF₂ j2.castSucc)) 1 :=
    EF0.retype _ (EF0.hyp hyps' (I s.castSucc) List.mem_cons_self) rfl
  let K_stIn := (pScale (25 * coreC + 40) (P_st.mul P_st)).eval w₂
  let B_st_in := Wst₂ * B_in + K_stIn
  have hw1_st : w₁ ≤ Wst₁ := by
    have h1 := PolyBound.le_eval_max_left PolyBound.id P_out w₁
    rw [PolyBound.eval_id] at h1; exact Nat.le_trans (Nat.le_succ _) h1
  have hw2_st : w₂ ≤ Wst₂ := by
    have h1 := PolyBound.le_eval_max_left PolyBound.id P_out w₂
    rw [PolyBound.eval_id] at h1; exact Nat.le_trans (Nat.le_succ _) h1
  let hstIn : ∀ i : Fin (k' + 2),
      EF0 hyps' (vecEqFormula (argVecF ed₁.stInF i) (argVecF ed₂.stInF i)) B_st_in := fun i =>
    let hbit : ∀ r : ℕ, r < max Wst₁ Wst₂ →
        EF0 hyps' (fregeIff (vecPadF (argVecF ed₁.stInF i) r) (vecPadF (argVecF ed₂.stInF i) r))
          (B_in + Wout₂ * (5 * coreC) + w₂ * (5 * coreC) + coreC + 10) := fun r hr =>
      Fin.cases (fun r _ =>
        have h1 : vecPadF (argVecF ed₁.stInF 0) r = vecPadF ed₁.prefF r :=
          vecPadF_eq_of_eq_vecPadF _ _ (fun j => argVecF_consVec_zero _ _ j) hw1_st r
        have h2 : vecPadF (argVecF ed₂.stInF 0) r = vecPadF ed₂.prefF r :=
          vecPadF_eq_of_eq_vecPadF _ _ (fun j => argVecF_consVec_zero _ _ j) hw2_st r
        if hlt : r < w₂ then
          EF0.le (by dsimp only [B_pref]; generalize coreC = C; omega)
            (EF0.retype _ (hpref r (by rw [max_eq_right hw12]; exact hlt)) (by rw [h1, h2]))
        else
          have hge : w₂ ≤ r := Nat.le_of_not_lt hlt
          EF0.le (by generalize coreC = C; omega)
            (EF0.retype _ (EF0.iffRefl hyps' FregeFormula.falsum) (by
              rw [h1, h2, vecPadF_eq_falsum _ (le_trans hw12 hge), vecPadF_eq_falsum _ hge])))
        (Fin.cases (fun r _ =>
          have h1 : vecPadF (argVecF ed₁.stInF (Fin.succ 0)) r = vecPadF (stageF₁ s.castSucc) r :=
            vecPadF_eq_of_eq_vecPadF _ _
              (fun j => argVecF_consVec_succ _ _ ⟨0, Nat.succ_pos k'⟩ j)
              (PolyBound.le_eval_max_right PolyBound.id P_out w₁) r
          have h2 : vecPadF (argVecF ed₂.stInF (Fin.succ 0)) r = vecPadF (stageF₂ j2.castSucc) r :=
            vecPadF_eq_of_eq_vecPadF _ _
              (fun j => argVecF_consVec_succ _ _ ⟨0, Nat.succ_pos k'⟩ j)
              (PolyBound.le_eval_max_right PolyBound.id P_out w₂) r
          EF0.le (by
            rw [max_eq_right (P_out.eval_mono hw12)]
            dsimp only [Wout₂]; generalize coreC = C; omega)
            (EF0.retype _ (EF0.vecEqFormula_to_padEq hPrevEq r) (by rw [h1, h2])))
        (fun idx r _ =>
          have h1 : vecPadF (argVecF ed₁.stInF idx.succ.succ) r = vecPadF (ysF₁ idx) r :=
            vecPadF_eq_of_eq_vecPadF _ _ (fun j => argVecF_consVec_succ _ _ idx.succ j)
              hw1_st r
          have h2 : vecPadF (argVecF ed₂.stInF idx.succ.succ) r = vecPadF (ysF₂ idx) r :=
            vecPadF_eq_of_eq_vecPadF _ _ (fun j => argVecF_consVec_succ _ _ idx.succ j)
              hw2_st r
          EF0.le (by rw [max_eq_right hw12]; generalize coreC = C; omega)
            (EF0.retype _ (EF0.vecEqFormula_to_padEq (h_in' idx.succ) r) (by rw [h1, h2])))) i r hr
    EF0.le (by
      have hK : K_stIn = (25 * coreC + 41) * (Wst₂ * Wst₂) := by
        dsimp only [K_stIn]; rw [eval_pScale_add, PolyBound.eval_mul]
      dsimp only [B_st_in]; rw [hK]
      exact lrn_step_stin_arith (P_st.eval_mono hw12)
        (PolyBound.le_eval_max_right PolyBound.id P_out w₂) hw2_st (P_st.eval_pos w₂))
      (EF0.vecEqFormula_of_padEq hbit)
  let hbndIn : ∀ i : Fin (k' + 1),
      EF0 hyps' (vecEqFormula (argVecF ed₁.bndInF i) (argVecF ed₂.bndInF i))
        ((w₂ + 1) * (B_pref + 4 * coreC) + coreC) := fun i =>
    Fin.cases
      (EF0.le (by
        rw [max_eq_right hw12]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ w₂)) _)
        (EF0.vecEqFormula_of_padEq (fun j hj => by
          have h1 : vecPadF (argVecF ed₁.bndInF 0) j = vecPadF ed₁.prefF j := by
            congr 1; funext r; exact argVecF_consVec_zero _ _ r
          have h2 : vecPadF (argVecF ed₂.bndInF 0) j = vecPadF ed₂.prefF j := by
            congr 1; funext r; exact argVecF_consVec_zero _ _ r
          rw [h1, h2]; exact hpref j hj)))
      (fun idx => EF0.le (by
        dsimp only [B_pref]; generalize coreC = C
        have h1 : B_in ≤ B_in + w₂ * (5 * C) + C + 5 + 4 * C := by omega
        have h2 := Nat.le_mul_of_pos_left (B_in + w₂ * (5 * C) + C + 5 + 4 * C)
          (show 0 < w₂ + 1 by omega)
        omega) (EF0.retype _ (h_in' idx.succ) (by
          congr 1
          · funext r
            change ysF₁ idx r = argVecF (packVecsF (consVec ed₁.prefF ysF₁)) idx.succ r
            exact (argVecF_consVec_succ _ _ idx r).symm
          · funext r
            change ysF₂ idx r = argVecF (packVecsF (consVec ed₂.prefF ysF₂)) idx.succ r
            exact (argVecF_consVec_succ _ _ idx r).symm))) i
  let dSt0 := ihSt0 ed₁.has_st0 ed₂.has_st0 hstIn
  let dSt1 := ihSt1 ed₁.has_st1 ed₂.has_st1 hstIn
  let dBnd := ihBnd ed₁.has_bnd ed₂.has_bnd hbndIn
  let dBase := EF0.weaken hsub hStage0Eq
  let dStep := LrnStageEFData.congr ed₁ ed₂ (P_out.eval_mono hw12)
    (PolyBound.le_eval_max_right _ _ w₁) hpref
    (fun j _ => EF0.vecEqFormula_to_padEq dSt0 j)
    (fun j _ => EF0.vecEqFormula_to_padEq dSt1 j)
    (fun j _ => EF0.vecEqFormula_to_padEq dBnd j)
    (fun j _ => EF0.vecEqFormula_to_padEq dBase j)
  let S0 := ((funcCongrPoly step0).1.comp P_st).eval w₂ * Wst₂
  let K0 := ((funcCongrPoly step0).1.comp P_st).eval w₂ * K_stIn +
    ((funcCongrPoly step0).2.comp P_st).eval w₂ +
    (pScale (12 * coreC + 15) P_box).eval w₂
  let S1 := ((funcCongrPoly step1).1.comp P_st).eval w₂ * Wst₂
  let K1 := ((funcCongrPoly step1).1.comp P_st).eval w₂ * K_stIn +
    ((funcCongrPoly step1).2.comp P_st).eval w₂ +
    (pScale (12 * coreC + 15) P_box).eval w₂
  let S_bnd := (funcCongrPoly bound).1.eval w₂
  let K_bnd := (funcCongrPoly bound).2.eval w₂ + (pScale (12 * coreC + 15) P_box).eval w₂
  let S_bd := S_bnd * (w₂ + 1)
  let K_bd := S_bnd * ((12 * coreC + 16) * ((w₂ + 1) * (w₂ + 1))) + K_bnd
  let S_bs := Wout₂ * (funcCongrPoly base).1.eval w₂
  let K_bs := Wout₂ * (funcCongrPoly base).2.eval w₂ + (20 * coreC + 21) * (Wout₂ * Wout₂)
  let B_step_raw := 120 * (P_box.eval w₂ * P_box.eval w₂) *
    ((B_in + w₂ * (5 * coreC) + coreC + 5) +
      (S0 * B_in + K0) + (S1 * B_in + K1) + (S_bd * B_in + K_bd) + (S_bs * B_in + K_bs) +
      1100 * coreC + 250)
  let dStep' : EF0 hyps' (vecEqFormula (stageF₁ s.succ) (stageF₂ j2.succ)) B_step_raw :=
    EF0.le (lrn_step_bound_arith base step0 step1 bound w₁ w₂ B_in hw12) dStep
  EF0.retype ((I s.castSucc).imp (I s.succ)) (EF0.deduct dStep') (by dsimp only [I]; congr 2)

private def efFuncCongr_lrn_ordered {k' M : ℕ}
    (base : PV1Func false k') (step0 step1 : PV1Func false (k' + 2))
    (bound : PV1Func false (k' + 1)) (w₁ w₂ : ℕ) (hw12 : w₁ ≤ w₂)
    {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin ((k' + 1) * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin ((k' + 1) * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit (base.lrn step0 step1 bound) w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit (base.lrn step0 step1 bound) w₂).gates inF₂ inNeg₂ g₂)
    {B_in : ℕ}
    (h_in : ∀ i : Fin (k' + 1), EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in)
    (ihBase : ∀ {hyps' : List (FregeFormula M)}
      {a₁ b₁ : Fin (k' * w₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin (k' * w₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit base w₁).gates a₁ b₁ ga₁ →
      HasGates hyps' (pv1FuncCircuit base w₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin k', EF0 hyps' (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps' (vecEqFormula (outVecF (pv1FuncCircuit base w₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit base w₂) a₂ b₂ ga₂))
        ((funcCongrPoly base).1.eval (max w₁ w₂) * B + (funcCongrPoly base).2.eval (max w₁ w₂)))
    (ihSt0 : ∀ {hyps' : List (FregeFormula M)} {ws₁ ws₂ : ℕ}
      {a₁ b₁ : Fin ((k' + 2) * ws₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin ((k' + 2) * ws₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit step0 ws₁).gates a₁ b₁ ga₁ →
      HasGates hyps' (pv1FuncCircuit step0 ws₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin (k' + 2), EF0 hyps' (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps' (vecEqFormula (outVecF (pv1FuncCircuit step0 ws₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit step0 ws₂) a₂ b₂ ga₂))
        ((funcCongrPoly step0).1.eval (max ws₁ ws₂) * B + (funcCongrPoly step0).2.eval (max ws₁ ws₂)))
    (ihSt1 : ∀ {hyps' : List (FregeFormula M)} {ws₁ ws₂ : ℕ}
      {a₁ b₁ : Fin ((k' + 2) * ws₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin ((k' + 2) * ws₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit step1 ws₁).gates a₁ b₁ ga₁ →
      HasGates hyps' (pv1FuncCircuit step1 ws₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin (k' + 2), EF0 hyps' (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps' (vecEqFormula (outVecF (pv1FuncCircuit step1 ws₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit step1 ws₂) a₂ b₂ ga₂))
        ((funcCongrPoly step1).1.eval (max ws₁ ws₂) * B + (funcCongrPoly step1).2.eval (max ws₁ ws₂)))
    (ihBnd : ∀ {hyps' : List (FregeFormula M)}
      {a₁ b₁ : Fin ((k' + 1) * w₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin ((k' + 1) * w₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit bound w₁).gates a₁ b₁ ga₁ →
      HasGates hyps' (pv1FuncCircuit bound w₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin (k' + 1), EF0 hyps' (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps' (vecEqFormula (outVecF (pv1FuncCircuit bound w₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit bound w₂) a₂ b₂ ga₂))
        ((funcCongrPoly bound).1.eval (max w₁ w₂) * B + (funcCongrPoly bound).2.eval (max w₁ w₂))) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit (base.lrn step0 step1 bound) w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit (base.lrn step0 step1 bound) w₂) inF₂ inNeg₂ g₂))
      (let p := lrnBodyPoly (funcCongrPoly base).1 (funcCongrPoly base).2
        (funcCongrPoly step0).1 (funcCongrPoly step0).2
        (funcCongrPoly step1).1 (funcCongrPoly step1).2
        (funcCongrPoly bound).1 (funcCongrPoly bound).2
        (lenPoly base) (lenPoly bound) (lenPoly step0) (lenPoly step1)
       p.1.eval w₂ * B_in + p.2.eval w₂) :=
  let sp1 := pv1FuncCircuit_hasGates (base.lrn step0 step1 bound) w₁ h₁
  let sp2 := pv1FuncCircuit_hasGates (base.lrn step0 step1 bound) w₂ h₂
  let stageF₁ := fun j r => wireFormula inF₁ inNeg₁ g₁ (sp1.1.stageValWires j r)
  let stageF₂ := fun j r => wireFormula inF₂ inNeg₂ g₂ (sp2.1.stageValWires j r)
  let I : Fin (w₁ + 1) → FregeFormula M := fun s =>
    vecEqFormula (stageF₁ s) (stageF₂ ⟨(w₂ - w₁) + s.val, by have hs := s.isLt; omega⟩)
  let hBaseOut := EF0.le (by rw [max_eq_right hw12]) (ihBase sp1.2.1 sp2.2.1
    (fun i => EF0.retype _ (h_in i.succ) (by
      congr 1
      · funext r; exact (argVecF_packVecsF (fun j : Fin k' => argVecF inF₁ j.succ) i r).symm
      · funext r; exact (argVecF_packVecsF (fun j : Fin k' => argVecF inF₂ j.succ) i r).symm)))
  let hStage0Eq := efAlignedVecEqCongr hBaseOut
    (vecPadF_eq_of_eq_vecPadF (stageF₁ 0) _ sp1.2.2.1 (PolyBound.le_eval_max_left _ _ w₁))
    (vecPadF_eq_of_eq_vecPadF (stageF₂ 0) _ sp2.2.2.1 (PolyBound.le_eval_max_left _ _ w₂))
  let hbase := EF0.retype (I 0)
    (efFuncCongr_lrn_base base step0 step1 bound w₁ w₂ hw12 h_in sp1 sp2 hBaseOut)
    (by dsimp only [I]; congr 2)
  let hstep := fun s : Fin w₁ =>
    efFuncCongr_lrn_step base step0 step1 bound w₁ w₂ hw12 h_in sp1 sp2 hStage0Eq
      ihSt0 ihSt1 ihBnd s
  let dChain := efChainImp w₁ I hbase hstep
  have hLast : I ⟨w₁, Nat.lt_succ_self w₁⟩ =
      vecEqFormula (outVecF (pv1FuncCircuit (base.lrn step0 step1 bound) w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit (base.lrn step0 step1 bound) w₂) inF₂ inNeg₂ g₂) := by
    dsimp only [I]; congr 1
    · funext r; exact sp1.2.2.2.1 r
    · funext r
      have hlast2 : (⟨(w₂ - w₁) + w₁, by omega⟩ : Fin (w₂ + 1)) = Fin.last w₂ :=
        Fin.ext (by change (w₂ - w₁) + w₁ = w₂; omega)
      rw [hlast2]; exact sp2.2.2.2.1 r
  EF0.le (lrn_body_arith hw12) (EF0.retype _ dChain hLast)

private theorem cond_congr_arith (W B_in : ℕ) :
    (let B_pad := B_in + W * (5 * coreC) + coreC + 5
     (W + 1) * (2 * ((W + 1) * (B_pad + 95 * coreC + 15)) + 2 * B_pad +
       2 * ((W + 6) * (75 * coreC) + 4 * coreC + 3) + 80 * coreC + 20 + 4 * coreC) + coreC ≤
     11 * ((W + 1) * (W + 1)) * B_in + (1300 * coreC + 201) * ((W + 1) * (W + 1) * (W + 1))) := by
  dsimp only; have hc := coreC_ge; generalize coreC = C at hc ⊢
  set u := W + 1; set B_pad := B_in + W * (5 * C) + C + 5
  have hpos : 1 ≤ u := Nat.succ_pos W
  have hpos2 : 1 ≤ u * u := Nat.mul_pos hpos hpos
  have hpos3 : 1 ≤ u * u * u := Nat.mul_pos hpos2 hpos
  have hu2 : u ≤ u * u := Nat.le_mul_of_pos_right u hpos
  have hBpad : B_pad ≤ B_in + u * (5 * C + 5) := by
    dsimp only [B_pad, u]; rw [Nat.succ_mul W (5 * C + 5)]
    have hm := Nat.mul_le_mul_left W (show 5 * C ≤ 5 * C + 5 by omega); omega
  have ha : 2 * u * B_pad + 2 * B_pad ≤ 4 * u * B_pad := by
    have hm := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left B_pad hpos)
    have h1 : 2 * u * B_pad + 2 * (u * B_pad) = 4 * u * B_pad := by
      have : 2 * (u * B_pad) = 2 * u * B_pad := by ac_rfl
      rw [this, ← Nat.add_mul, ← Nat.add_mul]
    omega
  have hc1 : 4 * u * B_pad ≤ 4 * u * B_in + (20 * C + 20) * (u * u) := by
    have hm := Nat.mul_le_mul_left (4 * u) hBpad
    rw [Nat.mul_add (4 * u) B_in (u * (5 * C + 5))] at hm
    have hm3 : 4 * u * (u * (5 * C + 5)) = (20 * C + 20) * (u * u) := by
      calc _ = 4 * (5 * C + 5) * (u * u) := by ac_rfl
        _ = _ := congrArg (· * (u * u)) (by omega)
    rw [hm3] at hm; exact hm
  have hd1 : 2 * (u * (95 * C + 15)) ≤ (190 * C + 30) * (u * u) := by
    have heq : 2 * (u * (95 * C + 15)) = (190 * C + 30) * u := by
      calc _ = 2 * (95 * C + 15) * u := by ac_rfl
        _ = _ := congrArg (· * u) (by omega)
    rw [heq]; exact Nat.mul_le_mul_left (190 * C + 30) hu2
  have hd2 : 2 * ((W + 6) * (75 * C) + 4 * C + 3) ≤ (908 * C + 6) * (u * u) := by
    have h1 := Nat.mul_le_mul_right (75 * C) (show W + 6 ≤ 6 * u by dsimp only [u]; omega)
    have h2 : 2 * (6 * u * (75 * C)) = (900 * C) * u := by
      calc _ = 2 * 6 * (75 * C) * u := by ac_rfl
        _ = _ := congrArg (· * u) (by omega)
    have h3 : (900 * C) * u ≤ (900 * C) * (u * u) := Nat.mul_le_mul_left _ hu2
    have h4 : 8 * C + 6 ≤ (8 * C + 6) * (u * u) := Nat.le_mul_of_pos_right _ hpos2
    have hstep := Nat.mul_le_mul_left 2 (Nat.add_le_add_right h1 (4 * C + 3))
    have hi : (W + 6) * (75 * C) + 4 * C + 3 = (W + 6) * (75 * C) + (4 * C + 3) := by omega
    rw [hi]
    rw [Nat.mul_add 2 (6 * u * (75 * C)) (4 * C + 3), h2] at hstep
    exact Nat.le_trans hstep (Nat.le_trans (Nat.add_le_add h3 (Nat.le_trans (by omega) h4))
      (Nat.le_trans (Nat.le_of_eq (Nat.add_mul (900 * C) (8 * C + 6) (u * u)).symm)
        (Nat.mul_le_mul_right (u * u) (by omega))))
  have hd3 : 80 * C + 20 + 4 * C ≤ (84 * C + 20) * (u * u) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (84 * C + 20) hpos2)
  have h1 : 2 * (u * (B_pad + 95 * C + 15)) + 2 * B_pad +
      2 * ((W + 6) * (75 * C) + 4 * C + 3) + 80 * C + 20 + 4 * C ≤
      4 * u * B_in + (1250 * C + 150) * (u * u) := by
    have hex : 2 * (u * (B_pad + 95 * C + 15)) + 2 * B_pad =
        (2 * u * B_pad + 2 * B_pad) + 2 * (u * (95 * C + 15)) := by
      have hi : B_pad + 95 * C + 15 = B_pad + (95 * C + 15) := by ac_rfl
      rw [hi, Nat.mul_add u B_pad, Nat.mul_add 2 (u * B_pad), ← Nat.mul_assoc 2 u B_pad]; ac_rfl
    have hre : 2 * (u * (B_pad + 95 * C + 15)) + 2 * B_pad +
        2 * ((W + 6) * (75 * C) + 4 * C + 3) + 80 * C + 20 + 4 * C =
        (2 * u * B_pad + 2 * B_pad) +
          (2 * (u * (95 * C + 15)) + 2 * ((W + 6) * (75 * C) + 4 * C + 3) + (80 * C + 20 + 4 * C)) := by
      rw [hex]; ac_rfl
    have hpart1 := Nat.le_trans ha hc1
    have hpart2 := Nat.add_le_add (Nat.add_le_add hd1 hd2) hd3
    have hcomb := Nat.add_le_add hpart1 hpart2
    have hre2 : 4 * u * B_in + (20 * C + 20) * (u * u) +
        ((190 * C + 30) * (u * u) + (908 * C + 6) * (u * u) + (84 * C + 20) * (u * u)) =
        4 * u * B_in + ((20 * C + 20) + (190 * C + 30) + (908 * C + 6) + (84 * C + 20)) * (u * u) := by
      calc _ = 4 * u * B_in + ((20 * C + 20) * (u * u) + (190 * C + 30) * (u * u) +
            (908 * C + 6) * (u * u) + (84 * C + 20) * (u * u)) := by ac_rfl
        _ = _ := by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    rw [hre]; exact Nat.le_trans hcomb (Nat.le_trans (Nat.le_of_eq hre2)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (u * u) (by omega)) _))
  have h2 := Nat.mul_le_mul_left u h1
  have h3a : u * (4 * u * B_in + (1250 * C + 150) * (u * u)) =
      4 * (u * u) * B_in + (1250 * C + 150) * (u * u * u) := by
    rw [Nat.mul_add]; exact congrArg₂ (· + ·) (by ac_rfl) (by ac_rfl)
  have h4a : 4 * (u * u) * B_in ≤ 11 * (u * u) * B_in :=
    Nat.mul_le_mul_right B_in (Nat.mul_le_mul_right (u * u) (by omega))
  have h4b : (1250 * C + 150) * (u * u * u) + C ≤ (1300 * C + 201) * (u * u * u) := by
    have hsum := Nat.add_le_add (Nat.le_refl ((1250 * C + 150) * (u * u * u)))
      (Nat.le_mul_of_pos_right C hpos3)
    rw [← Nat.add_mul] at hsum; exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h2 (Nat.le_of_eq h3a)) C)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.add_le_add h4a h4b))

private theorem smash_congr_arith (W B_in : ℕ) :
    (let B_pad := B_in + W * (5 * coreC) + coreC + 5
     let P2 := (W + 1) * (W + 1) + 1
     let B_bit := 2 * (P2 * ((W + 4) * (70 * coreC))) +
       P2 * ((W + 1) * (4 * B_pad + 4 * B_pad + 365 * coreC + 140) + P2 * (36 * coreC) + 940 * coreC) +
       3 * coreC + 5
     (W + 1) * (W + 1) * (B_bit + 4 * coreC) + coreC ≤
       17 * ((W + 1) ^ 5) * B_in + (4500 * coreC + 901) * ((W + 1) ^ 6)) := by
  dsimp only; generalize coreC = C; set u := W + 1; set P2 := u * u + 1
  set B_pad := B_in + W * (5 * C) + C + 5
  have hpos : 1 ≤ u := Nat.succ_pos W
  have hpos2 : 1 ≤ u * u := Nat.mul_pos hpos hpos
  have hpos4 : 1 ≤ u * u * u * u := Nat.mul_pos (Nat.mul_pos hpos2 hpos) hpos
  have hpos6 : 1 ≤ u ^ 6 := Nat.one_le_pow 6 u hpos
  have hu2 : u ≤ u * u := Nat.le_mul_of_pos_right u hpos
  have hu34 : u * u * u ≤ u * u * u * u := Nat.le_mul_of_pos_right _ hpos
  have hP2 : P2 ≤ 2 * (u * u) := by dsimp only [P2]; omega
  have hBpad : B_pad ≤ B_in + u * (5 * C + 5) := by
    dsimp only [B_pad, u]; rw [Nat.succ_mul W (5 * C + 5)]
    have hm := Nat.mul_le_mul_left W (show 5 * C ≤ 5 * C + 5 by omega); omega
  have hline1 : u * (4 * B_pad + 4 * B_pad + 365 * C + 140) ≤
      8 * u * B_in + (405 * C + 180) * (u * u) := by
    have h44 : 4 * B_pad + 4 * B_pad ≤ 8 * B_in + u * (40 * C + 40) := by
      have hm := Nat.mul_le_mul_left 8 hBpad
      rw [Nat.mul_add 8 B_in (u * (5 * C + 5))] at hm
      have heq : 8 * (u * (5 * C + 5)) = u * (40 * C + 40) := by
        calc _ = u * (8 * (5 * C + 5)) := by ac_rfl
          _ = _ := congrArg (u * ·) (by omega)
      rw [heq] at hm; omega
    have h2 := Nat.mul_le_mul_left u (show 4 * B_pad + 4 * B_pad + 365 * C + 140 ≤
      8 * B_in + u * (40 * C + 40) + (365 * C + 140) by omega)
    rw [Nat.mul_add u (8 * B_in + u * (40 * C + 40)), Nat.mul_add u (8 * B_in)] at h2
    have e1 : u * (8 * B_in) = 8 * u * B_in := by ac_rfl
    have e2 : u * (u * (40 * C + 40)) = (40 * C + 40) * (u * u) := by ac_rfl
    have h3 : u * (365 * C + 140) ≤ (365 * C + 140) * (u * u) := by
      rw [Nat.mul_comm u]; exact Nat.mul_le_mul_left _ hu2
    rw [e1, e2] at h2
    have hstep := Nat.le_trans h2 (Nat.add_le_add_left h3 _)
    have hsum : 8 * u * B_in + (40 * C + 40) * (u * u) + (365 * C + 140) * (u * u) =
        8 * u * B_in + (405 * C + 180) * (u * u) := by
      rw [Nat.add_assoc, ← Nat.add_mul]; exact congrArg (8 * u * B_in + · * (u * u)) (by omega)
    exact Nat.le_trans hstep (Nat.le_of_eq hsum)
  have hline2 : P2 * (36 * C) + 940 * C ≤ 1012 * C * (u * u) := by
    have hm1 := Nat.mul_le_mul_right (36 * C) hP2
    have h940 := Nat.le_mul_of_pos_right (940 * C) hpos2
    have h1 : 2 * (u * u) * (36 * C) = (72 * C) * (u * u) := by
      calc _ = 2 * (36 * C) * (u * u) := by ac_rfl
        _ = _ := congrArg (· * (u * u)) (by omega)
    rw [h1] at hm1
    have hsum := Nat.add_le_add hm1 h940; rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right (u * u) (by omega))
  have hP2br : P2 * (u * (4 * B_pad + 4 * B_pad + 365 * C + 140) + P2 * (36 * C) + 940 * C) ≤
      16 * (u * u * u) * B_in + (2834 * C + 360) * (u * u * u * u) := by
    have hbr : u * (4 * B_pad + 4 * B_pad + 365 * C + 140) + P2 * (36 * C) + 940 * C ≤
        8 * u * B_in + (1417 * C + 180) * (u * u) := by
      have hre : u * (4 * B_pad + 4 * B_pad + 365 * C + 140) + P2 * (36 * C) + 940 * C =
          u * (4 * B_pad + 4 * B_pad + 365 * C + 140) + (P2 * (36 * C) + 940 * C) := by ac_rfl
      rw [hre]
      have ha := Nat.add_le_add hline1 hline2
      have hsum : 8 * u * B_in + (405 * C + 180) * (u * u) + 1012 * C * (u * u) =
          8 * u * B_in + (1417 * C + 180) * (u * u) := by
        rw [Nat.add_assoc, ← Nat.add_mul]; exact congrArg (8 * u * B_in + · * (u * u)) (by omega)
      exact Nat.le_trans ha (Nat.le_of_eq hsum)
    have hm := Nat.mul_le_mul hP2 hbr
    rw [Nat.mul_add (2 * (u * u)) (8 * u * B_in)] at hm
    have h1 : 2 * (u * u) * (8 * u * B_in) = 16 * (u * u * u) * B_in := by
      calc _ = 2 * 8 * (u * u * u) * B_in := by ac_rfl
        _ = _ := rfl
    have h2 : 2 * (u * u) * ((1417 * C + 180) * (u * u)) = (2834 * C + 360) * (u * u * u * u) := by
      calc _ = 2 * (1417 * C + 180) * (u * u * u * u) := by ac_rfl
        _ = _ := congrArg (· * (u * u * u * u)) (by omega)
    rw [h1, h2] at hm; exact hm
  have hside : 2 * (P2 * ((W + 4) * (70 * C))) ≤ 1120 * C * (u * u * u * u) := by
    have hm := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hP2 (Nat.mul_le_mul_right (70 * C) (show W + 4 ≤ 4 * u by dsimp only [u]; omega)))
    have heq : 2 * (2 * (u * u) * (4 * u * (70 * C))) = 1120 * C * (u * u * u) := by
      calc _ = 2 * 2 * 4 * (70 * C) * (u * u * u) := by ac_rfl
        _ = _ := congrArg (· * (u * u * u)) (by omega)
    exact Nat.le_trans hm (Nat.le_trans (Nat.le_of_eq heq) (Nat.mul_le_mul_left (1120 * C) hu34))
  have hbit :
      (2 * (P2 * ((W + 4) * (70 * C))) +
        P2 * (u * (4 * B_pad + 4 * B_pad + 365 * C + 140) + P2 * (36 * C) + 940 * C) +
        3 * C + 5 + 4 * C) ≤
      16 * (u * u * u) * B_in + (3965 * C + 365) * (u * u * u * u) := by
    have htail : 3 * C + 5 + 4 * C ≤ (7 * C + 5) * (u * u * u * u) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (7 * C + 5) hpos4)
    have hre : 2 * (P2 * ((W + 4) * (70 * C))) +
        P2 * (u * (4 * B_pad + 4 * B_pad + 365 * C + 140) + P2 * (36 * C) + 940 * C) +
        3 * C + 5 + 4 * C =
        (2 * (P2 * ((W + 4) * (70 * C))) +
          P2 * (u * (4 * B_pad + 4 * B_pad + 365 * C + 140) + P2 * (36 * C) + 940 * C)) +
        (3 * C + 5 + 4 * C) := by ac_rfl
    have hsum := Nat.add_le_add (Nat.add_le_add hside hP2br) htail
    have hre2 : 1120 * C * (u * u * u * u) +
        (16 * (u * u * u) * B_in + (2834 * C + 360) * (u * u * u * u)) +
        (7 * C + 5) * (u * u * u * u) =
        16 * (u * u * u) * B_in + (1120 * C + (2834 * C + 360) + (7 * C + 5)) * (u * u * u * u) := by
      calc _ = 16 * (u * u * u) * B_in + (1120 * C * (u * u * u * u) +
            (2834 * C + 360) * (u * u * u * u) + (7 * C + 5) * (u * u * u * u)) := by ac_rfl
        _ = _ := by rw [← Nat.add_mul, ← Nat.add_mul]
    rw [hre]; exact Nat.le_trans hsum (Nat.le_trans (Nat.le_of_eq hre2)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
  have houter := Nat.mul_le_mul_left (u * u) hbit
  rw [Nat.mul_add (u * u) (16 * (u * u * u) * B_in)] at houter
  have hpow5 : (u * u) * (16 * (u * u * u) * B_in) = 16 * (u ^ 5) * B_in := by
    have hp : u ^ 5 = u * u * (u * u * u) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
    rw [hp]; ac_rfl
  have hpow6 : (u * u) * ((3965 * C + 365) * (u * u * u * u)) = (3965 * C + 365) * (u ^ 6) := by
    have hp : u ^ 6 = (u * u) * (u * u * u * u) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
    rw [hp]; ac_rfl
  rw [hpow5, hpow6] at houter
  have hslope : 16 * (u ^ 5) * B_in ≤ 17 * (u ^ 5) * B_in :=
    Nat.mul_le_mul_right B_in (Nat.mul_le_mul_right (u ^ 5) (by omega))
  have hconst : (3965 * C + 365) * (u ^ 6) + C ≤ (4500 * C + 901) * (u ^ 6) := by
    have hsum := Nat.add_le_add (Nat.le_refl ((3965 * C + 365) * (u ^ 6))) (Nat.le_mul_of_pos_right C hpos6)
    rw [← Nat.add_mul] at hsum; exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans (Nat.add_le_add_right houter C)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.add_le_add hslope hconst))

private theorem eqB_congr_arith (W B_in : ℕ) :
    (let B_pad := B_in + W * (5 * coreC) + coreC + 5
     let B_bit := 4 * (W + 1) * (4 * B_pad + 315 * coreC + 30) +
       2 * ((W + 1) * (130 * coreC)) + 3 * coreC + 5
     2 * (B_bit + 4 * coreC) + coreC ≤
       51 * (W + 1) * B_in + (3500 * coreC + 801) * ((W + 1) * (W + 1))) := by
  dsimp only; generalize coreC = C; set u := W + 1; set B_pad := B_in + W * (5 * C) + C + 5
  have hpos : 1 ≤ u := Nat.succ_pos W
  have hpos2 : 1 ≤ u * u := Nat.mul_pos hpos hpos
  have hu2 : u ≤ u * u := Nat.le_mul_of_pos_right u hpos
  have hBpad : B_pad ≤ B_in + u * (5 * C + 5) := by
    dsimp only [B_pad, u]; rw [Nat.succ_mul W (5 * C + 5)]
    have hm := Nat.mul_le_mul_left W (show 5 * C ≤ 5 * C + 5 by omega); omega
  have h4B : 4 * B_pad + 315 * C + 30 ≤ 4 * B_in + (335 * C + 50) * u := by
    have hm := Nat.mul_le_mul_left 4 hBpad; rw [Nat.mul_add 4 B_in] at hm
    have h4u : 4 * (u * (5 * C + 5)) = (20 * C + 20) * u := by
      calc _ = 4 * (5 * C + 5) * u := by ac_rfl
        _ = _ := congrArg (· * u) (by omega)
    rw [h4u] at hm
    have hc1 := Nat.le_mul_of_pos_right (315 * C + 30) hpos
    have hsum : (20 * C + 20) * u + (315 * C + 30) * u = (335 * C + 50) * u := by
      rw [← Nat.add_mul]; exact congrArg (· * u) (by omega)
    omega
  have hmain : 2 * (4 * u * (4 * B_pad + 315 * C + 30)) ≤ 32 * u * B_in + (2680 * C + 400) * (u * u) := by
    have hm := Nat.mul_le_mul_left (8 * u) h4B
    rw [Nat.mul_add (8 * u) (4 * B_in)] at hm
    have e1 : 8 * u * (4 * B_in) = 32 * u * B_in := by
      calc _ = 8 * 4 * u * B_in := by ac_rfl
        _ = _ := rfl
    have e2 : 8 * u * ((335 * C + 50) * u) = (2680 * C + 400) * (u * u) := by
      calc _ = 8 * (335 * C + 50) * (u * u) := by ac_rfl
        _ = _ := congrArg (· * (u * u)) (by omega)
    have hr2 : 2 * (4 * u * (4 * B_pad + 315 * C + 30)) = 8 * u * (4 * B_pad + 315 * C + 30) := by
      calc _ = 2 * 4 * u * (4 * B_pad + 315 * C + 30) := by ac_rfl
        _ = _ := rfl
    rw [e1, e2] at hm; rw [hr2]; exact hm
  have hside : 2 * (2 * (u * (130 * C))) ≤ (520 * C) * (u * u) := by
    have heq : 2 * (2 * (u * (130 * C))) = (520 * C) * u := by
      calc _ = 2 * 2 * (130 * C) * u := by ac_rfl
        _ = _ := congrArg (· * u) (by omega)
    rw [heq]; exact Nat.mul_le_mul_left (520 * C) hu2
  have htail : 2 * (3 * C + 5 + 4 * C) + C ≤ (15 * C + 10) * (u * u) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (15 * C + 10) hpos2)
  have hre : 2 * (4 * u * (4 * B_pad + 315 * C + 30) + 2 * (u * (130 * C)) + 3 * C + 5 + 4 * C) + C =
      2 * (4 * u * (4 * B_pad + 315 * C + 30)) + 2 * (2 * (u * (130 * C))) + (2 * (3 * C + 5 + 4 * C) + C) := by
    have hi : 4 * u * (4 * B_pad + 315 * C + 30) + 2 * (u * (130 * C)) + 3 * C + 5 + 4 * C =
        (4 * u * (4 * B_pad + 315 * C + 30) + 2 * (u * (130 * C))) + (3 * C + 5 + 4 * C) := by ac_rfl
    rw [hi, Nat.mul_add 2, Nat.mul_add 2]; ac_rfl
  have hsum := Nat.add_le_add (Nat.add_le_add hmain hside) htail
  have hslope : 32 * u * B_in ≤ 51 * u * B_in := Nat.mul_le_mul_right B_in (Nat.mul_le_mul_right u (by omega))
  have hre2 : 32 * u * B_in + (2680 * C + 400) * (u * u) + 520 * C * (u * u) + (15 * C + 10) * (u * u) =
      32 * u * B_in + ((2680 * C + 400) + 520 * C + (15 * C + 10)) * (u * u) := by
    calc _ = 32 * u * B_in + ((2680 * C + 400) * (u * u) + 520 * C * (u * u) + (15 * C + 10) * (u * u)) := by ac_rfl
      _ = _ := by rw [← Nat.add_mul, ← Nat.add_mul]
  rw [hre]; exact Nat.le_trans hsum (Nat.le_trans (Nat.le_of_eq hre2)
    (Nat.add_le_add hslope (Nat.mul_le_mul_right (u * u) (by omega))))

private theorem leB_congr_arith (W B_in : ℕ) :
    (let B_pad := B_in + W * (5 * coreC) + coreC + 5
     let B_bit := 4 * (W + 1) * (3 * B_pad + 3 * B_pad + 280 * coreC + 60) +
       2 * ((W + 1) * (200 * coreC)) + 3 * coreC + 5
     2 * (B_bit + 4 * coreC) + coreC ≤
       51 * (W + 1) * B_in + (3500 * coreC + 801) * ((W + 1) * (W + 1))) := by
  dsimp only; generalize coreC = C; set u := W + 1; set B_pad := B_in + W * (5 * C) + C + 5
  have hpos : 1 ≤ u := Nat.succ_pos W
  have hpos2 : 1 ≤ u * u := Nat.mul_pos hpos hpos
  have hu2 : u ≤ u * u := Nat.le_mul_of_pos_right u hpos
  have hBpad : B_pad ≤ B_in + u * (5 * C + 5) := by
    dsimp only [B_pad, u]; rw [Nat.succ_mul W (5 * C + 5)]
    have hm := Nat.mul_le_mul_left W (show 5 * C ≤ 5 * C + 5 by omega); omega
  have h6B : 3 * B_pad + 3 * B_pad + 280 * C + 60 ≤ 6 * B_in + (310 * C + 90) * u := by
    have hm := Nat.mul_le_mul_left 6 hBpad; rw [Nat.mul_add 6 B_in] at hm
    have h6u : 6 * (u * (5 * C + 5)) = (30 * C + 30) * u := by
      calc _ = 6 * (5 * C + 5) * u := by ac_rfl
        _ = _ := congrArg (· * u) (by omega)
    rw [h6u] at hm
    have hc1 := Nat.le_mul_of_pos_right (280 * C + 60) hpos
    have hsum : (30 * C + 30) * u + (280 * C + 60) * u = (310 * C + 90) * u := by
      rw [← Nat.add_mul]; exact congrArg (· * u) (by omega)
    omega
  have hmain : 2 * (4 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60)) ≤
      48 * u * B_in + (2480 * C + 720) * (u * u) := by
    have hm := Nat.mul_le_mul_left (8 * u) h6B
    rw [Nat.mul_add (8 * u) (6 * B_in)] at hm
    have e1 : 8 * u * (6 * B_in) = 48 * u * B_in := by
      calc _ = 8 * 6 * u * B_in := by ac_rfl
        _ = _ := rfl
    have e2 : 8 * u * ((310 * C + 90) * u) = (2480 * C + 720) * (u * u) := by
      calc _ = 8 * (310 * C + 90) * (u * u) := by ac_rfl
        _ = _ := congrArg (· * (u * u)) (by omega)
    have hr2 : 2 * (4 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60)) =
        8 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60) := by
      calc _ = 2 * 4 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60) := by ac_rfl
        _ = _ := rfl
    rw [e1, e2] at hm; rw [hr2]; exact hm
  have hside : 2 * (2 * (u * (200 * C))) ≤ (800 * C) * (u * u) := by
    have heq : 2 * (2 * (u * (200 * C))) = (800 * C) * u := by
      calc _ = 2 * 2 * (200 * C) * u := by ac_rfl
        _ = _ := congrArg (· * u) (by omega)
    rw [heq]; exact Nat.mul_le_mul_left (800 * C) hu2
  have htail : 2 * (3 * C + 5 + 4 * C) + C ≤ (15 * C + 10) * (u * u) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (15 * C + 10) hpos2)
  have hre : 2 * (4 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60) + 2 * (u * (200 * C)) + 3 * C + 5 + 4 * C) + C =
      2 * (4 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60)) + 2 * (2 * (u * (200 * C))) +
      (2 * (3 * C + 5 + 4 * C) + C) := by
    have hi : 4 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60) + 2 * (u * (200 * C)) + 3 * C + 5 + 4 * C =
        (4 * u * (3 * B_pad + 3 * B_pad + 280 * C + 60) + 2 * (u * (200 * C))) + (3 * C + 5 + 4 * C) := by ac_rfl
    rw [hi, Nat.mul_add 2, Nat.mul_add 2]; ac_rfl
  have hsum := Nat.add_le_add (Nat.add_le_add hmain hside) htail
  have hslope : 48 * u * B_in ≤ 51 * u * B_in := Nat.mul_le_mul_right B_in (Nat.mul_le_mul_right u (by omega))
  have hre2 : 48 * u * B_in + (2480 * C + 720) * (u * u) + 800 * C * (u * u) + (15 * C + 10) * (u * u) =
      48 * u * B_in + ((2480 * C + 720) + 800 * C + (15 * C + 10)) * (u * u) := by
    calc _ = 48 * u * B_in + ((2480 * C + 720) * (u * u) + 800 * C * (u * u) + (15 * C + 10) * (u * u)) := by ac_rfl
      _ = _ := by rw [← Nat.add_mul, ← Nat.add_mul]
  rw [hre]; exact Nat.le_trans hsum (Nat.le_trans (Nat.le_of_eq hre2)
    (Nat.add_le_add hslope (Nat.mul_le_mul_right (u * u) (by omega))))

private theorem comp_congr_arith
    {B_in pOutV g1V g2V pMidV ShsV KhsV wOutMax gLenMax : ℕ}
    (hOutMax : wOutMax ≤ pOutV) (hgLen : gLenMax ≤ pOutV) (hpOut : 1 ≤ pOutV) :
    (let B_mid := (pMidV * ShsV) * B_in + (pMidV * KhsV + (12 * coreC + 9) * (pMidV * pMidV))
     wOutMax * (g1V * B_mid + g2V + gLenMax * (5 * coreC) + 5 * coreC + 5) + coreC ≤
       ((pOutV * g1V) * (pMidV * ShsV)) * B_in +
         ((pOutV * g1V) * (pMidV * KhsV + (12 * coreC + 9) * (pMidV * pMidV)) +
           (pOutV * g2V + (12 * coreC + 11) * (pOutV * pOutV)))) := by
  dsimp only; generalize coreC = C
  have hpos2 : 1 ≤ pOutV * pOutV := Nat.mul_pos hpOut hpOut
  have htail : pOutV * (pOutV * (5 * C) + pOutV * (5 * C + 5)) + C ≤ (12 * C + 11) * (pOutV * pOutV) := by
    have h1 : pOutV * (pOutV * (5 * C) + pOutV * (5 * C + 5)) = (10 * C + 5) * (pOutV * pOutV) := by
      rw [Nat.mul_add pOutV]
      have e1 : pOutV * (pOutV * (5 * C)) = (5 * C) * (pOutV * pOutV) := by ac_rfl
      have e2 : pOutV * (pOutV * (5 * C + 5)) = (5 * C + 5) * (pOutV * pOutV) := by ac_rfl
      rw [e1, e2, ← Nat.add_mul]; exact congrArg (· * (pOutV * pOutV)) (by omega)
    rw [h1]
    have hsum := Nat.add_le_add (le_refl ((10 * C + 5) * (pOutV * pOutV))) (Nat.le_mul_of_pos_right C hpos2)
    rw [← Nat.add_mul] at hsum; exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  set B_mid := (pMidV * ShsV) * B_in + (pMidV * KhsV + (12 * C + 9) * (pMidV * pMidV))
  have hre : g1V * B_mid + g2V + gLenMax * (5 * C) + 5 * C + 5 =
      (g1V * B_mid + g2V) + (gLenMax * (5 * C) + 5 * C + 5) := by ac_rfl
  have htop := Nat.mul_le_mul hOutMax (Nat.add_le_add_left
    (show gLenMax * (5 * C) + 5 * C + 5 ≤ pOutV * (5 * C) + pOutV * (5 * C + 5) by
      have h1 := Nat.mul_le_mul_right (5 * C) hgLen
      have h2 := Nat.le_mul_of_pos_left (5 * C + 5) hpOut; omega) (g1V * B_mid + g2V))
  have hexp : pOutV * (g1V * B_mid + g2V + (pOutV * (5 * C) + pOutV * (5 * C + 5))) + C =
      ((pOutV * g1V) * (pMidV * ShsV)) * B_in +
        ((pOutV * g1V) * (pMidV * KhsV + (12 * C + 9) * (pMidV * pMidV)) +
          (pOutV * g2V + (pOutV * (pOutV * (5 * C) + pOutV * (5 * C + 5)) + C))) := by
    rw [Nat.mul_add pOutV (g1V * B_mid + g2V), Nat.mul_add pOutV (g1V * B_mid) g2V]
    dsimp only [B_mid]
    rw [Nat.mul_add g1V ((pMidV * ShsV) * B_in), Nat.mul_add pOutV (g1V * ((pMidV * ShsV) * B_in))]
    have e1 : pOutV * (g1V * (pMidV * ShsV * B_in)) = pOutV * g1V * (pMidV * ShsV) * B_in := by ac_rfl
    have e2 : pOutV * (g1V * (pMidV * KhsV + (12 * C + 9) * (pMidV * pMidV))) =
        pOutV * g1V * (pMidV * KhsV + (12 * C + 9) * (pMidV * pMidV)) := by ac_rfl
    rw [e1, e2]; ac_rfl
  rw [hre]; exact Nat.le_trans (Nat.add_le_add_right htop C)
    (Nat.le_trans (Nat.le_of_eq hexp) (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left htail _) _) _))

private theorem lrn_flip_arith (S_tot K_body P_out : PolyBound) (w₁ B_in : ℕ) :
    S_tot.eval w₁ * (B_in + w₁ * (24 * coreC) + 3 * coreC + 1) + K_body.eval w₁ +
        P_out.eval w₁ * (24 * coreC) + 3 * coreC + 1 ≤
      S_tot.eval w₁ * B_in +
        (K_body.add ((S_tot.mul (pScale (28 * coreC + 5) pId)).add
          (pScale (28 * coreC + 5) P_out))).eval w₁ := by
  generalize coreC = C
  have h1 : w₁ * (24 * C) + 3 * C + 1 ≤ (pScale (28 * C + 5) pId).eval w₁ := by
    dsimp only [pScale, pId]; rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id,
      Nat.mul_succ (28 * C + 6) w₁]
    have hmul := Nat.mul_le_mul_right w₁ (show 24 * C ≤ 28 * C + 6 by omega)
    rw [Nat.mul_comm w₁ (24 * C)]; omega
  have h2 : P_out.eval w₁ * (24 * C) + 3 * C + 1 ≤ (pScale (28 * C + 5) P_out).eval w₁ := by
    dsimp only [pScale]; rw [PolyBound.eval_mul, PolyBound.eval_const]
    have hpos := P_out.eval_pos w₁
    have hc : 3 * C + 1 ≤ (3 * C + 1) * P_out.eval w₁ := Nat.le_mul_of_pos_right (3 * C + 1) hpos
    have hre : P_out.eval w₁ * (24 * C) + 3 * C + 1 = (24 * C) * P_out.eval w₁ + (3 * C + 1) := by
      rw [Nat.mul_comm (P_out.eval w₁) (24 * C)]; ac_rfl
    rw [hre]
    have hsum := Nat.add_le_add_left hc ((24 * C) * P_out.eval w₁)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right (P_out.eval w₁) (show 24 * C + (3 * C + 1) ≤ 28 * C + 6 by omega))
  have hS : S_tot.eval w₁ * (B_in + w₁ * (24 * C) + 3 * C + 1) ≤
      S_tot.eval w₁ * B_in + (S_tot.mul (pScale (28 * C + 5) pId)).eval w₁ := by
    have hm := Nat.mul_le_mul_left (S_tot.eval w₁) (show B_in + w₁ * (24 * C) + 3 * C + 1 ≤
      B_in + (pScale (28 * C + 5) pId).eval w₁ by omega)
    rw [Nat.mul_add (S_tot.eval w₁) B_in, ← PolyBound.eval_mul] at hm; exact hm
  have ha1 := PolyBound.le_eval_add (S_tot.mul (pScale (28 * C + 5) pId))
    (pScale (28 * C + 5) P_out) w₁
  have ha2 := PolyBound.le_eval_add K_body
    ((S_tot.mul (pScale (28 * C + 5) pId)).add (pScale (28 * C + 5) P_out)) w₁
  omega









private theorem proj_half_congr_arith (W B_in : ℕ) :
    (W + 1) * (B_in + W * (5 * coreC) + coreC + 5 + 4 * coreC) + coreC ≤
      (W + 1) * B_in + (15 * coreC + 11) * ((W + 1) * (W + 1)) := by
  generalize coreC = C
  have hpos : 1 ≤ (W + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
  have h1 : W * (5 * C) + 5 * C + 5 ≤ (W + 1) * (6 * C + 5) := by
    rw [Nat.succ_mul W (6 * C + 5)]
    have := Nat.mul_le_mul_left W (show 5 * C ≤ 6 * C + 5 by omega); omega
  have h2 : (W + 1) * (W * (5 * C) + 5 * C + 5) ≤ (6 * C + 5) * ((W + 1) * (W + 1)) := by
    have hm := Nat.mul_le_mul_left (W + 1) h1
    have he : (W + 1) * ((W + 1) * (6 * C + 5)) = (6 * C + 5) * ((W + 1) * (W + 1)) := by ac_rfl
    rw [← he]; exact hm
  have h3 : (6 * C + 5) * ((W + 1) * (W + 1)) + C ≤ (15 * C + 11) * ((W + 1) * (W + 1)) := by
    have hsum := Nat.add_le_add (le_refl ((6 * C + 5) * ((W + 1) * (W + 1))))
      (Nat.le_mul_of_pos_right C hpos)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum
      (Nat.mul_le_mul_right ((W + 1) * (W + 1)) (show 6 * C + 5 + C ≤ 15 * C + 11 by omega))
  have heq : (W + 1) * (B_in + W * (5 * C) + C + 5 + 4 * C) + C =
      (W + 1) * B_in + ((W + 1) * (W * (5 * C) + 5 * C + 5) + C) := by
    have hi : B_in + W * (5 * C) + C + 5 + 4 * C = B_in + (W * (5 * C) + 5 * C + 5) := by omega
    rw [hi, Nat.mul_add (W + 1) B_in]; omega
  rw [heq]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right h2 C) h3) _

private theorem comp_mid_arith {B_in wMidMax pMidV lenMax sj kj ShsV KhsV : ℕ}
    (hMW : wMidMax ≤ pMidV) (hLW : lenMax ≤ pMidV) (hsj : sj ≤ ShsV) (hkj : kj ≤ KhsV)
    (hpos : 1 ≤ pMidV) :
    wMidMax * ((sj * B_in + kj) + lenMax * (5 * coreC) + 5 * coreC + 5) + coreC ≤
      (pMidV * ShsV) * B_in + (pMidV * KhsV + (12 * coreC + 9) * (pMidV * pMidV)) := by
  generalize coreC = C
  have hpos2 : 1 ≤ pMidV * pMidV := Nat.mul_pos hpos hpos
  have hinner : (sj * B_in + kj) + lenMax * (5 * C) + 5 * C + 5 ≤
      ShsV * B_in + KhsV + (pMidV * (5 * C) + pMidV * (5 * C + 5)) := by
    have h1 := Nat.mul_le_mul_right B_in hsj
    have h2 := Nat.mul_le_mul_right (5 * C) hLW
    have h3 := Nat.le_mul_of_pos_left (5 * C + 5) hpos
    omega
  have htop := Nat.mul_le_mul hMW hinner
  have hexp : pMidV * (ShsV * B_in + KhsV + (pMidV * (5 * C) + pMidV * (5 * C + 5))) =
      (pMidV * ShsV) * B_in + (pMidV * KhsV + (10 * C + 5) * (pMidV * pMidV)) := by
    rw [Nat.mul_add pMidV (ShsV * B_in + KhsV), Nat.mul_add pMidV (ShsV * B_in) KhsV,
      Nat.mul_add pMidV (pMidV * (5 * C))]
    have e1 : pMidV * (ShsV * B_in) = (pMidV * ShsV) * B_in := by ac_rfl
    have e2 : pMidV * (pMidV * (5 * C)) = (5 * C) * (pMidV * pMidV) := by ac_rfl
    have e3 : pMidV * (pMidV * (5 * C + 5)) = (5 * C + 5) * (pMidV * pMidV) := by ac_rfl
    rw [e1, e2, e3, ← Nat.add_mul]
    have ec : 5 * C + (5 * C + 5) = 10 * C + 5 := by omega
    rw [ec, Nat.add_assoc]
  have htail : (10 * C + 5) * (pMidV * pMidV) + C ≤ (12 * C + 9) * (pMidV * pMidV) := by
    have hsum := Nat.add_le_add (le_refl ((10 * C + 5) * (pMidV * pMidV)))
      (Nat.le_mul_of_pos_right C hpos2)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum
      (Nat.mul_le_mul_right (pMidV * pMidV) (show 10 * C + 5 + C ≤ 12 * C + 9 by omega))
  rw [hexp] at htop
  have hfin := Nat.add_le_add_right htop C
  rw [Nat.add_assoc ((pMidV * ShsV) * B_in), Nat.add_assoc (pMidV * KhsV)] at hfin
  exact Nat.le_trans hfin (Nat.add_le_add_left (Nat.add_le_add_left htail _) _)

private def efFuncCongr_zero {k' M : ℕ} (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (k' * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (k' * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit (.zero k') w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit (.zero k') w₂).gates inF₂ inNeg₂ g₂) (B_in : ℕ) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit (.zero k') w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit (.zero k') w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope (.zero k')).eval (max w₁ w₂) * B_in +
        (funcCongrBase (.zero k')).eval (max w₁ w₂)) :=
  let hsp1 := (pv1FuncCircuit_hasGates (.zero k') w₁ h₁).down
  let hsp2 := (pv1FuncCircuit_hasGates (.zero k') w₂ h₂).down
  let hbit : ∀ j : ℕ, j < max ((lenPoly (.zero k')).eval w₁) ((lenPoly (.zero k')).eval w₂) →
      EF0 hyps (fregeIff
        (vecPadF (outVecF (pv1FuncCircuit (.zero k') w₁) inF₁ inNeg₁ g₁) j)
        (vecPadF (outVecF (pv1FuncCircuit (.zero k') w₂) inF₂ inNeg₂ g₂) j)) coreC := fun j _ =>
    let e1 : vecPadF (outVecF (pv1FuncCircuit (.zero k') w₁) inF₁ inNeg₁ g₁) j =
        FregeFormula.falsum :=
      if hj : j < (lenPoly (.zero k')).eval w₁ then by
        dsimp only [vecPadF]; rw [dite_eq_left hj, hsp1 ⟨j, hj⟩]
      else vecPadF_eq_falsum _ (Nat.le_of_not_lt hj)
    let e2 : vecPadF (outVecF (pv1FuncCircuit (.zero k') w₂) inF₂ inNeg₂ g₂) j =
        FregeFormula.falsum :=
      if hj : j < (lenPoly (.zero k')).eval w₂ then by
        dsimp only [vecPadF]; rw [dite_eq_left hj, hsp2 ⟨j, hj⟩]
      else vecPadF_eq_falsum _ (Nat.le_of_not_lt hj)
    EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by rw [e1, e2])
  EF0.le (by
    have hlen1 : (lenPoly (.zero k' : PV1Func false k')).eval w₁ = 1 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hlen2 : (lenPoly (.zero k' : PV1Func false k')).eval w₂ = 1 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hs : (funcCongrSlope (.zero k')).eval (max w₁ w₂) = 1 := by
      dsimp only [funcCongrSlope, funcCongrPoly]; rw [PolyBound.eval_const]
    have hb : (funcCongrBase (.zero k')).eval (max w₁ w₂) = (10 * coreC + 1) * (max w₁ w₂ + 1) := by
      dsimp only [funcCongrBase, funcCongrPoly, pId]
      rw [eval_pScale, PolyBound.eval_id]
    rw [hlen1, hlen2, Nat.max_self, hs, hb]
    generalize coreC = C
    have hmul := Nat.le_mul_of_pos_right (10 * C + 1) (show 0 < max w₁ w₂ + 1 by omega)
    omega) (EF0.vecEqFormula_of_padEq hbit)

private def efFuncCongr_proj {k M : ℕ} (i : Fin k) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (k * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (k * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit (.proj i) w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit (.proj i) w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit (.proj i) w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit (.proj i) w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope (.proj i)).eval (max w₁ w₂) * B_in +
        (funcCongrBase (.proj i)).eval (max w₁ w₂)) :=
  let hsp1 := (pv1FuncCircuit_hasGates (.proj i) w₁ h₁).down
  let hsp2 := (pv1FuncCircuit_hasGates (.proj i) w₂ h₂).down
  let hbit : ∀ j : ℕ, j < max ((lenPoly (.proj i)).eval w₁) ((lenPoly (.proj i)).eval w₂) →
      EF0 hyps (fregeIff
        (vecPadF (outVecF (pv1FuncCircuit (.proj i) w₁) inF₁ inNeg₁ g₁) j)
        (vecPadF (outVecF (pv1FuncCircuit (.proj i) w₂) inF₂ inNeg₂ g₂) j))
        (B_in + max w₁ w₂ * (5 * coreC) + coreC + 5) := fun j _ =>
    have hlen1 : (lenPoly (.proj i : PV1Func false k)).eval w₁ = w₁ + 1 := by
      simp only [lenPoly, PolyBound.eval_id]
    have hlen2 : (lenPoly (.proj i : PV1Func false k)).eval w₂ = w₂ + 1 := by
      simp only [lenPoly, PolyBound.eval_id]
    have he1 := vecPadF_eq_of_eq_vecPadF _ _ hsp1 (by omega) j
    have he2 := vecPadF_eq_of_eq_vecPadF _ _ hsp2 (by omega) j
    EF0.retype _ (EF0.vecEqFormula_to_padEq h_in j) (by rw [he1, he2])
  EF0.le (by
    have hlen1 : (lenPoly (.proj i : PV1Func false k)).eval w₁ = w₁ + 1 := by
      simp only [lenPoly, PolyBound.eval_id]
    have hlen2 : (lenPoly (.proj i : PV1Func false k)).eval w₂ = w₂ + 1 := by
      simp only [lenPoly, PolyBound.eval_id]
    have hs : (funcCongrSlope (.proj i)).eval (max w₁ w₂) = max w₁ w₂ + 1 := by
      dsimp only [funcCongrSlope, funcCongrPoly, pId]; rw [PolyBound.eval_id]
    have hb : (funcCongrBase (.proj i)).eval (max w₁ w₂) =
        (15 * coreC + 11) * ((max w₁ w₂ + 1) * (max w₁ w₂ + 1)) := by
      dsimp only [funcCongrBase, funcCongrPoly, pId2, pId]
      rw [eval_pScale_add, PolyBound.eval_mul, PolyBound.eval_id]
    rw [hlen1, hlen2, show max (w₁ + 1) (w₂ + 1) = max w₁ w₂ + 1 by omega, hs, hb]
    exact proj_half_congr_arith (max w₁ w₂) B_in) (EF0.vecEqFormula_of_padEq hbit)

private def efFuncCongr_half {M : ℕ} (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (1 * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (1 * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit .half w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit .half w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : EF0 hyps (vecEqFormula (argVecF inF₁ ⟨0, Nat.one_pos⟩)
      (argVecF inF₂ ⟨0, Nat.one_pos⟩)) B_in) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit .half w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit .half w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope .half).eval (max w₁ w₂) * B_in +
        (funcCongrBase .half).eval (max w₁ w₂)) :=
  let hsp1 := (pv1FuncCircuit_hasGates .half w₁ h₁).down
  let hsp2 := (pv1FuncCircuit_hasGates .half w₂ h₂).down
  have hlen1 : (lenPoly (.half : PV1Func false 1)).eval w₁ = w₁ + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hlen2 : (lenPoly (.half : PV1Func false 1)).eval w₂ = w₂ + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  let hbit : ∀ j : ℕ, j < max ((lenPoly .half).eval w₁) ((lenPoly .half).eval w₂) →
      EF0 hyps (fregeIff
        (vecPadF (outVecF (pv1FuncCircuit .half w₁) inF₁ inNeg₁ g₁) j)
        (vecPadF (outVecF (pv1FuncCircuit .half w₂) inF₂ inNeg₂ g₂) j))
        (B_in + max w₁ w₂ * (5 * coreC) + coreC + 5) := fun j _ =>
    have he1 := vecPadF_eq_of_shift1 (outVecF (pv1FuncCircuit .half w₁) inF₁ inNeg₁ g₁)
      (argVecF inF₁ ⟨0, Nat.one_pos⟩) hsp1 (by omega) j
    have he2 := vecPadF_eq_of_shift1 (outVecF (pv1FuncCircuit .half w₂) inF₂ inNeg₂ g₂)
      (argVecF inF₂ ⟨0, Nat.one_pos⟩) hsp2 (by omega) j
    EF0.retype _ (EF0.vecEqFormula_to_padEq h_in (j + 1)) (by rw [he1, he2])
  EF0.le (by
    have hs : (funcCongrSlope .half).eval (max w₁ w₂) = max w₁ w₂ + 1 := by
      dsimp only [funcCongrSlope, funcCongrPoly, pId]; rw [PolyBound.eval_id]
    have hb : (funcCongrBase .half).eval (max w₁ w₂) =
        (15 * coreC + 11) * ((max w₁ w₂ + 1) * (max w₁ w₂ + 1)) := by
      dsimp only [funcCongrBase, funcCongrPoly, pId2, pId]
      rw [eval_pScale_add, PolyBound.eval_mul, PolyBound.eval_id]
    rw [hlen1, hlen2, show max (w₁ + 1) (w₂ + 1) = max w₁ w₂ + 1 by omega, hs, hb]
    exact proj_half_congr_arith (max w₁ w₂) B_in) (EF0.vecEqFormula_of_padEq hbit)

private def efFuncCongr_cond_side {M wa : ℕ} {hyps : List (FregeFormula M)}
    (inFa inNega : Fin (3 * wa) → FregeFormula M) (ga : ℕ → FregeFormula M)
    (hspa : PV1FuncEFSpec .cond wa hyps inFa inNega ga) (j : ℕ) :
    EF0 hyps (fregeIff
      (vecPadF (outVecF (pv1FuncCircuit .cond wa) inFa inNega ga) j)
      (muxF (vecDisjF (argVecF inFa ⟨0, by decide⟩) wa)
        (vecPadF (argVecF inFa ⟨1, by decide⟩) j)
        (vecPadF (argVecF inFa ⟨2, by decide⟩) j)))
      ((wa + 6) * (75 * coreC) + 4 * coreC + 3) :=
  if hj0 : j < wa then
    have hja : j < (lenPoly (.cond : PV1Func false 3)).eval wa := by
      simp only [lenPoly, PolyBound.eval_id]; omega
    have heq1 : vecPadF (outVecF (pv1FuncCircuit .cond wa) inFa inNega ga) j =
        outVecF (pv1FuncCircuit .cond wa) inFa inNega ga ⟨j, hja⟩ := by
      dsimp only [vecPadF]; exact dite_eq_left hja
    have hd0 : (if h : (⟨j, hja⟩ : Fin ((lenPoly .cond).eval wa)).val < wa then
        muxF (vecDisjF (argVecF inFa ⟨0, by decide⟩) wa)
          (argVecF inFa ⟨1, by decide⟩ ⟨↑(⟨j, hja⟩ : Fin ((lenPoly .cond).eval wa)), h⟩)
          (argVecF inFa ⟨2, by decide⟩ ⟨↑(⟨j, hja⟩ : Fin ((lenPoly .cond).eval wa)), h⟩)
        else FregeFormula.falsum) =
        muxF (vecDisjF (argVecF inFa ⟨0, by decide⟩) wa)
          (vecPadF (argVecF inFa ⟨1, by decide⟩) j)
          (vecPadF (argVecF inFa ⟨2, by decide⟩) j) := by
      rw [dite_eq_left hj0]
      congr 1 <;> · dsimp only [vecPadF]; rw [dite_eq_left hj0]
    EF0.le (by generalize coreC = C; omega) (EF0.retype _ (hspa ⟨j, hja⟩) (by rw [heq1, hd0]))
  else
    have hjge : wa ≤ j := Nat.le_of_not_lt hj0
    have hs1 : vecPadF (argVecF inFa ⟨1, by decide⟩) j = FregeFormula.falsum :=
      vecPadF_eq_falsum _ hjge
    have hs2 : vecPadF (argVecF inFa ⟨2, by decide⟩) j = FregeFormula.falsum :=
      vecPadF_eq_falsum _ hjge
    let dm := EF0.iffSymm (efMuxSame hyps (vecDisjF (argVecF inFa ⟨0, by decide⟩) wa)
      FregeFormula.falsum)
    if hja : j < (lenPoly (.cond : PV1Func false 3)).eval wa then
      have hd0 : (if h : (⟨j, hja⟩ : Fin ((lenPoly .cond).eval wa)).val < wa then
          muxF (vecDisjF (argVecF inFa ⟨0, by decide⟩) wa)
            (argVecF inFa ⟨1, by decide⟩ ⟨↑(⟨j, hja⟩ : Fin ((lenPoly .cond).eval wa)), h⟩)
            (argVecF inFa ⟨2, by decide⟩ ⟨↑(⟨j, hja⟩ : Fin ((lenPoly .cond).eval wa)), h⟩)
          else FregeFormula.falsum) = FregeFormula.falsum := dite_eq_right hj0
      let d0' := EF0.retype
        (fregeIff (vecPadF (outVecF (pv1FuncCircuit .cond wa) inFa inNega ga) j)
          FregeFormula.falsum)
        (hspa ⟨j, hja⟩) (by dsimp only [vecPadF]; rw [dite_eq_left hja, hd0])
      EF0.le (by generalize coreC = C; omega) (EF0.retype _ (EF0.iffTrans d0' dm) (by rw [hs1, hs2]))
    else
      EF0.le (by
        generalize coreC = C
        have := Nat.le_mul_of_pos_left (75 * C) (show 0 < wa + 6 by omega); omega)
        (EF0.retype _ dm (by rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hja), hs1, hs2]))

private def efFuncCongr_cond {M : ℕ} (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (3 * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (3 * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit .cond w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit .cond w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin 3, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit .cond w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit .cond w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope .cond).eval (max w₁ w₂) * B_in +
        (funcCongrBase .cond).eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  let hsp1 := pv1FuncCircuit_hasGates .cond w₁ h₁
  let hsp2 := pv1FuncCircuit_hasGates .cond w₂ h₂
  let B_pad := B_in + W * (5 * coreC) + coreC + 5
  let hnz := EF0.vecDisjF_congr_wide
    (fun j _ => EF0.vecEqFormula_to_padEq (h_in ⟨0, by decide⟩) j)
  let hbit : ∀ j : ℕ, j < max ((lenPoly .cond).eval w₁) ((lenPoly .cond).eval w₂) →
      EF0 hyps (fregeIff
        (vecPadF (outVecF (pv1FuncCircuit .cond w₁) inF₁ inNeg₁ g₁) j)
        (vecPadF (outVecF (pv1FuncCircuit .cond w₂) inF₂ inNeg₂ g₂) j))
        (2 * ((W + 1) * (B_pad + 95 * coreC + 15)) + 2 * B_pad +
          2 * ((W + 6) * (75 * coreC) + 4 * coreC + 3) + 80 * coreC + 20) := fun j _ =>
    let s1 := efFuncCongr_cond_side inF₁ inNeg₁ g₁ hsp1 j
    let s2 := efFuncCongr_cond_side inF₂ inNeg₂ g₂ hsp2 j
    let hmux := EF0.muxCongr hnz
      (EF0.vecEqFormula_to_padEq (h_in ⟨1, by decide⟩) j)
      (EF0.vecEqFormula_to_padEq (h_in ⟨2, by decide⟩) j)
    EF0.le (by
      have hm1 := Nat.mul_le_mul_right (75 * coreC) (Nat.add_le_add_right (Nat.le_max_left w₁ w₂) 6)
      have hm2 := Nat.mul_le_mul_right (75 * coreC) (Nat.add_le_add_right (Nat.le_max_right w₁ w₂) 6)
      dsimp only [W, B_pad] at hm1 hm2 ⊢
      generalize coreC = C at hm1 hm2 ⊢
      omega) (EF0.iffTrans (EF0.iffTrans s1 hmux) (EF0.iffSymm s2))
  EF0.le (by
    have hlen1 : (lenPoly (.cond : PV1Func false 3)).eval w₁ = w₁ + 1 := by
      simp only [lenPoly, PolyBound.eval_id]
    have hlen2 : (lenPoly (.cond : PV1Func false 3)).eval w₂ = w₂ + 1 := by
      simp only [lenPoly, PolyBound.eval_id]
    have hs : (funcCongrSlope .cond).eval W = 11 * ((W + 1) * (W + 1)) := by
      dsimp only [funcCongrSlope, funcCongrPoly, pId2, pId]
      rw [eval_pScale, PolyBound.eval_mul, PolyBound.eval_id]
    have hb : (funcCongrBase .cond).eval W =
        (1300 * coreC + 201) * ((W + 1) * (W + 1) * (W + 1)) := by
      dsimp only [funcCongrBase, funcCongrPoly, pId3, pId2, pId]
      rw [eval_pScale_add, PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_id]
    rw [hlen1, hlen2, show max (w₁ + 1) (w₂ + 1) = W + 1 by dsimp only [W]; omega, hs, hb]
    exact cond_congr_arith W B_in) (EF0.vecEqFormula_of_padEq hbit)

private def efFuncCongr_smash_side {M wa : ℕ} {hyps : List (FregeFormula M)}
    (inFa inNega : Fin (2 * wa) → FregeFormula M) (ga : ℕ → FregeFormula M)
    (hspa : PV1FuncEFSpec .smash wa hyps inFa inNega ga) (j : ℕ) :
    EF0 hyps (fregeIff
      (vecPadF (outVecF (pv1FuncCircuit .smash wa) inFa inNega ga) j)
      (smashBitF (argVecF inFa ⟨0, by decide⟩) (argVecF inFa ⟨1, by decide⟩)
        ((wa + 1) * (wa + 1)) j))
      (((wa + 1) * (wa + 1) + 1) * ((wa + 4) * (70 * coreC))) :=
  have hlen : (lenPoly (.smash : PV1Func false 2)).eval wa = (wa + 1) * (wa + 1) := by
    simp only [lenPoly, PolyBound.eval, Nat.one_mul, Nat.pow_two]
  if hj : j < (wa + 1) * (wa + 1) then
    have hjL : j < (lenPoly (.smash : PV1Func false 2)).eval wa := by rw [hlen]; exact hj
    EF0.retype _ (hspa ⟨j, hjL⟩) (by congr 1; dsimp only [vecPadF]; rw [dite_eq_left hjL])
  else
    have hge : (wa + 1) * (wa + 1) ≤ j := Nat.le_of_not_lt hj
    EF0.le (by
      generalize coreC = C
      have hm := Nat.le_mul_of_pos_left (70 * C)
        (Nat.mul_pos (show 0 < (wa + 1) * (wa + 1) + 1 by omega) (show 0 < wa + 4 by omega))
      rw [Nat.mul_assoc] at hm; omega)
      (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
        rw [vecPadF_eq_falsum _ (by omega : (lenPoly (.smash : PV1Func false 2)).eval wa ≤ j),
          smashBitF_ge_eq_falsum _ _ _ _ (Nat.le_refl _) hge]))

private def efFuncCongr_smash {M : ℕ} (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (2 * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (2 * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit .smash w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit .smash w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin 2, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit .smash w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit .smash w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope .smash).eval (max w₁ w₂) * B_in +
        (funcCongrBase .smash).eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  let hsp1 := pv1FuncCircuit_hasGates .smash w₁ h₁
  let hsp2 := pv1FuncCircuit_hasGates .smash w₂ h₂
  let B_pad := B_in + W * (5 * coreC) + coreC + 5
  let hsm := EF0.smashBitF_congr_wide
    (fun j _ => EF0.vecEqFormula_to_padEq (h_in ⟨0, by decide⟩) j)
    (fun j _ => EF0.vecEqFormula_to_padEq (h_in ⟨1, by decide⟩) j)
  let P2 := (W + 1) * (W + 1) + 1
  let B_bit := 2 * (P2 * ((W + 4) * (70 * coreC))) +
    P2 * ((W + 1) * (4 * B_pad + 4 * B_pad + 365 * coreC + 140) + P2 * (36 * coreC) + 940 * coreC) +
    3 * coreC + 5
  let hbit : ∀ j : ℕ, j < max ((lenPoly .smash).eval w₁) ((lenPoly .smash).eval w₂) →
      EF0 hyps (fregeIff
        (vecPadF (outVecF (pv1FuncCircuit .smash w₁) inF₁ inNeg₁ g₁) j)
        (vecPadF (outVecF (pv1FuncCircuit .smash w₂) inF₂ inNeg₂ g₂) j)) B_bit := fun j _ =>
    let s1 := efFuncCongr_smash_side inF₁ inNeg₁ g₁ hsp1 j
    let s2 := efFuncCongr_smash_side inF₂ inNeg₂ g₂ hsp2 j
    EF0.le (by
      have hp1 : (w₁ + 1) * (w₁ + 1) + 1 ≤ P2 :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_max_left w₁ w₂))
          (Nat.succ_le_succ (Nat.le_max_left w₁ w₂))) 1
      have hp2 : (w₂ + 1) * (w₂ + 1) + 1 ≤ P2 :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_max_right w₁ w₂))
          (Nat.succ_le_succ (Nat.le_max_right w₁ w₂))) 1
      have hm1 := Nat.mul_le_mul hp1
        (Nat.mul_le_mul_right (70 * coreC) (Nat.add_le_add_right (Nat.le_max_left w₁ w₂) 4))
      have hm2 := Nat.mul_le_mul hp2
        (Nat.mul_le_mul_right (70 * coreC) (Nat.add_le_add_right (Nat.le_max_right w₁ w₂) 4))
      have hpow : (W + 1) ^ 2 + 1 = P2 := by dsimp only [P2]; rw [Nat.pow_two]
      rw [hpow]
      dsimp only [B_bit, P2, W, B_pad] at hm1 hm2 ⊢
      generalize coreC = C at hm1 hm2 ⊢
      omega) (EF0.iffTrans (EF0.iffTrans s1 (hsm j)) (EF0.iffSymm s2))
  EF0.le (by
    have hlen1 : (lenPoly (.smash : PV1Func false 2)).eval w₁ = (w₁ + 1) * (w₁ + 1) := by
      simp only [lenPoly, PolyBound.eval, Nat.one_mul, Nat.pow_two]
    have hlen2 : (lenPoly (.smash : PV1Func false 2)).eval w₂ = (w₂ + 1) * (w₂ + 1) := by
      simp only [lenPoly, PolyBound.eval, Nat.one_mul, Nat.pow_two]
    have hmax : max ((w₁ + 1) * (w₁ + 1)) ((w₂ + 1) * (w₂ + 1)) = (W + 1) * (W + 1) := by
      rcases Nat.le_total w₁ w₂ with hle | hle
      · have hW : W = w₂ := max_eq_right hle
        rw [hW]; exact max_eq_right (Nat.mul_le_mul (by omega) (by omega))
      · have hW : W = w₁ := max_eq_left hle
        rw [hW]; exact max_eq_left (Nat.mul_le_mul (by omega) (by omega))
    have hs : (funcCongrSlope .smash).eval W = 17 * ((W + 1) ^ 5) := by
      dsimp only [funcCongrSlope, funcCongrPoly, pId5, pId3, pId2, pId]
      rw [eval_pScale, PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_id]
      congr 1; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
    have hb : (funcCongrBase .smash).eval W = (4500 * coreC + 901) * ((W + 1) ^ 6) := by
      dsimp only [funcCongrBase, funcCongrPoly, pId6, pId3, pId2, pId]
      rw [eval_pScale_add, PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_id]
      congr 1
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
    rw [hlen1, hlen2, hmax, hs, hb]
    exact smash_congr_arith W B_in) (EF0.vecEqFormula_of_padEq hbit)

private def efFuncCongr_eqB {M : ℕ} (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (2 * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (2 * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit .eqB w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit .eqB w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin 2, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit .eqB w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit .eqB w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope .eqB).eval (max w₁ w₂) * B_in +
        (funcCongrBase .eqB).eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  let hsp1 := pv1FuncCircuit_hasGates .eqB w₁ h₁
  let hsp2 := pv1FuncCircuit_hasGates .eqB w₂ h₂
  let B_pad := B_in + W * (5 * coreC) + coreC + 5
  let B_bit := 4 * (W + 1) * (4 * B_pad + 315 * coreC + 30) +
    2 * ((W + 1) * (130 * coreC)) + 3 * coreC + 5
  let hcongr := EF0.vecEqFormula_congr_wide
    (fun j _ => EF0.vecEqFormula_to_padEq (h_in ⟨0, by decide⟩) j)
    (fun j _ => EF0.vecEqFormula_to_padEq (h_in ⟨1, by decide⟩) j)
  let hbit : ∀ j : ℕ, j < max ((lenPoly .eqB).eval w₁) ((lenPoly .eqB).eval w₂) →
      EF0 hyps (fregeIff
        (vecPadF (outVecF (pv1FuncCircuit .eqB w₁) inF₁ inNeg₁ g₁) j)
        (vecPadF (outVecF (pv1FuncCircuit .eqB w₂) inF₂ inNeg₂ g₂) j)) B_bit := fun j hj =>
    have hlen1 : (lenPoly (.eqB : PV1Func false 2)).eval w₁ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hlen2 : (lenPoly (.eqB : PV1Func false 2)).eval w₂ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    match j with
    | 0 =>
        have h0₁ : vecPadF (outVecF (pv1FuncCircuit .eqB w₁) inF₁ inNeg₁ g₁) 0 =
            outVecF (pv1FuncCircuit .eqB w₁) inF₁ inNeg₁ g₁ ⟨0, by rw [hlen1]; omega⟩ := by
          dsimp only [vecPadF]; exact dite_eq_left (by rw [hlen1]; omega)
        have h0₂ : vecPadF (outVecF (pv1FuncCircuit .eqB w₂) inF₂ inNeg₂ g₂) 0 =
            outVecF (pv1FuncCircuit .eqB w₂) inF₂ inNeg₂ g₂ ⟨0, by rw [hlen2]; omega⟩ := by
          dsimp only [vecPadF]; exact dite_eq_left (by rw [hlen2]; omega)
        EF0.le (by
          have hw12sum : w₁ + w₁ + w₂ + w₂ + 1 ≤ 4 * (W + 1) := by dsimp only [W]; omega
          have hmul := Nat.mul_le_mul_right (2 * B_pad + 2 * B_pad + 315 * coreC + 30) hw12sum
          have hs1 := Nat.mul_le_mul_right (130 * coreC)
            (Nat.add_le_add_right (Nat.le_max_left w₁ w₂) 1)
          have hs2 := Nat.mul_le_mul_right (130 * coreC)
            (Nat.add_le_add_right (Nat.le_max_right w₁ w₂) 1)
          have h4 : 2 * B_pad + 2 * B_pad = 4 * B_pad := by omega
          rw [h4] at hmul ⊢
          dsimp only [B_bit, W, B_pad] at hmul hs1 hs2 ⊢
          generalize coreC = C at hmul hs1 hs2 ⊢
          omega) (EF0.retype _ (EF0.iffTrans (EF0.iffTrans hsp1.1 hcongr) (EF0.iffSymm hsp2.1))
            (by rw [h0₁, h0₂]))
    | j' + 1 =>
        have hj1 : j' = 0 := by rw [hlen1, hlen2, Nat.max_self] at hj; omega
        have h1₁ : vecPadF (outVecF (pv1FuncCircuit .eqB w₁) inF₁ inNeg₁ g₁) (j' + 1) =
            FregeFormula.falsum := by
          subst hj1; dsimp only [vecPadF]; rw [dite_eq_left (by rw [hlen1]; omega)]; exact hsp1.2
        have h1₂ : vecPadF (outVecF (pv1FuncCircuit .eqB w₂) inF₂ inNeg₂ g₂) (j' + 1) =
            FregeFormula.falsum := by
          subst hj1; dsimp only [vecPadF]; rw [dite_eq_left (by rw [hlen2]; omega)]; exact hsp2.2
        EF0.le (by dsimp only [B_bit]; generalize coreC = C; omega)
          (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by rw [h1₁, h1₂]))
  EF0.le (by
    have hlen1 : (lenPoly (.eqB : PV1Func false 2)).eval w₁ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hlen2 : (lenPoly (.eqB : PV1Func false 2)).eval w₂ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hs : (funcCongrSlope .eqB).eval W = 51 * (W + 1) := by
      dsimp only [funcCongrSlope, funcCongrPoly, pId]; rw [eval_pScale, PolyBound.eval_id]
    have hb : (funcCongrBase .eqB).eval W = (3500 * coreC + 801) * ((W + 1) * (W + 1)) := by
      dsimp only [funcCongrBase, funcCongrPoly, pId2, pId]
      rw [eval_pScale_add, PolyBound.eval_mul, PolyBound.eval_id]
    rw [hlen1, hlen2, Nat.max_self, hs, hb]
    exact eqB_congr_arith W B_in) (EF0.vecEqFormula_of_padEq hbit)

private def efFuncCongr_leB {M : ℕ} (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (2 * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (2 * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit .leB w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit .leB w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin 2, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit .leB w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit .leB w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope .leB).eval (max w₁ w₂) * B_in +
        (funcCongrBase .leB).eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  let hsp1 := pv1FuncCircuit_hasGates .leB w₁ h₁
  let hsp2 := pv1FuncCircuit_hasGates .leB w₂ h₂
  let B_pad := B_in + W * (5 * coreC) + coreC + 5
  let B_bit := 4 * (W + 1) * (3 * B_pad + 3 * B_pad + 280 * coreC + 60) +
    2 * ((W + 1) * (200 * coreC)) + 3 * coreC + 5
  let hcongr := EF0.retype _
    (EF0.vecLeF_congr_wide
      (fun j _ => EF0.vecEqFormula_to_padEq (h_in ⟨0, by decide⟩) j)
      (fun j _ => EF0.vecEqFormula_to_padEq (h_in ⟨1, by decide⟩) j))
    (by rw [Nat.max_self, Nat.max_self])
  let hbit : ∀ j : ℕ, j < max ((lenPoly .leB).eval w₁) ((lenPoly .leB).eval w₂) →
      EF0 hyps (fregeIff
        (vecPadF (outVecF (pv1FuncCircuit .leB w₁) inF₁ inNeg₁ g₁) j)
        (vecPadF (outVecF (pv1FuncCircuit .leB w₂) inF₂ inNeg₂ g₂) j)) B_bit := fun j hj =>
    have hlen1 : (lenPoly (.leB : PV1Func false 2)).eval w₁ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hlen2 : (lenPoly (.leB : PV1Func false 2)).eval w₂ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    match j with
    | 0 =>
        have h0₁ : vecPadF (outVecF (pv1FuncCircuit .leB w₁) inF₁ inNeg₁ g₁) 0 =
            outVecF (pv1FuncCircuit .leB w₁) inF₁ inNeg₁ g₁ ⟨0, by rw [hlen1]; omega⟩ := by
          dsimp only [vecPadF]; exact dite_eq_left (by rw [hlen1]; omega)
        have h0₂ : vecPadF (outVecF (pv1FuncCircuit .leB w₂) inF₂ inNeg₂ g₂) 0 =
            outVecF (pv1FuncCircuit .leB w₂) inF₂ inNeg₂ g₂ ⟨0, by rw [hlen2]; omega⟩ := by
          dsimp only [vecPadF]; exact dite_eq_left (by rw [hlen2]; omega)
        EF0.le (by
          have hw12sum : w₁ + w₁ + w₂ + w₂ + 1 ≤ 4 * (W + 1) := by dsimp only [W]; omega
          have hmul := Nat.mul_le_mul_right (3 * B_pad + 3 * B_pad + 280 * coreC + 60) hw12sum
          have hs1 := Nat.mul_le_mul_right (200 * coreC)
            (Nat.add_le_add_right (Nat.le_max_left w₁ w₂) 1)
          have hs2 := Nat.mul_le_mul_right (200 * coreC)
            (Nat.add_le_add_right (Nat.le_max_right w₁ w₂) 1)
          dsimp only [B_bit, W, B_pad] at hmul hs1 hs2 ⊢
          generalize coreC = C at hmul hs1 hs2 ⊢
          omega) (EF0.retype _ (EF0.iffTrans (EF0.iffTrans hsp1.1 hcongr) (EF0.iffSymm hsp2.1))
            (by rw [h0₁, h0₂]))
    | j' + 1 =>
        have hj1 : j' = 0 := by rw [hlen1, hlen2, Nat.max_self] at hj; omega
        have h1₁ : vecPadF (outVecF (pv1FuncCircuit .leB w₁) inF₁ inNeg₁ g₁) (j' + 1) =
            FregeFormula.falsum := by
          subst hj1; dsimp only [vecPadF]; rw [dite_eq_left (by rw [hlen1]; omega)]; exact hsp1.2
        have h1₂ : vecPadF (outVecF (pv1FuncCircuit .leB w₂) inF₂ inNeg₂ g₂) (j' + 1) =
            FregeFormula.falsum := by
          subst hj1; dsimp only [vecPadF]; rw [dite_eq_left (by rw [hlen2]; omega)]; exact hsp2.2
        EF0.le (by dsimp only [B_bit]; generalize coreC = C; omega)
          (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by rw [h1₁, h1₂]))
  EF0.le (by
    have hlen1 : (lenPoly (.leB : PV1Func false 2)).eval w₁ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hlen2 : (lenPoly (.leB : PV1Func false 2)).eval w₂ = 2 := by
      simp only [lenPoly, PolyBound.eval_const]
    have hs : (funcCongrSlope .leB).eval W = 51 * (W + 1) := by
      dsimp only [funcCongrSlope, funcCongrPoly, pId]; rw [eval_pScale, PolyBound.eval_id]
    have hb : (funcCongrBase .leB).eval W = (3500 * coreC + 801) * ((W + 1) * (W + 1)) := by
      dsimp only [funcCongrBase, funcCongrPoly, pId2, pId]
      rw [eval_pScale_add, PolyBound.eval_mul, PolyBound.eval_id]
    rw [hlen1, hlen2, Nat.max_self, hs, hb]
    exact leB_congr_arith W B_in) (EF0.vecEqFormula_of_padEq hbit)

private def efFuncCongr_comp {m k M : ℕ} (gF : PV1Func false m) (hsF : Fin m → PV1Func false k)
    (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (k * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (k * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit (gF.comp hsF) w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit (gF.comp hsF) w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin k, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in)
    (ihG : ∀ {ws₁ ws₂ : ℕ}
      {a₁ b₁ : Fin (m * ws₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin (m * ws₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps (pv1FuncCircuit gF ws₁).gates a₁ b₁ ga₁ →
      HasGates hyps (pv1FuncCircuit gF ws₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin m, EF0 hyps (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps (vecEqFormula (outVecF (pv1FuncCircuit gF ws₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit gF ws₂) a₂ b₂ ga₂))
        ((funcCongrSlope gF).eval (max ws₁ ws₂) * B + (funcCongrBase gF).eval (max ws₁ ws₂)))
    (ihHs : ∀ (j : Fin m)
      {a₁ b₁ : Fin (k * w₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ b₂ : Fin (k * w₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps (pv1FuncCircuit (hsF j) w₁).gates a₁ b₁ ga₁ →
      HasGates hyps (pv1FuncCircuit (hsF j) w₂).gates a₂ b₂ ga₂ →
      ∀ {B : ℕ}, (∀ i : Fin k, EF0 hyps (vecEqFormula (argVecF a₁ i) (argVecF a₂ i)) B) →
      EF0 hyps (vecEqFormula (outVecF (pv1FuncCircuit (hsF j) w₁) a₁ b₁ ga₁)
          (outVecF (pv1FuncCircuit (hsF j) w₂) a₂ b₂ ga₂))
        ((funcCongrSlope (hsF j)).eval (max w₁ w₂) * B +
          (funcCongrBase (hsF j)).eval (max w₁ w₂))) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit (gF.comp hsF) w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit (gF.comp hsF) w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope (gF.comp hsF)).eval (max w₁ w₂) * B_in +
        (funcCongrBase (gF.comp hsF)).eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  let pMid := maxPolyFin fun j => lenPoly (hsF j)
  let pOut := lenPoly (gF.comp hsF)
  let gPair := funcCongrPoly gF
  let Shs := maxPolyFin fun j => (funcCongrPoly (hsF j)).1
  let Khs := maxPolyFin fun j => (funcCongrPoly (hsF j)).2
  let wMid₁ := pMid.eval w₁
  let wMid₂ := pMid.eval w₂
  let wOut₁ := pOut.eval w₁
  let wOut₂ := pOut.eval w₂
  let sp1 := pv1FuncCircuit_hasGates (gF.comp hsF) w₁ h₁
  let sp2 := pv1FuncCircuit_hasGates (gF.comp hsF) w₂ h₂
  let hsOut₁ : Fin m → Fin wMid₁ → FregeFormula M := fun j r =>
    vecPadF (outVecF (pv1FuncCircuit (hsF j) w₁) inF₁
      (fun v => g₁ (sp1.1.offH j + v.val)) (fun idx => g₁ (sp1.1.offH j + k * w₁ + idx))) r.val
  let hsOut₂ : Fin m → Fin wMid₂ → FregeFormula M := fun j r =>
    vecPadF (outVecF (pv1FuncCircuit (hsF j) w₂) inF₂
      (fun v => g₂ (sp2.1.offH j + v.val)) (fun idx => g₂ (sp2.1.offH j + k * w₂ + idx))) r.val
  let B_mid := (pMid.eval W * Shs.eval W) * B_in +
    (pMid.eval W * Khs.eval W + (12 * coreC + 9) * (pMid.eval W * pMid.eval W))
  have hMW : max wMid₁ wMid₂ ≤ pMid.eval W :=
    Nat.max_le.2 ⟨pMid.eval_mono (Nat.le_max_left _ _), pMid.eval_mono (Nat.le_max_right _ _)⟩
  let h_mid : ∀ j : Fin m, EF0 hyps (vecEqFormula (hsOut₁ j) (hsOut₂ j)) B_mid := fun j =>
    let dhj := ihHs j (sp1.2.1 j) (sp2.2.1 j) h_in
    let da := efAlignedVecEqCongr dhj
      (fun r => by
        dsimp only [hsOut₁]
        exact vecPadF_eq_of_eq_vecPadF _ _ (fun _ => rfl) (le_eval_maxPolyFin _ j w₁) r)
      (fun r => by
        dsimp only [hsOut₂]
        exact vecPadF_eq_of_eq_vecPadF _ _ (fun _ => rfl) (le_eval_maxPolyFin _ j w₂) r)
    EF0.le (by
      have hLW : max ((lenPoly (hsF j)).eval w₁) ((lenPoly (hsF j)).eval w₂) ≤ pMid.eval W :=
        Nat.max_le.2 ⟨Nat.le_trans (le_eval_maxPolyFin (fun i => lenPoly (hsF i)) j w₁)
            (pMid.eval_mono (Nat.le_max_left _ _)),
          Nat.le_trans (le_eval_maxPolyFin (fun i => lenPoly (hsF i)) j w₂)
            (pMid.eval_mono (Nat.le_max_right _ _))⟩
      exact comp_mid_arith hMW hLW
        (le_eval_maxPolyFin (fun i => (funcCongrPoly (hsF i)).1) j W)
        (le_eval_maxPolyFin (fun i => (funcCongrPoly (hsF i)).2) j W) (pMid.eval_pos W)) da
  let dg := ihG sp1.2.2.1 sp2.2.2.1 (fun j =>
    EF0.retype _ (h_mid j) (by congr 1 <;> (funext r; exact (argVecF_packVecsF _ j r).symm)))
  let dFinal := efAlignedVecEqCongr dg
    (fun r => vecPadF_eq_of_eq_vecPadF _ _ (fun j => sp1.2.2.2 j) ((lenPoly gF).le_eval_comp pMid w₁) r)
    (fun r => vecPadF_eq_of_eq_vecPadF _ _ (fun j => sp2.2.2.2 j) ((lenPoly gF).le_eval_comp pMid w₂) r)
  EF0.le (by
    have hg1 : gPair.1.eval (max wMid₁ wMid₂) ≤ (gPair.1.comp pMid).eval W :=
      Nat.le_trans (gPair.1.eval_mono hMW) (gPair.1.le_eval_comp pMid W)
    have hg2 : gPair.2.eval (max wMid₁ wMid₂) ≤ (gPair.2.comp pMid).eval W :=
      Nat.le_trans (gPair.2.eval_mono hMW) (gPair.2.le_eval_comp pMid W)
    have hOutMax : max wOut₁ wOut₂ ≤ pOut.eval W :=
      Nat.max_le.2 ⟨pOut.eval_mono (Nat.le_max_left _ _), pOut.eval_mono (Nat.le_max_right _ _)⟩
    have hgLenMax : max ((lenPoly gF).eval wMid₁) ((lenPoly gF).eval wMid₂) ≤ pOut.eval W :=
      Nat.max_le.2 ⟨Nat.le_trans ((lenPoly gF).le_eval_comp pMid w₁) (pOut.eval_mono (Nat.le_max_left _ _)),
        Nat.le_trans ((lenPoly gF).le_eval_comp pMid w₂) (pOut.eval_mono (Nat.le_max_right _ _))⟩
    have hcomp := comp_congr_arith (B_in := B_in) (pMidV := pMid.eval W)
      (g1V := (gPair.1.comp pMid).eval W) (g2V := (gPair.2.comp pMid).eval W)
      (ShsV := Shs.eval W) (KhsV := Khs.eval W) hOutMax hgLenMax (pOut.eval_pos W)
    have hmono : max wOut₁ wOut₂ *
          (gPair.1.eval (max wMid₁ wMid₂) * B_mid + gPair.2.eval (max wMid₁ wMid₂) +
            max ((lenPoly gF).eval wMid₁) ((lenPoly gF).eval wMid₂) * (5 * coreC) + 5 * coreC + 5) +
          coreC ≤
        max wOut₁ wOut₂ *
          ((gPair.1.comp pMid).eval W * B_mid + (gPair.2.comp pMid).eval W +
            max ((lenPoly gF).eval wMid₁) ((lenPoly gF).eval wMid₂) * (5 * coreC) + 5 * coreC + 5) +
          coreC := by
      have hm := Nat.mul_le_mul_right B_mid hg1
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left (max wOut₁ wOut₂)
          (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.add_le_add hm hg2) _) _) _)) coreC
    have hs : (funcCongrSlope (gF.comp hsF)).eval W =
        ((pOut.eval W * (gPair.1.comp pMid).eval W) * (pMid.eval W * Shs.eval W)) := by
      dsimp only [funcCongrSlope, funcCongrPoly, pOut, gPair, pMid, Shs]
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_mul]
    have hk : ((pOut.eval W * (gPair.1.comp pMid).eval W) *
          (pMid.eval W * Khs.eval W + (12 * coreC + 9) * (pMid.eval W * pMid.eval W)) +
          (pOut.eval W * (gPair.2.comp pMid).eval W + (12 * coreC + 11) * (pOut.eval W * pOut.eval W))) ≤
        (funcCongrBase (gF.comp hsF)).eval W := by
      dsimp only [funcCongrBase, funcCongrPoly, pOut, gPair, pMid, Khs]
      have hsc1 : (12 * coreC + 9) * (pMid.eval W * pMid.eval W) =
          (pScale (12 * coreC + 8) (pMid.mul pMid)).eval W := by
        rw [eval_pScale_add, PolyBound.eval_mul]
      have hsc2 : (12 * coreC + 11) * (pOut.eval W * pOut.eval W) =
          (pScale (12 * coreC + 10) (pOut.mul pOut)).eval W := by
        rw [eval_pScale_add, PolyBound.eval_mul]
      have ha1 := PolyBound.le_eval_add (pMid.mul Khs)
        (pScale (12 * coreC + 8) (pMid.mul pMid)) W
      have ha2 := PolyBound.le_eval_add (pOut.mul (gPair.2.comp pMid))
        (pScale (12 * coreC + 10) (pOut.mul pOut)) W
      have ha3 := PolyBound.le_eval_add
        ((pOut.mul (gPair.1.comp pMid)).mul
          ((pMid.mul Khs).add (pScale (12 * coreC + 8) (pMid.mul pMid))))
        ((pOut.mul (gPair.2.comp pMid)).add (pScale (12 * coreC + 10) (pOut.mul pOut))) W
      rw [PolyBound.eval_mul, ← hsc1] at ha1
      rw [PolyBound.eval_mul, ← hsc2] at ha2
      rw [PolyBound.eval_mul, PolyBound.eval_mul] at ha3
      exact Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul_left (pOut.eval W * (gPair.1.comp pMid).eval W) ha1) ha2) ha3
    rw [hs]
    exact Nat.le_trans hmono (Nat.le_trans hcomp (Nat.add_le_add_left hk _))) dFinal

/--
Derives bit-vector equivalence (`vecEqFormula`) of the outputs of any pure `PV₁` function
circuit instantiated at two possibly distinct bit-widths `w₁` and `w₂` on equivalent inputs.
-/
def ef_func_congr {k M : ℕ} (f : PV1Func false k) (w₁ w₂ : ℕ)
    {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (k * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (k * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit f w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit f w₂).gates inF₂ inNeg₂ g₂)
    {B_in : ℕ}
    (h_in : ∀ i : Fin k, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (vecEqFormula
        (outVecF (pv1FuncCircuit f w₁) inF₁ inNeg₁ g₁)
        (outVecF (pv1FuncCircuit f w₂) inF₂ inNeg₂ g₂))
      ((funcCongrSlope f).eval (max w₁ w₂) * B_in + (funcCongrBase f).eval (max w₁ w₂)) :=
  match k, f, inF₁, inNeg₁, inF₂, inNeg₂, h₁, h₂, h_in with
  | _, .zero _, _, _, _, _, h₁, h₂, _ => efFuncCongr_zero w₁ w₂ h₁ h₂ B_in
  | _, .proj i, _, _, _, _, h₁, h₂, h_in => efFuncCongr_proj i w₁ w₂ h₁ h₂ (h_in i)
  | _, .s0, _, _, _, _, h₁, h₂, h_in =>
      let hsp1 := (pv1FuncCircuit_hasGates .s0 w₁ h₁).down
      let hsp2 := (pv1FuncCircuit_hasGates .s0 w₂ h₂).down
      have hn1 : (lenPoly (.s0 : PV1Func false 1)).eval w₁ = w₁ + 1 := by
        simp only [lenPoly, PolyBound.eval_id]
      have hn2 : (lenPoly (.s0 : PV1Func false 1)).eval w₂ = w₂ + 1 := by
        simp only [lenPoly, PolyBound.eval_id]
      EF0.retype _ (efFuncCongr_succBit FregeFormula.falsum (h_in ⟨0, Nat.one_pos⟩) hn1 hn2
        (hsp1 ⟨0, by omega⟩) (fun r => hsp1 ⟨r.val + 1, by omega⟩)
        (hsp2 ⟨0, by omega⟩) (fun r => hsp2 ⟨r.val + 1, by omega⟩)) rfl
  | _, .s1, _, _, _, _, h₁, h₂, h_in =>
      let hsp1 := (pv1FuncCircuit_hasGates .s1 w₁ h₁).down
      let hsp2 := (pv1FuncCircuit_hasGates .s1 w₂ h₂).down
      have hn1 : (lenPoly (.s1 : PV1Func false 1)).eval w₁ = w₁ + 1 := by
        simp only [lenPoly, PolyBound.eval_id]
      have hn2 : (lenPoly (.s1 : PV1Func false 1)).eval w₂ = w₂ + 1 := by
        simp only [lenPoly, PolyBound.eval_id]
      EF0.retype _ (efFuncCongr_succBit fregeTop (h_in ⟨0, Nat.one_pos⟩) hn1 hn2
        (hsp1 ⟨0, by omega⟩) (fun r => hsp1 ⟨r.val + 1, by omega⟩)
        (hsp2 ⟨0, by omega⟩) (fun r => hsp2 ⟨r.val + 1, by omega⟩)) rfl
  | _, .half, _, _, _, _, h₁, h₂, h_in => efFuncCongr_half w₁ w₂ h₁ h₂ (h_in ⟨0, Nat.one_pos⟩)
  | _, .cond, _, _, _, _, h₁, h₂, h_in => efFuncCongr_cond w₁ w₂ h₁ h₂ h_in
  | _, .smash, _, _, _, _, h₁, h₂, h_in => efFuncCongr_smash w₁ w₂ h₁ h₂ h_in
  | _, .eqB, _, _, _, _, h₁, h₂, h_in => efFuncCongr_eqB w₁ w₂ h₁ h₂ h_in
  | _, .leB, _, _, _, _, h₁, h₂, h_in => efFuncCongr_leB w₁ w₂ h₁ h₂ h_in
  | _, .comp gF hsF, _, _, _, _, h₁, h₂, h_in =>
      efFuncCongr_comp gF hsF w₁ w₂ h₁ h₂ h_in
        (fun {ws₁ ws₂} => @ef_func_congr _ M gF ws₁ ws₂ hyps)
        (fun j => @ef_func_congr _ M (hsF j) w₁ w₂ hyps)
  | _, .lrn (k := k') base step0 step1 bound, inF₁, inNeg₁, inF₂, inNeg₂, h₁, h₂, h_in =>
      let B_body := lrnBodyPoly (funcCongrPoly base).1 (funcCongrPoly base).2
        (funcCongrPoly step0).1 (funcCongrPoly step0).2
        (funcCongrPoly step1).1 (funcCongrPoly step1).2
        (funcCongrPoly bound).1 (funcCongrPoly bound).2
        (lenPoly base) (lenPoly bound) (lenPoly step0) (lenPoly step1)
      let P_out := (lenPoly base).max (lenPoly bound)
      if hw12 : w₁ ≤ w₂ then
        EF0.le (by
          rw [max_eq_right hw12]
          dsimp only [funcCongrSlope, funcCongrBase, funcCongrPoly, lrnTotalPoly]
          have h1 := PolyBound.le_eval_add_left B_body.2
            ((B_body.1.mul (pScale (28 * coreC + 5) pId)).add (pScale (28 * coreC + 5) P_out)) w₂
          dsimp only [B_body, P_out] at h1
          exact Nat.add_le_add_left h1 _)
          (efFuncCongr_lrn_ordered base step0 step1 bound w₁ w₂ hw12 h₁ h₂ h_in
            (fun {hyps'} => @ef_func_congr _ M base w₁ w₂ hyps')
            (fun {hyps' ws₁ ws₂} => @ef_func_congr _ M step0 ws₁ ws₂ hyps')
            (fun {hyps' ws₁ ws₂} => @ef_func_congr _ M step1 ws₁ ws₂ hyps')
            (fun {hyps'} => @ef_func_congr _ M bound w₁ w₂ hyps'))
      else
        have hw21 : w₂ ≤ w₁ := Nat.le_of_not_ge hw12
        let h_in_flip : ∀ i : Fin (k' + 1),
            EF0 hyps (vecEqFormula (argVecF inF₂ i) (argVecF inF₁ i))
              (B_in + w₁ * (24 * coreC) + 3 * coreC + 1) := fun i =>
          EF0.le (by rw [max_eq_left hw21]; generalize coreC = C; omega)
            (EF0.mp (h_in i) (EF0.vecEqFormula_symm hyps (argVecF inF₁ i) (argVecF inF₂ i)))
        let dRev := efFuncCongr_lrn_ordered base step0 step1 bound w₂ w₁ hw21 h₂ h₁ h_in_flip
          (fun {hyps'} => @ef_func_congr _ M base w₂ w₁ hyps')
          (fun {hyps' ws₁ ws₂} => @ef_func_congr _ M step0 ws₁ ws₂ hyps')
          (fun {hyps' ws₁ ws₂} => @ef_func_congr _ M step1 ws₁ ws₂ hyps')
          (fun {hyps'} => @ef_func_congr _ M bound w₂ w₁ hyps')
        let dFlip := EF0.mp dRev (EF0.vecEqFormula_symm hyps _ _)
        EF0.le (by
          rw [max_eq_left hw21]
          have hmax : max ((lenPoly (base.lrn step0 step1 bound)).eval w₂)
              ((lenPoly (base.lrn step0 step1 bound)).eval w₁) = P_out.eval w₁ :=
            max_eq_right (P_out.eval_mono hw21)
          rw [hmax]
          dsimp only [funcCongrSlope, funcCongrBase, funcCongrPoly, lrnTotalPoly]
          rw [← Nat.add_assoc _ (P_out.eval w₁ * (24 * coreC)) (3 * coreC)]
          exact lrn_flip_arith B_body.1 B_body.2 P_out w₁ B_in) dFlip
  | _, .oracleF hb, _, _, _, _, _, _, _ => False.elim (Bool.false_ne_true hb)
  | _, .oracleG hb, _, _, _, _, _, _, _ => False.elim (Bool.false_ne_true hb)

/-! ## Section 2: Term and Quantifier-Free Formula Congruence, Renaming, and Substitution -/

/-- Symbolic output bit-vector of `pv1FuncCircuit t.toFunc w`. -/
def termOutF {ctx M : ℕ} (t : PV1Term false ctx) (w : ℕ)
    (inF inNeg : Fin (ctx * w) → FregeFormula M) (g : ℕ → FregeFormula M) :
    Fin ((lenPoly t.toFunc).eval w) → FregeFormula M :=
  outVecF (pv1FuncCircuit t.toFunc w) inF inNeg g

/-- Symbolic output bit formula of `qfCircuit n φ`. -/
def qfOutF {ctx M : ℕ} (n : ℕ) (φ : PV1QFFormula false ctx)
    (inF inNeg : Fin (ctx * n) → FregeFormula M) (g : ℕ → FregeFormula M) : FregeFormula M :=
  outVecF (qfCircuit n φ) inF inNeg g ⟨0, Nat.one_pos⟩

/-- Polynomial `EF0` bound for comparing two `HasGates` copies of `pv1FuncCircuit f w` on identical
input wires. -/
def funcSamePoly {k : ℕ} (f : PV1Func false k) : PolyBound :=
  ((funcCongrSlope f).mul (pScale (4 * coreC) pId)).add (funcCongrBase f)

/-- Any two `HasGates` witnesses for `pv1FuncCircuit f w` over the same input wires produce
`EF0`-equivalent output bit-vectors within `funcSamePoly f`. -/
def ef_func_same_inputs {k M : ℕ} (f : PV1Func false k) (w : ℕ) {hyps : List (FregeFormula M)}
    {inF inNeg₁ inNeg₂ : Fin (k * w) → FregeFormula M} {g₁ g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit f w).gates inF inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit f w).gates inF inNeg₂ g₂) :
    EF0 hyps
      (vecEqFormula (outVecF (pv1FuncCircuit f w) inF inNeg₁ g₁)
        (outVecF (pv1FuncCircuit f w) inF inNeg₂ g₂))
      ((funcSamePoly f).eval w) :=
  let d := ef_func_congr f w w h₁ h₂ (fun i => EF0.vecEqFormula_refl hyps (argVecF inF i))
  EF0.le (by
    rw [Nat.max_self]
    have hr : w * (4 * coreC) + coreC ≤ (pScale (4 * coreC) pId).eval w := by
      rw [eval_pScale, pId, PolyBound.eval_id]
      generalize coreC = C
      rw [Nat.mul_succ (4 * C + 1) w, Nat.mul_comm (4 * C + 1) w]
      have hm := Nat.mul_le_mul_left w (show 4 * C ≤ 4 * C + 1 by omega)
      omega
    have hm := Nat.mul_le_mul_left ((funcCongrSlope f).eval w) hr
    have hadd := PolyBound.le_eval_add ((funcCongrSlope f).mul (pScale (4 * coreC) pId))
      (funcCongrBase f) w
    rw [PolyBound.eval_mul] at hadd
    dsimp only [funcSamePoly]
    omega) d

/-- Variable renaming on a `PV1Term` coincides with substituting `fun i => .var (r i)`. -/
theorem term_rename_eq_subst {b : Bool} {ctx₁ ctx₂ : ℕ} (r : Fin ctx₁ → Fin ctx₂) :
    ∀ t : PV1Term b ctx₁, t.rename r = t.subst (fun i => .var (r i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact term_rename_eq_subst r (args j)

/-- Variable renaming on a `PV1QFFormula` coincides with substituting `fun i => .var (r i)`. -/
theorem qf_rename_eq_subst {b : Bool} {ctx₁ ctx₂ : ℕ} (r : Fin ctx₁ → Fin ctx₂) :
    ∀ φ : PV1QFFormula b ctx₁, φ.rename r = φ.subst (fun i => .var (r i))
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1QFFormula.rename, PV1QFFormula.subst, term_rename_eq_subst]
  | .le t₁ t₂ => by simp only [PV1QFFormula.rename, PV1QFFormula.subst, term_rename_eq_subst]
  | .neg φ => by simp only [PV1QFFormula.rename, PV1QFFormula.subst, qf_rename_eq_subst]
  | .conj φ ψ => by simp only [PV1QFFormula.rename, PV1QFFormula.subst, qf_rename_eq_subst]
  | .disj φ ψ => by simp only [PV1QFFormula.rename, PV1QFFormula.subst, qf_rename_eq_subst]
  | .impl φ ψ => by simp only [PV1QFFormula.rename, PV1QFFormula.subst, qf_rename_eq_subst]

/-- Identity variable renaming leaves every `PV1Term` unchanged. -/
theorem term_rename_id {b : Bool} {ctx : ℕ} : ∀ t : PV1Term b ctx, t.rename id = t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename]; congr 1; funext j; exact term_rename_id (args j)

/-- Identity variable renaming leaves every `PV1QFFormula` unchanged. -/
theorem qf_rename_id {b : Bool} {ctx : ℕ} : ∀ φ : PV1QFFormula b ctx, φ.rename id = φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1QFFormula.rename, term_rename_id]
  | .le t₁ t₂ => by simp only [PV1QFFormula.rename, term_rename_id]
  | .neg φ => by simp only [PV1QFFormula.rename, qf_rename_id]
  | .conj φ ψ => by simp only [PV1QFFormula.rename, qf_rename_id]
  | .disj φ ψ => by simp only [PV1QFFormula.rename, qf_rename_id]
  | .impl φ ψ => by simp only [PV1QFFormula.rename, qf_rename_id]

/-- Computes the `(slope, base)` polynomial pair bounding `ef_term_subst` for a simultaneous
substitution `σ` applied to `t : PV1Term false ctx₁`. -/
def termSubstPoly {ctx₁ ctx₂ : ℕ} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    PV1Term false ctx₁ → PolyBound × PolyBound
  | .var i =>
      let pO := (lenPoly (σ i).toFunc).max pId
      (pO, pScale (12 * coreC + 8) (pO.mul pO))
  | .app f args =>
      let pMid₁ := maxPolyFin fun j => lenPoly ((args j).subst σ).toFunc
      let pMid₂ := maxPolyFin fun j => lenPoly (args j).toFunc
      let pMid := pMid₁.max pMid₂
      let pOut := (lenPoly ((PV1Term.app f args).subst σ).toFunc).max
        (lenPoly (PV1Term.app f args).toFunc)
      let fPair := funcCongrPoly f
      let Shs := maxPolyFin fun j => (termSubstPoly σ (args j)).1
      let Khs := maxPolyFin fun j => (termSubstPoly σ (args j)).2
      let S_comp := (pOut.mul (fPair.1.comp pMid)).mul (pMid.mul Shs)
      let K_comp := ((pOut.mul (fPair.1.comp pMid)).mul
          ((pMid.mul Khs).add (pScale (12 * coreC + 8) (pMid.mul pMid)))).add
        ((pOut.mul (fPair.2.comp pMid)).add (pScale (12 * coreC + 10) (pOut.mul pOut)))
      (S_comp, K_comp)

private def efTermSubst_app {m ctx₁ ctx₂ M : ℕ} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (f : PV1Func false m) (args : Fin m → PV1Term false ctx₁) (w₁ w₂ : ℕ)
    {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx₂ * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx₁ * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit ((PV1Term.app f args).subst σ).toFunc w₁).gates
      inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit (PV1Term.app f args).toFunc w₂).gates inF₂ inNeg₂ g₂)
    {B_in : ℕ}
    (ihArgs : ∀ (j : Fin m)
      {a₁ : Fin (ctx₂ * w₁) → FregeFormula M} {ga₁ : ℕ → FregeFormula M}
      {a₂ : Fin (ctx₁ * w₂) → FregeFormula M} {ga₂ : ℕ → FregeFormula M},
      HasGates hyps (pv1FuncCircuit ((args j).subst σ).toFunc w₁).gates inF₁ a₁ ga₁ →
      HasGates hyps (pv1FuncCircuit (args j).toFunc w₂).gates inF₂ a₂ ga₂ →
      EF0 hyps (vecEqFormula (termOutF ((args j).subst σ) w₁ inF₁ a₁ ga₁)
          (termOutF (args j) w₂ inF₂ a₂ ga₂))
        ((termSubstPoly σ (args j)).1.eval (max w₁ w₂) * B_in +
          (termSubstPoly σ (args j)).2.eval (max w₁ w₂))) :
    EF0 hyps
      (vecEqFormula (termOutF ((PV1Term.app f args).subst σ) w₁ inF₁ inNeg₁ g₁)
        (termOutF (PV1Term.app f args) w₂ inF₂ inNeg₂ g₂))
      ((termSubstPoly σ (.app f args)).1.eval (max w₁ w₂) * B_in +
        (termSubstPoly σ (.app f args)).2.eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  let pMid₁ := maxPolyFin fun j => lenPoly ((args j).subst σ).toFunc
  let pMid₂ := maxPolyFin fun j => lenPoly (args j).toFunc
  let pMid := pMid₁.max pMid₂
  let pOut := (lenPoly ((PV1Term.app f args).subst σ).toFunc).max
    (lenPoly (PV1Term.app f args).toFunc)
  let fPair := funcCongrPoly f
  let Shs := maxPolyFin fun j => (termSubstPoly σ (args j)).1
  let Khs := maxPolyFin fun j => (termSubstPoly σ (args j)).2
  let wMid₁ := pMid₁.eval w₁
  let wMid₂ := pMid₂.eval w₂
  let wOut₁ := (lenPoly ((PV1Term.app f args).subst σ).toFunc).eval w₁
  let wOut₂ := (lenPoly (PV1Term.app f args).toFunc).eval w₂
  let sp1 := pv1FuncCircuit_hasGates
    (.comp f (fun j => ((args j).subst σ).toFunc)) w₁ h₁
  let sp2 := pv1FuncCircuit_hasGates (.comp f (fun j => (args j).toFunc)) w₂ h₂
  let hsOut₁ : Fin m → Fin wMid₁ → FregeFormula M := fun j r =>
    vecPadF (termOutF ((args j).subst σ) w₁ inF₁
      (fun v => g₁ (sp1.1.offH j + v.val)) (fun idx => g₁ (sp1.1.offH j + ctx₂ * w₁ + idx))) r.val
  let hsOut₂ : Fin m → Fin wMid₂ → FregeFormula M := fun j r =>
    vecPadF (termOutF (args j) w₂ inF₂
      (fun v => g₂ (sp2.1.offH j + v.val)) (fun idx => g₂ (sp2.1.offH j + ctx₁ * w₂ + idx))) r.val
  let B_mid := (pMid.eval W * Shs.eval W) * B_in +
    (pMid.eval W * Khs.eval W + (12 * coreC + 9) * (pMid.eval W * pMid.eval W))
  have hMW : max wMid₁ wMid₂ ≤ pMid.eval W :=
    Nat.max_le.2
      ⟨Nat.le_trans (pMid₁.eval_mono (Nat.le_max_left _ _)) (PolyBound.le_eval_max_left _ _ W),
       Nat.le_trans (pMid₂.eval_mono (Nat.le_max_right _ _)) (PolyBound.le_eval_max_right _ _ W)⟩
  let h_mid : ∀ j : Fin m, EF0 hyps (vecEqFormula (hsOut₁ j) (hsOut₂ j)) B_mid := fun j =>
    let dhj := ihArgs j (sp1.2.1 j) (sp2.2.1 j)
    let da := efAlignedVecEqCongr dhj
      (fun r => by
        dsimp only [hsOut₁]
        exact vecPadF_eq_of_eq_vecPadF _ _ (fun _ => rfl)
          (le_eval_maxPolyFin (fun i => lenPoly ((args i).subst σ).toFunc) j w₁) r)
      (fun r => by
        dsimp only [hsOut₂]
        exact vecPadF_eq_of_eq_vecPadF _ _ (fun _ => rfl)
          (le_eval_maxPolyFin (fun i => lenPoly (args i).toFunc) j w₂) r)
    EF0.le (by
      have hL1 : (lenPoly ((args j).subst σ).toFunc).eval w₁ ≤ pMid.eval W :=
        Nat.le_trans (le_eval_maxPolyFin (fun i => lenPoly ((args i).subst σ).toFunc) j w₁)
          (Nat.le_trans (pMid₁.eval_mono (Nat.le_max_left _ _)) (PolyBound.le_eval_max_left _ _ W))
      have hL2 : (lenPoly (args j).toFunc).eval w₂ ≤ pMid.eval W :=
        Nat.le_trans (le_eval_maxPolyFin (fun i => lenPoly (args i).toFunc) j w₂)
          (Nat.le_trans (pMid₂.eval_mono (Nat.le_max_right _ _)) (PolyBound.le_eval_max_right _ _ W))
      exact comp_mid_arith hMW (Nat.max_le.2 ⟨hL1, hL2⟩)
        (le_eval_maxPolyFin (fun i => (termSubstPoly σ (args i)).1) j W)
        (le_eval_maxPolyFin (fun i => (termSubstPoly σ (args i)).2) j W) (pMid.eval_pos W)) da
  let df := ef_func_congr f wMid₁ wMid₂ sp1.2.2.1 sp2.2.2.1 (fun j =>
    EF0.retype _ (h_mid j) (by congr 1 <;> (funext r; exact (argVecF_packVecsF _ j r).symm)))
  let dFinal := efAlignedVecEqCongr df
    (fun r => vecPadF_eq_of_eq_vecPadF _ _ (fun j => sp1.2.2.2 j)
      ((lenPoly f).le_eval_comp pMid₁ w₁) r)
    (fun r => vecPadF_eq_of_eq_vecPadF _ _ (fun j => sp2.2.2.2 j)
      ((lenPoly f).le_eval_comp pMid₂ w₂) r)
  EF0.le (by
    have hf1 : fPair.1.eval (max wMid₁ wMid₂) ≤ (fPair.1.comp pMid).eval W :=
      Nat.le_trans (fPair.1.eval_mono hMW) (fPair.1.le_eval_comp pMid W)
    have hf2 : fPair.2.eval (max wMid₁ wMid₂) ≤ (fPair.2.comp pMid).eval W :=
      Nat.le_trans (fPair.2.eval_mono hMW) (fPair.2.le_eval_comp pMid W)
    have hOutMax : max wOut₁ wOut₂ ≤ pOut.eval W :=
      Nat.max_le.2
        ⟨Nat.le_trans ((lenPoly ((PV1Term.app f args).subst σ).toFunc).eval_mono (Nat.le_max_left _ _))
            (PolyBound.le_eval_max_left _ _ W),
         Nat.le_trans ((lenPoly (PV1Term.app f args).toFunc).eval_mono (Nat.le_max_right _ _))
            (PolyBound.le_eval_max_right _ _ W)⟩
    have hfLenMax : max ((lenPoly f).eval wMid₁) ((lenPoly f).eval wMid₂) ≤ pOut.eval W :=
      Nat.max_le.2
        ⟨Nat.le_trans ((lenPoly f).le_eval_comp pMid₁ w₁)
            (Nat.le_trans ((lenPoly ((PV1Term.app f args).subst σ).toFunc).eval_mono (Nat.le_max_left _ _))
              (PolyBound.le_eval_max_left _ _ W)),
         Nat.le_trans ((lenPoly f).le_eval_comp pMid₂ w₂)
            (Nat.le_trans ((lenPoly (PV1Term.app f args).toFunc).eval_mono (Nat.le_max_right _ _))
              (PolyBound.le_eval_max_right _ _ W))⟩
    have hcomp := comp_congr_arith (B_in := B_in) (pMidV := pMid.eval W)
      (g1V := (fPair.1.comp pMid).eval W) (g2V := (fPair.2.comp pMid).eval W)
      (ShsV := Shs.eval W) (KhsV := Khs.eval W) hOutMax hfLenMax (pOut.eval_pos W)
    have hmono : max wOut₁ wOut₂ *
          (fPair.1.eval (max wMid₁ wMid₂) * B_mid + fPair.2.eval (max wMid₁ wMid₂) +
            max ((lenPoly f).eval wMid₁) ((lenPoly f).eval wMid₂) * (5 * coreC) + 5 * coreC + 5) +
          coreC ≤
        max wOut₁ wOut₂ *
          ((fPair.1.comp pMid).eval W * B_mid + (fPair.2.comp pMid).eval W +
            max ((lenPoly f).eval wMid₁) ((lenPoly f).eval wMid₂) * (5 * coreC) + 5 * coreC + 5) +
          coreC := by
      have hm := Nat.mul_le_mul_right B_mid hf1
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left (max wOut₁ wOut₂)
          (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.add_le_add hm hf2) _) _) _)) coreC
    have hs : (termSubstPoly σ (.app f args)).1.eval W =
        ((pOut.eval W * (fPair.1.comp pMid).eval W) * (pMid.eval W * Shs.eval W)) := by
      dsimp only [termSubstPoly, pOut, fPair, pMid, pMid₁, pMid₂, Shs]
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_mul]
    have hk : ((pOut.eval W * (fPair.1.comp pMid).eval W) *
          (pMid.eval W * Khs.eval W + (12 * coreC + 9) * (pMid.eval W * pMid.eval W)) +
          (pOut.eval W * (fPair.2.comp pMid).eval W +
            (12 * coreC + 11) * (pOut.eval W * pOut.eval W))) ≤
        (termSubstPoly σ (.app f args)).2.eval W := by
      dsimp only [termSubstPoly, pOut, fPair, pMid, pMid₁, pMid₂, Khs]
      have hsc1 : (12 * coreC + 9) * (pMid.eval W * pMid.eval W) =
          (pScale (12 * coreC + 8) (pMid.mul pMid)).eval W := by
        rw [eval_pScale_add, PolyBound.eval_mul]
      have hsc2 : (12 * coreC + 11) * (pOut.eval W * pOut.eval W) =
          (pScale (12 * coreC + 10) (pOut.mul pOut)).eval W := by
        rw [eval_pScale_add, PolyBound.eval_mul]
      have ha1 := PolyBound.le_eval_add (pMid.mul Khs)
        (pScale (12 * coreC + 8) (pMid.mul pMid)) W
      have ha2 := PolyBound.le_eval_add (pOut.mul (fPair.2.comp pMid))
        (pScale (12 * coreC + 10) (pOut.mul pOut)) W
      have ha3 := PolyBound.le_eval_add
        ((pOut.mul (fPair.1.comp pMid)).mul
          ((pMid.mul Khs).add (pScale (12 * coreC + 8) (pMid.mul pMid))))
        ((pOut.mul (fPair.2.comp pMid)).add (pScale (12 * coreC + 10) (pOut.mul pOut))) W
      rw [PolyBound.eval_mul, ← hsc1] at ha1
      rw [PolyBound.eval_mul, ← hsc2] at ha2
      rw [PolyBound.eval_mul, PolyBound.eval_mul] at ha3
      exact Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul_left (pOut.eval W * (fPair.1.comp pMid).eval W) ha1) ha2) ha3
    rw [hs]
    exact Nat.le_trans hmono (Nat.le_trans hcomp (Nat.add_le_add_left hk _))) dFinal

/-- Uniform polynomial-size `EF0` term-substitution theorem: if every substituted variable `σ i`
at width `w₁` evaluates to a bit-vector `EF0`-equivalent to variable `i` at width `w₂`, then
`t.subst σ` at width `w₁` is `EF0`-equivalent to `t` at width `w₂`. -/
def ef_term_subst {ctx₁ ctx₂ M : ℕ} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (t : PV1Term false ctx₁) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx₂ * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx₁ * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit (t.subst σ).toFunc w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit t.toFunc w₂).gates inF₂ inNeg₂ g₂)
    {B_in : ℕ}
    (hσ : ∀ (i : Fin ctx₁) {inNegS : Fin (ctx₂ * w₁) → FregeFormula M} {gS : ℕ → FregeFormula M},
      HasGates hyps (pv1FuncCircuit (σ i).toFunc w₁).gates inF₁ inNegS gS →
      EF0 hyps (vecEqFormula (termOutF (σ i) w₁ inF₁ inNegS gS) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (vecEqFormula (termOutF (t.subst σ) w₁ inF₁ inNeg₁ g₁) (termOutF t w₂ inF₂ inNeg₂ g₂))
      ((termSubstPoly σ t).1.eval (max w₁ w₂) * B_in +
        (termSubstPoly σ t).2.eval (max w₁ w₂)) :=
  match t with
  | .var i =>
      let W := max w₁ w₂
      let pO := (lenPoly (σ i).toFunc).max pId
      let hsp2 := (pv1FuncCircuit_hasGates (.proj i) w₂ h₂).down
      let d0 := hσ i h₁
      let da := efAlignedVecEqCongr d0 (fun _ => rfl)
        (vecPadF_eq_of_eq_vecPadF _ _ hsp2 (by simp only [lenPoly, PolyBound.eval_id]; omega))
      EF0.le (by
        have hlen2 : (lenPoly (.proj i : PV1Func false ctx₁)).eval w₂ = w₂ + 1 := by
          simp only [lenPoly, PolyBound.eval_id]
        have h1 : (lenPoly (σ i).toFunc).eval w₁ ≤ pO.eval W :=
          Nat.le_trans ((lenPoly (σ i).toFunc).eval_mono (Nat.le_max_left _ _))
            (PolyBound.le_eval_max_left _ _ W)
        have h2 : w₂ + 1 ≤ pO.eval W := by
          have : max w₁ w₂ + 1 ≤ pO.eval W := by
            simpa only [pO, pId, PolyBound.eval_id] using
              PolyBound.le_eval_max_right (lenPoly (σ i).toFunc) pId W
          omega
        have hm := comp_mid_arith (B_in := B_in) (pMidV := pO.eval W) (sj := 1) (kj := 0)
          (ShsV := 1) (KhsV := 0)
          (show max ((lenPoly (σ i).toFunc).eval w₁) ((lenPoly (.proj i : PV1Func false ctx₁)).eval w₂) ≤
              pO.eval W by rw [hlen2]; exact Nat.max_le.2 ⟨h1, h2⟩)
          (show max ((lenPoly (σ i).toFunc).eval w₁) w₂ ≤ pO.eval W from
            Nat.max_le.2 ⟨h1, Nat.le_trans (Nat.le_succ w₂) h2⟩)
          (le_refl 1) (le_refl 0) (pO.eval_pos W)
        rw [Nat.one_mul, Nat.add_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add] at hm
        have hsc : (termSubstPoly σ (.var i)).2.eval W =
            (12 * coreC + 9) * (pO.eval W * pO.eval W) := by
          dsimp only [termSubstPoly, pO]; rw [eval_pScale_add, PolyBound.eval_mul]
        dsimp only [termSubstPoly, pO] at hm hsc ⊢
        rw [hsc]; exact hm) da
  | .app f args =>
      efTermSubst_app σ f args w₁ w₂ h₁ h₂
        (fun j {_ _ _ _} h1j h2j => ef_term_subst σ (args j) w₁ w₂ h1j h2j hσ)

/-- Uniform polynomial-size `EF0` congruence for a `PV1Term` across possibly distinct widths. -/
def ef_term_congr {ctx M : ℕ} (t : PV1Term false ctx) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit t.toFunc w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit t.toFunc w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin ctx, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps (vecEqFormula (termOutF t w₁ inF₁ inNeg₁ g₁) (termOutF t w₂ inF₂ inNeg₂ g₂))
      ((funcCongrSlope t.toFunc).eval (max w₁ w₂) * B_in +
        (funcCongrBase t.toFunc).eval (max w₁ w₂)) :=
  ef_func_congr t.toFunc w₁ w₂ h₁ h₂ h_in

/-- Uniform polynomial-size `EF0` variable-renaming equivalence for a `PV1Term`. -/
def ef_term_rename {ctx₁ ctx₂ M : ℕ} (r : Fin ctx₁ → Fin ctx₂)
    (t : PV1Term false ctx₁) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx₂ * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx₁ * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit (t.rename r).toFunc w₁).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (pv1FuncCircuit t.toFunc w₂).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin ctx₁, EF0 hyps (vecEqFormula (argVecF inF₁ (r i)) (argVecF inF₂ i)) B_in) :
    EF0 hyps (vecEqFormula (termOutF (t.rename r) w₁ inF₁ inNeg₁ g₁) (termOutF t w₂ inF₂ inNeg₂ g₂))
      ((termSubstPoly (fun i => .var (r i)) t).1.eval (max w₁ w₂) *
          ((max w₁ w₂ + 1) * (B_in + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5) + coreC) +
        (termSubstPoly (fun i => .var (r i)) t).2.eval (max w₁ w₂)) := by
  have heq := term_rename_eq_subst r t
  have h1' : HasGates hyps
      (pv1FuncCircuit (t.subst (fun i => .var (r i))).toFunc w₁).gates inF₁ inNeg₁ g₁ := by
    rw [← heq]; exact h₁
  have d := ef_term_subst (fun i => .var (r i)) t w₁ w₂ h1' h₂
    (B_in := (max w₁ w₂ + 1) * (B_in + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5) + coreC)
    (fun i {_ _} hS =>
    let hsp := (pv1FuncCircuit_hasGates (.proj (r i)) w₁ hS).down
    let da := efAlignedVecEqCongr (h_in i)
      (vecPadF_eq_of_eq_vecPadF _ _ hsp (by simp only [lenPoly, PolyBound.eval_id]; omega))
      (fun _ => rfl)
    EF0.le (by
      have hlen : (lenPoly (.proj (r i) : PV1Func false ctx₂)).eval w₁ = w₁ + 1 := by
        simp only [lenPoly, PolyBound.eval_id]
      rw [hlen]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (by omega : max (w₁ + 1) w₂ ≤ max w₁ w₂ + 1)) coreC) da)
  exact EF0.retype _ d (by rw [heq])

private theorem qf_eq_subst_arith {w1a w1b w2a w2b pLV SmV KmV S1V K1V S2V K2V B_in : ℕ}
    (h1a : w1a ≤ pLV) (h1b : w1b ≤ pLV) (h2a : w2a ≤ pLV) (h2b : w2b ≤ pLV)
    (hpos : 1 ≤ pLV) (hs1 : S1V ≤ SmV) (hk1 : K1V ≤ KmV) (hs2 : S2V ≤ SmV) (hk2 : K2V ≤ KmV) :
    (let B1 := (S1V * B_in + K1V) + max w1a w2a * (5 * coreC) + coreC + 5
     let B2 := (S2V * B_in + K2V) + max w1b w2b * (5 * coreC) + coreC + 5
     ((max w1a w1b + 1) * (130 * coreC) +
         (w1a + w1b + w2a + w2b + 1) * (2 * B1 + 2 * B2 + 315 * coreC + 30) + coreC + 2) +
       ((max w2a w2b + 1) * (130 * coreC) + coreC + 1) + coreC + 2 ≤
     (21 * pLV) * SmV * B_in +
       ((21 * pLV) * KmV + (2300 * coreC + 301) * (pLV * pLV))) := by
  dsimp only; generalize coreC = C
  have hpos2 : 1 ≤ pLV * pLV := Nat.mul_pos hpos hpos
  have hp2 : pLV ≤ pLV * pLV := Nat.le_mul_of_pos_right pLV hpos
  have hsumW : w1a + w1b + w2a + w2b + 1 ≤ 5 * pLV := by omega
  have hB1 : B_in * S1V + K1V + max w1a w2a * (5 * C) + C + 5 ≤
      SmV * B_in + KmV + pLV * (6 * C + 5) := by
    have hm1 := Nat.mul_le_mul_right B_in hs1
    have hm2 := Nat.mul_le_mul_right (5 * C) (Nat.max_le.2 ⟨h1a, h2a⟩)
    have hm3 := Nat.le_mul_of_pos_left (C + 5) hpos
    have h4 : pLV * (5 * C) + pLV * (C + 5) = pLV * (6 * C + 5) := by
      rw [← Nat.mul_add pLV]; exact congrArg (pLV * ·) (by omega)
    rw [Nat.mul_comm B_in S1V]; omega
  have hB2 : B_in * S2V + K2V + max w1b w2b * (5 * C) + C + 5 ≤
      SmV * B_in + KmV + pLV * (6 * C + 5) := by
    have hm1 := Nat.mul_le_mul_right B_in hs2
    have hm2 := Nat.mul_le_mul_right (5 * C) (Nat.max_le.2 ⟨h1b, h2b⟩)
    have hm3 := Nat.le_mul_of_pos_left (C + 5) hpos
    have h4 : pLV * (5 * C) + pLV * (C + 5) = pLV * (6 * C + 5) := by
      rw [← Nat.mul_add pLV]; exact congrArg (pLV * ·) (by omega)
    rw [Nat.mul_comm B_in S2V]; omega
  have hinner : 2 * (S1V * B_in + K1V + max w1a w2a * (5 * C) + C + 5) +
      2 * (S2V * B_in + K2V + max w1b w2b * (5 * C) + C + 5) + 315 * C + 30 ≤
      4 * (SmV * B_in) + 4 * KmV + pLV * (340 * C + 50) := by
    rw [Nat.mul_comm S1V B_in, Nat.mul_comm S2V B_in]
    have hc := Nat.le_mul_of_pos_left (315 * C + 30) hpos
    have h4 : 2 * (pLV * (6 * C + 5)) + 2 * (pLV * (6 * C + 5)) + pLV * (315 * C + 30) ≤
        pLV * (340 * C + 50) := by
      have e1 : 2 * (pLV * (6 * C + 5)) = pLV * (12 * C + 10) := by
        calc _ = pLV * (2 * (6 * C + 5)) := by ac_rfl
          _ = _ := congrArg (pLV * ·) (by omega)
      rw [e1, ← Nat.mul_add pLV, ← Nat.mul_add pLV]
      exact Nat.mul_le_mul_left pLV (by omega)
    omega
  have hmain := Nat.mul_le_mul hsumW hinner
  have hexp : 5 * pLV * (4 * (SmV * B_in) + 4 * KmV + pLV * (340 * C + 50)) =
      (20 * pLV) * SmV * B_in + (20 * pLV) * KmV + (1700 * C + 250) * (pLV * pLV) := by
    rw [Nat.mul_add (5 * pLV), Nat.mul_add (5 * pLV)]
    have e1 : 5 * pLV * (4 * (SmV * B_in)) = 20 * pLV * SmV * B_in := by
      calc _ = 5 * 4 * pLV * SmV * B_in := by ac_rfl
        _ = _ := rfl
    have e2 : 5 * pLV * (4 * KmV) = 20 * pLV * KmV := by
      calc _ = 5 * 4 * pLV * KmV := by ac_rfl
        _ = _ := rfl
    have e3 : 5 * pLV * (pLV * (340 * C + 50)) = (1700 * C + 250) * (pLV * pLV) := by
      calc _ = 5 * (340 * C + 50) * (pLV * pLV) := by ac_rfl
        _ = _ := congrArg (· * (pLV * pLV)) (by omega)
    rw [e1, e2, e3]
  have hs12 : (max w1a w1b + 1) * (130 * C) + (max w2a w2b + 1) * (130 * C) + (3 * C + 5) ≤
      (523 * C + 5) * (pLV * pLV) := by
    have hm1 := Nat.mul_le_mul_right (130 * C) (show max w1a w1b + 1 ≤ 2 * pLV by omega)
    have hm2 := Nat.mul_le_mul_right (130 * C) (show max w2a w2b + 1 ≤ 2 * pLV by omega)
    have h4 : 2 * pLV * (130 * C) + 2 * pLV * (130 * C) = (520 * C) * pLV := by
      calc _ = (2 * (130 * C) + 2 * (130 * C)) * pLV := by
            rw [Nat.add_mul]; exact congrArg₂ (· + ·) (by ac_rfl) (by ac_rfl)
        _ = _ := congrArg (· * pLV) (by omega)
    have h5 := Nat.mul_le_mul_left (520 * C) hp2
    have h6 := Nat.le_mul_of_pos_right (3 * C + 5) hpos2
    have hsum := Nat.add_le_add h5 h6
    have hcoef : 520 * C + (3 * C + 5) = 523 * C + 5 := by omega
    rw [← Nat.add_mul, hcoef] at hsum; omega
  have hS : 20 * pLV * SmV * B_in ≤ 21 * pLV * SmV * B_in :=
    Nat.mul_le_mul_right B_in (Nat.mul_le_mul_right SmV (Nat.mul_le_mul_right pLV (by omega)))
  have hK : 20 * pLV * KmV ≤ 21 * pLV * KmV :=
    Nat.mul_le_mul_right KmV (Nat.mul_le_mul_right pLV (by omega))
  have hC : (1700 * C + 250) * (pLV * pLV) + (523 * C + 5) * (pLV * pLV) ≤
      (2300 * C + 301) * (pLV * pLV) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (pLV * pLV) (by omega)
  rw [hexp] at hmain; omega

private theorem qf_le_subst_arith {w1a w1b w2a w2b pLV SmV KmV S1V K1V S2V K2V B_in : ℕ}
    (h1a : w1a ≤ pLV) (h1b : w1b ≤ pLV) (h2a : w2a ≤ pLV) (h2b : w2b ≤ pLV)
    (hpos : 1 ≤ pLV) (hs1 : S1V ≤ SmV) (hk1 : K1V ≤ KmV) (hs2 : S2V ≤ SmV) (hk2 : K2V ≤ KmV) :
    (let B1 := (S1V * B_in + K1V) + max w1a w2a * (5 * coreC) + coreC + 5
     let B2 := (S2V * B_in + K2V) + max w1b w2b * (5 * coreC) + coreC + 5
     ((max w1a w1b + 1) * (200 * coreC) +
         (w1a + w1b + w2a + w2b + 1) * (3 * B1 + 3 * B2 + 280 * coreC + 60) + coreC + 2) +
       ((max w2a w2b + 1) * (200 * coreC) + coreC + 1) + coreC + 2 ≤
     (31 * pLV) * SmV * B_in +
       ((31 * pLV) * KmV + (2500 * coreC + 501) * (pLV * pLV))) := by
  dsimp only; generalize coreC = C
  have hpos2 : 1 ≤ pLV * pLV := Nat.mul_pos hpos hpos
  have hp2 : pLV ≤ pLV * pLV := Nat.le_mul_of_pos_right pLV hpos
  have hsumW : w1a + w1b + w2a + w2b + 1 ≤ 5 * pLV := by omega
  have hB1 : B_in * S1V + K1V + max w1a w2a * (5 * C) + C + 5 ≤
      SmV * B_in + KmV + pLV * (6 * C + 5) := by
    have hm1 := Nat.mul_le_mul_right B_in hs1
    have hm2 := Nat.mul_le_mul_right (5 * C) (Nat.max_le.2 ⟨h1a, h2a⟩)
    have hm3 := Nat.le_mul_of_pos_left (C + 5) hpos
    have h4 : pLV * (5 * C) + pLV * (C + 5) = pLV * (6 * C + 5) := by
      rw [← Nat.mul_add pLV]; exact congrArg (pLV * ·) (by omega)
    rw [Nat.mul_comm B_in S1V]; omega
  have hB2 : B_in * S2V + K2V + max w1b w2b * (5 * C) + C + 5 ≤
      SmV * B_in + KmV + pLV * (6 * C + 5) := by
    have hm1 := Nat.mul_le_mul_right B_in hs2
    have hm2 := Nat.mul_le_mul_right (5 * C) (Nat.max_le.2 ⟨h1b, h2b⟩)
    have hm3 := Nat.le_mul_of_pos_left (C + 5) hpos
    have h4 : pLV * (5 * C) + pLV * (C + 5) = pLV * (6 * C + 5) := by
      rw [← Nat.mul_add pLV]; exact congrArg (pLV * ·) (by omega)
    rw [Nat.mul_comm B_in S2V]; omega
  have hinner : 3 * (S1V * B_in + K1V + max w1a w2a * (5 * C) + C + 5) +
      3 * (S2V * B_in + K2V + max w1b w2b * (5 * C) + C + 5) + 280 * C + 60 ≤
      6 * (SmV * B_in) + 6 * KmV + pLV * (320 * C + 90) := by
    rw [Nat.mul_comm S1V B_in, Nat.mul_comm S2V B_in]
    have hc := Nat.le_mul_of_pos_left (280 * C + 60) hpos
    have h4 : 3 * (pLV * (6 * C + 5)) + 3 * (pLV * (6 * C + 5)) + pLV * (280 * C + 60) ≤
        pLV * (320 * C + 90) := by
      have e1 : 3 * (pLV * (6 * C + 5)) = pLV * (18 * C + 15) := by
        calc _ = pLV * (3 * (6 * C + 5)) := by ac_rfl
          _ = _ := congrArg (pLV * ·) (by omega)
      rw [e1, ← Nat.mul_add pLV, ← Nat.mul_add pLV]
      exact Nat.mul_le_mul_left pLV (by omega)
    omega
  have hmain := Nat.mul_le_mul hsumW hinner
  have hexp : 5 * pLV * (6 * (SmV * B_in) + 6 * KmV + pLV * (320 * C + 90)) =
      (30 * pLV) * SmV * B_in + (30 * pLV) * KmV + (1600 * C + 450) * (pLV * pLV) := by
    rw [Nat.mul_add (5 * pLV), Nat.mul_add (5 * pLV)]
    have e1 : 5 * pLV * (6 * (SmV * B_in)) = 30 * pLV * SmV * B_in := by
      calc _ = 5 * 6 * pLV * SmV * B_in := by ac_rfl
        _ = _ := rfl
    have e2 : 5 * pLV * (6 * KmV) = 30 * pLV * KmV := by
      calc _ = 5 * 6 * pLV * KmV := by ac_rfl
        _ = _ := rfl
    have e3 : 5 * pLV * (pLV * (320 * C + 90)) = (1600 * C + 450) * (pLV * pLV) := by
      calc _ = 5 * (320 * C + 90) * (pLV * pLV) := by ac_rfl
        _ = _ := congrArg (· * (pLV * pLV)) (by omega)
    rw [e1, e2, e3]
  have hs12 : (max w1a w1b + 1) * (200 * C) + (max w2a w2b + 1) * (200 * C) + (3 * C + 5) ≤
      (803 * C + 5) * (pLV * pLV) := by
    have hm1 := Nat.mul_le_mul_right (200 * C) (show max w1a w1b + 1 ≤ 2 * pLV by omega)
    have hm2 := Nat.mul_le_mul_right (200 * C) (show max w2a w2b + 1 ≤ 2 * pLV by omega)
    have h4 : 2 * pLV * (200 * C) + 2 * pLV * (200 * C) = (800 * C) * pLV := by
      calc _ = (2 * (200 * C) + 2 * (200 * C)) * pLV := by
            rw [Nat.add_mul]; exact congrArg₂ (· + ·) (by ac_rfl) (by ac_rfl)
        _ = _ := congrArg (· * pLV) (by omega)
    have h5 := Nat.mul_le_mul_left (800 * C) hp2
    have h6 := Nat.le_mul_of_pos_right (3 * C + 5) hpos2
    have hsum := Nat.add_le_add h5 h6
    have hcoef : 800 * C + (3 * C + 5) = 803 * C + 5 := by omega
    rw [← Nat.add_mul, hcoef] at hsum; omega
  have hS : 30 * pLV * SmV * B_in ≤ 31 * pLV * SmV * B_in :=
    Nat.mul_le_mul_right B_in (Nat.mul_le_mul_right SmV (Nat.mul_le_mul_right pLV (by omega)))
  have hK : 30 * pLV * KmV ≤ 31 * pLV * KmV :=
    Nat.mul_le_mul_right KmV (Nat.mul_le_mul_right pLV (by omega))
  have hC : (1600 * C + 450) * (pLV * pLV) + (803 * C + 5) * (pLV * pLV) ≤
      (2500 * C + 501) * (pLV * pLV) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (pLV * pLV) (by omega)
  rw [hexp] at hmain; omega

/-- Computes the `(slope, base)` polynomial pair bounding `ef_qf_subst` for a simultaneous
substitution `σ` applied to `φ : PV1QFFormula false ctx₁`. -/
def qfSubstPoly {ctx₁ ctx₂ : ℕ} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    PV1QFFormula false ctx₁ → PolyBound × PolyBound
  | .bot | .top => (PolyBound.const 0, PolyBound.const coreC)
  | .eq t₁ t₂ =>
      let pL := ((lenPoly (t₁.subst σ).toFunc).max (lenPoly (t₂.subst σ).toFunc)).max
        ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc))
      let S_m := (termSubstPoly σ t₁).1.max (termSubstPoly σ t₂).1
      let K_m := (termSubstPoly σ t₁).2.max (termSubstPoly σ t₂).2
      ((pScale 20 pL).mul S_m,
       ((pScale 20 pL).mul K_m).add (pScale (2300 * coreC + 300) (pL.mul pL)))
  | .le t₁ t₂ =>
      let pL := ((lenPoly (t₁.subst σ).toFunc).max (lenPoly (t₂.subst σ).toFunc)).max
        ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc))
      let S_m := (termSubstPoly σ t₁).1.max (termSubstPoly σ t₂).1
      let K_m := (termSubstPoly σ t₁).2.max (termSubstPoly σ t₂).2
      ((pScale 30 pL).mul S_m,
       ((pScale 30 pL).mul K_m).add (pScale (2500 * coreC + 500) (pL.mul pL)))
  | .neg ψ =>
      ((qfSubstPoly σ ψ).1, (qfSubstPoly σ ψ).2.add (PolyBound.const (10 * coreC + 10)))
  | .conj ψ₁ ψ₂ | .disj ψ₁ ψ₂ =>
      ((qfSubstPoly σ ψ₁).1.add (qfSubstPoly σ ψ₂).1,
       ((qfSubstPoly σ ψ₁).2.add (qfSubstPoly σ ψ₂).2).add (PolyBound.const (30 * coreC + 20)))
  | .impl ψ₁ ψ₂ =>
      ((qfSubstPoly σ ψ₁).1.add (qfSubstPoly σ ψ₂).1,
       ((qfSubstPoly σ ψ₁).2.add (qfSubstPoly σ ψ₂).2).add (PolyBound.const (130 * coreC + 20)))

/-- Uniform polynomial-size `EF0` substitution theorem for quantifier-free `PV₁` formulas:
under term-substitution equivalences `hσ`, `qfCircuit w₁ (φ.subst σ)` and `qfCircuit w₂ φ`
have `EF0`-provably equivalent outputs. -/
def ef_qf_subst {ctx₁ ctx₂ M : ℕ} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : PV1QFFormula false ctx₁) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx₂ * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx₁ * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (qfCircuit w₁ (φ.subst σ)).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (qfCircuit w₂ φ).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (hσ : ∀ (i : Fin ctx₁) {inNegS : Fin (ctx₂ * w₁) → FregeFormula M} {gS : ℕ → FregeFormula M},
      HasGates hyps (pv1FuncCircuit (σ i).toFunc w₁).gates inF₁ inNegS gS →
      EF0 hyps (vecEqFormula (termOutF (σ i) w₁ inF₁ inNegS gS) (argVecF inF₂ i)) B_in) :
    EF0 hyps
      (fregeIff (qfOutF w₁ (φ.subst σ) inF₁ inNeg₁ g₁) (qfOutF w₂ φ inF₂ inNeg₂ g₂))
      ((qfSubstPoly σ φ).1.eval (max w₁ w₂) * B_in +
        (qfSubstPoly σ φ).2.eval (max w₁ w₂)) :=
  match φ with
  | .bot =>
      let h1 := (qfCircuit_hasGates w₁ .bot h₁).down
      let h2 := (qfCircuit_hasGates w₂ .bot h₂).down
      EF0.le (by
        dsimp only [qfSubstPoly]; rw [PolyBound.eval_const, PolyBound.eval_const]
        generalize coreC = C; omega)
        (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
          dsimp only [qfOutF, PV1QFFormula.subst]; rw [h1, h2]))
  | .top =>
      let h1 := (qfCircuit_hasGates w₁ .top h₁).down
      let h2 := (qfCircuit_hasGates w₂ .top h₂).down
      EF0.le (by
        dsimp only [qfSubstPoly]; rw [PolyBound.eval_const, PolyBound.eval_const]
        generalize coreC = C; omega)
        (EF0.retype _ (EF0.iffRefl hyps fregeTop) (by
          dsimp only [qfOutF, PV1QFFormula.subst]; rw [h1, h2]))
  | .eq t₁ t₂ =>
      let W := max w₁ w₂
      let pL := ((lenPoly (t₁.subst σ).toFunc).max (lenPoly (t₂.subst σ).toFunc)).max
        ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc))
      let sp1 := qfCircuit_hasGates w₁ (.eq (t₁.subst σ) (t₂.subst σ)) h₁
      let sp2 := qfCircuit_hasGates w₂ (.eq t₁ t₂) h₂
      let d1 := ef_term_subst σ t₁ w₁ w₂ sp1.2.2.1 sp2.2.2.1 hσ
      let d2 := ef_term_subst σ t₂ w₁ w₂ sp1.2.2.2.1 sp2.2.2.2.1 hσ
      let hc := EF0.vecEqFormula_congr_wide
        (fun j _ => EF0.vecEqFormula_to_padEq d1 j)
        (fun j _ => EF0.vecEqFormula_to_padEq d2 j)
      let dAll := EF0.iffTrans (EF0.iffTrans sp1.2.2.2.2 hc) (EF0.iffSymm sp2.2.2.2.2)
      EF0.le (by
        have h1a : (lenPoly (t₁.subst σ).toFunc).eval w₁ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly (t₁.subst σ).toFunc).eval_mono (Nat.le_max_left _ _))
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ W) (PolyBound.le_eval_max_left _ _ W))
        have h1b : (lenPoly (t₂.subst σ).toFunc).eval w₁ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly (t₂.subst σ).toFunc).eval_mono (Nat.le_max_left _ _))
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ W) (PolyBound.le_eval_max_left _ _ W))
        have h2a : (lenPoly t₁.toFunc).eval w₂ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly t₁.toFunc).eval_mono (Nat.le_max_right _ _))
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ W) (PolyBound.le_eval_max_right _ _ W))
        have h2b : (lenPoly t₂.toFunc).eval w₂ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly t₂.toFunc).eval_mono (Nat.le_max_right _ _))
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ W) (PolyBound.le_eval_max_right _ _ W))
        have harith := qf_eq_subst_arith (B_in := B_in) h1a h1b h2a h2b (pL.eval_pos W)
          (PolyBound.le_eval_max_left (termSubstPoly σ t₁).1 (termSubstPoly σ t₂).1 W)
          (PolyBound.le_eval_max_left (termSubstPoly σ t₁).2 (termSubstPoly σ t₂).2 W)
          (PolyBound.le_eval_max_right (termSubstPoly σ t₁).1 (termSubstPoly σ t₂).1 W)
          (PolyBound.le_eval_max_right (termSubstPoly σ t₁).2 (termSubstPoly σ t₂).2 W)
        have hS : (qfSubstPoly σ (.eq t₁ t₂)).1.eval W =
            21 * pL.eval W * ((termSubstPoly σ t₁).1.max (termSubstPoly σ t₂).1).eval W := by
          dsimp only [qfSubstPoly, pL]; rw [PolyBound.eval_mul, eval_pScale]
        have hK : 21 * pL.eval W * ((termSubstPoly σ t₁).2.max (termSubstPoly σ t₂).2).eval W +
            (2300 * coreC + 301) * (pL.eval W * pL.eval W) ≤
            (qfSubstPoly σ (.eq t₁ t₂)).2.eval W := by
          dsimp only [qfSubstPoly, pL]
          have ha := PolyBound.le_eval_add
            ((pScale 20 pL).mul ((termSubstPoly σ t₁).2.max (termSubstPoly σ t₂).2))
            (pScale (2300 * coreC + 300) (pL.mul pL)) W
          rw [PolyBound.eval_mul, eval_pScale, eval_pScale_add, PolyBound.eval_mul] at ha
          exact ha
        rw [hS]; exact Nat.le_trans harith (Nat.add_le_add_left hK _)) dAll
  | .le t₁ t₂ =>
      let W := max w₁ w₂
      let pL := ((lenPoly (t₁.subst σ).toFunc).max (lenPoly (t₂.subst σ).toFunc)).max
        ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc))
      let sp1 := qfCircuit_hasGates w₁ (.le (t₁.subst σ) (t₂.subst σ)) h₁
      let sp2 := qfCircuit_hasGates w₂ (.le t₁ t₂) h₂
      let d1 := ef_term_subst σ t₁ w₁ w₂ sp1.2.2.1 sp2.2.2.1 hσ
      let d2 := ef_term_subst σ t₂ w₁ w₂ sp1.2.2.2.1 sp2.2.2.2.1 hσ
      let hc := EF0.vecLeF_congr_wide
        (fun j _ => EF0.vecEqFormula_to_padEq d1 j)
        (fun j _ => EF0.vecEqFormula_to_padEq d2 j)
      let dAll := EF0.iffTrans (EF0.iffTrans sp1.2.2.2.2 hc) (EF0.iffSymm sp2.2.2.2.2)
      EF0.le (by
        have h1a : (lenPoly (t₁.subst σ).toFunc).eval w₁ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly (t₁.subst σ).toFunc).eval_mono (Nat.le_max_left _ _))
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ W) (PolyBound.le_eval_max_left _ _ W))
        have h1b : (lenPoly (t₂.subst σ).toFunc).eval w₁ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly (t₂.subst σ).toFunc).eval_mono (Nat.le_max_left _ _))
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ W) (PolyBound.le_eval_max_left _ _ W))
        have h2a : (lenPoly t₁.toFunc).eval w₂ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly t₁.toFunc).eval_mono (Nat.le_max_right _ _))
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ W) (PolyBound.le_eval_max_right _ _ W))
        have h2b : (lenPoly t₂.toFunc).eval w₂ ≤ pL.eval W :=
          Nat.le_trans ((lenPoly t₂.toFunc).eval_mono (Nat.le_max_right _ _))
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ W) (PolyBound.le_eval_max_right _ _ W))
        have harith := qf_le_subst_arith (B_in := B_in) h1a h1b h2a h2b (pL.eval_pos W)
          (PolyBound.le_eval_max_left (termSubstPoly σ t₁).1 (termSubstPoly σ t₂).1 W)
          (PolyBound.le_eval_max_left (termSubstPoly σ t₁).2 (termSubstPoly σ t₂).2 W)
          (PolyBound.le_eval_max_right (termSubstPoly σ t₁).1 (termSubstPoly σ t₂).1 W)
          (PolyBound.le_eval_max_right (termSubstPoly σ t₁).2 (termSubstPoly σ t₂).2 W)
        have hS : (qfSubstPoly σ (.le t₁ t₂)).1.eval W =
            31 * pL.eval W * ((termSubstPoly σ t₁).1.max (termSubstPoly σ t₂).1).eval W := by
          dsimp only [qfSubstPoly, pL]; rw [PolyBound.eval_mul, eval_pScale]
        have hK : 31 * pL.eval W * ((termSubstPoly σ t₁).2.max (termSubstPoly σ t₂).2).eval W +
            (2500 * coreC + 501) * (pL.eval W * pL.eval W) ≤
            (qfSubstPoly σ (.le t₁ t₂)).2.eval W := by
          dsimp only [qfSubstPoly, pL]
          have ha := PolyBound.le_eval_add
            ((pScale 30 pL).mul ((termSubstPoly σ t₁).2.max (termSubstPoly σ t₂).2))
            (pScale (2500 * coreC + 500) (pL.mul pL)) W
          rw [PolyBound.eval_mul, eval_pScale, eval_pScale_add, PolyBound.eval_mul] at ha
          exact ha
        rw [hS]; exact Nat.le_trans harith (Nat.add_le_add_left hK _)) dAll
  | .neg ψ =>
      let sp1 := qfCircuit_hasGates w₁ (.neg (ψ.subst σ)) h₁
      let sp2 := qfCircuit_hasGates w₂ (.neg ψ) h₂
      let d := ef_qf_subst σ ψ w₁ w₂ sp1.2.1 sp2.2.1 hσ
      let dAll := EF0.iffTrans (EF0.iffTrans sp1.2.2 (EF0.iffNot d)) (EF0.iffSymm sp2.2.2)
      EF0.le (by
        dsimp only [qfSubstPoly]
        have ha := PolyBound.le_eval_add (qfSubstPoly σ ψ).2 (PolyBound.const (10 * coreC + 10))
          (max w₁ w₂)
        rw [PolyBound.eval_const] at ha
        generalize coreC = C at ha ⊢; omega) dAll
  | .conj ψ₁ ψ₂ =>
      let sp1 := qfCircuit_hasGates w₁ (.conj (ψ₁.subst σ) (ψ₂.subst σ)) h₁
      let sp2 := qfCircuit_hasGates w₂ (.conj ψ₁ ψ₂) h₂
      let d1 := ef_qf_subst σ ψ₁ w₁ w₂ sp1.2.2.1 sp2.2.2.1 hσ
      let d2 := ef_qf_subst σ ψ₂ w₁ w₂ sp1.2.2.2.1 sp2.2.2.2.1 hσ
      let dAll := EF0.iffTrans (EF0.iffTrans sp1.2.2.2.2 (EF0.iffAnd d1 d2))
        (EF0.iffSymm sp2.2.2.2.2)
      EF0.le (by
        dsimp only [qfSubstPoly]
        have hS := PolyBound.le_eval_add (qfSubstPoly σ ψ₁).1 (qfSubstPoly σ ψ₂).1 (max w₁ w₂)
        have hK1 := PolyBound.le_eval_add (qfSubstPoly σ ψ₁).2 (qfSubstPoly σ ψ₂).2 (max w₁ w₂)
        have hK2 := PolyBound.le_eval_add ((qfSubstPoly σ ψ₁).2.add (qfSubstPoly σ ψ₂).2)
          (PolyBound.const (30 * coreC + 20)) (max w₁ w₂)
        rw [PolyBound.eval_const] at hK2
        have hSm := Nat.mul_le_mul_right B_in hS
        rw [Nat.add_mul] at hSm
        generalize coreC = C at hK2 ⊢; omega) dAll
  | .disj ψ₁ ψ₂ =>
      let sp1 := qfCircuit_hasGates w₁ (.disj (ψ₁.subst σ) (ψ₂.subst σ)) h₁
      let sp2 := qfCircuit_hasGates w₂ (.disj ψ₁ ψ₂) h₂
      let d1 := ef_qf_subst σ ψ₁ w₁ w₂ sp1.2.2.1 sp2.2.2.1 hσ
      let d2 := ef_qf_subst σ ψ₂ w₁ w₂ sp1.2.2.2.1 sp2.2.2.2.1 hσ
      let dAll := EF0.iffTrans (EF0.iffTrans sp1.2.2.2.2 (EF0.iffOr d1 d2))
        (EF0.iffSymm sp2.2.2.2.2)
      EF0.le (by
        dsimp only [qfSubstPoly]
        have hS := PolyBound.le_eval_add (qfSubstPoly σ ψ₁).1 (qfSubstPoly σ ψ₂).1 (max w₁ w₂)
        have hK1 := PolyBound.le_eval_add (qfSubstPoly σ ψ₁).2 (qfSubstPoly σ ψ₂).2 (max w₁ w₂)
        have hK2 := PolyBound.le_eval_add ((qfSubstPoly σ ψ₁).2.add (qfSubstPoly σ ψ₂).2)
          (PolyBound.const (30 * coreC + 20)) (max w₁ w₂)
        rw [PolyBound.eval_const] at hK2
        have hSm := Nat.mul_le_mul_right B_in hS
        rw [Nat.add_mul] at hSm
        generalize coreC = C at hK2 ⊢; omega) dAll
  | .impl ψ₁ ψ₂ =>
      let sp1 := qfCircuit_hasGates w₁ (.impl (ψ₁.subst σ) (ψ₂.subst σ)) h₁
      let sp2 := qfCircuit_hasGates w₂ (.impl ψ₁ ψ₂) h₂
      let d1 := ef_qf_subst σ ψ₁ w₁ w₂ sp1.2.2.1 sp2.2.2.1 hσ
      let d2 := ef_qf_subst σ ψ₂ w₁ w₂ sp1.2.2.2.1 sp2.2.2.2.1 hσ
      let dAll := EF0.iffTrans (EF0.iffTrans sp1.2.2.2.2 (EF0.iffImp d1 d2))
        (EF0.iffSymm sp2.2.2.2.2)
      EF0.le (by
        dsimp only [qfSubstPoly]
        have hS := PolyBound.le_eval_add (qfSubstPoly σ ψ₁).1 (qfSubstPoly σ ψ₂).1 (max w₁ w₂)
        have hK1 := PolyBound.le_eval_add (qfSubstPoly σ ψ₁).2 (qfSubstPoly σ ψ₂).2 (max w₁ w₂)
        have hK2 := PolyBound.le_eval_add ((qfSubstPoly σ ψ₁).2.add (qfSubstPoly σ ψ₂).2)
          (PolyBound.const (130 * coreC + 20)) (max w₁ w₂)
        rw [PolyBound.eval_const] at hK2
        have hSm := Nat.mul_le_mul_right B_in hS
        rw [Nat.add_mul] at hSm
        generalize coreC = C at hK2 ⊢; omega) dAll

/-- Uniform polynomial-size `EF0` variable-renaming equivalence for a `PV1QFFormula`. -/
def ef_qf_rename {ctx₁ ctx₂ M : ℕ} (r : Fin ctx₁ → Fin ctx₂)
    (φ : PV1QFFormula false ctx₁) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx₂ * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx₁ * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (qfCircuit w₁ (φ.rename r)).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (qfCircuit w₂ φ).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin ctx₁, EF0 hyps (vecEqFormula (argVecF inF₁ (r i)) (argVecF inF₂ i)) B_in) :
    EF0 hyps (fregeIff (qfOutF w₁ (φ.rename r) inF₁ inNeg₁ g₁) (qfOutF w₂ φ inF₂ inNeg₂ g₂))
      ((qfSubstPoly (fun i => .var (r i)) φ).1.eval (max w₁ w₂) *
          ((max w₁ w₂ + 1) * (B_in + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5) + coreC) +
        (qfSubstPoly (fun i => .var (r i)) φ).2.eval (max w₁ w₂)) := by
  have heq := qf_rename_eq_subst r φ
  have h1' : HasGates hyps (qfCircuit w₁ (φ.subst (fun i => .var (r i)))).gates inF₁ inNeg₁ g₁ := by
    rw [← heq]; exact h₁
  have d := ef_qf_subst (fun i => .var (r i)) φ w₁ w₂ h1' h₂
    (B_in := (max w₁ w₂ + 1) * (B_in + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5) + coreC)
    (fun i {_ _} hS =>
    let hsp := (pv1FuncCircuit_hasGates (.proj (r i)) w₁ hS).down
    let da := efAlignedVecEqCongr (h_in i)
      (vecPadF_eq_of_eq_vecPadF _ _ hsp (by simp only [lenPoly, PolyBound.eval_id]; omega))
      (fun _ => rfl)
    EF0.le (by
      have hlen : (lenPoly (.proj (r i) : PV1Func false ctx₂)).eval w₁ = w₁ + 1 := by
        simp only [lenPoly, PolyBound.eval_id]
      rw [hlen]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (by omega : max (w₁ + 1) w₂ ≤ max w₁ w₂ + 1)) coreC) da)
  exact EF0.retype _ d (by rw [heq])

/-- Uniform polynomial-size `EF0` congruence for a `PV1QFFormula` across possibly distinct
input bit-widths `w₁` and `w₂`. -/
def ef_qf_congr {ctx M : ℕ} (φ : PV1QFFormula false ctx) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (qfCircuit w₁ φ).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (qfCircuit w₂ φ).gates inF₂ inNeg₂ g₂) {B_in : ℕ}
    (h_in : ∀ i : Fin ctx, EF0 hyps (vecEqFormula (argVecF inF₁ i) (argVecF inF₂ i)) B_in) :
    EF0 hyps (fregeIff (qfOutF w₁ φ inF₁ inNeg₁ g₁) (qfOutF w₂ φ inF₂ inNeg₂ g₂))
      ((qfSubstPoly (fun i => .var i) φ).1.eval (max w₁ w₂) *
          ((max w₁ w₂ + 1) * (B_in + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5) + coreC) +
        (qfSubstPoly (fun i => .var i) φ).2.eval (max w₁ w₂)) := by
  have hid := qf_rename_id φ
  have h1' : HasGates hyps (qfCircuit w₁ (φ.rename id)).gates inF₁ inNeg₁ g₁ := by
    rw [hid]; exact h₁
  have d := ef_qf_rename id φ w₁ w₂ h1' h₂ h_in
  exact EF0.retype _ d (by rw [hid])

/-- Polynomial `EF0` bound for transferring canonical `HasGates` witnesses of `σ i` to arbitrary
copies of `pv1FuncCircuit (σ i).toFunc w₁` inside a formula substitution. -/
def substCopyPoly {ctx₁ ctx₂ : ℕ} (σ : Fin ctx₁ → PV1Term false ctx₂) : PolyBound :=
  let pS := maxPolyFin fun i => funcSamePoly (σ i).toFunc
  let pL := (maxPolyFin fun i => lenPoly (σ i).toFunc).max pId
  pS.add (pScale (1300 * coreC) pL)

/-- Specializes `ef_qf_subst` to a single canonical `HasGates` witness for each substituted term
`σ i`, deriving equivalence against any fresh subcircuit copy via `ef_func_same_inputs`. -/
def ef_qf_subst_with_copies {ctx₁ ctx₂ M : ℕ} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : PV1QFFormula false ctx₁) (w₁ w₂ : ℕ) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin (ctx₂ * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin (ctx₁ * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    {inNegC : Fin ctx₁ → Fin (ctx₂ * w₁) → FregeFormula M} {gC : Fin ctx₁ → ℕ → FregeFormula M}
    (h₁ : HasGates hyps (qfCircuit w₁ (φ.subst σ)).gates inF₁ inNeg₁ g₁)
    (h₂ : HasGates hyps (qfCircuit w₂ φ).gates inF₂ inNeg₂ g₂)
    (hGate : ∀ i : Fin ctx₁,
      HasGates hyps (pv1FuncCircuit (σ i).toFunc w₁).gates inF₁ (inNegC i) (gC i)) {B_eq : ℕ}
    (hEq : ∀ i : Fin ctx₁,
      EF0 hyps (vecEqFormula (termOutF (σ i) w₁ inF₁ (inNegC i) (gC i)) (argVecF inF₂ i)) B_eq) :
    EF0 hyps
      (fregeIff (qfOutF w₁ (φ.subst σ) inF₁ inNeg₁ g₁) (qfOutF w₂ φ inF₂ inNeg₂ g₂))
      ((qfSubstPoly σ φ).1.eval (max w₁ w₂) *
          (B_eq + (substCopyPoly σ).eval (max w₁ w₂)) +
        (qfSubstPoly σ φ).2.eval (max w₁ w₂)) :=
  let W := max w₁ w₂
  ef_qf_subst σ φ w₁ w₂ h₁ h₂ (fun i {_ _} hS =>
    let dSame := ef_func_same_inputs (σ i).toFunc w₁ hS (hGate i)
    let dTr := EF0.mp (hEq i) (EF0.mp dSame (EF0.vecEqFormula_trans hyps _ _ _))
    EF0.le (by
      have hSame : (funcSamePoly (σ i).toFunc).eval w₁ ≤
          (maxPolyFin fun j => funcSamePoly (σ j).toFunc).eval W :=
        Nat.le_trans (le_eval_maxPolyFin (fun j => funcSamePoly (σ j).toFunc) i w₁)
          ((maxPolyFin fun j => funcSamePoly (σ j).toFunc).eval_mono (Nat.le_max_left _ _))
      let pL := (maxPolyFin fun j => lenPoly (σ j).toFunc).max pId
      have hL1 : (lenPoly (σ i).toFunc).eval w₁ ≤ pL.eval W :=
        Nat.le_trans (le_eval_maxPolyFin (fun j => lenPoly (σ j).toFunc) i w₁)
          (Nat.le_trans ((maxPolyFin fun j => lenPoly (σ j).toFunc).eval_mono (Nat.le_max_left _ _))
            (PolyBound.le_eval_max_left _ _ W))
      have hL2 : w₂ + 1 ≤ pL.eval W := by
        have : max w₁ w₂ + 1 ≤ pL.eval W := by
          simpa only [pL, pId, PolyBound.eval_id] using
            PolyBound.le_eval_max_right (maxPolyFin fun j => lenPoly (σ j).toFunc) pId W
        omega
      have htr : ((lenPoly (σ i).toFunc).eval w₁ + (lenPoly (σ i).toFunc).eval w₁ + w₂ + 1) *
          (420 * coreC) + 2 ≤ (pScale (1300 * coreC) pL).eval W := by
        rw [eval_pScale]
        have hpos : 1 ≤ pL.eval W := pL.eval_pos W
        have hsum : (lenPoly (σ i).toFunc).eval w₁ + (lenPoly (σ i).toFunc).eval w₁ + w₂ + 1 ≤
            3 * pL.eval W := by omega
        have hC : 1 ≤ coreC := by have := coreC_ge; omega
        generalize coreC = C at hC ⊢
        have hm := Nat.mul_le_mul_right (420 * C) hsum
        have h3 : 3 * pL.eval W * (420 * C) = (1260 * C) * pL.eval W := by
          calc _ = 3 * (420 * C) * pL.eval W := by ac_rfl
            _ = _ := congrArg (· * pL.eval W) (by omega)
        have h2 : 2 ≤ 2 * pL.eval W := Nat.le_mul_of_pos_right 2 hpos
        rw [h3] at hm
        have hadd := Nat.add_le_add hm h2
        rw [← Nat.add_mul] at hadd
        exact Nat.le_trans hadd (Nat.mul_le_mul_right (pL.eval W) (by omega))
      have htot := PolyBound.le_eval_add
        (maxPolyFin fun j => funcSamePoly (σ j).toFunc) (pScale (1300 * coreC) pL) W
      dsimp only [substCopyPoly, pL, W] at htot htr hSame ⊢
      omega) dTr)

end PNP.PV1ToExtendedFregeCongruence
