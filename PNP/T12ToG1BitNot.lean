/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.S12ToEFBridge
import PNP.KPTStudentTeacherAndT12PLS

/-!
# Propositional `G_1^*` Compilation of `T¹₂` Order Dichotomy & Highest-Bit Case Analysis

This module establishes the `T¹₂` formula and sequent bridges into `translateBussFormPol`,
compiles `eqSymm`, `minLeLeft`, `minLeRight`, and `leOrGt` into uniform polynomial-size
tree-like `G_1^*` proofs, and builds the linear `(W + 1)`-way highest-bit dichotomy and pure
`G_0^*` dominance combinators used to evaluate `onesLenFunc`, `shrPV1`, and `bitNotLenPV1`
(Krajíček & Pudlák 1990; Krajíček 1995, Ch. 9).

## Contents

1. **Section 1 — `T¹₂` Formula/Sequent Bridges & `eqSymm`:**
   Definitional agreement bridges (`succPV1 = succFunc`, `bitLenPV1 = bitLenFunc`),
   `translateT12FormPol`, `translateT12SeqPol`, `translateT12Seq`, and `g1StarB_t12_eqSymm`.
2. **Section 2 — Propositional `minLeLeft`, `minLeRight`, and `leOrGt` in `G_1^*`:**
   `min(t₁, t₂) ≤ t₁`, `min(t₁, t₂) ≤ t₂`, and discrete order dichotomy `t₁ ≤ t₂ ∨ t₂ + 1 ≤ t₁`.
3. **Section 3 — Linear `(W + 1)`-Way Highest-Bit Dichotomy & Pure `G_0^*` Dominance:**
   `gStarB_highestBit_cases`, `g0StarB_notIsZero_of_bitTop`, `g0StarB_le_of_bitTop_and_tailBot`,
   `g0StarB_le_onesWord`, and gate-free right-shift monotonicity `g0StarB_shr_le_self`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: `T¹₂` Formula/Sequent Bridges & Elementary `T12BasicAx` Schemas -/

/-- Definitional identity between `KPTStudentTeacherAndT12PLS.evalTermPure` and
`BussS12Witnessing.evalTermPure`. -/
theorem kpt_evalTermPure_eq {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ t = evalTermPure ρ t := rfl

/-- Definitional identity between pure `succPV1` and `BussS12Witnessing.succFunc`. -/
theorem kpt_succPV1_eq : succPV1 (b := false) = succFunc := rfl

/-- Definitional identity between pure `bitLenPV1` and `BussS12Witnessing.bitLenFunc`. -/
theorem kpt_bitLenPV1_eq : bitLenPV1 (b := false) = bitLenFunc := rfl

/-- Definitional identity between pure `KPTStudentTeacherAndT12PLS.bitLenTerm` and
`BussS12Witnessing.bitLenTerm`. -/
theorem kpt_bitLenTerm_eq {ctx : Nat} (t : PV1Term false ctx) :
    PNP.KPTStudentTeacherAndT12PLS.bitLenTerm (b := false) t = bitLenTerm t := rfl

/-- `sharpToBussForm` on an embedded quantifier-free `PV₁` formula agrees with `ofPV1QF`. -/
theorem sharpToBussForm_ofQF {ctx : Nat} :
    ∀ q : PV1QFFormula false ctx, sharpToBussForm (.ofQF q) = ofPV1QF q
  | .bot | .top | .eq _ _ | .le _ _ => rfl
  | .neg φ => congrArg BussForm.neg (sharpToBussForm_ofQF φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (sharpToBussForm_ofQF φ) (sharpToBussForm_ofQF ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (sharpToBussForm_ofQF φ) (sharpToBussForm_ofQF ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (sharpToBussForm_ofQF φ) (sharpToBussForm_ofQF ψ)

/-- Polarity-indexed propositional translation of a `T¹₂` `Sigma1bFormula`. -/
def translateT12FormPol (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (φ : Sigma1bFormula ctx) : QForm :=
  translateBussFormPol pol m env (sigma1bToBussForm φ)

/-- Polarity-indexed propositional translation of a list of `T¹₂` `Sigma1bFormula`s. -/
def translateT12SeqPol (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (fs : List (Sigma1bFormula ctx)) : List QForm :=
  translateSeqPol pol m env (fs.map sigma1bToBussForm)

/-- Canonical `Σ^q_1` propositional translation of a list of `T¹₂` `Sigma1bFormula`s at bit-bounds `m`. -/
def translateT12Seq {ctx : Nat} (m : Fin ctx → Nat) (fs : List (Sigma1bFormula ctx)) : List QForm :=
  fs.map (translateSigma1b m)

/-- `translateT12Seq m fs` agrees with `translateT12SeqPol true m (stdVarEnv m) fs`. -/
theorem translateT12Seq_eq_pol {ctx : Nat} (m : Fin ctx → Nat) (fs : List (Sigma1bFormula ctx)) :
    translateT12Seq m fs = translateT12SeqPol true m (stdVarEnv m) fs := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
      simp only [translateT12Seq, translateT12SeqPol, translateSeqPol, List.map_cons] at ih ⊢
      exact congrArg (_ :: ·) ih

/-- Every list of `Sigma1bFormula`s maps via `sigma1bToBussForm` to an `AllSigma1b` list. -/
theorem allSigma1b_map_sigma1bToBussForm {ctx : Nat} :
    ∀ fs : List (Sigma1bFormula ctx), AllSigma1b (fs.map sigma1bToBussForm)
  | [] => fun _ h => nomatch h
  | φ :: rest => allSigma1b_cons_iff.mpr
      ⟨isSigma1b_sigma1bToBussForm φ, allSigma1b_map_sigma1bToBussForm rest⟩

/-- `translateT12SeqPol` commutes with first-order variable renaming. -/
theorem translateT12SeqPol_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (pol : Bool) (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i))
    (hQF : ∀ i, BitVecQFree (env i)) (fs : List (Sigma1bFormula ctx₁)) :
    translateT12SeqPol pol m env (fs.map (Sigma1bFormula.rename r)) =
      translateT12SeqPol pol (fun i => m (r i)) (fun i => env (r i)) fs := by
  have hMap : (fs.map (Sigma1bFormula.rename r)).map sigma1bToBussForm =
      (fs.map sigma1bToBussForm).map (·.rename r) := by
    induction fs with
    | nil => rfl
    | cons φ rest ih =>
        simp only [List.map_cons, sigma1bToBussForm_rename]
        exact congrArg (_ :: ·) ih
  dsimp only [translateT12SeqPol]
  rw [hMap]
  exact translateSeqPol_map_rename r pol m env hQF (fs.map sigma1bToBussForm)

/-- Cast the leading RHS formula of a `GStarBounded` derivation along an equality `R₁ = R₂`. -/
private def GStarBounded.castHeadR {r : Nat} {Γ Δ : List QForm} {R₁ R₂ : QForm} {B : Nat}
    (d : GStarBounded r Γ (R₁ :: Δ) B) (h : R₁ = R₂) : GStarBounded r Γ (R₂ :: Δ) B := by
  cases h; exact d

/-- Convert `GStarBounded r Γ Δ B` to `GStarBounded r Γ Δ (0 + B)`. -/
private def GStarBounded.toZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ B) : GStarBounded r Γ Δ (0 + B) :=
  d.mono (Nat.le_of_eq (Nat.zero_add B).symm)

/-- Convert `GStarBounded r Γ Δ (0 + B)` to `GStarBounded r Γ Δ B`. -/
private def GStarBounded.ofZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ (0 + B)) : GStarBounded r Γ Δ B :=
  d.mono (Nat.le_of_eq (Nat.zero_add B))

/-- Pure `Nat` budget bound for `g1StarB_t12_eqSymm`. -/
private theorem t12_eqSymm_arith (C1 C2 W1 W2 wS cS Out : Nat)
    (hW1 : W1 ≤ wS) (hW2 : W2 ≤ wS) (hC : C1 + C2 ≤ cS)
    (hOut : cS + 40000 * wS + 60000 ≤ Out) :
    (C2 + (((Nat.max W1 W2 + 1) * 21500 + 21500) + Nat.max W2 W1 * 1430 + 1500 +
        C1 + Nat.max W2 W1 * 4320 + 16 * Nat.max W2 W1 + 16 * W1 + 4500) +
      Nat.max W2 W1 * 4320 + 16 * W2 + 16 * Nat.max W2 W1 + 4500) ≤ Out := by
  have hm12 : Nat.max W1 W2 ≤ wS := Nat.max_le.mpr ⟨hW1, hW2⟩
  have hm21 : Nat.max W2 W1 ≤ wS := Nat.max_le.mpr ⟨hW2, hW1⟩
  omega

/-- Body polynomial envelope for `T12BasicAx.eqSymm`. -/
def t12EqSymmBodyPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  let wS := (termBitPoly t₁).add (termBitPoly t₂)
  let cS := (termCongrPoly t₁).add (termCongrPoly t₂)
  (cS.add ((PolyBound.const 40000).mul wS)).add (PolyBound.const 60000)

/-- Full polynomial envelope for `T12BasicAx.eqSymm`. -/
def t12EqSymmPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  impAtomEqPoly (t12EqSymmBodyPoly t₁ t₂) t₁ t₂ t₂ t₁

/-- `G_1^*` compilation of `T12BasicAx.eqSymm`: `(t₁ = t₂) → (t₂ = t₁)`. -/
def g1StarB_t12_eqSymm {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.impl (.eq t₁ t₂) (.eq t₂ t₁)) :: Δ)
      (polyCost ((t12EqSymmPoly t₁ t₂).eval M) Γ Δ) :=
  g1StarB_proveImpEqEqR env hA hM t₁ t₂ t₂ t₁ (t12EqSymmBodyPoly t₁ t₂) Γ Δ
    (fun bL bR {Γ' Δ'} B' hEqL hDefL hDefR dCont => by
      let r1L := compileTerm QCircuit.empty m env t₁
      let r2L := compileTerm r1L.circuit m env t₂
      let hSzL := r1L.circuit.size_le_of_extends r2L.ext
      let rEqL := addBvEqFlex r2L.circuit r1L.wires r2L.wires
        (fun j => Nat.lt_of_lt_of_le (r1L.lt j) hSzL) r2L.lt
      have eEqL : rEqL.circuit.Extends (compileEqCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
      have e2L : r2L.circuit.Extends (compileEqCircuit m env t₁ t₂).1 :=
        r2L.circuit.extends_of_logicExtends rEqL.ext
      have e1L : r1L.circuit.Extends (compileEqCircuit m env t₁ t₂).1 :=
        r1L.circuit.extends_trans r2L.ext e2L
      let r2R := compileTerm QCircuit.empty m env t₂
      let r1R := compileTerm r2R.circuit m env t₁
      let hSzR := r2R.circuit.size_le_of_extends r1R.ext
      let rEqR := addBvEqFlex r1R.circuit r2R.wires r1R.wires
        (fun j => Nat.lt_of_lt_of_le (r2R.lt j) hSzR) r1R.lt
      have e1R : r1R.circuit.Extends (compileEqCircuit m env t₂ t₁).1 :=
        r1R.circuit.extends_of_logicExtends rEqR.ext
      have e2R : r2R.circuit.Extends (compileEqCircuit m env t₂ t₁).1 :=
        r2R.circuit.extends_trans r1R.ext e1R
      have hu1L := bitVecAtom_circuitBitVec bL r1L.wires
      have hu2L := bitVecAtom_circuitBitVec bL r2L.wires
      have hu2R := bitVecAtom_circuitBitVec bR r2R.wires
      have hu1R := bitVecAtom_circuitBitVec bR r1R.wires
      let dChain := g0StarB_chain_bvEq hu2R hu2L hu1R
        (fun {_} B1 hSub1 dB1 =>
          g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2R e2L B1
            (fun φ hφ => hSub1 φ (hDefR φ hφ))
            (fun φ hφ => hSub1 φ (hDefL φ hφ)) dB1)
        (fun {_} B2 hSub2 dB2 =>
          g0StarB_chain_bvEq hu2L hu1L hu1R
            (fun {_} B3 hSub3 dB3 =>
              g0StarB_symm_bvEq hu2L hu1L
                (fun B4 dB4 =>
                  g0StarB_addBvEqFlex_elim eEqL B4
                    (fun φ hφ => hSub3 φ (hSub2 φ (hDefL φ hφ)))
                    (hSub3 _ (hSub2 _ hEqL)) dB4)
                dB3)
            (fun {_} B3 hSub3 dB3 =>
              g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1L e1R B3
                (fun φ hφ => hSub3 φ (hSub2 φ (hDefL φ hφ)))
                (fun φ hφ => hSub3 φ (hSub2 φ (hDefR φ hφ))) dB3)
            dB2)
        dCont
      refine dChain.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      let W1 := termWidth m t₁; let W2 := termWidth m t₂
      let wS := (termBitPoly t₁).add (termBitPoly t₂)
      let cS := (termCongrPoly t₁).add (termCongrPoly t₂)
      have hW1 : W1 ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
      have hW2 : W2 ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
      have hw := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hc := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
      have ha1 := PolyBound.le_eval_add cS ((PolyBound.const 40000).mul wS) M
      have ha2 := PolyBound.le_eval_add (cS.add ((PolyBound.const 40000).mul wS))
        (PolyBound.const 60000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      simp only [Nat.max_self]
      exact t12_eqSymm_arith ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M) W1 W2
        (wS.eval M) (cS.eval M) ((t12EqSymmBodyPoly t₁ t₂).eval M)
        (Nat.le_trans hW1 (Nat.le_trans (Nat.le_add_right _ _) hw))
        (Nat.le_trans hW2 (Nat.le_trans (Nat.le_add_left _ _) hw))
        hc (by dsimp only [t12EqSymmBodyPoly, wS, cS] at ha1 ha2 ⊢; omega))

/-! ## Section 2: Propositional `minLeLeft`, `minLeRight`, and `leOrGt` in `G_1^*` -/

/-- For a width-`1` `addIsZero` gate `rZ`, `.neg (.fvar (b + rZ.wire))` implies `.fvar (b + ws 0)`. -/
private def g0StarB_oneBit_of_notIsZero {c cTot : QCircuit} (ws : Fin 1 → Nat)
    (hlt : ∀ j, ws j < c.size) (hExt : (addIsZero c ws hlt).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hNotZ : .neg (.fvar (b + (addIsZero c ws hlt).wire)) ∈ Γ) :
    GStarBounded 0 Γ (.fvar (b + ws 0) :: Δ) (polyCost 8000 Γ Δ) := by
  let w0 := QForm.fvar (b + ws 0)
  let zW := QForm.fvar (b + (addIsZero c ws hlt).wire)
  let ΓF := QForm.neg w0 :: Γ
  let q0 := qIff w0 .bot
  let dQ0 : GStarBounded 0 ΓF (q0 :: w0 :: Δ) (polyCost 1400 ΓF (w0 :: Δ)) :=
    (g0StarBRule (k := 1) ![w0] (fun r => by fin_cases r; rfl)
      [.neg (.var 0)] (BoolForm.iff (.var 0) .bot) ΓF (w0 :: Δ) (by decide)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castHeadR rfl
  let dZ : GStarBounded 0 (q0 :: ΓF) (zW :: w0 :: Δ) (polyCost (1 * 1500 + 1500) (q0 :: ΓF) (w0 :: Δ)) :=
    g0StarB_addIsZero_intro ws hlt hExt (Γ := q0 :: ΓF) (Δ := w0 :: Δ)
      (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDef φ hφ)))
      (fun j => by fin_cases j; exact List.mem_cons_self)
  let dContra : GStarBounded 0 (zW :: q0 :: ΓF) (w0 :: Δ)
      (polyCost 1400 (zW :: q0 :: ΓF) (w0 :: Δ)) :=
    (g0StarBRuleR (k := 2) ![zW, w0] (fun r => by fin_cases r <;> rfl)
      [.var 0, .neg (.var 0)] (.var 1) (zW :: q0 :: ΓF) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hNotZ)))
      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR rfl
  let dCutZ := g0StarBCutPolyGen (Q := zW) 1 rfl (Nat.le_refl 1) dZ dContra
  let dFalse := g0StarBCutPolyGen (Q := q0) 7 (isQFree_qIff rfl rfl)
    (by dsimp only [q0, qIff, w0]; simp only [qSize]; decide) dQ0 dCutZ
  let dTrue : GStarBounded 0 (w0 :: Γ) (w0 :: Δ) (polyCost 10 (w0 :: Γ) (w0 :: Δ)) :=
    (GStarBounded.ax w0 (Γ := w0 :: Γ) (Δ := w0 :: Δ)
      List.mem_cons_self List.mem_cons_self).mono (by
        have hs := seqSize_le_polyCost (w0 :: Γ) (w0 :: Δ)
        exact Nat.le_trans hs (polyCost_mono (by decide : 1 ≤ 10) _ _))
  exact ((g0StarB_caseSplit w0 1 rfl (Nat.le_refl 1) dTrue dFalse).dropRPoly
    (R := w0) (Rsz := 1) (Nat.le_refl 1)).mono (polyCost_mono (by decide) Γ Δ)

/-- Transfer any `LeChain Γ u v N PStep` forward along `bvBitEq u u'` and `bvBitEq v v'`. -/
private def LeChain.transferBvEqFwd {W₁ W₂ W₃ W₄ N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {u' : BitVecQ W₃} {v' : BitVecQ W₄}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hu' : BitVecAtom u') (hv' : BitVecAtom v')
    (ch : LeChain Γ u v N PStep)
    (hU : ∀ k < Nat.max W₁ W₃, bvBitEq u u' k ∈ Γ)
    (hV : ∀ k < Nat.max W₂ W₄, bvBitEq v v' k ∈ Γ) :
    LeChain Γ u' v' N (PStep + 5000) where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := fun Γ' Δ' hSub => (ch.base Γ' Δ' hSub).mono (polyCost_mono (by omega) _ _)
  step := fun k hk Γ' Δ' hSub => by
    let goal := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u' k) (bitAt v' k) (ch.wire k))
    let qS := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
    let dS := ch.step k hk Γ' (goal :: Δ') hSub
    let dEqU := g0StarB_bvBitEq_any hu hu' (qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (hSub _ (hU j hj))) k
    let dEqV := g0StarB_bvBitEq_any hv hv' (bvBitEq u u' k :: qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub _ (hV j hj)))) k
    let dFin := g0StarBRuleR (k := 6)
      ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k, bitAt u' k, bitAt v' k]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        · exact isQFree_bitAt hu k
        · exact isQFree_bitAt hv k
        · exact (ch.wire_atom k (Nat.le_of_lt hk)).1
        · exact isQFree_bitAt hu' k
        · exact isQFree_bitAt hv' k)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 1) (.var 4), BoolForm.iff (.var 2) (.var 5)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 4) (.var 5) (.var 3)))
      (bvBitEq v v' k :: bvBitEq u u' k :: qS :: Γ') Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu k)
        · exact Nat.le_of_eq (qSize_bitAt hv k)
        · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu' k)
        · exact Nat.le_of_eq (qSize_bitAt hv' k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
    have hSzS : qSize qS ≤ 30 := by
      dsimp only [qS, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hSzG : qSize goal ≤ 30 := by
      dsimp only [goal, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu' k) (qSize_bitAt hv' k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hQFS : IsQFree qS = true := isQFree_qIff
      (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
      (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hk)).1)
    exact ((g0StarBCutPolyGen 30 hQFS hSzS dS
      (g0StarBCutPolyGen 7 (isQFree_bvBitEq hu hu' k) (Nat.le_of_eq (qSize_bvBitEq hu hu' k)) dEqU
        (g0StarBCutPolyGen 7 (isQFree_bvBitEq hv hv' k) (Nat.le_of_eq (qSize_bvBitEq hv hv' k)) dEqV
          (dFin.castHeadR rfl)))).dropRPoly hSzG).mono
      (polyCost_mono (by omega) Γ' Δ')

/-- Body polynomial envelope for `T12BasicAx.minLeLeft` and `minLeRight`. -/
def t12MinLeBodyPoly {ctx : Nat} (t₁ t₂ tTarget : PV1Term false ctx) : PolyBound :=
  let wP := (termBitPoly t₁).add (termBitPoly t₂)
  let cP := ((termCongrPoly t₁).add (termCongrPoly t₂)).add (termCongrPoly tTarget)
  (cP.add ((PolyBound.const 400000).mul wP)).add (PolyBound.const 500000)

/-- Full polynomial envelope for `T12BasicAx.minLeLeft`. -/
def t12MinLeLeftPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  proveLePoly (t12MinLeBodyPoly t₁ t₂ t₁) (minTerm t₁ t₂) t₁

/-- Full polynomial envelope for `T12BasicAx.minLeRight`. -/
def t12MinLeRightPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  proveLePoly (t12MinLeBodyPoly t₁ t₂ t₂) (minTerm t₁ t₂) t₂

/-- `G_1^*` compilation of `T12BasicAx.minLeLeft`: `min(t₁, t₂) ≤ t₁`. -/
def g1StarB_t12_minLeLeft {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le (minTerm t₁ t₂) t₁) :: Δ)
      (polyCost ((t12MinLeLeftPoly t₁ t₂).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM (minTerm t₁ t₂) t₁ (t12MinLeBodyPoly t₁ t₂ t₁) Γ Δ
    (fun b {Γ' Δ'} _ hDef => by
      let W₁ := termWidth m t₁; let W₂ := termWidth m t₂; let W := Nat.max W₁ W₂
      let cTot := (compileLeCircuit m env (minTerm t₁ t₂) t₁).1
      let outW := (compileLeCircuit m env (minTerm t₁ t₂) t₁).2
      let outF := QForm.fvar (b + outW)
      let rMin := compileTerm QCircuit.empty m env (minTerm t₁ t₂)
      let rTR := compileTerm rMin.circuit m env t₁
      let hSzR := rMin.circuit.size_le_of_extends rTR.ext
      let rLeOut := addBvLeFlex rTR.circuit rMin.wires rTR.wires
        (fun j => Nat.lt_of_lt_of_le (rMin.lt j) hSzR) rTR.lt
      have eTR : rTR.circuit.Extends cTot := rTR.circuit.extends_of_logicExtends rLeOut.ext
      have eMin : rMin.circuit.Extends cTot := rMin.circuit.extends_trans rTR.ext eTR
      let stepCond := fun (j : Fin 3) (c' : QCircuit) =>
        compileTerm c' m env (vec3 (.app .leB (vec2 t₁ t₂)) t₁ t₂ j)
      let rArgsCond := compileTermFam QCircuit.empty stepCond
      let rZ := addIsZero rArgsCond.circuit (rArgsCond.wires 0) (rArgsCond.lt 0)
      let hsZ := rArgsCond.circuit.size_le_of_extends (rArgsCond.circuit.extends_of_logicExtends rZ.ext)
      let rI := addBvIte rZ.circuit W rZ.wire (rArgsCond.wires 2) (rArgsCond.wires 1) rZ.lt
        (fun j => Nat.lt_of_lt_of_le (rArgsCond.lt 2 j) hsZ)
        (fun j => Nat.lt_of_lt_of_le (rArgsCond.lt 1 j) hsZ)
      have eI : rI.circuit.Extends cTot := eMin
      have eZ : rZ.circuit.Extends cTot :=
        rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rI.ext) eI
      have eArgsCond : rArgsCond.circuit.Extends cTot :=
        rArgsCond.circuit.extends_trans (rArgsCond.circuit.extends_of_logicExtends rZ.ext) eZ
      have hProj0 := compileTermFam_proj_spec QCircuit.empty stepCond 0
      have hProj1 := compileTermFam_proj_spec QCircuit.empty stepCond 1
      have hProj2 := compileTermFam_proj_spec QCircuit.empty stepCond 2
      let c0 := compileTermFam_start QCircuit.empty stepCond 0
      let stepLe := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 t₁ t₂ j)
      let rArgsLe := compileTermFam c0 stepLe
      let rLe0 := addBvLeFlex rArgsLe.circuit (rArgsLe.wires 0) (rArgsLe.wires 1)
        (rArgsLe.lt 0) (rArgsLe.lt 1)
      have eLe0 : rLe0.circuit.Extends cTot := rLe0.circuit.extends_trans hProj0.1 eArgsCond
      have eArgsLe : rArgsLe.circuit.Extends cTot :=
        rArgsLe.circuit.extends_trans (rArgsLe.circuit.extends_of_logicExtends rLe0.ext) eLe0
      have hLe0 := compileTermFam_proj_spec c0 stepLe 0
      have hLe1 := compileTermFam_proj_spec c0 stepLe 1
      let rU0 := compileTerm (compileTermFam_start c0 stepLe 0) m env t₁
      let rV0 := compileTerm (compileTermFam_start c0 stepLe 1) m env t₂
      let rU1 := compileTerm (compileTermFam_start QCircuit.empty stepCond 1) m env t₁
      let rV1 := compileTerm (compileTermFam_start QCircuit.empty stepCond 2) m env t₂
      have eU0 : rU0.circuit.Extends cTot := rU0.circuit.extends_trans hLe0.1 eArgsLe
      have eV0 : rV0.circuit.Extends cTot := rV0.circuit.extends_trans hLe1.1 eArgsLe
      have eU1 : rU1.circuit.Extends cTot := rU1.circuit.extends_trans hProj1.1 eArgsCond
      have eV1 : rV1.circuit.Extends cTot := rV1.circuit.extends_trans hProj2.1 eArgsCond
      have hWire0 : rArgsCond.wires 0 ⟨0, Nat.zero_lt_one⟩ = rLe0.wire :=
        congrFun hProj0.2 ⟨0, Nat.zero_lt_one⟩
      have hU0Eq : rArgsLe.wires 0 = rU0.wires := hLe0.2
      have hV0Eq : rArgsLe.wires 1 = rV0.wires := hLe1.2
      have hU1Eq : rArgsCond.wires 1 = rU1.wires := hProj1.2
      have hV1Eq : rArgsCond.wires 2 = rV1.wires := hProj2.2
      let u1V := circuitBitVec b rU1.wires; let v1V := circuitBitVec b rV1.wires
      let u0V := circuitBitVec b rU0.wires; let v0V := circuitBitVec b rV0.wires
      let minV := circuitBitVec b rI.wires; let tRV := circuitBitVec b rTR.wires
      have hu1 := bitVecAtom_circuitBitVec b rU1.wires
      have hv1 := bitVecAtom_circuitBitVec b rV1.wires
      have hu0 := bitVecAtom_circuitBitVec b rU0.wires
      have hv0 := bitVecAtom_circuitBitVec b rV0.wires
      have hmin := bitVecAtom_circuitBitVec b rI.wires
      have htR := bitVecAtom_circuitBitVec b rTR.wires
      let Γ1 := bvEqList u0V u1V ++ Γ'
      let Γ2 := bvEqList v0V v1V ++ Γ1
      let Γ3 := bvEqList tRV u1V ++ Γ2
      have s01 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have s02 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
      have s03 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
      have hNOut : Nat.max (termWidth m (minTerm t₁ t₂)) W₁ ≤ W :=
        Nat.max_le.mpr ⟨Nat.le_refl W, Nat.le_max_left W₁ W₂⟩
      let zF := QForm.fvar (b + rZ.wire)
      let le0F := QForm.fvar (b + rLe0.wire)
      -- Branch 1 (`zF ∈ ΓT`: `min == v1`, `le0F ↔ ⊥`, use `g0StarB_leTotal`)
      let ΓT := zF :: Γ3
      let dTBody : GStarBounded 0 (bvEqList minV v1V ++ ΓT) (outF :: Δ')
          (0 + polyCost ((W + 1) * 140000 + 100000) (bvEqList minV v1V ++ ΓT) (outF :: Δ')) := by
        let ΓTB := bvEqList minV v1V ++ ΓT
        have s3TB : ∀ a ∈ Γ3, a ∈ ΓTB := fun _ h =>
          List.mem_append_right _ (List.mem_cons_of_mem _ h)
        let chLe0Raw := leChain_addBvLeFlex (rArgsLe.wires 0) (rArgsLe.wires 1)
          (rArgsLe.lt 0) (rArgsLe.lt 1) eLe0 b ΓTB (fun φ hφ => s3TB _ (s03 _ (hDef φ hφ)))
        let chUV := chLe0Raw.transferBvEqFwd
          (bitVecAtom_circuitBitVec b (rArgsLe.wires 0))
          (bitVecAtom_circuitBitVec b (rArgsLe.wires 1)) hu1 hv1
          (fun k hk => by
            have hm : bvBitEq u0V u1V k ∈ Γ3 :=
              List.mem_append_right _ (List.mem_append_right _
                (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
            rw [hU0Eq]; exact s3TB _ hm)
          (fun k hk => by
            have hm : bvBitEq v0V v1V k ∈ Γ3 :=
              List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))
            rw [hV0Eq]; exact s3TB _ hm)
        have hUVTop : chUV.wire W = le0F := rfl
        let chOutRaw := leChain_compileLe m env (minTerm t₁ t₂) t₁ W hNOut b ΓTB
          (fun φ hφ => s3TB _ (s03 _ (hDef φ hφ)))
        let chVU := chOutRaw.transferBvEqFwd hmin htR hv1 hu1
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
          (fun k hk => s3TB _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
        have hVUTop : chVU.wire W = outF :=
          leChain_compileLe_wire_top m env (minTerm t₁ t₂) t₁ W hNOut b ΓTB
            (fun φ hφ => s3TB _ (s03 _ (hDef φ hφ)))
        let dTot := (g0StarB_leTotal hu1 hv1 chUV chVU (Δ := outF :: Δ')).castHeadR
          (congrArg₂ QForm.or hUVTop hVUTop)
        let dZBit := (g0StarB_addIsZero_elim_bit (rArgsCond.wires 0) (rArgsCond.lt 0) eZ
          (Γ := .or le0F outF :: ΓTB) (Δ := outF :: Δ')
          (fun φ hφ => List.mem_cons_of_mem _ (s3TB _ (s03 _ (hDef φ hφ))))
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          ⟨0, Nat.zero_lt_one⟩).castHeadR (by rw [hWire0])
        let dElim : GStarBounded 0 (qIff le0F .bot :: .or le0F outF :: ΓTB) (outF :: Δ')
            (polyCost 1400 (qIff le0F .bot :: .or le0F outF :: ΓTB) (outF :: Δ')) :=
          (g0StarBRuleR (k := 2) ![le0F, outF] (fun r => by fin_cases r <;> rfl)
            [.or (.var 0) (.var 1), BoolForm.iff (.var 0) .bot] (.var 1)
            (qIff le0F .bot :: .or le0F outF :: ΓTB) Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
            1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR rfl
        let dCut1 := g0StarBCutPolyGen (Q := qIff le0F .bot) 7 (isQFree_qIff rfl rfl)
          (by dsimp only [qIff, le0F]; simp only [qSize]; decide) dZBit dElim
        let dCut2 := (g0StarBCutPolyGen (Q := .or le0F outF) 3
          (by dsimp only [IsQFree, noQuant, lcQ, le0F, outF]; rfl)
          (by dsimp only [qSize, le0F, outF]; decide) dTot dCut1).toZeroAdd
        have hkW : (termWidth m (vec2 t₁ t₂ 0)).max (termWidth m (vec2 t₁ t₂ 1)) = W := rfl
        have hl1 : termWidth m (vec3 (.app .leB (vec2 t₁ t₂)) t₁ t₂ 0) = 1 := rfl
        exact dCut2.mono (Nat.add_le_add_left
          (polyCost_mono (by rw [hkW, hl1]; omega) ΓTB (outF :: Δ')) 0)
      let dTrue := (g0StarB_seq_bvEq hmin hv1
        (fun B1 dB1 => g0StarB_addBvIte_true (Nat.le_max_right W₁ W₂) eI
          (Γ := ΓT) (Δ := outF :: Δ') B1
          (fun φ hφ => List.mem_cons_of_mem _ (s03 _ (hDef φ hφ))) List.mem_cons_self
          (dB1.castL (congrArg (fun w => bvEqList minV (circuitBitVec b w) ++ ΓT) hV1Eq.symm)))
        dTBody).ofZeroAdd
      -- Branch 2 (`¬zF ∈ ΓF`: `min == u1 == tR`, `g0StarB_leRefl` + `g0StarB_bvEq_reflN`)
      let ΓF := QForm.neg zF :: Γ3
      let dFBody : GStarBounded 0 (bvEqList minV u1V ++ ΓF) (outF :: Δ')
          (0 + polyCost ((W + 1) * 60000 + 80000) (bvEqList minV u1V ++ ΓF) (outF :: Δ')) := by
        let ΓFB := bvEqList minV u1V ++ ΓF
        let ΓFBR := bvEqListN u1V u1V W ++ ΓFB
        have s3FB : ∀ a ∈ Γ3, a ∈ ΓFB := fun _ h =>
          List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have sFBR : ∀ a ∈ ΓFB, a ∈ ΓFBR := fun _ h => List.mem_append_right _ h
        let chOutRaw := leChain_compileLe m env (minTerm t₁ t₂) t₁ W hNOut b ΓFBR
          (fun φ hφ => sFBR _ (s3FB _ (s03 _ (hDef φ hφ))))
        let chUU := chOutRaw.transferBvEqFwd hmin htR hu1 hu1
          (fun k hk => sFBR _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
          (fun k hk => sFBR _ (s3FB _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
        have hUUTop : chUU.wire W = outF :=
          leChain_compileLe_wire_top m env (minTerm t₁ t₂) t₁ W hNOut b ΓFBR
            (fun φ hφ => sFBR _ (s3FB _ (s03 _ (hDef φ hφ))))
        let dRefl := ((g0StarB_leRefl hu1 hu1 chUU
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ')).castHeadR
          hUUTop).mono (polyCost_mono_consR _ _ Δ' outF) |>.toZeroAdd
        let dR0 := g0StarB_seq_ctx (K₁ := W) (Q₁ := W * 7)
          (Nat.le_of_eq (accumList_length _ W))
          (qListSize_accumList_le _ 7 W (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu1 hu1 k)))
          (fun B1 dB1 => g0StarB_bvEq_reflN hu1 W B1 dB1) dRefl
        exact dR0.mono (Nat.add_le_add_left (polyCost_mono (by omega) ΓFB (outF :: Δ')) 0)
      let dFalse := (g0StarB_seq_bvEq hmin hu1
        (fun B1 dB1 => g0StarB_addBvIte_false (Nat.le_max_left W₁ W₂) eI
          (Γ := ΓF) (Δ := outF :: Δ') B1
          (fun φ hφ => List.mem_cons_of_mem _ (s03 _ (hDef φ hφ))) List.mem_cons_self
          (dB1.castL (congrArg (fun w => bvEqList minV (circuitBitVec b w) ++ ΓF) hU1Eq.symm)))
        dFBody).ofZeroAdd
      let dSplit := (g0StarB_caseSplit zF 1 rfl (Nat.le_refl 1) dTrue dFalse).toZeroAdd
      let d3 := g0StarB_seq_bvEq htR hu1
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM eTR eU1 B
          (fun φ hφ => s02 _ (hDef φ hφ)) (fun φ hφ => s02 _ (hDef φ hφ)) dB) dSplit
      let d2 := g0StarB_seq_bvEq hv0 hv1
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM eV0 eV1 B
          (fun φ hφ => s01 _ (hDef φ hφ)) (fun φ hφ => s01 _ (hDef φ hφ)) dB) d3
      let d1 := (g0StarB_seq_bvEq hu0 hu1
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM eU0 eU1 B hDef hDef dB)
        d2).ofZeroAdd.dropRPoly (R := outF) (Rsz := 1) (Nat.le_refl 1)
      refine d1.mono (polyCost_mono ?_ Γ' Δ')
      let wP := (termBitPoly t₁).add (termBitPoly t₂)
      let cP := ((termCongrPoly t₁).add (termCongrPoly t₂)).add (termCongrPoly t₁)
      have hW1 : W₁ ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
      have hW2 : W₂ ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
      have hw := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hc1 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
      have hc2 := PolyBound.le_eval_add ((termCongrPoly t₁).add (termCongrPoly t₂)) (termCongrPoly t₁) M
      have ha1 := PolyBound.le_eval_add cP ((PolyBound.const 400000).mul wP) M
      have ha2 := PolyBound.le_eval_add (cP.add ((PolyBound.const 400000).mul wP))
        (PolyBound.const 500000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      have hWW : W ≤ wP.eval M := Nat.max_le.mpr
        ⟨Nat.le_trans hW1 (Nat.le_trans (Nat.le_add_right _ _) hw),
         Nat.le_trans hW2 (Nat.le_trans (Nat.le_add_left _ _) hw)⟩
      have hW1P : W₁ ≤ wP.eval M := Nat.le_trans hW1 (Nat.le_trans (Nat.le_add_right _ _) hw)
      have hW2P : W₂ ≤ wP.eval M := Nat.le_trans hW2 (Nat.le_trans (Nat.le_add_left _ _) hw)
      have hMW1 : Nat.max W W₁ ≤ wP.eval M := Nat.max_le.mpr ⟨hWW, hW1P⟩
      have hMW2 : Nat.max W W₂ ≤ wP.eval M := Nat.max_le.mpr ⟨hWW, hW2P⟩
      simp only [Nat.max_self]
      dsimp only [t12MinLeBodyPoly, wP, cP, W, W₁, W₂] at *
      omega)

/-- `G_1^*` compilation of `T12BasicAx.minLeRight`: `min(t₁, t₂) ≤ t₂`. -/
def g1StarB_t12_minLeRight {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le (minTerm t₁ t₂) t₂) :: Δ)
      (polyCost ((t12MinLeRightPoly t₁ t₂).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM (minTerm t₁ t₂) t₂ (t12MinLeBodyPoly t₁ t₂ t₂) Γ Δ
    (fun b {Γ' Δ'} _ hDef => by
      let W₁ := termWidth m t₁; let W₂ := termWidth m t₂; let W := Nat.max W₁ W₂
      let cTot := (compileLeCircuit m env (minTerm t₁ t₂) t₂).1
      let outW := (compileLeCircuit m env (minTerm t₁ t₂) t₂).2
      let outF := QForm.fvar (b + outW)
      let rMin := compileTerm QCircuit.empty m env (minTerm t₁ t₂)
      let rTR := compileTerm rMin.circuit m env t₂
      let hSzR := rMin.circuit.size_le_of_extends rTR.ext
      let rLeOut := addBvLeFlex rTR.circuit rMin.wires rTR.wires
        (fun j => Nat.lt_of_lt_of_le (rMin.lt j) hSzR) rTR.lt
      have eTR : rTR.circuit.Extends cTot := rTR.circuit.extends_of_logicExtends rLeOut.ext
      have eMin : rMin.circuit.Extends cTot := rMin.circuit.extends_trans rTR.ext eTR
      let stepCond := fun (j : Fin 3) (c' : QCircuit) =>
        compileTerm c' m env (vec3 (.app .leB (vec2 t₁ t₂)) t₁ t₂ j)
      let rArgsCond := compileTermFam QCircuit.empty stepCond
      let rZ := addIsZero rArgsCond.circuit (rArgsCond.wires 0) (rArgsCond.lt 0)
      let hsZ := rArgsCond.circuit.size_le_of_extends (rArgsCond.circuit.extends_of_logicExtends rZ.ext)
      let rI := addBvIte rZ.circuit W rZ.wire (rArgsCond.wires 2) (rArgsCond.wires 1) rZ.lt
        (fun j => Nat.lt_of_lt_of_le (rArgsCond.lt 2 j) hsZ)
        (fun j => Nat.lt_of_lt_of_le (rArgsCond.lt 1 j) hsZ)
      have eI : rI.circuit.Extends cTot := eMin
      have eZ : rZ.circuit.Extends cTot :=
        rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rI.ext) eI
      have eArgsCond : rArgsCond.circuit.Extends cTot :=
        rArgsCond.circuit.extends_trans (rArgsCond.circuit.extends_of_logicExtends rZ.ext) eZ
      have hProj0 := compileTermFam_proj_spec QCircuit.empty stepCond 0
      have hProj1 := compileTermFam_proj_spec QCircuit.empty stepCond 1
      have hProj2 := compileTermFam_proj_spec QCircuit.empty stepCond 2
      let c0 := compileTermFam_start QCircuit.empty stepCond 0
      let stepLe := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 t₁ t₂ j)
      let rArgsLe := compileTermFam c0 stepLe
      let rLe0 := addBvLeFlex rArgsLe.circuit (rArgsLe.wires 0) (rArgsLe.wires 1)
        (rArgsLe.lt 0) (rArgsLe.lt 1)
      have eLe0 : rLe0.circuit.Extends cTot := rLe0.circuit.extends_trans hProj0.1 eArgsCond
      have eArgsLe : rArgsLe.circuit.Extends cTot :=
        rArgsLe.circuit.extends_trans (rArgsLe.circuit.extends_of_logicExtends rLe0.ext) eLe0
      have hLe0 := compileTermFam_proj_spec c0 stepLe 0
      have hLe1 := compileTermFam_proj_spec c0 stepLe 1
      let rU0 := compileTerm (compileTermFam_start c0 stepLe 0) m env t₁
      let rV0 := compileTerm (compileTermFam_start c0 stepLe 1) m env t₂
      let rU1 := compileTerm (compileTermFam_start QCircuit.empty stepCond 1) m env t₁
      let rV1 := compileTerm (compileTermFam_start QCircuit.empty stepCond 2) m env t₂
      have eU0 : rU0.circuit.Extends cTot := rU0.circuit.extends_trans hLe0.1 eArgsLe
      have eV0 : rV0.circuit.Extends cTot := rV0.circuit.extends_trans hLe1.1 eArgsLe
      have eU1 : rU1.circuit.Extends cTot := rU1.circuit.extends_trans hProj1.1 eArgsCond
      have eV1 : rV1.circuit.Extends cTot := rV1.circuit.extends_trans hProj2.1 eArgsCond
      have hWire0 : rArgsCond.wires 0 ⟨0, Nat.zero_lt_one⟩ = rLe0.wire :=
        congrFun hProj0.2 ⟨0, Nat.zero_lt_one⟩
      have hU0Eq : rArgsLe.wires 0 = rU0.wires := hLe0.2
      have hV0Eq : rArgsLe.wires 1 = rV0.wires := hLe1.2
      have hU1Eq : rArgsCond.wires 1 = rU1.wires := hProj1.2
      have hV1Eq : rArgsCond.wires 2 = rV1.wires := hProj2.2
      let u1V := circuitBitVec b rU1.wires; let v1V := circuitBitVec b rV1.wires
      let u0V := circuitBitVec b rU0.wires; let v0V := circuitBitVec b rV0.wires
      let minV := circuitBitVec b rI.wires; let tRV := circuitBitVec b rTR.wires
      have hu1 := bitVecAtom_circuitBitVec b rU1.wires
      have hv1 := bitVecAtom_circuitBitVec b rV1.wires
      have hu0 := bitVecAtom_circuitBitVec b rU0.wires
      have hv0 := bitVecAtom_circuitBitVec b rV0.wires
      have hmin := bitVecAtom_circuitBitVec b rI.wires
      have htR := bitVecAtom_circuitBitVec b rTR.wires
      let Γ1 := bvEqList u0V u1V ++ Γ'
      let Γ2 := bvEqList v0V tRV ++ Γ1
      let Γ3 := bvEqList tRV v1V ++ Γ2
      have s01 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have s02 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
      have s03 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
      have hNOut : Nat.max (termWidth m (minTerm t₁ t₂)) W₂ ≤ W :=
        Nat.max_le.mpr ⟨Nat.le_refl W, Nat.le_max_right W₁ W₂⟩
      let zF := QForm.fvar (b + rZ.wire)
      let le0F := QForm.fvar (b + rLe0.wire)
      -- Branch 1 (`zF ∈ ΓT`: `min == v1 == tR`, `g0StarB_leRefl` + `g0StarB_bvEq_reflN`)
      let ΓT := zF :: Γ3
      let dTBody : GStarBounded 0 (bvEqList minV v1V ++ ΓT) (outF :: Δ')
          (0 + polyCost ((W + 1) * 60000 + 80000) (bvEqList minV v1V ++ ΓT) (outF :: Δ')) := by
        let ΓTB := bvEqList minV v1V ++ ΓT
        let ΓTBR := bvEqListN v1V v1V W ++ ΓTB
        have s3TB : ∀ a ∈ Γ3, a ∈ ΓTB := fun _ h =>
          List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have sTBR : ∀ a ∈ ΓTB, a ∈ ΓTBR := fun _ h => List.mem_append_right _ h
        let chOutRaw := leChain_compileLe m env (minTerm t₁ t₂) t₂ W hNOut b ΓTBR
          (fun φ hφ => sTBR _ (s3TB _ (s03 _ (hDef φ hφ))))
        let chVV := chOutRaw.transferBvEqFwd hmin htR hv1 hv1
          (fun k hk => sTBR _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
          (fun k hk => sTBR _ (s3TB _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
        have hVVTop : chVV.wire W = outF :=
          leChain_compileLe_wire_top m env (minTerm t₁ t₂) t₂ W hNOut b ΓTBR
            (fun φ hφ => sTBR _ (s3TB _ (s03 _ (hDef φ hφ))))
        let dRefl := ((g0StarB_leRefl hv1 hv1 chVV
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ')).castHeadR
          hVVTop).mono (polyCost_mono_consR _ _ Δ' outF) |>.toZeroAdd
        let dR0 := g0StarB_seq_ctx (K₁ := W) (Q₁ := W * 7)
          (Nat.le_of_eq (accumList_length _ W))
          (qListSize_accumList_le _ 7 W (fun k _ => Nat.le_of_eq (qSize_bvBitEq hv1 hv1 k)))
          (fun B1 dB1 => g0StarB_bvEq_reflN hv1 W B1 dB1) dRefl
        exact dR0.mono (Nat.add_le_add_left (polyCost_mono (by omega) ΓTB (outF :: Δ')) 0)
      let dTrue := (g0StarB_seq_bvEq hmin hv1
        (fun B1 dB1 => g0StarB_addBvIte_true (Nat.le_max_right W₁ W₂) eI
          (Γ := ΓT) (Δ := outF :: Δ') B1
          (fun φ hφ => List.mem_cons_of_mem _ (s03 _ (hDef φ hφ))) List.mem_cons_self
          (dB1.castL (congrArg (fun w => bvEqList minV (circuitBitVec b w) ++ ΓT) hV1Eq.symm)))
        dTBody).ofZeroAdd
      -- Branch 2 (`¬zF ∈ ΓF`: `u1 == min`, `le0F` holds, transfer via `g0StarB_leTrans`)
      let ΓF := QForm.neg zF :: Γ3
      let dFBody : GStarBounded 0 (bvEqList u1V minV ++ ΓF) (outF :: Δ')
          (0 + polyCost ((W + 1) * 140000 + 100000) (bvEqList u1V minV ++ ΓF) (outF :: Δ')) := by
        let ΓFB := bvEqList u1V minV ++ ΓF
        have s3FB : ∀ a ∈ Γ3, a ∈ ΓFB := fun _ h =>
          List.mem_append_right _ (List.mem_cons_of_mem _ h)
        let dLe0 := (g0StarB_oneBit_of_notIsZero (rArgsCond.wires 0) (rArgsCond.lt 0) eZ
          (Γ := ΓFB) (Δ := outF :: Δ')
          (fun φ hφ => s3FB _ (s03 _ (hDef φ hφ)))
          (List.mem_append_right _ List.mem_cons_self)).castHeadR
          (congrArg (fun x => QForm.fvar (b + x)) hWire0)
        let ΓFB1 := le0F :: ΓFB
        let chLe0Raw := leChain_addBvLeFlex (rArgsLe.wires 0) (rArgsLe.wires 1)
          (rArgsLe.lt 0) (rArgsLe.lt 1) eLe0 b ΓFB1
          (fun φ hφ => List.mem_cons_of_mem _ (s3FB _ (s03 _ (hDef φ hφ))))
        let chUV := chLe0Raw.transferBvEqFwd
          (bitVecAtom_circuitBitVec b (rArgsLe.wires 0))
          (bitVecAtom_circuitBitVec b (rArgsLe.wires 1)) hu1 htR
          (fun k hk => by
            have hm : bvBitEq u0V u1V k ∈ Γ3 :=
              List.mem_append_right _ (List.mem_append_right _
                (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
            rw [hU0Eq]; exact List.mem_cons_of_mem _ (s3FB _ hm))
          (fun k hk => by
            have hm : bvBitEq v0V tRV k ∈ Γ3 :=
              List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))
            rw [hV0Eq]; exact List.mem_cons_of_mem _ (s3FB _ hm))
        have hUVTop : chUV.wire W = le0F := rfl
        let chOutRaw := leChain_compileLe m env (minTerm t₁ t₂) t₂ W hNOut b ΓFB1
          (fun φ hφ => List.mem_cons_of_mem _ (s3FB _ (s03 _ (hDef φ hφ))))
        let chOutU := chOutRaw.transferBvEqL hmin htR hu1
          (fun k hk => List.mem_cons_of_mem _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
        have hOutTop : chOutU.wire W = outF :=
          leChain_compileLe_wire_top m env (minTerm t₁ t₂) t₂ W hNOut b ΓFB1
            (fun φ hφ => List.mem_cons_of_mem _ (s3FB _ (s03 _ (hDef φ hφ))))
        let chRefl : LeChain ΓFB1 tRV tRV W 1400 :=
          { wire := fun _ => .top
            wire_atom := fun _ _ => ⟨rfl, rfl⟩
            base := fun Γ0 Δ0 _ =>
              (g0StarBRule (k := 1) ![.top] (fun r => by fin_cases r; rfl)
                [] (BoolForm.iff .top .top) Γ0 Δ0 (by decide) (fun _ h => nomatch h)
                1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
                ⟨(fun _ h => nomatch h), by decide⟩).castR rfl
            step := fun k _ Γ0 Δ0 _ =>
              (g0StarBRule (k := 1) ![bitAt tRV k]
                (fun r => by fin_cases r; exact isQFree_bitAt htR k)
                [] (BoolForm.iff .top (bvLeStepBF (.var 0) (.var 0) .top)) Γ0 Δ0 (by decide)
                (fun _ h => nomatch h) 1 (Nat.le_refl 1)
                (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt htR k))
                (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR rfl }
        have hkW : (termWidth m (vec2 t₁ t₂ 0)).max (termWidth m (vec2 t₁ t₂ 1)) = W := rfl
        let impF := QForm.imp (.and le0F .top) outF
        let dTr := (g0StarB_leTrans hu1 htR htR chUV chRefl chOutU (Δ := outF :: Δ')).castHeadR
          (congrArg₂ QForm.imp (congrArg (fun x => QForm.and x QForm.top) hUVTop) hOutTop)
        let dMP : GStarBounded 0 (impF :: ΓFB1) (outF :: Δ')
            (polyCost 1400 (impF :: ΓFB1) (outF :: Δ')) :=
          (g0StarBRuleR (k := 2) ![le0F, outF] (fun r => by fin_cases r <;> rfl)
            [.imp (.and (.var 0) .top) (.var 1), .var 0] (.var 1)
            (impF :: ΓFB1) Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ List.mem_cons_self)
            1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR rfl
        let dCutImp := g0StarBCutPolyGen (Q := impF) 5
          (by dsimp only [impF, IsQFree, noQuant, lcQ, le0F, outF]; rfl)
          (by dsimp only [impF, qSize, le0F, outF]; decide) dTr dMP
        let dCutLe := (g0StarBCutPolyGen (Q := le0F) 1 rfl (Nat.le_refl 1) dLe0 dCutImp).toZeroAdd
        exact dCutLe.mono (Nat.add_le_add_left
          (polyCost_mono (by rw [hkW]; omega) ΓFB (outF :: Δ')) 0)
      let dFalse := (g0StarB_seq_bvEq hu1 hmin
        (fun B1 dB1 => g0StarB_addBvIte_false_bvEq (Nat.le_max_left W₁ W₂) eI
          (Γ := ΓF) (Δ := outF :: Δ') B1
          (fun φ hφ => List.mem_cons_of_mem _ (s03 _ (hDef φ hφ))) List.mem_cons_self
          (dB1.castL (congrArg (fun w => bvEqList (circuitBitVec b w) minV ++ ΓF) hU1Eq.symm)))
        dFBody).ofZeroAdd
      let dSplit := (g0StarB_caseSplit zF 1 rfl (Nat.le_refl 1) dTrue dFalse).toZeroAdd
      let d3 := g0StarB_seq_bvEq htR hv1
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM eTR eV1 B
          (fun φ hφ => s02 _ (hDef φ hφ)) (fun φ hφ => s02 _ (hDef φ hφ)) dB) dSplit
      let d2 := g0StarB_seq_bvEq hv0 htR
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM eV0 eTR B
          (fun φ hφ => s01 _ (hDef φ hφ)) (fun φ hφ => s01 _ (hDef φ hφ)) dB) d3
      let d1 := (g0StarB_seq_bvEq hu0 hu1
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM eU0 eU1 B hDef hDef dB)
        d2).ofZeroAdd.dropRPoly (R := outF) (Rsz := 1) (Nat.le_refl 1)
      refine d1.mono (polyCost_mono ?_ Γ' Δ')
      let wP := (termBitPoly t₁).add (termBitPoly t₂)
      let cP := ((termCongrPoly t₁).add (termCongrPoly t₂)).add (termCongrPoly t₂)
      have hW1 : W₁ ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
      have hW2 : W₂ ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
      have hw := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hc1 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
      have hc2 := PolyBound.le_eval_add ((termCongrPoly t₁).add (termCongrPoly t₂)) (termCongrPoly t₂) M
      have ha1 := PolyBound.le_eval_add cP ((PolyBound.const 400000).mul wP) M
      have ha2 := PolyBound.le_eval_add (cP.add ((PolyBound.const 400000).mul wP))
        (PolyBound.const 500000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      have hWW : W ≤ wP.eval M := Nat.max_le.mpr
        ⟨Nat.le_trans hW1 (Nat.le_trans (Nat.le_add_right _ _) hw),
         Nat.le_trans hW2 (Nat.le_trans (Nat.le_add_left _ _) hw)⟩
      have hW1P : W₁ ≤ wP.eval M := Nat.le_trans hW1 (Nat.le_trans (Nat.le_add_right _ _) hw)
      have hW2P : W₂ ≤ wP.eval M := Nat.le_trans hW2 (Nat.le_trans (Nat.le_add_left _ _) hw)
      have hMW1 : Nat.max W W₁ ≤ wP.eval M := Nat.max_le.mpr ⟨hWW, hW1P⟩
      have hMW2 : Nat.max W W₂ ≤ wP.eval M := Nat.max_le.mpr ⟨hWW, hW2P⟩
      have hMU1 : Nat.max W₁ W ≤ wP.eval M := Nat.max_le.mpr ⟨hW1P, hWW⟩
      simp only [Nat.max_self]
      dsimp only [t12MinLeBodyPoly, wP, cP, W, W₁, W₂] at *
      omega)

/-- Pure `Nat` budget helper for `g0StarB_leOrGt_chain` (zero `QForm` in scope). -/
private theorem leOrGt_chain_arith (N P₁ P₂ : Nat) :
    (((N + 1) * ((P₁ + P₂ + 9000 * N + 25000) + 3 * (2 * N + 10) + 10) +
      (P₁ + P₂ + 9000 * N + 25000) + 3 * (2 * N + 10) + 10) +
      (400 * (2 * N + 1) + 1000) + (2 * N + 10) + 5) + 3 + 2 ≤
    (N + 2) * (P₁ + P₂ + 16000 * (N + 2)) := by
  set B := P₁ + P₂ + 9000 * N + 25000
  have h1 : (N + 1) * (B + 3 * (2 * N + 10) + 10) + B + 3 * (2 * N + 10) + 10 =
      (N + 2) * (B + 3 * (2 * N + 10) + 10) := by
    have hr : (N + 2) * (B + 3 * (2 * N + 10) + 10) =
        (N + 1) * (B + 3 * (2 * N + 10) + 10) + 1 * (B + 3 * (2 * N + 10) + 10) :=
      Nat.add_mul (N + 1) 1 _
    rw [hr, Nat.one_mul]; omega
  rw [h1]
  have h2 : B + 3 * (2 * N + 10) + 10 ≤ P₁ + P₂ + 13000 * (N + 2) := by dsimp only [B]; omega
  have hMul := Nat.mul_le_mul_left (N + 2) h2
  have hb : (400 * (2 * N + 1) + 1000) + (2 * N + 10) + 5 + 3 + 2 ≤ (N + 2) * (3000 * (N + 2)) := by
    have hN2 : 2 ≤ N + 2 := by omega
    have hc : (400 * (2 * N + 1) + 1000) + (2 * N + 10) + 5 + 3 + 2 ≤ 2 * (3000 * (N + 2)) := by omega
    exact Nat.le_trans hc (Nat.mul_le_mul_right _ hN2)
  have hR : (N + 2) * (P₁ + P₂ + 13000 * (N + 2)) + (N + 2) * (3000 * (N + 2)) =
      (N + 2) * (P₁ + P₂ + 16000 * (N + 2)) := by
    rw [Nat.mul_add (N + 2) (P₁ + P₂), Nat.mul_add (N + 2) (P₁ + P₂), Nat.add_assoc,
      ← Nat.mul_add, ← Nat.add_mul]
  have hComb := Nat.add_le_add hMul hb
  rw [hR] at hComb
  simpa only [Nat.add_assoc] using hComb

/-- Pure `Nat` step-budget helper for `g0StarB_leOrGt_chain` (zero `QForm` in scope). -/
private theorem leOrGt_step_arith (m N P₁ P₂ : Nat) (hm : m < N) :
    (400 * (2 * m + 1) + 1000) +
      ((400 * (2 * m + 1) + 1000) +
        (P₁ + (P₂ + ((800 * m + 1500) +
          ((400 * (4 * m + 9) + 1000) + (400 * (12 * m + 35) + 1000) + (24 * m + 80) + 5) +
          (8 * m + 25) + 5) + 30 + 5) + 30 + 5) + (24 * m + 60) + 5) + (26 * m + 80) + 5 ≤
    P₁ + P₂ + 9000 * N + 25000 := by
  omega

/-- Truth-table validity of the implication half of the `leOrGt` ripple step. -/
private theorem leOrGt_core1_valid :
    boolSeqValidAll (k := 5)
      [.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4))]
      [.imp (.and (.var 0) (.var 2))
        (.and (bvLeStepBF (.var 1) (.var 2) (.var 3))
          (bvLeStepBF (qXorBF (.var 2) (.var 0)) (.var 1) (.var 4)))] = true := by
  decide

/-- Truth-table validity of the disjunction half of the `leOrGt` ripple step. -/
private theorem leOrGt_core2_valid :
    boolSeqValidAll (k := 5)
      [.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4))]
      [.or (bvLeStepBF (.var 1) (.var 2) (.var 3))
        (bvLeStepBF (qXorBF (.var 2) (.var 0)) (.var 1) (.var 4))] = true := by
  decide

/-- Truth-table validity of substituting the successor bit into `bvLeStepBF`. -/
private theorem leOrGt_s2p_valid :
    boolSeqValidAll (k := 5)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 3) (.var 4)),
       BoolForm.iff (.var 1) (.var 2)]
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 2) (.var 3) (.var 4))] = true := by
  decide

/-- Truth-table validity of reassembling `F (m + 1)` from `c1`, `c2`, `qS1`, and `qS2'`. -/
private theorem leOrGt_congr_valid :
    boolSeqValidAll (k := 5)
      [.imp (.var 0) (.and (.var 1) (.var 2)),
       .or (.var 1) (.var 2),
       BoolForm.iff (.var 3) (.var 1),
       BoolForm.iff (.var 4) (.var 2)]
      [.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4))] = true := by
  decide

/-- Loop invariant formula for `g0StarB_leOrGt_chain`. -/
private def leOrGtInv {W₂ : Nat} (v : BitVecQ W₂) (w₁ w₂ : Nat → QForm) (N k : Nat) : QForm :=
  if k ≤ N then
    .and (.imp (andPrefix v k) (.and (w₁ k) (w₂ k))) (.or (w₁ k) (w₂ k))
  else .top

/-- `leOrGtInv` is quantifier-free at every index `k`. -/
private theorem isQFree_leOrGtInv {W₁ W₂ Ws N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {s : BitVecQ Ws} {Γ : List QForm}
    (hv : BitVecAtom v) (ch₁ : LeChain Γ u v N P₁) (ch₂ : LeChain Γ s u N P₂) (k : Nat) :
    IsQFree (leOrGtInv v ch₁.wire ch₂.wire N k) = true := by
  dsimp only [leOrGtInv]
  split_ifs with hk
  · have ha := isQFree_andPrefix hv k
    have hw1 := (ch₁.wire_atom k hk).1
    have hw2 := (ch₂.wire_atom k hk).1
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hw1 hw2 ⊢
    exact ⟨⟨⟨ha.1, hw1.1, hw2.1⟩, hw1.1, hw2.1⟩, ⟨ha.2, hw1.2, hw2.2⟩, hw1.2, hw2.2⟩
  · rfl

/-- `qSize` bound for `leOrGtInv` up to `N`. -/
private theorem qSize_leOrGtInv_le {W₁ W₂ Ws N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {s : BitVecQ Ws} {Γ : List QForm}
    (hv : BitVecAtom v) (ch₁ : LeChain Γ u v N P₁) (ch₂ : LeChain Γ s u N P₂)
    (k : Nat) (hk : k ≤ N) :
    qSize (leOrGtInv v ch₁.wire ch₂.wire N k) ≤ 2 * N + 10 := by
  simp only [leOrGtInv, hk, ↓reduceIte, qSize, qSize_andPrefix hv k,
    (ch₁.wire_atom k hk).2, (ch₂.wire_atom k hk).2]; omega

/-- Base step `k = 0` for `g0StarB_leOrGt_chain`. -/
private def g0StarB_leOrGt_base {W₁ W₂ Ws N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {s : BitVecQ Ws} {Γ : List QForm}
    (ch₁ : LeChain Γ u v N P₁) (ch₂ : LeChain Γ s u N P₂) (Δ' : List QForm) :
    GStarBounded 0 Γ (leOrGtInv v ch₁.wire ch₂.wire N 0 :: Δ')
      (polyCost (P₁ + P₂ + 9000 * N + 25000) Γ (leOrGtInv v ch₁.wire ch₂.wire N 0 :: Δ')) := by
  let F0 := leOrGtInv v ch₁.wire ch₂.wire N 0
  have hF0 : F0 = .and (.imp .top (.and (ch₁.wire 0) (ch₂.wire 0)))
      (.or (ch₁.wire 0) (ch₂.wire 0)) := by
    simp only [F0, leOrGtInv, Nat.zero_le, ↓reduceIte, andPrefix]
  let q1 := qIff (ch₁.wire 0) .top
  let q2 := qIff (ch₂.wire 0) .top
  let dB1 := ch₁.base Γ (F0 :: Δ') (fun _ h => h)
  let dB2 := ch₂.base (q1 :: Γ) (F0 :: Δ') (fun _ h => List.mem_cons_of_mem _ h)
  let dBRule : GStarBounded 0 (q2 :: q1 :: Γ) (F0 :: Δ')
      (polyCost 1400 (q2 :: q1 :: Γ) (F0 :: Δ')) :=
    ((g0StarBRule (k := 2) ![ch₁.wire 0, ch₂.wire 0]
      (fun r => by
        fin_cases r
        · exact (ch₁.wire_atom 0 (Nat.zero_le N)).1
        · exact (ch₂.wire_atom 0 (Nat.zero_le N)).1)
      [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 1) .top]
      (.and (.imp .top (.and (.var 0) (.var 1))) (.or (.var 0) (.var 1)))
      (q2 :: q1 :: Γ) Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch₁.wire_atom 0 (Nat.zero_le N)).2
        · exact Nat.le_of_eq (ch₂.wire_atom 0 (Nat.zero_le N)).2)
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR hF0.symm).mono
      (polyCost_mono_consR _ _ Δ' F0)
  have hq1QF : IsQFree q1 = true := isQFree_qIff (ch₁.wire_atom 0 (Nat.zero_le N)).1 rfl
  have hq2QF : IsQFree q2 = true := isQFree_qIff (ch₂.wire_atom 0 (Nat.zero_le N)).1 rfl
  have hq1Sz : qSize q1 ≤ 7 := by
    dsimp only [q1, qIff]; simp only [qSize, (ch₁.wire_atom 0 (Nat.zero_le N)).2]; decide
  have hq2Sz : qSize q2 ≤ 7 := by
    dsimp only [q2, qIff]; simp only [qSize, (ch₂.wire_atom 0 (Nat.zero_le N)).2]; decide
  let dC2 := g0StarBCutPolyGen (Q := q2) 7 hq2QF hq2Sz dB2 dBRule
  let dC1 := g0StarBCutPolyGen (Q := q1) 7 hq1QF hq1Sz dB1 dC2
  have hBArith : P₁ + (P₂ + 1400 + 7 + 5) + 7 + 5 ≤ P₁ + P₂ + 9000 * N + 25000 := by omega
  exact dC1.mono (polyCost_mono hBArith Γ (F0 :: Δ'))

/-- Inductive step `m → m + 1` for `g0StarB_leOrGt_chain`. -/
private def g0StarB_leOrGt_step {W₁ W₂ Ws N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {s : BitVecQ Ws}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hs : BitVecAtom s)
    (hWs : Ws ≤ W₂ + 1) {Γ : List QForm}
    (ch₁ : LeChain Γ u v N P₁) (ch₂ : LeChain Γ s u N P₂)
    (hSucc : ∀ k < W₂ + 2, bvSuccBit v s k ∈ Γ)
    (m : Nat) (hm : m < N) (Δ' : List QForm) :
    GStarBounded 0 (accumList (leOrGtInv v ch₁.wire ch₂.wire N) (m + 1) ++ Γ)
      (leOrGtInv v ch₁.wire ch₂.wire N (m + 1) :: Δ')
      (polyCost (P₁ + P₂ + 9000 * N + 25000)
        (accumList (leOrGtInv v ch₁.wire ch₂.wire N) (m + 1) ++ Γ)
        (leOrGtInv v ch₁.wire ch₂.wire N (m + 1) :: Δ')) := by
  let F := leOrGtInv v ch₁.wire ch₂.wire N
  let Γm := accumList F (m + 1) ++ Γ
  have hSub : ∀ a ∈ Γ, a ∈ Γm := fun _ h => List.mem_append_right _ h
  have hmLe : m ≤ N := Nat.le_of_lt hm
  have hm1Le : m + 1 ≤ N := Nat.succ_le_of_lt hm
  have hFm : F m = .and (.imp (andPrefix v m) (.and (ch₁.wire m) (ch₂.wire m)))
      (.or (ch₁.wire m) (ch₂.wire m)) := by simp only [F, leOrGtInv, hmLe, ↓reduceIte]
  have hFm1 : F (m + 1) = .and (.imp (.and (andPrefix v m) (bitAt v m))
      (.and (ch₁.wire (m + 1)) (ch₂.wire (m + 1))))
      (.or (ch₁.wire (m + 1)) (ch₂.wire (m + 1))) := by
    simp only [F, leOrGtInv, hm1Le, ↓reduceIte, andPrefix]
  let e1 := bvLeStepForm (bitAt u m) (bitAt v m) (ch₁.wire m)
  let e2 := bvLeStepForm (qXor (bitAt v m) (andPrefix v m)) (bitAt u m) (ch₂.wire m)
  let c1 := QForm.imp (.and (andPrefix v m) (bitAt v m)) (.and e1 e2)
  let c2 := QForm.or e1 e2
  let qS1 := qIff (ch₁.wire (m + 1)) e1
  let qS2 := qIff (ch₂.wire (m + 1)) (bvLeStepForm (bitAt s m) (bitAt u m) (ch₂.wire m))
  let qSu := bvSuccBit v s m
  let qS2' := qIff (ch₂.wire (m + 1)) e2
  have hXorSz : qSize (qXor (bitAt v m) (andPrefix v m)) ≤ 4 * m + 9 := by
    rw [qSize_qXor, qSize_bitAt hv m, qSize_andPrefix hv m]; omega
  have he1QF : IsQFree e1 = true :=
    isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hv m) (ch₁.wire_atom m hmLe).1
  have he2QF : IsQFree e2 = true :=
    isQFree_bvLeStepForm (isQFree_qXor (isQFree_bitAt hv m) (isQFree_andPrefix hv m))
      (isQFree_bitAt hu m) (ch₂.wire_atom m hmLe).1
  have he1Sz : qSize e1 ≤ 12 := by
    dsimp only [e1]
    simp only [qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hv m) (ch₁.wire_atom m hmLe).2]
    decide
  have he2Sz : qSize e2 ≤ 12 * m + 35 := by
    dsimp only [e2, bvLeStepForm, qIff]
    simp only [qSize, qSize_qXor, qSize_bitAt hv m, qSize_andPrefix hv m,
      qSize_bitAt hu m, (ch₂.wire_atom m hmLe).2]; omega
  have hAp1Sz : qSize (.and (andPrefix v m) (bitAt v m)) ≤ 12 * m + 35 := by
    simp only [qSize, qSize_andPrefix hv m, qSize_bitAt hv m]; omega
  have hc1QF : IsQFree c1 = true := by
    have ha := isQFree_andPrefix hv (m + 1)
    dsimp only [andPrefix] at ha
    simp only [c1, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha he1QF he2QF ⊢
    exact ⟨⟨ha.1, he1QF.1, he2QF.1⟩, ha.2, he1QF.2, he2QF.2⟩
  have hc2QF : IsQFree c2 = true := by
    simp only [c2, IsQFree, noQuant, lcQ, Bool.and_eq_true] at he1QF he2QF ⊢
    exact ⟨⟨he1QF.1, he2QF.1⟩, he1QF.2, he2QF.2⟩
  have hc1Sz : qSize c1 ≤ 26 * m + 80 := by
    dsimp only [c1]; simp only [qSize, qSize_andPrefix hv m, qSize_bitAt hv m]; omega
  have hc2Sz : qSize c2 ≤ 24 * m + 60 := by
    dsimp only [c2]; simp only [qSize]; omega
  have hqS1QF : IsQFree qS1 = true := isQFree_qIff (ch₁.wire_atom (m + 1) hm1Le).1 he1QF
  have hqS2QF : IsQFree qS2 = true := isQFree_qIff (ch₂.wire_atom (m + 1) hm1Le).1
    (isQFree_bvLeStepForm (isQFree_bitAt hs m) (isQFree_bitAt hu m) (ch₂.wire_atom m hmLe).1)
  have hqS2'QF : IsQFree qS2' = true := isQFree_qIff (ch₂.wire_atom (m + 1) hm1Le).1 he2QF
  have hqS1Sz : qSize qS1 ≤ 30 := by
    dsimp only [qS1, qIff]; simp only [qSize, (ch₁.wire_atom (m + 1) hm1Le).2]; omega
  have hqS2Sz : qSize qS2 ≤ 30 := by
    dsimp only [qS2, qIff]
    simp only [qSize, (ch₂.wire_atom (m + 1) hm1Le).2,
      qSize_bvLeStepForm (qSize_bitAt hs m) (qSize_bitAt hu m) (ch₂.wire_atom m hmLe).2]
    decide
  have hqS2'Sz : qSize qS2' ≤ 24 * m + 80 := by
    dsimp only [qS2', qIff]; simp only [qSize, (ch₂.wire_atom (m + 1) hm1Le).2]; omega
  have hxsCore : ∀ r : Fin 5,
      qSize (![andPrefix v m, bitAt u m, bitAt v m, ch₁.wire m, ch₂.wire m] r) ≤ 2 * m + 1 := by
    intro r; fin_cases r
    · exact Nat.le_of_eq (qSize_andPrefix hv m)
    · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu m)) (Nat.le_add_left 1 (2 * m))
    · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hv m)) (Nat.le_add_left 1 (2 * m))
    · exact Nat.le_trans (Nat.le_of_eq (ch₁.wire_atom m hmLe).2) (Nat.le_add_left 1 (2 * m))
    · exact Nat.le_trans (Nat.le_of_eq (ch₂.wire_atom m hmLe).2) (Nat.le_add_left 1 (2 * m))
  have hxsS2' : ∀ r : Fin 5,
      qSize (![ch₂.wire (m + 1), bitAt s m, qXor (bitAt v m) (andPrefix v m),
        bitAt u m, ch₂.wire m] r) ≤ 4 * m + 9 := by
    intro r; fin_cases r
    · exact Nat.le_trans (Nat.le_of_eq (ch₂.wire_atom (m + 1) hm1Le).2) (by omega)
    · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs m)) (by omega)
    · exact hXorSz
    · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu m)) (by omega)
    · exact Nat.le_trans (Nat.le_of_eq (ch₂.wire_atom m hmLe).2) (by omega)
  have hxsCongr : ∀ r : Fin 5,
      qSize (![.and (andPrefix v m) (bitAt v m), e1, e2,
        ch₁.wire (m + 1), ch₂.wire (m + 1)] r) ≤ 12 * m + 35 := by
    intro r; fin_cases r
    · exact hAp1Sz
    · exact Nat.le_trans he1Sz (by omega)
    · exact he2Sz
    · exact Nat.le_trans (Nat.le_of_eq (ch₁.wire_atom (m + 1) hm1Le).2) (by omega)
    · exact Nat.le_trans (Nat.le_of_eq (ch₂.wire_atom (m + 1) hm1Le).2) (by omega)
  let dCore1 : GStarBounded 0 Γm (c1 :: F (m + 1) :: Δ')
      (polyCost (400 * (2 * m + 1) + 1000) Γm (F (m + 1) :: Δ')) :=
    (g0StarBRule (k := 5) ![andPrefix v m, bitAt u m, bitAt v m, ch₁.wire m, ch₂.wire m]
      (fun r => by
        fin_cases r
        · exact isQFree_andPrefix hv m
        · exact isQFree_bitAt hu m
        · exact isQFree_bitAt hv m
        · exact (ch₁.wire_atom m hmLe).1
        · exact (ch₂.wire_atom m hmLe).1)
      [.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4))]
      (.imp (.and (.var 0) (.var 2))
        (.and (bvLeStepBF (.var 1) (.var 2) (.var 3))
          (bvLeStepBF (qXorBF (.var 2) (.var 0)) (.var 1) (.var 4))))
      Γm (F (m + 1) :: Δ') leOrGt_core1_valid
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        have heq : BoolForm.inst ![andPrefix v m, bitAt u m, bitAt v m, ch₁.wire m, ch₂.wire m]
          (.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4))) = F m := hFm.symm
        rw [heq]
        exact List.mem_append_left _ (mem_accumList_of_lt F (Nat.lt_succ_self m)))
      (2 * m + 1) (Nat.le_add_left 1 (2 * m)) hxsCore
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castHeadR rfl
  let dCore2 : GStarBounded 0 (c1 :: Γm) (c2 :: F (m + 1) :: Δ')
      (polyCost (400 * (2 * m + 1) + 1000) (c1 :: Γm) (F (m + 1) :: Δ')) :=
    (g0StarBRule (k := 5) ![andPrefix v m, bitAt u m, bitAt v m, ch₁.wire m, ch₂.wire m]
      (fun r => by
        fin_cases r
        · exact isQFree_andPrefix hv m
        · exact isQFree_bitAt hu m
        · exact isQFree_bitAt hv m
        · exact (ch₁.wire_atom m hmLe).1
        · exact (ch₂.wire_atom m hmLe).1)
      [.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4))]
      (.or (bvLeStepBF (.var 1) (.var 2) (.var 3))
        (bvLeStepBF (qXorBF (.var 2) (.var 0)) (.var 1) (.var 4)))
      (c1 :: Γm) (F (m + 1) :: Δ') leOrGt_core2_valid
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        have heq : BoolForm.inst ![andPrefix v m, bitAt u m, bitAt v m, ch₁.wire m, ch₂.wire m]
          (.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4))) = F m := hFm.symm
        rw [heq]
        exact List.mem_cons_of_mem _
          (List.mem_append_left _ (mem_accumList_of_lt F (Nat.lt_succ_self m))))
      (2 * m + 1) (Nat.le_add_left 1 (2 * m)) hxsCore
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castHeadR rfl
  let dS1 := ch₁.step m hm (c2 :: c1 :: Γm) (F (m + 1) :: Δ')
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub _ h)))
  let dS2 := ch₂.step m hm (qS1 :: c2 :: c1 :: Γm) (F (m + 1) :: Δ')
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub _ h))))
  let dSu : GStarBounded 0 (qS2 :: qS1 :: c2 :: c1 :: Γm) (qSu :: F (m + 1) :: Δ')
      (polyCost (800 * m + 1500) (qS2 :: qS1 :: c2 :: c1 :: Γm) (F (m + 1) :: Δ')) :=
    if hm2 : m < W₂ + 2 then
      (((GStarBounded.ax qSu
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (hSub _ (hSucc m hm2))))))
        List.mem_cons_self).mono (seqSize_le_polyCost _ _)).dropRPoly
        (R := qSu) (Rsz := 8 * m + 25) (qSize_bvSuccBit_le hv hs m)).mono
        (polyCost_mono (by clear dS2 dS1 dCore2 dCore1; omega) _ _)
    else
      g0StarB_bvSuccBit_high hv hs m (by clear dS2 dS1 dCore2 dCore1; omega)
        (by clear dS2 dS1 dCore2 dCore1; omega)
  let dS2' : GStarBounded 0 (qSu :: qS2 :: qS1 :: c2 :: c1 :: Γm) (qS2' :: F (m + 1) :: Δ')
      (polyCost (400 * (4 * m + 9) + 1000) (qSu :: qS2 :: qS1 :: c2 :: c1 :: Γm) (F (m + 1) :: Δ')) :=
    (g0StarBRule (k := 5)
      ![ch₂.wire (m + 1), bitAt s m, qXor (bitAt v m) (andPrefix v m), bitAt u m, ch₂.wire m]
      (fun r => by
        fin_cases r
        · exact (ch₂.wire_atom (m + 1) hm1Le).1
        · exact isQFree_bitAt hs m
        · exact isQFree_qXor (isQFree_bitAt hv m) (isQFree_andPrefix hv m)
        · exact isQFree_bitAt hu m
        · exact (ch₂.wire_atom m hmLe).1)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 3) (.var 4)),
       BoolForm.iff (.var 1) (.var 2)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 2) (.var 3) (.var 4)))
      (qSu :: qS2 :: qS1 :: c2 :: c1 :: Γm) (F (m + 1) :: Δ') leOrGt_s2p_valid
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      (4 * m + 9) (Nat.le_add_left 1 (4 * m + 8)) hxsS2'
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR rfl
  let ΓTop := qS2' :: qSu :: qS2 :: qS1 :: c2 :: c1 :: Γm
  let dCongr : GStarBounded 0 ΓTop (F (m + 1) :: Δ')
      (polyCost (400 * (12 * m + 35) + 1000) ΓTop (F (m + 1) :: Δ')) :=
    ((g0StarBRule (k := 5)
      ![.and (andPrefix v m) (bitAt v m), e1, e2, ch₁.wire (m + 1), ch₂.wire (m + 1)]
      (fun r => by
        fin_cases r
        · exact isQFree_andPrefix hv (m + 1)
        · exact he1QF
        · exact he2QF
        · exact (ch₁.wire_atom (m + 1) hm1Le).1
        · exact (ch₂.wire_atom (m + 1) hm1Le).1)
      [.imp (.var 0) (.and (.var 1) (.var 2)),
       .or (.var 1) (.var 2),
       BoolForm.iff (.var 3) (.var 1),
       BoolForm.iff (.var 4) (.var 2)]
      (.and (.imp (.var 0) (.and (.var 3) (.var 4))) (.or (.var 3) (.var 4)))
      ΓTop Δ' leOrGt_congr_valid
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact List.mem_cons_self)
      (12 * m + 35) (Nat.le_add_left 1 (12 * m + 34)) hxsCongr
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩).castHeadR hFm1.symm).mono
      (polyCost_mono_consR _ _ Δ' (F (m + 1)))
  let dC4 := g0StarBCutPolyGen (Q := qS2') (24 * m + 80) hqS2'QF hqS2'Sz dS2' dCongr
  let dC3 := g0StarBCutPolyGen (Q := qSu) (8 * m + 25) (isQFree_bvSuccBit hv hs m)
    (qSize_bvSuccBit_le hv hs m) dSu dC4
  let dC2 := g0StarBCutPolyGen (Q := qS2) 30 hqS2QF hqS2Sz dS2 dC3
  let dC1 := g0StarBCutPolyGen (Q := qS1) 30 hqS1QF hqS1Sz dS1 dC2
  let dC0b := g0StarBCutPolyGen (Q := c2) (24 * m + 60) hc2QF hc2Sz dCore2 dC1
  let dC0a := g0StarBCutPolyGen (Q := c1) (26 * m + 80) hc1QF hc1Sz dCore1 dC0b
  exact dC0a.mono (polyCost_mono (leOrGt_step_arith m N P₁ P₂ hm) Γm (F (m + 1) :: Δ'))

/-- `G_0^*` ripple-comparison dichotomy `u ≤ v ∨ succ(v) ≤ u` on a pair of `LeChain`s. -/
def g0StarB_leOrGt_chain {W₁ W₂ Ws N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {s : BitVecQ Ws}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hs : BitVecAtom s)
    (hWs : Ws ≤ W₂ + 1) {Γ Δ : List QForm}
    (ch₁ : LeChain Γ u v N P₁) (ch₂ : LeChain Γ s u N P₂)
    (hSucc : ∀ k < W₂ + 2, bvSuccBit v s k ∈ Γ) :
    GStarBounded 0 Γ (.or (ch₁.wire N) (ch₂.wire N) :: Δ)
      (polyCost ((N + 2) * (P₁ + P₂ + 16000 * (N + 2))) Γ Δ) := by
  let F := leOrGtInv v ch₁.wire ch₂.wire N
  let Pstep := P₁ + P₂ + 9000 * N + 25000
  let dLoop := g0StarB_chainLoop F (isQFree_leOrGtInv hv ch₁ ch₂) Pstep (2 * N + 10) N
    (qSize_leOrGtInv_le hv ch₁ ch₂) Γ (.or (ch₁.wire N) (ch₂.wire N) :: Δ)
    (g0StarB_leOrGt_base ch₁ ch₂)
    (g0StarB_leOrGt_step hu hv hs hWs ch₁ ch₂ hSucc)
  have hFN : F N = .and (.imp (andPrefix v N) (.and (ch₁.wire N) (ch₂.wire N)))
      (.or (ch₁.wire N) (ch₂.wire N)) := by simp only [F, leOrGtInv, Nat.le_refl, ↓reduceIte]
  have hxsProj : ∀ r : Fin 3,
      qSize (![andPrefix v N, ch₁.wire N, ch₂.wire N] r) ≤ 2 * N + 1 := by
    intro r; fin_cases r
    · exact Nat.le_of_eq (qSize_andPrefix hv N)
    · exact Nat.le_trans (Nat.le_of_eq (ch₁.wire_atom N (Nat.le_refl N)).2) (Nat.le_add_left 1 (2 * N))
    · exact Nat.le_trans (Nat.le_of_eq (ch₂.wire_atom N (Nat.le_refl N)).2) (Nat.le_add_left 1 (2 * N))
  let dProj : GStarBounded 0 (F N :: Γ) (.or (ch₁.wire N) (ch₂.wire N) :: Δ)
      (polyCost (400 * (2 * N + 1) + 1000) (F N :: Γ) (.or (ch₁.wire N) (ch₂.wire N) :: Δ)) :=
    (g0StarBRuleR (k := 3) ![andPrefix v N, ch₁.wire N, ch₂.wire N]
      (fun r => by
        fin_cases r
        · exact isQFree_andPrefix hv N
        · exact (ch₁.wire_atom N (Nat.le_refl N)).1
        · exact (ch₂.wire_atom N (Nat.le_refl N)).1)
      [.and (.imp (.var 0) (.and (.var 1) (.var 2))) (.or (.var 1) (.var 2))]
      (.or (.var 1) (.var 2))
      (F N :: Γ) Δ (by decide)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        have heq : BoolForm.inst ![andPrefix v N, ch₁.wire N, ch₂.wire N]
          (.and (.imp (.var 0) (.and (.var 1) (.var 2))) (.or (.var 1) (.var 2))) = F N := hFN.symm
        rw [heq]
        exact List.mem_cons_self)
      (2 * N + 1) (Nat.le_add_left 1 (2 * N)) hxsProj
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castHeadR rfl
  let dFin := (g0StarBCutPolyGen (Q := F N) (2 * N + 10) (isQFree_leOrGtInv hv ch₁ ch₂ N)
    (qSize_leOrGtInv_le hv ch₁ ch₂ N (Nat.le_refl N)) dLoop dProj).dropRPoly
    (R := .or (ch₁.wire N) (ch₂.wire N)) (Rsz := 3)
    (by simp only [qSize, (ch₁.wire_atom N (Nat.le_refl N)).2,
      (ch₂.wire_atom N (Nat.le_refl N)).2]; decide)
  exact dFin.mono (polyCost_mono (leOrGt_chain_arith N P₁ P₂) Γ Δ)

/-- Pure `Nat` body-budget helper for `g1StarB_t12_leOrGt` (zero `PolyBound` or `QCircuit` in scope). -/
private theorem t12LeOrGt_body_arith (C₁ C₂ C W₁ W₂ N K POut : Nat)
    (hC : C₁ + C₂ ≤ C) (hK5 : 5 ≤ K) (hN2K : N + 2 ≤ K)
    (hW24K : 4 + W₂ ≤ K) (hW1K : W₁ ≤ K) (_hW2K : W₂ ≤ K)
    (hOut : C + 300000 * (((K * K) * K) * K) + 500000 ≤ POut) :
    C₁ + (C₂ + ((W₂ + 1) * (45000 * ((4 + W₂) * (4 + W₂) * (4 + W₂))) +
      (N + 2) * (9000 + 5000 + 9000 + 16000 * (N + 2)) +
      (W₂ + 2) + (W₂ + 2) * (8 * (W₂ + 2) + 25)) + 8 * W₂) + 8 * W₁ + 3 + 2 ≤ POut := by
  have hK1 : 1 ≤ K := Nat.le_trans (by decide : 1 ≤ 5) hK5
  have hK2 : K * K ≤ ((K * K) * K) * K := by
    have ha : K * K * 1 ≤ K * K * K := Nat.mul_le_mul_left (K * K) hK1
    have hb : K * K * K * 1 ≤ K * K * K * K := Nat.mul_le_mul_left (K * K * K) hK1
    rw [Nat.mul_one] at ha hb
    exact Nat.le_trans ha hb
  have hN2Sq : (N + 2) * (9000 + 5000 + 9000 + 16000 * (N + 2)) ≤ 30000 * (((K * K) * K) * K) := by
    have h1a : 9000 + 5000 + 9000 ≤ 5000 * K :=
      Nat.le_trans (by decide : 9000 + 5000 + 9000 ≤ 5000 * 5) (Nat.mul_le_mul_left 5000 hK5)
    have h1b : 16000 * (N + 2) ≤ 16000 * K := Nat.mul_le_mul_left 16000 hN2K
    have h1 : 9000 + 5000 + 9000 + 16000 * (N + 2) ≤ 30000 * K := by
      have hs := Nat.add_le_add h1a h1b
      rw [← Nat.add_mul] at hs
      exact Nat.le_trans hs (Nat.mul_le_mul_right K (by decide))
    have h2 := Nat.mul_le_mul hN2K h1
    have h3 : K * (30000 * K) = 30000 * (K * K) := by
      rw [← Nat.mul_assoc, Nat.mul_comm K 30000, Nat.mul_assoc]
    rw [h3] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left 30000 hK2)
  have hSuccBd : (W₂ + 1) * (45000 * ((4 + W₂) * (4 + W₂) * (4 + W₂))) ≤
      45000 * (((K * K) * K) * K) := by
    have hc3 : (4 + W₂) * (4 + W₂) * (4 + W₂) ≤ (K * K) * K :=
      Nat.mul_le_mul (Nat.mul_le_mul hW24K hW24K) hW24K
    have hc4 := Nat.mul_le_mul (by omega : W₂ + 1 ≤ K) (Nat.mul_le_mul_left 45000 hc3)
    have hRe : K * (45000 * ((K * K) * K)) = 45000 * (((K * K) * K) * K) := by
      rw [← Nat.mul_assoc, Nat.mul_comm K 45000, Nat.mul_assoc, Nat.mul_comm K ((K * K) * K)]
    rw [hRe] at hc4; exact hc4
  have hQuad : (W₂ + 2) + (W₂ + 2) * (8 * (W₂ + 2) + 25) + 8 * W₂ + 8 * W₁ ≤
      100 * (((K * K) * K) * K) := by
    have hq1 : (W₂ + 2) + (W₂ + 2) * (8 * (W₂ + 2) + 25) + 8 * W₂ + 8 * W₁ ≤ 100 * (K * K) := by
      have ha : (W₂ + 2) * (8 * (W₂ + 2) + 25) ≤ K * (45 * K) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hRe : K * (45 * K) = 45 * (K * K) := by
        rw [← Nat.mul_assoc, Nat.mul_comm K 45, Nat.mul_assoc]
      rw [hRe] at ha
      have hb : (W₂ + 2) + 8 * W₂ + 8 * W₁ ≤ 17 * K := by omega
      have hc : 17 * K ≤ 17 * (K * K) := by
        have hk2 : K * 1 ≤ K * K := Nat.mul_le_mul_left K hK1
        rw [Nat.mul_one] at hk2
        exact Nat.mul_le_mul_left 17 hk2
      omega
    exact Nat.le_trans hq1 (Nat.mul_le_mul_left 100 hK2)
  have hSumK : (W₂ + 1) * (45000 * ((4 + W₂) * (4 + W₂) * (4 + W₂))) +
      (N + 2) * (9000 + 5000 + 9000 + 16000 * (N + 2)) +
      ((W₂ + 2) + (W₂ + 2) * (8 * (W₂ + 2) + 25) + 8 * W₂ + 8 * W₁) ≤
      300000 * (((K * K) * K) * K) := by
    have hs := Nat.add_le_add (Nat.add_le_add hSuccBd hN2Sq) hQuad
    rw [← Nat.add_mul, ← Nat.add_mul] at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_right _ (by decide))
  refine Nat.le_trans ?_ hOut
  have hAssoc : C₁ + (C₂ + ((W₂ + 1) * (45000 * ((4 + W₂) * (4 + W₂) * (4 + W₂))) +
      (N + 2) * (9000 + 5000 + 9000 + 16000 * (N + 2)) +
      (W₂ + 2) + (W₂ + 2) * (8 * (W₂ + 2) + 25)) + 8 * W₂) + 8 * W₁ + 3 + 2 =
      (C₁ + C₂) + ((W₂ + 1) * (45000 * ((4 + W₂) * (4 + W₂) * (4 + W₂))) +
      (N + 2) * (9000 + 5000 + 9000 + 16000 * (N + 2)) +
      ((W₂ + 2) + (W₂ + 2) * (8 * (W₂ + 2) + 25) + 8 * W₂ + 8 * W₁)) + (3 + 2) := by ac_rfl
  rw [hAssoc]
  exact Nat.add_le_add (Nat.add_le_add hC hSumK) (by decide)

/-- Body polynomial envelope for `T12BasicAx.leOrGt`. -/
def t12LeOrGtBodyPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  let wP := ((termBitPoly t₁).add (termBitPoly t₂)).add (PolyBound.const 5)
  let cP := (termCongrPoly t₁).add (termCongrPoly t₂)
  (cP.add ((PolyBound.const 300000).mul (((wP.mul wP).mul wP).mul wP))).add (PolyBound.const 500000)

/-- Full polynomial envelope for `T12BasicAx.leOrGt`. -/
def t12LeOrGtPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (((t12LeOrGtBodyPoly t₁ t₂).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂))).add
    ((PolyBound.const 40).mul (atomDualPoly (succTerm t₂) t₁))).add (PolyBound.const 4000)

/-- `G_1^*` compilation of `T12BasicAx.leOrGt`: `t₁ ≤ t₂ ∨ succTerm t₂ ≤ t₁`. -/
def g1StarB_t12_leOrGt {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.disj (.le t₁ t₂) (.le (succTerm t₂) t₁)) :: Δ)
      (polyCost ((t12LeOrGtPoly t₁ t₂).eval M) Γ Δ) := by
  let res1 := compileLeCircuit m env t₁ t₂
  let res2 := compileLeCircuit m env (succTerm t₂) t₁
  have hS1 := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hS2 := compileLeCircuit_spec (fun _ => false) m env
    (fun i => bitVecQFree_of_atom (hA i)) (succTerm t₂) t₁
  have hb1 := atomDualPoly_bounds res1.1.size res1.1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hS1.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hS1.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  have hb2 := atomDualPoly_bounds res2.1.size res2.1.maxLeafSize (atomCircuitPoly (succTerm t₂) t₁) M
    (Nat.le_trans hS2.2.1 ((atomCircuitPoly (succTerm t₂) t₁).eval_mono hM))
    (Nat.le_trans hS2.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  let D1 := (atomDualPoly t₁ t₂).eval M
  let D2 := (atomDualPoly (succTerm t₂) t₁).eval M
  let dDisj := g1StarB_proveDisjSigmaR res1.1 res2.1 res1.2 res2.2 Γ Δ
    ((t12LeOrGtBodyPoly t₁ t₂).eval M) D1 D2 hS1.1 hS1.2.2.1 hS2.1 hS2.2.2.1
    (Nat.le_trans hS1.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (Nat.le_trans hS2.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    hb1.2.2.2 hb2.2.2.2 hb1.1 hb2.1
    (qSize_atomPol_le_dualPoly hA hM true t₁ t₂).2
    (qSize_atomPol_le_dualPoly hA hM true (succTerm t₂) t₁).2
    (fun b1 b2 {Γ' Δ'} _ hDef1 hDef2 => by
      let r1A := compileTerm QCircuit.empty m env t₁
      let r2A := compileTerm r1A.circuit m env t₂
      let rLeA := addBvLeFlex r2A.circuit r1A.wires r2A.wires
        (fun j => Nat.lt_of_lt_of_le (r1A.lt j) (r1A.circuit.size_le_of_extends r2A.ext)) r2A.lt
      have e2A : r2A.circuit.Extends res1.1 := r2A.circuit.extends_of_logicExtends rLeA.ext
      have e1A : r1A.circuit.Extends res1.1 := r1A.circuit.extends_trans r2A.ext e2A
      let rS2 := compileTerm QCircuit.empty m env (succTerm t₂)
      let r1B := compileTerm rS2.circuit m env t₁
      let rLeB := addBvLeFlex r1B.circuit rS2.wires r1B.wires
        (fun j => Nat.lt_of_lt_of_le (rS2.lt j) (rS2.circuit.size_le_of_extends r1B.ext)) r1B.lt
      have e1B : r1B.circuit.Extends res2.1 := r1B.circuit.extends_of_logicExtends rLeB.ext
      have eS2 : rS2.circuit.Extends res2.1 := rS2.circuit.extends_trans r1B.ext e1B
      let stepS := fun (j : Fin 1) (c' : QCircuit) => compileTerm c' m env (vec1 t₂ j)
      let rArgsS := compileTermFam QCircuit.empty stepS
      let rSuccOut := compileFunc rArgsS.circuit succFunc rArgsS.wires rArgsS.lt
      have eSuccOut : rSuccOut.circuit.Extends res2.1 := eS2
      have eArgsS : rArgsS.circuit.Extends res2.1 :=
        rArgsS.circuit.extends_trans (rArgsS.circuit.extends_of_logicExtends rSuccOut.ext) eSuccOut
      have hProjS := compileTermFam_proj_spec QCircuit.empty stepS 0
      let r2B := compileTerm (compileTermFam_start QCircuit.empty stepS 0) m env t₂
      have e2B : r2B.circuit.Extends res2.1 := r2B.circuit.extends_trans hProjS.1 eArgsS
      have h2BEq : rArgsS.wires 0 = r2B.wires := hProjS.2
      let W₁ := termWidth m t₁; let W₂ := termWidth m t₂
      let Ws := termWidth m (succTerm t₂); let N := Nat.max W₁ (W₂ + 1)
      have hWsEq : Ws = W₂ + 1 := Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le W₂))
      have hWs : Ws ≤ W₂ + 1 := Nat.le_of_eq hWsEq
      have hN1 : Nat.max W₁ W₂ ≤ N :=
        Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_succ _) (Nat.le_max_right _ _)⟩
      have hN2 : Nat.max Ws W₁ ≤ N := by
        rw [hWsEq]; exact Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.le_max_left _ _⟩
      let u1A := circuitBitVec b1 r1A.wires; let u2A := circuitBitVec b1 r2A.wires
      let u1B := circuitBitVec b2 r1B.wires; let u2B := circuitBitVec b2 r2B.wires
      let s2B := circuitBitVec b2 rS2.wires
      have hu1A := bitVecAtom_circuitBitVec b1 r1A.wires
      have hu2A := bitVecAtom_circuitBitVec b1 r2A.wires
      have hu1B := bitVecAtom_circuitBitVec b2 r1B.wires
      have hu2B := bitVecAtom_circuitBitVec b2 r2B.wires
      have hs2B := bitVecAtom_circuitBitVec b2 rS2.wires
      let Γ1 := bvEqList u1A u1B ++ Γ'
      let Γ2 := bvEqList u2A u2B ++ Γ1
      let succL := accumList (bvSuccBit u2B s2B) (W₂ + 2)
      let Γ3 := succL ++ Γ2
      have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have sub2 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
      have sub3 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (sub2 _ h)
      let ch1Raw := leChain_compileLe m env t₁ t₂ N hN1 b1 Γ3 (fun φ hφ => sub3 _ (hDef1 φ hφ))
      let ch1 := ch1Raw.transferBvEqFwd hu1A hu2A hu1B hu2B
        (fun k hk => List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
        (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      let ch2 := leChain_compileLe m env (succTerm t₂) t₁ N hN2 b2 Γ3 (fun φ hφ => sub3 _ (hDef2 φ hφ))
      have hTop1 : ch1.wire N = .fvar (b1 + res1.2) :=
        leChain_compileLe_wire_top m env t₁ t₂ N hN1 b1 Γ3 (fun φ hφ => sub3 _ (hDef1 φ hφ))
      have hTop2 : ch2.wire N = .fvar (b2 + res2.2) :=
        leChain_compileLe_wire_top m env (succTerm t₂) t₁ N hN2 b2 Γ3 (fun φ hφ => sub3 _ (hDef2 φ hφ))
      let goalOr := QForm.or (.fvar (b1 + res1.2)) (.fvar (b2 + res2.2))
      let dCore := ((g0StarB_leOrGt_chain hu1B hu2B hs2B hWs ch1 ch2
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ')).castHeadR
        (congrArg₂ QForm.or hTop1 hTop2)).toZeroAdd.mono
        (Nat.add_le_add_left (polyCost_mono_consR _ _ Δ' goalOr) 0)
      have hSLen : succL.length ≤ W₂ + 2 := by dsimp only [succL]; rw [accumList_length]
      have hSSz : qListSize succL ≤ (W₂ + 2) * (8 * (W₂ + 2) + 25) :=
        qListSize_accumList_le _ _ _ (fun k hk =>
          Nat.le_trans (qSize_bvSuccBit_le hu2B hs2B k) (by omega))
      let d3 := g0StarB_seq_ctx hSLen hSSz
        (fun B1 dB1 => g0StarB_compileSucc_spec rArgsS.circuit res2.1 rArgsS.wires rArgsS.lt
          eSuccOut B1 (fun φ hφ => sub2 _ (hDef2 φ hφ))
          (dB1.castL (congrArg (fun w => accumList (bvSuccBit (circuitBitVec b2 w) s2B) (W₂ + 2) ++ Γ2)
            h2BEq.symm))) dCore
      let d2 := g0StarB_seq_bvEq hu2A hu2B
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2A e2B B
          (fun φ hφ => sub1 _ (hDef1 φ hφ)) (fun φ hφ => sub1 _ (hDef2 φ hφ)) dB) d3
      let d1 := (g0StarB_seq_bvEq hu1A hu1B
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1A e1B B hDef1 hDef2 dB)
        d2).ofZeroAdd.dropRPoly (R := goalOr) (Rsz := 3) (by dsimp only [goalOr, qSize]; decide)
      refine d1.mono (polyCost_mono ?_ Γ' Δ')
      have hws0 : termWidth m (vec1 t₂ 0) = W₂ := rfl
      rw [hws0]
      simp only [Nat.max_self]
      clear d1 d2 d3 dCore hTop1 hTop2 ch1 ch2 ch1Raw hS1 hS2 hb1 hb2
      let wP := ((termBitPoly t₁).add (termBitPoly t₂)).add (PolyBound.const 5)
      let cP := (termCongrPoly t₁).add (termCongrPoly t₂)
      have hW1 : W₁ ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
      have hW2 : W₂ ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
      have hw1 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hw2 := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (PolyBound.const 5) M
      rw [PolyBound.eval_const] at hw2
      have hc1 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
      have hm1 := PolyBound.eval_mul wP wP M
      have hm2 := PolyBound.eval_mul (wP.mul wP) wP M
      have hm3 := PolyBound.eval_mul ((wP.mul wP).mul wP) wP M
      have ha1 := PolyBound.le_eval_add cP ((PolyBound.const 300000).mul (((wP.mul wP).mul wP).mul wP)) M
      have ha2 := PolyBound.le_eval_add (cP.add ((PolyBound.const 300000).mul (((wP.mul wP).mul wP).mul wP)))
        (PolyBound.const 500000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, hm3, hm2, hm1] at ha1
      rw [PolyBound.eval_const] at ha2
      have hNW : N ≤ W₁ + W₂ + 1 :=
        Nat.max_le.mpr ⟨Nat.le_add_right W₁ (W₂ + 1), Nat.le_add_left (W₂ + 1) W₁⟩
      exact t12LeOrGt_body_arith ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M)
        (cP.eval M) W₁ W₂ N (wP.eval M) ((t12LeOrGtBodyPoly t₁ t₂).eval M) hc1
        (by dsimp only [wP] at hw2 ⊢; omega)
        (by dsimp only [wP, W₁, W₂] at hw1 hw2 hNW hW1 hW2 ⊢; omega)
        (by dsimp only [wP, W₂] at hw1 hw2 hW2 ⊢; omega)
        (by dsimp only [wP, W₁] at hw1 hw2 hW1 ⊢; omega)
        (by dsimp only [wP, W₂] at hw1 hw2 hW2 ⊢; omega)
        (Nat.le_trans (Nat.add_le_add_right
          (Nat.le_trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (by decide : 300000 ≤ 300000 + 1)) _) ha1) 500000)
          (Nat.le_trans (Nat.add_le_add_left (by decide : 500000 ≤ 500000 + 1) _) ha2)))
  refine dDisj.mono (polyCost_mono ?_ Γ Δ)
  have hd1 := PolyBound.le_eval_add (t12LeOrGtBodyPoly t₁ t₂)
    ((PolyBound.const 40).mul (atomDualPoly t₁ t₂)) M
  have hd2 := PolyBound.le_eval_add
    ((t12LeOrGtBodyPoly t₁ t₂).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂)))
    ((PolyBound.const 40).mul (atomDualPoly (succTerm t₂) t₁)) M
  have hd3 := PolyBound.le_eval_add
    (((t12LeOrGtBodyPoly t₁ t₂).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂))).add
      ((PolyBound.const 40).mul (atomDualPoly (succTerm t₂) t₁)))
    (PolyBound.const 4000) M
  rw [PolyBound.eval_mul, PolyBound.eval_const] at hd1 hd2
  rw [PolyBound.eval_const] at hd3
  dsimp only [t12LeOrGtPoly, D1, D2] at hd1 hd2 hd3 ⊢
  clear dDisj hS1 hS2 hb1 hb2
  omega

/-! ## Section 3: Linear `(W + 1)`-Way Highest-Bit Dichotomy, `onesLenFunc`, & `shrPV1` -/

/-- Conjunction asserting that the top `k` bits `W - k .. W - 1` of `c : BitVecQ W` are `⊥`. -/
def suffixZeroAux {W : Nat} (c : BitVecQ W) : Nat → QForm
  | 0 => .top
  | k + 1 => .and (qIff (bitAt c (W - (k + 1))) .bot) (suffixZeroAux c k)

/-- `suffixZeroAux c k` is quantifier-free for atomic `c`. -/
theorem isQFree_suffixZeroAux {W : Nat} {c : BitVecQ W} (hc : BitVecAtom c) :
    ∀ k : Nat, IsQFree (suffixZeroAux c k) = true
  | 0 => rfl
  | k + 1 => by
      have ha := isQFree_qIff (ψ := .bot) (isQFree_bitAt hc (W - (k + 1))) rfl
      have hb := isQFree_suffixZeroAux hc k
      simp only [suffixZeroAux, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb ⊢
      exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩

/-- Exact `qSize` of `suffixZeroAux c k` for atomic `c`. -/
theorem qSize_suffixZeroAux {W : Nat} {c : BitVecQ W} (hc : BitVecAtom c) :
    ∀ k : Nat, qSize (suffixZeroAux c k) = 8 * k + 1
  | 0 => rfl
  | k + 1 => by
      dsimp only [suffixZeroAux, qIff]
      simp only [qSize, qSize_bitAt hc (W - (k + 1)), qSize_suffixZeroAux hc k]
      omega

/-- Unpack `suffixZeroAux c k` at the head of `Γ` into individual `qIff (bitAt c j) .bot ∈ Γ'`
hypotheses for all `W - k ≤ j < W`, at any rank `r` without cuts. -/
def gStarB_unpackSuffixZeroAux {r P : Nat} {W : Nat} (c : BitVecQ W) :
    ∀ (k : Nat) {Γ Δ : List QForm},
      (∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
        (∀ j, W - k ≤ j → j < W → qIff (bitAt c j) .bot ∈ Γ') →
        GStarBounded r Γ' Δ (polyCost P Γ' Δ)) →
      GStarBounded r (suffixZeroAux c k :: Γ) Δ
        (polyCost (P + 4 * k + 2) (suffixZeroAux c k :: Γ) Δ)
  | 0, Γ, Δ, hCont =>
      let d := hCont (fun _ h => List.mem_cons_of_mem _ h)
        (fun j hjLo hjHi => absurd (Nat.lt_of_le_of_lt hjLo hjHi) (Nat.lt_irrefl W))
      d.mono (polyCost_mono (by omega) _ _)
  | k + 1, Γ, Δ, hCont =>
      let headF := qIff (bitAt c (W - (k + 1))) .bot
      let restF := suffixZeroAux c k
      let dIH := gStarB_unpackSuffixZeroAux c k (Γ := headF :: Γ) (Δ := Δ)
        (fun hSub hHi => hCont (fun _ h => hSub _ (List.mem_cons_of_mem _ h))
          (fun j hjLo hjHi => by
            by_cases hjEq : j = W - (k + 1)
            · subst hjEq; exact hSub _ List.mem_cons_self
            · exact hHi j (by omega) hjHi))
      let dEx := gStarB_exchangeL0 restF headF dIH
      (gStarB_andL_poly2 headF restF dEx).mono
        (polyCost_mono (by omega) (suffixZeroAux c (k + 1) :: Γ) Δ)

/-- Tail list of positive highest-bit cases `(bitAt c (W - j) ↔ ⊤) ∧ suffixZeroAux c (j - 1)`
for `j = k, k - 1, ..., 1`. -/
def highestBitTail {W : Nat} (c : BitVecQ W) : Nat → List QForm
  | 0 => []
  | k + 1 => .and (qIff (bitAt c (W - (k + 1))) .top) (suffixZeroAux c k) :: highestBitTail c k

/-- Exact length of `highestBitTail c k`. -/
@[simp] theorem length_highestBitTail {W : Nat} (c : BitVecQ W) (k : Nat) :
    (highestBitTail c k).length = k := by
  induction k with
  | zero => rfl
  | succ k' ih => simp only [highestBitTail, List.length_cons, ih]

/-- Exact indexing of `highestBitTail c k` at `i < k ≤ W`: corresponds to highest set bit `W - k + i`. -/
theorem getElem_highestBitTail {W : Nat} (c : BitVecQ W) :
    ∀ (k : Nat), k ≤ W → ∀ (i : Nat) (hi : i < (highestBitTail c k).length),
      (highestBitTail c k).get ⟨i, hi⟩ =
        .and (qIff (bitAt c (W - k + i)) .top) (suffixZeroAux c (k - 1 - i))
  | 0, _, _, hi => nomatch hi
  | k + 1, _, 0, _ => by
      simp only [highestBitTail, List.get_eq_getElem, List.getElem_cons_zero,
        Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
  | k + 1, hk, i + 1, hi => by
      simp only [highestBitTail, List.length_cons, length_highestBitTail] at hi
      have hih := getElem_highestBitTail c k (Nat.le_of_succ_le hk) i
        (by rw [length_highestBitTail]; omega)
      simp only [highestBitTail, List.get_eq_getElem, List.getElem_cons_succ] at hih ⊢
      rw [hih]
      have h1 : W - k + i = W - (k + 1) + (i + 1) := by omega
      have h2 : k - 1 - i = (k + 1) - 1 - (i + 1) := by omega
      rw [h1, h2]

/-- `qDisj (highestBitTail c k)` is quantifier-free for atomic `c`. -/
theorem isQFree_qDisj_highestBitTail {W : Nat} {c : BitVecQ W} (hc : BitVecAtom c) :
    ∀ k : Nat, IsQFree (qDisj (highestBitTail c k)) = true
  | 0 => rfl
  | k + 1 => by
      have ha := isQFree_qIff (ψ := .top) (isQFree_bitAt hc (W - (k + 1))) rfl
      have hb := isQFree_suffixZeroAux hc k
      have hc0 := isQFree_qDisj_highestBitTail hc k
      simp only [highestBitTail, qDisj, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb hc0 ⊢
      exact ⟨⟨⟨ha.1, hb.1⟩, hc0.1⟩, ⟨ha.2, hb.2⟩, hc0.2⟩

/-- Quadratic `qSize` bound for `qDisj (highestBitTail c k)`. -/
theorem qSize_qDisj_highestBitTail_le {W : Nat} {c : BitVecQ W} (hc : BitVecAtom c) :
    ∀ k : Nat, qSize (qDisj (highestBitTail c k)) ≤ (k + 1) * (8 * k + 10)
  | 0 => by simp only [highestBitTail, qDisj, qSize]; decide
  | k + 1 => by
      have hih := qSize_qDisj_highestBitTail_le hc k
      dsimp only [highestBitTail, qDisj, qIff]
      simp only [qSize, qSize_bitAt hc (W - (k + 1)), qSize_suffixZeroAux hc k]
      have hMul : (k + 1) * (8 * k + 10) ≤ (k + 1) * (8 * (k + 1) + 10) :=
        Nat.mul_le_mul_left (k + 1) (by omega)
      have h2 : k + 1 + 1 = k + 2 := rfl
      rw [h2]
      have hStep : (k + 2) * (8 * (k + 1) + 10) =
          (k + 1) * (8 * (k + 1) + 10) + (8 * (k + 1) + 10) := by
        rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      omega

/-- Truth-table validity of splitting `S ∨ T` on bit `b` into `((b ↔ ⊥) ∧ S) ∨ (((b ↔ ⊤) ∧ S) ∨ T)`. -/
private theorem highestBit_split_valid :
    boolSeqValidAll (k := 3)
      [.or (.var 1) (.var 2)]
      [.or (.and (BoolForm.iff (.var 0) .bot) (.var 1))
        (.or (.and (BoolForm.iff (.var 0) .top) (.var 1)) (.var 2))] = true := by
  decide

/-- Pure `Nat` step-budget helper for `g0StarB_highestBit_disj`. -/
private theorem highestBit_disj_step_arith (k : Nat) :
    ((k + 1) * (5000 * (k + 1) * (k + 1)) +
      (400 * ((k + 1) * (8 * k + 10)) + 1000) +
      ((k + 1) * (8 * k + 20)) + 5) +
      ((k + 2) * (8 * (k + 1) + 20)) + 2 ≤
    (k + 2) * (5000 * (k + 2) * (k + 2)) := by
  have h1 : (k + 1) * (5000 * (k + 1) * (k + 1)) ≤ (k + 1) * (5000 * (k + 2) * (k + 2)) :=
    Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul (Nat.mul_le_mul_left 5000 (by omega)) (by omega))
  have h2 : (400 * ((k + 1) * (8 * k + 10)) + 1000) + ((k + 1) * (8 * k + 20)) + 5 +
      ((k + 2) * (8 * (k + 1) + 20)) + 2 ≤ 5000 * (k + 2) * (k + 2) := by
    have ha : 400 * ((k + 1) * (8 * k + 10)) ≤ (k + 2) * (4000 * (k + 2)) := by
      have h0 : 8 * k + 10 ≤ 10 * (k + 2) := by omega
      have h0' := Nat.mul_le_mul_left 400 (Nat.mul_le_mul (Nat.le_succ (k + 1)) h0)
      have hRe : 400 * ((k + 2) * (10 * (k + 2))) = (k + 2) * (4000 * (k + 2)) := by
        rw [← Nat.mul_assoc 400 (k + 2), Nat.mul_comm 400 (k + 2), Nat.mul_assoc (k + 2),
          ← Nat.mul_assoc 400 10]
      rw [hRe] at h0'; exact h0'
    have hc : (k + 1) * (8 * k + 20) ≤ (k + 2) * (10 * (k + 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hd : (k + 2) * (8 * (k + 1) + 20) ≤ (k + 2) * (20 * (k + 2)) :=
      Nat.mul_le_mul_left (k + 2) (by omega)
    have he : 1000 + 5 + 2 ≤ (k + 2) * (300 * (k + 2)) := by
      have h600 : 600 ≤ 300 * (k + 2) := by
        have hm := Nat.mul_le_mul_left 300 (by omega : 2 ≤ k + 2)
        exact hm
      exact Nat.le_trans (by decide : 1000 + 5 + 2 ≤ 2 * 600) (Nat.mul_le_mul (by omega) h600)
    have hR : 5000 * (k + 2) * (k + 2) = (k + 2) * (5000 * (k + 2)) := by ac_rfl
    rw [hR]
    have hComb : 400 * ((k + 1) * (8 * k + 10)) + (1000 + 5 + 2) +
        (k + 1) * (8 * k + 20) + (k + 2) * (8 * (k + 1) + 20) ≤
        (k + 2) * (5000 * (k + 2)) := by
      have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha he) hc) hd
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add] at hs
      refine Nat.le_trans hs (Nat.mul_le_mul_left (k + 2) ?_)
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right (k + 2) (by decide)
    have hEqL : (400 * ((k + 1) * (8 * k + 10)) + 1000) + ((k + 1) * (8 * k + 20)) + 5 +
        ((k + 2) * (8 * (k + 1) + 20)) + 2 =
        400 * ((k + 1) * (8 * k + 10)) + (1000 + 5 + 2) +
        (k + 1) * (8 * k + 20) + (k + 2) * (8 * (k + 1) + 20) := by ac_rfl
    rw [hEqL]; exact hComb
  have hSplit : (k + 2) * (5000 * (k + 2) * (k + 2)) =
      (k + 1) * (5000 * (k + 2) * (k + 2)) + 5000 * (k + 2) * (k + 2) := by
    rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
  rw [hSplit]
  have hEqA : ((k + 1) * (5000 * (k + 1) * (k + 1)) +
      (400 * ((k + 1) * (8 * k + 10)) + 1000) +
      ((k + 1) * (8 * k + 20)) + 5) + ((k + 2) * (8 * (k + 1) + 20)) + 2 =
      (k + 1) * (5000 * (k + 1) * (k + 1)) +
      ((400 * ((k + 1) * (8 * k + 10)) + 1000) + ((k + 1) * (8 * k + 20)) + 5 +
        ((k + 2) * (8 * (k + 1) + 20)) + 2) := by ac_rfl
  rw [hEqA]
  exact Nat.add_le_add h1 h2

/-- Base `k = 0` case for `g0StarB_highestBit_disj`. -/
private def g0StarB_highestBit_disj_zero {W : Nat} (c : BitVecQ W) (Γ Δ : List QForm) :
    GStarBounded 0 Γ (.or (suffixZeroAux c 0) (qDisj (highestBitTail c 0)) :: Δ)
      (polyCost ((0 + 1) * (5000 * (0 + 1) * (0 + 1))) Γ Δ) :=
  ((g0StarBRule (k := 0) Fin.elim0 (fun r => Fin.elim0 r)
    [] (.or .top .bot) Γ Δ (by decide) (fun _ h => nomatch h)
    1 (Nat.le_refl 1) (fun r => Fin.elim0 r) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨(fun _ h => nomatch h), Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
    (polyCost_mono (Nat.le_of_ble_eq_true rfl) Γ Δ)

/-- Inductive `k → k + 1` combinator for `g0StarB_highestBit_disj`. -/
private def g0StarB_highestBit_disj_step {W : Nat} {c : BitVecQ W} (hc : BitVecAtom c)
    (k : Nat) {Γ Δ : List QForm}
    (dPrev : GStarBounded 0 Γ
      (.or (suffixZeroAux c k) (qDisj (highestBitTail c k)) ::
        .or (suffixZeroAux c (k + 1)) (qDisj (highestBitTail c (k + 1))) :: Δ)
      (polyCost ((k + 1) * (5000 * (k + 1) * (k + 1))) Γ
        (.or (suffixZeroAux c (k + 1)) (qDisj (highestBitTail c (k + 1))) :: Δ))) :
    GStarBounded 0 Γ (.or (suffixZeroAux c (k + 1)) (qDisj (highestBitTail c (k + 1))) :: Δ)
      (polyCost ((k + 2) * (5000 * (k + 2) * (k + 2))) Γ Δ) := by
  let bBit := bitAt c (W - (k + 1))
  let S := suffixZeroAux c k
  let T := qDisj (highestBitTail c k)
  let prevOr := QForm.or S T
  let goalOr := QForm.or (suffixZeroAux c (k + 1)) (qDisj (highestBitTail c (k + 1)))
  have hPrevQF : IsQFree prevOr = true := by
    have hs := isQFree_suffixZeroAux hc k
    have ht := isQFree_qDisj_highestBitTail hc k
    simp only [prevOr, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hs ht ⊢
    exact ⟨⟨hs.1, ht.1⟩, hs.2, ht.2⟩
  have hPrevSz : qSize prevOr ≤ (k + 1) * (8 * k + 20) := by
    have ht := qSize_qDisj_highestBitTail_le hc k
    dsimp only [prevOr, S, T]; simp only [qSize, qSize_suffixZeroAux hc k]
    have hm : (k + 1) * (8 * k + 20) = (k + 1) * (8 * k + 10) + (k + 1) * 10 := by
      rw [← Nat.mul_add]
    omega
  have hGoalSz : qSize goalOr ≤ (k + 2) * (8 * (k + 1) + 20) := by
    have ht := qSize_qDisj_highestBitTail_le hc (k + 1)
    dsimp only [goalOr]; simp only [qSize, qSize_suffixZeroAux hc (k + 1)]
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2] at ht
    have hm : (k + 2) * (8 * (k + 1) + 20) = (k + 2) * (8 * (k + 1) + 10) + (k + 2) * 10 := by
      rw [← Nat.mul_add]
    omega
  have hxs : ∀ r : Fin 3, qSize (![bBit, S, T] r) ≤ (k + 1) * (8 * k + 10) := by
    intro r; fin_cases r
    · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hc (W - (k + 1))))
        (Nat.mul_le_mul (Nat.succ_pos k) (by omega : 1 ≤ 8 * k + 10))
    · exact Nat.le_trans (Nat.le_of_eq (qSize_suffixZeroAux hc k))
        (Nat.le_trans (by omega : 8 * k + 1 ≤ 1 * (8 * k + 10))
          (Nat.mul_le_mul_right _ (Nat.succ_pos k)))
    · exact qSize_qDisj_highestBitTail_le hc k
  let dStep : GStarBounded 0 (prevOr :: Γ) (goalOr :: Δ)
      (polyCost (400 * ((k + 1) * (8 * k + 10)) + 1000) (prevOr :: Γ) (goalOr :: Δ)) :=
    ((g0StarBRule (k := 3) ![bBit, S, T]
      (fun r => by
        fin_cases r
        · exact isQFree_bitAt hc (W - (k + 1))
        · exact isQFree_suffixZeroAux hc k
        · exact isQFree_qDisj_highestBitTail hc k)
      [.or (.var 1) (.var 2)]
      (.or (.and (BoolForm.iff (.var 0) .bot) (.var 1))
        (.or (.and (BoolForm.iff (.var 0) .top) (.var 1)) (.var 2)))
      (prevOr :: Γ) Δ highestBit_split_valid
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      ((k + 1) * (8 * k + 10))
      (Nat.mul_le_mul (Nat.succ_pos k) (by omega : 1 ≤ 8 * k + 10))
      hxs (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
       Nat.le_of_ble_eq_true rfl⟩).castHeadR
      rfl).mono (polyCost_mono_consR _ (prevOr :: Γ) Δ goalOr)
  let dCut := (g0StarBCutPolyGen (Q := prevOr) ((k + 1) * (8 * k + 20)) hPrevQF hPrevSz
    dPrev dStep).dropRPoly (R := goalOr) (Rsz := (k + 2) * (8 * (k + 1) + 20)) hGoalSz
  exact dCut.mono (polyCost_mono (highestBit_disj_step_arith k) Γ Δ)

/-- Linear-recursion `G_0^*` proof of `.or (suffixZeroAux c k) (qDisj (highestBitTail c k))`
with zero exponential branching. -/
def g0StarB_highestBit_disj {W : Nat} {c : BitVecQ W} (hc : BitVecAtom c) :
    ∀ (k : Nat) {Γ Δ : List QForm},
      GStarBounded 0 Γ (.or (suffixZeroAux c k) (qDisj (highestBitTail c k)) :: Δ)
        (polyCost ((k + 1) * (5000 * (k + 1) * (k + 1))) Γ Δ)
  | 0, Γ, Δ => g0StarB_highestBit_disj_zero c Γ Δ
  | k + 1, _, _ => g0StarB_highestBit_disj_step hc k (g0StarB_highestBit_disj hc k)

/-- Pure `Nat` budget helper for `gStarB_highestBit_cases`. -/
private theorem highestBit_cases_arith (P W : Nat) :
    (W + 1) * (5000 * (W + 1) * (W + 1)) + ((W + 1) * (P + 4 * W + 6 + 3) + 2) +
      (W + 1) * (8 * W + 20) + 5 ≤
    (W + 1) * (P + 4 * W + 10) + (W + 1) * (6000 * (W + 1) * (W + 1)) + 100 := by
  have h1 : (W + 1) * (P + 4 * W + 6 + 3) ≤ (W + 1) * (P + 4 * W + 10) :=
    Nat.mul_le_mul_left (W + 1) (by omega)
  have h2 : (W + 1) * (5000 * (W + 1) * (W + 1)) + (W + 1) * (8 * W + 20) ≤
      (W + 1) * (6000 * (W + 1) * (W + 1)) := by
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left (W + 1) ?_
    have hSub : 8 * W + 20 ≤ 1000 * (W + 1) * (W + 1) := by
      have ha : 8 * W + 20 ≤ 20 * (W + 1) := by omega
      have hb : 20 * (W + 1) ≤ 1000 * (W + 1) := Nat.mul_le_mul_right (W + 1) (by decide)
      have hc : 1000 * (W + 1) * 1 ≤ 1000 * (W + 1) * (W + 1) :=
        Nat.mul_le_mul_left (1000 * (W + 1)) (Nat.succ_pos W)
      rw [Nat.mul_one] at hc
      exact Nat.le_trans ha (Nat.le_trans hb hc)
    have hAdd := Nat.add_le_add_left hSub (5000 * (W + 1) * (W + 1))
    have hR : 5000 * (W + 1) * (W + 1) + 1000 * (W + 1) * (W + 1) =
        6000 * (W + 1) * (W + 1) := by
      rw [Nat.mul_assoc 5000, Nat.mul_assoc 1000, Nat.mul_assoc 6000, ← Nat.add_mul]
    rw [hR] at hAdd; exact hAdd
  have hEq : (W + 1) * (5000 * (W + 1) * (W + 1)) + ((W + 1) * (P + 4 * W + 6 + 3) + 2) +
      (W + 1) * (8 * W + 20) + 5 =
      (W + 1) * (P + 4 * W + 6 + 3) +
      ((W + 1) * (5000 * (W + 1) * (W + 1)) + (W + 1) * (8 * W + 20)) + (2 + 5) := by ac_rfl
  rw [hEq]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) (by decide)

/-- Polynomial-size `(W + 1)`-way highest-bit case split on any atomic `c : BitVecQ W` in `G_r^*`:
splits cleanly into `L = 0` (`∀ j < W, bitAt c j ↔ ⊥`) and `L = m + 1` (`m < W`: `bitAt c m ↔ ⊤`
and `∀ j, m < j → j < W → bitAt c j ↔ ⊥`), calling each branch continuation **once**. -/
def gStarB_highestBit_cases {r P : Nat} {W : Nat} {c : BitVecQ W} (hc : BitVecAtom c)
    {Γ Δ : List QForm}
    (hZero : ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      (∀ j < W, qIff (bitAt c j) .bot ∈ Γ') →
      GStarBounded r Γ' Δ (polyCost P Γ' Δ))
    (hPos : ∀ (m : Nat), m < W → ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      qIff (bitAt c m) .top ∈ Γ' →
      (∀ j, m < j → j < W → qIff (bitAt c j) .bot ∈ Γ') →
      GStarBounded r Γ' Δ (polyCost P Γ' Δ)) :
    GStarBounded r Γ Δ
      (polyCost ((W + 1) * (P + 4 * W + 10) + (W + 1) * (6000 * (W + 1) * (W + 1)) + 100) Γ Δ) := by
  let casesL := suffixZeroAux c W :: highestBitTail c W
  have hLen : casesL.length = W + 1 := by
    simp only [casesL, List.length_cons, length_highestBitTail]
  let disjF := qDisj casesL
  have hDisjQF : IsQFree disjF = true := by
    have hs := isQFree_suffixZeroAux hc W
    have ht := isQFree_qDisj_highestBitTail hc W
    simp only [disjF, casesL, qDisj, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hs ht ⊢
    exact ⟨⟨hs.1, ht.1⟩, hs.2, ht.2⟩
  have hDisjSz : qSize disjF ≤ (W + 1) * (8 * W + 20) := by
    have ht := qSize_qDisj_highestBitTail_le hc W
    dsimp only [disjF, casesL, qDisj]; simp only [qSize, qSize_suffixZeroAux hc W]
    have hm : (W + 1) * (8 * W + 20) = (W + 1) * (8 * W + 10) + (W + 1) * 10 := by
      rw [← Nat.mul_add]
    omega
  let dDisj : GStarBounded r Γ (disjF :: Δ)
      (polyCost ((W + 1) * (5000 * (W + 1) * (W + 1))) Γ Δ) :=
    (g0StarB_highestBit_disj hc W (Γ := Γ) (Δ := Δ)).monoRank (Nat.zero_le r)
  let Pbr := P + 4 * W + 6
  let dElim := gStarB_qDisj_elimL (r := r) (Pstep := Pbr) (Γ := Γ) (Δ := Δ) casesL
    (fun k hk => by
      cases k with
      | zero =>
          have h0 : casesL[0] = suffixZeroAux c W := rfl
          rw [h0]
          have hStep0 : P + 4 * W + 2 ≤ Pbr :=
            Nat.add_le_add (Nat.le_refl (P + 4 * W)) (by decide : 2 ≤ 6)
          exact (gStarB_unpackSuffixZeroAux (r := r) (P := P) c W (Γ := Γ) (Δ := Δ)
            (fun hSub hHi => hZero hSub (fun j hj => hHi j (by omega) hj))).mono
            (polyCost_mono hStep0 (suffixZeroAux c W :: Γ) Δ)
      | succ i =>
          have hiW : i < W := by rw [hLen] at hk; omega
          have hiT : i < (highestBitTail c W).length := by rw [length_highestBitTail]; exact hiW
          have hElem : casesL[i + 1] =
              .and (qIff (bitAt c i) .top) (suffixZeroAux c (W - 1 - i)) := by
            have he := getElem_highestBitTail c W (Nat.le_refl W) i hiT
            simp only [List.get_eq_getElem] at he
            have hIdx : W - W + i = i := by omega
            rw [hIdx] at he
            exact he
          rw [hElem]
          let topI := qIff (bitAt c i) .top
          let sufI := suffixZeroAux c (W - 1 - i)
          let dU := gStarB_unpackSuffixZeroAux (r := r) (P := P) c (W - 1 - i)
            (Γ := topI :: Γ) (Δ := Δ)
            (fun hSub hHi => hPos i hiW
              (fun _ h => hSub _ (List.mem_cons_of_mem _ h))
              (hSub _ List.mem_cons_self)
              (fun j hjLo hjHi => hHi j (by omega) hjHi))
          let dEx := gStarB_exchangeL0 sufI topI dU
          let dAnd := gStarB_andL_poly2 topI sufI dEx
          have hStepLe : P + 4 * (W - 1 - i) + 2 + 2 + 2 ≤ Pbr :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_left
                (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.sub_le (W - 1) i) (Nat.sub_le W 1))) P)
              2) 2) 2
          exact dAnd.mono (polyCost_mono hStepLe (.and topI sufI :: Γ) Δ))
  let dCut := gStarBCutQFreePoly ((W + 1) * (8 * W + 20)) hDisjQF hDisjSz dDisj dElim
  have hArith : (W + 1) * (5000 * (W + 1) * (W + 1)) + (casesL.length * (Pbr + 3) + 2) +
      (W + 1) * (8 * W + 20) + 5 ≤
      (W + 1) * (P + 4 * W + 10) + (W + 1) * (6000 * (W + 1) * (W + 1)) + 100 := by
    rw [hLen]; exact highestBit_cases_arith P W
  exact dCut.mono (polyCost_mono hArith Γ Δ)

/-- Truth-table contradiction for `(a ↔ ⊤) ∧ (a ↔ ⊥)`. -/
private theorem top_bot_contra_valid :
    boolSeqValidAll (k := 1) [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 0) .bot] [] = true := by
  decide

/-- From `qIff (.fvar (b + ws j)) .top ∈ Γ`, derive `.neg (.fvar (b + (addIsZero c ws hlt).wire))`
in `G_0^*`. -/
def g0StarB_notIsZero_of_bitTop {W : Nat} {c cTot : QCircuit}
    (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size)
    (hExt : (addIsZero c ws hlt).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (j : Fin W) (hTop : qIff (.fvar (b + ws j)) .top ∈ Γ) :
    GStarBounded 0 Γ (.neg (.fvar (b + (addIsZero c ws hlt).wire)) :: Δ)
      (polyCost (W * 1500 + 3000) Γ Δ) := by
  let zF := QForm.fvar (b + (addIsZero c ws hlt).wire)
  let bitBot := qIff (.fvar (b + ws j)) .bot
  let dElim := g0StarB_addIsZero_elim_bit ws hlt hExt (Γ := zF :: Γ) (Δ := Δ)
    (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self j
  let dBot := g0StarBRuleBot (k := 1) ![.fvar (b + ws j)] (fun r => by fin_cases r; rfl)
    [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 0) .bot] (bitBot :: zF :: Γ) Δ
    top_bot_contra_valid
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hTop)
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)
  let dCut := g0StarBCutPolyGen (Q := bitBot) 7 rfl
    (by dsimp only [bitBot, qIff]; simp only [qSize]; decide) dElim dBot
  let dNeg := (gStarB_negR_poly zF dCut).dropRPoly (R := .neg zF) (Rsz := 2)
    (by dsimp only [zF]; simp only [qSize]; decide)
  have hAssoc : ∀ x a b c d e f : Nat,
      (((x + a + b + c + d) + e) + f + f) = x + (a + b + c + d + e + f + f) := by
    intro x a b c d e f; omega
  have hArith : (W * 1500) + (1500 + (400 * 1 + 1000) + 7 + 5 + 2 + 2 + 2) ≤ W * 1500 + 3000 :=
    Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) (W * 1500)
  exact dNeg.mono (polyCost_mono
    (by rw [hAssoc (W * 1500) 1500 (400 * 1 + 1000) 7 5 2 2]; exact hArith) Γ Δ)

/-- Truth-table step `(w ↔ bvLeStep u v prev), (u ↔ ⊥), (v ↔ ⊤) ⊢ w`. -/
private theorem le_bitTop_base_valid :
    boolSeqValidAll (k := 4)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 1) .bot, BoolForm.iff (.var 2) .top]
      [.var 0] = true := by
  decide

/-- Truth-table step `(w ↔ bvLeStep u v prev), (u ↔ ⊥), prev ⊢ w`. -/
private theorem le_tailBot_step_valid :
    boolSeqValidAll (k := 4)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 1) .bot, .var 3]
      [.var 0] = true := by
  decide

/-- Truth-table step `(w ↔ bvLeStep u v prev), (v ↔ ⊤), prev ⊢ w`. -/
private theorem le_onesWord_top_valid :
    boolSeqValidAll (k := 4)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 2) .top, .var 3]
      [.var 0] = true := by
  decide

/-- Base `d = 0` step for `g0StarB_le_of_bitTop_and_tailBot`, establishing `ch.wire (t1 + 1)`. -/
private def g0StarB_le_bitTop_base {W₁ W₂ N PStep : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (hu : BitVecAtom u) (hv : BitVecAtom v)
    {Γ Δ : List QForm} (ch : LeChain Γ u v N PStep)
    (t1 : Nat) (ht1 : t1 < N)
    (hTop : qIff (bitAt v t1) .top ∈ Γ) (hBot0 : qIff (bitAt u t1) .bot ∈ Γ) :
    GStarBounded 0 Γ (ch.wire (t1 + 1) :: Δ) (polyCost ((0 + 1) * (PStep + 1500)) Γ Δ) :=
  ((ch.cutStep hu hv t1 ht1 (fun _ h => h)
    ((g0StarBRuleR (k := 4) ![ch.wire (t1 + 1), bitAt u t1, bitAt v t1, ch.wire t1]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (t1 + 1) (Nat.succ_le_of_lt ht1)).1
        · exact isQFree_bitAt hu t1
        · exact isQFree_bitAt hv t1
        · exact (ch.wire_atom t1 (Nat.le_of_lt ht1)).1)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 1) .bot, BoolForm.iff (.var 2) .top]
      (.var 0)
      (qIff (ch.wire (t1 + 1)) (bvLeStepForm (bitAt u t1) (bitAt v t1) (ch.wire t1)) :: Γ) Δ
      le_bitTop_base_valid
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hBot0
        · exact List.mem_cons_of_mem _ hTop)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (t1 + 1) (Nat.succ_le_of_lt ht1)).2
        · exact Nat.le_of_eq (qSize_bitAt hu t1)
        · exact Nat.le_of_eq (qSize_bitAt hv t1)
        · exact Nat.le_of_eq (ch.wire_atom t1 (Nat.le_of_lt ht1)).2)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
       Nat.le_of_ble_eq_true rfl⟩).castRPoly rfl)).dropRPoly (R := ch.wire (t1 + 1)) (Rsz := 1)
    (Nat.le_of_eq (ch.wire_atom (t1 + 1) (Nat.succ_le_of_lt ht1)).2)).mono
    (polyCost_mono (by
      rw [Nat.zero_add, Nat.one_mul]
      have hAssoc : (PStep + (400 * 1 + 1000) + 35) + 1 + 2 =
          PStep + ((400 * 1 + 1000) + 35 + 1 + 2) := by ac_rfl
      rw [hAssoc]
      exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) PStep) Γ Δ)

/-- Inductive `d → d + 1` step for `g0StarB_le_of_bitTop_and_tailBot`. -/
private def g0StarB_le_tailBot_step {W₁ W₂ N PStep : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (hu : BitVecAtom u) (hv : BitVecAtom v)
    {Γ Δ : List QForm} (ch : LeChain Γ u v N PStep)
    (t1 d : Nat) (hk : t1 + 1 + d < N) (hBot : qIff (bitAt u (t1 + 1 + d)) .bot ∈ Γ)
    (dPrev : GStarBounded 0 Γ (ch.wire (t1 + 1 + d) :: ch.wire (t1 + 1 + (d + 1)) :: Δ)
      (polyCost ((d + 1) * (PStep + 1500)) Γ (ch.wire (t1 + 1 + (d + 1)) :: Δ))) :
    GStarBounded 0 Γ (ch.wire (t1 + 1 + (d + 1)) :: Δ)
      (polyCost ((d + 2) * (PStep + 1500)) Γ Δ) := by
  let k := t1 + 1 + d
  have hkEq : k + 1 = t1 + 1 + (d + 1) := by omega
  let dStep : GStarBounded 0 (ch.wire k :: Γ) (ch.wire (k + 1) :: Δ)
      (polyCost (PStep + (400 * 1 + 1000) + 35) (ch.wire k :: Γ) (ch.wire (k + 1) :: Δ)) :=
    ch.cutStep hu hv k hk (fun _ h => List.mem_cons_of_mem _ h)
      ((g0StarBRuleR (k := 4) ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k]
        (fun r => by
          fin_cases r
          · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
          · exact isQFree_bitAt hu k
          · exact isQFree_bitAt hv k
          · exact (ch.wire_atom k (Nat.le_of_lt hk)).1)
        [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
         BoolForm.iff (.var 1) .bot, .var 3]
        (.var 0)
        (qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k)) ::
          ch.wire k :: Γ) Δ
        le_tailBot_step_valid
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hBot)
          · exact List.mem_cons_of_mem _ List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
          · exact Nat.le_of_eq (qSize_bitAt hu k)
          · exact Nat.le_of_eq (qSize_bitAt hv k)
          · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
         Nat.le_of_ble_eq_true rfl⟩).castRPoly rfl)
  let dStep' : GStarBounded 0 (ch.wire k :: Γ) (ch.wire (t1 + 1 + (d + 1)) :: Δ)
      (polyCost (PStep + (400 * 1 + 1000) + 35) (ch.wire k :: Γ)
        (ch.wire (t1 + 1 + (d + 1)) :: Δ)) :=
    dStep.castRPoly (congrArg (· :: Δ) (congrArg ch.wire hkEq))
  let dCut := (g0StarBCutPolyGen (Q := ch.wire k) 1
    (ch.wire_atom k (Nat.le_of_lt hk)).1
    (Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2)
    dPrev dStep').dropRPoly (R := ch.wire (t1 + 1 + (d + 1))) (Rsz := 1)
    (Nat.le_of_eq (ch.wire_atom (t1 + 1 + (d + 1)) (by omega)).2)
  refine dCut.mono (polyCost_mono ?_ Γ Δ)
  have hSplit : (d + 2) * (PStep + 1500) = (d + 1) * (PStep + 1500) + (PStep + 1500) := by
    rw [Nat.add_mul (d + 1) 1, Nat.one_mul]
  rw [hSplit]
  have hAssoc : (((d + 1) * (PStep + 1500) + (PStep + (400 * 1 + 1000) + 35) + 1 + 5) + 1 + 2) =
      (d + 1) * (PStep + 1500) + (PStep + ((400 * 1 + 1000) + 35 + 1 + 5 + 1 + 2)) := by ac_rfl
  rw [hAssoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) PStep) _

/-- Linear loop propagating `ch.wire (t1 + 1)` across `d` high zero-bits of `u`. -/
private def g0StarB_le_tailBot_loop {W₁ W₂ N PStep : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (hu : BitVecAtom u) (hv : BitVecAtom v)
    {Γ : List QForm} (ch : LeChain Γ u v N PStep)
    (t1 : Nat) (ht1 : t1 < N) (hTop : qIff (bitAt v t1) .top ∈ Γ)
    (hBot : ∀ k, t1 ≤ k → k < N → qIff (bitAt u k) .bot ∈ Γ) :
    ∀ (d : Nat), t1 + 1 + d ≤ N → ∀ {Δ : List QForm},
      GStarBounded 0 Γ (ch.wire (t1 + 1 + d) :: Δ) (polyCost ((d + 1) * (PStep + 1500)) Γ Δ)
  | 0, _, Δ => g0StarB_le_bitTop_base hu hv ch t1 ht1 hTop (hBot t1 (Nat.le_refl t1) ht1) (Δ := Δ)
  | d + 1, hd, _ =>
      g0StarB_le_tailBot_step hu hv ch t1 d (by omega) (hBot (t1 + 1 + d) (by omega) (by omega))
        (g0StarB_le_tailBot_loop hu hv ch t1 ht1 hTop hBot d (by omega))

/-- Unconditional `G_0^*` dominance `u ≤ v`: if `v` has bit `t1 < N` equal to `⊤` and `u` has all
bits `k ∈ [t1, N)` equal to `⊥`, then `ch.wire N` holds regardless of bits `< t1`. -/
def g0StarB_le_of_bitTop_and_tailBot {W₁ W₂ N PStep : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (hu : BitVecAtom u) (hv : BitVecAtom v)
    {Γ Δ : List QForm} (ch : LeChain Γ u v N PStep)
    (t1 : Nat) (ht1 : t1 < N) (hTop : qIff (bitAt v t1) .top ∈ Γ)
    (hBot : ∀ k, t1 ≤ k → k < N → qIff (bitAt u k) .bot ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ) (polyCost ((N + 1) * (PStep + 1500)) Γ Δ) := by
  let d := N - (t1 + 1)
  have hdEq : t1 + 1 + d = N := by omega
  have hdLe : d + 1 ≤ N + 1 := by omega
  exact ((g0StarB_le_tailBot_loop hu hv ch t1 ht1 hTop hBot d (by omega) (Δ := Δ)).castHeadR
    (congrArg ch.wire hdEq)).mono
    (polyCost_mono (Nat.mul_le_mul_right (PStep + 1500) hdLe) Γ Δ)

/-- `G_0^*` dominance `u ≤ 2^L - 1`: if `v` has bits `< L` equal to `⊤` and `u` has bits `[L, N)`
equal to `⊥`, then `ch.wire N` holds. -/
def g0StarB_le_onesWord {W₁ W₂ N PStep : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (hu : BitVecAtom u) (hv : BitVecAtom v)
    {Γ Δ : List QForm} (ch : LeChain Γ u v N PStep) (L : Nat)
    (hTop : ∀ k < L, k < N → qIff (bitAt v k) .top ∈ Γ)
    (hBot : ∀ k, L ≤ k → k < N → qIff (bitAt u k) .bot ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1500) + PStep + 1500) Γ Δ) := by
  let F : Nat → QForm := fun k => ch.wire (Nat.min k N)
  have hQF : ∀ k, IsQFree (F k) = true := fun k => (ch.wire_atom _ (Nat.min_le_right k N)).1
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 1 := fun k _ =>
    Nat.le_of_eq (ch.wire_atom _ (Nat.min_le_right k N)).2
  have hBaseBd : PStep + (400 * 1 + 1000) + 12 ≤ PStep + 1450 := by
    rw [Nat.add_assoc PStep]
    exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) PStep
  have hStepBd : PStep + (400 * 1 + 1000) + 35 ≤ PStep + 1450 := by
    rw [Nat.add_assoc PStep]
    exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) PStep
  have hCoeffBd : (PStep + 1450) + 3 * 1 + 10 ≤ PStep + 1500 := by
    rw [Nat.add_assoc PStep, Nat.add_assoc PStep]
    exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) PStep
  refine (g0StarB_chainLoop F hQF (PStep + 1450) 1 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = ch.wire 0 := by simp only [F, Nat.zero_min]
      (ch.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 1) ![ch.wire 0]
          (fun r => by fin_cases r; exact (ch.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 0) .top] (.var 0) (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2)
          (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
           Nat.le_of_ble_eq_true rfl⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono (polyCost_mono hBaseBd _ _))
    (fun m hm Δ' =>
      have hFm : F m = ch.wire m := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = ch.wire (m + 1) := by simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      if hmL : m < L then
        (ch.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
          ((g0StarBRuleR (k := 4) ![ch.wire (m + 1), bitAt u m, bitAt v m, ch.wire m]
            (fun r => by
              fin_cases r
              · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
              · exact isQFree_bitAt hu m
              · exact isQFree_bitAt hv m
              · exact (ch.wire_atom m (Nat.le_of_lt hm)).1)
            [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
             BoolForm.iff (.var 2) .top, .var 3]
            (.var 0)
            (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (ch.wire m)) ::
              (accumList F (m + 1) ++ Γ)) Δ'
            le_onesWord_top_valid
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hTop m hmL hm))
              · exact List.mem_cons_of_mem _
                  (List.mem_append_left _ (hFm ▸ mem_accumList_of_lt F (Nat.lt_succ_self m))))
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
              · exact Nat.le_of_eq (qSize_bitAt hu m)
              · exact Nat.le_of_eq (qSize_bitAt hv m)
              · exact Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2)
            (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
             Nat.le_of_ble_eq_true rfl⟩).castRPoly
            (by apply congrArg (· :: Δ'); rw [hFm1]; rfl))).mono (polyCost_mono hStepBd _ _)
      else
        (ch.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
          ((g0StarBRuleR (k := 4) ![ch.wire (m + 1), bitAt u m, bitAt v m, ch.wire m]
            (fun r => by
              fin_cases r
              · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
              · exact isQFree_bitAt hu m
              · exact isQFree_bitAt hv m
              · exact (ch.wire_atom m (Nat.le_of_lt hm)).1)
            [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
             BoolForm.iff (.var 1) .bot, .var 3]
            (.var 0)
            (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (ch.wire m)) ::
              (accumList F (m + 1) ++ Γ)) Δ'
            le_tailBot_step_valid
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hBot m (by omega) hm))
              · exact List.mem_cons_of_mem _
                  (List.mem_append_left _ (hFm ▸ mem_accumList_of_lt F (Nat.lt_succ_self m))))
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
              · exact Nat.le_of_eq (qSize_bitAt hu m)
              · exact Nat.le_of_eq (qSize_bitAt hv m)
              · exact Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2)
            (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
             Nat.le_of_ble_eq_true rfl⟩).castRPoly
            (by apply congrArg (· :: Δ'); rw [hFm1]; rfl))).mono (polyCost_mono hStepBd _ _))).castR
    (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le N (PStep + 1450) 1 PStep 1500 hCoeffBd) Γ Δ)

/-- Contiguous zero-window `¬y_k ∧ ¬y_{k+1} ∧ ... ∧ ¬y_{k+r-1}` used as the pure `G_0^*` invariant
for arbitrary right-shift monotonicity `y / 2^s ≤ y`. -/
def windowZero {Wy : Nat} (y : BitVecQ Wy) (k : Nat) : Nat → QForm
  | 0 => .top
  | r + 1 => .and (windowZero y k r) (.neg (bitAt y (k + r)))

/-- `windowZero y k r` is quantifier-free for atomic `y`. -/
theorem isQFree_windowZero {Wy : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y) (k : Nat) :
    ∀ r : Nat, IsQFree (windowZero y k r) = true
  | 0 => rfl
  | r + 1 => by
      have ha := isQFree_windowZero hy k r
      have hb := isQFree_bitAt hy (k + r)
      simp only [windowZero, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb ⊢
      exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩

/-- Exact `qSize` of `windowZero y k r` for atomic `y`. -/
theorem qSize_windowZero {Wy : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y) (k : Nat) :
    ∀ r : Nat, qSize (windowZero y k r) = 3 * r + 1
  | 0 => rfl
  | r + 1 => by
      simp only [windowZero, qSize, qSize_windowZero hy k r, qSize_bitAt hy (k + r)]
      omega

/-- Truth-table step `((¬a ∧ W₁) → W₀) ⊢ ((¬a ∧ (W₁ ∧ ¬b)) → (W₀ ∧ ¬b))`. -/
private theorem windowZero_shift_step_valid :
    boolSeqValidAll (k := 4)
      [.imp (.and (.neg (.var 0)) (.var 1)) (.var 2)]
      [.imp (.and (.neg (.var 0)) (.and (.var 1) (.neg (.var 3))))
        (.and (.var 2) (.neg (.var 3)))] = true := by
  decide

/-- Pure `Nat` step-budget helper for `g0StarB_windowZero_shift` and `g0StarB_windowZero_high`. -/
private theorem windowZero_step_arith (r : Nat) :
    ((r + 1) * (3000 * (r + 1)) + (400 * (3 * r + 4) + 1000) + (6 * r + 10) + 5) +
      (6 * r + 16) + 2 ≤ (r + 2) * (3000 * (r + 2)) := by
  have h1 : (r + 1) * (3000 * (r + 1)) ≤ (r + 1) * (3000 * (r + 2)) :=
    Nat.mul_le_mul_left (r + 1) (Nat.mul_le_mul_left 3000 (Nat.le_succ (r + 1)))
  have h2a : 400 * (3 * r + 4) ≤ 1200 * (r + 2) := by
    have hle : 3 * r + 4 ≤ 3 * (r + 2) := by omega
    have hm := Nat.mul_le_mul_left 400 hle
    rw [← Nat.mul_assoc 400 3 (r + 2)] at hm
    exact hm
  have h2b : 1000 ≤ 500 * (r + 2) :=
    Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1000 ≤ 500 * 2)
      (Nat.mul_le_mul_left 500 (by omega : 2 ≤ r + 2))
  have h2c : (6 * r + 10) + 5 + (6 * r + 16) + 2 ≤ 20 * (r + 2) := by omega
  have h2 : ((400 * (3 * r + 4) + 1000) + (6 * r + 10) + 5) + (6 * r + 16) + 2 ≤
      3000 * (r + 2) := by
    have hEq : ((400 * (3 * r + 4) + 1000) + (6 * r + 10) + 5) + (6 * r + 16) + 2 =
        400 * (3 * r + 4) + 1000 + ((6 * r + 10) + 5 + (6 * r + 16) + 2) := by ac_rfl
    rw [hEq]
    have hs := Nat.add_le_add (Nat.add_le_add h2a h2b) h2c
    rw [← Nat.add_mul, ← Nat.add_mul] at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_right (r + 2) (Nat.le_of_ble_eq_true rfl))
  have hSplit : (r + 2) * (3000 * (r + 2)) = (r + 1) * (3000 * (r + 2)) + 3000 * (r + 2) := by
    rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
  rw [hSplit]
  have hAssoc : ((r + 1) * (3000 * (r + 1)) + (400 * (3 * r + 4) + 1000) + (6 * r + 10) + 5) +
      (6 * r + 16) + 2 =
      (r + 1) * (3000 * (r + 1)) +
      (((400 * (3 * r + 4) + 1000) + (6 * r + 10) + 5) + (6 * r + 16) + 2) := by ac_rfl
  rw [hAssoc]
  exact Nat.add_le_add h1 h2

/-- Base `r = 0` step for `g0StarB_windowZero_shift`. -/
private def g0StarB_windowZero_shift_zero {Wy : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y)
    (k : Nat) (Γ Δ : List QForm) :
    GStarBounded 0 Γ
      (.imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) 0)) (windowZero y k 1) :: Δ)
      (polyCost ((0 + 1) * (3000 * (0 + 1))) Γ Δ) :=
  ((g0StarBRule (k := 1) ![bitAt y k] (fun r => by fin_cases r; exact isQFree_bitAt hy k)
    [] (.imp (.and (.neg (.var 0)) .top) (.and .top (.neg (.var 0)))) Γ Δ (by decide)
    (fun _ h => nomatch h) 1 (Nat.le_refl 1)
    (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hy k))
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨(fun _ h => nomatch h), Nat.le_of_ble_eq_true rfl⟩).castHeadR
    (by simp only [BoolForm.inst, windowZero, Nat.add_zero]; rfl)).mono
    (polyCost_mono (Nat.le_of_ble_eq_true rfl) Γ Δ)

/-- Inductive `r → r + 1` step for `g0StarB_windowZero_shift`. -/
private def g0StarB_windowZero_shift_step {Wy : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y)
    (k r : Nat) {Γ Δ : List QForm}
    (dPrev : GStarBounded 0 Γ
      (.imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) r)) (windowZero y k (r + 1)) ::
        .imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) (r + 1))) (windowZero y k (r + 2)) :: Δ)
      (polyCost ((r + 1) * (3000 * (r + 1))) Γ
        (.imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) (r + 1)))
          (windowZero y k (r + 2)) :: Δ))) :
    GStarBounded 0 Γ
      (.imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) (r + 1))) (windowZero y k (r + 2)) :: Δ)
      (polyCost ((r + 2) * (3000 * (r + 2))) Γ Δ) := by
  let I0 := QForm.imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) r)) (windowZero y k (r + 1))
  let I1 := QForm.imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) (r + 1))) (windowZero y k (r + 2))
  have hI0QF : IsQFree I0 = true := by
    have ha := isQFree_bitAt hy k
    have hb := isQFree_windowZero hy (k + 1) r
    have hc := isQFree_windowZero hy k (r + 1)
    simp only [I0, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb hc ⊢
    exact ⟨⟨⟨ha.1, hb.1⟩, hc.1⟩, ⟨ha.2, hb.2⟩, hc.2⟩
  have hI0Sz : qSize I0 ≤ 6 * r + 10 := by
    dsimp only [I0]; simp only [qSize, qSize_bitAt hy k, qSize_windowZero hy]; omega
  have hI1Sz : qSize I1 ≤ 6 * r + 16 := by
    dsimp only [I1]; simp only [qSize, qSize_bitAt hy k, qSize_windowZero hy]; omega
  have hkIdx : k + 1 + r = k + (r + 1) := by omega
  have hGoalEq : (BoolForm.imp (.and (.neg (.var 0)) (.and (.var 1) (.neg (.var 3))))
        (.and (.var 2) (.neg (.var 3)))).inst
        ![bitAt y k, windowZero y (k + 1) r, windowZero y k (r + 1), bitAt y (k + (r + 1))] = I1 := by
    simp only [BoolForm.inst, I1, windowZero, hkIdx]; rfl
  let dStep : GStarBounded 0 (I0 :: Γ) (I1 :: Δ)
      (polyCost (400 * (3 * r + 4) + 1000) (I0 :: Γ) (I1 :: Δ)) :=
    ((g0StarBRule (k := 4)
      ![bitAt y k, windowZero y (k + 1) r, windowZero y k (r + 1), bitAt y (k + (r + 1))]
      (fun j => by
        fin_cases j
        · exact isQFree_bitAt hy k
        · exact isQFree_windowZero hy (k + 1) r
        · exact isQFree_windowZero hy k (r + 1)
        · exact isQFree_bitAt hy (k + (r + 1)))
      [.imp (.and (.neg (.var 0)) (.var 1)) (.var 2)]
      (.imp (.and (.neg (.var 0)) (.and (.var 1) (.neg (.var 3))))
        (.and (.var 2) (.neg (.var 3))))
      (I0 :: Γ) Δ windowZero_shift_step_valid
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      (3 * r + 4) (by omega)
      (fun j => by
        fin_cases j
        · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy k)) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (qSize_windowZero hy (k + 1) r)) (by omega)
        · exact Nat.le_of_eq (qSize_windowZero hy k (r + 1))
        · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy (k + (r + 1)))) (by omega))
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
       Nat.le_of_ble_eq_true rfl⟩).castHeadR hGoalEq).mono (polyCost_mono_consR _ (I0 :: Γ) Δ I1)
  let dCut := (g0StarBCutPolyGen (Q := I0) (6 * r + 10) hI0QF hI0Sz dPrev dStep).dropRPoly
    (R := I1) (Rsz := 6 * r + 16) hI1Sz
  exact dCut.mono (polyCost_mono (windowZero_step_arith r) Γ Δ)

/-- Prepending `¬y_k` to `windowZero y (k + 1) r` yields `windowZero y k (r + 1)` in `G_0^*`. -/
def g0StarB_windowZero_shift {Wy : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y) (k : Nat) :
    ∀ (r : Nat) {Γ Δ : List QForm},
      GStarBounded 0 Γ
        (.imp (.and (.neg (bitAt y k)) (windowZero y (k + 1) r)) (windowZero y k (r + 1)) :: Δ)
        (polyCost ((r + 1) * (3000 * (r + 1))) Γ Δ)
  | 0, Γ, Δ => g0StarB_windowZero_shift_zero hy k Γ Δ
  | r + 1, _, _ => g0StarB_windowZero_shift_step hy k r (g0StarB_windowZero_shift hy k r)

/-- Inductive `r → r + 1` step for `g0StarB_windowZero_high`. -/
private def g0StarB_windowZero_high_step {Wy N : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y)
    (hWy : Wy ≤ N) (r : Nat) {Γ Δ : List QForm}
    (dPrev : GStarBounded 0 Γ (windowZero y N r :: windowZero y N (r + 1) :: Δ)
      (polyCost ((r + 1) * (3000 * (r + 1))) Γ (windowZero y N (r + 1) :: Δ))) :
    GStarBounded 0 Γ (windowZero y N (r + 1) :: Δ)
      (polyCost ((r + 2) * (3000 * (r + 2))) Γ Δ) := by
  have hBitBot : bitAt y (N + r) = .bot := by
    simp only [bitAt, show ¬(N + r < Wy) by omega, ↓reduceDIte]
  have hGoalEq : (BoolForm.and (.var 0) (.neg .bot)).inst ![windowZero y N r] =
      windowZero y N (r + 1) := by
    simp only [BoolForm.inst, windowZero, hBitBot]; rfl
  let dStep : GStarBounded 0 (windowZero y N r :: Γ) (windowZero y N (r + 1) :: Δ)
      (polyCost (400 * (3 * r + 1) + 1000) (windowZero y N r :: Γ) (windowZero y N (r + 1) :: Δ)) :=
    ((g0StarBRule (k := 1) ![windowZero y N r]
      (fun j => by fin_cases j; exact isQFree_windowZero hy N r)
      [.var 0] (.and (.var 0) (.neg .bot)) (windowZero y N r :: Γ) Δ (by decide)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      (3 * r + 1) (by omega)
      (fun j => by fin_cases j; exact Nat.le_of_eq (qSize_windowZero hy N r))
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
       Nat.le_of_ble_eq_true rfl⟩).castHeadR hGoalEq).mono
      (polyCost_mono_consR _ (windowZero y N r :: Γ) Δ (windowZero y N (r + 1)))
  let dCut := (g0StarBCutPolyGen (Q := windowZero y N r) (3 * r + 1)
    (isQFree_windowZero hy N r) (Nat.le_of_eq (qSize_windowZero hy N r)) dPrev dStep).dropRPoly
    (R := windowZero y N (r + 1)) (Rsz := 3 * r + 4)
    (Nat.le_of_eq (qSize_windowZero hy N (r + 1)))
  have hLeShift : ((r + 1) * (3000 * (r + 1)) + (400 * (3 * r + 1) + 1000) + (3 * r + 1) + 5) +
      (3 * r + 4) + 2 ≤
      ((r + 1) * (3000 * (r + 1)) + (400 * (3 * r + 4) + 1000) + (6 * r + 10) + 5) +
      (6 * r + 16) + 2 :=
    Nat.add_le_add_right
      (Nat.add_le_add
        (Nat.add_le_add_right
          (Nat.add_le_add
            (Nat.add_le_add_left
              (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (by omega)) 1000) _)
            (by omega)) 5)
        (by omega)) 2
  exact dCut.mono (polyCost_mono (Nat.le_trans hLeShift (windowZero_step_arith r)) Γ Δ)

/-- Above width `Wy ≤ N`, `windowZero y N r` holds unconditionally in `G_0^*`. -/
def g0StarB_windowZero_high {Wy N : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y) (hWy : Wy ≤ N) :
    ∀ (r : Nat) {Γ Δ : List QForm},
      GStarBounded 0 Γ (windowZero y N r :: Δ) (polyCost ((r + 1) * (3000 * (r + 1))) Γ Δ)
  | 0, Γ, Δ =>
      ((g0StarBRule (k := 0) Fin.elim0 (fun j => Fin.elim0 j) [] .top Γ Δ (by decide)
        (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun j => Fin.elim0 j)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        ⟨(fun _ h => nomatch h), Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
        (polyCost_mono (Nat.le_of_ble_eq_true rfl) Γ Δ)
  | r + 1, _, _ => g0StarB_windowZero_high_step hy hWy r (g0StarB_windowZero_high hy hWy r)

/-- Core 6-variable Boolean tautology for `g0StarB_shr_le_self`. -/
private theorem shr_le_self_core_valid :
    boolSeqValidAll (k := 6)
      [BoolForm.iff (.var 0) (.var 2),
       .imp (.and (.neg (.var 1)) (.var 3)) (.var 4),
       .imp (.var 4) (.var 5)]
      [.imp (.and (.var 3) (.neg (.var 2))) (bvLeStepBF (.var 0) (.var 1) (.var 5))] = true := by
  decide

/-- Biconditional substitution step `(W → step), (w ↔ step) ⊢ (W → w)` for `g0StarB_shr_le_self`. -/
private theorem shr_le_self_fin_valid :
    boolSeqValidAll (k := 3)
      [.imp (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 1)]
      [.imp (.var 0) (.var 2)] = true := by
  decide

/-- Abstract reassociation helper avoiding numeral WHNF in `ac_rfl`. -/
private theorem add_reassoc_shr_step (a b c d e f g h : Nat) :
    a + (b + ((c + d) + (e + d) + f + 5) + g) + h + 5 =
      b + (a + (c + e + (d + d + g + 5 + 5 + (f + h)))) := by
  omega

/-- Abstract reassociation helper for `shr_le_self_end_arith`. -/
private theorem add_reassoc_shr_end (a b c d k0 e f : Nat) :
    ((((a + b) + (c + (d + k0) + e + 5) + f + 5) + 1 + 2)) =
      a + (b + c + (d + (k0 + (e + 5 + f + 5 + 1 + 2)))) := by
  omega

/-- Pure `Nat` base-budget helper for `g0StarB_shr_le_self`. -/
private theorem shr_le_self_base_arith (PStep s' : Nat) :
    PStep + (400 * (3 * s' + 4) + 1000) + 12 ≤ PStep + 6000 * (s' + 2) * (s' + 2) := by
  rw [Nat.add_assoc PStep]
  refine Nat.add_le_add_left ?_ PStep
  have h1 : 400 * (3 * s' + 4) ≤ 1200 * (s' + 2) := by
    have hm := Nat.mul_le_mul_left 400 (by omega : 3 * s' + 4 ≤ 3 * (s' + 2))
    rw [← Nat.mul_assoc 400 3] at hm; exact hm
  have h2 : 1000 + 12 ≤ 600 * (s' + 2) :=
    Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1000 + 12 ≤ 600 * 2)
      (Nat.mul_le_mul_left 600 (by omega))
  have hs := Nat.add_le_add h1 h2
  rw [Nat.add_assoc (400 * _)]
  rw [← Nat.add_mul] at hs
  have h3 : (1200 + 600) * (s' + 2) ≤ 6000 * (s' + 2) :=
    Nat.mul_le_mul_right (s' + 2) (Nat.le_of_ble_eq_true rfl)
  have h4 : 6000 * (s' + 2) * 1 ≤ 6000 * (s' + 2) * (s' + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_one] at h4
  exact Nat.le_trans hs (Nat.le_trans h3 h4)

/-- Pure `Nat` step-budget helper for `g0StarB_shr_le_self`. -/
private theorem shr_le_self_step_arith (PStep s' : Nat) :
    (s' + 1) * (3000 * (s' + 1)) +
      (PStep + ((400 * (3 * s' + 4) + 1000) + (400 * (3 * s' + 11) + 1000) +
        (3 * s' + 20) + 5) + 35) + (6 * s' + 10) + 5 ≤
    PStep + 6000 * (s' + 2) * (s' + 2) := by
  rw [add_reassoc_shr_step ((s' + 1) * (3000 * (s' + 1))) PStep
    (400 * (3 * s' + 4)) 1000 (400 * (3 * s' + 11)) (3 * s' + 20) 35 (6 * s' + 10)]
  refine Nat.add_le_add_left ?_ PStep
  have hSq : (s' + 1) * (3000 * (s' + 1)) ≤ 3000 * (s' + 2) * (s' + 2) := by
    have hm := Nat.mul_le_mul (Nat.le_succ (s' + 1))
      (Nat.mul_le_mul_left 3000 (Nat.le_succ (s' + 1)))
    rw [← Nat.mul_assoc (s' + 2) 3000, Nat.mul_comm (s' + 2) 3000] at hm
    exact hm
  have ha : 400 * (3 * s' + 4) ≤ 1200 * (s' + 2) := by
    have hm := Nat.mul_le_mul_left 400 (by omega : 3 * s' + 4 ≤ 3 * (s' + 2))
    rw [← Nat.mul_assoc 400 3] at hm; exact hm
  have hb : 400 * (3 * s' + 11) ≤ 2400 * (s' + 2) := by
    have hm := Nat.mul_le_mul_left 400 (by omega : 3 * s' + 11 ≤ 6 * (s' + 2))
    rw [← Nat.mul_assoc 400 6] at hm; exact hm
  have hc1 : 1000 + 1000 + 35 + 5 + 5 ≤ 1100 * (s' + 2) :=
    Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1000 + 1000 + 35 + 5 + 5 ≤ 1100 * 2)
      (Nat.mul_le_mul_left 1100 (by omega))
  have hc2 : (3 * s' + 20) + (6 * s' + 10) ≤ 20 * (s' + 2) := by omega
  have hLin : 400 * (3 * s' + 4) + 400 * (3 * s' + 11) +
      (1000 + 1000 + 35 + 5 + 5 + ((3 * s' + 20) + (6 * s' + 10))) ≤
      3000 * (s' + 2) * (s' + 2) := by
    have hs := Nat.add_le_add (Nat.add_le_add ha hb) (Nat.add_le_add hc1 hc2)
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hs
    have h6000 : (1200 + 2400 + (1100 + 20)) * (s' + 2) ≤ 3000 * 2 * (s' + 2) :=
      Nat.mul_le_mul_right (s' + 2) (Nat.le_of_ble_eq_true rfl)
    have hMul : 3000 * 2 * (s' + 2) ≤ 3000 * (s' + 2) * (s' + 2) :=
      Nat.mul_le_mul_right (s' + 2) (Nat.mul_le_mul_left 3000 (by omega))
    exact Nat.le_trans hs (Nat.le_trans h6000 hMul)
  have hSum := Nat.add_le_add hSq hLin
  rw [Nat.mul_assoc 3000, ← Nat.add_mul] at hSum
  rw [Nat.mul_assoc 6000]
  exact Nat.le_trans hSum (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))

/-- Coefficient helper `(PStep + 6000 * (s'+2)^2) + 3 * (3*s'+6) + 10 ≤ PStep + 7000 * (s'+2)^2`. -/
private theorem shr_le_self_coeff_arith (PStep s' : Nat) :
    (PStep + 6000 * (s' + 2) * (s' + 2)) + 3 * (3 * s' + 6) + 10 ≤
      PStep + 7000 * (s' + 2) * (s' + 2) := by
  rw [Nat.add_assoc PStep, Nat.add_assoc PStep]
  refine Nat.add_le_add_left ?_ PStep
  have h1 : 3 * (3 * s' + 6) + 10 ≤ 1000 * ((s' + 2) * (s' + 2)) := by
    rw [← Nat.mul_assoc 1000 (s' + 2) (s' + 2)]
    have ha : 3 * (3 * s' + 6) + 10 ≤ 20 * (s' + 2) := by omega
    have hb : 20 * (s' + 2) ≤ 1000 * (s' + 2) :=
      Nat.mul_le_mul_right (s' + 2) (by decide)
    have hc : 1000 * (s' + 2) * 1 ≤ 1000 * (s' + 2) * (s' + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at hc
    exact Nat.le_trans ha (Nat.le_trans hb hc)
  have hs' : 6000 * ((s' + 2) * (s' + 2)) + (3 * (3 * s' + 6) + 10) ≤
      (6000 + 1000) * ((s' + 2) * (s' + 2)) := by
    have h0 := Nat.add_le_add_left h1 (6000 * ((s' + 2) * (s' + 2)))
    rw [← Nat.add_mul] at h0
    exact h0
  have hL : 6000 * (s' + 2) * (s' + 2) = 6000 * ((s' + 2) * (s' + 2)) :=
    Nat.mul_assoc 6000 (s' + 2) (s' + 2)
  have hR : 7000 * (s' + 2) * (s' + 2) = 7000 * ((s' + 2) * (s' + 2)) :=
    Nat.mul_assoc 7000 (s' + 2) (s' + 2)
  rw [hL, hR]
  exact Nat.le_trans hs' (Nat.mul_le_mul_right _ (by decide))

/-- Pure `Nat` final-budget helper for `g0StarB_shr_le_self`. -/
private theorem shr_le_self_end_arith (N PStep s' : Nat) :
    ((((N + 1) * (PStep + 7000 * (s' + 2) * (s' + 2)) +
      (PStep + 7000 * (s' + 2) * (s' + 2))) +
      ((s' + 2) * (3000 * (s' + 2)) + (400 * (3 * s' + 4) + 1000) +
        (3 * s' + 4) + 5) + (3 * s' + 6) + 5) + 1 + 2) ≤
    (N + 2) * (PStep + 12000 * (s' + 3) * (s' + 3)) := by
  rw [add_reassoc_shr_end
    ((N + 1) * (PStep + 7000 * (s' + 2) * (s' + 2)))
    (PStep + 7000 * (s' + 2) * (s' + 2))
    ((s' + 2) * (3000 * (s' + 2)))
    (400 * (3 * s' + 4)) 1000 (3 * s' + 4) (3 * s' + 6)]
  have h7le12 : PStep + 7000 * (s' + 2) * (s' + 2) ≤ PStep + 12000 * (s' + 3) * (s' + 3) :=
    Nat.add_le_add_left
      (Nat.mul_le_mul
        (Nat.mul_le_mul (by decide) (by omega))
        (by omega)) PStep
  have hLoop := Nat.mul_le_mul_left (N + 1) h7le12
  have hTail : (PStep + 7000 * (s' + 2) * (s' + 2)) + (s' + 2) * (3000 * (s' + 2)) +
      (400 * (3 * s' + 4) + (1000 + ((3 * s' + 4) + 5 + (3 * s' + 6) + 5 + 1 + 2))) ≤
      PStep + 12000 * (s' + 3) * (s' + 3) := by
    rw [Nat.add_assoc PStep, Nat.add_assoc PStep]
    refine Nat.add_le_add_left ?_ PStep
    have h7 : 7000 * (s' + 2) * (s' + 2) ≤ 7000 * ((s' + 3) * (s' + 3)) := by
      rw [← Nat.mul_assoc 7000 (s' + 3) (s' + 3)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 7000 (by omega)) (by omega)
    have h3 : (s' + 2) * (3000 * (s' + 2)) ≤ 3000 * ((s' + 3) * (s' + 3)) := by
      have hm := Nat.mul_le_mul (Nat.le_succ (s' + 2))
        (Nat.mul_le_mul_left 3000 (Nat.le_succ (s' + 2)))
      rw [← Nat.mul_assoc (s' + 3) 3000, Nat.mul_comm (s' + 3) 3000,
        Nat.mul_assoc 3000 (s' + 3) (s' + 3)] at hm
      exact hm
    have h4a : 400 * (3 * s' + 4) ≤ 1200 * (s' + 3) := by
      have hm := Nat.mul_le_mul_left 400 (by omega : 3 * s' + 4 ≤ 3 * (s' + 3))
      rw [← Nat.mul_assoc 400 3] at hm; exact hm
    have h4b : 1000 ≤ 400 * (s' + 3) :=
      Nat.le_trans (by decide : 1000 ≤ 400 * 3)
        (Nat.mul_le_mul_left 400 (by omega))
    have h4c : (3 * s' + 4) + 5 + (3 * s' + 6) + 5 + 1 + 2 ≤ 20 * (s' + 3) := by omega
    have hRest : 400 * (3 * s' + 4) +
        (1000 + ((3 * s' + 4) + 5 + (3 * s' + 6) + 5 + 1 + 2)) ≤
        2000 * ((s' + 3) * (s' + 3)) := by
      rw [← Nat.add_assoc (400 * _), ← Nat.mul_assoc 2000 (s' + 3) (s' + 3)]
      have hs := Nat.add_le_add (Nat.add_le_add h4a h4b) h4c
      rw [← Nat.add_mul, ← Nat.add_mul] at hs
      have h2k : (1200 + 400 + 20) * (s' + 3) ≤ 2000 * (s' + 3) :=
        Nat.mul_le_mul_right (s' + 3) (by decide)
      have hc : 2000 * (s' + 3) * 1 ≤ 2000 * (s' + 3) * (s' + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_one] at hc
      exact Nat.le_trans hs (Nat.le_trans h2k hc)
    have hAll := Nat.add_le_add (Nat.add_le_add h7 h3) hRest
    rw [← Nat.add_mul, ← Nat.add_mul] at hAll
    rw [Nat.mul_assoc 12000 (s' + 3) (s' + 3)]
    exact Nat.le_trans hAll (Nat.mul_le_mul_right _ (by decide))
  have hSplit : (N + 2) * (PStep + 12000 * (s' + 3) * (s' + 3)) =
      (N + 1) * (PStep + 12000 * (s' + 3) * (s' + 3)) +
        (PStep + 12000 * (s' + 3) * (s' + 3)) := by
    rw [Nat.add_mul (N + 1) 1, Nat.one_mul]
  rw [hSplit]
  exact Nat.add_le_add hLoop hTail

/-- Pure `G_0^*` right-shift monotonicity `(y / 2^s) ≤ y`: if `u_k ↔ y_{k + s}` for all `k < N` and
`Wy ≤ N`, then `ch.wire N` holds with zero existential cuts or auxiliary circuits. -/
def g0StarB_shr_le_self {Wu Wy N PStep : Nat} {u : BitVecQ Wu} {y : BitVecQ Wy}
    (hu : BitVecAtom u) (hy : BitVecAtom y) {Γ Δ : List QForm}
    (ch : LeChain Γ u y N PStep) (hWy : Wy ≤ N) (s : Nat)
    (hShr : ∀ k < N, qIff (bitAt u k) (bitAt y (k + s)) ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 2) * (PStep + 12000 * (s + 2) * (s + 2))) Γ Δ) := by
  cases s with
  | zero =>
      let d0 := g0StarB_leRefl hu hy ch
        (fun k hk => by simpa only [bvBitEq, Nat.add_zero] using hShr k hk) (Δ := Δ)
      refine d0.mono (polyCost_mono ?_ Γ Δ)
      have hSplit : (N + 2) * (PStep + 12000 * 2 * 2) =
          (N + 1) * (PStep + 12000 * 2 * 2) + (PStep + 12000 * 2 * 2) := by
        rw [Nat.add_mul (N + 1) 1, Nat.one_mul]
      have hLe : PStep + 1460 ≤ PStep + 12000 * 2 * 2 :=
        Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) PStep
      rw [hSplit, Nat.add_assoc ((N + 1) * (PStep + 1460))]
      exact Nat.add_le_add (Nat.mul_le_mul_left (N + 1) hLe) hLe
  | succ s' =>
      let F : Nat → QForm := fun k => .imp (windowZero y k (s' + 1)) (ch.wire (Nat.min k N))
      have hFQF : ∀ k, IsQFree (F k) = true := fun k => by
        have ha := isQFree_windowZero hy k (s' + 1)
        have hb := (ch.wire_atom _ (Nat.min_le_right k N)).1
        simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb ⊢
        exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩
      have hFSz : ∀ k ≤ N, qSize (F k) ≤ 3 * s' + 6 := fun k _ => by
        simp only [F, qSize, qSize_windowZero hy k (s' + 1),
          (ch.wire_atom _ (Nat.min_le_right k N)).2]
        omega
      let Pstep := PStep + 6000 * (s' + 2) * (s' + 2)
      let dLoop0 := g0StarB_chainLoop F hFQF Pstep (3 * s' + 6) N hFSz Γ (ch.wire N :: Δ)
        (fun Δ' =>
          have hF0 : F 0 = .imp (windowZero y 0 (s' + 1)) (ch.wire 0) := by
            simp only [F, Nat.zero_min]
          (ch.cutBase (fun _ h => h)
            ((g0StarBRuleR (k := 2) ![windowZero y 0 (s' + 1), ch.wire 0]
              (fun r => by
                fin_cases r
                · exact isQFree_windowZero hy 0 (s' + 1)
                · exact (ch.wire_atom 0 (Nat.zero_le _)).1)
              [BoolForm.iff (.var 1) .top] (.imp (.var 0) (.var 1))
              (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
              (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
              (3 * s' + 4) (by omega)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (qSize_windowZero hy 0 (s' + 1))
                · exact Nat.le_trans (Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2) (by omega))
              (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
              ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
               Nat.le_of_ble_eq_true rfl⟩).castRPoly
              (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono
            (polyCost_mono (shr_le_self_base_arith PStep s') _ _))
        (fun m hm Δ' => by
          let Γm := accumList F (m + 1) ++ Γ
          have hFm : F m = .imp (windowZero y m (s' + 1)) (ch.wire m) := by
            simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
          have hFm1 : F (m + 1) = .imp (windowZero y (m + 1) (s' + 1)) (ch.wire (m + 1)) := by
            simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
          have hmIdx : m + 1 + s' = m + (s' + 1) := by omega
          have hW1Eq : windowZero y (m + 1) (s' + 1) =
              .and (windowZero y (m + 1) s') (.neg (bitAt y (m + (s' + 1)))) := by
            simp only [windowZero, hmIdx]
          let shF := QForm.imp (.and (.neg (bitAt y m)) (windowZero y (m + 1) s'))
            (windowZero y m (s' + 1))
          have hShQF : IsQFree shF = true := by
            have ha := isQFree_bitAt hy m
            have hb := isQFree_windowZero hy (m + 1) s'
            have hc := isQFree_windowZero hy m (s' + 1)
            simp only [shF, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb hc ⊢
            exact ⟨⟨⟨ha.1, hb.1⟩, hc.1⟩, ⟨ha.2, hb.2⟩, hc.2⟩
          have hShSz : qSize shF ≤ 6 * s' + 10 := by
            dsimp only [shF]; simp only [qSize, qSize_bitAt hy m, qSize_windowZero hy]; omega
          let stepForm := bvLeStepForm (bitAt u m) (bitAt y m) (ch.wire m)
          have hStepQF : IsQFree stepForm = true :=
            isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hy m)
              (ch.wire_atom m (Nat.le_of_lt hm)).1
          have hStepSz : qSize stepForm = 11 :=
            qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hy m)
              (ch.wire_atom m (Nat.le_of_lt hm)).2
          let midImp := QForm.imp (windowZero y (m + 1) (s' + 1)) stepForm
          have hMidQF : IsQFree midImp = true := by
            have ha := isQFree_windowZero hy (m + 1) (s' + 1)
            simp only [midImp, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hStepQF ⊢
            exact ⟨⟨ha.1, hStepQF.1⟩, ha.2, hStepQF.2⟩
          have hMidSz : qSize midImp ≤ 3 * s' + 20 := by
            dsimp only [midImp]; simp only [qSize, qSize_windowZero hy, hStepSz]; omega
          let dSh := g0StarB_windowZero_shift hy m s' (Γ := Γm) (Δ := F (m + 1) :: Δ')
          let qCh := qIff (ch.wire (m + 1)) stepForm
          let dCore : GStarBounded 0 (qCh :: shF :: Γm) (midImp :: F (m + 1) :: Δ')
              (polyCost (400 * (3 * s' + 4) + 1000) (qCh :: shF :: Γm) (F (m + 1) :: Δ')) :=
            (g0StarBRule (k := 6)
              ![bitAt u m, bitAt y m, bitAt y (m + (s' + 1)),
                windowZero y (m + 1) s', windowZero y m (s' + 1), ch.wire m]
              (fun r => by
                fin_cases r
                · exact isQFree_bitAt hu m
                · exact isQFree_bitAt hy m
                · exact isQFree_bitAt hy (m + (s' + 1))
                · exact isQFree_windowZero hy (m + 1) s'
                · exact isQFree_windowZero hy m (s' + 1)
                · exact (ch.wire_atom m (Nat.le_of_lt hm)).1)
              [BoolForm.iff (.var 0) (.var 2),
               .imp (.and (.neg (.var 1)) (.var 3)) (.var 4),
               .imp (.var 4) (.var 5)]
              (.imp (.and (.var 3) (.neg (.var 2))) (bvLeStepBF (.var 0) (.var 1) (.var 5)))
              (qCh :: shF :: Γm) (F (m + 1) :: Δ') shr_le_self_core_valid
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ (hShr m hm)))
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
                  change QForm.imp (windowZero y m (s' + 1)) (ch.wire m) ∈ accumList F (m + 1)
                  rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m))
              (3 * s' + 4) (by omega)
              (fun r => by
                fin_cases r
                · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu m)) (by omega)
                · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy m)) (by omega)
                · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy (m + (s' + 1)))) (by omega)
                · exact Nat.le_trans (Nat.le_of_eq (qSize_windowZero hy (m + 1) s')) (by omega)
                · exact Nat.le_of_eq (qSize_windowZero hy m (s' + 1))
                · exact Nat.le_trans (Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2) (by omega))
              (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
               Nat.le_of_ble_eq_true rfl⟩).castHeadR
              (by simp only [BoolForm.inst, inst_bvLeStepBF, midImp, stepForm, hW1Eq]; rfl)
          let dFin : GStarBounded 0 (midImp :: qCh :: shF :: Γm) (F (m + 1) :: Δ')
              (polyCost (400 * (3 * s' + 11) + 1000)
                (midImp :: qCh :: shF :: Γm) (F (m + 1) :: Δ')) :=
            ((g0StarBRule (k := 3)
              ![windowZero y (m + 1) (s' + 1), stepForm, ch.wire (m + 1)]
              (fun r => by
                fin_cases r
                · exact isQFree_windowZero hy (m + 1) (s' + 1)
                · exact hStepQF
                · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1)
              [.imp (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 1)]
              (.imp (.var 0) (.var 2))
              (midImp :: qCh :: shF :: Γm) Δ' shr_le_self_fin_valid
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ List.mem_cons_self)
              (3 * s' + 11) (by omega)
              (fun r => by
                fin_cases r
                · exact Nat.le_trans (Nat.le_of_eq (qSize_windowZero hy (m + 1) (s' + 1))) (by omega)
                · exact Nat.le_trans (Nat.le_of_eq hStepSz) (by omega)
                · exact Nat.le_trans (Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2)
                    (by omega))
              (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
               Nat.le_of_ble_eq_true rfl⟩).castHeadR hFm1.symm).mono
              (polyCost_mono_consR _ _ Δ' (F (m + 1)))
          let dC1 := g0StarBCutPolyGen (Q := midImp) (3 * s' + 20) hMidQF hMidSz dCore dFin
          let dC2 := ch.cutStep hu hy m hm
            (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) dC1
          let dC3 := g0StarBCutPolyGen (Q := shF) (6 * s' + 10) hShQF hShSz dSh dC2
          exact dC3.mono (polyCost_mono (shr_le_self_step_arith PStep s') Γm (F (m + 1) :: Δ')))
      let dLoop : GStarBounded 0 Γ (F N :: ch.wire N :: Δ)
          (polyCost ((N + 1) * (PStep + 7000 * (s' + 2) * (s' + 2)) +
            (PStep + 7000 * (s' + 2) * (s' + 2))) Γ (ch.wire N :: Δ)) :=
        dLoop0.mono (polyCost_mono
          (Nat.le_trans
            (chainLoop_coeff_le N Pstep (3 * s' + 6) PStep (7000 * (s' + 2) * (s' + 2))
              (shr_le_self_coeff_arith PStep s'))
            (Nat.le_of_eq (Nat.add_assoc _ PStep _)))
          Γ (ch.wire N :: Δ))
      have hFN : F N = .imp (windowZero y N (s' + 1)) (ch.wire N) := by
        simp only [F, Nat.min_self]
      let dHi := g0StarB_windowZero_high hy hWy (s' + 1)
        (Γ := F N :: Γ) (Δ := ch.wire N :: Δ)
      let dMP : GStarBounded 0 (windowZero y N (s' + 1) :: F N :: Γ) (ch.wire N :: Δ)
          (polyCost (400 * (3 * s' + 4) + 1000)
            (windowZero y N (s' + 1) :: F N :: Γ) (ch.wire N :: Δ)) :=
        ((g0StarBRule (k := 2) ![windowZero y N (s' + 1), ch.wire N]
          (fun r => by
            fin_cases r
            · exact isQFree_windowZero hy N (s' + 1)
            · exact (ch.wire_atom N (Nat.le_refl N)).1)
          [.var 0, .imp (.var 0) (.var 1)] (.var 1)
          (windowZero y N (s' + 1) :: F N :: Γ) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hFN ▸ List.mem_cons_self))
          (3 * s' + 4) (by omega)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (qSize_windowZero hy N (s' + 1))
            · exact Nat.le_trans (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2) (by omega))
          (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
           Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
          (polyCost_mono_consR _ _ Δ (ch.wire N))
      let dEnd := g0StarBCutPolyGen (Q := windowZero y N (s' + 1)) (3 * s' + 4)
        (isQFree_windowZero hy N (s' + 1))
        (Nat.le_of_eq (qSize_windowZero hy N (s' + 1))) dHi dMP
      let dAll := (g0StarBCutPolyGen (Q := F N) (3 * s' + 6) (hFQF N) (hFSz N (Nat.le_refl N))
        dLoop dEnd).dropRPoly (R := ch.wire N) (Rsz := 1)
        (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
      exact dAll.mono (polyCost_mono (shr_le_self_end_arith N PStep s') Γ Δ)

end PNP.S12ToG1Star

