import PNP.PV1ToExtendedFregeAxioms

/-!
# Width-Invariant Bit-Vector Formula Algebra and `lrn` Stage Congruence for `EF0`

Establishes width-invariant biconditional congruence rules in `EF0` for padded bit vectors
(`vecPadF`, `vecDisjF`, `vecEqF`, `vecEqFormula`, `vecLeF`, `sufDisjF`, `oneHotF`, `smashBitF`)
across distinct bit-widths, together with `LrnStageEFData` and its single-stage congruence theorem
`LrnStageEFData.congr` for bounded recursion on notation (`PV1Func.lrn`).

These algebraic primitives serve as the foundation for the full circuit congruence and substitution
engine in `PNP.PV1ToExtendedFregeCongruence` and Cook's propositional translation from `PV₁` to
polynomial-size Extended Frege in `PNP.PV1ToExtendedFregeTranslation`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.PV1ToExtendedFregeVectorAlgebra

open PNP.PV1BoundedArithmetic
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open PNP.PV1ToExtendedFregeCore
open PNP.PV1ToExtendedFregeAxioms

/-! ## Section 1: Width-Invariant Formula Algebra & Circuit Congruence -/

/-- Lower bound `100 ≤ coreC` on the `EF0` constant overhead. -/
theorem coreC_ge : 100 ≤ coreC := by decide

private def schK :
    EF0 ([] : List (FregeFormula 2))
      ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (FregeFormula.var 0))) coreC :=
  (ttComplete _ (fun a => by simp only [FregeFormula.eval]; cases a 0 <;> cases a 1 <;> rfl)).le
    (by decide)

private def schAndEL :
    EF0 ([] : List (FregeFormula 2))
      ((fregeAnd (FregeFormula.var 0) (FregeFormula.var 1)).imp (FregeFormula.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schAndER :
    EF0 ([] : List (FregeFormula 2))
      ((fregeAnd (FregeFormula.var 0) (FregeFormula.var 1)).imp (FregeFormula.var 1)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schOrIL :
    EF0 ([] : List (FregeFormula 2))
      ((FregeFormula.var 0).imp (fregeOr (FregeFormula.var 0) (FregeFormula.var 1))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeOr_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schOrIR :
    EF0 ([] : List (FregeFormula 2))
      ((FregeFormula.var 1).imp (fregeOr (FregeFormula.var 0) (FregeFormula.var 1))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeOr_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schOrE :
    EF0 ([] : List (FregeFormula 3))
      (((FregeFormula.var 0).imp (FregeFormula.var 2)).imp
        (((FregeFormula.var 1).imp (FregeFormula.var 2)).imp
          ((fregeOr (FregeFormula.var 0) (FregeFormula.var 1)).imp (FregeFormula.var 2))))
      (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeOr_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schImp2Post :
    EF0 ([] : List (FregeFormula 4))
      (((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (FregeFormula.var 2))).imp
        (((FregeFormula.var 2).imp (FregeFormula.var 3)).imp
          ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (FregeFormula.var 3))))) (3 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le (by decide)

private def schIffTrans2 :
    EF0 ([] : List (FregeFormula 3))
      ((fregeIff (FregeFormula.var 0) (FregeFormula.var 1)).imp
        ((fregeIff (FregeFormula.var 1) (FregeFormula.var 2)).imp
          (fregeIff (FregeFormula.var 0) (FregeFormula.var 2)))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schVecEqSymm :
    EF0 ([] : List (FregeFormula 2))
      ((fregeIff (FregeFormula.var 0) (FregeFormula.var 1)).imp
        (fregeIff (FregeFormula.var 1) (FregeFormula.var 0))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schFalseAndElim :
    EF0 ([] : List (FregeFormula 2))
      ((fregeIff (FregeFormula.var 0) FregeFormula.falsum).imp
        (fregeIff (fregeAnd (FregeFormula.var 0) (FregeFormula.var 1)) FregeFormula.falsum))
      (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schFalseAndElimR :
    EF0 ([] : List (FregeFormula 2))
      ((fregeIff (FregeFormula.var 1) FregeFormula.falsum).imp
        (fregeIff (fregeAnd (FregeFormula.var 0) (FregeFormula.var 1)) FregeFormula.falsum))
      (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schDisjToNegEqZero :
    EF0 ([] : List (FregeFormula 2))
      (fregeIff (fregeOr (FregeFormula.var 0) (FregeFormula.var 1).neg)
        (fregeAnd (fregeIff (FregeFormula.var 0) FregeFormula.falsum)
          (FregeFormula.var 1)).neg) (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, fregeOr_eval, FregeFormula.neg]
    cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schMuxSame :
    EF0 ([] : List (FregeFormula 2))
      (fregeIff (muxF (FregeFormula.var 0) (FregeFormula.var 1) (FregeFormula.var 1))
        (FregeFormula.var 1)) (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, fregeOr_eval, muxF,
      FregeFormula.neg]
    cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schEqBotIff :
    EF0 ([] : List (FregeFormula 1))
      ((FregeFormula.var 0).imp (fregeIff (FregeFormula.var 0) fregeTop)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, fregeTop_eval]
    cases a 0 <;> rfl)).le (by decide)

private def schNotEqBotIff :
    EF0 ([] : List (FregeFormula 1))
      ((FregeFormula.var 0).neg.imp (fregeIff (FregeFormula.var 0) FregeFormula.falsum)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, FregeFormula.neg]
    cases a 0 <;> rfl)).le (by decide)

private def schBotImp :
    EF0 ([] : List (FregeFormula 1)) (FregeFormula.falsum.imp (FregeFormula.var 0)) coreC :=
  (ttComplete _ (fun _ => rfl)).le (by decide)

attribute [irreducible] schK schAndEL schAndER schOrIL schOrIR schOrE schImp2Post schIffTrans2
  schVecEqSymm schFalseAndElim schFalseAndElimR schDisjToNegEqZero schMuxSame
  schEqBotIff schNotEqBotIff schBotImp

private def EF0.botImp {M : Nat} (hyps : List (FregeFormula M)) (φ : FregeFormula M) :
    EF0 hyps (FregeFormula.falsum.imp φ) coreC :=
  EF0.inst hyps (FregeFormula.falsum.imp φ) schBotImp (fun _ => φ) rfl

private def EF0.orCases {M : Nat} {hyps : List (FregeFormula M)}
    {a b c : FregeFormula M} {B₁ B₂ : Nat}
    (d₁ : EF0 hyps (a.imp c) B₁) (d₂ : EF0 hyps (b.imp c) B₂) :
    EF0 hyps ((fregeOr a b).imp c) (B₁ + B₂ + 2 * coreC + 2) :=
  let ds := EF0.inst hyps
    ((a.imp c).imp ((b.imp c).imp ((fregeOr a b).imp c))) schOrE (sub3 a b c) rfl
  (EF0.mp d₂ (EF0.mp d₁ ds)).le (by omega)

private def EF0.imp2Post {M : Nat} {hyps : List (FregeFormula M)}
    {a b c d : FregeFormula M} {B₁ B₂ : Nat}
    (d₁ : EF0 hyps (a.imp (b.imp c)) B₁) (d₂ : EF0 hyps (c.imp d) B₂) :
    EF0 hyps (a.imp (b.imp d)) (B₁ + B₂ + 3 * coreC + 2) :=
  let ds := EF0.inst hyps
    ((a.imp (b.imp c)).imp ((c.imp d).imp (a.imp (b.imp d)))) schImp2Post (sub4 a b c d) rfl
  (EF0.mp d₂ (EF0.mp d₁ ds)).le (by omega)

private def EF0.iffToImp {M : Nat} {hyps : List (FregeFormula M)}
    {a b : FregeFormula M} {B : Nat} (d : EF0 hyps (fregeIff a b) B) :
    EF0 hyps (a.imp b) (B + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeIff a b).imp (a.imp b)) schAndEL (sub2 (a.imp b) (b.imp a)) rfl)

private def EF0.iffToImpR {M : Nat} {hyps : List (FregeFormula M)}
    {a b : FregeFormula M} {B : Nat} (d : EF0 hyps (fregeIff a b) B) :
    EF0 hyps (b.imp a) (B + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeIff a b).imp (b.imp a)) schAndER (sub2 (a.imp b) (b.imp a)) rfl)

/-- Padded-bit equivalence `vecPadF u j ↔ vecPadF v j` derived from bit-equivalence up to `max w₁ w₂`. -/
def EF0.vecPadF_congr {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B)
    (j : Nat) : EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) (B + coreC) :=
  if hj : j < max w₁ w₂ then (h j hj).le (Nat.le_add_right _ _)
  else
    have h1 : ¬(j < w₁) := by omega
    have h2 : ¬(j < w₂) := by omega
    ((EF0.iffRefl hyps .falsum).retype _ (by simp only [vecPadF, h1, h2, ↓reduceDIte])).le
      (Nat.le_add_left _ _)

/-- Congruence of `vecEqF u₁ v₁ k ↔ vecEqF u₂ v₂ k` for any `k`. -/
def EF0.vecEqF_congr_pad {M w₁ w₂ w₃ w₄ : Nat} {hyps : List (FregeFormula M)}
    {u₁ : Fin w₁ → FregeFormula M} {v₁ : Fin w₂ → FregeFormula M}
    {u₂ : Fin w₃ → FregeFormula M} {v₂ : Fin w₄ → FregeFormula M} {B₁ B₂ : Nat}
    (hu : ∀ j : Nat, j < max w₁ w₃ → EF0 hyps (fregeIff (vecPadF u₁ j) (vecPadF u₂ j)) B₁)
    (hv : ∀ j : Nat, j < max w₂ w₄ → EF0 hyps (fregeIff (vecPadF v₁ j) (vecPadF v₂ j)) B₂) :
    ∀ k : Nat,
      EF0 hyps (fregeIff (vecEqF u₁ v₁ k) (vecEqF u₂ v₂ k))
        (k * (2 * B₁ + 2 * B₂ + 95 * coreC + 25) + coreC)
  | 0 => (EF0.iffRefl hyps fregeTop).le (Nat.le_add_left _ _)
  | k + 1 =>
      let ih := EF0.vecEqF_congr_pad hu hv k
      let dk := EF0.iffIff (EF0.vecPadF_congr hu k) (EF0.vecPadF_congr hv k)
      let dstep := EF0.iffAnd dk ih
      have hcore := coreC_ge
      dstep.le (by rw [Nat.succ_mul k _]; omega)

/-- Reflexivity `vecEqF u u k` in `EF0`. -/
def EF0.vecEqF_refl {M w : Nat} (hyps : List (FregeFormula M))
    (u : Fin w → FregeFormula M) :
    ∀ k : Nat, EF0 hyps (vecEqF u u k) (k * (4 * coreC) + coreC)
  | 0 => (EF0.top hyps).le (by have hcore := coreC_ge; omega)
  | k + 1 =>
      let d0 := EF0.iffRefl hyps (vecPadF u k)
      let ih := EF0.vecEqF_refl hyps u k
      have hcore := coreC_ge
      (EF0.andIntro d0 ih).le (by rw [Nat.succ_mul k _]; omega)

/-- Project the `j`-th bit equivalence `(vecEqF u v k) → (vecPadF u j ↔ vecPadF v j)` for `j < k`. -/
def EF0.vecEqF_elim {M w₁ w₂ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    ∀ (k j : Nat), j < k →
      EF0 hyps ((vecEqF u v k).imp (fregeIff (vecPadF u j) (vecPadF v j)))
        ((k - j) * (5 * coreC))
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj =>
      let cur := fregeIff (vecPadF u k) (vecPadF v k)
      let rest := vecEqF u v k
      if heq : j = k then
        ((EF0.inst hyps ((fregeAnd cur rest).imp cur) schAndEL (sub2 cur rest) rfl).retype _
          (by subst heq; rfl)).le (by
            have hsub : k + 1 - j = 1 := by omega
            rw [hsub, Nat.one_mul]
            exact Nat.le_mul_of_pos_left coreC (by decide))
      else
        have hj' : j < k := by omega
        let ih := EF0.vecEqF_elim hyps u v k j hj'
        let er := EF0.inst hyps ((fregeAnd cur rest).imp rest) schAndER (sub2 cur rest) rfl
        let res := EF0.impTrans er ih
        have hcore := coreC_ge
        res.le (by
          have hsub : k + 1 - j = (k - j) + 1 := by omega
          rw [hsub, Nat.succ_mul (k - j) _]; omega)

/-- Derive `vecEqF u v k` in `EF0` from uniform `EF0` bit equivalences `j < k`. -/
def EF0.vecEqF_intro {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B) :
    ∀ k : Nat, EF0 hyps (vecEqF u v k) (k * (B + 3 * coreC) + coreC)
  | 0 => (EF0.top hyps).le (by have hcore := coreC_ge; omega)
  | k + 1 =>
      have hcore := coreC_ge
      (EF0.andIntro (h k) (EF0.vecEqF_intro h k)).le (by rw [Nat.succ_mul k _]; omega)

/-- Symmetry implication `vecEqF u v k → vecEqF v u k` in `EF0`. -/
def EF0.vecEqF_symm_imp {M w₁ w₂ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    ∀ k : Nat, EF0 hyps ((vecEqF u v k).imp (vecEqF v u k)) (k * (24 * coreC) + 3 * coreC)
  | 0 =>
      let dt := EF0.top hyps
      (EF0.mp dt (EF0.inst hyps (fregeTop.imp (fregeTop.imp fregeTop)) schK
        (sub2 fregeTop fregeTop) rfl)).le (by have hcore := coreC_ge; omega)
  | k + 1 =>
      let ih := EF0.vecEqF_symm_imp hyps u v k
      let a := vecPadF u k
      let b := vecPadF v k
      let symK := EF0.inst hyps ((fregeIff a b).imp (fregeIff b a)) schVecEqSymm (sub2 a b) rfl
      have hcore := coreC_ge
      (EF0.impAnd symK ih).le (by rw [Nat.succ_mul k _]; omega)

/-- Transitivity implication `vecEqF u v k → vecEqF v w k → vecEqF u w k` in `EF0`. -/
def EF0.vecEqF_trans_imp {M w₁ w₂ w₃ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M)
    (w : Fin w₃ → FregeFormula M) :
    ∀ k : Nat, EF0 hyps ((vecEqF u v k).imp ((vecEqF v w k).imp (vecEqF u w k)))
      (k * (75 * coreC) + 4 * coreC)
  | 0 =>
      let dt := EF0.top hyps
      let dk1 := EF0.mp dt (EF0.inst hyps (fregeTop.imp (fregeTop.imp fregeTop))
        schK (sub2 fregeTop fregeTop) rfl)
      let dk2 := EF0.mp dk1 (EF0.inst hyps
        ((fregeTop.imp fregeTop).imp (fregeTop.imp (fregeTop.imp fregeTop)))
        schK (sub2 (fregeTop.imp fregeTop) fregeTop) rfl)
      dk2.le (by have hcore := coreC_ge; omega)
  | k + 1 =>
      let ih := EF0.vecEqF_trans_imp hyps u v w k
      let a := vecPadF u k; let b := vecPadF v k; let c := vecPadF w k
      let dtr := EF0.inst hyps
        ((fregeIff a b).imp ((fregeIff b c).imp (fregeIff a c)))
        schIffTrans2 (sub3 a b c) rfl
      have hcore := coreC_ge
      (EF0.imp2And dtr ih).le (by rw [Nat.succ_mul k _]; omega)

/-- Extending `vecEqF u v s` above `max w₁ w₂` is equivalent in `EF0`. -/
def EF0.vecEqF_add {M w₁ w₂ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    ∀ s r : Nat, max w₁ w₂ ≤ s →
      EF0 hyps (fregeIff (vecEqF u v (s + r)) (vecEqF u v s)) ((r + 1) * (100 * coreC))
  | s, 0, _ => (EF0.iffRefl hyps _).le (by have hcore := coreC_ge; omega)
  | s, r + 1, hs =>
      let ih := EF0.vecEqF_add hyps u v s r hs
      have h1 : ¬(s + r < w₁) := by omega
      have h2 : ¬(s + r < w₂) := by omega
      let dPadU : EF0 hyps (fregeIff (vecPadF u (s + r)) .falsum) coreC :=
        (EF0.iffRefl hyps .falsum).retype _ (by simp only [vecPadF, h1, ↓reduceDIte])
      let dPadV : EF0 hyps (fregeIff (vecPadF v (s + r)) .falsum) coreC :=
        (EF0.iffRefl hyps .falsum).retype _ (by simp only [vecPadF, h2, ↓reduceDIte])
      let dSelf := EF0.iffTrans (EF0.iffIff dPadU dPadV) (EF0.iffBotBot hyps)
      let dStep := EF0.iffTrans (EF0.iffAnd dSelf ih) (EF0.iffAndTopL hyps _)
      have hadd : s + (r + 1) = (s + r) + 1 := (Nat.add_assoc s r 1).symm
      have hcore := coreC_ge
      (dStep.retype _ (by rw [hadd]; rfl)).le (by rw [Nat.succ_mul (r + 1) _]; omega)

/-- Equivalence `vecEqFormula u v ↔ vecEqF u v k` for any `k ≥ max w₁ w₂`. -/
def EF0.vecEqFormula_iff_of_ge {M w₁ w₂ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) (k : Nat) (hk : max w₁ w₂ ≤ k) :
    EF0 hyps (fregeIff (vecEqFormula u v) (vecEqF u v k))
      ((k - max w₁ w₂ + 1) * (100 * coreC) + 2 * coreC) :=
  have heq : max w₁ w₂ + (k - max w₁ w₂) = k := by omega
  let d := EF0.iffSymm ((EF0.vecEqF_add hyps u v (max w₁ w₂) (k - max w₁ w₂) (Nat.le_refl _)).retype _
    (by rw [heq]; rfl))
  have hcore := coreC_ge
  d.le (by omega)

/-- Reflexivity of `vecEqFormula u u` in `EF0`. -/
def EF0.vecEqFormula_refl {M w : Nat} (hyps : List (FregeFormula M))
    (u : Fin w → FregeFormula M) :
    EF0 hyps (vecEqFormula u u) (w * (4 * coreC) + coreC) :=
  (EF0.vecEqF_refl hyps u w).retype _ (by simp [vecEqFormula, Nat.max_self])

/-- Symmetry `vecEqFormula u v → vecEqFormula v u` in `EF0`. -/
def EF0.vecEqFormula_symm {M w₁ w₂ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    EF0 hyps ((vecEqFormula u v).imp (vecEqFormula v u)) (max w₁ w₂ * (24 * coreC) + 3 * coreC) :=
  (EF0.vecEqF_symm_imp hyps u v (max w₁ w₂)).retype _ (by simp [vecEqFormula, Nat.max_comm])

/-- Transitivity across possibly distinct widths `w₁, w₂, w₃`:
`vecEqFormula u v → vecEqFormula v w → vecEqFormula u w` in `EF0`. -/
def EF0.vecEqFormula_trans {M w₁ w₂ w₃ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M)
    (w : Fin w₃ → FregeFormula M) :
    EF0 hyps ((vecEqFormula u v).imp ((vecEqFormula v w).imp (vecEqFormula u w)))
      ((w₁ + w₂ + w₃ + 1) * (420 * coreC)) :=
  let K := max (max w₁ w₂) w₃
  let d12 := EF0.iffToImp (EF0.vecEqFormula_iff_of_ge hyps u v K (by omega))
  let d23 := EF0.iffToImp (EF0.vecEqFormula_iff_of_ge hyps v w K (by omega))
  let d13 := EF0.iffToImpR (EF0.vecEqFormula_iff_of_ge hyps u w K (by omega))
  let dtr := EF0.vecEqF_trans_imp hyps u v w K
  let dstep1 := EF0.impTrans d12 dtr
  let dstep2 := EF0.impPost dstep1 d23
  let dfin := EF0.imp2Post dstep2 d13
  let S := w₁ + w₂ + w₃ + 1
  have hm1 := Nat.mul_le_mul_right (100 * coreC) (show K - max w₁ w₂ + 1 ≤ S by omega)
  have hm2 := Nat.mul_le_mul_right (100 * coreC) (show K - max w₂ w₃ + 1 ≤ S by omega)
  have hm3 := Nat.mul_le_mul_right (100 * coreC) (show K - max w₁ w₃ + 1 ≤ S by omega)
  have hmK := Nat.mul_le_mul_right (75 * coreC) (show K ≤ S by omega)
  have hcore := coreC_ge
  have h40 : 40 * coreC ≤ S * (40 * coreC) := Nat.le_mul_of_pos_left (40 * coreC) (Nat.succ_pos _)
  dfin.le (by
    have h12 : (K - max w₁ w₂ + 1) * (100 * coreC) + (K * (75 * coreC)) +
        ((K - max w₂ w₃ + 1) * (100 * coreC)) + ((K - max w₁ w₃ + 1) * (100 * coreC)) +
        40 * coreC ≤ S * (100 * coreC) + S * (75 * coreC) + S * (100 * coreC) +
        S * (100 * coreC) + S * (40 * coreC) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm1 hmK) hm2) hm3) h40
    have hadd : S * (100 * coreC) + S * (75 * coreC) + S * (100 * coreC) +
        S * (100 * coreC) + S * (40 * coreC) =
        S * (100 * coreC + 75 * coreC + 100 * coreC + 100 * coreC + 40 * coreC) := by
      simp only [← Nat.mul_add]
    have htot : S * (100 * coreC + 75 * coreC + 100 * coreC + 100 * coreC + 40 * coreC) ≤
        S * (420 * coreC) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [S] at h12 hadd htot
    omega)

/-- Project `vecEqFormula u v` to bit equivalence `vecPadF u j ↔ vecPadF v j` in `EF0`. -/
def EF0.vecEqFormula_to_padEq {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (d : EF0 hyps (vecEqFormula u v) B) (j : Nat) :
    EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) (B + max w₁ w₂ * (5 * coreC) + coreC + 5) :=
  if hj : j < max w₁ w₂ then
    let de := EF0.vecEqF_elim hyps u v (max w₁ w₂) j hj
    have hle : max w₁ w₂ - j ≤ max w₁ w₂ := Nat.sub_le _ _
    have hm := Nat.mul_le_mul_right (5 * coreC) hle
    (EF0.mp d de).le (by omega)
  else
    have h1 : ¬(j < w₁) := by omega
    have h2 : ¬(j < w₂) := by omega
    ((EF0.iffRefl hyps .falsum).retype _ (by simp only [vecPadF, h1, h2, ↓reduceDIte])).le
      (by omega)

/-- Build `vecEqFormula u v` from uniform `EF0` bit equivalences `vecPadF u j ↔ vecPadF v j`. -/
def EF0.vecEqFormula_of_padEq {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B) :
    EF0 hyps (vecEqFormula u v) (max w₁ w₂ * (B + 4 * coreC) + coreC) :=
  (EF0.vecEqF_intro (fun j => EF0.vecPadF_congr h j) (max w₁ w₂)).le (by
    have hm := Nat.mul_le_mul_left (max w₁ w₂) (show B + coreC + 3 * coreC ≤ B + 4 * coreC by omega)
    omega)

/-- Wide biconditional congruence of `vecEqFormula` across distinct widths `w₁..w₄`. -/
def EF0.vecEqFormula_congr_wide {M w₁ w₂ w₃ w₄ : Nat} {hyps : List (FregeFormula M)}
    {u₁ : Fin w₁ → FregeFormula M} {v₁ : Fin w₂ → FregeFormula M}
    {u₂ : Fin w₃ → FregeFormula M} {v₂ : Fin w₄ → FregeFormula M} {B₁ B₂ : Nat}
    (hu : ∀ j : Nat, j < max w₁ w₃ → EF0 hyps (fregeIff (vecPadF u₁ j) (vecPadF u₂ j)) B₁)
    (hv : ∀ j : Nat, j < max w₂ w₄ → EF0 hyps (fregeIff (vecPadF v₁ j) (vecPadF v₂ j)) B₂) :
    EF0 hyps (fregeIff (vecEqFormula u₁ v₁) (vecEqFormula u₂ v₂))
      ((w₁ + w₂ + w₃ + w₄ + 1) * (2 * B₁ + 2 * B₂ + 315 * coreC + 30)) :=
  let K := max (max w₁ w₂) (max w₃ w₄)
  let dL := EF0.vecEqFormula_iff_of_ge hyps u₁ v₁ K (by omega)
  let dM := EF0.vecEqF_congr_pad hu hv K
  let dR := EF0.iffSymm (EF0.vecEqFormula_iff_of_ge hyps u₂ v₂ K (by omega))
  let S := w₁ + w₂ + w₃ + w₄ + 1
  have hm1 := Nat.mul_le_mul_right (100 * coreC) (show K - max w₁ w₂ + 1 ≤ S by omega)
  have hm2 := Nat.mul_le_mul_right (100 * coreC) (show K - max w₃ w₄ + 1 ≤ S by omega)
  have hmM := Nat.mul_le_mul_right (2 * B₁ + 2 * B₂ + 95 * coreC + 25) (show K ≤ S by omega)
  have hcore := coreC_ge
  have h10 : 12 * coreC ≤ S * (12 * coreC) := Nat.le_mul_of_pos_left (12 * coreC) (Nat.succ_pos _)
  (EF0.iffTrans dL (EF0.iffTrans dM dR)).le (by
    calc
      (K - max w₁ w₂ + 1) * (100 * coreC) + 2 * coreC +
          (K * (2 * B₁ + 2 * B₂ + 95 * coreC + 25) + coreC +
            ((K - max w₃ w₄ + 1) * (100 * coreC) + 2 * coreC + coreC + 1) + coreC + 2) +
          coreC + 2
          ≤ S * (100 * coreC) + S * (2 * B₁ + 2 * B₂ + 95 * coreC + 25) + S * (100 * coreC) +
              S * (12 * coreC) := by omega
      _ = S * (100 * coreC + (2 * B₁ + 2 * B₂ + 95 * coreC + 25) + 100 * coreC + 12 * coreC) := by
            simp only [← Nat.mul_add]
      _ ≤ S * (2 * B₁ + 2 * B₂ + 315 * coreC + 30) := Nat.mul_le_mul_left _ (by omega))

/-- Extending `vecDisjF u s` above `w` preserves its formula up to `EF0` equivalence. -/
def EF0.vecDisjF_add {M w : Nat} (hyps : List (FregeFormula M))
    (u : Fin w → FregeFormula M) :
    ∀ s r : Nat, w ≤ s →
      EF0 hyps (fregeIff (vecDisjF u (s + r)) (vecDisjF u s)) ((r + 1) * (30 * coreC))
  | s, 0, _ => (EF0.iffRefl hyps _).le (by have hcore := coreC_ge; omega)
  | s, r + 1, hs =>
      let ih := EF0.vecDisjF_add hyps u s r hs
      have hnot : ¬(s + r < w) := by omega
      let dStep := EF0.iffTrans (EF0.iffOr (EF0.iffRefl hyps .falsum) ih) (EF0.iffOrBotL hyps _)
      have hadd : s + (r + 1) = (s + r) + 1 := (Nat.add_assoc s r 1).symm
      have hcore := coreC_ge
      (dStep.retype _ (by rw [hadd]; simp only [vecDisjF, vecPadF, hnot, ↓reduceDIte])).le
        (by rw [Nat.succ_mul (r + 1) _]; omega)

/-- Wide biconditional congruence of `vecDisjF u w₁ ↔ vecDisjF v w₂`. -/
def EF0.vecDisjF_congr_wide {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B) :
    EF0 hyps (fregeIff (vecDisjF u w₁) (vecDisjF v w₂))
      ((max w₁ w₂ + 1) * (B + 95 * coreC + 15)) :=
  let K := max w₁ w₂
  let dEq : ∀ k : Nat, EF0 hyps (fregeIff (vecDisjF u k) (vecDisjF v k))
      (k * (B + 25 * coreC + 10) + coreC) := fun k => by
    induction k with
    | zero => exact (EF0.iffRefl hyps .falsum).le (Nat.le_add_left _ _)
    | succ k ih =>
        have hcore := coreC_ge
        exact (EF0.iffOr (EF0.vecPadF_congr h k) ih).le (by rw [Nat.succ_mul k _]; omega)
  have e1 : w₁ + (K - w₁) = K := by omega
  have e2 : w₂ + (K - w₂) = K := by omega
  let d1 := EF0.iffSymm ((EF0.vecDisjF_add hyps u w₁ (K - w₁) (Nat.le_refl _)).retype _ (by rw [e1]))
  let d2 := (EF0.vecDisjF_add hyps v w₂ (K - w₂) (Nat.le_refl _)).retype _ (by rw [e2])
  have hm1 : (K - w₁ + 1) * (30 * coreC) ≤ (K + 1) * (30 * coreC) :=
    Nat.mul_le_mul_right _ (by omega)
  have hm2 : (K - w₂ + 1) * (30 * coreC) ≤ (K + 1) * (30 * coreC) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmK : K * (B + 25 * coreC + 10) ≤ (K + 1) * (B + 25 * coreC + 10) :=
    Nat.mul_le_mul_right _ (by omega)
  have hcore := coreC_ge
  have h10 : 10 * coreC ≤ (K + 1) * (10 * coreC) := Nat.le_mul_of_pos_left (10 * coreC) (Nat.succ_pos _)
  (EF0.iffTrans d1 (EF0.iffTrans (dEq K) d2)).le (by
    calc
      (K - w₁ + 1) * (30 * coreC) + coreC + 1 +
          (K * (B + 25 * coreC + 10) + coreC + (K - w₂ + 1) * (30 * coreC) + coreC + 2) +
          coreC + 2
          ≤ (K + 1) * (30 * coreC) + (K + 1) * (B + 25 * coreC + 10) + (K + 1) * (30 * coreC) +
              (K + 1) * (10 * coreC) := by omega
      _ = (K + 1) * (30 * coreC + (B + 25 * coreC + 10) + 30 * coreC + 10 * coreC) := by
            simp only [← Nat.mul_add]
      _ ≤ (K + 1) * (B + 95 * coreC + 15) := Nat.mul_le_mul_left _ (by omega))

/-- Equivalence `vecDisjF u k ↔ ¬ vecEqF u zeroVec k` in `EF0`. -/
def EF0.vecDisjF_iff_neg_eq_zero {M w w₀ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w → FregeFormula M) (k : Nat) :
    EF0 hyps (fregeIff (vecDisjF u k) (vecEqF u (fun _ : Fin w₀ => .falsum) k).neg)
      ((k + 1) * (30 * coreC)) := by
  induction k with
  | zero =>
      have hcore := coreC_ge
      exact ((EF0.iffSymm (EF0.iffNotTop hyps)).retype _ rfl).le (by omega)
  | succ k ih =>
      have hk_bot : vecPadF (fun _ : Fin w₀ => (.falsum : FregeFormula M)) k = .falsum := by
        simp only [vecPadF]; split_ifs <;> rfl
      let du := vecPadF u k
      let d1 : EF0 hyps (fregeIff (fregeOr du (vecDisjF u k))
          (fregeOr du (vecEqF u (fun _ : Fin w₀ => .falsum) k).neg)) _ :=
        EF0.iffOr (EF0.iffRefl hyps du) ih
      let d2 := EF0.inst hyps
        (fregeIff (fregeOr du (vecEqF u (fun _ : Fin w₀ => .falsum) k).neg)
          (fregeAnd (fregeIff du .falsum) (vecEqF u (fun _ : Fin w₀ => .falsum) k)).neg)
        schDisjToNegEqZero (sub2 du (vecEqF u (fun _ : Fin w₀ => .falsum) k)) rfl
      have hcore := coreC_ge
      exact ((EF0.iffTrans d1 d2).retype _ (by simp only [vecDisjF, vecEqF, hk_bot]; rfl)).le
        (by rw [Nat.succ_mul (k + 1) _]; omega)

/-- Extending `vecLeF u v s` above `max w₁ w₂` preserves truth up to `EF0` equivalence. -/
def EF0.vecLeF_add {M w₁ w₂ : Nat} (hyps : List (FregeFormula M))
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    ∀ s r : Nat, max w₁ w₂ ≤ s →
      EF0 hyps (fregeIff (vecLeF u v (s + r)) (vecLeF u v s)) ((r + 1) * (60 * coreC))
  | s, 0, _ => (EF0.iffRefl hyps _).le (by have hcore := coreC_ge; omega)
  | s, r + 1, hs =>
      let ih := EF0.vecLeF_add hyps u v s r hs
      have h1 : ¬(s + r < w₁) := by omega
      have h2 : ¬(s + r < w₂) := by omega
      let cur := vecLeF u v (s + r)
      let dA : EF0 hyps (fregeIff (fregeAnd (FregeFormula.falsum).neg .falsum) .falsum) coreC :=
        EF0.iffAndBotR hyps (FregeFormula.falsum).neg
      let dB : EF0 hyps (fregeIff (fregeAnd (fregeIff .falsum .falsum) cur) cur) (30 * coreC) :=
        (EF0.iffTrans (EF0.iffAnd (EF0.iffBotBot hyps) (EF0.iffRefl hyps cur))
          (EF0.iffAndTopL hyps cur)).le (by have hcore := coreC_ge; omega)
      let dOr := EF0.iffTrans (EF0.iffOr dA dB) (EF0.iffOrBotL hyps cur)
      let dFin := EF0.iffTrans dOr ih
      have hadd : s + (r + 1) = (s + r) + 1 := (Nat.add_assoc s r 1).symm
      have hcore := coreC_ge
      (dFin.retype _ (by rw [hadd]; simp only [vecLeF, vecPadF, h1, h2, ↓reduceDIte]; rfl)).le
        (by rw [Nat.succ_mul (r + 1) _]; omega)

/-- Congruence of `vecLeF u₁ v₁ k ↔ vecLeF u₂ v₂ k` for any `k` under `EF0` bit equivalences. -/
def EF0.vecLeF_congr_pad {M w₁ w₂ w₃ w₄ : Nat} {hyps : List (FregeFormula M)}
    {u₁ : Fin w₁ → FregeFormula M} {v₁ : Fin w₂ → FregeFormula M}
    {u₂ : Fin w₃ → FregeFormula M} {v₂ : Fin w₄ → FregeFormula M} {B₁ B₂ : Nat}
    (hu : ∀ j : Nat, j < max w₁ w₃ → EF0 hyps (fregeIff (vecPadF u₁ j) (vecPadF u₂ j)) B₁)
    (hv : ∀ j : Nat, j < max w₂ w₄ → EF0 hyps (fregeIff (vecPadF v₁ j) (vecPadF v₂ j)) B₂) :
    ∀ k : Nat, EF0 hyps (fregeIff (vecLeF u₁ v₁ k) (vecLeF u₂ v₂ k))
      (k * (3 * B₁ + 3 * B₂ + 145 * coreC + 55) + coreC)
  | 0 => (EF0.iffRefl hyps fregeTop).le (Nat.le_add_left _ _)
  | k + 1 =>
      let ih := EF0.vecLeF_congr_pad hu hv k
      let du := EF0.vecPadF_congr hu k
      let dv := EF0.vecPadF_congr hv k
      let dLt := EF0.iffAnd (EF0.iffNot du) dv
      let dEq := EF0.iffAnd (EF0.iffIff du dv) ih
      have hcore := coreC_ge
      (EF0.iffOr dLt dEq).le (by rw [Nat.succ_mul k _]; omega)

/-- Wide biconditional congruence of `vecLeF u₁ v₁ ↔ vecLeF u₂ v₂`. -/
def EF0.vecLeF_congr_wide {M w₁ w₂ w₃ w₄ : Nat} {hyps : List (FregeFormula M)}
    {u₁ : Fin w₁ → FregeFormula M} {v₁ : Fin w₂ → FregeFormula M}
    {u₂ : Fin w₃ → FregeFormula M} {v₂ : Fin w₄ → FregeFormula M} {B₁ B₂ : Nat}
    (hu : ∀ j : Nat, j < max w₁ w₃ → EF0 hyps (fregeIff (vecPadF u₁ j) (vecPadF u₂ j)) B₁)
    (hv : ∀ j : Nat, j < max w₂ w₄ → EF0 hyps (fregeIff (vecPadF v₁ j) (vecPadF v₂ j)) B₂) :
    EF0 hyps (fregeIff (vecLeF u₁ v₁ (max w₁ w₂)) (vecLeF u₂ v₂ (max w₃ w₄)))
      ((w₁ + w₂ + w₃ + w₄ + 1) * (3 * B₁ + 3 * B₂ + 280 * coreC + 60)) :=
  let K := max (max w₁ w₂) (max w₃ w₄)
  have e1 : max w₁ w₂ + (K - max w₁ w₂) = K := by omega
  have e2 : max w₃ w₄ + (K - max w₃ w₄) = K := by omega
  let d1 := EF0.iffSymm ((EF0.vecLeF_add hyps u₁ v₁ (max w₁ w₂) (K - max w₁ w₂)
    (Nat.le_refl _)).retype _ (by rw [e1]))
  let dM := EF0.vecLeF_congr_pad hu hv K
  let d2 := (EF0.vecLeF_add hyps u₂ v₂ (max w₃ w₄) (K - max w₃ w₄)
    (Nat.le_refl _)).retype _ (by rw [e2])
  let S := w₁ + w₂ + w₃ + w₄ + 1
  have hm1 := Nat.mul_le_mul_right (60 * coreC) (show K - max w₁ w₂ + 1 ≤ S by omega)
  have hm2 := Nat.mul_le_mul_right (60 * coreC) (show K - max w₃ w₄ + 1 ≤ S by omega)
  have hmM := Nat.mul_le_mul_right (3 * B₁ + 3 * B₂ + 145 * coreC + 55) (show K ≤ S by omega)
  have hcore := coreC_ge
  have h10 : 10 * coreC ≤ S * (10 * coreC) := Nat.le_mul_of_pos_left (10 * coreC) (Nat.succ_pos _)
  (EF0.iffTrans d1 (EF0.iffTrans dM d2)).le (by
    calc
      (K - max w₁ w₂ + 1) * (60 * coreC) + coreC + 1 +
          (K * (3 * B₁ + 3 * B₂ + 145 * coreC + 55) + coreC +
            (K - max w₃ w₄ + 1) * (60 * coreC) + coreC + 2) +
          coreC + 2
          ≤ S * (60 * coreC) + S * (3 * B₁ + 3 * B₂ + 145 * coreC + 55) + S * (60 * coreC) +
              S * (10 * coreC) := by omega
      _ = S * (60 * coreC + (3 * B₁ + 3 * B₂ + 145 * coreC + 55) + 60 * coreC + 10 * coreC) := by
            simp only [← Nat.mul_add]
      _ ≤ S * (3 * B₁ + 3 * B₂ + 280 * coreC + 60) := Nat.mul_le_mul_left _ (by omega))

/-- Reflexivity `vecLeF u u k` in `EF0`. -/
def EF0.vecLeF_refl {M w : Nat} (hyps : List (FregeFormula M))
    (u : Fin w → FregeFormula M) :
    ∀ k : Nat, EF0 hyps (vecLeF u u k) ((k + 1) * (30 * coreC))
  | 0 => (EF0.top hyps).le (by have hcore := coreC_ge; omega)
  | k + 1 =>
      let du := vecPadF u k
      let dEq := EF0.andIntro (EF0.iffRefl hyps du) (EF0.vecLeF_refl hyps u k)
      have hcore := coreC_ge
      (EF0.orIntroR (fregeAnd du.neg du) dEq).le (by rw [Nat.succ_mul (k + 1) _]; omega)

private def tailOrF {M w : Nat} (u : Fin w → FregeFormula M) (s : Nat) : Nat → FregeFormula M
  | 0 => .falsum
  | k + 1 => fregeOr (vecPadF u s) (tailOrF u (s + 1) k)

private theorem sufDisjF_eq_tailOrF {M w : Nat} (u : Fin w → FregeFormula M) :
    ∀ d : Nat, d ≤ w → sufDisjF u d = tailOrF u (w - d) d
  | 0, _ => rfl
  | d + 1, hd => by
      have ih := sufDisjF_eq_tailOrF u d (by omega)
      have hs : w - (d + 1) + 1 = w - d := by omega
      simp only [sufDisjF, tailOrF, ih, hs]

private def tailOrF_eq_false_of_pad {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B) :
    ∀ s k : Nat, w₁ ≤ s →
      EF0 hyps (fregeIff (tailOrF v s k) .falsum) ((k + 1) * (B + 60 * coreC + 15))
  | s, 0, _ => (EF0.iffRefl hyps .falsum).le (by have hcore := coreC_ge; omega)
  | s, k + 1, hs =>
      let ih := tailOrF_eq_false_of_pad h (s + 1) k (by omega)
      have hnot : ¬(s < w₁) := by omega
      let dv : EF0 hyps (fregeIff (vecPadF v s) .falsum) (B + coreC + coreC + 1) :=
        EF0.iffSymm ((EF0.vecPadF_congr h s).retype _ (by simp only [vecPadF, hnot, ↓reduceDIte]))
      let dStep := EF0.iffTrans (EF0.iffOr dv ih) (EF0.iffOrBotL hyps .falsum)
      have hcore := coreC_ge
      (dStep.retype _ rfl).le (by rw [Nat.succ_mul (k + 1) _]; omega)

private def tailOrF_congr_le {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B) :
    ∀ k s : Nat, w₁ ≤ w₂ → s + k = w₁ →
      EF0 hyps (fregeIff (tailOrF u s k) (tailOrF v s (w₂ - s)))
        ((k + (w₂ - w₁) + 1) * (B + 65 * coreC + 20))
  | 0, s, hw, hsum =>
      have hs : s = w₁ := by omega
      have hcore := coreC_ge
      (EF0.iffSymm (tailOrF_eq_false_of_pad h s (w₂ - s) (by omega))).le (by
        have hlen : w₂ - s = w₂ - w₁ := by rw [hs]
        rw [hlen, Nat.zero_add]
        have hc : coreC + 1 ≤ (w₂ - w₁ + 1) * (5 * coreC + 5) :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (5 * coreC + 5) (Nat.succ_pos _))
        have hm : (w₂ - w₁ + 1) * (B + 60 * coreC + 15) + (w₂ - w₁ + 1) * (5 * coreC + 5) =
            (w₂ - w₁ + 1) * (B + 65 * coreC + 20) := by
          rw [← Nat.mul_add]; exact congrArg ((w₂ - w₁ + 1) * ·) (by omega)
        omega)
  | k + 1, s, hw, hsum =>
      have hsub : w₂ - s = (w₂ - (s + 1)) + 1 := by omega
      let ih := tailOrF_congr_le h k (s + 1) hw (by omega)
      let dv := EF0.vecPadF_congr h s
      let dStep := EF0.iffOr dv ih
      have hcore := coreC_ge
      (dStep.retype _ (by rw [hsub]; rfl)).le (by
        have heq : k + 1 + (w₂ - w₁) + 1 = (k + (w₂ - w₁) + 1) + 1 := by omega
        rw [heq, Nat.succ_mul (k + (w₂ - w₁) + 1) _]; omega)

private def sufDisjF_congr_le {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B)
    (hw : w₁ ≤ w₂) (s : Nat) :
    EF0 hyps (fregeIff (sufDisjF u (w₁ - s)) (sufDisjF v (w₂ - s)))
      ((w₂ + 1) * (B + 68 * coreC + 25)) :=
  if hs1 : s ≤ w₁ then
    have hs2 : s ≤ w₂ := by omega
    let d := tailOrF_congr_le h (w₁ - s) s hw (by omega)
    have e1 : w₁ - (w₁ - s) = s := by omega
    have e2 : w₂ - (w₂ - s) = s := by omega
    have hu : sufDisjF u (w₁ - s) = tailOrF u s (w₁ - s) := by
      rw [sufDisjF_eq_tailOrF u (w₁ - s) (Nat.sub_le _ _), e1]
    have hv : sufDisjF v (w₂ - s) = tailOrF v s (w₂ - s) := by
      rw [sufDisjF_eq_tailOrF v (w₂ - s) (Nat.sub_le _ _), e2]
    have hmul := Nat.mul_le_mul (show w₁ - s + (w₂ - w₁) + 1 ≤ w₂ + 1 by omega)
      (show B + 65 * coreC + 20 ≤ B + 68 * coreC + 25 by omega)
    (d.retype _ (by rw [hu, hv])).le hmul
  else if hs2 : s ≤ w₂ then
    have ez : w₁ - s = 0 := by omega
    have e2 : w₂ - (w₂ - s) = s := by omega
    have hv : sufDisjF v (w₂ - s) = tailOrF v s (w₂ - s) := by
      rw [sufDisjF_eq_tailOrF v (w₂ - s) (Nat.sub_le _ _), e2]
    let d := EF0.iffSymm (tailOrF_eq_false_of_pad h s (w₂ - s) (by omega))
    have hcore := coreC_ge
    (d.retype _ (by rw [ez, hv]; rfl)).le (by
      have hc : coreC + 1 ≤ (w₂ + 1) * (2 * coreC) :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (2 * coreC) (Nat.succ_pos w₂))
      have hm : (w₂ - s + 1) * (B + 60 * coreC + 15) ≤ (w₂ + 1) * (B + 60 * coreC + 15) :=
        Nat.mul_le_mul_right _ (by omega)
      have htot : (w₂ + 1) * (B + 60 * coreC + 15) + (w₂ + 1) * (2 * coreC) ≤
          (w₂ + 1) * (B + 68 * coreC + 25) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega)
  else
    have ez1 : w₁ - s = 0 := by omega
    have ez2 : w₂ - s = 0 := by omega
    have hcore := coreC_ge
    ((EF0.iffRefl hyps .falsum).retype _ (by rw [ez1, ez2]; rfl)).le
      (Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (B + 68 * coreC + 25) (Nat.succ_pos w₂)))

/-- Wide biconditional congruence of suffix disjunction `sufDisjF u (w₁ - s) ↔ sufDisjF v (w₂ - s)`. -/
def EF0.sufDisjF_congr_wide {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B)
    (s : Nat) :
    EF0 hyps (fregeIff (sufDisjF u (w₁ - s)) (sufDisjF v (w₂ - s)))
      ((max w₁ w₂ + 1) * (B + 70 * coreC + 30)) :=
  if hw : w₁ ≤ w₂ then
    have hm : max w₁ w₂ = w₂ := Nat.max_eq_right hw
    (sufDisjF_congr_le h hw s).le (by rw [hm]; exact Nat.mul_le_mul_left _ (by omega))
  else
    have hw' : w₂ ≤ w₁ := by omega
    have hm : max w₁ w₂ = w₁ := Nat.max_eq_left hw'
    let d := EF0.iffSymm (sufDisjF_congr_le (fun j hj => EF0.iffSymm (h j (by omega))) hw' s)
    have hcore := coreC_ge
    d.le (by
      rw [hm]
      have hc2 : coreC + 1 ≤ (w₁ + 1) * (coreC + 1) :=
        Nat.le_mul_of_pos_left (coreC + 1) (Nat.succ_pos w₁)
      have hsum : (w₁ + 1) * (B + coreC + 1 + 68 * coreC + 25) + (w₁ + 1) * (coreC + 1) ≤
          (w₁ + 1) * (B + 70 * coreC + 30) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega)

/-- Out-of-range `oneHotF u (m + 1)` with `w ≤ m` is equivalent to `⊥` in `EF0`. -/
def EF0.oneHotF_hi_false {M w : Nat} (hyps : List (FregeFormula M))
    (u : Fin w → FregeFormula M) (m : Nat) (hm : w ≤ m) :
    EF0 hyps (fregeIff (oneHotF u (m + 1)) .falsum) (3 * coreC) :=
  have hnot : ¬(m < w) := by omega
  have hcore := coreC_ge
  ((EF0.iffAndBotL hyps (sufDisjF u (w - (m + 1))).neg).retype _
    (by dsimp only [oneHotF, vecPadF]; rw [dite_eq_right_of_eq_false (eq_false hnot)])).le
    (by omega)

/-- Wide biconditional congruence of one-hot bit-length indicators `oneHotF u m ↔ oneHotF v m`. -/
def EF0.oneHotF_congr_wide {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B) :
    ∀ m : Nat, EF0 hyps (fregeIff (oneHotF u m) (oneHotF v m))
      ((max w₁ w₂ + 1) * (B + 70 * coreC + 30) + B + 40 * coreC)
  | 0 =>
      let d := EF0.iffNot (EF0.sufDisjF_congr_wide h 0)
      have hcore := coreC_ge
      (d.retype _ (by simp only [oneHotF, Nat.sub_zero])).le (by omega)
  | m + 1 =>
      let du := EF0.vecPadF_congr h m
      let ds := EF0.iffNot (EF0.sufDisjF_congr_wide h (m + 1))
      have hcore := coreC_ge
      ((EF0.iffAnd du ds).retype _ rfl).le (by omega)

private def smashBitF_mono {M w : Nat} (hyps : List (FregeFormula M))
    (x y : Fin w → FregeFormula M) (j : Nat) :
    ∀ k₁ k₂ : Nat, k₁ ≤ k₂ →
      EF0 hyps ((smashBitF x y k₁ j).imp (smashBitF x y k₂ j)) ((k₂ - k₁ + 1) * (16 * coreC))
  | k₁, 0, hk =>
      have heq : k₁ = 0 := by omega
      have hcore := coreC_ge
      ((EF0.id hyps (smashBitF x y 0 j)).retype _ (by subst heq; rfl)).le (by
        have h0 : 0 - k₁ + 1 = 1 := by omega
        rw [h0, Nat.one_mul]; omega)
  | k₁, k₂ + 1, hk =>
      if heq : k₁ = k₂ + 1 then
        have hcore := coreC_ge
        ((EF0.id hyps (smashBitF x y (k₂ + 1) j)).retype _ (by subst heq; rfl)).le (by
          have h0 : k₂ + 1 - k₁ + 1 = 1 := by omega
          rw [h0, Nat.one_mul]; omega)
      else
        let ih := smashBitF_mono hyps x y j k₁ k₂ (by omega)
        let dStep : EF0 hyps ((smashBitF x y k₂ j).imp (smashBitF x y (k₂ + 1) j)) (2 * coreC) := by
          dsimp only [smashBitF]
          split_ifs
          · have hcore := coreC_ge
            exact (EF0.inst hyps
              ((smashBitF x y k₂ j).imp (fregeOr (smashBitF x y k₂ j) _)) schOrIL
              (sub2 _ _) rfl).le (by omega)
          · have hcore := coreC_ge
            exact (EF0.id hyps _).le (by omega)
        have hcore := coreC_ge
        have hsub : k₂ + 1 - k₁ + 1 = (k₂ - k₁ + 1) + 1 := by omega
        (EF0.impTrans ih dStep).le (by rw [hsub, Nat.succ_mul (k₂ - k₁ + 1) _]; omega)

private def smashBitF_mem_imp {M w : Nat} (hyps : List (FregeFormula M))
    (x y : Fin w → FregeFormula M) (p q j : Nat) (hp : p ≤ w) (hq : q ≤ w) (hpq : p * q = j) :
    EF0 hyps ((fregeAnd (oneHotF x p) (oneHotF y q)).imp (smashBitF x y ((w + 1) * (w + 1)) j))
      (((w + 1) * (w + 1) + 1) * (18 * coreC)) :=
  let cnt := p * (w + 1) + q
  have hlt1 : q < w + 1 := Nat.lt_succ_of_le hq
  have hcnt_lt : cnt < (w + 1) * (w + 1) := by
    have hm : p * (w + 1) ≤ w * (w + 1) := Nat.mul_le_mul_right _ hp
    calc cnt = p * (w + 1) + q := rfl
      _ < w * (w + 1) + (w + 1) := by omega
      _ = (w + 1) * (w + 1) := by rw [Nat.succ_mul w _]
  have hdiv : cnt / (w + 1) = p := by
    dsimp only [cnt]; rw [Nat.mul_comm p (w + 1), Nat.mul_add_div (Nat.succ_pos w),
      Nat.div_eq_of_lt hlt1, Nat.add_zero]
  have hmod : cnt % (w + 1) = q := by
    dsimp only [cnt]; rw [Nat.mul_comm p (w + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
  let dHere : EF0 hyps ((fregeAnd (oneHotF x p) (oneHotF y q)).imp (smashBitF x y (cnt + 1) j))
      (2 * coreC) := by
    dsimp only [smashBitF]
    simp only [hdiv, hmod, hpq, ↓reduceIte]
    have hcore := coreC_ge
    exact (EF0.inst hyps ((fregeAnd (oneHotF x p) (oneHotF y q)).imp
      (fregeOr (smashBitF x y cnt j) (fregeAnd (oneHotF x p) (oneHotF y q))))
      schOrIR (sub2 _ _) rfl).le (by omega)
  let dLift := smashBitF_mono hyps x y j (cnt + 1) ((w + 1) * (w + 1)) hcnt_lt
  have hle : (w + 1) * (w + 1) - (cnt + 1) + 1 ≤ (w + 1) * (w + 1) := by omega
  have hm := Nat.mul_le_mul_right (16 * coreC) hle
  have hcore := coreC_ge
  (EF0.impTrans dHere dLift).le (by
    rw [Nat.succ_mul ((w + 1) * (w + 1)) _]
    have hm' : (w + 1) * (w + 1) * (16 * coreC) ≤ (w + 1) * (w + 1) * (18 * coreC) :=
      Nat.mul_le_mul_left _ (by omega)
    omega)

private def oneHotF_to_false_wide {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : Nat}
    (h : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B)
    (m : Nat) (hm : w₂ ≤ m) :
    EF0 hyps (fregeIff (oneHotF u (m + 1)) .falsum) (B + 30 * coreC) :=
  if hm1 : m < w₁ then
    have hlt : m < max w₁ w₂ := Nat.lt_of_lt_of_le hm1 (Nat.le_max_left _ _)
    have hnot : ¬(m < w₂) := by omega
    let du := (h m hlt).retype _ (by simp only [vecPadF, hnot, ↓reduceDIte])
    let tail := (sufDisjF u (w₁ - (m + 1))).neg
    let dAnd := EF0.iffAnd du (EF0.iffRefl hyps tail)
    let dBot := EF0.iffAndBotL hyps tail
    have hcore := coreC_ge
    ((EF0.iffTrans dAnd dBot).retype _ rfl).le (by omega)
  else
    have hge : w₁ ≤ m := Nat.le_of_not_lt hm1
    have hcore := coreC_ge
    (EF0.oneHotF_hi_false hyps u m hge).le (by omega)

private def smashBitF_imp_wide {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u₁ u₂ : Fin w₁ → FregeFormula M} {v₁ v₂ : Fin w₂ → FregeFormula M} {B₁ B₂ : Nat}
    (hu : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u₁ j) (vecPadF v₁ j)) B₁)
    (hv : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u₂ j) (vecPadF v₂ j)) B₂)
    (j : Nat) :
    ∀ cnt : Nat,
      EF0 hyps ((smashBitF u₁ u₂ cnt j).imp (smashBitF v₁ v₂ ((w₂ + 1) * (w₂ + 1)) j))
        ((cnt + 1) * ((max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 170 * coreC + 65) +
          ((w₂ + 1) * (w₂ + 1) + 1) * (18 * coreC) + 460 * coreC))
  | 0 =>
      have hcore := coreC_ge
      ((EF0.botImp hyps _).retype _ rfl).le (by
        have hpos : 460 * coreC ≤ (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 170 * coreC + 65) +
            ((w₂ + 1) * (w₂ + 1) + 1) * (18 * coreC) + 460 * coreC := Nat.le_add_left _ _
        omega)
  | cnt + 1 =>
      let ih := smashBitF_imp_wide hu hv j cnt
      let p := cnt / (w₁ + 1)
      let q := cnt % (w₁ + 1)
      if hpq : p * q = j then
        let termU := fregeAnd (oneHotF u₁ p) (oneHotF u₂ q)
        let target := smashBitF v₁ v₂ ((w₂ + 1) * (w₂ + 1)) j
        let stepB := (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 170 * coreC + 65) +
          ((w₂ + 1) * (w₂ + 1) + 1) * (18 * coreC) + 440 * coreC
        let dR : EF0 hyps (termU.imp target) stepB :=
          if hp : p ≤ w₂ then
            if hq : q ≤ w₂ then
              let dAnd := EF0.iffToImp (EF0.iffAnd (EF0.oneHotF_congr_wide hu p)
                (EF0.oneHotF_congr_wide hv q))
              let dMem := smashBitF_mem_imp hyps v₁ v₂ p q j hp hq hpq
              have hB1 : B₁ ≤ (max w₁ w₂ + 1) * B₁ := Nat.le_mul_of_pos_left B₁ (Nat.succ_pos _)
              have hB2 : B₂ ≤ (max w₁ w₂ + 1) * B₂ := Nat.le_mul_of_pos_left B₂ (Nat.succ_pos _)
              have hmul : (max w₁ w₂ + 1) * (B₁ + 70 * coreC + 30) + (max w₁ w₂ + 1) * B₁ +
                  ((max w₁ w₂ + 1) * (B₂ + 70 * coreC + 30) + (max w₁ w₂ + 1) * B₂) =
                  (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 140 * coreC + 60) := by
                simp only [← Nat.mul_add]
                exact congrArg ((max w₁ w₂ + 1) * ·) (by omega)
              have hle : (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 140 * coreC + 60) ≤
                  (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 170 * coreC + 65) :=
                Nat.mul_le_mul_left _ (by omega)
              have hcore := coreC_ge
              (EF0.impTrans dAnd dMem).le (by dsimp only [stepB]; omega)
            else
              have hq1 : q = (q - 1) + 1 := by omega
              let df := (oneHotF_to_false_wide hv (q - 1) (by omega)).retype _ (by rw [← hq1])
              let dBot := EF0.mp df (EF0.inst hyps
                ((fregeIff (oneHotF u₂ q) .falsum).imp
                  (fregeIff (fregeAnd (oneHotF u₁ p) (oneHotF u₂ q)) .falsum))
                schFalseAndElimR (sub2 _ _) rfl)
              have hB : B₂ ≤ (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 170 * coreC + 65) :=
                Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
              have hcore := coreC_ge
              (EF0.impTrans (EF0.iffToImp dBot) (EF0.botImp hyps target)).le (by
                dsimp only [stepB]; omega)
          else
            have hp1 : p = (p - 1) + 1 := by omega
            let df := (oneHotF_to_false_wide hu (p - 1) (by omega)).retype _ (by rw [← hp1])
            let dBot := EF0.mp df (EF0.inst hyps
              ((fregeIff (oneHotF u₁ p) .falsum).imp
                (fregeIff (fregeAnd (oneHotF u₁ p) (oneHotF u₂ q)) .falsum))
              schFalseAndElim (sub2 _ _) rfl)
            have hB : B₁ ≤ (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 170 * coreC + 65) :=
              Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            have hcore := coreC_ge
            (EF0.impTrans (EF0.iffToImp dBot) (EF0.botImp hyps target)).le (by
              dsimp only [stepB]; omega)
        let dComb := EF0.orCases ih dR
        have hcore := coreC_ge
        (dComb.retype _ (by
          dsimp only [smashBitF]
          simp only [show cnt / (w₁ + 1) = p from rfl, show cnt % (w₁ + 1) = q from rfl,
            hpq, ↓reduceIte]; rfl)).le (by
          rw [Nat.succ_mul (cnt + 1) _]; dsimp only [stepB]; omega)
      else
        have hcore := coreC_ge
        (ih.retype _ (by
          dsimp only [smashBitF]
          simp only [show cnt / (w₁ + 1) = p from rfl, show cnt % (w₁ + 1) = q from rfl,
            hpq, ↓reduceIte])).le (by
          rw [Nat.succ_mul (cnt + 1) _]; omega)

/-- Wide biconditional congruence of `smashBitF` outputs across distinct widths `w₁, w₂`. -/
def EF0.smashBitF_congr_wide {M w₁ w₂ : Nat} {hyps : List (FregeFormula M)}
    {u₁ u₂ : Fin w₁ → FregeFormula M} {v₁ v₂ : Fin w₂ → FregeFormula M} {B₁ B₂ : Nat}
    (hu : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u₁ j) (vecPadF v₁ j)) B₁)
    (hv : ∀ j : Nat, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u₂ j) (vecPadF v₂ j)) B₂)
    (j : Nat) :
    EF0 hyps
      (fregeIff
        (smashBitF u₁ u₂ ((w₁ + 1) * (w₁ + 1)) j)
        (smashBitF v₁ v₂ ((w₂ + 1) * (w₂ + 1)) j))
      (((max w₁ w₂ + 1) ^ 2 + 1) *
        ((max w₁ w₂ + 1) * (4 * B₁ + 4 * B₂ + 365 * coreC + 140) +
          ((max w₁ w₂ + 1) ^ 2 + 1) * (36 * coreC) + 940 * coreC)) :=
  let M_w := max w₁ w₂
  let d1 := smashBitF_imp_wide hu hv j ((w₁ + 1) * (w₁ + 1))
  let hu' : ∀ j : Nat, j < max w₂ w₁ → EF0 hyps (fregeIff (vecPadF v₁ j) (vecPadF u₁ j)) (B₁ + coreC + 1) :=
    fun j hj => EF0.iffSymm (hu j (by omega))
  let hv' : ∀ j : Nat, j < max w₂ w₁ → EF0 hyps (fregeIff (vecPadF v₂ j) (vecPadF u₂ j)) (B₂ + coreC + 1) :=
    fun j hj => EF0.iffSymm (hv j (by omega))
  let d2 := smashBitF_imp_wide hu' hv' j ((w₂ + 1) * (w₂ + 1))
  let S_i := (M_w + 1) * (2 * B₁ + 2 * B₂ + 180 * coreC + 70) + ((M_w + 1) ^ 2 + 1) * (18 * coreC) + 460 * coreC
  have hm1 : (w₁ + 1) * (w₁ + 1) + 1 ≤ (M_w + 1) ^ 2 + 1 := by
    rw [Nat.pow_two]; exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
  have hm2 : (w₂ + 1) * (w₂ + 1) + 1 ≤ (M_w + 1) ^ 2 + 1 := by
    rw [Nat.pow_two]; exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
  have h1s : (max w₁ w₂ + 1) * (2 * B₁ + 2 * B₂ + 170 * coreC + 65) +
      ((w₂ + 1) * (w₂ + 1) + 1) * (18 * coreC) + 460 * coreC ≤ S_i := by
    dsimp only [S_i]
    have hmw := Nat.mul_le_mul_left (M_w + 1)
      (show 2 * B₁ + 2 * B₂ + 170 * coreC + 65 ≤ 2 * B₁ + 2 * B₂ + 180 * coreC + 70 by omega)
    have hm2' := Nat.mul_le_mul_right (18 * coreC) hm2
    exact Nat.add_le_add (Nat.add_le_add hmw hm2') (Nat.le_refl _)
  have h2s : (max w₂ w₁ + 1) * (2 * (B₁ + coreC + 1) + 2 * (B₂ + coreC + 1) + 170 * coreC + 65) +
      ((w₁ + 1) * (w₁ + 1) + 1) * (18 * coreC) + 460 * coreC ≤ S_i := by
    dsimp only [S_i]; rw [Nat.max_comm w₂ w₁]
    have hmw := Nat.mul_le_mul_left (M_w + 1)
      (show 2 * (B₁ + coreC + 1) + 2 * (B₂ + coreC + 1) + 170 * coreC + 65 ≤
        2 * B₁ + 2 * B₂ + 180 * coreC + 70 by omega)
    have hm1' := Nat.mul_le_mul_right (18 * coreC) hm1
    exact Nat.add_le_add (Nat.add_le_add hmw hm1') (Nat.le_refl _)
  have hd1 := Nat.mul_le_mul hm1 h1s
  have hd2 := Nat.mul_le_mul hm2 h2s
  have hcore := coreC_ge
  let P := (M_w + 1) ^ 2 + 1
  have hc : coreC + 2 ≤ P * (2 * coreC) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (2 * coreC) (Nat.succ_pos _))
  (EF0.iffIntro d1 d2).le (by
    have h12c : ((w₁ + 1) * (w₁ + 1) + 1) * _ + (((w₂ + 1) * (w₂ + 1) + 1) * _) + (coreC + 2) ≤
        P * S_i + P * S_i + P * (2 * coreC) := Nat.add_le_add (Nat.add_le_add hd1 hd2) hc
    have hmulP : P * S_i + P * S_i + P * (2 * coreC) = P * (S_i + S_i + 2 * coreC) := by
      simp only [← Nat.mul_add]
    have hS : S_i + S_i + 2 * coreC ≤
        (M_w + 1) * (4 * B₁ + 4 * B₂ + 365 * coreC + 140) +
          ((M_w + 1) ^ 2 + 1) * (36 * coreC) + 940 * coreC := by
      dsimp only [S_i]
      have h1 : (M_w + 1) * (2 * B₁ + 2 * B₂ + 180 * coreC + 70) +
          (M_w + 1) * (2 * B₁ + 2 * B₂ + 180 * coreC + 70) ≤
          (M_w + 1) * (4 * B₁ + 4 * B₂ + 365 * coreC + 140) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      have h2 : ((M_w + 1) ^ 2 + 1) * (18 * coreC) + ((M_w + 1) ^ 2 + 1) * (18 * coreC) =
          ((M_w + 1) ^ 2 + 1) * (36 * coreC) := by
        rw [← Nat.mul_add]
        exact congrArg (((M_w + 1) ^ 2 + 1) * ·) (by omega)
      have h3 : 460 * coreC + 460 * coreC + 2 * coreC ≤ 940 * coreC := by omega
      have hre : (M_w + 1) * (2 * B₁ + 2 * B₂ + 180 * coreC + 70) +
          ((M_w + 1) ^ 2 + 1) * (18 * coreC) + 460 * coreC +
          ((M_w + 1) * (2 * B₁ + 2 * B₂ + 180 * coreC + 70) +
            ((M_w + 1) ^ 2 + 1) * (18 * coreC) + 460 * coreC) + 2 * coreC =
          ((M_w + 1) * (2 * B₁ + 2 * B₂ + 180 * coreC + 70) +
            (M_w + 1) * (2 * B₁ + 2 * B₂ + 180 * coreC + 70)) +
          (((M_w + 1) ^ 2 + 1) * (18 * coreC) + ((M_w + 1) ^ 2 + 1) * (18 * coreC)) +
          (460 * coreC + 460 * coreC + 2 * coreC) := by omega
      dsimp only [M_w] at h1 h2 hre ⊢
      rw [hre, h2]
      exact Nat.add_le_add (Nat.add_le_add h1 (Nat.le_refl _)) h3
    have htot := Nat.mul_le_mul_left P hS
    rw [← Nat.add_assoc _ coreC 2] at h12c
    rw [hmulP] at h12c
    exact Nat.le_trans h12c htot)

/-! ## Section 1B: Propositional Congruence, Renaming, and Substitution for `PV₁` Circuits -/

section CongruenceAndSubstitution

/-- Scales a polynomial bound `p` by at least `c` via `(PolyBound.const c).mul p`. -/
def pScale (c : ℕ) (p : PolyBound) : PolyBound :=
  (PolyBound.const c).mul p

/-- Monotonicity bound `c * p.eval M ≤ (pScale c p).eval M`. -/
theorem le_eval_pScale (c : ℕ) (p : PolyBound) (M : ℕ) :
    c * p.eval M ≤ (pScale c p).eval M := by
  dsimp only [pScale]
  rw [PolyBound.eval_mul, PolyBound.eval_const]
  exact Nat.mul_le_mul_right _ (Nat.le_succ c)

/-- Additive scaling bound `(c₁ + c₂) * p.eval M ≤ (pScale (c₁ + c₂) p).eval M`. -/
theorem le_eval_pScale_add (c₁ c₂ : ℕ) (p : PolyBound) (M : ℕ) :
    (c₁ + c₂) * p.eval M ≤ (pScale (c₁ + c₂) p).eval M :=
  le_eval_pScale (c₁ + c₂) p M

/-- Bounds `coreC` by `(PolyBound.const coreC).eval M`. -/
theorem coreC_le_const (M : ℕ) : coreC ≤ (PolyBound.const coreC).eval M := by
  rw [PolyBound.eval_const]
  exact Nat.le_succ coreC

/-- Bounds `M` by `PolyBound.id.eval M`. -/
theorem nat_le_id (M : ℕ) : M ≤ PolyBound.id.eval M := by
  rw [PolyBound.eval_id]
  exact Nat.le_succ M

/-- Combines two linear upper bounds on a common variable `B`. -/
theorem le_lin_add {a₁ b₁ a₂ b₂ S₁ S₂ K₁ K₂ B : ℕ}
    (h1 : a₁ * B + b₁ ≤ S₁ * B + K₁) (h2 : a₂ * B + b₂ ≤ S₂ * B + K₂) :
    (a₁ * B + b₁) + (a₂ * B + b₂) ≤ (S₁ + S₂) * B + (K₁ + K₂) := by
  rw [Nat.add_mul]
  have ha := Nat.add_le_add h1 h2
  omega

/-- Scales and shifts a linear upper bound `a * B + b ≤ S * B + K`. -/
theorem le_lin_comb {c a b d S K B : ℕ}
    (ha : a ≤ S) (hb : b ≤ K) :
    c * (a * B + b) + d ≤ (c * S) * B + (c * K + d) := by
  have h1 : a * B + b ≤ S * B + K := Nat.add_le_add (Nat.mul_le_mul_right B ha) hb
  have h2 : c * (a * B + b) ≤ c * (S * B + K) := Nat.mul_le_mul_left c h1
  have heq : c * (S * B + K) + d = (c * S) * B + (c * K + d) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right h2 d) (Nat.le_of_eq heq)

/-- Derives `muxF c φ φ ↔ φ` in `EF0` for any selector `c` and branch `φ`. -/
def efMuxSame {M : ℕ} (hyps : List (FregeFormula M)) (c φ : FregeFormula M) :
    EF0 hyps (fregeIff (muxF c φ φ) φ) (2 * coreC) :=
  let σ : Fin 2 → FregeFormula M := Fin.cases c (Fin.cases φ Fin.elim0)
  EF0.inst hyps (fregeIff (muxF c φ φ) φ) schMuxSame σ rfl

/-- Zero-padding `vecPadF u j` evaluates to `FregeFormula.falsum` for `j ≥ w`. -/
theorem vecPadF_eq_falsum {M w : ℕ} (u : Fin w → FregeFormula M) {j : ℕ}
    (hj : w ≤ j) : vecPadF u j = FregeFormula.falsum := by
  dsimp only [vecPadF]
  exact dite_eq_right (Nat.not_lt_of_ge hj)

/-- Two formula vectors agreeing on `vecPadF` up to width `w₁ ≥ w₂` agree everywhere. -/
theorem vecPadF_eq_of_eq_vecPadF {M w₁ w₂ : ℕ}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M)
    (h1 : ∀ j : Fin w₁, u j = vecPadF v j.val) (h2 : w₂ ≤ w₁) (r : ℕ) :
    vecPadF u r = vecPadF v r := by
  by_cases hr : r < w₁
  · dsimp only [vecPadF]
    rw [dite_eq_left hr, h1 ⟨r, hr⟩]
    rfl
  · have hge1 : w₁ ≤ r := Nat.le_of_not_lt hr
    have hge2 : w₂ ≤ r := Nat.le_trans h2 hge1
    rw [vecPadF_eq_falsum u hge1, vecPadF_eq_falsum v hge2]

private theorem vecPadF_eq_of_eq_vecPadF_shift1 {M w : ℕ}
    (u : Fin (w + 1) → FregeFormula M) (v : Fin w → FregeFormula M)
    (h1 : ∀ j : Fin (w + 1), u j = vecPadF v (j.val + 1)) (r : ℕ) :
    vecPadF u r = vecPadF v (r + 1) := by
  by_cases hr : r < w + 1
  · dsimp only [vecPadF]
    rw [dite_eq_left hr, h1 ⟨r, hr⟩]
    rfl
  · have hge1 : w + 1 ≤ r := Nat.le_of_not_lt hr
    have hge2 : w ≤ r + 1 := by omega
    rw [vecPadF_eq_falsum u hge1, vecPadF_eq_falsum v hge2]

/-- Characterizes `vecPadF` on a bit vector shifted left by one bit with low bit `bit0`. -/
theorem vecPadF_eq_of_s0 {M n w : ℕ} (bit0 : FregeFormula M)
    (u : Fin n → FregeFormula M) (v : Fin w → FregeFormula M) (hn : n = w + 1)
    (h0 : u ⟨0, by omega⟩ = bit0)
    (hsucc : ∀ r : Fin w, u ⟨r.val + 1, by omega⟩ = vecPadF v r.val) (r : ℕ) :
    vecPadF u r = match r with | 0 => bit0 | r' + 1 => vecPadF v r' := by
  cases r with
  | zero =>
      dsimp only [vecPadF]
      rw [dite_eq_left (by omega : 0 < n), h0]
  | succ r' =>
      by_cases hr : r' < w
      · dsimp only [vecPadF]
        rw [dite_eq_left (by omega : r' + 1 < n)]
        simpa [vecPadF, hr] using hsucc ⟨r', hr⟩
      · have hge : w ≤ r' := Nat.le_of_not_lt hr
        dsimp only
        rw [vecPadF_eq_falsum u (by omega : n ≤ r' + 1), vecPadF_eq_falsum v hge]

/-- Extracting argument `0` from `packVecsF (consVec v vs)` recovers `v`. -/
theorem argVecF_consVec_zero {M m w : ℕ}
    (v : Fin w → FregeFormula M) (vs : Fin m → Fin w → FregeFormula M) (r : Fin w) :
    argVecF (packVecsF (consVec v vs)) ⟨0, Nat.succ_pos m⟩ r = v r := by
  rw [argVecF_packVecsF]
  rfl

/-- Extracting argument `i.succ` from `packVecsF (consVec v vs)` recovers `vs i`. -/
theorem argVecF_consVec_succ {M m w : ℕ}
    (v : Fin w → FregeFormula M) (vs : Fin m → Fin w → FregeFormula M) (i : Fin m)
    (r : Fin w) : argVecF (packVecsF (consVec v vs)) i.succ r = vs i r := by
  rw [argVecF_packVecsF]
  rfl

/-- Every `smashBitF` output bit at index `j ≥ (w + 1)^2` is `FregeFormula.falsum`. -/
theorem smashBitF_ge_eq_falsum {M w : ℕ}
    (x y : Fin w → FregeFormula M) :
    ∀ cnt j : ℕ, cnt ≤ (w + 1) * (w + 1) → (w + 1) * (w + 1) ≤ j →
      smashBitF x y cnt j = FregeFormula.falsum
  | 0, _, _, _ => by
      dsimp only [smashBitF]
  | cnt + 1, j, hcnt, hj => by
      have ih := smashBitF_ge_eq_falsum x y cnt j (Nat.le_of_succ_le hcnt) hj
      have hcnt_lt : cnt < (w + 1) * (w + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcnt
      have hp : cnt / (w + 1) < w + 1 := Nat.div_lt_of_lt_mul hcnt_lt
      have hq : cnt % (w + 1) < w + 1 := Nat.mod_lt _ (Nat.succ_pos w)
      have hm := Nat.mul_le_mul (Nat.le_of_lt_succ hp) (Nat.le_of_lt_succ hq)
      have hsq : (w + 1) * (w + 1) = w * w + w + w + 1 := by
        rw [Nat.succ_mul, Nat.mul_succ]
        omega
      have hpq : (cnt / (w + 1)) * (cnt % (w + 1)) < (w + 1) * (w + 1) := by omega
      have hne : (cnt / (w + 1)) * (cnt % (w + 1)) ≠ j := Nat.ne_of_lt (Nat.lt_of_lt_of_le hpq hj)
      change (let p := cnt / (w + 1)
        let q := cnt % (w + 1)
        if p * q = j then
          fregeOr (smashBitF x y cnt j) (fregeAnd (oneHotF x p) (oneHotF y q))
        else smashBitF x y cnt j) = FregeFormula.falsum
      dsimp only
      rw [ite_eq_right hne]
      exact ih

/-- Zero-padding the `(w + 1)^2`-bit `smashBitF` vector agrees with `smashBitF` at all `j`. -/
theorem vecPadF_smashBitF {M w : ℕ}
    (x y : Fin w → FregeFormula M) (j : ℕ) :
    vecPadF (fun r : Fin ((w + 1) * (w + 1)) => smashBitF x y ((w + 1) * (w + 1)) r.val) j =
      smashBitF x y ((w + 1) * (w + 1)) j := by
  by_cases hj : j < (w + 1) * (w + 1)
  · dsimp only [vecPadF]
    rw [dite_eq_left hj]
  · have hge : (w + 1) * (w + 1) ≤ j := Nat.le_of_not_lt hj
    rw [vecPadF_eq_falsum _ hge, smashBitF_ge_eq_falsum x y _ j (Nat.le_refl _) hge]

/-- Chains `n` implication steps `P j → P (j + 1)` in `EF0` with additive size cost. -/
def efChainImp {M : ℕ} {hyps : List (FregeFormula M)} :
    (n : ℕ) → (P : Fin (n + 1) → FregeFormula M) → {B0 Bstep : ℕ} →
      EF0 hyps (P 0) B0 →
      (∀ j : Fin n, EF0 hyps ((P j.castSucc).imp (P j.succ)) Bstep) →
      EF0 hyps (P ⟨n, Nat.lt_succ_self n⟩) (B0 + n * (Bstep + 1))
  | 0, _, _, _, hbase, _ => EF0.le (by omega) hbase
  | n + 1, P, B0, Bstep, hbase, hstep =>
      let ih := efChainImp n (fun j => P j.castSucc) hbase (fun j => hstep j.castSucc)
      let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let d := EF0.mp ih (hstep jn)
      EF0.le (by
        have heq : B0 + n * (Bstep + 1) + Bstep + 1 = B0 + (n + 1) * (Bstep + 1) := by
          rw [Nat.succ_mul]
          omega
        exact Nat.le_of_eq heq) d

/--
Derives a conjunction of propositional implications over a finite index range from a list
of individual derivations, paying only the sum of their individual bounds.
-/
private def efEqFormulaOfPadCongr {M w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    {u : Fin w₁ → FregeFormula M} {v : Fin w₂ → FregeFormula M} {B : ℕ}
    (hpad : ∀ j : ℕ, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF u j) (vecPadF v j)) B) :
    EF0 hyps (vecEqFormula u v) (max w₁ w₂ * (B + 4 * coreC) + coreC) :=
  EF0.vecEqFormula_of_padEq hpad

/--
Packs the gate-level equivalences extracted from a single stage of a `lrn` recursion circuit.
-/
structure LrnStageEFData {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    (hyps : List (FregeFormula M)) (st : LrnStageLayout)
    (xF : Fin w → FregeFormula M) (ysF : Fin k → Fin w → FregeFormula M)
    (shift : ℕ) (s0 sPrev sCur : Fin Wout → FregeFormula M)
    (g : ℕ → FregeFormula M) where
  -- Wire assignment for the shifted prefix `x / 2^shift`.
  prefF : Fin w → FregeFormula M := shiftVecF xF shift
  -- Packed input wires for the step circuits `(prefF, sPrev, ysF)`.
  stInF : Fin ((k + 2) * Wst) → FregeFormula M :=
    packVecsF (consVec (fun r => vecPadF prefF r.val)
      (consVec (fun r => vecPadF sPrev r.val) fun i r => vecPadF (ysF i) r.val))
  -- Packed input wires for the bound circuit `(prefF, ysF)`.
  bndInF : Fin ((k + 1) * w) → FregeFormula M := packVecsF (consVec prefF ysF)
  -- Non-zero test wire for the shifted prefix `x / 2^shift`.
  nzBit : FregeFormula M :=
    outVecF (nzCircuit w).1 prefF (fun v => g (st.offNz + v.val))
      (fun idx => g (st.offNz + w + idx)) ⟨0, Nat.one_pos⟩
  -- Output vector of the even-step circuit.
  st0Out : Fin Wst0 → FregeFormula M :=
    outVecF C_st0 stInF (fun v => g (st.offSt0 + v.val))
      (fun idx => g (st.offSt0 + (k + 2) * Wst + idx))
  -- Output vector of the odd-step circuit.
  st1Out : Fin Wst1 → FregeFormula M :=
    outVecF C_st1 stInF (fun v => g (st.offSt1 + v.val))
      (fun idx => g (st.offSt1 + (k + 2) * Wst + idx))
  -- Output vector of the bounding circuit.
  bndOut : Fin Wbnd → FregeFormula M :=
    outVecF C_bnd bndInF (fun v => g (st.offBnd + v.val))
      (fun idx => g (st.offBnd + (k + 1) * w + idx))
  -- Raw multiplexer output selecting between `st1Out` and `st0Out`.
  rawOut : Fin (max Wst0 Wst1) → FregeFormula M
  -- Comparison wire checking `rawOut ≤ bndOut`.
  leBit : FregeFormula M
  -- Truncated minimum `min(rawOut, bndOut)` wires.
  minOut : Fin Wout → FregeFormula M
  -- `nzBit ↔ vecDisjF prefF w`.
  nz_iff : EF0 hyps (fregeIff nzBit (vecDisjF prefF w)) ((w + 1) * (25 * coreC))
  -- `HasGates` witness for the even-step sub-circuit.
  has_st0 : HasGates hyps C_st0.gates stInF (fun v => g (st.offSt0 + v.val))
    (fun idx => g (st.offSt0 + (k + 2) * Wst + idx))
  -- `HasGates` witness for the odd-step sub-circuit.
  has_st1 : HasGates hyps C_st1.gates stInF (fun v => g (st.offSt1 + v.val))
    (fun idx => g (st.offSt1 + (k + 2) * Wst + idx))
  -- `HasGates` witness for the bound sub-circuit.
  has_bnd : HasGates hyps C_bnd.gates bndInF (fun v => g (st.offBnd + v.val))
    (fun idx => g (st.offBnd + (k + 1) * w + idx))
  -- `rawOut r` selects `st1Out r` when bit `0` of `prefF` is true, else `st0Out r`.
  raw_iff : ∀ r : Fin (max Wst0 Wst1),
    EF0 hyps (fregeIff (rawOut r)
      (muxF (vecPadF prefF 0) (vecPadF st1Out r.val) (vecPadF st0Out r.val))) (50 * coreC)
  -- `leBit ↔ vecLeF rawOut bndOut (max (max Wst0 Wst1) Wbnd)`.
  le_iff : EF0 hyps (fregeIff leBit (vecLeF rawOut bndOut (max (max Wst0 Wst1) Wbnd)))
    ((max (max Wst0 Wst1) Wbnd + 1) * (200 * coreC))
  -- `minOut r` selects `rawOut r` when `leBit` is true, else `bndOut r`.
  min_iff : ∀ r : Fin Wout,
    EF0 hyps (fregeIff (minOut r)
      (muxF leBit (vecPadF rawOut r.val) (vecPadF bndOut r.val))) (50 * coreC)
  -- `sCur r` selects `minOut r` when `nzBit` is true, else `s0 r`.
  cur_iff : ∀ r : Fin Wout,
    EF0 hyps (fregeIff (sCur r) (muxF nzBit (minOut r) (s0 r))) (50 * coreC)

/--
Extracts `LrnStageEFData` from a `LrnStageHasGates` hypothesis.
-/
def LrnStageHasGates.efData {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    {C_st0 : MultiCircuit ((k + 2) * Wst) Wst0}
    {C_st1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {C_bnd : MultiCircuit ((k + 1) * w) Wbnd}
    {hyps : List (FregeFormula M)} {st : LrnStageLayout}
    {xF : Fin w → FregeFormula M} {ysF : Fin k → Fin w → FregeFormula M}
    {shift : ℕ} {s0 sPrev sCur : Fin Wout → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (h : LrnStageHasGates C_st0 C_st1 C_bnd hyps st xF ysF shift s0 sPrev sCur g) :
    LrnStageEFData C_st0 C_st1 C_bnd hyps st xF ysF shift s0 sPrev sCur g :=
  let Wraw := max Wst0 Wst1
  let prefF := shiftVecF xF shift
  let stInF := packVecsF (consVec (fun r => vecPadF prefF r.val)
    (consVec (fun r => vecPadF sPrev r.val) fun i r => vecPadF (ysF i) r.val))
  let bndInF := packVecsF (consVec prefF ysF)
  let nzBit := outVecF (nzCircuit w).1 prefF (fun v => g (st.offNz + v.val))
    (fun idx => g (st.offNz + w + idx)) ⟨0, Nat.one_pos⟩
  let st0Out := outVecF C_st0 stInF (fun v => g (st.offSt0 + v.val))
    (fun idx => g (st.offSt0 + (k + 2) * Wst + idx))
  let st1Out := outVecF C_st1 stInF (fun v => g (st.offSt1 + v.val))
    (fun idx => g (st.offSt1 + (k + 2) * Wst + idx))
  let bndOut := outVecF C_bnd bndInF (fun v => g (st.offBnd + v.val))
    (fun idx => g (st.offBnd + (k + 1) * w + idx))
  let mxRawIn : Fin (1 + Wraw + Wraw) → FregeFormula M := fun idx =>
    if idx.val = 0 then vecPadF prefF 0
    else if idx.val < 1 + Wraw then vecPadF st1Out (idx.val - 1)
    else vecPadF st0Out (idx.val - (1 + Wraw))
  let rawOut := outVecF (muxVecCircuit Wraw).1 mxRawIn (fun v => g (st.offMuxRaw + v.val))
    (fun idx => g (st.offMuxRaw + (1 + Wraw + Wraw) + idx))
  let leIn : Fin (Wraw + Wbnd) → FregeFormula M := fun idx =>
    if hlt : idx.val < Wraw then rawOut ⟨idx.val, hlt⟩ else bndOut ⟨idx.val - Wraw, by omega⟩
  let leBit := outVecF (vecLeCircuit Wraw Wbnd).1 leIn (fun v => g (st.offLe + v.val))
    (fun idx => g (st.offLe + (Wraw + Wbnd) + idx)) ⟨0, Nat.one_pos⟩
  let mxMinIn : Fin (1 + Wout + Wout) → FregeFormula M := fun idx =>
    if idx.val = 0 then leBit
    else if idx.val < 1 + Wout then vecPadF rawOut (idx.val - 1)
    else vecPadF bndOut (idx.val - (1 + Wout))
  let minOut := outVecF (muxVecCircuit Wout).1 mxMinIn (fun v => g (st.offMuxMin + v.val))
    (fun idx => g (st.offMuxMin + (1 + Wout + Wout) + idx))
  let mxNzIn : Fin (1 + Wout + Wout) → FregeFormula M := fun idx =>
    if h0 : idx.val = 0 then nzBit
    else if h1 : idx.val < 1 + Wout then minOut ⟨idx.val - 1, by
      have hi := idx.isLt
      omega⟩
    else s0 ⟨idx.val - (1 + Wout), by
      have hi := idx.isLt
      omega⟩
  { rawOut := rawOut
    leBit := leBit
    minOut := minOut
    nz_iff := (nzCircuit w).2.2 h.1
    has_st0 := h.2.1
    has_st1 := h.2.2.1
    has_bnd := h.2.2.2.1
    raw_iff := fun r => by
      have d := (muxVecCircuit Wraw).2.2 h.2.2.2.2.1 r
      refine EF0.retype _ d ?_
      change fregeIff (rawOut r) (muxF (mxRawIn ⟨0, by omega⟩) (mxRawIn ⟨1 + r.val, by
          have := r.isLt; omega⟩) (mxRawIn ⟨1 + Wraw + r.val, by have := r.isLt; omega⟩)) =
        fregeIff (rawOut r) (muxF (vecPadF prefF 0) (vecPadF st1Out r.val) (vecPadF st0Out r.val))
      have hr : r.val < Wraw := r.isLt
      have h0 : (⟨0, by omega⟩ : Fin (1 + Wraw + Wraw)).val = 0 := rfl
      have h1a : (⟨1 + r.val, by omega⟩ : Fin (1 + Wraw + Wraw)).val ≠ 0 := by
        show 1 + r.val ≠ 0; omega
      have h1b : (⟨1 + r.val, by omega⟩ : Fin (1 + Wraw + Wraw)).val < 1 + Wraw := by
        show 1 + r.val < 1 + Wraw; omega
      have h2a : (⟨1 + Wraw + r.val, by omega⟩ : Fin (1 + Wraw + Wraw)).val ≠ 0 := by
        show 1 + Wraw + r.val ≠ 0; omega
      have h2b : ¬ (⟨1 + Wraw + r.val, by omega⟩ : Fin (1 + Wraw + Wraw)).val < 1 + Wraw := by
        show ¬ (1 + Wraw + r.val < 1 + Wraw); omega
      dsimp only [mxRawIn]
      rw [ite_eq_left h0, ite_eq_right h1a, ite_eq_left h1b, ite_eq_right h2a, ite_eq_right h2b]
      have hs1 : (⟨1 + r.val, by omega⟩ : Fin (1 + Wraw + Wraw)).val - 1 = r.val := by
        show 1 + r.val - 1 = r.val; omega
      have hs0 : (⟨1 + Wraw + r.val, by omega⟩ : Fin (1 + Wraw + Wraw)).val - (1 + Wraw) = r.val := by
        show 1 + Wraw + r.val - (1 + Wraw) = r.val; omega
      rw [hs1, hs0]
    le_iff := by
      have d := (vecLeCircuit Wraw Wbnd).2.2 h.2.2.2.2.2.1
      refine EF0.retype _ d ?_
      change fregeIff leBit (vecLeF (fun i => leIn ⟨i.val, by have := i.isLt; omega⟩)
          (fun i => leIn ⟨Wraw + i.val, by have := i.isLt; omega⟩) (max Wraw Wbnd)) =
        fregeIff leBit (vecLeF rawOut bndOut (max Wraw Wbnd))
      congr 1
      · congr 1
        · funext i
          dsimp only [leIn]
          exact dite_eq_left i.isLt
        · funext i
          dsimp only [leIn]
          have hnot : ¬ (⟨Wraw + i.val, by have := i.isLt; omega⟩ : Fin (Wraw + Wbnd)).val < Wraw := by
            show ¬ (Wraw + i.val < Wraw); omega
          rw [dite_eq_right hnot]
          exact congrArg bndOut (Fin.ext (by show Wraw + i.val - Wraw = i.val; omega))
    min_iff := fun r => by
      have d := (muxVecCircuit Wout).2.2 h.2.2.2.2.2.2.1 r
      refine EF0.retype _ d ?_
      change fregeIff (minOut r) (muxF (mxMinIn ⟨0, by omega⟩) (mxMinIn ⟨1 + r.val, by
          have := r.isLt; omega⟩) (mxMinIn ⟨1 + Wout + r.val, by have := r.isLt; omega⟩)) =
        fregeIff (minOut r) (muxF leBit (vecPadF rawOut r.val) (vecPadF bndOut r.val))
      have hr : r.val < Wout := r.isLt
      have h0 : (⟨0, by omega⟩ : Fin (1 + Wout + Wout)).val = 0 := rfl
      have h1a : (⟨1 + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val ≠ 0 := by
        show 1 + r.val ≠ 0; omega
      have h1b : (⟨1 + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val < 1 + Wout := by
        show 1 + r.val < 1 + Wout; omega
      have h2a : (⟨1 + Wout + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val ≠ 0 := by
        show 1 + Wout + r.val ≠ 0; omega
      have h2b : ¬ (⟨1 + Wout + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val < 1 + Wout := by
        show ¬ (1 + Wout + r.val < 1 + Wout); omega
      dsimp only [mxMinIn]
      rw [ite_eq_left h0, ite_eq_right h1a, ite_eq_left h1b, ite_eq_right h2a, ite_eq_right h2b]
      have hs1 : (⟨1 + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val - 1 = r.val := by
        show 1 + r.val - 1 = r.val; omega
      have hs0 : (⟨1 + Wout + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val - (1 + Wout) = r.val := by
        show 1 + Wout + r.val - (1 + Wout) = r.val; omega
      rw [hs1, hs0]
    cur_iff := fun r => by
      have d := (muxVecCircuit Wout).2.2 h.2.2.2.2.2.2.2.1 r
      have hcur := h.2.2.2.2.2.2.2.2 r
      refine EF0.retype _ d ?_
      change fregeIff _ (muxF (mxNzIn ⟨0, by omega⟩) (mxNzIn ⟨1 + r.val, by
          have := r.isLt; omega⟩) (mxNzIn ⟨1 + Wout + r.val, by have := r.isLt; omega⟩)) =
        fregeIff (sCur r) (muxF nzBit (minOut r) (s0 r))
      rw [← hcur]
      have hr : r.val < Wout := r.isLt
      have h0 : (⟨0, by omega⟩ : Fin (1 + Wout + Wout)).val = 0 := rfl
      have h1a : (⟨1 + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val ≠ 0 := by
        show 1 + r.val ≠ 0; omega
      have h1b : (⟨1 + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val < 1 + Wout := by
        show 1 + r.val < 1 + Wout; omega
      have h2a : (⟨1 + Wout + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val ≠ 0 := by
        show 1 + Wout + r.val ≠ 0; omega
      have h2b : ¬ (⟨1 + Wout + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val < 1 + Wout := by
        show ¬ (1 + Wout + r.val < 1 + Wout); omega
      dsimp only [mxNzIn]
      rw [dite_eq_left h0, dite_eq_right h1a, dite_eq_left h1b, dite_eq_right h2a, dite_eq_right h2b]
      have hs1 : (⟨1 + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val - 1 = r.val := by
        show 1 + r.val - 1 = r.val; omega
      have hs0 : (⟨1 + Wout + r.val, by omega⟩ : Fin (1 + Wout + Wout)).val - (1 + Wout) = r.val := by
        show 1 + Wout + r.val - (1 + Wout) = r.val; omega
      congr 1
      · congr 1
        · exact congrArg minOut (Fin.ext hs1)
        · exact congrArg s0 (Fin.ext hs0) }

/--
Shows that a `lrn` stage reduces to its base output `s0` whenever its shifted prefix is zero.
-/
def LrnStageEFData.cur_eq_s0_of_nzFalse {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    {C_st0 : MultiCircuit ((k + 2) * Wst) Wst0}
    {C_st1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {C_bnd : MultiCircuit ((k + 1) * w) Wbnd}
    {hyps : List (FregeFormula M)} {st : LrnStageLayout}
    {xF : Fin w → FregeFormula M} {ysF : Fin k → Fin w → FregeFormula M}
    {shift : ℕ} {s0 sPrev sCur : Fin Wout → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (ed : LrnStageEFData C_st0 C_st1 C_bnd hyps st xF ysF shift s0 sPrev sCur g)
    {b : ℕ} (hnz0 : EF0 hyps (vecDisjF ed.prefF w).neg b) (r : Fin Wout) :
    EF0 hyps (fregeIff (sCur r) (s0 r)) (b + (w + 1) * (25 * coreC) + 60 * coreC + 10) :=
  let hneg := EF0.mp hnz0 (EF0.impContra (EF0.andElimL ed.nz_iff))
  let hmux := EF0.muxFalse (ed.minOut r) (s0 r) hneg
  EF0.le (by have hc := coreC_ge; omega) (EF0.iffTrans (ed.cur_iff r) hmux)

private def schVecLeZeroRecF : FregeFormula 3 :=
  (FregeFormula.var ⟨1, by decide⟩).neg.imp
    ((fregeOr
        (fregeAnd (FregeFormula.var ⟨0, by decide⟩).neg (FregeFormula.var ⟨1, by decide⟩))
        (fregeAnd
          (fregeIff (FregeFormula.var ⟨0, by decide⟩) (FregeFormula.var ⟨1, by decide⟩))
          (FregeFormula.var ⟨2, by decide⟩))).imp
      (FregeFormula.var ⟨2, by decide⟩))

private def schVecLeZeroRec : EF0 [] schVecLeZeroRecF (2 * coreC) :=
  EF0.le (by decide) (ttComplete schVecLeZeroRecF (by decide))

private def schVecLeZeroBitF : FregeFormula 3 :=
  (FregeFormula.var ⟨1, by decide⟩).neg.imp
    ((fregeOr
        (fregeAnd (FregeFormula.var ⟨0, by decide⟩).neg (FregeFormula.var ⟨1, by decide⟩))
        (fregeAnd
          (fregeIff (FregeFormula.var ⟨0, by decide⟩) (FregeFormula.var ⟨1, by decide⟩))
          (FregeFormula.var ⟨2, by decide⟩))).imp
      (FregeFormula.var ⟨0, by decide⟩).neg)

private def schVecLeZeroBit : EF0 [] schVecLeZeroBitF (2 * coreC) :=
  EF0.le (by decide) (ttComplete schVecLeZeroBitF (by decide))

private def schMuxBotZeroF : FregeFormula 4 :=
  (fregeIff (FregeFormula.var ⟨0, by decide⟩)
      (muxF (FregeFormula.var ⟨1, by decide⟩) (FregeFormula.var ⟨2, by decide⟩)
        (FregeFormula.var ⟨3, by decide⟩))).imp
    (((FregeFormula.var ⟨1, by decide⟩).imp (FregeFormula.var ⟨2, by decide⟩).neg).imp
      ((FregeFormula.var ⟨3, by decide⟩).neg.imp (FregeFormula.var ⟨0, by decide⟩).neg))

private def schMuxBotZero : EF0 [] schMuxBotZeroF (6 * coreC) :=
  EF0.le (by decide) (ttComplete schMuxBotZeroF (by decide))

private def schMuxBothZeroF : FregeFormula 4 :=
  (fregeIff (FregeFormula.var ⟨0, by decide⟩)
      (muxF (FregeFormula.var ⟨1, by decide⟩) (FregeFormula.var ⟨2, by decide⟩)
        (FregeFormula.var ⟨3, by decide⟩))).imp
    ((FregeFormula.var ⟨2, by decide⟩).neg.imp
      ((FregeFormula.var ⟨3, by decide⟩).neg.imp (FregeFormula.var ⟨0, by decide⟩).neg))

private def schMuxBothZero : EF0 [] schMuxBothZeroF (6 * coreC) :=
  EF0.le (by decide) (ttComplete schMuxBothZeroF (by decide))

private theorem vecLeF_succ {M w₁ w₂ : ℕ}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) (k : ℕ) :
    vecLeF u v (k + 1) =
      fregeOr (fregeAnd (vecPadF u k).neg (vecPadF v k))
        (fregeAnd (fregeIff (vecPadF u k) (vecPadF v k)) (vecLeF u v k)) := by
  rfl

/--
If an upper-bit comparison `vecLeF u v (W + r)` holds while all bits of `v` at indices `≥ W`
vanish, then `vecLeF u v W` holds and every bit of `u` in `[W, W + r)` vanishes.
-/
private def efVecLeZeroAboveAux {M w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M)
    (W : ℕ) {B_v : ℕ}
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
      let ih := efVecLeZeroAboveAux u v W hzero r
      let hvBot := EF0.iffBotE (hzero (W + r) (Nat.le_add_right W r))
      let σ : Fin 3 → FregeFormula M :=
        Fin.cases (vecPadF u (W + r))
          (Fin.cases (vecPadF v (W + r)) (Fin.cases (vecLeF u v (W + r)) Fin.elim0))
      let dRec0 := EF0.mp hvBot
        (EF0.inst hyps
          ((vecPadF v (W + r)).neg.imp ((vecLeF u v (W + (r + 1))).imp (vecLeF u v (W + r))))
          schVecLeZeroRec σ (by rw [← Nat.add_assoc, vecLeF_succ]; rfl))
      let dBit0 := EF0.mp hvBot
        (EF0.inst hyps
          ((vecPadF v (W + r)).neg.imp ((vecLeF u v (W + (r + 1))).imp (vecPadF u (W + r)).neg))
          schVecLeZeroBit σ (by rw [← Nat.add_assoc, vecLeF_succ]; rfl))
      let dRec := EF0.impTrans dRec0 ih.1
      have hmul :
          (r + 1) * (B_v + 8 * coreC + 8) =
            r * (B_v + 8 * coreC + 8) + (B_v + 8 * coreC + 8) := by
        rw [Nat.succ_mul r _]
      have hBnd :
          (B_v + coreC + 1 + 2 * coreC + 1) + (r * (B_v + 8 * coreC + 8) + 5) + 2 * coreC + 2 ≤
          (r + 1) * (B_v + 8 * coreC + 8) + 5 := by
        have hc := coreC_ge
        omega
      ⟨EF0.le hBnd dRec,
       fun j hWj hj =>
         if hjk : j = W + r then
           EF0.le (by
             have hc := coreC_ge
             omega) (EF0.retype ((vecLeF u v (W + (r + 1))).imp (vecPadF u j).neg)
               dBit0 (by subst hjk; rfl))
         else
           let dBit := EF0.impTrans dRec0 (ih.2 j hWj (by omega))
           EF0.le hBnd dBit⟩

private def efVecLeZeroAbove {M w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M)
    (W : ℕ) {B_v : ℕ}
    (hzero : ∀ j : ℕ, W ≤ j → EF0 hyps (fregeIff (vecPadF v j) FregeFormula.falsum) B_v)
    (k : ℕ) (hWk : W ≤ k) :
    EF0 hyps ((vecLeF u v k).imp (vecLeF u v W)) ((k - W) * (B_v + 8 * coreC + 8) + 5) ×'
    ∀ j : ℕ, W ≤ j → j < k →
      EF0 hyps ((vecLeF u v k).imp (vecPadF u j).neg) ((k - W) * (B_v + 8 * coreC + 8) + 5) :=
  let d := efVecLeZeroAboveAux u v W hzero (k - W)
  ⟨EF0.retype ((vecLeF u v k).imp (vecLeF u v W)) d.1 (by rw [Nat.add_sub_of_le hWk]),
   fun j hWj hj =>
     EF0.retype ((vecLeF u v k).imp (vecPadF u j).neg)
       (d.2 j hWj (by omega)) (by rw [Nat.add_sub_of_le hWk])⟩

/--
Derives `sCur r ↔ minOut r` when the prefix non-zero test `vecDisjF prefF w` holds.
-/
def LrnStageEFData.cur_eq_min_of_nzTrue {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    {C_st0 : MultiCircuit ((k + 2) * Wst) Wst0}
    {C_st1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {C_bnd : MultiCircuit ((k + 1) * w) Wbnd}
    {hyps : List (FregeFormula M)} {st : LrnStageLayout}
    {xF : Fin w → FregeFormula M} {ysF : Fin k → Fin w → FregeFormula M}
    {shift : ℕ} {s0 sPrev sCur : Fin Wout → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (ed : LrnStageEFData C_st0 C_st1 C_bnd hyps st xF ysF shift s0 sPrev sCur g)
    {b : ℕ} (hnz1 : EF0 hyps (vecDisjF ed.prefF w) b) (r : Fin Wout) :
    EF0 hyps (fregeIff (sCur r) (ed.minOut r)) (b + (w + 1) * (25 * coreC) + 60 * coreC + 10) :=
  let hpos := EF0.iffMPR ed.nz_iff hnz1
  let hmux := EF0.muxTrue (ed.minOut r) (s0 r) hpos
  EF0.le (by have hc := coreC_ge; omega) (EF0.iffTrans (ed.cur_iff r) hmux)

/--
Derives `rawOut r ↔ vecPadF st0Out r` when bit `0` of the shifted prefix is false.
-/
def LrnStageEFData.raw_eq_st0_of_lsbFalse {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    {C_st0 : MultiCircuit ((k + 2) * Wst) Wst0}
    {C_st1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {C_bnd : MultiCircuit ((k + 1) * w) Wbnd}
    {hyps : List (FregeFormula M)} {st : LrnStageLayout}
    {xF : Fin w → FregeFormula M} {ysF : Fin k → Fin w → FregeFormula M}
    {shift : ℕ} {s0 sPrev sCur : Fin Wout → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (ed : LrnStageEFData C_st0 C_st1 C_bnd hyps st xF ysF shift s0 sPrev sCur g)
    {b : ℕ} (hlsb0 : EF0 hyps (vecPadF ed.prefF 0).neg b) (r : Fin (max Wst0 Wst1)) :
    EF0 hyps (fregeIff (ed.rawOut r) (vecPadF ed.st0Out r.val)) (b + 55 * coreC + 5) :=
  let hmux := EF0.muxFalse (vecPadF ed.st1Out r.val) (vecPadF ed.st0Out r.val) hlsb0
  EF0.le (by omega) (EF0.iffTrans (ed.raw_iff r) hmux)

/--
Derives `rawOut r ↔ vecPadF st1Out r` when bit `0` of the shifted prefix is true.
-/
def LrnStageEFData.raw_eq_st1_of_lsbTrue {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    {C_st0 : MultiCircuit ((k + 2) * Wst) Wst0}
    {C_st1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {C_bnd : MultiCircuit ((k + 1) * w) Wbnd}
    {hyps : List (FregeFormula M)} {st : LrnStageLayout}
    {xF : Fin w → FregeFormula M} {ysF : Fin k → Fin w → FregeFormula M}
    {shift : ℕ} {s0 sPrev sCur : Fin Wout → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (ed : LrnStageEFData C_st0 C_st1 C_bnd hyps st xF ysF shift s0 sPrev sCur g)
    {b : ℕ} (hlsb1 : EF0 hyps (vecPadF ed.prefF 0) b) (r : Fin (max Wst0 Wst1)) :
    EF0 hyps (fregeIff (ed.rawOut r) (vecPadF ed.st1Out r.val)) (b + 55 * coreC + 5) :=
  let hmux := EF0.muxTrue (vecPadF ed.st1Out r.val) (vecPadF ed.st0Out r.val) hlsb1
  EF0.le (by omega) (EF0.iffTrans (ed.raw_iff r) hmux)

private def efLrnStageRawCongrPad {k₁ k₂ w₁ w₂ Wst₁ Wst₂ Wst0₁ Wst1₁ Wst0₂ Wst1₂ Wbnd₁ Wbnd₂ Wout₁ Wout₂ M : ℕ}
    {C0₁ : MultiCircuit ((k₁ + 2) * Wst₁) Wst0₁}
    {C1₁ : MultiCircuit ((k₁ + 2) * Wst₁) Wst1₁}
    {Cb₁ : MultiCircuit ((k₁ + 1) * w₁) Wbnd₁}
    {C0₂ : MultiCircuit ((k₂ + 2) * Wst₂) Wst0₂}
    {C1₂ : MultiCircuit ((k₂ + 2) * Wst₂) Wst1₂}
    {Cb₂ : MultiCircuit ((k₂ + 1) * w₂) Wbnd₂}
    {hyps : List (FregeFormula M)} {st₁ st₂ : LrnStageLayout}
    {x₁ : Fin w₁ → FregeFormula M} {ys₁ : Fin k₁ → Fin w₁ → FregeFormula M}
    {x₂ : Fin w₂ → FregeFormula M} {ys₂ : Fin k₂ → Fin w₂ → FregeFormula M}
    {sh₁ sh₂ : ℕ} {s0₁ sP₁ sC₁ : Fin Wout₁ → FregeFormula M}
    {s0₂ sP₂ sC₂ : Fin Wout₂ → FregeFormula M}
    {g₁ g₂ : ℕ → FregeFormula M}
    (ed₁ : LrnStageEFData C0₁ C1₁ Cb₁ hyps st₁ x₁ ys₁ sh₁ s0₁ sP₁ sC₁ g₁)
    (ed₂ : LrnStageEFData C0₂ C1₂ Cb₂ hyps st₂ x₂ ys₂ sh₂ s0₂ sP₂ sC₂ g₂)
    {B_lsb B_st0 B_st1 : ℕ}
    (hlsb : EF0 hyps (fregeIff (vecPadF ed₁.prefF 0) (vecPadF ed₂.prefF 0)) B_lsb)
    (hst0 : ∀ j : ℕ, j < max Wst0₁ Wst0₂ →
      EF0 hyps (fregeIff (vecPadF ed₁.st0Out j) (vecPadF ed₂.st0Out j)) B_st0)
    (hst1 : ∀ j : ℕ, j < max Wst1₁ Wst1₂ →
      EF0 hyps (fregeIff (vecPadF ed₁.st1Out j) (vecPadF ed₂.st1Out j)) B_st1)
    (j : ℕ) :
    EF0 hyps (fregeIff (vecPadF ed₁.rawOut j) (vecPadF ed₂.rawOut j))
      (2 * B_lsb + B_st1 + B_st0 + 190 * coreC + 30) :=
  let side1 : EF0 hyps (fregeIff (vecPadF ed₁.rawOut j)
      (muxF (vecPadF ed₁.prefF 0) (vecPadF ed₁.st1Out j) (vecPadF ed₁.st0Out j))) (53 * coreC) :=
    if hr : j < max Wst0₁ Wst1₁ then
      EF0.le (by have hc := coreC_ge; omega) (EF0.retype _ (ed₁.raw_iff ⟨j, hr⟩) (by
        dsimp only [vecPadF]
        rw [dite_eq_left hr]))
    else
      let hge : max Wst0₁ Wst1₁ ≤ j := Nat.le_of_not_lt hr
      let hs1 : vecPadF ed₁.st1Out j = FregeFormula.falsum :=
        vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_right _ _) hge)
      let hs0 : vecPadF ed₁.st0Out j = FregeFormula.falsum :=
        vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_left _ _) hge)
      EF0.le (by have hc := coreC_ge; omega) (EF0.retype _
        (EF0.iffSymm (efMuxSame hyps (vecPadF ed₁.prefF 0) FregeFormula.falsum))
        (by rw [vecPadF_eq_falsum _ hge, hs1, hs0]))
  let side2 : EF0 hyps (fregeIff (vecPadF ed₂.rawOut j)
      (muxF (vecPadF ed₂.prefF 0) (vecPadF ed₂.st1Out j) (vecPadF ed₂.st0Out j))) (53 * coreC) :=
    if hr : j < max Wst0₂ Wst1₂ then
      EF0.le (by have hc := coreC_ge; omega) (EF0.retype _ (ed₂.raw_iff ⟨j, hr⟩) (by
        dsimp only [vecPadF]
        rw [dite_eq_left hr]))
    else
      let hge : max Wst0₂ Wst1₂ ≤ j := Nat.le_of_not_lt hr
      let hs1 : vecPadF ed₂.st1Out j = FregeFormula.falsum :=
        vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_right _ _) hge)
      let hs0 : vecPadF ed₂.st0Out j = FregeFormula.falsum :=
        vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_left _ _) hge)
      EF0.le (by have hc := coreC_ge; omega) (EF0.retype _
        (EF0.iffSymm (efMuxSame hyps (vecPadF ed₂.prefF 0) FregeFormula.falsum))
        (by rw [vecPadF_eq_falsum _ hge, hs1, hs0]))
  let he1 : EF0 hyps (fregeIff (vecPadF ed₁.st1Out j) (vecPadF ed₂.st1Out j)) (B_st1 + coreC) :=
    if hj1 : j < max Wst1₁ Wst1₂ then EF0.le (by omega) (hst1 j hj1)
    else
      let hge := Nat.le_of_not_lt hj1
      EF0.le (by omega) (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
        rw [vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_left _ _) hge),
          vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_right _ _) hge)]))
  let he0 : EF0 hyps (fregeIff (vecPadF ed₁.st0Out j) (vecPadF ed₂.st0Out j)) (B_st0 + coreC) :=
    if hj0 : j < max Wst0₁ Wst0₂ then EF0.le (by omega) (hst0 j hj0)
    else
      let hge := Nat.le_of_not_lt hj0
      EF0.le (by omega) (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
        rw [vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_left _ _) hge),
          vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_right _ _) hge)]))
  let hmux := EF0.muxCongr hlsb he1 he0
  let d12 := EF0.iffTrans side1 hmux
  let dAll := EF0.iffTrans d12 (EF0.iffSymm side2)
  EF0.le (by have hc := coreC_ge; omega) dAll

/--
Derives `vecEqFormula sCur₁ sCur₂` for two `lrn` stages given equivalence of their inputs
and `Wout₁ ≤ Wout₂`, `Wbnd₁ ≤ Wout₁`.
-/
def LrnStageEFData.congr {k₁ k₂ w₁ w₂ Wst₁ Wst₂ Wst0₁ Wst1₁ Wst0₂ Wst1₂ Wbnd₁ Wbnd₂ Wout₁ Wout₂ M : ℕ}
    {C0₁ : MultiCircuit ((k₁ + 2) * Wst₁) Wst0₁}
    {C1₁ : MultiCircuit ((k₁ + 2) * Wst₁) Wst1₁}
    {Cb₁ : MultiCircuit ((k₁ + 1) * w₁) Wbnd₁}
    {C0₂ : MultiCircuit ((k₂ + 2) * Wst₂) Wst0₂}
    {C1₂ : MultiCircuit ((k₂ + 2) * Wst₂) Wst1₂}
    {Cb₂ : MultiCircuit ((k₂ + 1) * w₂) Wbnd₂}
    {hyps : List (FregeFormula M)} {st₁ st₂ : LrnStageLayout}
    {x₁ : Fin w₁ → FregeFormula M} {ys₁ : Fin k₁ → Fin w₁ → FregeFormula M}
    {x₂ : Fin w₂ → FregeFormula M} {ys₂ : Fin k₂ → Fin w₂ → FregeFormula M}
    {sh₁ sh₂ : ℕ} {s0₁ sP₁ sC₁ : Fin Wout₁ → FregeFormula M}
    {s0₂ sP₂ sC₂ : Fin Wout₂ → FregeFormula M}
    {g₁ g₂ : ℕ → FregeFormula M}
    (ed₁ : LrnStageEFData C0₁ C1₁ Cb₁ hyps st₁ x₁ ys₁ sh₁ s0₁ sP₁ sC₁ g₁)
    (ed₂ : LrnStageEFData C0₂ C1₂ Cb₂ hyps st₂ x₂ ys₂ sh₂ s0₂ sP₂ sC₂ g₂)
    (hWout : Wout₁ ≤ Wout₂) (hWbnd : Wbnd₁ ≤ Wout₁)
    {B_pref B_st0 B_st1 B_bnd B_s0 : ℕ}
    (hpref : ∀ j : ℕ, j < max w₁ w₂ → EF0 hyps (fregeIff (vecPadF ed₁.prefF j) (vecPadF ed₂.prefF j)) B_pref)
    (hst0 : ∀ j : ℕ, j < max Wst0₁ Wst0₂ →
      EF0 hyps (fregeIff (vecPadF ed₁.st0Out j) (vecPadF ed₂.st0Out j)) B_st0)
    (hst1 : ∀ j : ℕ, j < max Wst1₁ Wst1₂ →
      EF0 hyps (fregeIff (vecPadF ed₁.st1Out j) (vecPadF ed₂.st1Out j)) B_st1)
    (hbnd : ∀ j : ℕ, j < max Wbnd₁ Wbnd₂ →
      EF0 hyps (fregeIff (vecPadF ed₁.bndOut j) (vecPadF ed₂.bndOut j)) B_bnd)
    (hs0 : ∀ j : ℕ, j < max Wout₁ Wout₂ →
      EF0 hyps (fregeIff (vecPadF s0₁ j) (vecPadF s0₂ j)) B_s0) :
    EF0 hyps (vecEqFormula sC₁ sC₂)
      (let WrawMax := max (max Wst0₁ Wst1₁) (max Wst0₂ Wst1₂)
       let Mle := max (WrawMax + max Wbnd₁ Wbnd₂) (max w₁ w₂)
       let B_lsb := B_pref + coreC
       let B_raw := 2 * B_lsb + B_st1 + B_st0 + 190 * coreC + 30
       let B_le := 2 * (WrawMax + max Wbnd₁ Wbnd₂ + 1) * (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
         (Mle + 1) * (400 * coreC) + 10 * coreC + 10
       let B_nz := (max w₁ w₂ + 1) * (B_pref + 95 * coreC + 15) +
         (max w₁ w₂ + 1) * (50 * coreC) + 10 * coreC + 10
       let B_bit := 2 * B_nz + 2 * B_le + (Mle + 1) * (B_bnd + 25 * coreC + 10) +
         B_raw + B_bnd + B_s0 + 350 * coreC + 80
       Wout₂ * (B_bit + 4 * coreC) + coreC) :=
  let Wraw₁ := max Wst0₁ Wst1₁
  let Wraw₂ := max Wst0₂ Wst1₂
  let WrawMax := max Wraw₁ Wraw₂
  let Mle := max (WrawMax + max Wbnd₁ Wbnd₂) (max w₁ w₂)
  let B_lsb := B_pref + coreC
  let B_raw := 2 * B_lsb + B_st1 + B_st0 + 190 * coreC + 30
  let B_le := 2 * (WrawMax + max Wbnd₁ Wbnd₂ + 1) * (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
    (Mle + 1) * (400 * coreC) + 10 * coreC + 10
  let B_nz := (max w₁ w₂ + 1) * (B_pref + 95 * coreC + 15) +
    (max w₁ w₂ + 1) * (50 * coreC) + 10 * coreC + 10
  let B_bit := 2 * B_nz + 2 * B_le + (Mle + 1) * (B_bnd + 25 * coreC + 10) +
    B_raw + B_bnd + B_s0 + 350 * coreC + 80
  let hlsb : EF0 hyps (fregeIff (vecPadF ed₁.prefF 0) (vecPadF ed₂.prefF 0)) B_lsb :=
    if hw0 : 0 < max w₁ w₂ then EF0.le (by omega) (hpref 0 hw0)
    else
      have hw1 : w₁ = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_max_left w₁ w₂) (by omega))
      have hw2 : w₂ = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_max_right w₁ w₂) (by omega))
      EF0.le (by omega) (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
        rw [vecPadF_eq_falsum _ (by omega), vecPadF_eq_falsum _ (by omega)]))
  let hdisj := EF0.vecDisjF_congr_wide hpref
  let hnz12 := EF0.iffTrans (EF0.iffTrans ed₁.nz_iff hdisj) (EF0.iffSymm ed₂.nz_iff)
  let hnz : EF0 hyps (fregeIff ed₁.nzBit ed₂.nzBit) B_nz := EF0.le (by
    have hm1 : (w₁ + 1) * (25 * coreC) ≤ (max w₁ w₂ + 1) * (25 * coreC) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_max_left w₁ w₂))
    have hm2 : (w₂ + 1) * (25 * coreC) ≤ (max w₁ w₂ + 1) * (25 * coreC) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_max_right w₁ w₂))
    have hsplit : (max w₁ w₂ + 1) * (50 * coreC) =
        (max w₁ w₂ + 1) * (25 * coreC) + (max w₁ w₂ + 1) * (25 * coreC) := by
      rw [← Nat.mul_add]
      rfl
    have hc := coreC_ge
    change _ ≤ B_nz
    dsimp only [B_nz]
    omega) hnz12
  let hraw := fun j => efLrnStageRawCongrPad ed₁ ed₂ hlsb hst0 hst1 j
  let hvecLe := EF0.vecLeF_congr_wide (fun j _ => hraw j) hbnd
  let hle12 := EF0.iffTrans (EF0.iffTrans ed₁.le_iff hvecLe) (EF0.iffSymm ed₂.le_iff)
  let hle : EF0 hyps (fregeIff ed₁.leBit ed₂.leBit) B_le := EF0.le (by
    have h1a : Wraw₁ ≤ Mle := Nat.le_trans (Nat.le_trans (Nat.le_max_left Wraw₁ Wraw₂)
      (Nat.le_add_right WrawMax (max Wbnd₁ Wbnd₂))) (Nat.le_max_left _ _)
    have h1b : Wbnd₁ ≤ Mle := Nat.le_trans (Nat.le_trans (Nat.le_max_left Wbnd₁ Wbnd₂)
      (Nat.le_add_left (max Wbnd₁ Wbnd₂) WrawMax)) (Nat.le_max_left _ _)
    have h2a : Wraw₂ ≤ Mle := Nat.le_trans (Nat.le_trans (Nat.le_max_right Wraw₁ Wraw₂)
      (Nat.le_add_right WrawMax (max Wbnd₁ Wbnd₂))) (Nat.le_max_left _ _)
    have h2b : Wbnd₂ ≤ Mle := Nat.le_trans (Nat.le_trans (Nat.le_max_right Wbnd₁ Wbnd₂)
      (Nat.le_add_left (max Wbnd₁ Wbnd₂) WrawMax)) (Nat.le_max_left _ _)
    have hmw1 : max Wraw₁ Wbnd₁ + 1 ≤ Mle + 1 := Nat.succ_le_succ (Nat.max_le.2 ⟨h1a, h1b⟩)
    have hmw2 : max Wraw₂ Wbnd₂ + 1 ≤ Mle + 1 := Nat.succ_le_succ (Nat.max_le.2 ⟨h2a, h2b⟩)
    have h1 := Nat.mul_le_mul_right (200 * coreC) hmw1
    have h2 := Nat.mul_le_mul_right (200 * coreC) hmw2
    have hsum1 : Wraw₁ + Wbnd₁ ≤ WrawMax + max Wbnd₁ Wbnd₂ :=
      Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hsum2 : Wraw₂ + Wbnd₂ ≤ WrawMax + max Wbnd₁ Wbnd₂ :=
      Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hsum : Wraw₁ + Wbnd₁ + Wraw₂ + Wbnd₂ + 1 ≤ 2 * (WrawMax + max Wbnd₁ Wbnd₂ + 1) := by
      omega
    have h3 := Nat.mul_le_mul_right (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) hsum
    have h400 : (Mle + 1) * (400 * coreC) =
        (Mle + 1) * (200 * coreC) + (Mle + 1) * (200 * coreC) := by
      rw [← Nat.mul_add]
      rfl
    have hc := coreC_ge
    change (max Wraw₁ Wbnd₁ + 1) * (200 * coreC) +
        (Wraw₁ + Wbnd₁ + Wraw₂ + Wbnd₂ + 1) * (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
        coreC + 2 + ((max Wraw₂ Wbnd₂ + 1) * (200 * coreC) + coreC + 1) + coreC + 2 ≤
      2 * (WrawMax + max Wbnd₁ Wbnd₂ + 1) * (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
        (Mle + 1) * (400 * coreC) + 10 * coreC + 10
    omega) hle12
  let hzero_bnd : ∀ r : ℕ, Wout₁ ≤ r →
      EF0 hyps (fregeIff (vecPadF ed₂.bndOut r) FregeFormula.falsum) (B_bnd + coreC + 1) :=
    fun r hr =>
      if hrm : r < max Wbnd₁ Wbnd₂ then
        let hr1 : Wbnd₁ ≤ r := Nat.le_trans hWbnd hr
        EF0.iffSymm (EF0.retype _ (hbnd r hrm) (by rw [vecPadF_eq_falsum _ hr1]))
      else
        let hr2 : Wbnd₂ ≤ r := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_not_lt hrm)
        EF0.le (by omega) (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum)
          (by rw [vecPadF_eq_falsum _ hr2]))
  let hbit : ∀ j : ℕ, j < max Wout₁ Wout₂ →
      EF0 hyps (fregeIff (vecPadF sC₁ j) (vecPadF sC₂ j)) B_bit := fun j hj =>
    let hj2 : j < Wout₂ := by
      have hmax : max Wout₁ Wout₂ = Wout₂ := max_eq_right hWout
      omega
    if hj1 : j < Wout₁ then
      let hbnd' : EF0 hyps (fregeIff (vecPadF ed₁.bndOut j) (vecPadF ed₂.bndOut j)) (B_bnd + coreC) :=
        if hjb : j < max Wbnd₁ Wbnd₂ then EF0.le (by omega) (hbnd j hjb)
        else
          let hge := Nat.le_of_not_lt hjb
          EF0.le (by omega) (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
            rw [vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_left _ _) hge),
              vecPadF_eq_falsum _ (Nat.le_trans (Nat.le_max_right _ _) hge)]))
      let hmuxMin := EF0.muxCongr hle (hraw j) hbnd'
      let hmin := EF0.iffTrans (EF0.iffTrans (ed₁.min_iff ⟨j, hj1⟩) hmuxMin)
        (EF0.iffSymm (ed₂.min_iff ⟨j, hj2⟩))
      let hs0j := EF0.retype _ (hs0 j hj) (by
        dsimp only [vecPadF]
        rw [dite_eq_left hj1, dite_eq_left hj2])
      let hcur := EF0.iffTrans (EF0.iffTrans (ed₁.cur_iff ⟨j, hj1⟩)
        (EF0.muxCongr hnz hmin hs0j)) (EF0.iffSymm (ed₂.cur_iff ⟨j, hj2⟩))
      EF0.le (by
        have hc := coreC_ge
        change _ ≤ B_bit
        dsimp only [B_bit]
        omega) (EF0.retype _ hcur (by
          dsimp only [vecPadF]
          rw [dite_eq_left hj1, dite_eq_left hj2]))
    else
      let hjge : Wout₁ ≤ j := Nat.le_of_not_lt hj1
      let hrawImp : EF0 hyps (ed₂.leBit.imp (vecPadF ed₂.rawOut j).neg)
          ((Mle + 1) * (B_bnd + 20 * coreC + 10) + (Mle + 1) * (200 * coreC) + 20 * coreC + 20) :=
        if hleW : Wout₁ ≤ max Wraw₂ Wbnd₂ ∧ j < max Wraw₂ Wbnd₂ then
          let hle1 := EF0.andElimL ed₂.le_iff
          let hup := (efVecLeZeroAbove ed₂.rawOut ed₂.bndOut Wout₁ hzero_bnd
            (max Wraw₂ Wbnd₂) hleW.1).2 j hjge hleW.2
          let d := EF0.impTrans hle1 hup
          EF0.le (by
            have h2a : Wraw₂ ≤ Mle := Nat.le_trans (Nat.le_trans (Nat.le_max_right Wraw₁ Wraw₂)
              (Nat.le_add_right WrawMax (max Wbnd₁ Wbnd₂))) (Nat.le_max_left _ _)
            have h2b : Wbnd₂ ≤ Mle := Nat.le_trans (Nat.le_trans (Nat.le_max_right Wbnd₁ Wbnd₂)
              (Nat.le_add_left (max Wbnd₁ Wbnd₂) WrawMax)) (Nat.le_max_left _ _)
            have hm2 : max Wraw₂ Wbnd₂ + 1 ≤ Mle + 1 := Nat.succ_le_succ (Nat.max_le.2 ⟨h2a, h2b⟩)
            have hm1 : max Wraw₂ Wbnd₂ - Wout₁ ≤ Mle + 1 := Nat.le_trans (Nat.sub_le _ _) (by omega)
            have hmul1 := Nat.mul_le_mul_right ((B_bnd + coreC + 1) + 8 * coreC + 8) hm1
            have hmul1b := Nat.mul_le_mul_left (Mle + 1)
              (show (B_bnd + coreC + 1) + 8 * coreC + 8 ≤ B_bnd + 20 * coreC + 10 by omega)
            have hmul2 := Nat.mul_le_mul_right (200 * coreC) hm2
            dsimp only [Wraw₂] at hmul2
            have hc := coreC_ge
            omega) d
        else
          let hrw2 : Wraw₂ ≤ j := by
            have hmax1 : Wraw₂ ≤ max Wraw₂ Wbnd₂ := Nat.le_max_left _ _
            by_cases hlt : j < max Wraw₂ Wbnd₂
            · have hnot : ¬ Wout₁ ≤ max Wraw₂ Wbnd₂ := fun ha => hleW ⟨ha, hlt⟩
              omega
            · omega
          EF0.le (by have hc := coreC_ge; omega)
            (EF0.retype (ed₂.leBit.imp (vecPadF ed₂.rawOut j).neg)
              (EF0.mp (EF0.notBot hyps) (EF0.axK hyps FregeFormula.falsum.neg ed₂.leBit))
              (by rw [vecPadF_eq_falsum _ hrw2]))
      let hbndNeg := EF0.iffBotE (hzero_bnd j hjge)
      let σMin : Fin 4 → FregeFormula M := Fin.cases (ed₂.minOut ⟨j, hj2⟩)
        (Fin.cases ed₂.leBit (Fin.cases (vecPadF ed₂.rawOut j)
          (Fin.cases (vecPadF ed₂.bndOut j) Fin.elim0)))
      let hminTarget : FregeFormula M :=
        (fregeIff (ed₂.minOut ⟨j, hj2⟩)
          (muxF ed₂.leBit (vecPadF ed₂.rawOut j) (vecPadF ed₂.bndOut j))).imp
          ((ed₂.leBit.imp (vecPadF ed₂.rawOut j).neg).imp
            ((vecPadF ed₂.bndOut j).neg.imp (ed₂.minOut ⟨j, hj2⟩).neg))
      let hminNeg := EF0.mp hbndNeg (EF0.mp hrawImp
        (EF0.mp (EF0.retype (fregeIff (ed₂.minOut ⟨j, hj2⟩)
            (muxF ed₂.leBit (vecPadF ed₂.rawOut j) (vecPadF ed₂.bndOut j)))
            (ed₂.min_iff ⟨j, hj2⟩) rfl)
          (EF0.inst hyps hminTarget schMuxBotZero σMin rfl)))
      let hs0Neg := EF0.iffBotE (EF0.iffSymm (EF0.retype (fregeIff FregeFormula.falsum (s0₂ ⟨j, hj2⟩))
        (hs0 j hj) (by
          rw [vecPadF_eq_falsum _ hjge]
          dsimp only [vecPadF]
          rw [dite_eq_left hj2])))
      let σCur : Fin 4 → FregeFormula M := Fin.cases (sC₂ ⟨j, hj2⟩)
        (Fin.cases ed₂.nzBit (Fin.cases (ed₂.minOut ⟨j, hj2⟩) (Fin.cases (s0₂ ⟨j, hj2⟩) Fin.elim0)))
      let hcurTarget : FregeFormula M :=
        (fregeIff (sC₂ ⟨j, hj2⟩)
          (muxF ed₂.nzBit (ed₂.minOut ⟨j, hj2⟩) (s0₂ ⟨j, hj2⟩))).imp
          ((ed₂.minOut ⟨j, hj2⟩).neg.imp ((s0₂ ⟨j, hj2⟩).neg.imp (sC₂ ⟨j, hj2⟩).neg))
      let hcurNeg := EF0.mp hs0Neg (EF0.mp hminNeg
        (EF0.mp (EF0.retype (fregeIff (sC₂ ⟨j, hj2⟩)
            (muxF ed₂.nzBit (ed₂.minOut ⟨j, hj2⟩) (s0₂ ⟨j, hj2⟩)))
            (ed₂.cur_iff ⟨j, hj2⟩) rfl)
          (EF0.inst hyps hcurTarget schMuxBothZero σCur rfl)))
      let hcurBot := EF0.iffSymm (EF0.iffBotI hcurNeg)
      EF0.le (by
        have hc := coreC_ge
        have hM1 : (Mle + 1) * (B_bnd + 20 * coreC + 10) ≤ (Mle + 1) * (B_bnd + 25 * coreC + 10) :=
          Nat.mul_le_mul_left (Mle + 1) (by omega)
        have hM2 : (Mle + 1) * (200 * coreC) ≤ (Mle + 1) * (400 * coreC) :=
          Nat.mul_le_mul_left (Mle + 1) (by omega)
        have hBndLe : (Mle + 1) * (400 * coreC) ≤ B_le := by
          dsimp only [B_le]
          omega
        change _ ≤ B_bit
        dsimp only [B_bit]
        omega) (EF0.retype (fregeIff (vecPadF sC₁ j) (vecPadF sC₂ j)) hcurBot (by
          rw [vecPadF_eq_falsum _ hjge]
          change fregeIff FregeFormula.falsum (sC₂ ⟨j, hj2⟩) =
            fregeIff FregeFormula.falsum (if h : j < Wout₂ then sC₂ ⟨j, h⟩ else FregeFormula.falsum)
          rw [dite_eq_left hj2]))
  EF0.le (by rw [max_eq_right hWout]) (EF0.vecEqFormula_of_padEq hbit)

/-- Monotonicity of `LrnStageHasGates` under weakening of the hypothesis list. -/
theorem LrnStageHasGates.weaken {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    {C0 : MultiCircuit ((k + 2) * Wst) Wst0}
    {C1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {Cb : MultiCircuit ((k + 1) * w) Wbnd}
    {hyps₁ hyps₂ : List (FregeFormula M)} (hsub : ∀ φ ∈ hyps₁, φ ∈ hyps₂)
    {st : LrnStageLayout} {xF : Fin w → FregeFormula M}
    {ysF : Fin k → Fin w → FregeFormula M} {sh : ℕ}
    {s0 sP sC : Fin Wout → FregeFormula M} {g : ℕ → FregeFormula M}
    (h : LrnStageHasGates C0 C1 Cb hyps₁ st xF ysF sh s0 sP sC g) :
    LrnStageHasGates C0 C1 Cb hyps₂ st xF ysF sh s0 sP sC g :=
  ⟨HasGates.weaken hsub h.1, HasGates.weaken hsub h.2.1, HasGates.weaken hsub h.2.2.1,
   HasGates.weaken hsub h.2.2.2.1, HasGates.weaken hsub h.2.2.2.2.1,
   HasGates.weaken hsub h.2.2.2.2.2.1, HasGates.weaken hsub h.2.2.2.2.2.2.1,
   HasGates.weaken hsub h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩


/-- Left monotonicity `p.eval M ≤ (p.add q).eval M` for `PolyBound.add`. -/
theorem PolyBound.le_eval_add_left (p q : PolyBound) (M : ℕ) :
    p.eval M ≤ (p.add q).eval M :=
  Nat.le_trans (Nat.le_add_right _ _) (PolyBound.le_eval_add p q M)

/-- Right monotonicity `q.eval M ≤ (p.add q).eval M` for `PolyBound.add`. -/
theorem PolyBound.le_eval_add_right (p q : PolyBound) (M : ℕ) :
    q.eval M ≤ (p.add q).eval M :=
  Nat.le_trans (Nat.le_add_left _ _) (PolyBound.le_eval_add p q M)

/-- Transfers `vecEqFormula a₁ a₂` to `vecEqFormula b₁ b₂` when padded bits match. -/
def efAlignedVecEqCongr {M w₁ w₂ u₁ u₂ : ℕ} {hyps : List (FregeFormula M)}
    {a₁ : Fin w₁ → FregeFormula M} {a₂ : Fin w₂ → FregeFormula M}
    {b₁ : Fin u₁ → FregeFormula M} {b₂ : Fin u₂ → FregeFormula M} {B : ℕ}
    (ha : EF0 hyps (vecEqFormula a₁ a₂) B)
    (hb1 : ∀ r : ℕ, vecPadF b₁ r = vecPadF a₁ r)
    (hb2 : ∀ r : ℕ, vecPadF b₂ r = vecPadF a₂ r) :
    EF0 hyps (vecEqFormula b₁ b₂) (max u₁ u₂ * (B + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5) + coreC) :=
  let hpad : ∀ j : ℕ, j < max u₁ u₂ → EF0 hyps (fregeIff (vecPadF b₁ j) (vecPadF b₂ j))
      (B + max w₁ w₂ * (5 * coreC) + coreC + 5) := fun j _ =>
    EF0.retype (fregeIff (vecPadF b₁ j) (vecPadF b₂ j))
      (EF0.vecEqFormula_to_padEq ha j) (by rw [hb1 j, hb2 j])
  EF0.le (by
    generalize coreC = C
    have heq : B + max w₁ w₂ * (5 * C) + C + 5 + 4 * C = B + max w₁ w₂ * (5 * C) + 5 * C + 5 := by omega
    rw [heq]) (EF0.vecEqFormula_of_padEq hpad)


/-- Exact evaluation identity `(pScale c p).eval w = (c + 1) * p.eval w`. -/
theorem eval_pScale (c : ℕ) (p : PolyBound) (w : ℕ) :
    (pScale c p).eval w = (c + 1) * p.eval w := by
  dsimp only [pScale]; rw [PolyBound.eval_mul, PolyBound.eval_const]

/-- Exact evaluation identity for an additive scaling constant without unfolding `a`. -/
theorem eval_pScale_add (a b : ℕ) (p : PolyBound) (w : ℕ) :
    (pScale (a + b) p).eval w = (a + (b + 1)) * p.eval w := by
  rw [eval_pScale, Nat.add_assoc]


/-- Characterizes `vecPadF` on a right-shifted (`half`) bit vector of width `n ≥ w`. -/
theorem vecPadF_eq_of_shift1 {M n w : ℕ}
    (u : Fin n → FregeFormula M) (v : Fin w → FregeFormula M)
    (h1 : ∀ j : Fin n, u j = vecPadF v (j.val + 1)) (hn : w ≤ n) (r : ℕ) :
    vecPadF u r = vecPadF v (r + 1) := by
  by_cases hr : r < n
  · dsimp only [vecPadF]; rw [dite_eq_left hr]; exact h1 ⟨r, hr⟩
  · rw [vecPadF_eq_falsum u (Nat.le_of_not_lt hr), vecPadF_eq_falsum v (by omega)]


end CongruenceAndSubstitution

end PNP.PV1ToExtendedFregeVectorAlgebra
