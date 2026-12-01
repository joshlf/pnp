/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ExtendedPolynomialCalculusCore
import PNP.ExtendedPolynomialCalculusBridge
import PNP.ExtendedPolynomialCalculusZ3
import PNP.RazborovPCPHPLowerBound
import PNP.PKFregeToFregeCompiler
import PNP.ExpanderCNFProofComplexityAtlas

/-!
# Extended Polynomial Calculus (`ExtPC`) `EF` Equivalence and All-Field Separations

This module completes the Extended Polynomial Calculus equivalence and separation package atop
`PNP.ExtendedPolynomialCalculusCore`:

1. **Characteristic-`2` Simulation `ExtPC_{ZMod 2} ≤_p EF` (`extPC_zmod2_p_equiv_ef`, `Section 4`):**
   - Balanced XOR binary trees over degree-lexicographically sorted canonical multilinear monomials
     compile arbitrary `ExtPCProof (ZMod 2)` refutations into polynomial-size `EFProof`s
     (`extPC_zmod2_p_simulates_in_ef`), yielding `ExtPC_{ZMod 2} ≡_p EF` (`extPC_zmod2_p_equiv_ef`).
2. **Universal Expander `EF` / `ExtPC` Upper Bounds and All-Field Separations (`Section 5`):**
   - `universalExpanderKCNF_poly_ef` and `universalExpanderKCNF_poly_extPC`: selector-branched
     polynomial-size `EF` and `ExtPC_R` refutations of `universalExpanderKCNF n`.
   - `pc_strictly_p_dominated_by_extPC_all_fields`: unconditional strict dominance `PC_F ⊊_p ExtPC_F`
     and `PCR_F ⊊_p ExtPC_F` over every `[Field F]`, witnessed on both `phpCNF` and
     `universalExpanderKCNF`.

## References and Provenance

- Algebraic and Polynomial Calculus design patterns build on `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/*`, `Nullstellensatz/*`)
  and `open-goat/pequalnp-proofs` (`Defs/ProofComplexity.lean`, `ProofComplexity/Helpers/L109.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedPolynomialCalculus

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.IdealProofSystem
open PNP.ExtendedResAndPR
open PNP.BoundaryExpanderKCNFCore

/-! ## Section 4: Polynomial Simulation `ExtPC_{ZMod 2} ≤_p EF` (`ExtPC_{𝔽₂} ≡_p EF`) -/

/-! ### Part A: Zero-Extension Closed Schemas (`ClosedFregeSchema`) & Size Bounds -/

private def z2_emitLitImp {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (S : Z2Schemas) (D K Bline : Nat)
    (l : Lit (N + m)) (b : EFBuilder hyps extDefs) (hb : z2_efMaxForm b Bline)
    (hK : 1 ≤ K) (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b (2 * (S.L + 3)) Bline
      ((z2_pcrVarToFrege (pcrLitIdx l)).imp (litToFrege l).neg) :=
  have hBt := (z2_bt_ge (D := D) hK).1
  have hBt2 := (z2_bt_ge (D := D) hK).2
  if hs : l.sign = true then
    have heq : z2_pcrVarToFrege (pcrLitIdx l) = (litToFrege l).neg := by
      dsimp only [pcrLitIdx, litToFrege]; rw [hs, Bool.not_true, z2_pcrVarToFrege_pcrVar]
      simp only [litToFrege, Bool.false_eq_true, ↓reduceIte]
    z2StepCast
      (z2StepSch b S.idImp (z2_sigma1 (z2_pcrVarToFrege (pcrLitIdx l))) S.idImp_bd.1 S.idImp_bd.2
        (z2_sigma1_bd (by have := z2_pcrVarToFrege_formSize (pcrLitIdx l); omega)) hb le_rfl hMσ)
      (by have := S.L_pos; omega) (by rw [heq]; rfl)
  else
    have hsf : l.sign = false := Bool.eq_false_iff.mpr hs
    have hA : z2_pcrVarToFrege (pcrLitIdx l) = FregeFormula.var l.var := by
      dsimp only [pcrLitIdx]; rw [hsf, Bool.not_false, z2_pcrVarToFrege_pcrVar]; rfl
    have hB : (litToFrege l).neg = (FregeFormula.var l.var).neg.neg := by
      dsimp only [litToFrege]; rw [hsf]; rfl
    let s1 := z2StepSch b S.idImp (z2_sigma1 (FregeFormula.var l.var)) S.idImp_bd.1 S.idImp_bd.2
      (z2_sigma1_bd (by simp only [FregeFormula.formSize]; omega)) hb le_rfl hMσ
    let s2 := z2StepMP1 s1.out S.impNegNeg
      (z2_sigma2 (FregeFormula.var l.var) (FregeFormula.var l.var)) (s1.out.lines.length - 1) s1.last
      S.impNegNeg_bd.1 S.impNegNeg_bd.2
      (z2_sigma2_bd (by simp only [FregeFormula.formSize]; omega)
        (by simp only [FregeFormula.formSize]; omega)) s1.maxF le_rfl hMσ
    { out := s2.out, lt := Nat.lt_trans s1.lt s2.lt,
      up := by have := s1.up; have := s2.up; omega,
      maxF := s2.maxF, mono := fun i χ hi => s2.mono i χ (s1.mono i χ hi),
      last := by rw [hA, hB]; exact s2.last }

private theorem z2_clauseToFrege_formSize_le {N : Nat} :
    ∀ t : Clause N, (clauseToFrege t).formSize ≤ 8 * (t.length + 1)
  | [] => by simp [clauseToFrege, FregeFormula.formSize]
  | x :: xs => by
      have hx : (litToFrege x).neg.formSize ≤ 5 := by
        cases hxs : x.sign <;> simp [litToFrege, hxs, FregeFormula.neg, FregeFormula.formSize]
      have ih := z2_clauseToFrege_formSize_le xs
      cases xs with
      | nil => simp only [clauseToFrege, FregeFormula.formSize, List.length_nil]; omega
      | cons x2 xs2 => simp only [clauseToFrege, FregeFormula.formSize, List.length_cons] at ih ⊢; omega

private def z2_emitClauseImpNotMon (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    ∀ (c : Clause (N + m)) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → c.length + 1 ≤ D → 1 ≤ K →
      Z2StepOut b ((c.length + 1) * (8 * (S.L + 4))) Bline
        ((clauseToFrege c).imp (z2_monToFrege (c.map pcrLitIdx)).neg)
  | [], b, hb, _, hK =>
      have := (z2_bt_ge (D := D) hK).2
      let s1 := z2StepSch b S.idImp (z2_sigma1 .falsum) S.idImp_bd.1 S.idImp_bd.2
        (z2_sigma1_bd (by simp only [FregeFormula.formSize]; omega)) hb le_rfl hMσ
      let s2 := z2StepMP1 s1.out S.impNegNeg (z2_sigma2 .falsum .falsum) (s1.out.lines.length - 1) s1.last
        S.impNegNeg_bd.1 S.impNegNeg_bd.2
        (z2_sigma2_bd (by simp [FregeFormula.formSize]) (by simp [FregeFormula.formSize])) s1.maxF le_rfl hMσ
      { out := s2.out, lt := Nat.lt_trans s1.lt s2.lt,
        up := by have := s1.up; have := s2.up; simp only [List.length_nil]; omega,
        maxF := s2.maxF, mono := fun i χ hi => s2.mono i χ (s1.mono i χ hi), last := s2.last }
  | [l], b, hb, _, hK =>
      have hBt := (z2_bt_ge (D := D) hK).1; have := (z2_bt_ge (D := D) hK).2
      let sL := z2_emitLitImp S D K Bline l b hb hK hMσ
      let sTr := z2StepMP1 sL.out S.impTrans
        (z2_sigma3 (z2_pcrVarToFrege (pcrLitIdx l)) (litToFrege l).neg .falsum) (sL.out.lines.length - 1) sL.last
        S.impTrans_bd.1 S.impTrans_bd.2 (z2_sigma3_bd (by have := z2_pcrVarToFrege_formSize (pcrLitIdx l); omega)
          (by cases hls : l.sign <;> simp [litToFrege, hls, FregeFormula.neg, FregeFormula.formSize])
          (by simp [FregeFormula.formSize])) sL.maxF le_rfl hMσ
      { out := sTr.out, lt := Nat.lt_trans sL.lt sTr.lt,
        up := by have := sL.up; have := sTr.up; simp only [List.length_singleton]; omega,
        maxF := sTr.maxF, mono := fun i χ hi => sTr.mono i χ (sL.mono i χ hi), last := sTr.last }
  | l :: l2 :: ls, b, hb, hD, hK =>
      have hBt := (z2_bt_ge (D := D) hK).1
      have hBt30 : 30 ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1) := by
        have : 3 ≤ D := by simp only [List.length_cons] at hD; omega
        nlinarith
      let Bt := (8 * (D + 1) + 5) * (K ^ 3 + 1); let c' := l2 :: ls
      let A := (litToFrege l).neg; let B := clauseToFrege c'
      let A' := z2_pcrVarToFrege (pcrLitIdx l); let M := z2_monToFrege (c'.map pcrLitIdx)
      have hc'_len : c'.length + 1 ≤ D := by simp only [c', List.length_cons] at hD ⊢; omega
      have hA5 : A.formSize ≤ 5 := by
        cases hls : l.sign <;> simp [A, litToFrege, hls, FregeFormula.neg, FregeFormula.formSize]
      have hB : B.formSize ≤ Bt := le_trans (z2_clauseToFrege_formSize_le c')
        (by have := Nat.mul_le_mul_left 8 hc'_len; omega)
      have hA' : A'.formSize ≤ Bt := by dsimp only [A']; have := z2_pcrVarToFrege_formSize (pcrLitIdx l); omega
      have hM : M.formSize ≤ Bt := by
        dsimp only [M]; have := z2_monSize_of_len D (c'.map pcrLitIdx) (by rw [List.length_map]; omega); omega
      match z2_emitClauseImpNotMon S D K Bline hMσ c' b hb hc'_len hK with
      | ⟨b1, hlt1, hup1, hmax1, hmono1, hRec⟩ =>
        let sTrSch := z2StepSch b1 S.impTrans (z2_sigma3 A B M.neg) S.impTrans_bd.1 S.impTrans_bd.2
          (z2_sigma3_bd (B := 10 * Bt + 20) (by dsimp only [Bt]; omega) (by dsimp only [Bt]; omega)
            (by simp only [FregeFormula.neg, FregeFormula.formSize]; dsimp only [Bt]; omega)) hmax1 le_rfl hMσ
        have hSM := Nat.mul_le_mul_right (1 + (10 * Bt + 20)) S.M_pos
        have hflip_bd : 3 * (A.imp B).formSize + 2 * (B.imp M.neg).formSize +
            2 * (A.imp M.neg).formSize + 10 ≤ Bline := by
          simp only [FregeFormula.formSize, FregeFormula.neg] at hA5 hB hM ⊢; dsimp only [Bt] at hSM ⊢; omega
        let sFlip := z2_erFlip sTrSch.out sTrSch.maxF (A.imp B) (B.imp M.neg) (A.imp M.neg)
          (sTrSch.out.lines.length - 1) sTrSch.last (b1.lines.length - 1) (sTrSch.mono _ _ hRec) hflip_bd
        let sL := z2_emitLitImp S D K Bline l sFlip.out sFlip.maxF hK hMσ
        let sCmp := z2StepMP1 sL.out S.impTrans (z2_sigma3 A' A M.neg) (sL.out.lines.length - 1) sL.last
          S.impTrans_bd.1 S.impTrans_bd.2 (z2_sigma3_bd (B := 10 * Bt + 20) (by omega) (by omega)
            (by simp only [FregeFormula.neg, FregeFormula.formSize]; omega)) sL.maxF le_rfl hMσ
        let F := A'.imp M.neg
        have hF : F.formSize ≤ 3 * Bt + 10 := by simp only [F, FregeFormula.formSize, FregeFormula.neg]; omega
        let sIdF := z2StepSch sCmp.out S.idImp (z2_sigma1 F) S.idImp_bd.1 S.idImp_bd.2
          (z2_sigma1_bd (B := 10 * Bt + 20) (by omega)) sCmp.maxF le_rfl hMσ
        let sNN := z2StepMP1 sIdF.out S.impNegNeg (z2_sigma2 F F) (sIdF.out.lines.length - 1) sIdF.last
          S.impNegNeg_bd.1 S.impNegNeg_bd.2 (z2_sigma2_bd (B := 10 * Bt + 20) (by omega) (by omega))
          sIdF.maxF le_rfl hMσ
        let sCh1 := z2StepMP2 sNN.out S.impTrans (z2_sigma3 (A.imp B) (A.imp M.neg) F)
          (sFlip.out.lines.length - 1) (sCmp.out.lines.length - 1)
          (sNN.mono _ _ (sIdF.mono _ _ (sCmp.mono _ _ (sL.mono _ _ sFlip.last))))
          (sNN.mono _ _ (sIdF.mono _ _ sCmp.last)) S.impTrans_bd.1 S.impTrans_bd.2
          (z2_sigma3_bd (B := 10 * Bt + 20) (by simp only [FregeFormula.formSize]; omega)
            (by simp only [FregeFormula.formSize, FregeFormula.neg]; omega) (by omega)) sNN.maxF le_rfl hMσ
        let sCh2 := z2StepMP2 sCh1.out S.impTrans (z2_sigma3 (A.imp B) F F.neg.neg)
          (sCh1.out.lines.length - 1) (sNN.out.lines.length - 1) sCh1.last (sCh1.mono _ _ sNN.last)
          S.impTrans_bd.1 S.impTrans_bd.2 (z2_sigma3_bd (B := 10 * Bt + 20)
            (by simp only [FregeFormula.formSize]; omega) (by omega)
            (by simp only [FregeFormula.formSize, FregeFormula.neg]; omega)) sCh1.maxF le_rfl hMσ
        have hgoal : (A.imp B).imp F.neg.neg =
            ((clauseToFrege (l :: l2 :: ls)).imp (z2_monToFrege ((l :: l2 :: ls).map pcrLitIdx)).neg) := by
          simp only [clauseToFrege, List.map_cons, A, B, c', F, M, A', fregeAnd, FregeFormula.neg]; rfl
        { out := sCh2.out, lt := Nat.lt_trans hlt1 (Nat.lt_trans sTrSch.lt (Nat.lt_trans sFlip.lt
            (Nat.lt_trans sL.lt (Nat.lt_trans sCmp.lt (Nat.lt_trans sIdF.lt (Nat.lt_trans sNN.lt
              (Nat.lt_trans sCh1.lt sCh2.lt))))))),
          up := by
            have h1 := sTrSch.up; have h2 := sFlip.up; have h3 := sL.up; have h4 := sCmp.up; have h5 := sIdF.up
            have h6 := sNN.up; have h7 := sCh1.up; have h8 := sCh2.up; have hL := S.L_pos
            have hsum : (c'.length + 1) * (8 * (S.L + 4)) + 8 * (S.L + 4) =
                ((l :: l2 :: ls).length + 1) * (8 * (S.L + 4)) := by simp only [c', List.length_cons]; ring
            omega,
          maxF := sCh2.maxF,
          mono := fun i χ hi => sCh2.mono i χ (sCh1.mono i χ (sNN.mono i χ (sIdF.mono i χ
            (sCmp.mono i χ (sL.mono i χ (sFlip.mono i χ (sTrSch.mono i χ (hmono1 i χ hi)))))))),
          last := hgoal ▸ sCh2.last }

private theorem z2_eval_toMvPoly {N : Nat} (C : AlgCircuit (ZMod 2) N) (x : Fin N → ZMod 2) :
    MvPolynomial.eval x C.toMvPoly = C.evalHom (RingHom.id (ZMod 2)) x :=
  C.eval₂Hom_toMvPoly (RingHom.id (ZMod 2)) x

private theorem z2_pcrClause_canon {N : Nat} (c : Clause N) :
    z2_canonTerms (PNP.PolynomialCalculusPHP.mvPolyToSparsePoly (pcrClauseCircuit (ZMod 2) c).toMvPoly) =
      [z2_normMon (c.map pcrLitIdx)] := by
  refine z2_canon_of_evalEq _ _ (List.pairwise_singleton _ _) (fun _ hm => by
    rw [List.mem_singleton.mp hm]; exact z2_normMon_pairwise _) (fun x => ?_)
  rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly,
    z2_eval_toMvPoly, pcrClauseCircuit_evalHom]
  simp only [z2_evalTerms, List.foldr_cons, List.foldr_nil, Bool.xor_false]
  have hev : (c.map fun l => if x (PNP.AlgebraicProofCore.pcrVar l.var (!l.sign)) then (1 : ZMod 2) else 0).prod =
      if (z2_normMon (c.map pcrLitIdx)).all x then 1 else 0 := by
    have ha : ∀ t : Clause N, (z2_normMon (t.map pcrLitIdx)).all x = (t.map pcrLitIdx).all x := fun t =>
      Bool.eq_iff_iff.mpr (by
        rw [List.all_eq_true, List.all_eq_true]
        exact ⟨fun h w hw => h w ((z2_mem_normMon w _).mpr hw),
               fun h w hw => h w ((z2_mem_normMon w _).mp hw)⟩)
    rw [ha c]; induction c with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.prod_cons, List.all_cons, pcrLitIdx] at ih ⊢
        rw [ih]; cases x (PNP.AlgebraicProofCore.pcrVar l.var (!l.sign)) <;> cases (ls.map _).all x <;> decide
  exact hev

private theorem z2_pcrTwin_canon {N : Nat} (v : Fin N) :
    z2_canonTerms (PNP.PolynomialCalculusPHP.mvPolyToSparsePoly (pcrTwinCircuit (ZMod 2) v).toMvPoly) =
      [[], [PNP.AlgebraicProofCore.pcrVar v true], [PNP.AlgebraicProofCore.pcrVar v false]] := by
  have hv_lt : (PNP.AlgebraicProofCore.pcrVar v true).val < (PNP.AlgebraicProofCore.pcrVar v false).val := by
    dsimp only [PNP.AlgebraicProofCore.pcrVar]; simp
  have hs : [[], [PNP.AlgebraicProofCore.pcrVar v true], [PNP.AlgebraicProofCore.pcrVar v false]].Pairwise
      (fun a b => z2_degLexLt a b = true) :=
    List.Pairwise.cons (fun _ hb => by
      rcases List.mem_cons.mp hb with rfl | h
      · rfl
      · rw [List.mem_singleton.mp h]; rfl)
      (List.Pairwise.cons (fun _ hb => by
        rw [List.mem_singleton.mp hb]
        simp [z2_degLexLt, z2_lexLt, hv_lt, Nat.ne_of_lt hv_lt]) (List.pairwise_singleton _ _))
  refine z2_canon_of_evalEq _ _ hs (fun s hs' => by
    rcases List.mem_cons.mp hs' with rfl | h1
    · exact List.Pairwise.nil
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.pairwise_singleton _ _
      · rw [List.mem_singleton.mp h2]; exact List.pairwise_singleton _ _) (fun x => ?_)
  rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly,
    z2_eval_toMvPoly, pcrTwinCircuit_evalHom]
  cases hT : x (PNP.AlgebraicProofCore.pcrVar v true) <;>
    cases hF : x (PNP.AlgebraicProofCore.pcrVar v false) <;>
    simp only [z2_evalTerms, hT, hF, List.foldr_cons, List.foldr_nil, List.all_nil, List.all_cons,
      Bool.and_true, Bool.and_false, Bool.xor_false, Bool.xor_true, Bool.true_xor, Bool.false_xor] <;>
    decide

private noncomputable def z2_emitBaseAxiomClause (S : Z2Schemas) {n m : Nat} (cnf : CNF n)
    (defs : List (ERExtDef (n + m))) (D K Bline : Nat) (hcD : ∀ c ∈ cnf, c.length + 1 ≤ D) (hK1 : 1 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline)
    (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)) (hb : z2_efMaxForm b Bline)
    (idx : Nat) (h1 : idx < cnf.length) (hidx : idx < (extPCAxioms (ZMod 2) cnf defs).length)
    (linePoly : SparsePoly (ZMod 2) (2 * (n + m)))
    (hax_eq : z2_canonTerms linePoly = z2_canonTerms (PNP.PolynomialCalculusPHP.mvPolyToSparsePoly
      (GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx).toMvPoly)) :
    Z2StepOut b ((D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 20 * (S.L + 3)) Bline
      (z2_polyToFrege (z2_canonTerms linePoly)).neg :=
  let Bt := (8 * (D + 1) + 5) * (K ^ 3 + 1); have hBt := (z2_bt_ge (D := D) hK1).1
  let c := cnf[idx]'h1; have hc_mem : c ∈ cnf := List.getElem_mem h1
  let lc := PNP.ExtendedResAndPR.liftClause m c
  have hD_c : lc.length + 1 ≤ D := by
    dsimp only [lc]; rw [PNP.ExtendedResAndPR.liftClause, List.length_map]; exact hcD c hc_mem
  have hax_item : GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx = pcrClauseCircuit (ZMod 2) lc := by
    dsimp only [extPCAxioms] at hidx ⊢
    have hlen1 : idx < ((liftCNF m cnf).map (pcrClauseCircuit (ZMod 2))).length := by simpa [liftCNF] using h1
    rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hlen1, List.getElem_map]
    unfold PNP.ExtendedResAndPR.liftCNF; rw [List.getElem_map]
  have hcan : z2_canonTerms linePoly = [z2_normMon (lc.map pcrLitIdx)] := by rw [hax_eq, hax_item, z2_pcrClause_canon]
  have hSM := Nat.mul_le_mul_right (1 + (10 * Bt + 20)) S.M_pos
  have hcf_sz : (liftFormula m (clauseToFrege c)).formSize ≤ Bline := by
    rw [z2_clauseToFrege_lift]
    have := le_trans (z2_clauseToFrege_formSize_le lc)
      (le_trans (Nat.mul_le_mul_left 8 hD_c) (le_trans (by omega : 8 * D ≤ 8 * (D + 1)) hBt))
    dsimp only [lc] at this; dsimp only [Bt] at hSM ⊢; omega
  let sH := z2StepHyp b hb (clauseToFrege c) (List.mem_map.mpr ⟨c, hc_mem, rfl⟩) hcf_sz
  let sImp := z2_emitClauseImpNotMon S D K Bline hMσ lc sH.out sH.maxF hD_c hK1
  have hneg_sz : (z2_monToFrege (lc.map pcrLitIdx)).neg.formSize ≤ Bline := by
    have := z2_monSize_of_len D (lc.map pcrLitIdx) (by rw [List.length_map]; omega)
    simp only [FregeFormula.neg, FregeFormula.formSize]; dsimp only [Bt] at hSM ⊢; omega
  let sMP := z2StepMP sImp.out sImp.maxF (sH.out.lines.length - 1) (sImp.out.lines.length - 1)
    (sImp.mono _ _ (z2_clauseToFrege_lift (m := m) c ▸ sH.last)) sImp.last hneg_sz
  let sNorm := z2_emitNormMonIff S D K Bline (lc.map pcrLitIdx) sMP.out sMP.maxF
    (by rw [List.length_map]; omega) hK1 hMσ
  have hmon1 := le_trans (le_trans (z2_monSize_of_len D _ (by rw [List.length_map]; omega)) hBt)
    (by omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * Bt + 20)
  have hmon2 := le_trans (le_trans (z2_monSize_of_len D _ (le_trans (z2_normMon_length_le _)
      (by rw [List.length_map]; omega))) hBt)
    (by omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * Bt + 20)
  let sNeg := z2StepMP2 sNorm.out S.negOfIff
    (z2_sigma2 (z2_monToFrege (lc.map pcrLitIdx)) (z2_monToFrege (z2_normMon (lc.map pcrLitIdx))))
    (sMP.out.lines.length - 1) (sNorm.out.lines.length - 1) (sNorm.mono _ _ sMP.last) sNorm.last
    S.negOfIff_bd.1 S.negOfIff_bd.2 (z2_sigma2_bd hmon1 hmon2) sNorm.maxF le_rfl hMσ
  have hgoal : (z2_monToFrege (z2_normMon (lc.map pcrLitIdx))).neg =
      (z2_polyToFrege (z2_canonTerms linePoly)).neg := by rw [hcan, z2_polyToFrege_singleton]
  { out := sNeg.out, lt := Nat.lt_trans sH.lt (Nat.lt_trans sImp.lt (Nat.lt_trans sMP.lt
      (Nat.lt_trans sNorm.lt sNeg.lt))),
    up := by
      have l1 := sH.up; have l2 := sImp.up; have l3 := sMP.up
      have l4 := sNorm.up; have l5 := sNeg.up; have hSL := S.L_pos
      have h1_mul := Nat.mul_le_mul_right (8 * (S.L + 4)) hD_c
      have hm := Nat.mul_le_mul_right ((D + 3) * (S.L + 3)) (by rw [List.length_map]; omega :
        (lc.map pcrLitIdx).length + 1 ≤ D + 1)
      have h3 := Nat.mul_le_mul (by omega : D ≤ D + 1) (by omega : 8 * (S.L + 4) ≤ 10 * (S.L + 4))
      have h4 : (D + 1) * (10 * (S.L + 4)) + (D + 1) * ((D + 3) * (S.L + 3)) =
          (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) := by ring
      omega,
    maxF := sNeg.maxF,
    mono := fun i χ hi => sNeg.mono i χ (sNorm.mono i χ (sMP.mono i χ (sImp.mono i χ (sH.mono i χ hi)))),
    last := by rw [← hgoal]; simpa only [substFormula, z2_sigma2, FregeFormula.neg] using sNeg.last }

private noncomputable def z2_emitBaseAxiomTwin (S : Z2Schemas) {n m : Nat} (cnf : CNF n)
    (defs : List (ERExtDef (n + m))) (D K Bline : Nat) (hK1 : 1 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline)
    (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)) (hb : z2_efMaxForm b Bline)
    (idx : Nat) (hn1 : ¬ idx < cnf.length) (h2 : idx < cnf.length + (n + m))
    (hidx : idx < (extPCAxioms (ZMod 2) cnf defs).length)
    (linePoly : SparsePoly (ZMod 2) (2 * (n + m)))
    (hax_eq : z2_canonTerms linePoly = z2_canonTerms (PNP.PolynomialCalculusPHP.mvPolyToSparsePoly
      (GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx).toMvPoly)) :
    Z2StepOut b ((D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 20 * (S.L + 3)) Bline
      (z2_polyToFrege (z2_canonTerms linePoly)).neg :=
  let v : Fin (n + m) := ⟨idx - cnf.length, by omega⟩
  have hax_item : GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx = pcrTwinCircuit (ZMod 2) v := by
    dsimp only [extPCAxioms] at hidx ⊢
    have hlen1 : ((liftCNF m cnf).map (pcrClauseCircuit (ZMod 2))).length = cnf.length := by simp [liftCNF]
    have hlen2 : ((List.finRange (n + m)).map (pcrTwinCircuit (ZMod 2))).length = n + m := by simp
    have hlen12 : idx < ((liftCNF m cnf).map (pcrClauseCircuit (ZMod 2)) ++
        (List.finRange (n + m)).map (pcrTwinCircuit (ZMod 2))).length := by
      rw [List.length_append, hlen1, hlen2]; exact h2
    have hlen1_le : ((liftCNF m cnf).map (pcrClauseCircuit (ZMod 2))).length ≤ idx := by
      rw [hlen1]; omega
    rw [List.getElem_append_left hlen12, List.getElem_append_right hlen1_le,
      List.getElem_map, List.getElem_finRange]
    congr 1
    apply Fin.ext
    simp [hlen1, v]
  have hcan : z2_canonTerms linePoly =
      [[], [PNP.AlgebraicProofCore.pcrVar v true], [PNP.AlgebraicProofCore.pcrVar v false]] := by
    rw [hax_eq, hax_item, z2_pcrTwin_canon]
  have hBt := (z2_bt_ge (D := D) hK1).1
  let sTwin := z2StepSch b S.twinAx (z2_sigma1 (FregeFormula.var v)) S.twinAx_bd.1 S.twinAx_bd.2
    (z2_sigma1_bd (by simp only [FregeFormula.formSize]; omega)) hb le_rfl hMσ
  have hgoal : (substFormula (z2_sigma1 (FregeFormula.var v))
      (z2_xor (z2_xor fregeTop (FregeFormula.var 0).neg) (FregeFormula.var 0)).neg) =
      (z2_polyToFrege (z2_canonTerms linePoly)).neg := by
    rw [hcan, z2_polyToFrege_triple]
    have hT : z2_monToFrege ([] : List (Fin (2 * (n + m)))) = fregeTop := rfl
    have hvT : z2_monToFrege [PNP.AlgebraicProofCore.pcrVar v true] = FregeFormula.var v := by
      dsimp only [z2_monToFrege]; rw [z2_pcrVarToFrege_pcrVar]; rfl
    have hvF : z2_monToFrege [PNP.AlgebraicProofCore.pcrVar v false] = (FregeFormula.var v).neg := by
      dsimp only [z2_monToFrege]; rw [z2_pcrVarToFrege_pcrVar]; rfl
    rw [hT, hvT, hvF]; rfl
  z2StepCast sTwin (by
    have := S.L_pos
    have := Nat.zero_le ((D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)))
    omega) hgoal

private noncomputable def z2_emitBaseAxiomExt (S : Z2Schemas) {n m : Nat} (cnf : CNF n)
    (defs : List (ERExtDef (n + m))) (hextLen : defs.length = m) (hextVal : erExtDefsValid n m 0 defs = true)
    (D K Bline : Nat) (hK1 : 1 ≤ K) (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline)
    (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)) (hb : z2_efMaxForm b Bline)
    (idx : Nat) (hn12 : ¬ idx < cnf.length + (n + m)) (hidx : idx < (extPCAxioms (ZMod 2) cnf defs).length)
    (linePoly : SparsePoly (ZMod 2) (2 * (n + m)))
    (hax_eq : z2_canonTerms linePoly = z2_canonTerms (PNP.PolynomialCalculusPHP.mvPolyToSparsePoly
      (GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx).toMvPoly)) :
    Z2StepOut b ((D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 20 * (S.L + 3)) Bline
      (z2_polyToFrege (z2_canonTerms linePoly)).neg :=
  let Bt := (8 * (D + 1) + 5) * (K ^ 3 + 1); have hBt := (z2_bt_ge (D := D) hK1).1
  let j := idx - cnf.length - (n + m)
  have hlen_tot : (extPCAxioms (ZMod 2) cnf defs).length = cnf.length + (n + m) + m := by
    simp only [extPCAxioms, List.length_append, List.length_map, List.length_finRange,
      PNP.ExtendedResAndPR.liftCNF, extGateAxioms_length _ _ _ 0 defs (by omega), hextLen]
  have hj_defs : j < defs.length := by omega
  let d := defs[j]'hj_defs; let vz : Fin (n + m) := ⟨n + j, by omega⟩
  have hax_item : GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx = extGateCircuit (ZMod 2) vz d := by
    dsimp only [extPCAxioms] at hidx ⊢
    let pfx := (liftCNF m cnf).map (pcrClauseCircuit (ZMod 2)) ++
      (List.finRange (n + m)).map (pcrTwinCircuit (ZMod 2))
    have hlen12 : pfx.length = cnf.length + (n + m) := by dsimp only [pfx]; simp [liftCNF]
    have hsub : idx - pfx.length = j := by dsimp only [j]; rw [hlen12]; omega
    have he := extGateAxioms_getElem (R := ZMod 2) n m 0 defs (idx - pfx.length)
      (by rw [hsub]; exact hj_defs) (by omega)
      (by rw [extGateAxioms_length _ _ _ 0 defs (by omega), hsub]; exact hj_defs)
    have h1z : (⟨n + 0 + (idx - pfx.length), by omega⟩ : Fin (n + m)) = vz :=
      Fin.ext (by dsimp only [vz]; omega)
    have h1d : defs[idx - pfx.length]'(by rw [hsub]; exact hj_defs) = d := by
      dsimp only [d]; simp only [hsub]
    have hlen12_le : pfx.length ≤ idx := by rw [hlen12]; omega
    dsimp only [pfx] at he h1z h1d hlen12_le
    rw [List.getElem_append_right hlen12_le, he, h1z, h1d]
  let wz := PNP.AlgebraicProofCore.pcrVar vz true
  let w1 := PNP.AlgebraicProofCore.pcrVar d.lit1.var d.lit1.sign
  let w2 := PNP.AlgebraicProofCore.pcrVar d.lit2.var d.lit2.sign
  have hlt_ext := z2_erExtDefs_lt n m 0 defs hextVal j hj_defs hj_defs
  have hSM := Nat.mul_le_mul_right (1 + (10 * Bt + 20)) S.M_pos
  have hget : (defs.map z2_erDefToFrege).getD j .falsum = z2_erDefToFrege d := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_defs,
      Option.map_some, Option.getD_some, d]
  have hbd_f : (z2_erDefToFrege d).formSize + 10 ≤ Bline := by
    have := z2_erDefToFrege_formSize d; dsimp only [Bt] at hSM ⊢; omega
  let sFwd := z2StepExt b hb (by rw [List.length_map]; exact hextLen) j (by omega) true
    (by rw [hget]; simp only [↓reduceIte, FregeFormula.formSize]; omega)
  let sBwd := z2StepExt sFwd.out sFwd.maxF (by rw [List.length_map]; exact hextLen) j (by omega) false
    (by rw [hget]; simp only [Bool.false_eq_true, ↓reduceIte, FregeFormula.formSize]; omega)
  have hFwz : z2_pcrVarToFrege wz = FregeFormula.var vz := by rw [z2_pcrVarToFrege_pcrVar]; rfl
  have hFw1 : z2_pcrVarToFrege w1 = litToFrege d.lit1 := z2_pcrVarToFrege_pcrVar _ _
  have hFw2 : z2_pcrVarToFrege w2 = litToFrege d.lit2 := z2_pcrVarToFrege_pcrVar _ _
  have hF_bd : (FregeFormula.var vz).formSize ≤ 10 * Bt + 20 := by simp only [FregeFormula.formSize]; omega
  have h1_bd : (litToFrege d.lit1).formSize ≤ 10 * Bt + 20 := by
    rw [← hFw1]; have := z2_pcrVarToFrege_formSize w1; omega
  have h2_bd : (litToFrege d.lit2).formSize ≤ 10 * Bt + 20 := by
    rw [← hFw2]; have := z2_pcrVarToFrege_formSize w2; omega
  have hFwdL : sBwd.out.HasLine (sFwd.out.lines.length - 1) ((FregeFormula.var vz).imp (z2_erDefToFrege d)) := by
    have h := sBwd.mono _ _ sFwd.last; simp only [↓reduceIte, hget] at h; exact h
  have hBwdL : sBwd.out.HasLine (sBwd.out.lines.length - 1) ((z2_erDefToFrege d).imp (FregeFormula.var vz)) := by
    have h := sBwd.last; simp only [Bool.false_eq_true, ↓reduceIte, hget] at h; exact h
  have hup_ext : ∀ k, k ≤ S.L + 3 → sBwd.out.lines.length + k ≤ b.lines.length +
      ((D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 20 * (S.L + 3)) := fun k hk =>
    le_trans (by have h1 := sFwd.up; have h2 := sBwd.up; have hL := S.L_pos; omega :
        sBwd.out.lines.length + k ≤ b.lines.length + 20 * (S.L + 3)) (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  if heq12 : w1 = w2 then
    have hl12 : d.lit1 = d.lit2 := by
      obtain ⟨hv, hs⟩ := z2_pcrVar_inj heq12
      cases h1 : d.lit1 with
      | mk v1 s1 => cases h2 : d.lit2 with | mk v2 s2 => simp only [h1, h2] at hv hs; subst hv hs; rfl
    have hw1_lt_wz : w1.val < wz.val := z2_pcrVar_lt_ext d.lit1.sign (by dsimp only [d, vz]; exact hlt_ext.1)
    have hcan : z2_canonTerms linePoly = [[w1], [wz]] := by
      have hs : [[w1], [wz]].Pairwise (fun a b => z2_degLexLt a b = true) := List.Pairwise.cons
        (fun _ hb => by rw [List.mem_singleton.mp hb]; simp [z2_degLexLt, z2_lexLt, hw1_lt_wz, Nat.ne_of_lt hw1_lt_wz])
        (List.pairwise_singleton _ _)
      rw [hax_eq, hax_item]
      refine z2_canon_of_evalEq _ _ hs (fun s hs' => (List.mem_cons.mp hs').elim
        (fun h => h ▸ List.pairwise_singleton _ _) (fun h => List.mem_singleton.mp h ▸ List.pairwise_singleton _ _))
        (fun x => ?_)
      rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly, z2_eval_toMvPoly, extGateCircuit_evalHom]
      have h21 : x w2 = x w1 := congrArg x heq12.symm
      change (if x wz then (1 : ZMod 2) else 0) - (if x w1 then (1 : ZMod 2) else 0) * (if x w2 then 1 else 0) = _
      rw [h21]; cases hxz : x wz <;> cases hx1 : x w1 <;>
        simp only [z2_evalTerms, hxz, hx1, List.foldr_cons, List.foldr_nil, List.all_nil, List.all_cons,
          Bool.and_true, Bool.and_false, Bool.xor_false, Bool.xor_true, Bool.true_xor, Bool.false_xor] <;> decide
    let s1 := z2StepMP2 sBwd.out S.extSame (z2_sigma2 (.var vz) (litToFrege d.lit1))
      (sFwd.out.lines.length - 1) (sBwd.out.lines.length - 1)
      (by simpa only [z2_erDefToFrege, hl12, substFormula, z2_sigma2, fregeAnd, FregeFormula.neg] using hFwdL)
      (by simpa only [z2_erDefToFrege, hl12, substFormula, z2_sigma2, fregeAnd, FregeFormula.neg] using hBwdL)
      S.extSame_bd.1 S.extSame_bd.2 (z2_sigma2_bd hF_bd h1_bd) sBwd.maxF le_rfl hMσ
    have hgoal : (z2_xor (litToFrege d.lit1) (FregeFormula.var vz)).neg =
        (z2_polyToFrege (z2_canonTerms linePoly)).neg := by
      rw [hcan, z2_polyToFrege_pair]; dsimp only [z2_monToFrege]; rw [hFw1, hFwz]
    { out := s1.out, lt := Nat.lt_trans sFwd.lt (Nat.lt_trans sBwd.lt s1.lt),
      up := hup_ext (S.L + 3) le_rfl |> fun h => by have := s1.up; omega,
      maxF := s1.maxF, mono := fun i χ hi => s1.mono i χ (sBwd.mono i χ (sFwd.mono i χ hi)),
      last := by rw [← hgoal]; simpa only [substFormula, z2_sigma2, z2_xor, FregeFormula.neg] using s1.last }
  else
    have hdiff_can : ∀ {wA wB : Fin (2 * (n + m))}, wA.val < wB.val →
        (∀ x : Fin (2 * (n + m)) → Bool, (x w1 && x w2) = (x wA && x wB)) →
        z2_canonTerms linePoly = [[wz], [wA, wB]] := by
      intro wA wB hltAB hand
      have hs : [[wz], [wA, wB]].Pairwise (fun a b => z2_degLexLt a b = true) :=
        List.Pairwise.cons (fun _ hb => by rw [List.mem_singleton.mp hb]; simp [z2_degLexLt])
          (List.pairwise_singleton _ _)
      rw [hax_eq, hax_item]
      refine z2_canon_of_evalEq _ _ hs (fun s hs' => (List.mem_cons.mp hs').elim
        (fun h => h ▸ List.pairwise_singleton _ _)
        (fun h => List.mem_singleton.mp h ▸ List.Pairwise.cons
          (fun _ hb => List.mem_singleton.mp hb ▸ hltAB) (List.pairwise_singleton _ _))) (fun x => ?_)
      rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly, z2_eval_toMvPoly, extGateCircuit_evalHom]
      simp only [z2_evalTerms, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false, MvPolynomial.eval_X]
      have hb12 : (if x w1 then (1 : ZMod 2) else 0) * (if x w2 then 1 else 0) =
          if (x w1 && x w2) then 1 else 0 := by cases x w1 <;> cases x w2 <;> decide
      change (if x wz then (1 : ZMod 2) else 0) - (if x w1 then (1 : ZMod 2) else 0) * (if x w2 then 1 else 0) = _
      rw [hb12, hand x]; cases hxz : x wz <;> cases hxab : (x wA && x wB) <;>
        simp only [hxz, hxab, List.foldr_cons, List.foldr_nil, List.all_nil, List.all_cons,
          Bool.and_true, Bool.and_false, Bool.xor_false, Bool.xor_true, Bool.true_xor, Bool.false_xor] <;> decide
    let mkDiff := fun {wA wB : Fin (2 * (n + m))} (hltAB : wA.val < wB.val)
        (hand : ∀ x : Fin (2 * (n + m)) → Bool, (x w1 && x w2) = (x wA && x wB)) {rhsF : FregeFormula 3}
        (sch : ClosedFregeSchema 3 (((FregeFormula.var 0).imp (fregeAnd (FregeFormula.var 1) (FregeFormula.var 2))).imp
          (((fregeAnd (FregeFormula.var 1) (FregeFormula.var 2)).imp (FregeFormula.var 0)).imp
            (z2_xor (FregeFormula.var 0) rhsF).neg)))
        (hL : sch.steps.length ≤ S.L) (hM : ∀ χ ∈ efRun [] [] sch.steps, χ.formSize ≤ S.M)
        (hR : substFormula (z2_sigma3 (.var vz) (litToFrege d.lit1) (litToFrege d.lit2)) rhsF =
          fregeAnd (z2_pcrVarToFrege wA) (z2_pcrVarToFrege wB)) =>
      have hcan := hdiff_can hltAB hand
      let s1 := z2StepMP2 sBwd.out sch (z2_sigma3 (.var vz) (litToFrege d.lit1) (litToFrege d.lit2))
        (sFwd.out.lines.length - 1) (sBwd.out.lines.length - 1) hFwdL hBwdL hL hM
        (z2_sigma3_bd hF_bd h1_bd h2_bd) sBwd.maxF le_rfl hMσ
      have hgoal : (substFormula (z2_sigma3 (.var vz) (litToFrege d.lit1) (litToFrege d.lit2))
          (z2_xor (.var 0) rhsF).neg) = (z2_polyToFrege (z2_canonTerms linePoly)).neg := by
        rw [hcan, z2_polyToFrege_pair]; dsimp only [z2_monToFrege]
        simp only [substFormula, z2_sigma3, z2_xor, FregeFormula.neg, hFwz] at ⊢ hR; rw [hR]
      { out := s1.out, lt := Nat.lt_trans sFwd.lt (Nat.lt_trans sBwd.lt s1.lt),
        up := hup_ext (S.L + 3) le_rfl |> fun h => by have := s1.up; omega,
        maxF := s1.maxF, mono := fun i χ hi => s1.mono i χ (sBwd.mono i χ (sFwd.mono i χ hi)),
        last := by rw [← hgoal]; exact s1.last }
    if hlt12 : w1.val < w2.val then
      mkDiff hlt12 (fun _ => rfl) S.extDiffL S.extDiffL_bd.1 S.extDiffL_bd.2
        (by simp only [substFormula, z2_sigma3, fregeAnd, FregeFormula.neg, hFw1, hFw2])
    else
      mkDiff (by have : w1.val ≠ w2.val := fun hv => heq12 (Fin.ext hv); omega) (fun x => Bool.and_comm _ _)
        S.extDiffR S.extDiffR_bd.1 S.extDiffR_bd.2
        (by simp only [substFormula, z2_sigma3, fregeAnd, FregeFormula.neg, hFw1, hFw2])

private noncomputable def z2_emitBaseAxiom (S : Z2Schemas) {n m : Nat} (cnf : CNF n)
    (defs : List (ERExtDef (n + m))) (hextLen : defs.length = m)
    (hextVal : erExtDefsValid n m 0 defs = true) (D K Bline : Nat)
    (hcD : ∀ c ∈ cnf, c.length + 1 ≤ D) (hK4 : 4 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline)
    (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)) (hb : z2_efMaxForm b Bline)
    (idx : Nat) (hidx : idx < (extPCAxioms (ZMod 2) cnf defs).length)
    (linePoly : SparsePoly (ZMod 2) (2 * (n + m)))
    (hpoly : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly linePoly =
      (GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx).toMvPoly) :
    Z2StepOut b ((D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 20 * (S.L + 3)) Bline
      (z2_polyToFrege (z2_canonTerms linePoly)).neg :=
  have hax_eq : z2_canonTerms linePoly = z2_canonTerms (PNP.PolynomialCalculusPHP.mvPolyToSparsePoly
      (GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx).toMvPoly) := by
    refine z2_canon_of_evalEq _ _ (z2_canonTerms_sorted _).1 (z2_canonTerms_sorted _).2.1 (fun x => ?_)
    rw [hpoly, ← z2_evalTerms_canonTerms, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly]
  if h1 : idx < cnf.length then
    z2_emitBaseAxiomClause S cnf defs D K Bline hcD (by omega) hMσ b hb idx h1 hidx linePoly hax_eq
  else if h2 : idx < cnf.length + (n + m) then
    z2_emitBaseAxiomTwin S cnf defs D K Bline (by omega) hMσ b hb idx h1 h2 hidx linePoly hax_eq
  else
    z2_emitBaseAxiomExt S cnf defs hextLen hextVal D K Bline (by omega) hMσ b hb idx h2 hidx linePoly hax_eq

private noncomputable def z2_pcStepZero (S : Z2Schemas) {n m : Nat} {cnf : CNF n}
    {defs : List (ERExtDef (n + m))} {D K Bline : Nat} (hK4 : 4 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline)
    (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)) (hb : z2_efMaxForm b Bline)
    (p : SparsePoly (ZMod 2) (2 * (n + m))) (hp : z2_canonTerms p = []) :
    Σ' q : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege) × Nat,
      b.lines.length ≤ q.1.lines.length ∧
      q.1.lines.length ≤ b.lines.length +
        (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
          (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4)) ∧
      z2_efMaxForm q.1 Bline ∧ (∀ i χ, b.HasLine i χ → q.1.HasLine i χ) ∧
      q.1.HasLine q.2 (z2_polyToFrege (z2_canonTerms p)).neg :=
  have hBt := (z2_bt_ge (D := D) (by omega : 1 ≤ K)).1
  let sZ := z2StepSch b S.idImp (z2_sigma1 .falsum) S.idImp_bd.1 S.idImp_bd.2
    (z2_sigma1_bd (by simp only [FregeFormula.formSize]; omega)) hb le_rfl hMσ
  have hgoal : (FregeFormula.falsum.imp .falsum) = (z2_polyToFrege (z2_canonTerms p)).neg := by
    rw [hp, z2_polyToFrege_nil]; rfl
  ⟨(sZ.out, sZ.out.lines.length - 1), le_of_lt sZ.lt,
    by
      dsimp only
      have h1 := sZ.up
      have h2 : S.L ≤ 30 * (S.L + 4) := by omega
      exact le_trans h1 (Nat.add_le_add_left (le_trans h2 (Nat.le_add_left _ _)) _),
    sZ.maxF, sZ.mono, hgoal ▸ sZ.last⟩

private noncomputable def z2_pcStepLinComb (S : Z2Schemas) {n m : Nat} {cnf : CNF n}
    {defs : List (ERExtDef (n + m))} (D K Bline : Nat) (hD2N : 2 * (n + m) + 1 ≤ D) (hK4 : 4 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline)
    (prev : List (SparsePoly (ZMod 2) (2 * (n + m))))
    (hPrevLen : ∀ p ∈ prev, 2 * ((z2_canonTerms p).length + 1) ≤ K)
    (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)) (hb : z2_efMaxForm b Bline)
    (idxMap : Nat → Nat) (hMap : ∀ (i : Nat) (hi : i < prev.length),
      b.HasLine (idxMap i) (z2_polyToFrege (z2_canonTerms (prev[i]'hi))).neg)
    (ca cb : ZMod 2) (i j : Nat) (linePoly : SparsePoly (ZMod 2) (2 * (n + m)))
    (hi : i < prev.length) (hj : j < prev.length)
    (hp : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly linePoly =
      MvPolynomial.C ca * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (prev[i]'hi) +
      MvPolynomial.C cb * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (prev[j]'hj)) :
    Σ' q : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege) × Nat,
      b.lines.length ≤ q.1.lines.length ∧
      q.1.lines.length ≤ b.lines.length +
        (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
          (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4)) ∧
      z2_efMaxForm q.1 Bline ∧ (∀ i χ, b.HasLine i χ → q.1.HasLine i χ) ∧
      q.1.HasLine q.2 (z2_polyToFrege (z2_canonTerms linePoly)).neg :=
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hnorm_len : ∀ q : SparsePoly (ZMod 2) (2 * (n + m)), q ∈ prev →
      ∀ s ∈ z2_canonTerms q, s.length ≤ D := fun q _ s hs => by
    have := z2_pairwise_lt_len ((z2_canonTerms_sorted q).2.1 s hs); omega
  let P1 := z2_polyToFrege (z2_canonTerms (prev[i]'hi))
  let P2 := z2_polyToFrege (z2_canonTerms (prev[j]'hj))
  have hP1 : P1.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1) := z2_polySize_le D K _
    (hnorm_len _ (List.getElem_mem hi)) (by have := hPrevLen _ (List.getElem_mem hi); omega)
  have hP2 : P2.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1) := z2_polySize_le D K _
    (hnorm_len _ (List.getElem_mem hj)) (by have := hPrevLen _ (List.getElem_mem hj); omega)
  if ha0 : ca = 0 then
    if hb0 : cb = 0 then
      z2_pcStepZero S hK4 hMσ b hb linePoly (z2_canon_of_evalEq _ [] List.Pairwise.nil
        (fun _ h => nomatch h) (fun x => by rw [hp, ha0, hb0]; simp [z2_evalTerms]))
    else
      have hcan : z2_canonTerms linePoly = z2_canonTerms (prev[j]'hj) :=
        z2_canon_of_evalEq _ _ (z2_canonTerms_sorted _).1 (z2_canonTerms_sorted _).2.1 (fun x => by
          rw [hp, ha0, (hz2 cb).resolve_left hb0, ← z2_evalTerms_canonTerms]
          simp only [MvPolynomial.C_0, MvPolynomial.C_1, map_zero, zero_mul, zero_add, map_one, one_mul])
      ⟨(b, idxMap j), le_rfl, by simp, hb, fun _ _ h => h, by simpa only [hcan] using hMap j hj⟩
  else if hb0 : cb = 0 then
    have hcan : z2_canonTerms linePoly = z2_canonTerms (prev[i]'hi) :=
      z2_canon_of_evalEq _ _ (z2_canonTerms_sorted _).1 (z2_canonTerms_sorted _).2.1 (fun x => by
        rw [hp, (hz2 ca).resolve_left ha0, hb0, ← z2_evalTerms_canonTerms]
        simp only [MvPolynomial.C_0, MvPolynomial.C_1, map_one, one_mul, map_zero, zero_mul, add_zero])
    ⟨(b, idxMap i), le_rfl, by simp, hb, fun _ _ h => h, by simpa only [hcan] using hMap i hi⟩
  else
    have hcan : z2_canonTerms linePoly =
        z2_symDiffSorted (z2_canonTerms (prev[i]'hi)) (z2_canonTerms (prev[j]'hj)) := by
      have hs := z2_symDiffSorted_sorted (z2_canonTerms (prev[i]'hi)) (z2_canonTerms (prev[j]'hj))
        (z2_canonTerms_sorted _).1 (z2_canonTerms_sorted _).1
      refine z2_canon_of_evalEq _ _ hs.1 (fun s hsm => (hs.2.1 s hsm).elim
        ((z2_canonTerms_sorted _).2.1 s) ((z2_canonTerms_sorted _).2.1 s)) (fun x => ?_)
      rw [hp, (hz2 ca).resolve_left ha0, (hz2 cb).resolve_left hb0, map_add, map_mul, map_mul,
        MvPolynomial.C_1, map_one, one_mul, one_mul,
        z2_evalTerms_canonTerms, z2_evalTerms_canonTerms, z2_evalTerms_symDiffSorted]
      cases hi' : z2_evalTerms (z2_canonTerms (prev[i]'hi)) x <;>
        cases hj' : z2_evalTerms (z2_canonTerms (prev[j]'hj)) x <;>
        simp only [hi', hj', Bool.xor_false, Bool.xor_true, Bool.true_xor, Bool.false_xor] <;> decide
    have hKL : (z2_canonTerms (prev[i]'hi)).length + (z2_canonTerms (prev[j]'hj)).length + 1 ≤ K := by
      have h1 := hPrevLen _ (List.getElem_mem hi); have h2 := hPrevLen _ (List.getElem_mem hj); omega
    let sSym := z2_emitSymDiffIff S D K Bline (z2_canonTerms (prev[i]'hi)) (z2_canonTerms (prev[j]'hj))
      b hb (hnorm_len _ (List.getElem_mem hi)) (hnorm_len _ (List.getElem_mem hj)) hKL hMσ
    have hsum_len : (z2_symDiffSorted (z2_canonTerms (prev[i]'hi)) (z2_canonTerms (prev[j]'hj))).length ≤ K := by
      have := (z2_symDiffSorted_mem_len (z2_canonTerms (prev[i]'hi)) (z2_canonTerms (prev[j]'hj))).2; omega
    have hPsum : (z2_polyToFrege (z2_symDiffSorted (z2_canonTerms (prev[i]'hi))
        (z2_canonTerms (prev[j]'hj)))).formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1) :=
      z2_polySize_le D K _ (fun s hs' => (z2_symDiffSorted_mem_len _ _).1 s hs' |>.elim
        (hnorm_len _ (List.getElem_mem hi) s) (hnorm_len _ (List.getElem_mem hj) s)) hsum_len
    let sNeg := z2StepMP3 sSym.out S.negXorNeg (z2_sigma3 P1 P2
        (z2_polyToFrege (z2_symDiffSorted (z2_canonTerms (prev[i]'hi)) (z2_canonTerms (prev[j]'hj)))))
      (idxMap i) (idxMap j) (sSym.out.lines.length - 1)
      (sSym.mono _ _ (hMap i hi)) (sSym.mono _ _ (hMap j hj)) sSym.last
      S.negXorNeg_bd.1 S.negXorNeg_bd.2 (z2_sigma3_bd (le_trans hP1 (by omega))
        (le_trans hP2 (by omega)) (le_trans hPsum (by omega))) sSym.maxF le_rfl hMσ
    ⟨(sNeg.out, sNeg.out.lines.length - 1), le_of_lt (Nat.lt_trans sSym.lt sNeg.lt),
      by dsimp only
         have h1 := sSym.up; have h2 := sNeg.up; have hL := S.L_pos
         have hm := Nat.mul_le_mul_right ((24 * K + 8) * (S.L + 3)) hKL
         have hk2 : 24 * K ≤ 24 * K * K := by simpa using Nat.mul_le_mul_left (24 * K) (by omega : 1 ≤ K)
         have hkk := Nat.mul_le_mul_left K
           (Nat.mul_le_mul_right (S.L + 3) (by omega : 24 * K + 8 ≤ 24 * K * K + 16 * K + D + 16))
         have hsum1 : sNeg.out.lines.length ≤
             b.lines.length + (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) + 30 * (S.L + 4)) := by omega
         exact le_trans hsum1 (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _),
      sNeg.maxF, fun k χ hk => sNeg.mono k χ (sSym.mono k χ hk),
      by rw [hcan]; simpa only [substFormula, z2_sigma3, FregeFormula.neg] using sNeg.last⟩

private noncomputable def z2_pcStepMulVar (S : Z2Schemas) {n m : Nat} {cnf : CNF n}
    {defs : List (ERExtDef (n + m))} (D K Bline : Nat) (hD2N : 2 * (n + m) + 1 ≤ D) (hK4 : 4 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline)
    (prev : List (SparsePoly (ZMod 2) (2 * (n + m))))
    (hPrevLen : ∀ p ∈ prev, 2 * ((z2_canonTerms p).length + 1) ≤ K)
    (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)) (hb : z2_efMaxForm b Bline)
    (idxMap : Nat → Nat) (hMap : ∀ (i : Nat) (hi : i < prev.length),
      b.HasLine (idxMap i) (z2_polyToFrege (z2_canonTerms (prev[i]'hi))).neg)
    (v : Fin (2 * (n + m))) (i : Nat) (linePoly : SparsePoly (ZMod 2) (2 * (n + m))) (hi : i < prev.length)
    (hp : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly linePoly =
      MvPolynomial.X v * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (prev[i]'hi)) :
    Σ' q : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege) × Nat,
      b.lines.length ≤ q.1.lines.length ∧
      q.1.lines.length ≤ b.lines.length +
        (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
          (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4)) ∧
      z2_efMaxForm q.1 Bline ∧ (∀ i χ, b.HasLine i χ → q.1.HasLine i χ) ∧
      q.1.HasLine q.2 (z2_polyToFrege (z2_canonTerms linePoly)).neg :=
  have hnorm_len : ∀ s ∈ z2_canonTerms (prev[i]'hi), s.length ≤ D :=
    fun s hs => by have := z2_pairwise_lt_len ((z2_canonTerms_sorted _).2.1 s hs); omega
  have hcan : z2_canonTerms linePoly = z2_mulVarSorted v (z2_canonTerms (prev[i]'hi)) := by
    have hs := z2_mulVarSorted_spec v (z2_canonTerms (prev[i]'hi)) (z2_canonTerms_sorted _).2.1
    refine z2_canon_of_evalEq _ _ hs.1 hs.2.1 (fun x => ?_)
    rw [hp, map_mul, MvPolynomial.eval_X, z2_evalTerms_canonTerms, hs.2.2.2 x]
    cases hxv : x v <;> cases hxm : z2_evalTerms (z2_canonTerms (prev[i]'hi)) x <;>
      simp only [hxv, hxm, Bool.and_true, Bool.and_false] <;> decide
  have hP1 := z2_polySize_le D K _ hnorm_len (by have := hPrevLen _ (List.getElem_mem hi); omega)
  have hw_cap : (z2_pcrVarToFrege v).formSize ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
    have hv_sz := z2_pcrVarToFrege_formSize v; have hBt := (z2_bt_ge (D := D) (by omega : 1 ≤ K)).1; omega
  let sAnd := z2StepMP1 b S.negAndL
    (z2_sigma2 (z2_pcrVarToFrege v) (z2_polyToFrege (z2_canonTerms (prev[i]'hi))))
    (idxMap i) (hMap i hi) S.negAndL_bd.1 S.negAndL_bd.2 (z2_sigma2_bd hw_cap (by omega)) hb le_rfl hMσ
  let sMul := z2_emitMulVarIff S D K Bline v hD2N (z2_canonTerms (prev[i]'hi)) sAnd.out sAnd.maxF
    (z2_canonTerms_sorted _).2.1 (by have := hPrevLen _ (List.getElem_mem hi); omega) hMσ
  have hm_spec := z2_mulVarSorted_spec v (z2_canonTerms (prev[i]'hi)) (z2_canonTerms_sorted _).2.1
  have hPmul := z2_polySize_le D K _ (fun s hs => by have := z2_pairwise_lt_len (hm_spec.2.1 s hs); omega)
    (by have := hPrevLen _ (List.getElem_mem hi); have := hm_spec.2.2.1; omega)
  let sNeg := z2StepMP2 sMul.out S.negOfIff
    (z2_sigma2 (fregeAnd (z2_pcrVarToFrege v) (z2_polyToFrege (z2_canonTerms (prev[i]'hi))))
      (z2_polyToFrege (z2_mulVarSorted v (z2_canonTerms (prev[i]'hi)))))
    (sAnd.out.lines.length - 1) (sMul.out.lines.length - 1) (sMul.mono _ _ sAnd.last) sMul.last
    S.negOfIff_bd.1 S.negOfIff_bd.2
    (z2_sigma2_bd (by rw [z2_fregeAnd_formSize]; have := z2_pcrVarToFrege_formSize v; omega) (by omega))
    sMul.maxF le_rfl hMσ
  ⟨(sNeg.out, sNeg.out.lines.length - 1), le_of_lt (Nat.lt_trans sAnd.lt (Nat.lt_trans sMul.lt sNeg.lt)),
    by dsimp only
       have h1 := sAnd.up; have h2 := sMul.up; have h3 := sNeg.up; have hL := S.L_pos
       have hm := Nat.mul_le_mul_right ((24 * K * K + 16 * K + D + 16) * (S.L + 3))
         (by have := hPrevLen _ (List.getElem_mem hi); omega : (z2_canonTerms (prev[i]'hi)).length + 1 ≤ K)
       have hsum1 : sNeg.out.lines.length ≤
           b.lines.length + (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) + 30 * (S.L + 4)) := by omega
       exact le_trans hsum1 (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _),
    sNeg.maxF, fun k χ hk => sNeg.mono k χ (sMul.mono k χ (sAnd.mono k χ hk)),
    by rw [hcan]; simpa only [substFormula, z2_sigma2, FregeFormula.neg] using sNeg.last⟩

private noncomputable def z2_pcLinesLoop (S : Z2Schemas) {n m : Nat} (cnf : CNF n)
    (defs : List (ERExtDef (n + m))) (hextLen : defs.length = m)
    (hextVal : erExtDefsValid n m 0 defs = true) (D K Bline : Nat)
    (hD2N : 2 * (n + m) + 1 ≤ D) (hcD : ∀ c ∈ cnf, c.length + 1 ≤ D) (hK4 : 4 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    ∀ (lines : List (PNP.PolynomialCalculusPHP.PCLine (ZMod 2) (2 * (n + m))))
      (prev : List (SparsePoly (ZMod 2) (2 * (n + m)))),
      (∀ p ∈ prev, 2 * ((z2_canonTerms p).length + 1) ≤ K) →
      (∀ l ∈ lines, 2 * ((z2_canonTerms l.poly).length + 1) ≤ K) →
      PNP.PolynomialCalculusPHP.PCValid (extPCAxioms (ZMod 2) cnf defs) prev lines →
      ∀ (b : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege)),
        z2_efMaxForm b Bline → ∀ (idxMap : Nat → Nat),
        (∀ (i : Nat) (hi : i < prev.length),
          b.HasLine (idxMap i) (z2_polyToFrege (z2_canonTerms (prev[i]'hi))).neg) →
        ∀ (prevLast : Nat),
          (∀ hne : prev ≠ [],
            b.HasLine prevLast (z2_polyToFrege (z2_canonTerms (prev.getLast hne))).neg) →
          Σ' res : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege) × Nat,
            b.lines.length ≤ res.1.lines.length ∧
            res.1.lines.length ≤ b.lines.length + lines.length *
              (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
                (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4)) ∧
            z2_efMaxForm res.1 Bline ∧
            (∀ i χ, b.HasLine i χ → res.1.HasLine i χ) ∧
            ∀ hne : (prev ++ lines.map PNP.PolynomialCalculusPHP.PCLine.poly) ≠ [],
              res.1.HasLine res.2
                (z2_polyToFrege (z2_canonTerms ((prev ++ lines.map
                  PNP.PolynomialCalculusPHP.PCLine.poly).getLast hne))).neg
  | [], prev, _, _, _, b, hb, _, _, prevLast, hPrevLast =>
      ⟨(b, prevLast), le_rfl, by simp, hb, fun _ _ h => h, fun hne => by
        simp only [List.map_nil, List.append_nil] at hne ⊢; exact hPrevLast hne⟩
  | line :: rest, prev, hPrevLen, hLinesLen, hVal, b, hb, idxMap, hMap, _prevLast, _ =>
      let perBd := K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
        (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4)
      have hLineLen : 2 * ((z2_canonTerms line.poly).length + 1) ≤ K := hLinesLen line List.mem_cons_self
      let stepRes : Σ' p : EFBuilder (cnf.map clauseToFrege) (defs.map z2_erDefToFrege) × Nat,
          b.lines.length ≤ p.1.lines.length ∧ p.1.lines.length ≤ b.lines.length + perBd ∧
          z2_efMaxForm p.1 Bline ∧ (∀ i χ, b.HasLine i χ → p.1.HasLine i χ) ∧
          p.1.HasLine p.2 (z2_polyToFrege (z2_canonTerms line.poly)).neg :=
        match hr : line.rule with
        | .zeroStep =>
            have hz : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly line.poly = 0 := by
              have h := hVal.1; unfold PNP.PolynomialCalculusPHP.PCLine.Valid at h; rw [hr] at h; exact h
            z2_pcStepZero S hK4 hMσ b hb line.poly (z2_canon_of_evalEq _ [] List.Pairwise.nil
              (fun _ h => nomatch h) (fun _ => by simp only [hz, map_zero, z2_evalTerms]; rfl))
        | .boolStep v =>
            have hv : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly line.poly =
                (boolAxiomCircuit (ZMod 2) v).toMvPoly := by
              have h := hVal.1; unfold PNP.PolynomialCalculusPHP.PCLine.Valid at h; rw [hr] at h; exact h
            z2_pcStepZero S hK4 hMσ b hb line.poly (z2_canon_of_evalEq _ [] List.Pairwise.nil
              (fun _ h => nomatch h) (fun x => by
                rw [hv, z2_eval_toMvPoly, PNP.IdealProofSystem.evalHom_boolAxiomCircuit]
                simp only [z2_evalTerms]
                cases hx : x v <;> simp only [hx, Bool.false_eq_true, ↓reduceIte]
                · exact zero_sub 0
                · exact sub_self 1))
        | .axiomStep idx =>
            have hax' : ∃ hidx : idx < (extPCAxioms (ZMod 2) cnf defs).length,
                PNP.PolynomialCalculusPHP.sparsePolyToMvPoly line.poly =
                  (GetElem.getElem (extPCAxioms (ZMod 2) cnf defs) idx hidx).toMvPoly := by
              have h := hVal.1; unfold PNP.PolynomialCalculusPHP.PCLine.Valid at h; rw [hr] at h; exact h
            if hidx : idx < (extPCAxioms (ZMod 2) cnf defs).length then
              let sA := z2_emitBaseAxiom S cnf defs hextLen hextVal D K Bline hcD hK4 hMσ
                b hb idx hidx line.poly (Exists.elim hax' fun _ h => h)
              ⟨(sA.out, sA.out.lines.length - 1), le_of_lt sA.lt,
                by dsimp only [perBd]; have := sA.up; have := S.L_pos; omega,
                sA.maxF, sA.mono, sA.last⟩
            else False.elim (Exists.elim hax' fun h _ => hidx h)
        | .linCombStep ca cb i j =>
            have hlc' : ∃ hi : i < prev.length, ∃ hj : j < prev.length,
                PNP.PolynomialCalculusPHP.sparsePolyToMvPoly line.poly =
                  MvPolynomial.C ca * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (prev[i]'hi) +
                  MvPolynomial.C cb * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (prev[j]'hj) := by
              have h := hVal.1; unfold PNP.PolynomialCalculusPHP.PCLine.Valid at h; rw [hr] at h; exact h
            if hi : i < prev.length then
              if hj : j < prev.length then
                z2_pcStepLinComb S D K Bline hD2N hK4 hMσ prev hPrevLen b hb idxMap hMap
                  ca cb i j line.poly hi hj (Exists.elim hlc' fun _ h => Exists.elim h fun _ h2 => h2)
              else False.elim (Exists.elim hlc' fun _ h => Exists.elim h fun h2 _ => hj h2)
            else False.elim (Exists.elim hlc' fun h _ => hi h)
        | .mulVarStep v i =>
            have hm' : ∃ hi : i < prev.length,
                PNP.PolynomialCalculusPHP.sparsePolyToMvPoly line.poly =
                  MvPolynomial.X v * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (prev[i]'hi) := by
              have h := hVal.1; unfold PNP.PolynomialCalculusPHP.PCLine.Valid at h; rw [hr] at h; exact h
            if hi : i < prev.length then
              z2_pcStepMulVar S D K Bline hD2N hK4 hMσ prev hPrevLen b hb idxMap hMap
                v i line.poly hi (Exists.elim hm' fun _ h => h)
            else False.elim (Exists.elim hm' fun h _ => hi h)
      let prev' := prev ++ [line.poly]
      let idxMap' : Nat → Nat := fun k => if k = prev.length then stepRes.1.2 else idxMap k
      have hPrevLen' : ∀ p ∈ prev', 2 * ((z2_canonTerms p).length + 1) ≤ K := fun p hp => by
        rcases List.mem_append.mp hp with hp0 | hp1
        · exact hPrevLen p hp0
        · rw [List.mem_singleton.mp hp1]; exact hLineLen
      have hMap' : ∀ (k : Nat) (hk : k < prev'.length),
          stepRes.1.1.HasLine (idxMap' k)
            (z2_polyToFrege (z2_canonTerms (prev'[k]'hk))).neg := by
        intro k hk
        by_cases hlt : k < prev.length
        · have hne : k ≠ prev.length := by omega
          simp only [prev', idxMap', hne, ↓reduceIte, List.getElem_append_left hlt]
          exact stepRes.2.2.2.2.1 _ _ (hMap k hlt)
        · rw [List.length_append, List.length_singleton] at hk
          have hkeq : k = prev.length := by omega
          subst hkeq
          simp only [prev', idxMap', ↓reduceIte, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
          exact stepRes.2.2.2.2.2
      have hPrevLast' : ∀ hne : prev' ≠ [],
          stepRes.1.1.HasLine stepRes.1.2
            (z2_polyToFrege (z2_canonTerms (prev'.getLast hne))).neg := fun hne => by
        dsimp only [prev']; rw [List.getLast_append_singleton]; exact stepRes.2.2.2.2.2
      let sRest := z2_pcLinesLoop S cnf defs hextLen hextVal D K Bline hD2N hcD hK4 hMσ
        rest prev' hPrevLen' (fun l hl => hLinesLen l (List.mem_cons_of_mem _ hl))
        hVal.2 stepRes.1.1 stepRes.2.2.2.1 idxMap' hMap' stepRes.1.2 hPrevLast'
      ⟨sRest.1, le_trans stepRes.2.1 sRest.2.1,
        by
          have h1 := stepRes.2.2.1; have h2 := sRest.2.2.1
          have hlen : (line :: rest).length * perBd = perBd + rest.length * perBd := by
            simp only [List.length_cons]; ring
          change sRest.1.1.lines.length ≤ b.lines.length + (line :: rest).length * perBd
          rw [hlen]
          have hstep : stepRes.1.1.lines.length ≤ b.lines.length + perBd := h1
          have hrest : sRest.1.1.lines.length ≤ stepRes.1.1.lines.length + rest.length * perBd := h2
          omega,
        sRest.2.2.2.1, fun k χ hk => sRest.2.2.2.2.1 k χ (stepRes.2.2.2.2.1 k χ hk),
        fun hne => by
          have hlast := sRest.2.2.2.2.2 (by simp [prev'])
          simpa only [prev', List.map_cons, List.append_assoc, List.singleton_append] using hlast⟩

private theorem z2_fregeListFormSize_le {N : Nat} (fs : List (FregeFormula N)) (B : Nat)
    (hB : ∀ φ ∈ fs, φ.formSize ≤ B) : fregeListFormSize fs ≤ fs.length * B := by
  have hgo : ∀ (init : Nat),
      fs.foldl (fun acc φ => acc + φ.formSize) init ≤ init + fs.length * B := by
    induction fs with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        have hx := hB x List.mem_cons_self
        have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy)) (init + x.formSize)
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        omega
  simpa only [fregeListFormSize, Nat.zero_add] using hgo 0

private theorem z2_one_le_formSize {N : Nat} : ∀ φ : FregeFormula N, 1 ≤ φ.formSize
  | .var _ => le_rfl
  | .falsum => le_rfl
  | .imp α β => by
      have := z2_one_le_formSize α; have := z2_one_le_formSize β
      dsimp only [FregeFormula.formSize]; omega

private theorem z2_length_le_fregeListFormSize {N : Nat} (fs : List (FregeFormula N)) :
    fs.length ≤ fregeListFormSize fs := by
  have hgo : ∀ (init : Nat),
      init + fs.length ≤ fs.foldl (fun acc φ => acc + φ.formSize) init := by
    induction fs with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        have hx := z2_one_le_formSize x
        have hxs := ih (init + x.formSize)
        simp only [List.foldl_cons, List.length_cons]
        omega
  simpa only [fregeListFormSize, Nat.zero_add] using hgo 0

private theorem z2_clause_len_le_cnfSize {n : Nat} :
    ∀ {cnf : CNF n} {c : Clause n}, c ∈ cnf → c.length ≤ cnfSize cnf
  | [], _, h => nomatch h
  | x :: xs, c, h => by
      dsimp only [cnfSize]
      rcases List.mem_cons.mp h with rfl | htl
      · omega
      · have := z2_clause_len_le_cnfSize htl; omega

private theorem z2_extPC_arith (SL SM Z D K Bt Bline outLen : Nat)
    (hSL : 1 ≤ SL) (hSM : 1 ≤ SM) (hZ2 : 2 ≤ Z) (hD_le : D ≤ 2 * Z) (hK_le : K ≤ 2 * Z)
    (hBt : Bt = (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hBl : Bline = SM * (1 + (10 * Bt + 20)) + 64)
    (hlen_lines : Nat) (hlz : hlen_lines ≤ Z)
    (hout : outLen ≤ 0 + hlen_lines *
      (K * ((24 * K * K + 16 * K + D + 16) * (SL + 3)) +
        (D + 1) * (10 * (SL + 4) + (D + 3) * (SL + 3)) + 30 * (SL + 4)) + (SL + 1)) :
    11 * Z + outLen * Bline ≤ (SM + 100) * (SL + 10) * 650000 * Z ^ 8 := by
  have hZ1 : ∀ k : Nat, 1 ≤ Z ^ k := fun k => Nat.one_le_pow k Z (by omega)
  have hBt_bd : Bt ≤ 225 * Z ^ 4 := by
    have hK3 : K ^ 3 ≤ 8 * Z ^ 3 := le_trans (Nat.pow_le_pow_left hK_le 3) (le_of_eq (by ring))
    have hK3p : K ^ 3 + 1 ≤ 9 * Z ^ 3 := by have := hZ1 3; omega
    calc Bt = (8 * (D + 1) + 5) * (K ^ 3 + 1) := hBt
      _ ≤ (25 * Z) * (9 * Z ^ 3) := Nat.mul_le_mul (by omega) hK3p
      _ = 225 * Z ^ 4 := by ring
  have hBline_bd : Bline ≤ (SM + 100) * 2300 * Z ^ 4 := by
    have hm := Nat.mul_le_mul_left SM (by omega : 1 + (10 * Bt + 20) ≤ 2250 * Z ^ 4 + 21)
    have h4 := hZ1 4; rw [hBl]; nlinarith
  have hper_bd : K * ((24 * K * K + 16 * K + D + 16) * (SL + 3)) +
      (D + 1) * (10 * (SL + 4) + (D + 3) * (SL + 3)) + 30 * (SL + 4) ≤ 280 * Z ^ 3 * (SL + 4) := by
    have hK2 : K * K ≤ 4 * Z * Z := by nlinarith
    have hZ4sq : 4 ≤ Z ^ 2 := by nlinarith
    have h1 : 24 * K * K + 16 * K + D + 16 ≤ 120 * Z ^ 2 := by nlinarith
    have h2 : K * ((24 * K * K + 16 * K + D + 16) * (SL + 3)) ≤ (2 * Z) * (120 * Z ^ 2 * (SL + 4)) :=
      Nat.mul_le_mul hK_le (Nat.mul_le_mul h1 (by omega))
    have h3 : (D + 1) * (10 * (SL + 4) + (D + 3) * (SL + 3)) ≤ (3 * Z) * ((5 * Z + 10) * (SL + 4)) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    have hZcu : Z ^ 3 = Z * Z * Z := by ring
    have h4a : 3 * Z * (5 * Z + 10) ≤ 30 * Z ^ 3 := by nlinarith
    have h4 : (3 * Z) * ((5 * Z + 10) * (SL + 4)) ≤ 30 * Z ^ 3 * (SL + 4) := by nlinarith
    have h8z3 : 8 ≤ Z ^ 3 := by nlinarith
    have h5 : 30 * (SL + 4) ≤ 8 * Z ^ 3 * (SL + 4) := by nlinarith
    have h2' : (2 * Z) * (120 * Z ^ 2 * (SL + 4)) = 240 * Z ^ 3 * (SL + 4) := by ring
    nlinarith
  have hlines_tot : outLen ≤ 281 * Z ^ 4 * (SL + 4) := by
    have hZ4 := hZ1 4
    have hlp := Nat.mul_le_mul hlz hper_bd
    have hsl : SL + 1 ≤ Z ^ 4 * (SL + 4) := by nlinarith
    have hzr : Z * (280 * Z ^ 3 * (SL + 4)) = 280 * Z ^ 4 * (SL + 4) := by ring
    calc outLen
        ≤ 0 + hlen_lines * (K * ((24 * K * K + 16 * K + D + 16) * (SL + 3)) +
            (D + 1) * (10 * (SL + 4) + (D + 3) * (SL + 3)) + 30 * (SL + 4)) + (SL + 1) := hout
      _ ≤ 0 + Z * (280 * Z ^ 3 * (SL + 4)) + Z ^ 4 * (SL + 4) := by omega
      _ = 281 * Z ^ 4 * (SL + 4) := by rw [Nat.zero_add, hzr]; ring
  have hmul_tot := Nat.mul_le_mul hlines_tot hBline_bd
  have hZ8 := hZ1 8
  have hZZ8 : Z ≤ Z ^ 8 := Nat.le_self_pow (by omega) Z
  have hexp_eq : (281 * Z ^ 4 * (SL + 4)) * ((SM + 100) * 2300 * Z ^ 4) =
      (SM + 100) * (SL + 4) * 646300 * Z ^ 8 := by ring
  have h11 : 11 * Z ≤ (SM + 100) * (SL + 10) * 3700 * Z ^ 8 := by nlinarith
  have hmain : (SM + 100) * (SL + 4) * 646300 * Z ^ 8 ≤
      (SM + 100) * (SL + 10) * 646300 * Z ^ 8 := by nlinarith
  have hC : (SM + 100) * (SL + 10) * 650000 * Z ^ 8 =
      (SM + 100) * (SL + 10) * 3700 * Z ^ 8 +
      (SM + 100) * (SL + 10) * 646300 * Z ^ 8 := by ring
  omega

private noncomputable def z2_compileExtPC (S : Z2Schemas) {n : Nat} {cnf : CNF n}
    (π : ExtPCProof (ZMod 2) cnf) :
    { πEF : EFProof cnf //
      πEF.symbolSize ≤ (S.M + 100) * (S.L + 10) * 650000 * (π.size + cnfSize cnf + n + 2) ^ 8 } :=
  let m := π.extCount; let Z := π.size + cnfSize cnf + n + 2
  let D := max (2 * (n + m) + 1) (cnfSize cnf + 2); let K := 2 * π.size + 4
  let Bt := (8 * (D + 1) + 5) * (K ^ 3 + 1); let Bline := S.M * (1 + (10 * Bt + 20)) + 64
  have hm_le : m ≤ π.size := Nat.le_add_right _ _
  have hD_le : D ≤ 2 * Z := by dsimp only [D, Z]; omega
  have hK_le : K ≤ 2 * Z := by dsimp only [K, Z]; omega
  have hcD : ∀ c ∈ cnf, c.length + 1 ≤ D := fun c hc => by
    have := z2_clause_len_le_cnfSize hc; dsimp only [D]; omega
  have hLinesLen : ∀ l ∈ π.pcProof.lines, 2 * ((z2_canonTerms l.poly).length + 1) ≤ K := fun l hl => by
    have h1 := (z2_canonTerms_sorted l.poly).2.2.1
    have h2 := PNP.PolynomialCalculusPHP.sparsePoly_length_le_symbolSize l.poly
    have hmem_le : ∀ (a : Nat) (xs : List Nat), a ∈ xs → a ≤ xs.sum := fun a xs h => by
      induction xs with
      | nil => cases h
      | cons y ys ih => rcases List.mem_cons.mp h with rfl | htl; simp; have := ih htl; simp; omega
    have h3 : SparsePoly.symbolSize l.poly + 1 ≤ π.pcProof.size := by
      dsimp only [PNP.PolynomialCalculusPHP.PCProof.size]
      have hs := hmem_le (SparsePoly.symbolSize l.poly + 1)
        (π.pcProof.lines.map fun l => SparsePoly.symbolSize l.poly + 1) (List.mem_map.mpr ⟨l, hl, rfl⟩)
      omega
    have h4 : π.pcProof.size ≤ π.size := Nat.le_add_left _ _; dsimp only [K]; omega
  let b0 : EFBuilder (cnf.map clauseToFrege) (π.extDefs.map z2_erDefToFrege) := EFBuilder.empty _ _
  let loop := z2_pcLinesLoop S cnf π.extDefs π.extLen π.extValid D K Bline (by dsimp only [D]; omega) hcD
    (by dsimp only [K]; omega) (by dsimp only [Bline, Bt]; omega) π.pcProof.lines [] (fun _ h => nomatch h) hLinesLen
    π.pcProof.valid b0 (fun _ h => nomatch h) (fun _ => 0) (fun _ h => nomatch h) 0 (fun h => absurd rfl h)
  have hne : ([] ++ π.pcProof.lines.map PNP.PolynomialCalculusPHP.PCLine.poly) ≠ [] := by simp [π.pcProof.nonempty]
  have hlast := loop.2.2.2.2.2 hne
  have hlast_eq : ([] ++ π.pcProof.lines.map PNP.PolynomialCalculusPHP.PCLine.poly).getLast hne =
      (π.pcProof.lines.getLast π.pcProof.nonempty).poly := by simp [List.getLast_map]
  have hcan1 : z2_canonTerms (π.pcProof.lines.getLast π.pcProof.nonempty).poly = [[]] :=
    z2_canon_of_evalEq _ [[]] (List.pairwise_singleton _ _)
      (fun _ h => List.mem_singleton.mp h ▸ List.Pairwise.nil)
      (fun x => by rw [π.pcProof.derives_one, map_one]; simp [z2_evalTerms])
  let sBot := z2StepMP1 (Bσ := 1) (Bline := Bline) loop.1.1 S.botOfNotTop Fin.elim0 loop.1.2
    (by rwa [hlast_eq, hcan1, z2_polyToFrege_singleton] at hlast)
    S.botOfNotTop_bd.1 S.botOfNotTop_bd.2 (fun i => i.elim0) loop.2.2.2.1 le_rfl (by
      have hBt1 : 1 ≤ Bt := Nat.mul_pos (by omega) (Nat.succ_pos _)
      have hsm := Nat.mul_le_mul_left S.M (by omega : 1 + 1 ≤ 1 + (10 * Bt + 20))
      dsimp only [Bline]; omega)
  have hsteps_ne : sBot.out.steps ≠ [] := fun hnil => by
    have := sBot.lt; have hlen := sBot.out.lines_length; rw [hnil, List.length_nil] at hlen; omega
  let πEF : EFProof cnf := sBot.out.toDeriv (by rw [List.length_map]; exact π.extLen)
    (z2_erDefsValid_toFrege n m 0 π.extDefs π.extValid) hsteps_ne sBot.last
  have hbd : πEF.symbolSize ≤ (S.M + 100) * (S.L + 10) * 650000 * (π.size + cnfSize cnf + n + 2) ^ 8 := by
    have hlen_lines : π.pcProof.lines.length ≤ Z := by
      have hl1 := π.pcProof.lines_length_le_size; have hl2 := Nat.le_add_left π.pcProof.size π.extCount
      dsimp only [ExtPCProof.size, Z] at *; omega
    have hsz_ext : fregeListFormSize πEF.extDefs ≤ 11 * Z := by
      have h := z2_fregeListFormSize_le πEF.extDefs 11 (fun φ hφ => by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hφ; exact z2_erDefToFrege_formSize d)
      have hlen : πEF.extDefs.length = m := by dsimp only [m]; simp [πEF, EFBuilder.toDeriv, π.extLen]
      have hm_Z : m ≤ Z := by dsimp only [Z]; omega
      rw [hlen] at h; exact le_trans h (le_trans (Nat.mul_le_mul_right 11 hm_Z) (by rw [Nat.mul_comm]))
    have hsz_lines : fregeListFormSize (efRun πEF.extDefs [] πEF.steps) ≤ sBot.out.lines.length * Bline := by
      rw [show efRun πEF.extDefs [] πEF.steps = sBot.out.lines from sBot.out.lines_eq.symm]
      exact z2_fregeListFormSize_le sBot.out.lines Bline (fun φ hφ => sBot.maxF φ hφ)
    have hout_bd : sBot.out.lines.length ≤ 0 + π.pcProof.lines.length *
        (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
          (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4)) + (S.L + 1) := by
      have hb0_len : b0.lines.length = 0 := rfl
      calc sBot.out.lines.length
          ≤ loop.1.1.lines.length + (S.L + 1) := sBot.up
        _ ≤ (b0.lines.length + π.pcProof.lines.length *
              (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
                (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4))) + (S.L + 1) :=
            Nat.add_le_add_right loop.2.2.1 _
        _ = 0 + π.pcProof.lines.length *
              (K * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
                (D + 1) * (10 * (S.L + 4) + (D + 3) * (S.L + 3)) + 30 * (S.L + 4)) + (S.L + 1) := by
            rw [hb0_len]
    have har := z2_extPC_arith S.L S.M Z D K Bt Bline sBot.out.lines.length
      S.L_pos S.M_pos (by dsimp only [Z]; omega) hD_le hK_le rfl rfl π.pcProof.lines.length hlen_lines hout_bd
    dsimp only [EFProof.symbolSize, EFDeriv.symbolSize, Z] at *
    omega
  ⟨πEF, hbd⟩

/-- **Polynomial-Size Compilation `ExtPC_{𝔽₂} ≤_p EF` (`extPC_zmod2_p_simulates_in_ef`):**
Every `ExtPCProof (ZMod 2) cnf` translates constructively into a Cook–Reckhow `EFProof cnf`
of polynomial symbol size (`O((|π| + |cnf| + n + 2) ^ 8)`). -/
theorem extPC_zmod2_p_simulates_in_ef :
    PSimulates PNP.ExtendedResAndPR.efSymbolSystem (extPCCNFSystem (ZMod 2)) := by
  classical
  obtain ⟨S, -⟩ := z2Schemas_exists
  refine ⟨(S.M + 100) * (S.L + 10) * 650000, 8, fun {n cnf} π => ?_⟩
  exact ⟨(z2_compileExtPC S π).1, (z2_compileExtPC S π).2⟩

/-- **Polynomial Equivalence `ExtPC_{𝔽₂} ≡_p EF` (`extPC_zmod2_p_equiv_ef`):**
over `𝔽₂`, Extended Polynomial Calculus and symbol-measured Extended Frege mutually `p`-simulate
one another. -/
theorem extPC_zmod2_p_equiv_ef :
    PSimulates (extPCCNFSystem (ZMod 2)) PNP.ExtendedResAndPR.efSymbolSystem ∧
    PSimulates PNP.ExtendedResAndPR.efSymbolSystem (extPCCNFSystem (ZMod 2)) :=
  ⟨ef_p_simulates_in_extPC (ZMod 2), extPC_zmod2_p_simulates_in_ef⟩

/-! ## Section 5: Universal Expander `EF` / `ExtPC` Upper Bounds & All-Field `PC ⊊_p ExtPC` -/

/-! ### Part A: Selector-Guarded `EF` Lifting & Polynomial `EF` Refutation of `expanderMod2CNF` -/

private def z2_liftSubstVar {N₁ N₂ m₁ m₂ : Nat} (f : Fin N₁ → Fin N₂) (off : Nat)
    (hoff : off + m₁ ≤ m₂) (i : Fin (N₁ + m₁)) : FregeFormula (N₂ + m₂) :=
  if hi : i.val < N₁ then .var (Fin.castAdd m₂ (f ⟨i.val, hi⟩))
  else .var ⟨N₂ + off + (i.val - N₁), by omega⟩

private theorem z2_liftSubstVar_formSize {N₁ N₂ m₁ m₂ : Nat} (f : Fin N₁ → Fin N₂)
    (off : Nat) (hoff : off + m₁ ≤ m₂) :
    ∀ φ : FregeFormula (N₁ + m₁),
      (substFormula (z2_liftSubstVar f off hoff) φ).formSize = φ.formSize
  | .var i => by
      dsimp only [substFormula, z2_liftSubstVar]
      split_ifs <;> rfl
  | .falsum => rfl
  | .imp α β => by
      simp only [substFormula, FregeFormula.formSize,
        z2_liftSubstVar_formSize f off hoff α, z2_liftSubstVar_formSize f off hoff β]

private theorem z2_liftSubstVar_lift {N₁ N₂ m₁ m₂ : Nat} (f : Fin N₁ → Fin N₂)
    (off : Nat) (hoff : off + m₁ ≤ m₂) :
    ∀ φ : FregeFormula N₁,
      substFormula (z2_liftSubstVar f off hoff) (liftFormula m₁ φ) =
        liftFormula m₂ (substFormula (fun v => .var (f v)) φ)
  | .var v => by
      simp only [liftFormula, substFormula, z2_liftSubstVar, Fin.val_castAdd, v.isLt, ↓reduceDIte]
  | .falsum => rfl
  | .imp α β => by
      simp only [liftFormula, substFormula,
        z2_liftSubstVar_lift f off hoff α, z2_liftSubstVar_lift f off hoff β]

private theorem z2_liftSubstVar_clauseToFrege {N₁ N₂ : Nat} (f : Fin N₁ → Fin N₂) :
    ∀ c : Clause N₁,
      substFormula (fun v => .var (f v)) (clauseToFrege c) =
        clauseToFrege (c.map fun l => ⟨f l.var, l.sign⟩)
  | [] => rfl
  | l :: ls => by
      have hl : substFormula (fun v => .var (f v)) (litToFrege l) =
          litToFrege ⟨f l.var, l.sign⟩ := by
        cases hls : l.sign <;> simp [litToFrege, hls, FregeFormula.neg, substFormula]
      simp only [clauseToFrege, List.map_cons, substFormula, FregeFormula.neg,
        hl, z2_liftSubstVar_clauseToFrege f ls]

private theorem z2_liftSubstVar_ext {N₁ N₂ m₁ m₂ : Nat} (f : Fin N₁ → Fin N₂)
    (off : Nat) (hoff : off + m₁ ≤ m₂)
    (i : Nat) (h1 : N₁ + i < N₁ + m₁) (h2 : N₂ + (off + i) < N₂ + m₂) :
    substFormula (z2_liftSubstVar f off hoff) (FregeFormula.var ⟨N₁ + i, h1⟩) =
      FregeFormula.var ⟨N₂ + (off + i), h2⟩ := by
  dsimp only [substFormula, z2_liftSubstVar]
  have hn : ¬ (N₁ + i < N₁) := by omega
  simp only [hn, ↓reduceDIte]
  congr 1; apply Fin.ext; simp only [Nat.add_sub_cancel_left]; omega

private theorem z2_formulaUsesVarsLt_liftSubstVar {N₁ N₂ m₁ m₂ : Nat}
    (f : Fin N₁ → Fin N₂) (off : Nat) (hoff : off + m₁ ≤ m₂) (idx : Nat) :
    ∀ (φ : FregeFormula (N₁ + m₁)),
      formulaUsesVarsLt (N₁ + idx) φ = true →
      formulaUsesVarsLt (N₂ + off + idx) (substFormula (z2_liftSubstVar f off hoff) φ) = true
  | .var v, hψ => by
      dsimp only [formulaUsesVarsLt] at hψ
      have hv_lt := of_decide_eq_true hψ
      dsimp only [substFormula, z2_liftSubstVar]
      split_ifs with hlt
      · simp only [formulaUsesVarsLt, Fin.val_castAdd, decide_eq_true_eq]
        exact Nat.lt_of_lt_of_le (f ⟨v.val, hlt⟩).isLt (by omega)
      · simp only [formulaUsesVarsLt, decide_eq_true_eq]; omega
  | .falsum, _ => rfl
  | .imp α β, hψ => by
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at hψ
      simp only [substFormula, formulaUsesVarsLt, Bool.and_eq_true]
      exact ⟨z2_formulaUsesVarsLt_liftSubstVar f off hoff idx α hψ.1,
        z2_formulaUsesVarsLt_liftSubstVar f off hoff idx β hψ.2⟩

private theorem z2_extDefsValid_append {N m : Nat} :
    ∀ (idx : Nat) (ds₁ ds₂ : List (FregeFormula (N + m))),
      extDefsValid N m idx ds₁ = true →
      extDefsValid N m (idx + ds₁.length) ds₂ = true →
      extDefsValid N m idx (ds₁ ++ ds₂) = true
  | idx, [], ds₂, _, h2 => by simpa only [List.length_nil, Nat.add_zero, List.nil_append] using h2
  | idx, d :: ds₁, ds₂, h1, h2 => by
      simp only [extDefsValid, Bool.and_eq_true] at h1
      simp only [List.cons_append, extDefsValid, Bool.and_eq_true]
      refine ⟨h1.1, z2_extDefsValid_append (idx + 1) ds₁ ds₂ h1.2 ?_⟩
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm ds₁.length 1] using h2

private theorem z2_liftSubstVar_extDefsValid {N₁ N₂ m₁ m₂ : Nat} (f : Fin N₁ → Fin N₂)
    (off : Nat) (hoff : off + m₁ ≤ m₂) :
    ∀ (idx : Nat) (defs : List (FregeFormula (N₁ + m₁))),
      extDefsValid N₁ m₁ idx defs = true →
      extDefsValid N₂ m₂ (off + idx) (defs.map (substFormula (z2_liftSubstVar f off hoff))) = true
  | _, [], _ => rfl
  | idx, φ :: rest, hv => by
      simp only [extDefsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, extDefsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using z2_formulaUsesVarsLt_liftSubstVar f off hoff idx φ hv.1
      · simpa only [Nat.add_assoc] using
          z2_liftSubstVar_extDefsValid f off hoff (idx + 1) rest hv.2

private theorem z2_efRun_mem_aux {N m : Nat} (extDefs : List (FregeFormula (N + m)))
    (steps : List (EFStep N m)) (acc : List (FregeFormula (N + m)))
    {x : FregeFormula (N + m)} (hx : x ∈ acc) : x ∈ efRun extDefs acc steps := by
  induction steps generalizing acc with
  | nil => exact hx
  | cons _ _ ih => exact ih _ (List.mem_append_left _ hx)

private noncomputable def z2_guardStepsLoop {N₁ N₂ m₁ m₂ : Nat} (f : Fin N₁ → Fin N₂)
    (off : Nat) (hoff : off + m₁ ≤ m₂)
    {hyps₁ : List (FregeFormula N₁)} {hyps₂ : List (FregeFormula N₂)}
    (extDefs₁ : List (FregeFormula (N₁ + m₁))) (hextLen : extDefs₁.length = m₁)
    (extDefs₂ : List (FregeFormula (N₂ + m₂)))
    (hext₂ : ∀ i (_hi : i < m₁), extDefs₂.getD (off + i) .falsum =
      substFormula (z2_liftSubstVar f off hoff) (extDefs₁.getD i .falsum))
    (hext₂Len : extDefs₂.length = m₂)
    (A : FregeFormula (N₂ + m₂)) (Hbd Bmax Bline : Nat) (hHbd : 3 ≤ Hbd)
    (emitHyp : ∀ (b : EFBuilder hyps₂ extDefs₂),
      z2_efMaxForm b Bline → ∀ (φ : FregeFormula N₁), φ ∈ hyps₁ →
      Z2StepOut b Hbd Bline (A.imp (substFormula (z2_liftSubstVar f off hoff) (liftFormula m₁ φ)))) :
    ∀ (steps : List (EFStep N₁ m₁)) (acc : List (FregeFormula (N₁ + m₁))),
      efStepsValid hyps₁ extDefs₁ acc steps = true →
      (∀ ψ ∈ efRun extDefs₁ acc steps, ψ.formSize ≤ Bmax) →
      3 * A.formSize + 4 * Bmax + 10 ≤ Bline →
      ∀ (b : EFBuilder hyps₂ extDefs₂),
      z2_efMaxForm b Bline →
      ∀ (lineMap : Nat → Nat),
      (∀ k (hk : k < acc.length),
        b.HasLine (lineMap k) (A.imp (substFormula (z2_liftSubstVar f off hoff) (acc[k]'hk)))) →
      { p : EFBuilder hyps₂ extDefs₂ × (Nat → Nat) //
        p.1.lines.length ≤ b.lines.length + steps.length * Hbd ∧
        z2_efMaxForm p.1 Bline ∧
        (∀ i χ, b.HasLine i χ → p.1.HasLine i χ) ∧
        (∀ k (hk : k < (efRun extDefs₁ acc steps).length),
          p.1.HasLine (p.2 k)
            (A.imp (substFormula (z2_liftSubstVar f off hoff)
              (GetElem.getElem (efRun extDefs₁ acc steps) k hk)))) }
  | [], acc, _, _, _, b, hb, lineMap, hMap =>
      ⟨(b, lineMap), by simp, hb, fun _ _ hi => hi, hMap⟩
  | s :: rest, acc, hval, hBmax, hBl, b, hb, lineMap, hMap =>
      let σ := z2_liftSubstVar f off hoff
      let ψ := s.formula extDefs₁ acc
      let ψ' := substFormula σ ψ
      have hval2 : s.isValid hyps₁ extDefs₁ acc = true ∧
          efStepsValid hyps₁ extDefs₁ (acc ++ [ψ]) rest = true := by
        simpa only [efStepsValid, Bool.and_eq_true] using hval
      have hψ_mem : ψ ∈ efRun extDefs₁ acc (s :: rest) :=
        z2_efRun_mem_aux extDefs₁ rest (acc ++ [ψ])
          (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have hψ_sz : ψ'.formSize ≤ Bmax := by
        rw [z2_liftSubstVar_formSize]; exact hBmax ψ hψ_mem
      have hpushAx : ∀ (sNew : EFStep N₂ m₂),
          sNew.isValid hyps₂ extDefs₂ b.lines = true →
          sNew.formula extDefs₂ b.lines = ψ' →
          Z2StepOut b Hbd Bline (A.imp ψ') := fun sNew hNew hfNew =>
        let s1 := z2StepPushRaw b hb sNew hNew hfNew (by omega)
        let s2 := z2StepPushRaw s1.out s1.maxF (.axK ψ' A) rfl rfl
          (by dsimp only [EFStep.formula]; simp only [FregeFormula.formSize]; omega)
        let s3 := z2StepMP s2.out s2.maxF (s1.out.lines.length - 1) (s2.out.lines.length - 1)
          (s2.mono _ _ s1.last) s2.last (by simp only [FregeFormula.formSize]; omega)
        { out := s3.out, lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt s3.lt),
          up := by have := s1.up; have := s2.up; have := s3.up; omega,
          maxF := s3.maxF,
          mono := fun i χ hi => s3.mono i χ (s2.mono i χ (s1.mono i χ hi)),
          last := s3.last }
      let stepOut : Z2StepOut b Hbd Bline (A.imp ψ') :=
        match hs : s with
        | .hyp φ =>
            have hmem : φ ∈ hyps₁ := of_decide_eq_true (by
              have hv := hval2.1; exact hv)
            have hψ_eq : ψ = liftFormula m₁ φ := by dsimp only [ψ]; rw [hs]; rfl
            z2StepCast (emitHyp b hb φ hmem) le_rfl (by dsimp only [ψ']; rw [hψ_eq])
        | .axK α β =>
            have hψ_eq : ψ = α.imp (β.imp α) := by dsimp only [ψ]; rw [hs]; rfl
            hpushAx (.axK (substFormula σ α) (substFormula σ β)) rfl
              (by dsimp only [EFStep.formula, ψ']; rw [hψ_eq]; simp only [substFormula])
        | .axS α β γ =>
            have hψ_eq : ψ = (α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ)) := by
              dsimp only [ψ]; rw [hs]; rfl
            hpushAx (.axS (substFormula σ α) (substFormula σ β) (substFormula σ γ)) rfl
              (by dsimp only [EFStep.formula, ψ']; rw [hψ_eq]; simp only [substFormula])
        | .axDN α =>
            have hψ_eq : ψ = α.neg.neg.imp α := by dsimp only [ψ]; rw [hs]; rfl
            hpushAx (.axDN (substFormula σ α)) rfl
              (by dsimp only [EFStep.formula, ψ']; rw [hψ_eq]; simp only [substFormula, FregeFormula.neg])
        | .extFwd i =>
            have him : i < m₁ := of_decide_eq_true (by
              have hv := hval2.1; simp only [EFStep.isValid, Bool.and_eq_true] at hv; exact hv.1)
            have him₂ : off + i < m₂ := by omega
            have hget : extDefs₂.getD (off + i) .falsum =
                substFormula σ (extDefs₁.getD i .falsum) := hext₂ i him
            have hψ_eq : ψ = (FregeFormula.var ⟨N₁ + i, by omega⟩).imp (extDefs₁.getD i .falsum) := by
              dsimp only [ψ]; rw [hs]; simp only [EFStep.formula, him, ↓reduceDIte]
            hpushAx (.extFwd (off + i)) (by
                simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hext₂Len]
                exact ⟨him₂, him₂⟩)
              (by simp only [EFStep.formula, him₂, ↓reduceDIte, ψ', hψ_eq]
                  change (FregeFormula.var ⟨N₂ + (off + i), _⟩).imp (extDefs₂.getD (off + i) .falsum) =
                    (substFormula σ (FregeFormula.var ⟨N₁ + i, _⟩)).imp
                      (substFormula σ (extDefs₁.getD i .falsum))
                  dsimp only [σ]; rw [z2_liftSubstVar_ext, hget])
        | .extBwd i =>
            have him : i < m₁ := of_decide_eq_true (by
              have hv := hval2.1; simp only [EFStep.isValid, Bool.and_eq_true] at hv; exact hv.1)
            have him₂ : off + i < m₂ := by omega
            have hget : extDefs₂.getD (off + i) .falsum =
                substFormula σ (extDefs₁.getD i .falsum) := hext₂ i him
            have hψ_eq : ψ = (extDefs₁.getD i .falsum).imp (FregeFormula.var ⟨N₁ + i, by omega⟩) := by
              dsimp only [ψ]; rw [hs]; simp only [EFStep.formula, him, ↓reduceDIte]
            hpushAx (.extBwd (off + i)) (by
                simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hext₂Len]
                exact ⟨him₂, him₂⟩)
              (by simp only [EFStep.formula, him₂, ↓reduceDIte, ψ', hψ_eq]
                  change (extDefs₂.getD (off + i) .falsum).imp (FregeFormula.var ⟨N₂ + (off + i), _⟩) =
                    (substFormula σ (extDefs₁.getD i .falsum)).imp
                      (substFormula σ (FregeFormula.var ⟨N₁ + i, _⟩))
                  dsimp only [σ]; rw [z2_liftSubstVar_ext, hget])
        | .mp i j => by
            have hv := hval2.1
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hi : i < acc.length := hv.1.1
            have hj : j < acc.length := hv.1.2
            have hdi : acc.getD i .falsum = acc[i]'hi := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            have hdj_eq : acc[j]'hj = (acc[i]'hi).imp ψ := by
              have hv2 := hv.2
              have hdj : acc.getD j .falsum = acc[j]'hj := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              dsimp only [ψ]; rw [hs, EFStep.formula, hdj]
              rw [hdj] at hv2
              cases hjf : acc[j]'hj with
              | var _ => rw [hjf] at hv2; cases hv2
              | falsum => rw [hjf] at hv2; cases hv2
              | imp α β =>
                  rw [hjf, hdi, decide_eq_true_eq] at hv2; rw [hv2]
            have hi_sz : (substFormula σ (acc[i]'hi)).formSize ≤ Bmax := by
              rw [z2_liftSubstVar_formSize]
              exact hBmax _ (z2_efRun_mem_aux extDefs₁ (.mp i j :: rest) acc (List.getElem_mem hi))
            let φi' := substFormula σ (acc[i]'hi)
            have hi_sz' : φi'.formSize ≤ Bmax := hi_sz
            have hLi : b.HasLine (lineMap i) (A.imp φi') := hMap i hi
            have hLj : b.HasLine (lineMap j) (A.imp (φi'.imp ψ')) := by
              have h := hMap j hj; rw [hdj_eq] at h; simpa only [substFormula, φi', ψ'] using h
            let s1 := z2StepPushRaw b hb (.axS A φi' ψ') rfl rfl
              (by dsimp only [EFStep.formula]; simp only [FregeFormula.formSize]; omega)
            let s2 := z2StepMP s1.out s1.maxF (lineMap j) (s1.out.lines.length - 1)
              (s1.mono _ _ hLj) s1.last (by simp only [FregeFormula.formSize]; omega)
            let s3 := z2StepMP s2.out s2.maxF (lineMap i) (s2.out.lines.length - 1)
              (s2.mono _ _ (s1.mono _ _ hLi)) s2.last (by simp only [FregeFormula.formSize]; omega)
            exact ({
              out := s3.out
              lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt s3.lt)
              up := by have := s1.up; have := s2.up; have := s3.up; omega
              maxF := s3.maxF
              mono := fun u χ hu => s3.mono u χ (s2.mono u χ (s1.mono u χ hu))
              last := s3.last } : Z2StepOut b Hbd Bline (A.imp ψ'))
      let acc' := acc ++ [ψ]
      let lineMap' := fun k => if k = acc.length then stepOut.out.lines.length - 1 else lineMap k
      have hMap' : ∀ k (hk : k < acc'.length),
          stepOut.out.HasLine (lineMap' k) (A.imp (substFormula σ (acc'[k]'hk))) := fun k hk => by
        by_cases hlt : k < acc.length
        · have hne : k ≠ acc.length := by omega
          simp only [acc', lineMap', hne, ↓reduceIte, List.getElem_append_left hlt]
          exact stepOut.mono _ _ (hMap k hlt)
        · simp only [acc', List.length_append, List.length_singleton] at hk
          have hkeq : k = acc.length := by omega
          subst hkeq
          simp only [acc', lineMap', ↓reduceIte, List.getElem_append_right (le_refl _),
            Nat.sub_self, List.getElem_cons_zero]
          exact stepOut.last
      let recRes := z2_guardStepsLoop f off hoff extDefs₁ hextLen extDefs₂ hext₂ hext₂Len
        A Hbd Bmax Bline hHbd emitHyp rest acc' hval2.2 (by simpa only [efRun] using hBmax)
        hBl stepOut.out stepOut.maxF lineMap' hMap'
      ⟨recRes.1,
        by have h1 := stepOut.up; have h2 := recRes.2.1; simp only [List.length_cons, Nat.succ_mul]; omega,
        recRes.2.2.1, fun i χ hi => recRes.2.2.2.1 i χ (stepOut.mono i χ hi),
        fun k hk => by
          have hr := recRes.2.2.2.2 k (by simpa only [efRun, acc', ψ] using hk)
          simpa only [efRun, acc', ψ] using hr⟩

private noncomputable def z2_guardEFProof {N₁ N₂ m₂ : Nat} (f : Fin N₁ → Fin N₂)
    (off : Nat) {cnf₁ : CNF N₁} {cnf₂ : CNF N₂} (π : EFProof cnf₁) (hoff : off + π.extCount ≤ m₂)
    (extDefs₂ : List (FregeFormula (N₂ + m₂)))
    (hext₂ : ∀ i (_hi : i < π.extCount), extDefs₂.getD (off + i) .falsum =
      substFormula (z2_liftSubstVar f off hoff) (π.extDefs.getD i .falsum))
    (hext₂Len : extDefs₂.length = m₂)
    (b : EFBuilder (cnf₂.map clauseToFrege) extDefs₂)
    (A : FregeFormula (N₂ + m₂)) (Hbd Bline : Nat) (hHbd : 3 ≤ Hbd)
    (hb : z2_efMaxForm b Bline)
    (hBl : 3 * A.formSize + 4 * π.symbolSize + 10 ≤ Bline)
    (emitHyp : ∀ (b' : EFBuilder (cnf₂.map clauseToFrege) extDefs₂),
      z2_efMaxForm b' Bline → ∀ (φ : FregeFormula N₁), φ ∈ cnf₁.map clauseToFrege →
      Z2StepOut b' Hbd Bline (A.imp (substFormula (z2_liftSubstVar f off hoff) (liftFormula π.extCount φ)))) :
    { p : EFBuilder (cnf₂.map clauseToFrege) extDefs₂ × Nat //
      p.1.lines.length ≤ b.lines.length + π.steps.length * Hbd ∧
      z2_efMaxForm p.1 Bline ∧
      (∀ i χ, b.HasLine i χ → p.1.HasLine i χ) ∧
      p.1.HasLine p.2 (A.imp .falsum) } := by
  have hBmax : ∀ ψ ∈ efRun π.extDefs [] π.steps, ψ.formSize ≤ π.symbolSize := fun ψ hψ => by
    have h1 : ψ.formSize ≤ fregeListFormSize (efRun π.extDefs [] π.steps) := by
      have aux : ∀ (fs : List (FregeFormula (N₁ + π.extCount))) (init : Nat),
          ψ ∈ fs → ψ.formSize ≤ fs.foldl (fun acc z => acc + z.formSize) init := by
        intro fs; induction fs with
        | nil => intro _ h; cases h
        | cons x xs ih =>
            intro init h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | htl
            · have hpos : ∀ (ys : List (FregeFormula (N₁ + π.extCount))) (a : Nat),
                  a ≤ ys.foldl (fun acc z => acc + z.formSize) a := by
                intro ys; induction ys with
                | nil => intro _; simp
                | cons y ys' ihy =>
                    intro a; simp only [List.foldl_cons]
                    exact le_trans (by omega) (ihy (a + y.formSize))
              have hle := hpos xs (init + ψ.formSize)
              omega
            · exact ih _ htl
      exact aux _ 0 hψ
    have h2 : fregeListFormSize (efRun π.extDefs [] π.steps) ≤ π.symbolSize := by
      dsimp only [EFProof.symbolSize, EFDeriv.symbolSize]; omega
    omega
  let loop := z2_guardStepsLoop f off hoff π.extDefs π.extLen extDefs₂ hext₂ hext₂Len
    A Hbd π.symbolSize Bline hHbd emitHyp
    π.steps [] π.valid hBmax hBl b hb (fun _ => 0) (fun _ hk => absurd hk (Nat.not_lt_zero _))
  have hlast_lt : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
    rw [efRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt (List.length_pos_iff_ne_nil.mpr π.nonempty) zero_lt_one
  have hlast_eq : GetElem.getElem (efRun π.extDefs [] π.steps) (π.steps.length - 1) hlast_lt =
      liftFormula π.extCount .falsum := by
    have h := π.last_eq
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt, Option.getD_some] using h
  have hhas_last := loop.2.2.2.2 (π.steps.length - 1) hlast_lt
  rw [hlast_eq] at hhas_last
  have hbot : A.imp (substFormula (z2_liftSubstVar f off hoff) (liftFormula π.extCount .falsum)) =
      A.imp .falsum := rfl
  rw [hbot] at hhas_last
  exact ⟨(loop.1.1, loop.1.2 (π.steps.length - 1)), by simpa using loop.2.1, loop.2.2.1, loop.2.2.2.1, hhas_last⟩

/-- **Polynomial-Size `EF` Refutation of `expanderMod2CNF` (`expanderMod2CNF_poly_ef`):**
compiling the polynomial-size `PCR (ZMod 2)` refutations of `expanderMod2CNF n` through
`pcr_p_simulates_in_extPC` and `extPC_zmod2_p_simulates_in_ef` yields polynomial-size
symbol-measured `EFProof`s. -/
theorem expanderMod2CNF_poly_ef :
    ∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
      ∃ π : EFProof (expanderMod2CNF n), π.symbolSize ≤ C * (n + 2) ^ d := by
  obtain ⟨C2, d2, hd2, hmod2⟩ :=
    PNP.AlekhnovichRazborovExpanderPC.expanderMod2_Mod3_pcr_pc_poly_upper_bounds.1
  obtain ⟨c, k, hsim⟩ := pSimulates_trans extPC_zmod2_p_simulates_in_ef (pcr_p_simulates_in_extPC (ZMod 2))
  let K := max 1 k
  let A := C2 + 4608 + 2
  refine ⟨c * A ^ K, d2 * K, Nat.mul_pos hd2 (by dsimp only [K]; omega), fun n => ?_⟩
  obtain ⟨πp, hπp⟩ := hmod2 n
  obtain ⟨πef, hπef⟩ := hsim (cnf := expanderMod2CNF n) πp
  refine ⟨πef, ?_⟩
  have h1_pow : n + 2 ≤ (n + 2) ^ d2 := Nat.le_self_pow (by omega) (n + 2)
  have hcs := le_trans (PNP.AlekhnovichRazborovExpanderPC.cnfSize_expanderMod2CNF_le n)
    (Nat.mul_le_mul_left 4608 h1_pow)
  have hn := le_trans (by omega : n ≤ n + 2) h1_pow
  have h2 : 2 ≤ 1 * (n + 2) ^ d2 := by rw [Nat.one_mul]; omega
  have hp : (PNP.AlgebraicProofCore.pcrCNFSystem (ZMod 2)).size πp ≤ C2 * (n + 2) ^ d2 := hπp
  have hZ : (PNP.AlgebraicProofCore.pcrCNFSystem (ZMod 2)).size πp +
      cnfSize (expanderMod2CNF n) + n + 2 ≤ A * (n + 2) ^ d2 := by
    have : C2 * (n + 2) ^ d2 + 4608 * (n + 2) ^ d2 + (n + 2) ^ d2 + (n + 2) ^ d2 =
        A * (n + 2) ^ d2 := by dsimp only [A]; ring
    omega
  have hZ1 : 1 ≤ (PNP.AlgebraicProofCore.pcrCNFSystem (ZMod 2)).size πp +
      cnfSize (expanderMod2CNF n) + n + 2 := by omega
  have hZk : ((PNP.AlgebraicProofCore.pcrCNFSystem (ZMod 2)).size πp +
      cnfSize (expanderMod2CNF n) + n + 2) ^ k ≤
      ((PNP.AlgebraicProofCore.pcrCNFSystem (ZMod 2)).size πp +
        cnfSize (expanderMod2CNF n) + n + 2) ^ K :=
    Nat.pow_le_pow_right hZ1 (le_max_right 1 k)
  calc πef.symbolSize
      ≤ c * ((PNP.AlgebraicProofCore.pcrCNFSystem (ZMod 2)).size πp +
          cnfSize (expanderMod2CNF n) + n + 2) ^ k := hπef
    _ ≤ c * ((PNP.AlgebraicProofCore.pcrCNFSystem (ZMod 2)).size πp +
          cnfSize (expanderMod2CNF n) + n + 2) ^ K := Nat.mul_le_mul_left c hZk
    _ ≤ c * (A * (n + 2) ^ d2) ^ K := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ K)
    _ = (c * A ^ K) * (n + 2) ^ (d2 * K) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

section Mod3AndUniversalExpander

open PNP.SATCertificate hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore

private theorem z3_z3Col_inj {n : Nat} {j1 j2 : Fin n} (h : z3Col j1 = z3Col j2) : j1 = j2 :=
  mod3VarU_injective (by
    have := congrArg Prod.fst h; simp only [z3Col, FregeFormula.var.injEq] at this; exact this)

private theorem z3_neg_inj {K : Nat} {A B : Z3Pair K} (h : z3Neg A = z3Neg B) : A = B := by
  rcases A; rcases B; simp only [z3Neg, Prod.mk.injEq] at h; simp [h.1, h.2]

private theorem z3_z3Col_ne_neg {n : Nat} (j1 j2 : Fin n) : z3Col j1 ≠ z3Neg (z3Col j2) := by
  intro h; have := congrArg Prod.fst h; simp only [z3Col, z3Neg, FregeFormula.var.injEq] at this
  exact mod3VarU_ne_mod3VarV j1 j2 this

private noncomputable def z3EmitAllNegColsValid (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula (2 * n))} :
    ∀ (js : List (Fin n)) (b : EFBuilder hyps ([] : List (FregeFormula (2 * n + 0)))),
      z2_efMaxForm b Bline → (∀ j ∈ js, ∃ idx, b.HasLine idx (z3Valid (z3Col j))) →
      { p : EFBuilder hyps ([] : List (FregeFormula (2 * n + 0))) //
        p.lines.length ≤ b.lines.length + js.length * (S.L + 1) ∧ z2_efMaxForm p Bline ∧
        (∀ i χ, b.HasLine i χ → p.HasLine i χ) ∧
        (∀ j ∈ js, ∃ idx, p.HasLine idx (z3Valid (z3Neg (z3Col j)))) }
  | [], b, hb, _ => ⟨b, by simp, hb, fun _ _ h => h, fun _ h => nomatch h⟩
  | j :: js, b, hb, hV =>
      let w := hV j List.mem_cons_self
      have hcol : z3PairMax (z3Col j : Z3Pair (2 * n + 0)) ≤ Bσ := by
        rw [z3Col_max]; have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen)
        have := hc.b0_ge3; have := hc.bp_le; omega
      let s1 := z2StepCast (z2StepMP1 b S.negValid (z3_sigma2 (z3Col j).1 (z3Col j).2)
        (Classical.choose w) (Classical.choose_spec w) S.negValid_bd.1 S.negValid_bd.2
        (z3_sigma2_bd hcol) hb le_rfl hc.mσ) le_rfl rfl
      let sRec := z3EmitAllNegColsValid S hc js s1.out s1.maxF
        fun k hk =>
          let wk := hV k (List.mem_cons_of_mem _ hk)
          ⟨Classical.choose wk, s1.mono _ _ (Classical.choose_spec wk)⟩
      ⟨sRec.1,
        by have := s1.up; have := sRec.2.1; simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
        sRec.2.2.1, fun i χ hi => sRec.2.2.2.1 i χ (s1.mono i χ hi),
        fun k hk => (List.mem_cons.mp hk).elim
          (fun h => ⟨s1.out.lines.length - 1, sRec.2.2.2.1 _ _ (h ▸ s1.last)⟩)
          (fun h => sRec.2.2.2.2 k h)⟩

private def z3SignedRow {K : Nat} (u : ZMod 3) (xs : List (Z3Pair K)) : List (Z3Pair K) :=
  if u = 0 then [] else if u = 1 then xs else xs.map z3Neg

private noncomputable def z3EmitOneSignedRow (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline) (hB0 : 200 ≤ B0) (hMlen : 16 ≤ Mlen)
    (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))))
    (hb : z2_efMaxForm b Bline) (i : Fin (2 * n)) (u : ZMod 3)
    (hValCols : ∀ j : Fin n, ∃ idx, b.HasLine idx (z3Valid (z3Col j))) :
    Z2StepOut b (15001000 * (S.L + 6)) Bline
      (z3Eq (z3BalSum (z3SignedRow u ((rowSupport (explicitExpanderMat n) i).map z3Col)))
        (z3Const (u * expanderMod3RHS n i))) :=
  let xs := (rowSupport (explicitExpanderMat n) i).map z3Col
  let t := expanderMod3RHS n i
  if h0 : u = 0 then
    let z : Z3Pair (2 * n + 0) := (.falsum, .falsum)
    have hz : z3PairMax z ≤ Bσ := by have : z3PairMax z = 1 := rfl; have := hc.bp_le; omega
    z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
      (z3_sigma2_bd hz) hb le_rfl hc.mσ)
      (by have := Nat.le_mul_of_pos_left (S.L + 6) (by decide : 0 < 15001000); omega)
      (by subst h0; simp [z3SignedRow, z3BalSum, z3_const_zero]; rfl)
  else if h1 : u = 1 then
    z2StepCast (z3EmitRowEq S hn hc hB0 hMlen b hb i hValCols)
      (Nat.mul_le_mul_right (S.L + 6) (by decide : 15000000 ≤ 15001000))
      (by subst h1; simp [z3SignedRow])
  else
    have h2 : u = 2 := by
      have := z3_zmod3_cases u
      rcases this with e | e | e <;> [exact absurd e h0; exact absurd e h1; exact e]
    have hwt8 : xs.length ≤ 8 := by
      dsimp only [xs]; rw [List.length_map]
      by_cases hn8 : 8 ≤ n
      · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
      · have := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
        dsimp only [rowSupport]; rw [List.length_finRange] at this; omega
    have hxs_b0 : ∀ P ∈ xs, z3PairMax P ≤ B0 := fun P hP => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP; rw [z3Col_max]; omega
    have hxs_bσ : z3PairMax (z3BalSum xs) ≤ Bσ :=
      hc.bal_le_bσ xs (le_trans hwt8 (by omega)) hxs_b0
    have ht_bσ : z3PairMax (z3Const (N := 2 * n + 0) t) ≤ Bσ :=
      le_trans (Z3Ctx.const_le_bp t) hc.bp_le_bσ
    have hnt_bσ : z3PairMax (z3Const (N := 2 * n + 0) (-t)) ≤ Bσ :=
      le_trans (Z3Ctx.const_le_bp (-t)) hc.bp_le_bσ
    have hneg_bσ : z3PairMax (z3Neg (z3BalSum xs)) ≤ Bσ := by rw [z3_pairMax_comm]; exact hxs_bσ
    have hmap_bσ : z3PairMax (z3BalSum (xs.map z3Neg)) ≤ Bσ :=
      hc.bal_le_bσ (xs.map z3Neg) (by rw [List.length_map]; omega) fun P hP => by
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP; rw [z3_pairMax_comm]; exact hxs_b0 Q hQ
    let sRow := z3EmitRowEq S hn hc hB0 hMlen b hb i hValCols
    let sNeg : Z2StepOut sRow.out (S.L + 1) Bline
        (z3Eq (z3Neg (z3BalSum xs)) (z3Neg (z3Const t))) :=
      z2StepCast (z2StepMP1 sRow.out S.negCongr
        (z3_sigma4 (z3BalSum xs).1 (z3BalSum xs).2 (z3Const t).1 (z3Const t).2)
        (sRow.out.lines.length - 1) sRow.last S.negCongr_bd.1 S.negCongr_bd.2
        (z3_sigma4_pair hxs_bσ ht_bσ) sRow.maxF le_rfl hc.mσ) le_rfl rfl
    let sCN := z2StepCast (z2StepSch sNeg.out (S.constNeg t) Fin.elim0 (S.constNeg_bd t).1
      (S.constNeg_bd t).2 (fun k => k.elim0) sNeg.maxF le_rfl hc.mσ) le_rfl (z3_subst_constNeg t)
    let sMap := z3EmitMapNeg S hc xs.length xs sCN.out le_rfl (by omega) sCN.maxF hxs_b0
      fun P hP => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP; let w := hValCols j
        exact ⟨Classical.choose w,
          sCN.mono _ _ (sNeg.mono _ _ (sRow.mono _ _ (Classical.choose_spec w)))⟩
    let sSym := z3EmitEqSymm S hc sMap.out sMap.maxF (z3Neg (z3BalSum xs))
      (z3BalSum (xs.map z3Neg)) hneg_bσ hmap_bσ (sMap.out.lines.length - 1) sMap.last
    let sT1 := z3EmitEqTrans S hc sSym.out sSym.maxF (z3BalSum (xs.map z3Neg))
      (z3Neg (z3BalSum xs)) (z3Neg (z3Const t)) hmap_bσ hneg_bσ
      (by rw [z3_pairMax_comm]; exact ht_bσ)
      (sSym.out.lines.length - 1) (sNeg.out.lines.length - 1)
      sSym.last (sSym.mono _ _ (sMap.mono _ _ (sCN.mono _ _ sNeg.last)))
    let sT2 := z3EmitEqTrans S hc sT1.out sT1.maxF (z3BalSum (xs.map z3Neg))
      (z3Neg (z3Const t)) (z3Const (-t)) hmap_bσ (by rw [z3_pairMax_comm]; exact ht_bσ) hnt_bσ
      (sT1.out.lines.length - 1) (sCN.out.lines.length - 1)
      sT1.last (sT1.mono _ _ (sSym.mono _ _ (sMap.mono _ _ sCN.last)))
    have hu2 : u * t = -t := by
      rcases z3_zmod3_cases t with ht | ht | ht <;> rw [h2, ht] <;> decide
    { out := sT2.out
      lt := Nat.lt_trans sRow.lt (Nat.lt_trans sNeg.lt (Nat.lt_trans sCN.lt
        (Nat.lt_trans sMap.lt (Nat.lt_trans sSym.lt (Nat.lt_trans sT1.lt sT2.lt)))))
      up := by
        have := sRow.up; have := sNeg.up; have := sCN.up; have := sMap.up
        have := sSym.up; have := sT1.up; have := sT2.up
        have hsq : xs.length ^ 2 + 1 ≤ 65 := by
          have : xs.length ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left hwt8 2; omega
        have hm := Nat.mul_le_mul_left 10 hsq
        have hm2 := Nat.mul_le_mul_right (S.L + 6) hm
        have h650 : 10 * (xs.length ^ 2 + 1) * (S.L + 6) ≤ 650 * (S.L + 6) :=
          le_trans hm2 (by ring_nf; omega)
        omega
      maxF := sT2.maxF
      mono := fun a χ ha => sT2.mono a χ (sT1.mono a χ (sSym.mono a χ (sMap.mono a χ
        (sCN.mono a χ (sNeg.mono a χ (sRow.mono a χ ha))))))
      last := z3_hasLine_cast (by
        have hsr : xs.map z3Neg =
            z3SignedRow u ((rowSupport (explicitExpanderMat n) i).map z3Col) := by
          simp [z3SignedRow, h0, h1, xs]
        rw [hsr, hu2]) sT2.last }

private noncomputable def z3EmitAllSignedRows (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline) (hB0 : 200 ≤ B0) (hMlen : 16 ≤ Mlen)
    (u : Fin (2 * n) → ZMod 3) :
    ∀ (rs : List (Fin (2 * n)))
      (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0)))),
      z2_efMaxForm b Bline → (∀ j : Fin n, ∃ idx, b.HasLine idx (z3Valid (z3Col j))) →
      { p : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))) //
        p.lines.length ≤ b.lines.length + rs.length * (15001000 * (S.L + 6)) ∧
        z2_efMaxForm p Bline ∧ (∀ a χ, b.HasLine a χ → p.HasLine a χ) ∧
        (∀ i ∈ rs, ∃ idx, p.HasLine idx (z3Eq
          (z3BalSum (z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)))
          (z3Const (u i * expanderMod3RHS n i)))) }
  | [], b, hb, _ => ⟨b, by simp, hb, fun _ _ h => h, fun _ h => nomatch h⟩
  | i :: rs, b, hb, hVC =>
      let s1 := z3EmitOneSignedRow S hn hc hB0 hMlen b hb i (u i) hVC
      let sRec := z3EmitAllSignedRows S hn hc hB0 hMlen u rs s1.out s1.maxF
        fun j => let w := hVC j; ⟨Classical.choose w, s1.mono _ _ (Classical.choose_spec w)⟩
      ⟨sRec.1,
        by
          have h1 := s1.up
          have h2 := sRec.2.1
          rw [List.length_cons, Nat.add_mul rs.length 1]
          simp only [Nat.one_mul]
          omega,
        sRec.2.2.1, fun a χ ha => sRec.2.2.2.1 a χ (s1.mono a χ ha),
        fun k hk => (List.mem_cons.mp hk).elim
          (fun h => ⟨s1.out.lines.length - 1, sRec.2.2.2.1 _ _ (h ▸ s1.last)⟩)
          (fun h => sRec.2.2.2.2 k h)⟩

private theorem z3_row_mem {n : Nat} (i : Fin (2 * n)) (ui : ZMod 3) {P : Z3Pair (2 * n + 0)}
    (hP : P ∈ z3SignedRow ui ((rowSupport (explicitExpanderMat n) i).map z3Col)) :
    ∃ j : Fin n, P = z3Col j ∨ P = z3Neg (z3Col j) := by
  dsimp only [z3SignedRow] at hP
  split_ifs at hP with h0 h1
  · simp at hP
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP; exact ⟨j, Or.inl rfl⟩
  · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hQ; exact ⟨j, Or.inr rfl⟩

private theorem z3_colCount_single {n : Nat} (i : Fin (2 * n)) (ui : ZMod 3) (j : Fin n) :
    let row := z3SignedRow ui ((rowSupport (explicitExpanderMat n) i).map z3Col)
    (row.count (z3Col j) = if ui = 1 ∧ explicitExpanderMat n i j then 1 else 0) ∧
    (row.count (z3Neg (z3Col j)) = if ui = 2 ∧ explicitExpanderMat n i j then 1 else 0) := by
  intro row
  have hmem : j ∈ rowSupport (explicitExpanderMat n) i ↔ explicitExpanderMat n i j = true := by
    simp [rowSupport, List.mem_filter, List.mem_finRange]
  have hnd1 : ((rowSupport (explicitExpanderMat n) i).map z3Col).Nodup :=
    (rowSupport_nodup _ i).map fun _ _ h => z3_z3Col_inj h
  have hnd2 : (((rowSupport (explicitExpanderMat n) i).map z3Col).map z3Neg).Nodup :=
    hnd1.map fun _ _ h => z3_neg_inj h
  dsimp only [row]
  rcases z3_zmod3_cases ui with rfl | rfl | rfl
  · have hrow : z3SignedRow (0 : ZMod 3) ((rowSupport (explicitExpanderMat n) i).map z3Col) = [] := rfl
    rw [hrow]
    simp [(by decide : (0 : ZMod 3) ≠ 1), (by decide : (0 : ZMod 3) ≠ 2)]
  · have hrow : z3SignedRow (1 : ZMod 3) ((rowSupport (explicitExpanderMat n) i).map z3Col) =
        (rowSupport (explicitExpanderMat n) i).map z3Col := by
      simp [z3SignedRow, (by decide : (1 : ZMod 3) ≠ 0)]
    rw [hrow]
    simp only [true_and, (by decide : (1 : ZMod 3) = 2 ↔ False), false_and, ↓reduceIte]
    constructor
    · by_cases hA : explicitExpanderMat n i j = true
      · simp [hA, List.count_eq_one_of_mem hnd1 (List.mem_map.mpr ⟨j, hmem.mpr hA, rfl⟩)]
      · simp [hA]; refine List.count_eq_zero.mpr fun hm => ?_
        obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm
        rw [z3_z3Col_inj heq] at hk; exact hA (hmem.mp hk)
    · refine List.count_eq_zero.mpr fun hm => ?_
      obtain ⟨k, _, heq⟩ := List.mem_map.mp hm; exact z3_z3Col_ne_neg k j heq
  · have hrow : z3SignedRow (2 : ZMod 3) ((rowSupport (explicitExpanderMat n) i).map z3Col) =
        ((rowSupport (explicitExpanderMat n) i).map z3Col).map z3Neg := by
      simp [z3SignedRow, (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1)]
    rw [hrow]
    simp only [(by decide : (2 : ZMod 3) = 1 ↔ False), false_and, true_and, ↓reduceIte]
    constructor
    · refine List.count_eq_zero.mpr fun hm => ?_
      obtain ⟨Q, hQ, heq⟩ := List.mem_map.mp hm; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hQ
      exact z3_z3Col_ne_neg j k heq.symm
    · rw [List.map_map] at hnd2
      by_cases hA : explicitExpanderMat n i j = true
      · simp [hA]
        exact List.count_eq_one_of_mem hnd2 (List.mem_map.mpr ⟨j, hmem.mpr hA, rfl⟩)
      · simp [hA]; refine List.count_eq_zero.mpr fun hm => ?_
        obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm
        rw [z3_z3Col_inj (z3_neg_inj heq)] at hk
        exact hA (hmem.mp hk)

private theorem z3_count_flatMap {α β : Type} [BEq β] (f : α → List β) (x : β) :
    ∀ (l : List α), (l.flatMap f).count x = (l.map fun a => (f a).count x).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, List.count_append, z3_count_flatMap f x l]

private theorem z3_colCount_flat {n : Nat} (u : Fin (2 * n) → ZMod 3) (j : Fin n) :
    ∀ (rs : List (Fin (2 * n))),
      let flat := rs.flatMap fun i => z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)
      flat.count (z3Col j) ≤ rs.length ∧ flat.count (z3Neg (z3Col j)) ≤ rs.length ∧
      ((flat.count (z3Col j) : Nat) : ZMod 3) + 2 * (flat.count (z3Neg (z3Col j)) : Nat) =
        (rs.map fun i => u i * (if explicitExpanderMat n i j then 1 else 0)).sum
  | [] => by simp
  | i :: rs => by
      have ih := z3_colCount_flat u j rs
      have hs := z3_colCount_single i (u i) j
      dsimp only at ih hs ⊢
      rw [List.flatMap_cons, List.count_append, List.count_append, List.length_cons,
        List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_add, mul_add]
      refine ⟨by split_ifs at hs <;> omega, by split_ifs at hs <;> omega, ?_⟩
      have h1 : (((z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)).count
          (z3Col j) : Nat) : ZMod 3) + 2 *
          (((z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)).count
          (z3Neg (z3Col j)) : Nat) : ZMod 3) =
          u i * (if explicitExpanderMat n i j then 1 else 0) := by
        rw [hs.1, hs.2]
        rcases z3_zmod3_cases (u i) with h | h | h <;> cases hA : explicitExpanderMat n i j <;>
          simp [h, hA] <;> decide
      let r1 := z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)
      let r2 := rs.flatMap fun k => z3SignedRow (u k) ((rowSupport (explicitExpanderMat n) k).map z3Col)
      calc ((r1.count (z3Col j) : Nat) : ZMod 3) + (r2.count (z3Col j) : Nat) +
            (2 * (r1.count (z3Neg (z3Col j)) : Nat) + 2 * (r2.count (z3Neg (z3Col j)) : Nat))
          = ((r1.count (z3Col j) : Nat) : ZMod 3) + 2 * (r1.count (z3Neg (z3Col j)) : Nat) +
              ((r2.count (z3Col j) : Nat) + 2 * (r2.count (z3Neg (z3Col j)) : Nat)) := by ring
        _ = u i * (if explicitExpanderMat n i j then 1 else 0) +
              (rs.map fun k => u k * (if explicitExpanderMat n k j then 1 else 0)).sum := by
            rw [h1, ih.2.2]

private theorem z3_zmod3_diff_div (p q : Nat) (h : ((p : Nat) : ZMod 3) + 2 * (q : Nat) = 0) :
    p = min p q + (if q ≤ p then 3 * ((max p q - min p q) / 3) else 0) ∧
    q = min p q + (if q ≤ p then 0 else 3 * ((max p q - min p q) / 3)) := by
  have hq : ((p + 2 * q : Nat) : ZMod 3) = 0 := by simpa [Nat.cast_add, Nat.cast_mul] using h
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (p + 2 * q) 3).mp hq
  by_cases hqp : q ≤ p <;> simp [hqp] <;> omega

private def z3ColBlock (n p q : Nat) (j : Fin n) : List (Z3Pair (2 * n + 0)) :=
  z3PairsList (z3Col j) (min p q) ++
    z3TriplesList (if q ≤ p then z3Col j else z3Neg (z3Col j)) ((max p q - min p q) / 3)

private theorem z3_pairs_count {K : Nat} (P : Z3Pair K) (hneq : P ≠ z3Neg P) :
    ∀ m (x : Z3Pair K),
      (z3PairsList P m).count x = (if x = P then m else 0) + (if x = z3Neg P then m else 0)
  | 0, x => by simp [z3PairsList]
  | m + 1, x => by
      have ih := z3_pairs_count P hneq m x
      simp only [z3PairsList, List.count_cons, beq_iff_eq]
      by_cases h1 : x = P
      · subst h1; simp [hneq, hneq.symm, ih]
      · by_cases h2 : x = z3Neg P
        · subst h2; simp [hneq, hneq.symm, ih]
        · have h1' : P ≠ x := Ne.symm h1
          have h2' : z3Neg P ≠ x := Ne.symm h2
          simp [h1, h2, h1', h2', ih]

private theorem z3_triples_count {K : Nat} (Q x : Z3Pair K) :
    ∀ m, (z3TriplesList Q m).count x = if x = Q then 3 * m else 0
  | 0 => by simp [z3TriplesList]
  | m + 1 => by
      have ih := z3_triples_count Q x m
      simp only [z3TriplesList, List.count_cons, ih, beq_iff_eq]
      by_cases h : x = Q
      · subst h; simp; omega
      · have h' : Q ≠ x := Ne.symm h; simp [h, h']

private theorem z3_sum_map_eq_single {α : Type} [DecidableEq α] (j : α) (g : α → Nat) :
    ∀ l : List α, l.Nodup → j ∈ l → (∀ k ∈ l, k ≠ j → g k = 0) → (l.map g).sum = g j
  | [], _, hj, _ => nomatch hj
  | a :: l, hnd, hj, hz => by
      simp only [List.nodup_cons] at hnd; rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hj with rfl | hjl
      · have : (l.map g).sum = 0 := List.sum_eq_zero fun v hv => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
          exact hz k (List.mem_cons_of_mem _ hk) (fun h => hnd.1 (h ▸ hk))
        omega
      · have ha : g a = 0 := hz a List.mem_cons_self (fun h => hnd.1 (h ▸ hjl))
        rw [ha, zero_add]
        exact z3_sum_map_eq_single j g l hnd.2 hjl fun k hk hne => hz k (List.mem_cons_of_mem _ hk) hne

private theorem z3_blocks_perm {n : Nat} (u : Fin (2 * n) → ZMod 3)
    (hker : ∀ j : Fin n, zmodColEval (explicitExpanderMat n) u j = 0) :
    let blocks := (List.finRange (2 * n)).map fun i =>
      z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)
    let pos := fun j : Fin n => blocks.flatten.count (z3Col j)
    let neg := fun j : Fin n => blocks.flatten.count (z3Neg (z3Col j))
    blocks.flatten.Perm ((List.finRange n).flatMap fun j => z3ColBlock n (pos j) (neg j) j) := by
  intro blocks pos neg
  refine List.perm_iff_count.mpr fun x => ?_
  classical
  have hlhs_eq : blocks.flatten = (List.finRange (2 * n)).flatMap fun i =>
      z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col) := by
    have haux : ∀ (l : List (Fin (2 * n))) (f : Fin (2 * n) → List (Z3Pair (2 * n + 0))),
        (l.map f).flatten = l.flatMap f := fun l f => by
      induction l with | nil => rfl | cons a l ih => simp [List.flatMap_cons, ih]
    exact haux _ _
  rw [z3_count_flatMap]
  by_cases hC : ∃ j : Fin n, x = z3Col j
  · obtain ⟨j, rfl⟩ := hC
    rw [z3_sum_map_eq_single j _ (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)
      (fun k _ hne => by
        dsimp only [z3ColBlock]
        rw [List.count_append, z3_pairs_count _ (z3_z3Col_ne_neg k k), z3_triples_count]
        have he1 : z3Col j ≠ z3Col k := fun h => hne (z3_z3Col_inj h).symm
        have he2 : z3Col j ≠ z3Neg (z3Col k) := z3_z3Col_ne_neg j k
        split_ifs <;> simp_all)]
    have hcc := (z3_colCount_flat u j (List.finRange (2 * n))).2.2
    rw [← hlhs_eq] at hcc
    have hd := z3_zmod3_diff_div (pos j) (neg j) (hcc.trans (hker j))
    dsimp only [z3ColBlock, pos, neg] at hd ⊢
    rw [List.count_append, z3_pairs_count _ (z3_z3Col_ne_neg j j), z3_triples_count]
    have hneq := z3_z3Col_ne_neg j j
    by_cases hqp : blocks.flatten.count (z3Neg (z3Col j)) ≤ blocks.flatten.count (z3Col j) <;>
      · simp [hqp, hneq, hneq.symm] at hd ⊢; try omega
  · by_cases hN : ∃ j : Fin n, x = z3Neg (z3Col j)
    · obtain ⟨j, rfl⟩ := hN
      rw [z3_sum_map_eq_single j _ (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)
        (fun k _ hne => by
          dsimp only [z3ColBlock]
          rw [List.count_append, z3_pairs_count _ (z3_z3Col_ne_neg k k), z3_triples_count]
          have he1 : z3Neg (z3Col j) ≠ z3Col k := (z3_z3Col_ne_neg k j).symm
          have he2 : z3Neg (z3Col j) ≠ z3Neg (z3Col k) :=
            fun h => hne (z3_z3Col_inj (z3_neg_inj h)).symm
          split_ifs <;> simp_all)]
      have hcc := (z3_colCount_flat u j (List.finRange (2 * n))).2.2
      rw [← hlhs_eq] at hcc
      have hd := z3_zmod3_diff_div (pos j) (neg j) (hcc.trans (hker j))
      dsimp only [z3ColBlock, pos, neg] at hd ⊢
      rw [List.count_append, z3_pairs_count _ (z3_z3Col_ne_neg j j), z3_triples_count]
      have hneq := (z3_z3Col_ne_neg j j).symm
      by_cases hqp : blocks.flatten.count (z3Neg (z3Col j)) ≤ blocks.flatten.count (z3Col j) <;>
        · simp [hqp, hneq, hneq.symm] at hd ⊢; try omega
    · have hl : blocks.flatten.count x = 0 := List.count_eq_zero.mpr fun hm => by
        obtain ⟨bs, hbs, hx⟩ := List.mem_flatten.mp hm
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbs
        obtain ⟨j, hj | hj⟩ := z3_row_mem i (u i) hx
        · exact hC ⟨j, hj⟩
        · exact hN ⟨j, hj⟩
      have hr : (List.map (fun j => (z3ColBlock n (pos j) (neg j) j).count x)
          (List.finRange n)).sum = 0 := List.sum_eq_zero fun v hv => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        dsimp only [z3ColBlock]
        rw [List.count_append, z3_pairs_count _ (z3_z3Col_ne_neg j j), z3_triples_count]
        have h1 : x ≠ z3Col j := fun h => hC ⟨j, h⟩
        have h2 : x ≠ z3Neg (z3Col j) := fun h => hN ⟨j, h⟩
        split_ifs <;> simp_all
      omega

private theorem z3_mod3_row_valid {S : Z3Schemas} {n B0 Mlen Bσ Bline : Nat}
    (_hc : Z3Ctx S.M B0 Mlen Bσ Bline) (hB0_bal : 43 * (Mlen ^ 4 + 1) ≤ B0)
    (xs : List (Z3Pair (2 * n + 0))) (hlen : xs.length ≤ Mlen) (hX : ∀ X ∈ xs, z3PairMax X ≤ 3) :
    z3PairMax (z3BalSum xs) ≤ B0 :=
  le_trans (z3BalSum_max_le xs.length xs 3 le_rfl hX)
    (le_trans (Nat.mul_le_mul_left 43 (Nat.add_le_add_right (Nat.pow_le_pow_left hlen 4) 1)) hB0_bal)

private noncomputable def z3EmitColZero (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (_hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline)
    (hB0_bal : 43 * (Mlen ^ 4 + 1) ≤ B0) (hMlen : 16 ≤ Mlen) (j : Fin n) (p q : Nat)
    (hpq : ((p : Nat) : ZMod 3) + 2 * (q : Nat) = 0)
    (hpM : 2 * p ≤ Mlen) (hqM : 2 * q ≤ Mlen)
    (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))))
    (hb : z2_efMaxForm b Bline) (hv : ∃ idx, b.HasLine idx (z3Valid (z3Col j)))
    (hvn : ∃ idx, b.HasLine idx (z3Valid (z3Neg (z3Col j)))) :
    Z2StepOut b
      (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) +
        5 * (z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2) + 20 * (S.L + 6)) Bline
      (z3Eq (z3BalSum (z3ColBlock n p q j)) (z3Const 0)) :=
  have hB0_ge3 : 3 ≤ B0 := hc.b0_ge3
  let m := min p q
  let t := (max p q - m) / 3
  let Q := if q ≤ p then z3Col (n := n) j else z3Neg (z3Col (n := n) j)
  let P := z3PairsList (z3Col (n := n) j) m
  let T := z3TriplesList Q t
  have hm_le : 2 * m ≤ Mlen := by dsimp only [m]; omega
  have ht_le : 3 * t ≤ Mlen := by dsimp only [t, m]; omega
  have hcol0 : z3PairMax (z3Col (n := n) j : Z3Pair (2 * n + 0)) ≤ B0 := by rw [z3Col_max]; omega
  have hQ0 : z3PairMax Q ≤ B0 := by
    dsimp only [Q]; split_ifs <;> [rw [z3Col_max]; rw [z3_pairMax_comm, z3Col_max]] <;> omega
  have hQ3 : z3PairMax Q ≤ 3 := by
    dsimp only [Q]; split_ifs <;> [rw [z3Col_max]; rw [z3_pairMax_comm, z3Col_max]] <;> omega
  let sP := z3EmitPairs S hc (z3Col j) hcol0 m b hb hm_le hv
  have hQv : ∃ idx, sP.out.HasLine idx (z3Valid Q) := by
    dsimp only [Q]; split_ifs
    · exact ⟨Classical.choose hv, sP.mono _ _ (Classical.choose_spec hv)⟩
    · exact ⟨Classical.choose hvn, sP.mono _ _ (Classical.choose_spec hvn)⟩
  let sT := z3EmitTriples S hc Q hQ0 t sP.out sP.maxF ht_le hQv
  have hPB0 : z3PairMax (z3BalSum P) ≤ B0 :=
    z3_mod3_row_valid hc hB0_bal P (by dsimp only [P]; rw [z3PairsList_length]; exact hm_le)
      fun X hX => by
        rcases z3PairsList_mem _ m hX with rfl | rfl <;>
          [rw [z3Col_max]; rw [z3_pairMax_comm, z3Col_max]] <;> omega
  have hTB0 : z3PairMax (z3BalSum T) ≤ B0 :=
    z3_mod3_row_valid hc hB0_bal T (by dsimp only [T]; rw [z3TriplesList_length]; exact ht_le)
      fun X hX => by rw [z3TriplesList_mem Q t hX]; exact hQ3
  have hz0 : z3PairMax ((.falsum, .falsum) : Z3Pair (2 * n + 0)) ≤ B0 := by
    have : z3PairMax ((.falsum, .falsum) : Z3Pair (2 * n + 0)) = 1 := rfl; omega
  let sCg := z3EmitBalCongr S hc 2 [z3BalSum P, z3BalSum T] [(.falsum, .falsum), (.falsum, .falsum)]
    sT.out le_rfl sT.maxF rfl (by simp; omega)
    (fun R hR => by
      rcases List.mem_cons.mp hR with rfl | h1
      · exact hPB0
      · rw [List.mem_singleton.mp h1]; exact hTB0)
    (fun R hR => by
      rcases List.mem_cons.mp hR with rfl | h1
      · exact hz0
      · rw [List.mem_singleton.mp h1]; exact hz0)
    fun k hk => by
      have hk2 : k < 2 := by simpa using hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨sP.out.lines.length - 1, sT.mono _ _ sP.last⟩
      · exact ⟨sT.out.lines.length - 1, sT.last⟩
  let sCE := z3EmitBalConstEval S hc 2 [0, 0] sCg.out le_rfl (by simp; omega) sCg.maxF
  have hCE_eq : z3BalSum ([0, 0].map (z3Const (N := 2 * n + 0))) =
      z3BalSum [(.falsum, .falsum), (.falsum, .falsum)] := by
    simp only [List.map_cons, List.map_nil, z3_const_zero]
  have hsum0 : ([0, 0] : List (ZMod 3)).sum = 0 := by decide
  let sFl := z3EmitFlatten S hc 2 [P, T] sCE.out le_rfl sCE.maxF (by simp; omega)
    (by simp [P, T, z3PairsList_length, z3TriplesList_length]; dsimp only [m, t]; omega)
    (fun xs hxs R hR => by
      rcases List.mem_cons.mp hxs with rfl | h1
      · rcases z3PairsList_mem _ m hR with rfl | rfl <;>
          [rw [z3Col_max]; rw [z3_pairMax_comm, z3Col_max]] <;> omega
      · rw [List.mem_singleton.mp h1] at hR; rw [z3TriplesList_mem Q t hR]; exact hQ0)
    (fun xs hxs => by
      rcases List.mem_cons.mp hxs with rfl | h1
      · exact hPB0
      · rw [List.mem_singleton.mp h1]; exact hTB0)
    fun xs hxs R hR => by
      rcases List.mem_cons.mp hxs with rfl | h1
      · rcases z3PairsList_mem _ m hR with rfl | rfl
        · exact ⟨Classical.choose hv,
            sCE.mono _ _ (sCg.mono _ _ (sT.mono _ _ (sP.mono _ _ (Classical.choose_spec hv))))⟩
        · exact ⟨Classical.choose hvn,
            sCE.mono _ _ (sCg.mono _ _ (sT.mono _ _ (sP.mono _ _ (Classical.choose_spec hvn))))⟩
      · rw [List.mem_singleton.mp h1] at hR; rw [z3TriplesList_mem Q t hR]
        exact ⟨Classical.choose hQv, sCE.mono _ _ (sCg.mono _ _ (sT.mono _ _ (Classical.choose_spec hQv)))⟩
  have hFl_eq : z3BalFlatten [P, T] = z3ColBlock n p q j := by
    rw [z3BalFlatten]
    simp only [z2_evensOdds, z3BalFlatten, z3ColBlock, P, T, m, Q, t]
  have hBs : ∀ (xs : List (Z3Pair (2 * n + 0))), xs.length ≤ Mlen → (∀ X ∈ xs, z3PairMax X ≤ 3) →
      z3PairMax (z3BalSum xs) ≤ Bσ := fun xs hl hX =>
    le_trans (z3_mod3_row_valid hc hB0_bal xs hl hX) (le_trans Z3Ctx.b0_le_bp hc.bp_le_bσ)
  have hBl_bσ : z3PairMax (z3BalSum (z3ColBlock n p q j)) ≤ Bσ := by
    refine hBs _ ?_ fun X hX => by
      rcases List.mem_append.mp hX with h1 | h2
      · rcases z3PairsList_mem _ m h1 with rfl | rfl <;>
          [rw [z3Col_max]; rw [z3_pairMax_comm, z3Col_max]] <;> omega
      · rw [z3TriplesList_mem Q t h2]; exact hQ3
    dsimp only [z3ColBlock]; rw [List.length_append, z3PairsList_length, z3TriplesList_length]
    change 2 * m + 3 * t ≤ Mlen; omega
  have hLs_bσ : z3PairMax (z3BalSum [z3BalSum P, z3BalSum T]) ≤ Bσ :=
    hc.bal_le_bσ _ (by simp; omega)
      (fun R hR => by
        rcases List.mem_cons.mp hR with rfl | h1
        · exact hPB0
        · rw [List.mem_singleton.mp h1]; exact hTB0)
  have hZ2_bσ : z3PairMax (z3BalSum ([(.falsum, .falsum), (.falsum, .falsum)] :
      List (Z3Pair (2 * n + 0)))) ≤ Bσ :=
    hc.bal_le_bσ _ (by simp; omega) (fun R hR => by
      rcases List.mem_cons.mp hR with rfl | h1 <;> [exact hz0; (rw [List.mem_singleton.mp h1]; exact hz0)])
  have hC0_bσ : z3PairMax (z3Const (N := 2 * n + 0) 0) ≤ Bσ :=
    le_trans (Z3Ctx.const_le_bp 0) hc.bp_le_bσ
  let sSym := z3EmitEqSymm S hc sFl.out sFl.maxF (z3BalSum ([P, T].map z3BalSum))
    (z3BalSum (z3ColBlock n p q j)) hLs_bσ hBl_bσ (sFl.out.lines.length - 1)
    (z3_hasLine_cast (by rw [hFl_eq]) sFl.last)
  let sT1 := z3EmitEqTrans S hc sSym.out sSym.maxF (z3BalSum (z3ColBlock n p q j))
    (z3BalSum [z3BalSum P, z3BalSum T]) (z3BalSum [(.falsum, .falsum), (.falsum, .falsum)])
    hBl_bσ hLs_bσ hZ2_bσ (sSym.out.lines.length - 1) (sCg.out.lines.length - 1)
    sSym.last (sSym.mono (sCg.out.lines.length - 1) _
      (sFl.mono (sCg.out.lines.length - 1) _ (sCE.mono (sCg.out.lines.length - 1) _ sCg.last)))
  let sT2 := z3EmitEqTrans S hc sT1.out sT1.maxF (z3BalSum (z3ColBlock n p q j))
    (z3BalSum [(.falsum, .falsum), (.falsum, .falsum)]) (z3Const 0) hBl_bσ hZ2_bσ hC0_bσ
    (sT1.out.lines.length - 1) (sCE.out.lines.length - 1)
    sT1.last (sT1.mono (sCE.out.lines.length - 1) _ (sSym.mono (sCE.out.lines.length - 1) _
      (sFl.mono (sCE.out.lines.length - 1) _ (z3_hasLine_cast (by rw [hCE_eq, hsum0]) sCE.last))))
  { out := sT2.out
    lt := Nat.lt_trans sP.lt (Nat.lt_trans sT.lt (Nat.lt_trans sCg.lt (Nat.lt_trans sCE.lt
      (Nat.lt_trans sFl.lt (Nat.lt_trans sSym.lt (Nat.lt_trans sT1.lt sT2.lt))))))
    up := by
      have := sP.up; have := sT.up; have := sCg.up; have := sCE.up
      have := sFl.up; have := sSym.up; have := sT1.up; have := sT2.up
      have htb1 : z3TreeBd (4 * (S.L + 6)) 2 ≤ 12 * (S.L + 6) := by
        rw [z3TreeBd]; simp only [Nat.max_eq_right (by decide : 1 ≤ 2)]; omega
      have htb2 : z3TreeBd (6 * (S.L + 6)) 2 ≤ 18 * (S.L + 6) := by
        rw [z3TreeBd]; simp only [Nat.max_eq_right (by decide : 1 ≤ 2)]; omega
      have hm_le_M : m + 1 ≤ Mlen + 1 := by omega
      have ht_le_M : t + 1 ≤ Mlen + 1 := by omega
      let stepW := (12 * Mlen + 1) * (10 * (S.L + 6))
      have hp_bd : (m + 1) * (5 * stepW) ≤ 5 * (Mlen + 1) * stepW := by
        have h := Nat.mul_le_mul_right (5 * stepW) hm_le_M
        exact le_trans h (le_of_eq (by ring))
      have ht_bd : (t + 1) * (6 * stepW) ≤ 6 * (Mlen + 1) * stepW := by
        have h := Nat.mul_le_mul_right (6 * stepW) ht_le_M
        exact le_trans h (le_of_eq (by ring))
      have hM1_le : Mlen + 1 ≤ Mlen + 2 := by omega
      have h11 : 11 * (Mlen + 1) * stepW ≤ 11 * (Mlen + 2) * stepW :=
        Nat.mul_le_mul_right stepW (Nat.mul_le_mul_left 11 hM1_le)
      have hSL : 3 * (S.L + 1) + 30 * (S.L + 6) + 4 ≤ 20 * (S.L + 6) + (Mlen + 2) * stepW := by
        have h18 : 18 ≤ Mlen + 2 := by omega
        have h193 : 193 ≤ 12 * Mlen + 1 := by omega
        have hM1 : 3474 ≤ (Mlen + 2) * (12 * Mlen + 1) := Nat.mul_le_mul h18 h193
        have hm := Nat.mul_le_mul_right (10 * (S.L + 6)) hM1
        have hSL_le : 3 * (S.L + 1) + 30 * (S.L + 6) + 4 ≤ 20 * (S.L + 6) + 3474 * (10 * (S.L + 6)) := by
          have := S.L_pos; omega
        calc 3 * (S.L + 1) + 30 * (S.L + 6) + 4
            ≤ 20 * (S.L + 6) + 3474 * (10 * (S.L + 6)) := hSL_le
          _ ≤ 20 * (S.L + 6) + ((Mlen + 2) * (12 * Mlen + 1)) * (10 * (S.L + 6)) := Nat.add_le_add_left hm _
          _ = 20 * (S.L + 6) + (Mlen + 2) * stepW := by dsimp only [stepW]; ring
      have hd := hpq
      have hall_up : sT2.out.lines.length ≤
          b.lines.length + ((m + 1) * (5 * stepW) + (t + 1) * (6 * stepW) +
            z3TreeBd (4 * (S.L + 6)) 2 + z3TreeBd (6 * (S.L + 6)) 2 +
            z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
            (3 * (S.L + 1) + 4)) := by
        have h1 : sP.out.lines.length ≤ b.lines.length + (m + 1) * (5 * stepW) := sP.up
        have h2 : sT.out.lines.length ≤ sP.out.lines.length + (t + 1) * (6 * stepW) := sT.up
        have h3 := sCg.up
        have h4 := sCE.up
        have h5 := sFl.up
        have h6 := sSym.up
        have h7 := sT1.up
        have h8 := sT2.up
        have h3sl : (S.L + 1) + (S.L + 2) + (S.L + 2) ≤ 3 * (S.L + 1) + 4 := by omega
        calc sT2.out.lines.length
            ≤ sT1.out.lines.length + (S.L + 2) := h8
          _ ≤ sSym.out.lines.length + (S.L + 2) + (S.L + 2) := Nat.add_le_add_right h7 _
          _ ≤ sFl.out.lines.length + (S.L + 1) + (S.L + 2) + (S.L + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_right h6 _) _
          _ ≤ sCE.out.lines.length + z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
                (S.L + 1) + (S.L + 2) + (S.L + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h5 _) _) _
          _ ≤ sCg.out.lines.length + z3TreeBd (6 * (S.L + 6)) 2 +
                z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
                (S.L + 1) + (S.L + 2) + (S.L + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
                (Nat.add_le_add_right h4 _) _) _) _
          _ ≤ sT.out.lines.length + z3TreeBd (4 * (S.L + 6)) 2 + z3TreeBd (6 * (S.L + 6)) 2 +
                z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
                (S.L + 1) + (S.L + 2) + (S.L + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
                (Nat.add_le_add_right (Nat.add_le_add_right h3 _) _) _) _) _
          _ ≤ sP.out.lines.length + (t + 1) * (6 * stepW) +
                z3TreeBd (4 * (S.L + 6)) 2 + z3TreeBd (6 * (S.L + 6)) 2 +
                z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
                (S.L + 1) + (S.L + 2) + (S.L + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
                (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h2 _) _) _) _) _) _
          _ ≤ b.lines.length + (m + 1) * (5 * stepW) + (t + 1) * (6 * stepW) +
                z3TreeBd (4 * (S.L + 6)) 2 + z3TreeBd (6 * (S.L + 6)) 2 +
                z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
                (S.L + 1) + (S.L + 2) + (S.L + 2) :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
                (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
                (Nat.add_le_add_right h1 _) _) _) _) _) _) _
          _ ≤ b.lines.length + ((m + 1) * (5 * stepW) + (t + 1) * (6 * stepW) +
                z3TreeBd (4 * (S.L + 6)) 2 + z3TreeBd (6 * (S.L + 6)) 2 +
                z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
                (3 * (S.L + 1) + 4)) := by
              set X := b.lines.length + (m + 1) * (5 * stepW) + (t + 1) * (6 * stepW) +
                z3TreeBd (4 * (S.L + 6)) 2 + z3TreeBd (6 * (S.L + 6)) 2 +
                z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2
              have hX : X + (S.L + 1) + (S.L + 2) + (S.L + 2) ≤ X + (3 * (S.L + 1) + 4) := by omega
              dsimp only [X] at hX
              refine le_trans hX (le_of_eq ?_)
              ring
      have hfl5 : z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 ≤
          5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 := by omega
      have h11' : 5 * (Mlen + 1) * stepW + 6 * (Mlen + 1) * stepW ≤ 11 * (Mlen + 2) * stepW := by
        calc 5 * (Mlen + 1) * stepW + 6 * (Mlen + 1) * stepW
            = 11 * (Mlen + 1) * stepW := by ring
          _ ≤ 11 * (Mlen + 2) * stepW := h11
      calc sT2.out.lines.length
          ≤ b.lines.length + (5 * (Mlen + 1) * stepW + 6 * (Mlen + 1) * stepW +
              12 * (S.L + 6) + 18 * (S.L + 6) +
              5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
              (3 * (S.L + 1) + 4)) := by
            refine le_trans hall_up (Nat.add_le_add_left ?_ _)
            refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              (Nat.add_le_add hp_bd ht_bd) htb1) htb2) hfl5) (le_refl _)
        _ = b.lines.length + ((5 * (Mlen + 1) * stepW + 6 * (Mlen + 1) * stepW) +
              5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
              (3 * (S.L + 1) + 30 * (S.L + 6) + 4)) := by ring
        _ ≤ b.lines.length + (11 * (Mlen + 2) * stepW +
              5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 +
              (20 * (S.L + 6) + (Mlen + 2) * stepW)) := by
            exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right h11' _) hSL) _
        _ = b.lines.length + (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) +
              5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 + 20 * (S.L + 6)) := by
            dsimp only [stepW]; ring
    maxF := sT2.maxF
    mono := fun a χ ha => sT2.mono a χ (sT1.mono a χ (sSym.mono a χ (sFl.mono a χ
      (sCE.mono a χ (sCg.mono a χ (sT.mono a χ (sP.mono a χ ha)))))))
    last := sT2.last }

private noncomputable def z3EmitAllColsZero (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline)
    (hB0_bal : 43 * (Mlen ^ 4 + 1) ≤ B0) (hMlen : 16 ≤ Mlen) (pos neg : Fin n → Nat)
    (hker : ∀ j : Fin n, ((pos j : Nat) : ZMod 3) + 2 * (neg j : Nat) = 0)
    (hpM : ∀ j : Fin n, 2 * pos j ≤ Mlen) (hqM : ∀ j : Fin n, 2 * neg j ≤ Mlen) :
    ∀ (js : List (Fin n))
      (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0)))),
      z2_efMaxForm b Bline →
      (∀ j : Fin n, ∃ idx, b.HasLine idx (z3Valid (z3Col j))) →
      (∀ j : Fin n, ∃ idx, b.HasLine idx (z3Valid (z3Neg (z3Col j)))) →
      { p : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))) //
        p.lines.length ≤ b.lines.length + js.length *
          (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) +
            5 * (z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2) + 20 * (S.L + 6)) ∧
        z2_efMaxForm p Bline ∧ (∀ a χ, b.HasLine a χ → p.HasLine a χ) ∧
        (∀ j ∈ js, ∃ idx, p.HasLine idx (z3Eq (z3BalSum (z3ColBlock n (pos j) (neg j) j)) (z3Const 0))) }
  | [], b, hb, _, _ => ⟨b, by simp, hb, fun _ _ h => h, fun _ h => nomatch h⟩
  | j :: js, b, hb, hv, hvn =>
      let s1 := z3EmitColZero S hn hc hB0_bal hMlen j (pos j) (neg j) (hker j) (hpM j) (hqM j)
        b hb (hv j) (hvn j)
      let sRec := z3EmitAllColsZero S hn hc hB0_bal hMlen pos neg hker hpM hqM js s1.out s1.maxF
        (fun k => let w := hv k; ⟨Classical.choose w, s1.mono _ _ (Classical.choose_spec w)⟩)
        (fun k => let w := hvn k; ⟨Classical.choose w, s1.mono _ _ (Classical.choose_spec w)⟩)
      ⟨sRec.1,
        by
          have h1 := s1.up
          have h2 := sRec.2.1
          rw [List.length_cons, Nat.add_mul js.length 1]
          simp only [Nat.one_mul]
          omega,
        sRec.2.2.1, fun a χ ha => sRec.2.2.2.1 a χ (s1.mono a χ ha),
        fun k hk => (List.mem_cons.mp hk).elim
          (fun h => ⟨s1.out.lines.length - 1, sRec.2.2.2.1 _ _ (h ▸ s1.last)⟩)
          (fun h => sRec.2.2.2.2 k h)⟩

private theorem z3_mod3_poly_arith (SM SL n B0 Mlen Bσ Bline linesLen : Nat)
    (hn : 1 ≤ n) (hSL : 1 ≤ SL) (hSM : 1 ≤ SM)
    (hMlen : Mlen = 16 * (n + 1)) (hB0 : B0 = 43 * (Mlen ^ 4 + 1))
    (hBσ : Bσ = 50 * ((B0 + 40) * (Mlen ^ 4 + 1)) + 500)
    (hBline : Bline = 20 * SM * (1 + Bσ) + 50000)
    (hlen : linesLen ≤
      n * (3 * SL + 4) + n * (SL + 1) + (2 * n) * (15001000 * (SL + 6)) +
      z3TreeBd (4 * (SL + 6)) (2 * n) + z3TreeBd (6 * (SL + 6)) (2 * n) +
      z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) (2 * n) +
      20 * (Mlen + 1) ^ 3 * (10 * (SL + 6)) +
      n * (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (SL + 6))) +
        5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) 2 + 20 * (SL + 6)) +
      z3TreeBd (4 * (SL + 6)) n + z3TreeBd (6 * (SL + 6)) n +
      z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) n +
      20 * (Mlen + 1) ^ 3 * (10 * (SL + 6)) + 100 * (SL + 6)) :
    linesLen * Bline ≤ 10 ^ 26 * (SM * (SL + 6)) * (n + 2) ^ 12 := by
  let Z := n + 2
  have hZ3 : 3 ≤ Z := by dsimp only [Z]; omega
  have hZ1 : 1 ≤ Z := by omega
  have hM_le : Mlen ≤ 16 * Z := by dsimp only [Z]; omega
  have hM1_le : Mlen + 1 ≤ 17 * Z := by dsimp only [Z]; omega
  have hM2_le : Mlen + 2 ≤ 18 * Z := by dsimp only [Z]; omega
  have h12M_le : 12 * Mlen + 1 ≤ 193 * Z := by dsimp only [Z]; omega
  have hM4 : Mlen ^ 4 + 1 ≤ 65537 * Z ^ 4 := by
    have hpow := Nat.pow_le_pow_left hM_le 4
    have h16 : (16 * Z) ^ 4 = 65536 * Z ^ 4 := by ring
    have hz4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z hZ1
    omega
  have hB0_le : B0 ≤ 2818091 * Z ^ 4 := by
    rw [hB0]; exact le_trans (Nat.mul_le_mul_left 43 hM4) (le_of_eq (by ring))
  have hB0_40 : B0 + 40 ≤ 2818131 * Z ^ 4 := by
    have hz4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z hZ1; omega
  have hBσ_le : Bσ ≤ 9234793000000 * Z ^ 8 := by
    rw [hBσ]
    have hm := Nat.mul_le_mul hB0_40 hM4
    have hr : (2818131 * Z ^ 4) * (65537 * Z ^ 4) = 184691851347 * Z ^ 8 := by ring
    rw [hr] at hm
    have hz8 : 1 ≤ Z ^ 8 := Nat.one_le_pow 8 Z hZ1
    omega
  have hBline_le : Bline ≤ 2 * 10 ^ 14 * SM * Z ^ 8 := by
    rw [hBline]
    have hz8 : 1 ≤ Z ^ 8 := Nat.one_le_pow 8 Z hZ1
    have h1B : 1 + Bσ ≤ 9234793000001 * Z ^ 8 := by omega
    have hm : 20 * SM * (1 + Bσ) ≤ 184695860000020 * (SM * Z ^ 8) :=
      le_trans (Nat.mul_le_mul_left _ h1B) (le_of_eq (by ring))
    have hsm : 50000 ≤ 50000 * (SM * Z ^ 8) :=
      Nat.le_mul_of_pos_right 50000 (Nat.mul_pos hSM hz8)
    calc 20 * SM * (1 + Bσ) + 50000
        ≤ 184695860000020 * (SM * Z ^ 8) + 50000 * (SM * Z ^ 8) := Nat.add_le_add hm hsm
      _ = 184695860050020 * (SM * Z ^ 8) := by ring
      _ ≤ 2 * 10 ^ 14 * SM * Z ^ 8 :=
          le_trans (Nat.mul_le_mul_right (SM * Z ^ 8) (by decide : 184695860050020 ≤ 2 * 10 ^ 14))
            (le_of_eq (by ring))
  have htb : ∀ C k, k ≤ 2 * Z → z3TreeBd C k ≤ 5 * Z * C := fun C k hk => by
    dsimp only [z3TreeBd]
    have hm := Nat.mul_le_mul_right C (by omega : 2 * max 1 k - 1 ≤ 5 * Z)
    exact le_trans hm (le_of_eq (by ring))
  have hlen_le : linesLen ≤ 5 * 10 ^ 11 * (SL + 6) * Z ^ 4 := by
    have h1 := htb (4 * (SL + 6)) (2 * n) (by dsimp only [Z]; omega)
    have h2 := htb (6 * (SL + 6)) (2 * n) (by dsimp only [Z]; omega)
    have h3 := htb (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) (2 * n) (by dsimp only [Z]; omega)
    have h4 := htb (4 * (SL + 6)) n (by dsimp only [Z]; omega)
    have h5 := htb (6 * (SL + 6)) n (by dsimp only [Z]; omega)
    have h6 := htb (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) n (by dsimp only [Z]; omega)
    have h7 : z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) 2 ≤
        3 * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) := by
      dsimp only [z3TreeBd]; simp only [Nat.max_eq_right (by decide : 1 ≤ 2)]; omega
    have hm2 : (Mlen + 1) ^ 2 ≤ 289 * Z ^ 2 := by
      have h := Nat.pow_le_pow_left hM1_le 2; exact le_trans h (le_of_eq (by ring))
    have hm3 : (Mlen + 1) ^ 3 ≤ 4913 * Z ^ 3 := by
      have h := Nat.pow_le_pow_left hM1_le 3; exact le_trans h (le_of_eq (by ring))
    have hz4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z hZ1
    have hz2 : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z hZ1
    have hn_le : n ≤ Z := by dsimp only [Z]; omega
    have hZ2_le : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by decide)
    have hZ3_le : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by decide)
    have hZ_Z4 : Z ≤ Z ^ 4 := Nat.le_self_pow (by decide) Z
    have hZ_Z3 : Z ≤ Z ^ 3 := Nat.le_self_pow (by decide) Z
    have hterm_M3 : 20 * (Mlen + 1) ^ 3 * (10 * (SL + 6)) ≤ 982600 * ((SL + 6) * Z ^ 4) := by
      calc 20 * (Mlen + 1) ^ 3 * (10 * (SL + 6))
          ≤ 20 * (4913 * Z ^ 3) * (10 * (SL + 6)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 hm3)
        _ = 982600 * ((SL + 6) * Z ^ 3) := by ring
        _ ≤ 982600 * ((SL + 6) * Z ^ 4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ3_le)
    have hterm_tree : 5 * Z * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) ≤ 202300 * ((SL + 6) * Z ^ 4) := by
      calc 5 * Z * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6)))
          ≤ 5 * Z * (14 * (289 * Z ^ 2) * (10 * (SL + 6))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 14 hm2))
        _ = 202300 * ((SL + 6) * Z ^ 3) := by ring
        _ ≤ 202300 * ((SL + 6) * Z ^ 4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ3_le)
    have hterm_col : n * (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (SL + 6))) +
        5 * (3 * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6)))) + 20 * (SL + 6)) ≤
        4200000 * ((SL + 6) * Z ^ 4) := by
      have ha : 12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (SL + 6))) ≤
          416880 * (SL + 6) * Z ^ 2 := by
        have h12 : 12 * (Mlen + 2) ≤ 216 * Z := by omega
        have h19 : (12 * Mlen + 1) * (10 * (SL + 6)) ≤ (193 * Z) * (10 * (SL + 6)) :=
          Nat.mul_le_mul_right _ h12M_le
        exact le_trans (Nat.mul_le_mul h12 h19) (le_of_eq (by ring))
      have hb : 5 * (3 * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6)))) ≤ 606900 * (SL + 6) * Z ^ 2 := by
        have h14 : 14 * (Mlen + 1) ^ 2 ≤ 4046 * Z ^ 2 :=
          le_trans (Nat.mul_le_mul_left 14 hm2) (le_of_eq (by ring))
        calc 5 * (3 * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))))
            = 15 * ((14 * (Mlen + 1) ^ 2) * (10 * (SL + 6))) := by ring
          _ ≤ 15 * ((4046 * Z ^ 2) * (10 * (SL + 6))) :=
              Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right (10 * (SL + 6)) h14)
          _ = 606900 * (SL + 6) * Z ^ 2 := by ring
      have hc : 20 * (SL + 6) ≤ 20 * (SL + 6) * Z ^ 2 := by
        calc 20 * (SL + 6) = 20 * (SL + 6) * 1 := (Nat.mul_one _).symm
          _ ≤ 20 * (SL + 6) * Z ^ 2 := Nat.mul_le_mul_left _ hz2
      have hsum3 : 12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (SL + 6))) +
          5 * (3 * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6)))) + 20 * (SL + 6) ≤
          1023800 * (SL + 6) * Z ^ 2 := by
        calc _ ≤ 416880 * (SL + 6) * Z ^ 2 + 606900 * (SL + 6) * Z ^ 2 + 20 * (SL + 6) * Z ^ 2 :=
              Nat.add_le_add (Nat.add_le_add ha hb) hc
          _ = 1023800 * (SL + 6) * Z ^ 2 := by ring
      calc n * (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (SL + 6))) +
            5 * (3 * (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6)))) + 20 * (SL + 6))
          ≤ Z * (1023800 * (SL + 6) * Z ^ 2) := Nat.mul_le_mul hn_le hsum3
        _ = 1023800 * ((SL + 6) * Z ^ 3) := by ring
        _ ≤ 4200000 * ((SL + 6) * Z ^ 4) := by
            refine le_trans (Nat.mul_le_mul_left 1023800 (Nat.mul_le_mul_left _ hZ3_le)) ?_
            exact Nat.mul_le_mul_right _ (by decide)
    have hterm_row : (2 * n) * (15001000 * (SL + 6)) ≤ 30002000 * ((SL + 6) * Z ^ 4) := by
      have h2n : 2 * n ≤ 2 * Z := by omega
      calc (2 * n) * (15001000 * (SL + 6))
          ≤ (2 * Z) * (15001000 * (SL + 6)) := Nat.mul_le_mul_right _ h2n
        _ = 30002000 * ((SL + 6) * Z) := by ring
        _ ≤ 30002000 * ((SL + 6) * Z ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_Z4)
    have ht1 : n * (3 * SL + 4) ≤ 4 * ((SL + 6) * Z ^ 4) := by
      calc n * (3 * SL + 4) ≤ Z * (4 * (SL + 6)) := Nat.mul_le_mul hn_le (by omega)
        _ = 4 * ((SL + 6) * Z) := by ring
        _ ≤ 4 * ((SL + 6) * Z ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_Z4)
    have ht2 : n * (SL + 1) ≤ 1 * ((SL + 6) * Z ^ 4) := by
      calc n * (SL + 1) ≤ Z * (SL + 6) := Nat.mul_le_mul hn_le (by omega)
        _ = 1 * ((SL + 6) * Z) := by ring
        _ ≤ 1 * ((SL + 6) * Z ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_Z4)
    have htr1 : 5 * Z * (4 * (SL + 6)) ≤ 20 * ((SL + 6) * Z ^ 4) := by
      calc 5 * Z * (4 * (SL + 6)) = 20 * ((SL + 6) * Z) := by ring
        _ ≤ 20 * ((SL + 6) * Z ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_Z4)
    have htr2 : 5 * Z * (6 * (SL + 6)) ≤ 30 * ((SL + 6) * Z ^ 4) := by
      calc 5 * Z * (6 * (SL + 6)) = 30 * ((SL + 6) * Z) := by ring
        _ ≤ 30 * ((SL + 6) * Z ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_Z4)
    have h100 : 100 * (SL + 6) ≤ 100 * ((SL + 6) * Z ^ 4) := by
      calc 100 * (SL + 6) = 100 * ((SL + 6) * 1) := by ring
        _ ≤ 100 * ((SL + 6) * Z ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz4)
    have hlin_sum : linesLen ≤
        (4 + 1 + 30002000 + 20 + 30 + 202300 + 982600 + 4200000 +
          20 + 30 + 202300 + 982600 + 100) * ((SL + 6) * Z ^ 4) := by
      calc linesLen
          ≤ n * (3 * SL + 4) + n * (SL + 1) + (2 * n) * (15001000 * (SL + 6)) +
              z3TreeBd (4 * (SL + 6)) (2 * n) + z3TreeBd (6 * (SL + 6)) (2 * n) +
              z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) (2 * n) +
              20 * (Mlen + 1) ^ 3 * (10 * (SL + 6)) +
              n * (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (SL + 6))) +
                5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) 2 + 20 * (SL + 6)) +
              z3TreeBd (4 * (SL + 6)) n + z3TreeBd (6 * (SL + 6)) n +
              z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) n +
              20 * (Mlen + 1) ^ 3 * (10 * (SL + 6)) + 100 * (SL + 6) := hlen
        _ ≤ 4 * ((SL + 6) * Z ^ 4) + 1 * ((SL + 6) * Z ^ 4) + 30002000 * ((SL + 6) * Z ^ 4) +
              20 * ((SL + 6) * Z ^ 4) + 30 * ((SL + 6) * Z ^ 4) + 202300 * ((SL + 6) * Z ^ 4) +
              982600 * ((SL + 6) * Z ^ 4) + 4200000 * ((SL + 6) * Z ^ 4) +
              20 * ((SL + 6) * Z ^ 4) + 30 * ((SL + 6) * Z ^ 4) + 202300 * ((SL + 6) * Z ^ 4) +
              982600 * ((SL + 6) * Z ^ 4) + 100 * ((SL + 6) * Z ^ 4) := by
            have hc7 : n * (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (SL + 6))) +
                5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (SL + 6))) 2 + 20 * (SL + 6)) ≤
                4200000 * ((SL + 6) * Z ^ 4) :=
              le_trans (Nat.mul_le_mul_left n (Nat.add_le_add_right
                (Nat.add_le_add_left (Nat.mul_le_mul_left 5 h7) _) _)) hterm_col
            refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) hterm_row)
              (le_trans h1 htr1)) (le_trans h2 htr2)) (le_trans h3 hterm_tree)) hterm_M3) hc7)
              (le_trans h4 htr1)) (le_trans h5 htr2)) (le_trans h6 hterm_tree)) hterm_M3) h100
        _ = _ := by ring
    exact le_trans hlin_sum (le_trans (Nat.mul_le_mul_right _
      (by decide : 4 + 1 + 30002000 + 20 + 30 + 202300 + 982600 + 4200000 +
        20 + 30 + 202300 + 982600 + 100 ≤ 5 * 10 ^ 11)) (le_of_eq (by ring)))
  have hm := Nat.mul_le_mul hlen_le hBline_le
  have htot : (5 * 10 ^ 11 * (SL + 6) * Z ^ 4) * (2 * 10 ^ 14 * SM * Z ^ 8) =
      10 ^ 26 * (SM * (SL + 6)) * Z ^ 12 := by ring
  exact le_trans hm (le_of_eq htot)

private theorem expanderMod3CNF_poly_ef_noext :
    ∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
      ∃ π : EFProof (expanderMod3CNF n), π.extCount = 0 ∧ π.symbolSize ≤ C * (n + 2) ^ d := by
  classical
  obtain ⟨S, -⟩ := z3Schemas_exists
  let C := 10 ^ 26 * (S.M * (S.L + 6)) + 1
  refine ⟨C, 12, by decide, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    let b0 : EFBuilder ((expanderMod3CNF 0).map clauseToFrege) ([] : List (FregeFormula (2 * 0 + 0))) :=
      EFBuilder.empty _ []
    have hmem : ([] : Clause (2 * 0)) ∈ expanderMod3CNF 0 := by simp [expanderMod3CNF]
    have hhyp : (clauseToFrege ([] : Clause (2 * 0))) ∈ (expanderMod3CNF 0).map clauseToFrege :=
      List.mem_map.mpr ⟨[], hmem, rfl⟩
    let b1 := b0.push (.hyp (clauseToFrege [])) (by simp [EFStep.isValid, hhyp])
    have hne : b1.steps ≠ [] := b0.push_steps_nonempty _ _
    have hlast : b1.HasLine (b1.lines.length - 1) (liftFormula 0 .falsum) :=
      b0.hasLine_push_self (.hyp (clauseToFrege [])) (by simp [EFStep.isValid, hhyp])
    let π := b1.toDeriv rfl rfl hne hlast
    refine ⟨π, rfl, ?_⟩
    have hsz : EFProof.symbolSize π = 1 := by
      dsimp only [EFProof.symbolSize, EFDeriv.symbolSize, π, EFBuilder.toDeriv]
      rw [← b1.lines_eq]
      rfl
    dsimp only [EFProof.symbolSize] at *
    rw [hsz]
    exact le_trans (by decide : 1 ≤ 1 * 2 ^ 12) (Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let u := expanderMod3Dual n
    obtain ⟨hker, hrhs⟩ := expanderMod3Dual_spec hn
    let Mlen := 16 * (n + 1)
    let B0 := 43 * (Mlen ^ 4 + 1)
    let Bσ := 50 * ((B0 + 40) * (Mlen ^ 4 + 1)) + 500
    let Bline := 20 * S.M * (1 + Bσ) + 50000
    have hMlen16 : 16 ≤ Mlen := by dsimp only [Mlen]; omega
    have hB0_200 : 200 ≤ B0 := by
      have : 16 ^ 4 ≤ Mlen ^ 4 := Nat.pow_le_pow_left hMlen16 4
      have : (16 : Nat) ^ 4 = 65536 := by decide
      dsimp only [B0]; omega
    have hc : Z3Ctx S.M B0 Mlen Bσ Bline := ⟨S.M_pos, by omega, le_rfl, le_rfl⟩
    let b0 : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))) :=
      EFBuilder.empty _ []
    let sCols := z3EmitAllColsValid S hn hc (List.finRange n) b0 (fun _ h => nomatch h)
    let sNegs := z3EmitAllNegColsValid S hc (List.finRange n) sCols.1 sCols.2.2.1
      fun j _ => sCols.2.2.2.2 j (List.mem_finRange j)
    have hVC : ∀ j : Fin n, ∃ idx, sNegs.1.HasLine idx (z3Valid (z3Col j)) := fun j =>
      let w := sCols.2.2.2.2 j (List.mem_finRange j)
      ⟨Classical.choose w, sNegs.2.2.2.1 _ _ (Classical.choose_spec w)⟩
    have hVNC : ∀ j : Fin n, ∃ idx, sNegs.1.HasLine idx (z3Valid (z3Neg (z3Col j))) := fun j =>
      sNegs.2.2.2.2 j (List.mem_finRange j)
    let sRows := z3EmitAllSignedRows S hn hc hB0_200 hMlen16 u (List.finRange (2 * n))
      sNegs.1 sNegs.2.2.1 hVC
    let blocks := (List.finRange (2 * n)).map fun i =>
      z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)
    let rhss := (List.finRange (2 * n)).map fun i => u i * expanderMod3RHS n i
    have hbl_len : blocks.length = 2 * n := by simp [blocks]
    have hrh_len : rhss.length = 2 * n := by simp [rhss]
    have hflat_le : blocks.flatten.length ≤ Mlen := by
      have haux : ∀ (l : List (Fin (2 * n))),
          (l.map fun i => z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col)).flatten.length ≤
            8 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
            have hwt : (rowSupport (explicitExpanderMat n) a).length ≤ 8 := by
              by_cases hn8 : 8 ≤ n
              · exact explicitExpanderMat_rowWeight_le_8 n hn8 a
              · have := List.length_filter_le (fun j => explicitExpanderMat n a j) (List.finRange n)
                dsimp only [rowSupport]; rw [List.length_finRange] at this; omega
            have hsrow : (z3SignedRow (u a) ((rowSupport (explicitExpanderMat n) a).map z3Col)).length ≤ 8 := by
              dsimp only [z3SignedRow]; split_ifs <;> simp [hwt]
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
            omega
      have htot := haux (List.finRange (2 * n))
      rw [List.length_finRange] at htot
      dsimp only [blocks, Mlen]; omega
    have hbl_elem3 : ∀ xs ∈ blocks, ∀ P ∈ xs, z3PairMax P ≤ 3 := fun xs hxs P hP => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hxs
      obtain ⟨j, hj | hj⟩ := z3_row_mem i (u i) hP <;>
        [rw [hj, z3Col_max]; rw [hj, z3_pairMax_comm, z3Col_max]] <;> omega
    have hbl_sum_B0 : ∀ xs ∈ blocks, z3PairMax (z3BalSum xs) ≤ B0 := fun xs hxs => by
      have hlen_xs : xs.length ≤ Mlen :=
        le_trans (List.Sublist.length_le (List.sublist_flatten_of_mem hxs)) hflat_le
      exact z3_mod3_row_valid hc le_rfl xs hlen_xs (hbl_elem3 xs hxs)
    let sRCg := z3EmitBalCongr S hc (2 * n) (blocks.map z3BalSum) (rhss.map z3Const) sRows.1
      (by simp [blocks]) sRows.2.2.1 (by simp [blocks, rhss]) (by simp [blocks, Mlen]; omega)
      (fun R hR => by obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hR; exact hbl_sum_B0 xs hxs)
      (fun R hR => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hR
        exact le_trans (Z3Ctx.const_le_bp (B0 := 0) (Mlen := 0) t) (by omega))
      (fun k hk => by
        have hk2 : k < 2 * n := by simp [blocks] at hk; exact hk
        let fi : Fin (2 * n) := ⟨k, hk2⟩
        obtain ⟨idx, hidx⟩ := sRows.2.2.2.2 fi (List.mem_finRange fi)
        refine ⟨idx, z3_hasLine_cast (by
          simp [blocks, rhss, List.getElem_map, List.getElem_finRange]; rfl) hidx⟩)
    let sRCE := z3EmitBalConstEval S hc (2 * n) rhss sRCg.out (by simp [rhss])
      (by dsimp only [rhss, Mlen]; simp; omega) sRCg.maxF
    have hrh_sum : rhss.sum = 1 := by
      change zmodInner u (expanderMod3RHS n) = 1; exact hrhs
    let sRFl := z3EmitFlatten S hc (2 * n) blocks sRCE.out (le_of_eq hbl_len) sRCE.maxF
      (by dsimp only [Mlen]; omega) hflat_le
      (fun xs hxs P hP => le_trans (hbl_elem3 xs hxs P hP) (by omega)) hbl_sum_B0
      fun xs hxs P hP => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hxs
        obtain ⟨j, rfl | rfl⟩ := z3_row_mem i (u i) hP
        · exact ⟨Classical.choose (hVC j), sRCE.mono _ _ (sRCg.mono _ _
            (sRows.2.2.2.1 _ _ (Classical.choose_spec (hVC j))))⟩
        · exact ⟨Classical.choose (hVNC j), sRCE.mono _ _ (sRCg.mono _ _
            (sRows.2.2.2.1 _ _ (Classical.choose_spec (hVNC j))))⟩
    let pos := fun j : Fin n => blocks.flatten.count (z3Col j)
    let neg := fun j : Fin n => blocks.flatten.count (z3Neg (z3Col j))
    let colBlocks := (List.finRange n).map fun j => z3ColBlock n (pos j) (neg j) j
    have hcb_eq : colBlocks.flatten = (List.finRange n).flatMap fun j => z3ColBlock n (pos j) (neg j) j := by
      have haux : ∀ (l : List (Fin n)) (f : Fin n → List (Z3Pair (2 * n + 0))),
          (l.map f).flatten = l.flatMap f := fun l f => by
        induction l with | nil => rfl | cons a l ih => simp [List.flatMap_cons, ih]
      exact haux _ _
    have hperm_cb : (z3BalFlatten blocks).Perm colBlocks.flatten :=
      (z3BalFlatten_perm (2 * n) blocks (le_of_eq hbl_len)).trans
        (by rw [hcb_eq]; exact z3_blocks_perm u hker)
    have hbl_fl_len : (z3BalFlatten blocks).length ≤ Mlen := by
      rw [hperm_cb.length_eq, hcb_eq, ← (z3_blocks_perm u hker).length_eq]; exact hflat_le
    have hcb_flat_len : colBlocks.flatten.length ≤ Mlen := by
      rw [hcb_eq, ← (z3_blocks_perm u hker).length_eq]; exact hflat_le
    have hfl_val : ∀ P ∈ z3BalFlatten blocks, ∃ idx, sRFl.out.HasLine idx (z3Valid P) := fun P hP => by
      have hm := (z3BalFlatten_perm (2 * n) blocks (le_of_eq hbl_len)).mem_iff.mp hP
      obtain ⟨xs, hxs, hPx⟩ := List.mem_flatten.mp hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hxs
      obtain ⟨j, rfl | rfl⟩ := z3_row_mem i (u i) hPx
      · exact ⟨Classical.choose (hVC j), sRFl.mono _ _ (sRCE.mono _ _ (sRCg.mono _ _
          (sRows.2.2.2.1 _ _ (Classical.choose_spec (hVC j)))))⟩
      · exact ⟨Classical.choose (hVNC j), sRFl.mono _ _ (sRCE.mono _ _ (sRCg.mono _ _
          (sRows.2.2.2.1 _ _ (Classical.choose_spec (hVNC j)))))⟩
    have hfl_b0 : ∀ P ∈ z3BalFlatten blocks, z3PairMax P ≤ B0 := fun P hP => by
      have hm := (z3BalFlatten_perm (2 * n) blocks (le_of_eq hbl_len)).mem_iff.mp hP
      obtain ⟨xs, hxs, hPx⟩ := List.mem_flatten.mp hm
      exact le_trans (hbl_elem3 xs hxs P hPx) (by omega)
    let sP1 := z3EmitPermList S hc (z3BalFlatten blocks) colBlocks.flatten hperm_cb sRFl.out sRFl.maxF
      hbl_fl_len hfl_b0 hfl_val
    have hP1_vc : ∀ j : Fin n, ∃ idx, sP1.out.HasLine idx (z3Valid (z3Col j)) := fun j =>
      let w := hVC j
      ⟨Classical.choose w, sP1.mono _ _ (sRFl.mono _ _ (sRCE.mono _ _
        (sRCg.mono _ _ (sRows.2.2.2.1 _ _ (Classical.choose_spec w)))))⟩
    have hP1_vnc : ∀ j : Fin n, ∃ idx, sP1.out.HasLine idx (z3Valid (z3Neg (z3Col j))) := fun j =>
      let w := hVNC j
      ⟨Classical.choose w, sP1.mono _ _ (sRFl.mono _ _ (sRCE.mono _ _
        (sRCg.mono _ _ (sRows.2.2.2.1 _ _ (Classical.choose_spec w)))))⟩
    have hcol_ker : ∀ j : Fin n, ((pos j : Nat) : ZMod 3) + 2 * (neg j : Nat) = 0 := fun j => by
      have hcc := (z3_colCount_flat u j (List.finRange (2 * n))).2.2
      have heq_f : blocks.flatten = (List.finRange (2 * n)).flatMap fun i =>
          z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col) := by
        have haux : ∀ (l : List (Fin (2 * n))) (f : Fin (2 * n) → List (Z3Pair (2 * n + 0))),
            (l.map f).flatten = l.flatMap f := fun l f => by
          induction l with | nil => rfl | cons a l ih => simp [List.flatMap_cons, ih]
        exact haux _ _
      dsimp only [pos, neg]; rw [heq_f]; exact hcc.trans (hker j)
    have hpos_M : ∀ j : Fin n, 2 * pos j ≤ Mlen := fun j => by
      have hcc := (z3_colCount_flat u j (List.finRange (2 * n))).1
      have heq_f : blocks.flatten = (List.finRange (2 * n)).flatMap fun i =>
          z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col) := by
        have haux : ∀ (l : List (Fin (2 * n))) (f : Fin (2 * n) → List (Z3Pair (2 * n + 0))),
            (l.map f).flatten = l.flatMap f := fun l f => by
          induction l with | nil => rfl | cons a l ih => simp [List.flatMap_cons, ih]
        exact haux _ _
      dsimp only [pos]; rw [heq_f]; rw [List.length_finRange] at hcc; dsimp only [Mlen]; omega
    have hneg_M : ∀ j : Fin n, 2 * neg j ≤ Mlen := fun j => by
      have hcc := (z3_colCount_flat u j (List.finRange (2 * n))).2.1
      have heq_f : blocks.flatten = (List.finRange (2 * n)).flatMap fun i =>
          z3SignedRow (u i) ((rowSupport (explicitExpanderMat n) i).map z3Col) := by
        have haux : ∀ (l : List (Fin (2 * n))) (f : Fin (2 * n) → List (Z3Pair (2 * n + 0))),
            (l.map f).flatten = l.flatMap f := fun l f => by
          induction l with | nil => rfl | cons a l ih => simp [List.flatMap_cons, ih]
        exact haux _ _
      dsimp only [neg]; rw [heq_f]; rw [List.length_finRange] at hcc; dsimp only [Mlen]; omega
    let sCBs := z3EmitAllColsZero S hn hc le_rfl hMlen16 pos neg hcol_ker hpos_M hneg_M
      (List.finRange n) sP1.out sP1.maxF hP1_vc hP1_vnc
    have hcb_elem3 : ∀ xs ∈ colBlocks, ∀ P ∈ xs, z3PairMax P ≤ 3 := fun xs hxs P hP => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hxs
      rcases List.mem_append.mp hP with h1 | h2
      · rcases z3PairsList_mem _ _ h1 with rfl | rfl <;>
          [rw [z3Col_max]; rw [z3_pairMax_comm, z3Col_max]] <;> omega
      · rw [z3TriplesList_mem _ _ h2]; split_ifs <;>
          [rw [z3Col_max]; rw [z3_pairMax_comm, z3Col_max]] <;> omega
    have hcb_sum_B0 : ∀ xs ∈ colBlocks, z3PairMax (z3BalSum xs) ≤ B0 := fun xs hxs => by
      have hlen_xs : xs.length ≤ Mlen :=
        le_trans (List.Sublist.length_le (List.sublist_flatten_of_mem hxs)) hcb_flat_len
      exact z3_mod3_row_valid hc le_rfl xs hlen_xs (hcb_elem3 xs hxs)
    let sCCg := z3EmitBalCongr S hc n (colBlocks.map z3BalSum)
      ((List.replicate n (0 : ZMod 3)).map z3Const) sCBs.1
      (by simp [colBlocks]) sCBs.2.2.1 (by simp [colBlocks]) (by dsimp only [colBlocks, Mlen]; simp; omega)
      (fun R hR => by obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hR; exact hcb_sum_B0 xs hxs)
      (fun R hR => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hR
        exact le_trans (Z3Ctx.const_le_bp (B0 := 0) (Mlen := 0) t) (by omega))
      (fun k hk => by
        have hkn : k < n := by simp [colBlocks] at hk; exact hk
        let fj : Fin n := ⟨k, hkn⟩
        obtain ⟨idx, hidx⟩ := sCBs.2.2.2.2 fj (List.mem_finRange fj)
        refine ⟨idx, z3_hasLine_cast (by
          simp [colBlocks, List.getElem_map, List.getElem_finRange, List.getElem_replicate]; rfl) hidx⟩)
    let sCCE := z3EmitBalConstEval S hc n (List.replicate n (0 : ZMod 3)) sCCg.out (by simp)
      (by simp [Mlen]; omega) sCCg.maxF
    have hrep_sum : (List.replicate n (0 : ZMod 3)).sum = 0 := by simp
    let sCFl := z3EmitFlatten S hc n colBlocks sCCE.out (by simp [colBlocks]) sCCE.maxF
      (by simp [colBlocks, Mlen]; omega) hcb_flat_len
      (fun xs hxs P hP => le_trans (hcb_elem3 xs hxs P hP) (by omega)) hcb_sum_B0
      fun xs hxs P hP => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hxs
        have helem : P = z3Col j ∨ P = z3Neg (z3Col j) := by
          rcases List.mem_append.mp hP with h1 | h2
          · exact z3PairsList_mem _ _ h1
          · rw [z3TriplesList_mem _ _ h2]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases helem with rfl | rfl
        · let w := hP1_vc j
          exact ⟨Classical.choose w,
            sCCE.mono _ _ (sCCg.mono _ _ (sCBs.2.2.2.1 _ _ (Classical.choose_spec w)))⟩
        · let w := hP1_vnc j
          exact ⟨Classical.choose w,
            sCCE.mono _ _ (sCCg.mono _ _ (sCBs.2.2.2.1 _ _ (Classical.choose_spec w)))⟩
    let hperm_cfl : colBlocks.flatten.Perm (z3BalFlatten colBlocks) :=
      (z3BalFlatten_perm n colBlocks (by simp [colBlocks])).symm
    let sP2 := z3EmitPermList S hc colBlocks.flatten (z3BalFlatten colBlocks) hperm_cfl
      sCFl.out sCFl.maxF hcb_flat_len
      (fun P hP => by
        obtain ⟨xs, hxs, hPx⟩ := List.mem_flatten.mp hP
        exact le_trans (hcb_elem3 xs hxs P hPx) (by omega))
      (fun P hP => by
        obtain ⟨xs, hxs, hPx⟩ := List.mem_flatten.mp hP
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hxs
        have helem : P = z3Col j ∨ P = z3Neg (z3Col j) := by
          rcases List.mem_append.mp hPx with h1 | h2
          · exact z3PairsList_mem _ _ h1
          · rw [z3TriplesList_mem _ _ h2]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases helem with rfl | rfl
        · let w := hP1_vc j
          exact ⟨Classical.choose w, sCFl.mono _ _ (sCCE.mono _ _ (sCCg.mono _ _
            (sCBs.2.2.2.1 _ _ (Classical.choose_spec w))))⟩
        · let w := hP1_vnc j
          exact ⟨Classical.choose w, sCFl.mono _ _ (sCCE.mono _ _ (sCCg.mono _ _
            (sCBs.2.2.2.1 _ _ (Classical.choose_spec w))))⟩)
    have hb_fl_bσ : z3PairMax (z3BalSum (z3BalFlatten blocks)) ≤ Bσ :=
      hc.bal_le_bσ _ hbl_fl_len hfl_b0
    have hb_map_bσ : z3PairMax (z3BalSum (blocks.map z3BalSum)) ≤ Bσ :=
      hc.bal_le_bσ _ (by simp [blocks, Mlen]; omega)
        (fun R hR => by obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hR; exact hbl_sum_B0 xs hxs)
    have hr_bσ : z3PairMax (z3BalSum (rhss.map z3Const)) ≤ Bσ :=
      hc.bal_le_bσ _ (by simp [rhss, Mlen]; omega)
        (fun R hR => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hR
          have h40 : z3PairMax (z3Const (N := 2 * n + 0) t) ≤ 40 := by
            simpa using Z3Ctx.const_le_bp (B0 := 0) (Mlen := 0) t
          exact le_trans h40 (by omega))
    have hc1_bσ : z3PairMax (z3Const (N := 2 * n + 0) 1) ≤ Bσ :=
      le_trans (Z3Ctx.const_le_bp 1) hc.bp_le_bσ
    have hcb_fl_bσ : z3PairMax (z3BalSum colBlocks.flatten) ≤ Bσ :=
      hc.bal_le_bσ _ hcb_flat_len fun P hP => by
        obtain ⟨xs, hxs, hPx⟩ := List.mem_flatten.mp hP
        exact le_trans (hcb_elem3 xs hxs P hPx) (by omega)
    have hcb_zfl_bσ : z3PairMax (z3BalSum (z3BalFlatten colBlocks)) ≤ Bσ :=
      hc.bal_le_bσ _ (by rw [← hperm_cfl.length_eq]; exact hcb_flat_len) fun P hP => by
        have hm := hperm_cfl.symm.mem_iff.mp hP
        obtain ⟨xs, hxs, hPx⟩ := List.mem_flatten.mp hm
        exact le_trans (hcb_elem3 xs hxs P hPx) (by omega)
    have hcb_map_bσ : z3PairMax (z3BalSum (colBlocks.map z3BalSum)) ≤ Bσ :=
      hc.bal_le_bσ _ (by simp [colBlocks, Mlen]; omega)
        (fun R hR => by obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hR; exact hcb_sum_B0 xs hxs)
    have hrep_bσ : z3PairMax (z3BalSum ((List.replicate n (0 : ZMod 3)).map z3Const)) ≤ Bσ :=
      hc.bal_le_bσ _ (by simp [Mlen]; omega)
        (fun R hR => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hR
          have h40 : z3PairMax (z3Const (N := 2 * n + 0) t) ≤ 40 := by
            simpa using Z3Ctx.const_le_bp (B0 := 0) (Mlen := 0) t
          exact le_trans h40 (by omega))
    have hc0_bσ : z3PairMax (z3Const (N := 2 * n + 0) 0) ≤ Bσ :=
      le_trans (Z3Ctx.const_le_bp 0) hc.bp_le_bσ
    let sRS := z3EmitEqSymm S hc sP2.out sP2.maxF (z3BalSum (blocks.map z3BalSum))
      (z3BalSum (z3BalFlatten blocks)) hb_map_bσ hb_fl_bσ (sRFl.out.lines.length - 1)
      (sP2.mono _ _ (sCFl.mono _ _ (sCCE.mono _ _ (sCCg.mono _ _ (sCBs.2.2.2.1 _ _
        (sP1.mono _ _ sRFl.last))))))
    let sRT1 := z3EmitEqTrans S hc sRS.out sRS.maxF (z3BalSum (z3BalFlatten blocks))
      (z3BalSum (blocks.map z3BalSum)) (z3BalSum (rhss.map z3Const)) hb_fl_bσ hb_map_bσ hr_bσ
      (sRS.out.lines.length - 1) (sRCg.out.lines.length - 1) sRS.last
      (sRS.mono _ _ (sP2.mono _ _ (sCFl.mono _ _ (sCCE.mono _ _ (sCCg.mono _ _ (sCBs.2.2.2.1 _ _
        (sP1.mono _ _ (sRFl.mono _ _ (sRCE.mono _ _ sRCg.last)))))))))
    let sEq1 := z3EmitEqTrans S hc sRT1.out sRT1.maxF (z3BalSum (z3BalFlatten blocks))
      (z3BalSum (rhss.map z3Const)) (z3Const 1) hb_fl_bσ hr_bσ hc1_bσ
      (sRT1.out.lines.length - 1) (sRCE.out.lines.length - 1) sRT1.last
      (sRT1.mono _ _ (sRS.mono _ _ (sP2.mono _ _ (sCFl.mono _ _ (sCCE.mono _ _ (sCCg.mono _ _
        (sCBs.2.2.2.1 _ _ (sP1.mono _ _ (sRFl.mono _ _
          (z3_hasLine_cast (by rw [hrh_sum]) sRCE.last))))))))))
    let sCS := z3EmitEqSymm S hc sEq1.out sEq1.maxF (z3BalSum (colBlocks.map z3BalSum))
      (z3BalSum (z3BalFlatten colBlocks)) hcb_map_bσ hcb_zfl_bσ (sCFl.out.lines.length - 1)
      (sEq1.mono _ _ (sRT1.mono _ _ (sRS.mono _ _ (sP2.mono _ _ sCFl.last))))
    let sCT0 := z3EmitEqTrans S hc sCS.out sCS.maxF (z3BalSum (z3BalFlatten colBlocks))
      (z3BalSum (colBlocks.map z3BalSum)) (z3BalSum ((List.replicate n (0 : ZMod 3)).map z3Const))
      hcb_zfl_bσ hcb_map_bσ hrep_bσ (sCS.out.lines.length - 1) (sCCg.out.lines.length - 1) sCS.last
      (sCS.mono _ _ (sEq1.mono _ _ (sRT1.mono _ _ (sRS.mono _ _ (sP2.mono _ _ (sCFl.mono _ _
        (sCCE.mono _ _ sCCg.last)))))))
    let sCT1 := z3EmitEqTrans S hc sCT0.out sCT0.maxF (z3BalSum (z3BalFlatten colBlocks))
      (z3BalSum ((List.replicate n (0 : ZMod 3)).map z3Const)) (z3Const 0) hcb_zfl_bσ hrep_bσ hc0_bσ
      (sCT0.out.lines.length - 1) (sCCE.out.lines.length - 1) sCT0.last
      (sCT0.mono _ _ (sCS.mono _ _ (sEq1.mono _ _ (sRT1.mono _ _ (sRS.mono _ _ (sP2.mono _ _
        (sCFl.mono _ _ (z3_hasLine_cast (by rw [hrep_sum]) sCCE.last))))))))
    let sCT2 := z3EmitEqTrans S hc sCT1.out sCT1.maxF (z3BalSum colBlocks.flatten)
      (z3BalSum (z3BalFlatten colBlocks)) (z3Const 0) hcb_fl_bσ hcb_zfl_bσ hc0_bσ
      (sP2.out.lines.length - 1) (sCT1.out.lines.length - 1)
      (sCT1.mono _ _ (sCT0.mono _ _ (sCS.mono _ _ (sEq1.mono _ _ (sRT1.mono _ _ (sRS.mono _ _ sP2.last))))))
      sCT1.last
    let sEq0 := z3EmitEqTrans S hc sCT2.out sCT2.maxF (z3BalSum (z3BalFlatten blocks))
      (z3BalSum colBlocks.flatten) (z3Const 0) hb_fl_bσ hcb_fl_bσ hc0_bσ
      (sP1.out.lines.length - 1) (sCT2.out.lines.length - 1)
      (sCT2.mono _ _ (sCT1.mono _ _ (sCT0.mono _ _ (sCS.mono _ _ (sEq1.mono _ _ (sRT1.mono _ _
        (sRS.mono _ _ (sP2.mono _ _ (sCFl.mono _ _ (sCCE.mono _ _ (sCCg.mono _ _
          (sCBs.2.2.2.1 _ _ sP1.last))))))))))))
      sCT2.last
    let sEq1S := z3EmitEqSymm S hc sEq0.out sEq0.maxF (z3BalSum (z3BalFlatten blocks))
      (z3Const 1) hb_fl_bσ hc1_bσ (sEq1.out.lines.length - 1)
      (sEq0.mono _ _ (sCT2.mono _ _ (sCT1.mono _ _ (sCT0.mono _ _ (sCS.mono _ _ sEq1.last)))))
    let sOneZero := z3EmitEqTrans S hc sEq1S.out sEq1S.maxF (z3Const 1)
      (z3BalSum (z3BalFlatten blocks)) (z3Const 0) hc1_bσ hb_fl_bσ hc0_bσ
      (sEq1S.out.lines.length - 1) (sEq0.out.lines.length - 1) sEq1S.last (sEq1S.mono _ _ sEq0.last)
    let sBot := z2StepCast (z2StepMP1 sOneZero.out S.oneNeZero Fin.elim0 (sOneZero.out.lines.length - 1)
      sOneZero.last S.oneNeZero_bd.1 S.oneNeZero_bd.2 (fun k => k.elim0) sOneZero.maxF le_rfl hc.mσ)
      le_rfl rfl
    have hne : sBot.out.steps ≠ [] := fun hnil => by
      have := sBot.lt; have hlen := sBot.out.lines_length
      rw [hnil, List.length_nil] at hlen; omega
    let π : EFProof (expanderMod3CNF n) := sBot.out.toDeriv rfl rfl hne (z3_hasLine_cast (by rfl) sBot.last)
    refine ⟨π, rfl, ?_⟩
    have hsz_lines : fregeListFormSize (efRun π.extDefs [] π.steps) ≤ sBot.out.lines.length * Bline := by
      rw [show efRun π.extDefs [] π.steps = sBot.out.lines from sBot.out.lines_eq.symm]
      exact z2_fregeListFormSize_le sBot.out.lines Bline (fun φ hφ => sBot.maxF φ hφ)
    have hout_len : sBot.out.lines.length ≤
        n * (3 * S.L + 4) + n * (S.L + 1) + (2 * n) * (15001000 * (S.L + 6)) +
        z3TreeBd (4 * (S.L + 6)) (2 * n) + z3TreeBd (6 * (S.L + 6)) (2 * n) +
        z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) (2 * n) +
        20 * (Mlen + 1) ^ 3 * (10 * (S.L + 6)) +
        n * (12 * (Mlen + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) +
          5 * z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) 2 + 20 * (S.L + 6)) +
        z3TreeBd (4 * (S.L + 6)) n + z3TreeBd (6 * (S.L + 6)) n +
        z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) n +
        20 * (Mlen + 1) ^ 3 * (10 * (S.L + 6)) + 100 * (S.L + 6) := by
      have hb0_len : b0.lines.length = 0 := rfl
      have hsC := sCols.2.1; have hsN := sNegs.2.1; have hsR := sRows.2.1
      have hs1 := sRCg.up; have hs2 := sRCE.up; have hs3 := sRFl.up; have hs4 := sP1.up
      have hs5 := sCBs.2.1; have hs6 := sCCg.up; have hs7 := sCCE.up; have hs8 := sCFl.up
      have hs9 := sP2.up; have hs10 := sRS.up; have hs11 := sRT1.up; have hs12 := sEq1.up
      have hs13 := sCS.up; have hs14 := sCT0.up; have hs15 := sCT1.up; have hs16 := sCT2.up
      have hs17 := sEq0.up; have hs18 := sEq1S.up; have hs19 := sOneZero.up; have hs20 := sBot.up
      simp only [List.length_finRange, List.length_replicate, blocks, rhss, colBlocks, List.length_map]
        at hsC hsN hsR hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9
      have hp1 : (z3BalFlatten blocks).length + 1 ≤ Mlen + 1 := by omega
      have hp2 : colBlocks.flatten.length + 1 ≤ Mlen + 1 := by omega
      have hc1 : 20 * ((z3BalFlatten blocks).length + 1) ^ 3 * (10 * (S.L + 6)) ≤
          20 * (Mlen + 1) ^ 3 * (10 * (S.L + 6)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hp1 3))
      have hc2 : 20 * (colBlocks.flatten.length + 1) ^ 3 * (10 * (S.L + 6)) ≤
          20 * (Mlen + 1) ^ 3 * (10 * (S.L + 6)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hp2 3))
      have hSL_big : 11 * S.L + 18 ≤ 100 * (S.L + 6) := by have := S.L_pos; omega
      linarith [hsC, hsN, hsR, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
        hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hc1, hc2, hSL_big, hb0_len]
    have har := z3_mod3_poly_arith S.M S.L n B0 Mlen Bσ Bline sBot.out.lines.length
      hn S.L_pos S.M_pos rfl rfl rfl rfl hout_len
    have hext : fregeListFormSize π.extDefs = 0 := rfl
    dsimp only [EFProof.symbolSize, EFDeriv.symbolSize] at *
    rw [hext, Nat.zero_add]
    exact le_trans hsz_lines (le_trans har (Nat.mul_le_mul_right _ (by dsimp only [C]; omega)))

/-- **Polynomial-Size `EF` Refutation of `expanderMod3CNF` (`expanderMod3CNF_poly_ef`):**
balanced `ZMod 3` binary summation trees over dual-rail encodings yield polynomial-size
symbol-measured `EFProof` refutations of `expanderMod3CNF n` for all `n`. -/
theorem expanderMod3CNF_poly_ef :
    ∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
      ∃ π : EFProof (expanderMod3CNF n), π.symbolSize ≤ C * (n + 2) ^ d := by
  obtain ⟨C, d, hd, h⟩ := expanderMod3CNF_poly_ef_noext
  exact ⟨C, d, hd, fun n => let ⟨π, _, hbd⟩ := h n; ⟨π, hbd⟩⟩

private theorem z2_liftSubstVar_formulaUsesVarsLt {N₁ N₂ m₁ m₂ : Nat}
    (f : Fin N₁ → Fin N₂) (hoff : 0 + m₁ ≤ m₂) (idx : Nat) :
    ∀ φ : FregeFormula (N₁ + m₁),
      formulaUsesVarsLt (N₁ + idx) φ = true →
      formulaUsesVarsLt (N₂ + idx) (substFormula (z2_liftSubstVar f 0 hoff) φ) = true
  | .var i, h => by
      simp only [formulaUsesVarsLt, decide_eq_true_eq] at h
      dsimp only [substFormula, z2_liftSubstVar]
      split_ifs with hlt <;> simp only [formulaUsesVarsLt, decide_eq_true_eq]
      · exact lt_of_lt_of_le (f ⟨i.val, hlt⟩).isLt (Nat.le_add_right N₂ idx)
      · omega
  | .falsum, _ => rfl
  | .imp α β, h => by
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at h
      simp only [substFormula, formulaUsesVarsLt, Bool.and_eq_true]
      exact ⟨z2_liftSubstVar_formulaUsesVarsLt f hoff idx α h.1,
        z2_liftSubstVar_formulaUsesVarsLt f hoff idx β h.2⟩

private theorem z2_extDefsValid_lift {N₁ N₂ m₁ m₂ : Nat}
    (f : Fin N₁ → Fin N₂) (hoff : 0 + m₁ ≤ m₂) :
    ∀ (idx : Nat) (ds : List (FregeFormula (N₁ + m₁))),
      extDefsValid N₁ m₁ idx ds = true →
      extDefsValid N₂ m₂ idx (ds.map (substFormula (z2_liftSubstVar f 0 hoff))) = true
  | _, [], _ => rfl
  | idx, d :: ds, h => by
      simp only [extDefsValid, Bool.and_eq_true] at h
      simp only [List.map_cons, extDefsValid, Bool.and_eq_true]
      exact ⟨z2_liftSubstVar_formulaUsesVarsLt f hoff idx d h.1,
        z2_extDefsValid_lift f hoff (idx + 1) ds h.2⟩

private theorem z2_liftFormula_formSize {n m : Nat} :
    ∀ φ : FregeFormula n, (liftFormula m φ).formSize = φ.formSize
  | .var _ => rfl
  | .falsum => rfl
  | .imp α β => by
      simp only [liftFormula, FregeFormula.formSize, z2_liftFormula_formSize α,
        z2_liftFormula_formSize β]

private theorem z3_subst_guard2Adj {N : Nat} (a b : FregeFormula N) :
    substFormula (z3_sigma2 a b) ((fv 0).neg.neg.imp (fv 1)) = a.neg.neg.imp b ∧
    substFormula (z3_sigma2 a b) ((fv 0).imp (fv 1)) = a.imp b := by
  simp only [substFormula, fv, z3_sigma2, FregeFormula.neg]
  exact ⟨trivial, trivial⟩

/-- **Polynomial-Size `EF` Refutation of `universalExpanderKCNF` (`universalExpanderKCNF_poly_ef`):**
case-splitting on the selector variable `z` (`univSelVar n`) and guarding the polynomial-size
`EF` refutations of `expanderMod2CNF n` and `expanderMod3CNF n` refutes `universalExpanderKCNF n`
in polynomial Cook–Reckhow `EF` symbol size. -/
theorem universalExpanderKCNF_poly_ef :
    ∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
      ∃ π : EFProof (universalExpanderKCNF n), π.symbolSize ≤ C * (n + 2) ^ d := by
  classical
  obtain ⟨S, -⟩ := z3Schemas_exists
  obtain ⟨C2, d2, hd2, hmod2⟩ := expanderMod2CNF_poly_ef
  obtain ⟨C3, d3, hd3, hmod3⟩ := expanderMod3CNF_poly_ef_noext
  let B0 := 100 * (C2 + C3 + 4608 + 100) * (S.M + 10)
  let Hbd := S.L + 10
  let d := 2 * max d2 d3 + 1
  refine ⟨B0 * (Hbd + 10) * 100 * (C2 + C3 + S.L + 10), d, by dsimp only [d]; omega, ?_⟩
  intro n
  obtain ⟨pi2, hpi2⟩ := hmod2 n
  obtain ⟨pi3, hpi3_ext, hpi3⟩ := hmod3 n
  let Z := n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ_d2 : Z ^ d2 ≤ Z ^ (max d2 d3) := Nat.pow_le_pow_right hZ1 (le_max_left _ _)
  have hZ_d3 : Z ^ d3 ≤ Z ^ (max d2 d3) := Nat.pow_le_pow_right hZ1 (le_max_right _ _)
  let M₂ := Z ^ (max d2 d3)
  have hM1 : 1 ≤ M₂ := Nat.one_le_pow _ Z hZ1
  have hZ_M2 : Z ≤ M₂ := Nat.le_self_pow (by omega : max d2 d3 ≠ 0) Z
  have hB0_big : 500000 ≤ B0 := by
    have hsm : 10 ≤ S.M + 10 := by omega
    have h47 : 4708 ≤ C2 + C3 + 4608 + 100 := by omega
    have hm : 100 * 4708 * 10 ≤ 100 * (C2 + C3 + 4608 + 100) * (S.M + 10) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 100 h47) hsm
    dsimp only [B0]; omega
  have hB0_sm : 50000 * S.M ≤ B0 := by
    have h1 : 500 ≤ C2 + C3 + 4608 + 100 := by omega
    have h2 : 100 * 500 * (S.M + 10) ≤ B0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 h1)
    omega
  have hoff₂ : 0 + pi2.extCount ≤ pi2.extCount := by omega
  let extDefs₂ := pi2.extDefs.map (substFormula (z2_liftSubstVar univMod2Var 0 hoff₂))
  have hext₂Len : extDefs₂.length = pi2.extCount := by simp [extDefs₂, pi2.extLen]
  have hext₂Val : extDefsValid (3 * n + 1) pi2.extCount 0 extDefs₂ = true :=
    z2_extDefsValid_lift univMod2Var hoff₂ 0 pi2.extDefs pi2.extValid
  let b0 : EFBuilder ((universalExpanderKCNF n).map clauseToFrege) extDefs₂ :=
    EFBuilder.empty _ extDefs₂
  let selV : FregeFormula (3 * n + 1 + pi2.extCount) :=
    .var (Fin.castAdd pi2.extCount (univSelVar n))
  let Bline := B0 * M₂
  have hc2_len : cnfSize (expanderMod2CNF n) ≤ 4608 * Z :=
    PNP.AlekhnovichRazborovExpanderPC.cnfSize_expanderMod2CNF_le n
  have hBline_ge : 3 * selV.neg.formSize + 4 * max pi2.symbolSize pi3.symbolSize + 10 ≤ Bline := by
    have h1 : pi2.symbolSize ≤ C2 * M₂ := le_trans hpi2 (Nat.mul_le_mul_left C2 hZ_d2)
    have h2 : pi3.symbolSize ≤ C3 * M₂ := le_trans hpi3 (Nat.mul_le_mul_left C3 hZ_d3)
    have hmax : max pi2.symbolSize pi3.symbolSize ≤ (C2 + C3) * M₂ :=
      max_le (le_trans h1 (Nat.mul_le_mul_right M₂ (by omega)))
        (le_trans h2 (Nat.mul_le_mul_right M₂ (by omega)))
    have h4max : 4 * max pi2.symbolSize pi3.symbolSize ≤ 4 * (C2 + C3) * M₂ :=
      le_trans (Nat.mul_le_mul_left 4 hmax) (le_of_eq (mul_assoc 4 (C2 + C3) M₂).symm)
    have hB : (4 * (C2 + C3) + 19) * M₂ ≤ Bline := by
      have hB1 : 4 * (C2 + C3) + 19 ≤ B0 := by
        have h100 : 100 * (C2 + C3 + 4608 + 100) * 10 ≤ B0 :=
          Nat.mul_le_mul_left _ (by omega : 10 ≤ S.M + 10)
        dsimp only [B0] at h100 ⊢; omega
      exact Nat.mul_le_mul_right M₂ hB1
    have hsv : selV.neg.formSize = 3 := rfl
    rw [hsv]
    have h19 : 19 ≤ 19 * M₂ := Nat.le_mul_of_pos_right 19 hM1
    calc 3 * 3 + 4 * max pi2.symbolSize pi3.symbolSize + 10
        = 19 + 4 * max pi2.symbolSize pi3.symbolSize := by ring
      _ ≤ 19 * M₂ + 4 * (C2 + C3) * M₂ := Nat.add_le_add h19 h4max
      _ = (4 * (C2 + C3) + 19) * M₂ := by ring
      _ ≤ Bline := hB
  let g2 := z2_guardEFProof univMod2Var 0 pi2 hoff₂ extDefs₂
    (fun i hi => by
      have hi' : i < pi2.extDefs.length := by rw [pi2.extLen]; exact hi
      simp [extDefs₂, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'])
    hext₂Len b0 selV Hbd Bline (by dsimp only [Hbd]; omega) (fun _ h => nomatch h)
    (by
      have hsel_le : selV.formSize ≤ selV.neg.formSize := by
        dsimp only [selV, FregeFormula.neg, FregeFormula.formSize]; decide
      have hpi2_le : pi2.symbolSize ≤ max pi2.symbolSize pi3.symbolSize := le_max_left _ _
      omega)
    fun b' hb' φ hφ => by
      let hex := List.mem_map.mp hφ
      let c := Classical.choose hex
      have hc : c ∈ expanderMod2CNF n := (Classical.choose_spec hex).1
      have hφ_eq : clauseToFrege c = φ := (Classical.choose_spec hex).2
      have hgc : guardMod2Clause c ∈ universalExpanderKCNF n :=
        List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hhyp : clauseToFrege (guardMod2Clause c) ∈ (universalExpanderKCNF n).map clauseToFrege :=
        List.mem_map.mpr ⟨_, hgc, rfl⟩
      have hc_le : c.length ≤ 4608 * Z :=
        le_trans (z2_clause_len_le_cnfSize hc) hc2_len
      let ψ := substFormula (z2_liftSubstVar univMod2Var 0 hoff₂)
        (liftFormula pi2.extCount (clauseToFrege c))
      have hψ_eq : ψ = liftFormula pi2.extCount (clauseToFrege (c.map fun l => ⟨univMod2Var l.var, l.sign⟩)) := by
        dsimp only [ψ]; rw [z2_liftSubstVar_lift, z2_liftSubstVar_clauseToFrege]
      have hψ_sz : ψ.formSize ≤ 8 * (4608 * Z + 1) := by
        rw [hψ_eq, z2_liftFormula_formSize]
        have h := z2_clauseToFrege_formSize_le (c.map fun l => ⟨univMod2Var l.var, l.sign⟩)
        rw [List.length_map] at h; omega
      have hhyp_eq : liftFormula pi2.extCount (clauseToFrege (guardMod2Clause c)) = selV.neg.neg.imp ψ := by
        rw [hψ_eq]; simp [guardMod2Clause, clauseToFrege, litToFrege, FregeFormula.neg, liftFormula, selV]
      have hψ_M2 : ψ.formSize ≤ 40000 * M₂ := by
        have h1 : 8 * (4608 * Z + 1) ≤ 36872 * Z := by
          have h46 : 4608 * Z + 1 ≤ 4609 * Z := by
            have h1Z : 1 ≤ Z := hZ1
            calc 4608 * Z + 1 ≤ 4608 * Z + Z := Nat.add_le_add_left h1Z _
              _ = 4609 * Z := by ring
          exact le_trans (Nat.mul_le_mul_left 8 h46) (le_of_eq (by ring))
        exact le_trans hψ_sz (le_trans h1 (le_trans (Nat.mul_le_mul_left 36872 hZ_M2)
          (Nat.mul_le_mul_right M₂ (by decide : 36872 ≤ 40000))))
      have hhyp_sz : (liftFormula pi2.extCount (clauseToFrege (guardMod2Clause c))).formSize ≤ Bline := by
        rw [hhyp_eq]; dsimp only [FregeFormula.neg, FregeFormula.formSize, selV]
        have h50 : 50000 * M₂ ≤ Bline := Nat.mul_le_mul_right M₂ (by omega)
        omega
      let s1 := z2StepHyp b' hb' (clauseToFrege (guardMod2Clause c)) hhyp hhyp_sz
      have hmax_sub : max selV.formSize ψ.formSize ≤ 40000 * M₂ := by
        have : selV.formSize = 1 := rfl
        exact max_le (by omega) hψ_M2
      have hBσ_m : S.M * (1 + 40000 * M₂) ≤ Bline := by
        have h1M : 1 + 40000 * M₂ ≤ 50000 * M₂ := by omega
        calc S.M * (1 + 40000 * M₂) ≤ S.M * (50000 * M₂) := Nat.mul_le_mul_left S.M h1M
          _ = (50000 * S.M) * M₂ := by ring
          _ ≤ B0 * M₂ := Nat.mul_le_mul_right M₂ hB0_sm
      let s2 := z2StepMP1 s1.out S.guard2Adj (z3_sigma2 selV ψ) (s1.out.lines.length - 1)
        (by rw [(z3_subst_guard2Adj selV ψ).1, ← hhyp_eq]; exact s1.last)
        S.guard2Adj_bd.1 S.guard2Adj_bd.2 (z3_sigma2_bd (A := (selV, ψ)) hmax_sub) s1.maxF le_rfl hBσ_m
      let s2c : Z2StepOut s1.out (S.L + 1) Bline
          (selV.imp (substFormula (z2_liftSubstVar univMod2Var 0 hoff₂) (liftFormula pi2.extCount φ))) :=
        z2StepCast s2 le_rfl (by
          have he := (z3_subst_guard2Adj selV ψ).2
          rw [← hφ_eq]
          exact he)
      exact {
        out := s2c.out, lt := Nat.lt_trans s1.lt s2c.lt
        up := by have := s1.up; have := s2c.up; dsimp only [Hbd]; omega
        maxF := s2c.maxF, mono := fun u χ hu => s2c.mono u χ (s1.mono u χ hu), last := s2c.last }
  let off₃ := pi2.extCount
  have hoff₃ : off₃ + pi3.extCount ≤ pi2.extCount := by rw [hpi3_ext]; exact le_of_eq (Nat.add_zero _)
  let g3 := z2_guardEFProof univMod3Var off₃ pi3 hoff₃ extDefs₂
    (fun i hi => by rw [hpi3_ext] at hi; exact absurd hi (Nat.not_lt_zero i))
    hext₂Len g2.1.1 selV.neg 3 Bline le_rfl g2.2.2.1 (by omega)
    fun b' hb' φ hφ => by
      let hex := List.mem_map.mp hφ
      let d0 := Classical.choose hex
      have hd : d0 ∈ expanderMod3CNF n := (Classical.choose_spec hex).1
      have hφ_eq : clauseToFrege d0 = φ := (Classical.choose_spec hex).2
      have hgd : guardMod3Clause d0 ∈ universalExpanderKCNF n :=
        List.mem_append_right _ (List.mem_map.mpr ⟨d0, hd, rfl⟩)
      have hhyp : clauseToFrege (guardMod3Clause d0) ∈ (universalExpanderKCNF n).map clauseToFrege :=
        List.mem_map.mpr ⟨_, hgd, rfl⟩
      have hd_len : d0.length ≤ 16 := by
        by_cases hn8 : 8 ≤ n
        · exact (expanderMod3CNF_props n).2.1 hn8 d0 hd
        · by_cases hn0 : n = 0
          · subst hn0; simp only [expanderMod3CNF, ↓reduceIte, List.mem_singleton] at hd
            rw [hd]; simp
          · have hdef : expanderMod3CNF n =
                mod3LinearSystemCNF (explicitExpanderMat n) (expanderMod3RHS n) := by
              simp [expanderMod3CNF, hn0]
            rw [hdef] at hd
            have := (mod3LinearSystemCNF_props (explicitExpanderMat n) (expanderMod3RHS n) (D := 8)
              (fun i => le_trans (List.length_filter_le _ _) (by simp; omega))).2.1 d0 hd
            omega
      have hψ_eq : substFormula (z2_liftSubstVar univMod3Var off₃ hoff₃)
          (liftFormula pi3.extCount (clauseToFrege d0)) =
          liftFormula pi2.extCount (clauseToFrege (d0.map fun l => ⟨univMod3Var l.var, l.sign⟩)) := by
        rw [z2_liftSubstVar_lift, z2_liftSubstVar_clauseToFrege]
      have hhyp_eq : liftFormula pi2.extCount (clauseToFrege (guardMod3Clause d0)) =
          selV.neg.imp (substFormula (z2_liftSubstVar univMod3Var off₃ hoff₃)
            (liftFormula pi3.extCount (clauseToFrege d0))) := by
        rw [hψ_eq]; simp [guardMod3Clause, clauseToFrege, litToFrege, FregeFormula.neg, liftFormula, selV]
      have hhyp_sz : (liftFormula pi2.extCount (clauseToFrege (guardMod3Clause d0))).formSize ≤ Bline := by
        rw [hhyp_eq]
        dsimp only [selV, FregeFormula.neg, FregeFormula.formSize]
        rw [z2_liftSubstVar_formSize, z2_liftFormula_formSize]
        have h := z2_clauseToFrege_formSize_le d0
        have h500 : 500000 * M₂ ≤ Bline := Nat.mul_le_mul_right M₂ hB0_big
        omega
      let s1 := z2StepCast (z2StepHyp b' hb' (clauseToFrege (guardMod3Clause d0)) hhyp hhyp_sz)
        (by decide : 1 ≤ 3) (hhyp_eq.trans (by rw [hφ_eq]))
      exact {
        out := s1.out, lt := s1.lt, up := by have := s1.up; omega
        maxF := s1.maxF, mono := s1.mono, last := s1.last }
  have hsel_Bline : S.M * (1 + selV.formSize) ≤ Bline := by
    have hsv : 1 + selV.formSize = 2 := rfl
    rw [hsv]
    calc S.M * 2 ≤ 50000 * S.M := by omega
      _ ≤ B0 := hB0_sm
      _ ≤ B0 * M₂ := Nat.le_mul_of_pos_right B0 hM1
  let sGE := z2StepMP2 g3.1.1 S.guardElim (fun _ => selV) g2.1.2 g3.1.2
    (g3.2.2.2.1 _ _ g2.2.2.2.2) g3.2.2.2.2 S.guardElim_bd.1 S.guardElim_bd.2
    (fun _ => le_rfl) g3.2.2.1 le_rfl hsel_Bline
  have hne : sGE.out.steps ≠ [] := fun hnil => by
    have := sGE.lt; have hlen := sGE.out.lines_length; rw [hnil, List.length_nil] at hlen; omega
  let π : EFProof (universalExpanderKCNF n) := sGE.out.toDeriv hext₂Len hext₂Val hne
    (z3_hasLine_cast (by simp [substFormula, liftFormula]) sGE.last)
  refine ⟨π, ?_⟩
  have hsteps₂ : pi2.steps.length ≤ pi2.symbolSize := by
    have hlen : pi2.steps.length = (efRun pi2.extDefs [] pi2.steps).length := by
      rw [efRun_length, List.length_nil, Nat.zero_add]
    have hl := z2_length_le_fregeListFormSize (efRun pi2.extDefs [] pi2.steps)
    rw [EFProof.symbolSize, EFDeriv.symbolSize]
    exact le_trans (le_of_eq hlen) (le_trans hl (Nat.le_add_left _ _))
  have hsteps₃ : pi3.steps.length ≤ pi3.symbolSize := by
    have hlen : pi3.steps.length = (efRun pi3.extDefs [] pi3.steps).length := by
      rw [efRun_length, List.length_nil, Nat.zero_add]
    have hl := z2_length_le_fregeListFormSize (efRun pi3.extDefs [] pi3.steps)
    rw [EFProof.symbolSize, EFDeriv.symbolSize]
    exact le_trans (le_of_eq hlen) (le_trans hl (Nat.le_add_left _ _))
  have hout_len : sGE.out.lines.length ≤ pi2.symbolSize * Hbd + pi3.symbolSize * 3 + (S.L + 2) := by
    have hb0_len : b0.lines.length = 0 := rfl
    have h1 := g2.2.1; have h2 := g3.2.1; have h3 := sGE.up
    have h1m : pi2.steps.length * Hbd ≤ pi2.symbolSize * Hbd := Nat.mul_le_mul_right Hbd hsteps₂
    have h3m : pi3.steps.length * 3 ≤ pi3.symbolSize * 3 := by omega
    omega
  have hsz_ext : fregeListFormSize π.extDefs ≤ pi2.symbolSize := by
    have hfl : ∀ {K₁ K₂ : Nat} (g : FregeFormula K₁ → FregeFormula K₂)
        (_hg : ∀ φ, (g φ).formSize = φ.formSize) (l : List (FregeFormula K₁)) (init : Nat),
        (l.map g).foldl (fun a z => a + z.formSize) init = l.foldl (fun a z => a + z.formSize) init := by
      intro K₁ K₂ g hg l; induction l with
      | nil => intro init; rfl
      | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, hg, ih]
    dsimp only [π, EFBuilder.toDeriv]
    rw [show fregeListFormSize extDefs₂ = fregeListFormSize pi2.extDefs from
      hfl _ (z2_liftSubstVar_formSize univMod2Var 0 hoff₂) pi2.extDefs 0]
    dsimp only [EFProof.symbolSize, EFDeriv.symbolSize]; omega
  have hsz_lines : fregeListFormSize (efRun π.extDefs [] π.steps) ≤ sGE.out.lines.length * Bline := by
    rw [show efRun π.extDefs [] π.steps = sGE.out.lines from sGE.out.lines_eq.symm]
    exact z2_fregeListFormSize_le sGE.out.lines Bline (fun φ hφ => sGE.maxF φ hφ)
  have h1 : pi2.symbolSize ≤ C2 * M₂ := le_trans hpi2 (Nat.mul_le_mul_left C2 hZ_d2)
  have h2 : pi3.symbolSize ≤ C3 * M₂ := le_trans hpi3 (Nat.mul_le_mul_left C3 hZ_d3)
  have hM1 : 1 ≤ M₂ := Nat.one_le_pow _ Z hZ1
  have hpow_d : M₂ * M₂ ≤ Z ^ d := by
    have hle : max d2 d3 + max d2 d3 ≤ d := by dsimp only [d]; omega
    calc M₂ * M₂ = Z ^ (max d2 d3 + max d2 d3) := by rw [← Nat.pow_add]
      _ ≤ Z ^ d := Nat.pow_le_pow_right hZ1 hle
  have hout_M2 : sGE.out.lines.length ≤ (C2 * Hbd + C3 * 3 + (S.L + 2)) * M₂ := by
    have hSL_M : S.L + 2 ≤ (S.L + 2) * M₂ := Nat.le_mul_of_pos_right _ hM1
    calc sGE.out.lines.length
        ≤ pi2.symbolSize * Hbd + pi3.symbolSize * 3 + (S.L + 2) := hout_len
      _ ≤ (C2 * M₂) * Hbd + (C3 * M₂) * 3 + (S.L + 2) * M₂ :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right Hbd h1) (Nat.mul_le_mul_right 3 h2)) hSL_M
      _ = (C2 * Hbd + C3 * 3 + (S.L + 2)) * M₂ := by ring
  have hB0_c2 : C2 ≤ B0 := by dsimp only [B0]; nlinarith [S.M_pos]
  have hsub1 : C2 * Hbd + C3 * 3 + (S.L + 2) ≤ (Hbd + 10) * (C2 + C3 + S.L + 10) := by nlinarith
  have hB0_pos : 1 ≤ B0 := by omega
  have hcoef : C2 + (C2 * Hbd + C3 * 3 + (S.L + 2)) * B0 ≤
      B0 * (Hbd + 10) * 100 * (C2 + C3 + S.L + 10) := by
    have h100 : 2 * B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) ≤
        B0 * (Hbd + 10) * 100 * (C2 + C3 + S.L + 10) := by
      rw [show B0 * (Hbd + 10) * 100 * (C2 + C3 + S.L + 10) =
        100 * B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B0 (by decide : 2 ≤ 100))
    have hmul : (C2 * Hbd + C3 * 3 + (S.L + 2)) * B0 ≤
        B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) :=
      Nat.mul_le_mul_right B0 hsub1 |>.trans (le_of_eq (mul_comm _ _))
    have hC2' : C2 ≤ B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) := by
      have hpos : 1 ≤ (Hbd + 10) * (C2 + C3 + S.L + 10) := Nat.mul_pos (by omega) (by omega)
      calc C2 ≤ B0 := hB0_c2
        _ = B0 * 1 := (Nat.mul_one _).symm
        _ ≤ B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) := Nat.mul_le_mul_left B0 hpos
    calc C2 + (C2 * Hbd + C3 * 3 + (S.L + 2)) * B0
        ≤ B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) + B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) :=
          Nat.add_le_add hC2' hmul
      _ = 2 * B0 * ((Hbd + 10) * (C2 + C3 + S.L + 10)) := by ring
      _ ≤ B0 * (Hbd + 10) * 100 * (C2 + C3 + S.L + 10) := h100
  dsimp only [EFProof.symbolSize, EFDeriv.symbolSize]
  calc fregeListFormSize π.extDefs + fregeListFormSize (efRun π.extDefs [] π.steps)
      ≤ C2 * M₂ + (C2 * Hbd + C3 * 3 + (S.L + 2)) * M₂ * (B0 * M₂) :=
        Nat.add_le_add (le_trans hsz_ext h1)
          (le_trans hsz_lines (Nat.mul_le_mul_right Bline hout_M2))
    _ ≤ C2 * (M₂ * M₂) + (C2 * Hbd + C3 * 3 + (S.L + 2)) * B0 * (M₂ * M₂) := by
        have hCM : C2 * M₂ ≤ C2 * (M₂ * M₂) := Nat.mul_le_mul_left C2 (Nat.le_mul_of_pos_right M₂ hM1)
        exact Nat.add_le_add hCM (le_of_eq (by ring))
    _ = (C2 + (C2 * Hbd + C3 * 3 + (S.L + 2)) * B0) * (M₂ * M₂) := by ring
    _ ≤ (B0 * (Hbd + 10) * 100 * (C2 + C3 + S.L + 10)) * (M₂ * M₂) :=
        Nat.mul_le_mul_right (M₂ * M₂) hcoef
    _ ≤ (B0 * (Hbd + 10) * 100 * (C2 + C3 + S.L + 10)) * (n + 2) ^ d :=
        Nat.mul_le_mul_left _ hpow_d

/-- **Polynomial-Size `ExtPC_R` Refutation of `universalExpanderKCNF` (`universalExpanderKCNF_poly_extPC`):**
for **every** nontrivial commutative ring `R`, compiling `universalExpanderKCNF_poly_ef` through
`ef_p_simulates_in_extPC R` yields polynomial-size `ExtPCProof R (universalExpanderKCNF n)`
refutations. -/
theorem universalExpanderKCNF_poly_extPC (R : Type) [CommRing R] [Nontrivial R] :
    ∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
      ∃ π : ExtPCProof R (universalExpanderKCNF n), π.size ≤ C * (n + 2) ^ d := by
  obtain ⟨C0, d0, hd0, hef⟩ := universalExpanderKCNF_poly_ef
  obtain ⟨c, k, hsim⟩ := ef_p_simulates_in_extPC R
  let K := max 1 k
  let A := C0 + 245500 + 5
  refine ⟨c * A ^ K, d0 * K, Nat.mul_pos hd0 (by dsimp only [K]; omega), fun n => ?_⟩
  obtain ⟨πef, hπef⟩ := hef n
  obtain ⟨πpc, hπpc⟩ := hsim (cnf := universalExpanderKCNF n) πef
  refine ⟨πpc, ?_⟩
  have h1_pow : n + 2 ≤ (n + 2) ^ d0 := Nat.le_self_pow (by omega) (n + 2)
  have hcs := le_trans (PNP.AlekhnovichRazborovExpanderPC.cnfSize_universalExpanderKCNF_le n)
    (Nat.mul_le_mul_left 245500 h1_pow)
  have h3n : 3 * n + 1 ≤ 4 * (n + 2) ^ d0 := by omega
  have h2 : 2 ≤ (n + 2) ^ d0 := le_trans (by omega) h1_pow
  have hZ : πef.symbolSize + cnfSize (universalExpanderKCNF n) + (3 * n + 1) + 2 ≤
      A * (n + 2) ^ d0 := by
    rw [show A * (n + 2) ^ d0 = C0 * (n + 2) ^ d0 + 245500 * (n + 2) ^ d0 +
        4 * (n + 2) ^ d0 + (n + 2) ^ d0 by dsimp only [A]; ring]
    omega
  have hZ1 : 1 ≤ πef.symbolSize + cnfSize (universalExpanderKCNF n) + (3 * n + 1) + 2 := by omega
  have hZk : (πef.symbolSize + cnfSize (universalExpanderKCNF n) + (3 * n + 1) + 2) ^ k ≤
      (πef.symbolSize + cnfSize (universalExpanderKCNF n) + (3 * n + 1) + 2) ^ K :=
    Nat.pow_le_pow_right hZ1 (le_max_right 1 k)
  calc πpc.size
      ≤ c * (πef.symbolSize + cnfSize (universalExpanderKCNF n) + (3 * n + 1) + 2) ^ k := hπpc
    _ ≤ c * (πef.symbolSize + cnfSize (universalExpanderKCNF n) + (3 * n + 1) + 2) ^ K :=
        Nat.mul_le_mul_left c hZk
    _ ≤ c * (A * (n + 2) ^ d0) ^ K := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ K)
    _ = (c * A ^ K) * (n + 2) ^ (d0 * K) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

private theorem not_pSimulates_of_exp_div_const {S T : CNFProofSystem} {N_fn : Nat → Nat}
    {f : (n : Nat) → CNF (N_fn n)} (C_lb n0 : Nat) (hC : 1 ≤ C_lb)
    (hT : ∃ C K : Nat, ∀ n : Nat, ∃ π : T.Proof (f n), T.size π ≤ C * (n + 2) ^ K)
    (hS : ∀ n : Nat, n0 ≤ n → ∀ π : S.Proof (f n), 2 ^ (n / C_lb) ≤ S.size π)
    (hsize : ∃ C_s d_s : Nat, ∀ n : Nat, cnfSize (f n) + N_fn n + 2 ≤ C_s * (n + 2) ^ d_s) :
    ¬ PSimulates S T := by
  intro ⟨c, k, hsim⟩
  obtain ⟨C, K, hpoly⟩ := hT
  obtain ⟨Cs, ds, hsf⟩ := hsize
  let A := C + Cs + 1
  let P := max K ds
  obtain ⟨m, _, hm⟩ :=
    PNP.BussFregePHP.exp_dominates_poly (k * P) (c * A ^ k * (C_lb * (n0 + 1)) ^ (k * P))
  let n := C_lb * (m + n0)
  have hn0 : n0 ≤ n := le_trans (by omega) (Nat.le_mul_of_pos_left _ hC)
  obtain ⟨πT, hπT⟩ := hpoly n
  obtain ⟨πS, hπS⟩ := hsim (cnf := f n) πT
  have h1 : (n + 2) ^ K ≤ (n + 2) ^ P := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 2) ^ ds ≤ (n + 2) ^ P := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hZ : T.size πT + cnfSize (f n) + N_fn n + 2 ≤ A * (n + 2) ^ P := by
    have := hsf n
    have : C * (n + 2) ^ P + Cs * (n + 2) ^ P ≤ A * (n + 2) ^ P := by
      dsimp only [A]; ring_nf; omega
    nlinarith
  have hS_ub : S.size πS ≤ c * A ^ k * (n + 2) ^ (k * P) := by
    calc S.size πS
        ≤ c * (T.size πT + cnfSize (f n) + N_fn n + 2) ^ k := hπS
      _ ≤ c * (A * (n + 2) ^ P) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
      _ = c * A ^ k * (n + 2) ^ (k * P) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm P k]; ring
  have hn_le : n + 2 ≤ C_lb * (n0 + 1) * (m + 2) := by
    have hmul_le : m + n0 + 2 ≤ (n0 + 1) * (m + 2) := by nlinarith
    have hclb : C_lb * (m + n0) + 2 ≤ C_lb * (m + n0 + 2) := by
      have h2le : 2 ≤ C_lb * 2 := by omega
      calc C_lb * (m + n0) + 2 ≤ C_lb * (m + n0) + C_lb * 2 := by omega
        _ = C_lb * (m + n0 + 2) := (Nat.mul_add _ _ _).symm
    exact le_trans hclb (le_trans (Nat.mul_le_mul_left C_lb hmul_le) (le_of_eq (mul_assoc _ _ _).symm))
  have hS_lb := hS n hn0 πS
  have hdiv : m ≤ n / C_lb := by
    dsimp only [n]; rw [Nat.mul_div_right _ hC]; omega
  have hpow : 2 ^ m ≤ 2 ^ (n / C_lb) := Nat.pow_le_pow_right (by decide) hdiv
  have hcontr : S.size πS < 2 ^ m := by
    calc S.size πS
        ≤ c * A ^ k * (n + 2) ^ (k * P) := hS_ub
      _ ≤ c * A ^ k * (C_lb * (n0 + 1) * (m + 2)) ^ (k * P) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le _)
      _ = c * A ^ k * (C_lb * (n0 + 1)) ^ (k * P) * (m + 2) ^ (k * P) := by rw [Nat.mul_pow]; ring
      _ < 2 ^ m := hm
  exact absurd (le_trans hpow hS_lb) (not_le_of_gt hcontr)

/-- **All-Field Strict `p`-Dominance `PC_F ⊊_p ExtPC_F`, `PCR_F ⊊_p ExtPC_F`, `AlgNS_F ⊊_p ExtPC_F`
(`pc_strictly_p_dominated_by_extPC_all_fields`):**
over **every** `[Field F]`, `ExtPC_F` strictly `p`-dominates `PC_F`, `PCR_F`, `AlgNS_F`, and
`DAGRes`, establishing unconditional exponential separation across all field characteristics. -/
theorem pc_strictly_p_dominated_by_extPC_all_fields (F : Type) [Field F] :
    (PSimulates (extPCCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
      ¬ PSimulates (PNP.AlgebraicProofCore.pcCNFSystem F) (extPCCNFSystem F)) ∧
    (PSimulates (extPCCNFSystem F) (PNP.AlgebraicProofCore.pcrCNFSystem F) ∧
      ¬ PSimulates (PNP.AlgebraicProofCore.pcrCNFSystem F) (extPCCNFSystem F)) ∧
    (¬ PSimulates (PNP.AlgebraicProofCore.algNSCNFSystem F) (extPCCNFSystem F)) ∧
    (¬ PSimulates PNP.BoundedDepthFregeAndInterpolation.dagResSystem (extPCCNFSystem F)) ∧
    (PSimulates (extPCCNFSystem F) PNP.BussFregePHP.pkFregeSystem) := by
  have hext_poly : ∃ C K, ∀ n, ∃ π : (extPCCNFSystem F).Proof (universalExpanderKCNF n),
      (extPCCNFSystem F).size π ≤ C * (n + 2) ^ K := by
    obtain ⟨C, d, _, h⟩ := universalExpanderKCNF_poly_extPC F; exact ⟨C, d, h⟩
  have husz : ∃ Cs ds, ∀ n, cnfSize (universalExpanderKCNF n) + (3 * n + 1) + 2 ≤ Cs * (n + 2) ^ ds :=
    ⟨245510, 1, fun n => by
      have := PNP.AlekhnovichRazborovExpanderPC.cnfSize_universalExpanderKCNF_le n
      simp only [Nat.pow_one]; omega⟩
  obtain ⟨⟨C0, hC0, hall⟩, hfields⟩ := PNP.ExpanderCNFProofComplexityAtlas.universalExpanderKCNF_all_systems_exp_lb
  obtain ⟨CF, hCF, hF⟩ := hfields F
  refine ⟨⟨(pc_p_simulates_in_extPC F).1, ?_⟩, ⟨pcr_p_simulates_in_extPC F, ?_⟩, ?_, ?_, ?_⟩
  · exact not_pSimulates_of_exp_div_const CF CF hCF hext_poly (fun n hn π => (hF n hn).1 π) husz
  · exact not_pSimulates_of_exp_div_const C0 C0 hC0 hext_poly (fun n hn π => ((hall n hn).2.2.2.2.2.2.2 F π).2) husz
  · exact not_pSimulates_of_exp_div_const CF CF hCF hext_poly (fun n hn π => (hF n hn).2 π) husz
  · exact not_pSimulates_of_exp_div_const C0 C0 hC0 hext_poly (fun n hn π => ((hall n hn).2.2.2.2.1 π).2) husz
  · exact pSimulates_trans (ef_p_simulates_in_extPC F) PNP.PKFregeToFregeCompiler.ef_p_simulates_pkFrege

end Mod3AndUniversalExpander

end PNP.ExtendedPolynomialCalculus
