/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH22GSimulatesQRATRulesCore

/-!
# `FullGProof` Simulations of `QRATU` and Direct `∀-red` (`CH '22` Theorem 2)

This module extends `PNP.CH22GSimulatesQRATRulesCore` with explicit, polynomially bounded
`FullGProof` derivations for Chew–Heule (`SAT 2022` §4 & Appendix A.2) universal rules:

1. **Universal `QRAT` (`QRATU`, `Lemmas 21–22`, `Theorem 2`, `Section 1`):**
   - Defines `qratUnivCond` (`¬⋀_{D ∈ negClauses F l} O_D`), `qratUnivLitForm` (`l ∧ ¬kCond`),
     and `qratUnivSubst` (`substWitnessOfLit l (l ∧ ¬kCond)`).
   - Proves `fullG_lemma22` (`[F[W/l.var]] ⊢ [F]`), `fullG_lemma21` (`[F[W/l.var]] ⊢ [reduceLit C l]`),
     `fullG_theorem2_qratu` (`Π F ⊢ Π (F ++ [reduceLit C l])`), and `fullG_theorem2_qratu_replace`
     (`Π F ⊢ Π (F.erase C ++ [reduceLit C l])`).
2. **Direct Universal Reduction (`∀-red` / `UR`, `Section 2`):**
   - Proves `wrapPrefix_push_conj_unused` (pushing `B` into `wrapPrefix P₂ (A ∧ B)` whenever no
     existential variable of `P₂` appears free in `B`, while universal variables of `P₂` may
     appear freely in `B`).
   - Proves `fullG_theorem2_univRed` (`Π F ⊢ Π (F ++ [reduceLit C l])` from `univRedOk P C l = true`)
     with a cubic DAG size bound.
-/

set_option autoImplicit false

namespace PNP.CH22QRAT

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QuantifiedFregeG

/-! ## Section 1: Universal `QRAT` Witness (`Lemmas 21–22`) and `Theorem 2` (`QRATU`) -/

/-- Universal falsification condition `¬⋀_{D ∈ negClauses F l} O_D` for `QRATU`. -/
abbrev qratUnivCond (P : Prefix) (F : List QClause) (l : QLit) : QForm :=
  .neg (qratExistCond P F l)

/-- Universal literal witness `l ∧ ¬⋀_{D ∈ negClauses F l} O_D` for `QRATU`. -/
abbrev qratUnivLitForm (P : Prefix) (F : List QClause) (l : QLit) : QForm :=
  .and (qlitToQForm l) (qratUnivCond P F l)

/-- Universal repair substitution `W` for `l.var` in `QRATU`. -/
abbrev qratUnivSubst (P : Prefix) (F : List QClause) (l : QLit) : QForm :=
  substWitnessOfLit l (qratUnivLitForm P F l)

/-- `qratUnivCond P F l` is quantifier-free (`IsQFree`). -/
theorem isQFree_qratUnivCond (P : Prefix) (F : List QClause) (l : QLit) :
    IsQFree (qratUnivCond P F l) = true :=
  isQFree_qratExistCond P F l

/-- `qratUnivLitForm P F l` is quantifier-free (`IsQFree`). -/
theorem isQFree_qratUnivLitForm (P : Prefix) (F : List QClause) (l : QLit) :
    IsQFree (qratUnivLitForm P F l) = true := by
  have h1 := isQFree_qlitToQForm l
  have h2 := isQFree_qratUnivCond P F l
  simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `qratUnivSubst P F l` is quantifier-free (`IsQFree`). -/
theorem isQFree_qratUnivSubst (P : Prefix) (F : List QClause) (l : QLit) :
    IsQFree (qratUnivSubst P F l) = true :=
  isQFree_substWitnessOfLit l (isQFree_qratUnivLitForm P F l)

/-- `qratUnivLitForm P F l` has size `≤ 3 * qSize (matrixToQForm F) + 5`. -/
theorem qSize_qratUnivLitForm_le (P : Prefix) (F : List QClause) (l : QLit) :
    qSize (qratUnivLitForm P F l) ≤ 3 * qSize (matrixToQForm F) + 5 := by
  have h1 := qSize_qlitToQForm_le l
  have h2 := qSize_qratExistCond_le P F l
  simp only [qSize]
  omega

/-- `qratUnivSubst P F l` has size `≤ 3 * qSize (matrixToQForm F) + 6`. -/
theorem qSize_qratUnivSubst_le (P : Prefix) (F : List QClause) (l : QLit) :
    qSize (qratUnivSubst P F l) ≤ 3 * qSize (matrixToQForm F) + 6 := by
  have h1 := qSize_substWitnessOfLit_le l (qratUnivLitForm P F l)
  have h2 := qSize_qratUnivLitForm_le P F l
  dsimp only [qratUnivSubst]
  omega

/-- Every variable `v ≠ l.var` with `¬ levelOf P v < levelOf P l.var` is absent from
`qratUnivSubst P F l`. -/
theorem usesVarQ_qratUnivSubst_false {P : Prefix} {F : List QClause} {l : QLit} {v : Nat}
    (hne : v ≠ l.var) (hlev : ∀ w, levelOf P w < levelOf P l.var → v ≠ w) :
    usesVarQ v (qratUnivSubst P F l) = false := by
  dsimp only [qratUnivSubst, qratUnivLitForm, qratUnivCond]
  rw [usesVarQ_substWitnessOfLit, usesVarQ, usesVarQ]
  have hlit : usesVarQ v (qlitToQForm l) = false := by
    rw [usesVarQ_qlitToQForm]; exact decide_eq_false (Ne.symm hne)
  have hcond : usesVarQ v (qratExistCond P F l) = false := by
    refine usesVarQ_qConj_false fun φ hφ => ?_
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp hφ
    rw [outerClauseQForm, usesVarQ_qclauseToQForm, List.any_eq_false]
    intro k hk
    simpa only [decide_eq_true_eq] using fun hkv =>
      hlev k.var (levelOf_lt_of_mem_outerPart hk) hkv.symm
  simp [hlit, hcond]

/-- If `qlitNeg l ∉ C`, substituting for `l.var` leaves `reduceLit C l` unchanged. -/
theorem substOneFVar_reduceLit_clause {C : QClause} {l : QLit} (W : QForm)
    (hnl : qlitNeg l ∉ C) :
    substOneFVar l.var W (qclauseToQForm (reduceLit C l)) = qclauseToQForm (reduceLit C l) := by
  refine substOneFVar_eq_self_of_not_usesVarQ _ ?_
  rw [usesVarQ_qclauseToQForm, List.any_eq_false]
  intro k hk hkv
  obtain ⟨hkC, hne⟩ := mem_reduceLit.mp hk
  have hkv' : k.var = l.var := of_decide_eq_true hkv
  rcases eq_or_eq_qlitNeg_of_var_eq hkv' with rfl | rfl
  · exact hne rfl
  · exact hnl hkC

private theorem eq_matrix_conj_local (F : List QClause) :
    [qConj (F.map qclauseToQForm)] = [matrixToQForm F] := rfl

private theorem eq_wrap_cons_local (q : Quant) (v : Nat) (rest : Prefix) (φ : QForm) :
    [bindQuant q v (wrapPrefix rest φ)] = [wrapPrefix ((q, v) :: rest) φ] := rfl

private theorem eq_bind_exist_local (v : Nat) (φ : QForm) :
    [.ex (closeOne 0 v φ)] = [bindQuant .exist v φ] := rfl

private theorem eq_bind_univ_local (v : Nat) (φ : QForm) :
    [.all (closeOne 0 v φ)] = [bindQuant .univ v φ] := rfl

private theorem isQFree_fvar_local (v : Nat) : IsQFree (.fvar v) = true := rfl

private theorem eq_wrap_nil_pair_local (A B : QForm) :
    [A, B] = [wrapPrefix [] A, wrapPrefix [] B] := rfl

private theorem eq_wrap_nil_single_local (A : QForm) :
    [A] = [wrapPrefix [] A] := rfl

private theorem eq_wrap_cons_pair_local (q : Quant) (v : Nat) (rest : Prefix) (A B : QForm) :
    [bindQuant q v (wrapPrefix rest A), bindQuant q v (wrapPrefix rest B)] =
      [wrapPrefix ((q, v) :: rest) A, wrapPrefix ((q, v) :: rest) B] := rfl

private theorem eq_bind_all_pair_local (u : Nat) (A B : QForm) :
    [.all (closeOne 0 u A), B] = [bindQuant .univ u A, B] := rfl

private theorem eq_bind_ex_pair_local (x : Nat) (A B : QForm) :
    [.ex (closeOne 0 x A), B] = [bindQuant .exist x A, B] := rfl

private def lemma22NegSub (P : Prefix) (F : List QClause) (l : QLit) :
    FullGProof [.neg (qratUnivLitForm P F l)] [qratExistCond P F l, qlitToQForm (qlitNeg l)] :=
  let kCond := qratExistCond P F l
  have hkCond : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let nlQ := qlitToQForm (qlitNeg l)
  have hnlQ : lcQ 0 nlQ = true := lcQ_qlitToQForm (qlitNeg l)
  let lQ := qlitToQForm l
  let d_l : FullGProof [] [lQ, kCond, nlQ] :=
    fullGExchangeR (Δ₁ := []) (Δ₂ := [nlQ]) kCond lQ
      (fullGWeakenR kCond hkCond (fullG_lit_neg_taut l))
  let d_nk : FullGProof [] [.neg kCond, kCond, nlQ] :=
    fullGExchangeR (Δ₁ := [.neg kCond]) (Δ₂ := []) nlQ kCond
      (fullGExchangeR (Δ₁ := []) (Δ₂ := [kCond]) nlQ (.neg kCond)
        (fullGWeakenR nlQ hnlQ (fullGNegR kCond (fullGAx kCond hkCond))))
  fullGNegL (qratUnivLitForm P F l) (fullGAndR lQ (.neg kCond) d_l d_nk)

private theorem lemma22NegSub_size (P : Prefix) (F : List QClause) (l : QLit) :
    gDagSize (lemma22NegSub P F l) ≤ 25 * qSize (qratExistCond P F l) + 150 := by
  have htaut := fullG_lit_neg_taut_size l
  have hl0 := qSize_qlitToQForm_le l
  have hnl0 := qSize_qlitToQForm_le (qlitNeg l)
  dsimp only [lemma22NegSub]
  rw [fullGNegL_size, fullGAndR_size,
    fullGExchangeR_size, fullGWeakenR_size,
    fullGExchangeR_size, fullGExchangeR_size, fullGWeakenR_size, fullGNegR_size, fullGAx_size]
  simp only [List.nil_append, List.cons_append, seqSize, qListSize, qSize]
  omega

private def lemma22OuterSub (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDm : D ∈ negClauses F l) :
    FullGProof [qratExistCond P F l] [qclauseToQForm D] :=
  let d_outer : FullGProof [outerClauseQForm P l.var D] [qclauseToQForm D] :=
    fullGCastL (eq_qclause (outerPart P l.var D))
      (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
        (fun δ hδ => (List.mem_singleton.mp hδ) ▸ lcQ_qclauseToQForm D)
        (outerPart P l.var D) fun m hm => injLitToClause D (mem_of_mem_outerPart hm))
  let d_proj : FullGProof [qratExistCond P F l] [outerClauseQForm P l.var D] :=
    fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var))
      (List.mem_map_of_mem hDm) fun g hg => by
        obtain ⟨E, _, rfl⟩ := List.mem_map.mp hg
        exact lcQ_qclauseToQForm (outerPart P l.var E)
  fullGCutUnary (lcQ_qclauseToQForm (outerPart P l.var D)) d_proj d_outer

private theorem lemma22OuterSub_size (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDm : D ∈ negClauses F l) (Q : Nat) (hQle : qSize (matrixToQForm F) + 2 ≤ Q) :
    gDagSize (lemma22OuterSub P F l D hDm) ≤ 100 * Q ^ 3 := by
  have hDF := (mem_negClauses_iff.mp hDm).1
  have hDl : D.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem hDF
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_3
  have hkCond := qSize_qratExistCond_le P F l
  have hD := qSize_qclauseToQForm_le D
  have hOD := qSize_outerClause_le P l.var D
  have hneg_len : (negClauses F l).length + 1 ≤ Q := by
    have h1 : (negClauses F l).length ≤ F.length := List.length_filter_le _ F
    have h2 := matrix_length_le_qSize F; omega
  have hneg_q : qListSize ((negClauses F l).map (outerClauseQForm P l.var)) ≤ 3 * Q := by
    have h1 : qSize (qratExistCond P F l) =
        qListSize ((negClauses F l).map (outerClauseQForm P l.var)) + (negClauses F l).length + 1 := by
      simp only [qratExistCond, qSize_qConj, List.length_map]
    omega
  dsimp only [lemma22OuterSub]
  have hcut_o := fullGCutUnary_size (lcQ_qclauseToQForm (outerPart P l.var D))
    (fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var))
      (List.mem_map_of_mem hDm) fun g hg => by
        obtain ⟨E, _, rfl⟩ := List.mem_map.mp hg; exact lcQ_qclauseToQForm (outerPart P l.var E))
    (fullGCastL (eq_qclause (outerPart P l.var D))
      (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
        (fun δ hδ => (List.mem_singleton.mp hδ) ▸ lcQ_qclauseToQForm D)
        (outerPart P l.var D) fun m hm => injLitToClause D (mem_of_mem_outerPart hm)))
  have hProj := fullGConjProjMem_size ((negClauses F l).map (outerClauseQForm P l.var))
    (List.mem_map_of_mem hDm) fun g hg => by
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hg; exact lcQ_qclauseToQForm (outerPart P l.var E)
  rw [List.length_map] at hProj
  have hProj_b : gDagSize (fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var)) _ _) ≤
      24 * Q ^ 3 :=
    Nat.le_trans (Nat.le_trans hProj (mul_lin_lin (by omega : 4 * ((negClauses F l).length + 1) ≤ 4 * Q)
      (by omega : qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
        (negClauses F l).length + 4 ≤ 6 * Q))) (Nat.mul_le_mul_left 24 hQ2_3)
  have hO_b : gDagSize (fullGCastL (eq_qclause (outerPart P l.var D))
      (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
        (fun δ hδ => (List.mem_singleton.mp hδ) ▸ lcQ_qclauseToQForm D)
        (outerPart P l.var D) fun m hm => injLitToClause D (mem_of_mem_outerPart hm))) ≤
      25 * Q ^ 3 := by
    rw [fullGCastL_size]
    have hOlen : (outerPart P l.var D).length ≤ D.length := List.length_filter_le _ D
    have hql := qListSize_map_qlitToQForm_le (outerPart P l.var D)
    have hdisj := fullGDisjLMap_size qlitToQForm (Γ := []) (Δ := [qclauseToQForm D])
      (fun _ h => by cases h) (fun δ hδ => (List.mem_singleton.mp hδ) ▸ lcQ_qclauseToQForm D)
      (outerPart P l.var D) (12 * Q ^ 2) _ fun m hm =>
        Nat.le_trans (injLitToClause_size D (mem_of_mem_outerPart hm))
          (mul_lin_lin (by omega : 12 * (D.length + 2) ≤ 12 * Q) (by omega : D.length + 2 ≤ 1 * Q))
    have hin : 12 * Q ^ 2 + 2 * qListSize ((outerPart P l.var D).map qlitToQForm) +
        seqSize [] [qclauseToQForm D] + 4 ≤ 25 * Q ^ 2 := by
      simp only [seqSize, qListSize]
      have hlin : 2 * qListSize ((outerPart P l.var D).map qlitToQForm) + qSize (qclauseToQForm D) + 5 ≤
          13 * Q ^ 2 :=
        Nat.le_trans (by omega : _ ≤ 13 * Q)
          (Nat.mul_le_mul_left 13 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
      have ha := Nat.add_le_add (Nat.le_refl (12 * Q ^ 2)) hlin
      rw [← Nat.add_mul] at ha; omega
    exact Nat.le_trans hdisj (mul_lin_pow (by omega : (outerPart P l.var D).length + 1 ≤ 1 * Q) hin)
  have hqeq : qSize (qConj ((negClauses F l).map (outerClauseQForm P l.var))) =
      qSize (qratExistCond P F l) := rfl
  have hoeq : qSize (qclauseToQForm (outerPart P l.var D)) = qSize (outerClauseQForm P l.var D) := rfl
  rw [hqeq, hoeq] at hcut_o
  have hov : 5 * (qSize (qratExistCond P F l) + qSize (outerClauseQForm P l.var D) +
      qSize (qclauseToQForm D) + 1) ≤ 50 * Q ^ 3 :=
    Nat.le_trans (by omega : _ ≤ 50 * Q) (Nat.mul_le_mul_left 50 hQ1_3)
  have hsum := Nat.add_le_add (Nat.add_le_add hProj_b hO_b) hov
  rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans hcut_o (Nat.le_trans (by omega)
    (Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 3) (by decide : 24 + 25 + 50 ≤ 100))))

private def lemma22NegLitBranch (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDm : D ∈ negClauses F l) :
    FullGProof [.neg (qratUnivLitForm P F l)] [qclauseToQForm D] :=
  let kCond := qratExistCond P F l
  have hkCond : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let nlQ := qlitToQForm (qlitNeg l)
  have hnlQ : lcQ 0 nlQ = true := lcQ_qlitToQForm (qlitNeg l)
  have hDQ : lcQ 0 (qclauseToQForm D) = true := lcQ_qclauseToQForm D
  let hlF : lcQ 0 (qratUnivLitForm P F l) = true :=
    lcQ_of_isQFree (isQFree_qratUnivLitForm P F l)
  let d_neg' : FullGProof [.neg (qratUnivLitForm P F l)] [kCond, nlQ, qclauseToQForm D] :=
    fullGExchangeR (Δ₁ := [kCond]) (Δ₂ := []) (qclauseToQForm D) nlQ
      (fullGExchangeR (Δ₁ := []) (Δ₂ := [nlQ]) (qclauseToQForm D) kCond
        (fullGWeakenR (qclauseToQForm D) hDQ (lemma22NegSub P F l)))
  let d_kD' : FullGProof [kCond, .neg (qratUnivLitForm P F l)] [nlQ, qclauseToQForm D] :=
    fullGWeakenR nlQ hnlQ
      (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg (qratUnivLitForm P F l)) kCond
        (fullGWeakenL (.neg (qratUnivLitForm P F l)) (by simp only [lcQ]; exact hlF)
          (lemma22OuterSub P F l D hDm)))
  let d1 : FullGProof [.neg (qratUnivLitForm P F l)] [nlQ, qclauseToQForm D] :=
    fullGCut kCond hkCond d_neg' d_kD'
  let d_nlD' : FullGProof [nlQ, .neg (qratUnivLitForm P F l)] [qclauseToQForm D] :=
    fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg (qratUnivLitForm P F l)) nlQ
      (fullGWeakenL (.neg (qratUnivLitForm P F l)) (by simp only [lcQ]; exact hlF)
        (injLitToClause D (mem_negClauses_iff.mp hDm).2))
  fullGCut nlQ hnlQ d1 d_nlD'

private theorem lemma22NegLitBranch_size (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDm : D ∈ negClauses F l) :
    gDagSize (lemma22NegLitBranch P F l D hDm) ≤ 500 * (qSize (matrixToQForm F) + 2) ^ 3 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + 2 ≤ Q →
      gDagSize (lemma22NegLitBranch P F l D hDm) ≤ 500 * Q ^ 3 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hDF := (mem_negClauses_iff.mp hDm).1
  have hDl : D.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem hDF
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_3
  have hkCond := qSize_qratExistCond_le P F l
  have hl0 := qSize_qlitToQForm_le l; have hnl0 := qSize_qlitToQForm_le (qlitNeg l)
  have hD := qSize_qclauseToQForm_le D
  have hns : gDagSize (lemma22NegSub P F l) ≤ 130 * Q ^ 3 :=
    Nat.le_trans (lemma22NegSub_size P F l) (Nat.le_trans (by omega : _ ≤ 130 * Q) (Nat.mul_le_mul_left 130 hQ1_3))
  have hos := lemma22OuterSub_size P F l D hDm Q hQle
  have hinj := Nat.le_trans (injLitToClause_size D (mem_negClauses_iff.mp hDm).2)
    (Nat.le_trans (mul_lin_lin (by omega : 12 * (D.length + 2) ≤ 12 * Q)
      (by omega : D.length + 2 ≤ 1 * Q)) (Nat.mul_le_mul_left 12 hQ2_3))
  dsimp only [lemma22NegLitBranch]
  rw [fullGCut_size, fullGCut_size, fullGExchangeL_size, fullGWeakenL_size,
    fullGWeakenR_size, fullGExchangeL_size, fullGWeakenL_size,
    fullGExchangeR_size, fullGExchangeR_size, fullGWeakenR_size]
  simp only [List.nil_append, List.cons_append, seqSize, qListSize, qSize]
  have hlin : 20 * qSize (qratExistCond P F l) + 20 * qSize (qlitToQForm l) +
      20 * qSize (qlitToQForm (qlitNeg l)) + 20 * qSize (qclauseToQForm D) + 40 ≤ 220 * Q ^ 3 :=
    Nat.le_trans (by omega : _ ≤ 220 * Q) (Nat.mul_le_mul_left 220 hQ1_3)
  have hsum := Nat.add_le_add (Nat.add_le_add hns hos) (Nat.add_le_add hinj hlin)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans (by omega) (Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 3) (by decide : 130 + 100 + 12 + 220 ≤ 500)))

private def lemma22ClauseLit (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDF : D ∈ F) (k : QLit) (hk : k ∈ D) :
    FullGProof [substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)] [qclauseToQForm D] :=
  let lForm := qratUnivLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratUnivLitForm P F l)
  let W := qratUnivSubst P F l
  if hkv : k.var = l.var then
    if hkl : k = l then
      have hkC : lcQ 0 (qratUnivCond P F l) = true := lcQ_of_isQFree (isQFree_qratUnivCond P F l)
      have hproj : FullGProof [lForm] [qlitToQForm l] :=
        fullGAndL (qlitToQForm l) (qratUnivCond P F l)
          (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qratUnivCond P F l) (qlitToQForm l)
            (fullGWeakenL (qratUnivCond P F l) hkC (fullGAx (qlitToQForm l) (lcQ_qlitToQForm l))))
      fullGCastL (congrArg (fun m => [substOneFVar l.var W (qlitToQForm m)]) hkl.symm)
        (fullGCutUnary (lcQ_qlitToQForm l)
          (fullGCutUnary hlF (substLitFromForm l lForm hlF) hproj)
          (injLitToClause D (hkl ▸ hk)))
    else
      have hknl : k = qlitNeg l := (eq_or_eq_qlitNeg_of_var_eq hkv).resolve_left hkl
      have hDm : D ∈ negClauses F l := mem_negClauses_iff.mpr ⟨hDF, hknl ▸ hk⟩
      fullGCastL (congrArg (fun m => [substOneFVar l.var W (qlitToQForm m)]) hknl.symm)
        (fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_neg l lForm).symm)
          (lemma22NegLitBranch P F l D hDm))
  else
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_ne W hkv).symm) (injLitToClause D hk)

private theorem lemma22ClauseLit_size (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDF : D ∈ F) (k : QLit) (hk : k ∈ D) (Q : Nat) (hQle : qSize (matrixToQForm F) + 2 ≤ Q) :
    gDagSize (lemma22ClauseLit P F l D hDF k hk) ≤ 600 * Q ^ 3 := by
  have hDF' := hDF; have hDl := max_clause_len_of_mem hDF
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_3
  dsimp only [lemma22ClauseLit]
  by_cases hkv : k.var = l.var
  · simp only [hkv, ↓reduceDIte]
    by_cases hkl : k = l
    · simp only [hkl, ↓reduceDIte, fullGCastL_size]
      have hlF : lcQ 0 (qratUnivLitForm P F l) = true := lcQ_of_isQFree (isQFree_qratUnivLitForm P F l)
      have hkC : lcQ 0 (qratUnivCond P F l) = true := lcQ_of_isQFree (isQFree_qratUnivCond P F l)
      let hproj := fullGAndL (qlitToQForm l) (qratUnivCond P F l)
        (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qratUnivCond P F l) (qlitToQForm l)
          (fullGWeakenL (qratUnivCond P F l) hkC (fullGAx (qlitToQForm l) (lcQ_qlitToQForm l))))
      have hcu2 := fullGCutUnary_size (lcQ_qlitToQForm l)
        (fullGCutUnary hlF (substLitFromForm l (qratUnivLitForm P F l) hlF) hproj)
        (injLitToClause D (hkl ▸ hk))
      have hcu1 := fullGCutUnary_size hlF (substLitFromForm l (qratUnivLitForm P F l) hlF) hproj
      have hfr := substLitFromForm_size l (qratUnivLitForm P F l) hlF
      have hi := injLitToClause_size D (hkl ▸ hk)
      have hi_b : gDagSize (injLitToClause D (hkl ▸ hk)) ≤ 12 * Q ^ 3 :=
        Nat.le_trans (Nat.le_trans hi (mul_lin_lin (by omega : 12 * (D.length + 2) ≤ 12 * Q)
          (by omega : D.length + 2 ≤ 1 * Q))) (Nat.mul_le_mul_left 12 hQ2_3)
      have hlit := qSize_qratUnivLitForm_le P F l; have hW := qSize_qratUnivSubst_le P F l
      have hkCond := qSize_qratExistCond_le P F l
      have hl0 := qSize_qlitToQForm_le l; have hD := qSize_qclauseToQForm_le D
      have hsW : qSize (substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm l)) ≤ 6 * Q + 12 :=
        Nat.le_trans (qSize_substOneFVar_le l.var (qratUnivSubst P F l) (qlitToQForm l))
          (Nat.le_trans (Nat.mul_le_mul hl0 hW) (by omega))
      have hproj_s : gDagSize hproj ≤ 25 * Q + 30 := by
        dsimp only [hproj]
        rw [fullGAndL_size, fullGExchangeL_size, fullGWeakenL_size, fullGAx_size]
        simp only [List.nil_append, seqSize, qListSize, qSize]; omega
      have hov : gDagSize (substLitFromForm l (qratUnivLitForm P F l) hlF) + (25 * Q + 30) +
          5 * (qSize (substOneFVar l.var (substWitnessOfLit l (qratUnivLitForm P F l)) (qlitToQForm l)) +
            qSize (qratUnivLitForm P F l) + qSize (qlitToQForm l) + 1) +
          5 * (qSize (substOneFVar l.var (substWitnessOfLit l (qratUnivLitForm P F l)) (qlitToQForm l)) +
            qSize (qlitToQForm l) + qSize (qclauseToQForm D) + 1) ≤ 250 * Q ^ 3 := by
        have hsW' : qSize (substOneFVar l.var (substWitnessOfLit l (qratUnivLitForm P F l)) (qlitToQForm l)) ≤
            6 * Q + 12 := hsW
        exact Nat.le_trans (by omega : _ ≤ 250 * Q) (Nat.mul_le_mul_left 250 hQ1_3)
      have hcu1' : gDagSize (fullGCutUnary hlF (substLitFromForm l (qratUnivLitForm P F l) hlF) hproj) ≤
          gDagSize (substLitFromForm l (qratUnivLitForm P F l) hlF) + gDagSize hproj +
            5 * (qSize (substOneFVar l.var (substWitnessOfLit l (qratUnivLitForm P F l)) (qlitToQForm l)) +
              qSize (qratUnivLitForm P F l) + qSize (qlitToQForm l) + 1) := by
        simpa only [List.nil_append, seqSize, qListSize] using hcu1
      have hcu2' : gDagSize (fullGCutUnary (lcQ_qlitToQForm l)
            (fullGCutUnary hlF (substLitFromForm l (qratUnivLitForm P F l) hlF) hproj)
            (injLitToClause D (hkl ▸ hk))) ≤
          gDagSize (fullGCutUnary hlF (substLitFromForm l (qratUnivLitForm P F l) hlF) hproj) +
            gDagSize (injLitToClause D (hkl ▸ hk)) +
            5 * (qSize (substOneFVar l.var (substWitnessOfLit l (qratUnivLitForm P F l)) (qlitToQForm l)) +
              qSize (qlitToQForm l) + qSize (qclauseToQForm D) + 1) := by
        simpa only [List.nil_append, seqSize, qListSize] using hcu2
      have hsum := Nat.add_le_add hi_b hov; rw [← Nat.add_mul] at hsum
      exact Nat.le_trans hcu2' (Nat.le_trans (by omega)
        (Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 3) (by decide : 12 + 250 ≤ 600))))
    · simp only [hkl, ↓reduceDIte, fullGCastL_size]
      have hDm : D ∈ negClauses F l :=
        mem_negClauses_iff.mpr ⟨hDF', (eq_or_eq_qlitNeg_of_var_eq hkv).resolve_left hkl ▸ hk⟩
      exact Nat.le_trans (lemma22NegLitBranch_size P F l D hDm)
        (Nat.le_trans (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hQle 3))
          (Nat.mul_le_mul_right (Q ^ 3) (by decide : 500 ≤ 600)))
  · simp only [hkv, ↓reduceDIte, fullGCastL_size]
    exact Nat.le_trans (injLitToClause_size D hk) (Nat.le_trans (mul_lin_lin
      (by omega : 12 * (D.length + 2) ≤ 12 * Q) (by omega : D.length + 2 ≤ 1 * Q))
      (Nat.le_trans (Nat.mul_le_mul_left 12 hQ2_3) (Nat.mul_le_mul_right (Q ^ 3) (by decide : 12 ≤ 600))))

private def lemma22Clause (P : Prefix) (F : List QClause) (l : QLit) (D : QClause) (hDF : D ∈ F) :
    FullGProof [substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm D)] [qclauseToQForm D] :=
  let W := qratUnivSubst P F l
  fullGCastL (congrArg (fun x => [x]) (substOneFVar_qclauseToQForm l.var W D).symm)
    (fullGDisjLMap (fun k => substOneFVar l.var W (qlitToQForm k))
      (fun _ h => by cases h) (fun δ hδ => (List.mem_singleton.mp hδ) ▸ lcQ_qclauseToQForm D)
      D (lemma22ClauseLit P F l D hDF))

private theorem lemma22Clause_size (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDF : D ∈ F) :
    gDagSize (lemma22Clause P F l D hDF) ≤ 1000 * (qSize (matrixToQForm F) + 2) ^ 4 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + 2 ≤ Q →
      gDagSize (lemma22Clause P F l D hDF) ≤ 1000 * Q ^ 4 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hDl := max_clause_len_of_mem hDF; have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_3
  have hDW : qSize (substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm D)) ≤ 12 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by have := qSize_qclauseToQForm_le D; omega : qSize (qclauseToQForm D) ≤ 3 * Q)
        (by have := qSize_qratUnivSubst_le P F l; omega : qSize (qratUnivSubst P F l) ≤ 4 * Q))
  have hql : qListSize (D.map fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) ≤
      12 * Q ^ 2 := by
    have heq : qSize (substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm D)) =
        qListSize (D.map fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) +
          D.length + 1 := by rw [substOneFVar_qclauseToQForm, qSize_qDisj, List.length_map]
    omega
  dsimp only [lemma22Clause]; rw [fullGCastL_size]
  have hdisj := fullGDisjLMap_size (fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k))
    (Γ := []) (Δ := [qclauseToQForm D]) (fun _ h => by cases h)
    (fun δ hδ => (List.mem_singleton.mp hδ) ▸ lcQ_qclauseToQForm D) D (600 * Q ^ 3)
    (lemma22ClauseLit P F l D hDF) (fun k hk => lemma22ClauseLit_size P F l D hDF k hk Q hQle)
  have hD := qSize_qclauseToQForm_le D
  have hql3 : 2 * qListSize (D.map fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) ≤
      24 * Q ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 hql)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 24 hQ2_3)
  have hlin3 : seqSize [] [qclauseToQForm D] + 4 ≤ 10 * Q ^ 3 := by
    have hs : seqSize [] [qclauseToQForm D] + 4 ≤ 10 * Q := by
      simp only [seqSize, qListSize]; omega
    exact Nat.le_trans hs (Nat.mul_le_mul_left 10 hQ1_3)
  have hin : 600 * Q ^ 3 +
      2 * qListSize (D.map fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) +
      seqSize [] [qclauseToQForm D] + 4 ≤ 700 * Q ^ 3 := by
    have ha := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (600 * Q ^ 3)) hql3) hlin3
    rw [← Nat.add_mul, ← Nat.add_mul] at ha; omega
  exact Nat.le_trans (Nat.le_trans hdisj (mul_lin_pow (by omega : D.length + 1 ≤ 1 * Q) hin))
    (Nat.mul_le_mul_right (Q ^ 4) (by decide : 1 * 700 ≤ 1000))

/-- **Chew–Heule `Lemma 22`:** Substituting the universal repair witness `qratUnivSubst P F l`
for `l.var` yields `[substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)] ⊢ [matrixToQForm F]`
unconditionally in `FullGProof`. -/
def fullG_lemma22 (P : Prefix) (F : List QClause) (l : QLit) :
    FullGProof [substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)] [matrixToQForm F] :=
  let W := qratUnivSubst P F l
  have hW : lcQ 0 W = true := lcQ_of_isQFree (isQFree_qratUnivSubst P F l)
  let F_W := substOneFVar l.var W (matrixToQForm F)
  have hFW : lcQ 0 F_W = true := lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm F)
  fullGCastR (eq_matrix_conj_local F)
    (fullGConjRMap qclauseToQForm (fun γ h => (List.mem_singleton.mp h) ▸ hFW)
      (fun _ h => by cases h) F fun D hDF =>
        fullGCutUnary (lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm D))
          (fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W F).symm)
            (fullGConjProjMem (F.map fun c => substOneFVar l.var W (qclauseToQForm c))
              (List.mem_map_of_mem hDF) fun φ hφ => by
                obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
                exact lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm c)))
          (lemma22Clause P F l D hDF))

/-- Explicit degree-5 polynomial size bound for `fullG_lemma22`. -/
theorem fullG_lemma22_size (P : Prefix) (F : List QClause) (l : QLit) :
    gDagSize (fullG_lemma22 P F l) ≤ 10 ^ 4 * (qSize (matrixToQForm F) + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + 2 ≤ Q →
      gDagSize (fullG_lemma22 P F l) ≤ 10 ^ 4 * Q ^ 5 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hFl := matrix_length_le_qSize F; have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_4 : Q ^ 2 ≤ Q ^ 4 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3))
    (Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4))
  have hQ1_4 : Q ≤ Q ^ 4 := Nat.le_trans hQ2 hQ2_4
  let W := qratUnivSubst P F l
  have hW := qSize_qratUnivSubst_le P F l
  have hW4 : qSize W ≤ 4 * Q := by dsimp only [W]; omega
  have hFW : qSize (substOneFVar l.var W (matrixToQForm F)) ≤ 4 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W (matrixToQForm F))
      (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q) hW4)
  have hqlFW : qListSize (F.map fun c => substOneFVar l.var W (qclauseToQForm c)) ≤ 4 * Q ^ 2 := by
    have heq : qSize (substOneFVar l.var W (matrixToQForm F)) =
        qListSize (F.map fun c => substOneFVar l.var W (qclauseToQForm c)) + F.length + 1 := by
      rw [substOneFVar_matrixToQForm, qSize_qConj, List.length_map]
    omega
  dsimp only [fullG_lemma22]; rw [fullGCastR_size]
  have hconj := fullGConjRMap_size qclauseToQForm
    (Γ := [substOneFVar l.var W (matrixToQForm F)]) (Δ := [])
    (fun γ h => (List.mem_singleton.mp h) ▸
      lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l)) (lcQ_matrixToQForm F))
    (fun _ h => by cases h) F (2000 * Q ^ 4) _ fun D hDF => by
      have hcu := fullGCutUnary_size
        (lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l)) (lcQ_qclauseToQForm D))
        (fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W F).symm)
          (fullGConjProjMem (F.map fun c => substOneFVar l.var W (qclauseToQForm c))
            (List.mem_map_of_mem hDF) fun φ hφ => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
              exact lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l))
                (lcQ_qclauseToQForm c)))
        (lemma22Clause P F l D hDF)
      rw [fullGCastL_size] at hcu
      have hproj := fullGConjProjMem_size (F.map fun c => substOneFVar l.var W (qclauseToQForm c))
        (List.mem_map_of_mem hDF) fun φ hφ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
          exact lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l)) (lcQ_qclauseToQForm c)
      rw [List.length_map] at hproj
      have hfl4 : F.length + 4 ≤ 4 * Q ^ 2 :=
        Nat.le_trans (by omega : F.length + 4 ≤ 4 * Q) (Nat.mul_le_mul_left 4 hQ2)
      have hsum_in : qListSize (F.map fun c => substOneFVar l.var W (qclauseToQForm c)) +
          (F.length + 4) ≤ 8 * Q ^ 2 := by
        have ha := Nat.add_le_add hqlFW hfl4; rw [← Nat.add_mul] at ha; exact ha
      have hproj_b : gDagSize (fullGConjProjMem
          (F.map fun c => substOneFVar l.var W (qclauseToQForm c)) _ _) ≤ 64 * Q ^ 4 :=
        Nat.le_trans (Nat.le_trans hproj (mul_lin_pow (by omega : 4 * (F.length + 1) ≤ 4 * Q)
          (by rw [Nat.add_assoc]; exact hsum_in :
            qListSize (F.map fun c => substOneFVar l.var W (qclauseToQForm c)) + F.length + 4 ≤ 8 * Q ^ 2)))
          (Nat.le_trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)))
            (Nat.mul_le_mul_right (Q ^ 4) (by decide : 32 ≤ 64)))
      have hl22 := Nat.le_trans (lemma22Clause_size P F l D hDF)
        (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hQle 4))
      have hDl := max_clause_len_of_mem hDF
      have hDW : qSize (substOneFVar l.var W (qclauseToQForm D)) ≤ 12 * Q ^ 2 :=
        Nat.le_trans (qSize_substOneFVar_le l.var W _)
          (mul_lin_lin (by have := qSize_qclauseToQForm_le D; omega : qSize (qclauseToQForm D) ≤ 3 * Q)
            hW4)
      have hov_r : 5 * (qSize (substOneFVar l.var W (matrixToQForm F)) +
          qSize (substOneFVar l.var W (qclauseToQForm D))) ≤ 80 * Q ^ 4 := by
        have ha := Nat.add_le_add hFW hDW; rw [← Nat.add_mul] at ha
        exact Nat.le_trans (Nat.mul_le_mul_left 5 (Nat.le_trans ha (Nat.mul_le_mul_left 16 hQ2_4)))
          (by rw [← Nat.mul_assoc])
      have hov_l : 5 * (qSize (qclauseToQForm D) + 1) ≤ 20 * Q ^ 4 :=
        Nat.le_trans (by have := qSize_qclauseToQForm_le D; omega : _ ≤ 20 * Q)
          (Nat.mul_le_mul_left 20 hQ1_4)
      have hsum := Nat.add_le_add (Nat.add_le_add hproj_b hl22) (Nat.add_le_add hov_r hov_l)
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
      have hcu_eq : qSize (substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm D)) =
          qSize (substOneFVar l.var W (qclauseToQForm D)) := rfl
      rw [hcu_eq] at hcu
      refine Nat.le_trans hcu (Nat.le_trans (by omega : _ ≤
        gDagSize (fullGConjProjMem (F.map fun c => substOneFVar l.var W (qclauseToQForm c)) _ _) +
          gDagSize (lemma22Clause P F l D hDF) +
          (5 * (qSize (substOneFVar l.var W (matrixToQForm F)) +
            qSize (substOneFVar l.var W (qclauseToQForm D))) + 5 * (qSize (qclauseToQForm D) + 1))) ?_)
      exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 4) (by decide : 64 + 1000 + 80 + 20 ≤ 2000))
  have hqlF : qListSize (F.map qclauseToQForm) ≤ Q ^ 4 := by
    have hm : qSize (matrixToQForm F) = qListSize (F.map qclauseToQForm) + F.length + 1 := by
      dsimp only [matrixToQForm]
      simpa only [List.length_map] using qSize_qConj (F.map qclauseToQForm)
    exact Nat.le_trans (by omega : qListSize (F.map qclauseToQForm) ≤ Q) hQ1_4
  have hfw4 : qSize (substOneFVar l.var W (matrixToQForm F)) ≤ 4 * Q ^ 4 :=
    Nat.le_trans hFW (Nat.mul_le_mul_left 4 hQ2_4)
  have hin : 2000 * Q ^ 4 + 2 * qListSize (F.map qclauseToQForm) +
      seqSize [substOneFVar l.var W (matrixToQForm F)] [] + 4 ≤ 2500 * Q ^ 4 := by
    simp only [seqSize, qListSize]
    have h4 : 4 ≤ 2 * Q ^ 4 := Nat.le_trans (by omega : 4 ≤ 2 * Q) (Nat.mul_le_mul_left 2 hQ1_4)
    have ha := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (2000 * Q ^ 4))
      (Nat.mul_le_mul_left 2 hqlF)) (Nat.add_le_add hfw4 h4)
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at ha; omega
  exact Nat.le_trans (Nat.le_trans hconj (mul_lin_pow (by omega : F.length + 1 ≤ 2 * Q) hin))
    (Nat.mul_le_mul_right (Q ^ 5) (by decide : 2 * 2500 ≤ 10 ^ 4))

private def lemma21SplitClauseLit (P : Prefix) (C' D : QClause) (l k : QLit)
    (hk : k ∈ C' ++ outerPart P l.var D) :
    FullGProof [qlitToQForm k] [outerClauseQForm P l.var D, qclauseToQForm C'] :=
  if hkC : k ∈ C' then
    fullGWeakenR (outerClauseQForm P l.var D) (lcQ_qclauseToQForm _) (injLitToClause C' hkC)
  else
    fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qclauseToQForm C') (outerClauseQForm P l.var D)
      (fullGWeakenR (qclauseToQForm C') (lcQ_qclauseToQForm C')
        (injLitToClause (outerPart P l.var D) ((List.mem_append.mp hk).resolve_left hkC)))

private theorem lemma21SplitClauseLit_size (P : Prefix) (F : List QClause) (C D : QClause) (l k : QLit)
    (hk : k ∈ reduceLit C l ++ outerPart P l.var D) (hDF : D ∈ F) (Q : Nat)
    (hQle : qSize (matrixToQForm F) + C.length + 2 ≤ Q) :
    gDagSize (lemma21SplitClauseLit P (reduceLit C l) D l k hk) ≤ 24 * Q ^ 2 := by
  let C' := reduceLit C l
  have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hC'len : C'.length ≤ C.length := List.length_filter_le _ C
  have hDl := max_clause_len_of_mem hDF
  have hOlen : (outerPart P l.var D).length ≤ D.length := List.length_filter_le _ D
  have hC's := qSize_qclauseToQForm_le C'
  have hOD := qSize_outerClause_le P l.var D
  have hk0 := qSize_qlitToQForm_le k
  dsimp only [lemma21SplitClauseLit]
  by_cases hkC' : k ∈ reduceLit C l
  · simp only [hkC', ↓reduceDIte, fullGWeakenR_size]
    have hi := injLitToClause_size (reduceLit C l) hkC'
    dsimp only [C'] at hC'len hC's hi ⊢
    simp only [seqSize, qListSize]
    have hib := Nat.le_trans hi (mul_lin_lin (by omega : 12 * ((reduceLit C l).length + 2) ≤ 12 * Q)
      (by omega : (reduceLit C l).length + 2 ≤ 1 * Q))
    have hlin := Nat.le_trans (by omega : qSize (qlitToQForm k) + qSize (outerClauseQForm P l.var D) +
        qSize (qclauseToQForm (reduceLit C l)) + 5 ≤ 12 * Q)
      (Nat.mul_le_mul_left 12
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
    omega
  · simp only [hkC', ↓reduceDIte, fullGExchangeR_size, fullGWeakenR_size]
    have hi := injLitToClause_size (outerPart P l.var D) ((List.mem_append.mp hk).resolve_left hkC')
    dsimp only [C'] at hC'len hC's ⊢
    simp only [List.nil_append, seqSize, qListSize]
    have hib := Nat.le_trans hi (mul_lin_lin
      (by omega : 12 * ((outerPart P l.var D).length + 2) ≤ 12 * Q)
      (by omega : (outerPart P l.var D).length + 2 ≤ 1 * Q))
    have hlin := Nat.le_trans (by omega : qSize (qlitToQForm k) + qSize (qclauseToQForm (reduceLit C l)) +
        qSize (outerClauseQForm P l.var D) + qSize (qlitToQForm k) +
        (qSize (outerClauseQForm P l.var D) + qSize (qclauseToQForm (reduceLit C l))) + 10 ≤ 12 * Q)
      (Nat.mul_le_mul_left 12
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
    omega

private def lemma21SplitClause (P : Prefix) (C' D : QClause) (l : QLit) :
    FullGProof [qclauseToQForm (C' ++ outerPart P l.var D)]
      [outerClauseQForm P l.var D, qclauseToQForm C'] :=
  fullGCastL (eq_qclause (C' ++ outerPart P l.var D))
    (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
      (fun δ hδ => (List.mem_cons.mp hδ).elim (· ▸ lcQ_qclauseToQForm (outerPart P l.var D))
        (fun h' => (List.mem_singleton.mp h') ▸ lcQ_qclauseToQForm C'))
      (C' ++ outerPart P l.var D) (lemma21SplitClauseLit P C' D l))

private theorem lemma21SplitClause_size (P : Prefix) (F : List QClause) (C D : QClause) (l : QLit)
    (hDF : D ∈ F) (Q : Nat) (hQle : qSize (matrixToQForm F) + C.length + 2 ≤ Q) :
    gDagSize (lemma21SplitClause P (reduceLit C l) D l) ≤ 100 * Q ^ 4 := by
  let C' := reduceLit C l
  have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hC'len : C'.length ≤ C.length := List.length_filter_le _ C
  have hDl := max_clause_len_of_mem hDF
  have hOlen : (outerPart P l.var D).length ≤ D.length := List.length_filter_le _ D
  have hC's := qSize_qclauseToQForm_le C'
  have hOD := qSize_outerClause_le P l.var D
  dsimp only [lemma21SplitClause]; rw [fullGCastL_size]
  have hdisj := fullGDisjLMap_size qlitToQForm (Γ := [])
    (Δ := [outerClauseQForm P l.var D, qclauseToQForm C'])
    (fun _ h => by cases h)
    (fun δ hδ => (List.mem_cons.mp hδ).elim (· ▸ lcQ_qclauseToQForm (outerPart P l.var D))
      (fun h' => (List.mem_singleton.mp h') ▸ lcQ_qclauseToQForm C'))
    (C' ++ outerPart P l.var D) (24 * Q ^ 2) (lemma21SplitClauseLit P C' D l)
    fun k hk => lemma21SplitClauseLit_size P F C D l k hk hDF Q hQle
  have hql := qListSize_map_qlitToQForm_le (C' ++ outerPart P l.var D)
  have hmid : 2 * qListSize ((C' ++ outerPart P l.var D).map qlitToQForm) +
      seqSize [] [outerClauseQForm P l.var D, qclauseToQForm C'] + 4 ≤ 20 * Q ^ 2 := by
    rw [List.length_append] at hql; simp only [seqSize, qListSize]
    exact Nat.le_trans (by omega : _ ≤ 20 * Q)
      (Nat.mul_le_mul_left 20 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
  have hin : 24 * Q ^ 2 +
      2 * qListSize ((C' ++ outerPart P l.var D).map qlitToQForm) +
      seqSize [] [outerClauseQForm P l.var D, qclauseToQForm C'] + 4 ≤ 44 * Q ^ 2 := by
    have ha := Nat.add_le_add (Nat.le_refl (24 * Q ^ 2)) hmid
    have h44 : (24 + 20) * Q ^ 2 = 44 * Q ^ 2 := rfl
    omega
  have hlen : (C' ++ outerPart P l.var D).length + 1 ≤ 2 * Q := by rw [List.length_append]; omega
  have h88 : gDagSize (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
      (fun δ hδ => (List.mem_cons.mp hδ).elim (· ▸ lcQ_qclauseToQForm (outerPart P l.var D))
        (fun h' => (List.mem_singleton.mp h') ▸ lcQ_qclauseToQForm C'))
      (C' ++ outerPart P l.var D) (lemma21SplitClauseLit P C' D l)) ≤ 88 * Q ^ 3 := by
    have hm := mul_lin_pow hlen hin
    rw [show 2 * 44 * Q ^ (2 + 1) = 88 * Q ^ 3 from rfl] at hm
    exact Nat.le_trans hdisj hm
  exact Nat.le_trans h88
    (Nat.le_trans (Nat.mul_le_mul_left 88 (Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)))
      (Nat.mul_le_mul_right (Q ^ 4) (by decide : 88 ≤ 100)))

private def lemma21OuterBranchItem (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hqr : hasQRAT P F (reduceLit C l) l H = true)
    (D : QClause) (hD : D ∈ negClauses F l) :
    FullGProof [matrixToQForm F] [outerClauseQForm P l.var D, qclauseToQForm (reduceLit C l)] :=
  have hDm := mem_negClauses_iff.mp hD
  let C' := reduceLit C l
  fullGCut1to2 (lcQ_qclauseToQForm (C' ++ outerPart P l.var D))
    (fullG_atCheck F (C' ++ outerPart P l.var D) (lookupHints H D)
      (atCheck_of_hasQRAT hqr hDm.1 hDm.2))
    (lemma21SplitClause P C' D l)

private theorem lemma21OuterBranchItem_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hqr : hasQRAT P F (reduceLit C l) l H = true)
    (D : QClause) (hD : D ∈ negClauses F l) (Q : Nat)
    (hQle : qSize (matrixToQForm F) + C.length + totalHints H + 2 ≤ Q) :
    gDagSize (lemma21OuterBranchItem P F C l H hqr D hD) ≤ 23000 * Q ^ 4 := by
  let C' := reduceLit C l
  have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hDm := mem_negClauses_iff.mp hD
  have hDl := max_clause_len_of_mem hDm.1
  have hHl := length_lookupHints_le H D
  have hC'len : C'.length ≤ C.length := List.length_filter_le _ C
  have hOlen : (outerPart P l.var D).length ≤ D.length := List.length_filter_le _ D
  dsimp only [lemma21OuterBranchItem]
  have hcut := fullGCut1to2_size (lcQ_qclauseToQForm (C' ++ outerPart P l.var D))
    (fullG_atCheck F (C' ++ outerPart P l.var D) (lookupHints H D)
      (atCheck_of_hasQRAT hqr hDm.1 hDm.2))
    (lemma21SplitClause P C' D l)
  have hat1 := fullG_atCheck_size F (C' ++ outerPart P l.var D) (lookupHints H D)
    (atCheck_of_hasQRAT hqr hDm.1 hDm.2)
  have hat2 : atCheckBudget F (C' ++ outerPart P l.var D) (lookupHints H D) ≤
      atCheckLenBudget F (C.length + qSize (matrixToQForm F)) (totalHints H) := by
    dsimp only [atCheckBudget]
    exact atCheckLenBudget_mono F (by rw [List.length_append]; omega) hHl
  have hat3 := atCheckLenBudget_poly_le F (C.length + qSize (matrixToQForm F)) (totalHints H)
  have hat4 : 1300 * (qSize (matrixToQForm F) + (C.length + qSize (matrixToQForm F)) +
      totalHints H + 2) ^ 4 ≤ 20800 * Q ^ 4 := by
    have hp := Nat.pow_le_pow_left
      (by omega : qSize (matrixToQForm F) + (C.length + qSize (matrixToQForm F)) +
        totalHints H + 2 ≤ 2 * Q) 4
    rw [Nat.mul_pow, show (2 : Nat) ^ 4 = 16 from rfl] at hp
    have := Nat.mul_le_mul_left 1300 hp; omega
  have hat_fin := Nat.le_trans hat1 (Nat.le_trans hat2 (Nat.le_trans hat3 hat4))
  have hsplit_b := lemma21SplitClause_size P F C D l hDm.1 Q (by omega)
  have hmid : qSize (qclauseToQForm (C' ++ outerPart P l.var D)) ≤ 6 * Q := by
    have := qSize_qclauseToQForm_le (C' ++ outerPart P l.var D); rw [List.length_append] at this; omega
  have hC's := qSize_qclauseToQForm_le C'; have hOD := qSize_outerClause_le P l.var D
  have hov : 120 * (qSize (matrixToQForm F) + qSize (qclauseToQForm (C' ++ outerPart P l.var D)) +
      qSize (outerClauseQForm P l.var D) + qSize (qclauseToQForm C') + 6) ≤ 2000 * Q ^ 4 :=
    Nat.le_trans (by omega : _ ≤ 2000 * Q)
      (Nat.mul_le_mul_left 2000 (Nat.le_trans
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2))
        (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4))))
  have hfin := Nat.add_le_add (Nat.add_le_add hat_fin hsplit_b) hov
  rw [← Nat.add_mul, ← Nat.add_mul] at hfin
  exact Nat.le_trans hcut (Nat.le_trans hfin
    (Nat.mul_le_mul_right (Q ^ 4) (by decide : 20800 + 100 + 2000 ≤ 23000)))

private def lemma21OuterBranch (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    FullGProof [substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)]
      [qratExistCond P F l, qclauseToQForm (reduceLit C l)] :=
  let C' := reduceLit C l
  have hC' : lcQ 0 (qclauseToQForm C') = true := lcQ_qclauseToQForm C'
  have hkCond : lcQ 0 (qratExistCond P F l) = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  have hF_to_k : FullGProof [matrixToQForm F] [qratExistCond P F l, qclauseToQForm C'] :=
    fullGConjRMap (outerClauseQForm P l.var)
      (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
      (fun _ h => (List.mem_singleton.mp h) ▸ hC') (negClauses F l)
      (lemma21OuterBranchItem P F C l H hqr)
  let W := qratUnivSubst P F l
  have hFW : lcQ 0 (substOneFVar l.var W (matrixToQForm F)) = true :=
    lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l)) (lcQ_matrixToQForm F)
  fullGCut (matrixToQForm F) (lcQ_matrixToQForm F)
    (fullGExchangeR (Δ₁ := []) (Δ₂ := [qclauseToQForm C']) (qratExistCond P F l) (matrixToQForm F)
      (fullGWeakenR (qratExistCond P F l) hkCond
        (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qclauseToQForm C') (matrixToQForm F)
          (fullGWeakenR (qclauseToQForm C') hC' (fullG_lemma22 P F l)))))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (substOneFVar l.var W (matrixToQForm F)) (matrixToQForm F)
      (fullGWeakenL (substOneFVar l.var W (matrixToQForm F)) hFW hF_to_k))

private theorem lemma21OuterBranch_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    gDagSize (lemma21OuterBranch P F C l H hqr) ≤
      5 * 10 ^ 4 * (qSize (matrixToQForm F) + C.length + totalHints H + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + totalHints H + 2 ≤ Q →
      gDagSize (lemma21OuterBranch P F C l H hqr) ≤ 5 * 10 ^ 4 * Q ^ 5 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hFl := matrix_length_le_qSize F; have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ4_5 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5)
  have hQ2_5 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)) hQ4_5
  have hQ1_5 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_5
  let C' := reduceLit C l
  have hC'len : C'.length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le C'
  have hkC := qSize_qratExistCond_le P F l; have hW := qSize_qratUnivSubst_le P F l
  have hFW : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 4 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q) (by omega : qSize (qratUnivSubst P F l) ≤ 4 * Q))
  have hneg_len : (negClauses F l).length + 1 ≤ Q := by
    have h1 : (negClauses F l).length ≤ F.length := List.length_filter_le _ F; omega
  have hneg_q : qListSize ((negClauses F l).map (outerClauseQForm P l.var)) ≤ 3 * Q := by
    have h1 : qSize (qratExistCond P F l) =
        qListSize ((negClauses F l).map (outerClauseQForm P l.var)) + (negClauses F l).length + 1 := by
      simp only [qratExistCond, qSize_qConj, List.length_map]
    omega
  dsimp only [lemma21OuterBranch]
  rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGExchangeR_size, fullGWeakenR_size,
    fullGExchangeL_size, fullGWeakenL_size]
  have h22 := Nat.le_trans (fullG_lemma22_size P F l)
    (Nat.mul_le_mul_left (10 ^ 4) (Nat.pow_le_pow_left (by omega : qSize (matrixToQForm F) + 2 ≤ Q) 5))
  have hall := fullGConjRMap_size (outerClauseQForm P l.var)
    (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
    (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm C')
    (negClauses F l) (23000 * Q ^ 4) (lemma21OuterBranchItem P F C l H hqr)
    fun D hD => lemma21OuterBranchItem_size P F C l H hqr D hD Q hQle
  have hall_b : gDagSize (fullGConjRMap (outerClauseQForm P l.var)
      (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
      (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm C') (negClauses F l)
      (lemma21OuterBranchItem P F C l H hqr)) ≤ 25000 * Q ^ 5 := by
    have hin : 23000 * Q ^ 4 + 2 * qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
        seqSize [matrixToQForm F] [qclauseToQForm C'] + 4 ≤ 25000 * Q ^ 4 := by
      simp only [seqSize, qListSize]
      have hlin : 2 * qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
          qSize (matrixToQForm F) + qSize (qclauseToQForm C') + 5 ≤ 2000 * Q ^ 4 :=
        Nat.le_trans (by omega : _ ≤ 20 * Q) (Nat.mul_le_mul_left 20
          (Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2))
            (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4))) |> fun hm =>
            Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide : 20 ≤ 2000)))
      have ha := Nat.add_le_add (Nat.le_refl (23000 * Q ^ 4)) hlin; rw [← Nat.add_mul] at ha; omega
    exact Nat.le_trans hall (mul_lin_pow (by omega : (negClauses F l).length + 1 ≤ 1 * Q) hin)
  have hfw5 : 10 * qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 40 * Q ^ 5 :=
    Nat.le_trans (Nat.mul_le_mul_left 10 hFW) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 40 hQ2_5)
  have hlin5 : 10 * qSize (matrixToQForm F) + 10 * qSize (qclauseToQForm (reduceLit C l)) +
      10 * qSize (qratExistCond P F l) + 40 ≤ 100 * Q ^ 5 := by
    have : qSize (qclauseToQForm (reduceLit C l)) = qSize (qclauseToQForm C') := rfl
    exact Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_5)
  have hsum := Nat.add_le_add (Nat.add_le_add h22 hall_b) (Nat.add_le_add hfw5 hlin5)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  simp only [List.nil_append, seqSize, qListSize]
  have hCeq : qSize (qclauseToQForm C') = qSize (qclauseToQForm (reduceLit C l)) := rfl
  refine Nat.le_trans (by omega : _ ≤
    gDagSize (fullG_lemma22 P F l) +
      gDagSize (fullGConjRMap (outerClauseQForm P l.var)
        (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
        (fun _ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm C') (negClauses F l)
        (lemma21OuterBranchItem P F C l H hqr)) +
      (10 * qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) +
       (10 * qSize (matrixToQForm F) + 10 * qSize (qclauseToQForm (reduceLit C l)) +
        10 * qSize (qratExistCond P F l) + 40))) ?_
  exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 5) (by decide : 10 ^ 4 + 25000 + 40 + 100 ≤ 5 * 10 ^ 4))

private def lemma21InnerLit (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (hnl : qlitNeg l ∉ C) (k : QLit) (hk : k ∈ C) :
    FullGProof [qratExistCond P F l, substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)]
      [qclauseToQForm (reduceLit C l)] :=
  let kCond := qratExistCond P F l
  have hkCond : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let W := qratUnivSubst P F l
  let C' := reduceLit C l
  have hC' : lcQ 0 (qclauseToQForm C') = true := lcQ_qclauseToQForm C'
  if hkl : k = l then
    let lForm := qratUnivLitForm P F l
    have hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratUnivLitForm P F l)
    let hproj2 : FullGProof [lForm] [.neg kCond] :=
      fullGAndL (qlitToQForm l) (.neg kCond)
        (fullGWeakenL (qlitToQForm l) (lcQ_qlitToQForm l) (fullGAx (.neg kCond) (by simp only [lcQ]; exact hkCond)))
    let d_nk : FullGProof [substOneFVar l.var W (qlitToQForm l)] [.neg kCond] :=
      fullGCutUnary hlF (substLitFromForm l lForm hlF) hproj2
    let d1 : FullGProof [kCond, substOneFVar l.var W (qlitToQForm l)] [.neg kCond, qclauseToQForm C'] :=
      fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qclauseToQForm C') (.neg kCond)
        (fullGWeakenR (qclauseToQForm C') hC'
          (fullGWeakenL kCond hkCond d_nk))
    let d2 : FullGProof [.neg kCond, kCond, substOneFVar l.var W (qlitToQForm l)] [qclauseToQForm C'] :=
      fullGExchangeL (Γ₁ := [.neg kCond]) (Γ₂ := []) (substOneFVar l.var W (qlitToQForm l)) kCond
        (fullGExchangeL (Γ₁ := []) (Γ₂ := [kCond]) (substOneFVar l.var W (qlitToQForm l)) (.neg kCond)
          (fullGWeakenL (substOneFVar l.var W (qlitToQForm l))
            (lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l)) (lcQ_qlitToQForm l))
            (fullGWeakenR (qclauseToQForm C') hC' (fullGNegL kCond (fullGAx kCond hkCond)))))
    fullGCastL (congrArg (fun m => [kCond, substOneFVar l.var W (qlitToQForm m)]) hkl.symm)
      (fullGCut (.neg kCond) (by simp only [lcQ]; exact hkCond) d1 d2)
  else
    have hkv : k.var ≠ l.var := fun heq =>
      (eq_or_eq_qlitNeg_of_var_eq heq).elim hkl fun hknl => hnl (hknl ▸ hk)
    fullGCastL (congrArg (fun x => [kCond, x]) (substOneFVar_qlit_ne W hkv).symm)
      (fullGWeakenL kCond hkCond (injLitToClause C' (mem_reduceLit.mpr ⟨hk, hkl⟩)))

private theorem lemma21InnerLit_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (hnl : qlitNeg l ∉ C) (k : QLit) (hk : k ∈ C) (Q : Nat)
    (hQle : qSize (matrixToQForm F) + C.length + 2 ≤ Q) :
    gDagSize (lemma21InnerLit P F C l hnl k hk) ≤ 400 * Q ^ 2 := by
  have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hkCond := qSize_qratExistCond_le P F l; have hW := qSize_qratUnivSubst_le P F l
  have hlit := qSize_qratUnivLitForm_le P F l
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  dsimp only [lemma21InnerLit]
  by_cases hkl : k = l
  · simp only [hkl, ↓reduceDIte, fullGCastL_size, fullGCut_size, fullGExchangeR_size,
      fullGWeakenR_size, fullGWeakenL_size, fullGExchangeL_size, fullGNegL_size, fullGAx_size]
    have hlF : lcQ 0 (qratUnivLitForm P F l) = true := lcQ_of_isQFree (isQFree_qratUnivLitForm P F l)
    have hkC : lcQ 0 (qratExistCond P F l) = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
    let hproj2 := fullGAndL (qlitToQForm l) (.neg (qratExistCond P F l))
      (fullGWeakenL (qlitToQForm l) (lcQ_qlitToQForm l)
        (fullGAx (.neg (qratExistCond P F l)) (by simp only [lcQ]; exact hkC)))
    have hcu := fullGCutUnary_size hlF (substLitFromForm l (qratUnivLitForm P F l) hlF) hproj2
    have hfr := substLitFromForm_size l (qratUnivLitForm P F l) hlF
    have hp2 : gDagSize hproj2 ≤ 25 * Q + 20 := by
      dsimp only [hproj2]; rw [fullGAndL_size, fullGWeakenL_size, fullGAx_size]
      have := qSize_qlitToQForm_le l; simp only [seqSize, qListSize, qSize]; omega
    have hl0 := qSize_qlitToQForm_le l
    have hsW : qSize (substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm l)) ≤ 6 * Q + 12 :=
      Nat.le_trans (qSize_substOneFVar_le l.var _ (qlitToQForm l))
        (Nat.le_trans (Nat.mul_le_mul hl0 hW) (by omega))
    have hsW' : qSize (substOneFVar l.var (substWitnessOfLit l (qratUnivLitForm P F l)) (qlitToQForm l)) ≤
        6 * Q + 12 := hsW
    dsimp only [hproj2] at hcu hp2 ⊢
    simp only [List.nil_append, List.cons_append, seqSize, qListSize, qSize] at hcu ⊢
    exact Nat.le_trans (by omega : _ ≤ 400 * Q) (Nat.mul_le_mul_left 400 hQ1_2)
  · simp only [hkl, ↓reduceDIte, fullGCastL_size, fullGWeakenL_size]
    have hkv : k.var ≠ l.var := fun heq =>
      (eq_or_eq_qlitNeg_of_var_eq heq).elim hkl fun hknl => hnl (hknl ▸ hk)
    have hi := injLitToClause_size (reduceLit C l) (mem_reduceLit.mpr ⟨hk, hkl⟩)
    have hib : gDagSize (injLitToClause (reduceLit C l) (mem_reduceLit.mpr ⟨hk, hkl⟩)) ≤ 12 * Q ^ 2 :=
      Nat.le_trans hi (mul_lin_lin (by omega : 12 * ((reduceLit C l).length + 2) ≤ 12 * Q)
        (by omega : (reduceLit C l).length + 2 ≤ 1 * Q))
    have hk0 := qSize_qlitToQForm_le k
    simp only [seqSize, qListSize]
    have hlin : qSize (qratExistCond P F l) + qSize (qlitToQForm k) +
        qSize (qclauseToQForm (reduceLit C l)) + 1 ≤ 20 * Q ^ 2 :=
      Nat.le_trans (by omega : _ ≤ 20 * Q) (Nat.mul_le_mul_left 20 hQ1_2)
    have ha := Nat.add_le_add hib hlin; rw [← Nat.add_mul] at ha; omega

private def lemma21InnerBranch (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (hCF : C ∈ F) (hnl : qlitNeg l ∉ C) :
    FullGProof [qratExistCond P F l, substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)]
      [qclauseToQForm (reduceLit C l)] :=
  let kCond := qratExistCond P F l
  have hkC : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let W := qratUnivSubst P F l
  have hW : lcQ 0 W = true := lcQ_of_isQFree (isQFree_qratUnivSubst P F l)
  let C_W := substOneFVar l.var W (qclauseToQForm C)
  have hCW : lcQ 0 C_W = true := lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm C)
  let F_W := substOneFVar l.var W (matrixToQForm F)
  have hFW : lcQ 0 F_W = true := lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm F)
  let d_proj : FullGProof [F_W] [C_W] :=
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W F).symm)
      (fullGConjProjMem (F.map fun c => substOneFVar l.var W (qclauseToQForm c))
        (List.mem_map_of_mem hCF) fun φ hφ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ; exact lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm c))
  let d_clause : FullGProof [kCond, C_W] [qclauseToQForm (reduceLit C l)] :=
    fullGExchangeL (Γ₁ := []) (Γ₂ := []) C_W kCond
      (fullGCastL (congrArg (fun x => [x, kCond]) (substOneFVar_qclauseToQForm l.var W C).symm)
        (fullGDisjLMap (fun k => substOneFVar l.var W (qlitToQForm k))
          (fun γ h => (List.mem_singleton.mp h) ▸ hkC)
          (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm (reduceLit C l))
          C fun k hk =>
            fullGExchangeL (Γ₁ := []) (Γ₂ := []) kCond (substOneFVar l.var W (qlitToQForm k))
              (lemma21InnerLit P F C l hnl k hk)))
  fullGCut C_W hCW
    (fullGWeakenL kCond hkC
      (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qclauseToQForm (reduceLit C l)) C_W
        (fullGWeakenR (qclauseToQForm (reduceLit C l)) (lcQ_qclauseToQForm _) d_proj)))
    (fullGExchangeL (Γ₁ := [C_W]) (Γ₂ := []) F_W kCond
      (fullGExchangeL (Γ₁ := []) (Γ₂ := [kCond]) F_W C_W
        (fullGWeakenL F_W hFW
          (fullGExchangeL (Γ₁ := []) (Γ₂ := []) kCond C_W d_clause))))

private theorem lemma21InnerBranch_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (hCF : C ∈ F) (hnl : qlitNeg l ∉ C) :
    gDagSize (lemma21InnerBranch P F C l hCF hnl) ≤
      10 ^ 4 * (qSize (matrixToQForm F) + C.length + 2) ^ 3 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + 2 ≤ Q →
      gDagSize (lemma21InnerBranch P F C l hCF hnl) ≤ 10 ^ 4 * Q ^ 3 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hFl := matrix_length_le_qSize F; have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_3
  have hkC := qSize_qratExistCond_le P F l; have hW := qSize_qratUnivSubst_le P F l
  have hFW : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 4 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q) (by omega : qSize (qratUnivSubst P F l) ≤ 4 * Q))
  have hCW : qSize (substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm C)) ≤ 12 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by have := qSize_qclauseToQForm_le C; omega : qSize (qclauseToQForm C) ≤ 3 * Q)
        (by omega : qSize (qratUnivSubst P F l) ≤ 4 * Q))
  have hqlFW : qListSize (F.map fun c => substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm c)) ≤
      4 * Q ^ 2 := by
    have heq : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) =
        qListSize (F.map fun c => substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm c)) +
          F.length + 1 := by rw [substOneFVar_matrixToQForm, qSize_qConj, List.length_map]
    omega
  have hqlCW : qListSize (C.map fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) ≤
      12 * Q ^ 2 := by
    have heq : qSize (substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm C)) =
        qListSize (C.map fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) +
          C.length + 1 := by rw [substOneFVar_qclauseToQForm, qSize_qDisj, List.length_map]
    omega
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  dsimp only [lemma21InnerBranch]
  rw [fullGCut_size, fullGWeakenL_size, fullGExchangeR_size, fullGWeakenR_size,
    fullGCastL_size, fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGCastL_size]
  have hφ_lc : ∀ φ ∈ F.map fun c => substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm c),
      lcQ 0 φ = true := by
    intro φ hφ
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
    exact lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l))
      (lcQ_qclauseToQForm c)
  have hproj := fullGConjProjMem_size
    (F.map fun c => substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm c))
    (List.mem_map_of_mem hCF) hφ_lc
  rw [List.length_map] at hproj
  have hin_proj : qListSize (F.map fun c => substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm c)) +
      F.length + 4 ≤ 16 * Q ^ 2 := by
    have hfl4 : F.length + 4 ≤ 4 * Q ^ 2 :=
      Nat.le_trans (by omega : F.length + 4 ≤ 4 * Q)
        (Nat.mul_le_mul_left 4
          (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
    omega
  have hproj_b : gDagSize (fullGConjProjMem
      (F.map fun c => substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm c))
      (List.mem_map_of_mem hCF) hφ_lc) ≤ 64 * Q ^ 3 := by
    have hm := mul_lin_pow (by omega : 4 * (F.length + 1) ≤ 4 * Q) hin_proj
    rw [show 4 * 16 * Q ^ (2 + 1) = 64 * Q ^ 3 from rfl] at hm
    exact Nat.le_trans hproj hm
  have hdisj := fullGDisjLMap_size (fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k))
    (Γ := [qratExistCond P F l]) (Δ := [qclauseToQForm (reduceLit C l)])
    (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_of_isQFree (isQFree_qratExistCond P F l))
    (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm (reduceLit C l))
    C (450 * Q ^ 2)
    (fun k hk => fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qratExistCond P F l)
      (substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) (lemma21InnerLit P F C l hnl k hk))
    fun k hk => by
      rw [fullGExchangeL_size]
      have hl := lemma21InnerLit_size P F C l hnl k hk Q hQle
      have hk0 : qSize (substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) ≤ 6 * Q + 12 :=
        Nat.le_trans (qSize_substOneFVar_le l.var _ _)
          (Nat.le_trans (Nat.mul_le_mul (qSize_qlitToQForm_le k) hW) (by omega))
      simp only [List.nil_append, seqSize, qListSize]
      have hQ1_2 : Q ≤ Q ^ 2 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
      have hlin : qSize (qratExistCond P F l) +
          qSize (substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) +
          qSize (qclauseToQForm (reduceLit C l)) + 1 ≤ 20 * Q ^ 2 :=
        Nat.le_trans (by omega : _ ≤ 20 * Q) (Nat.mul_le_mul_left 20 hQ1_2)
      have ha := Nat.add_le_add hl hlin; rw [← Nat.add_mul] at ha; omega
  have hdisj_b : gDagSize (fullGDisjLMap (fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k))
      (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_of_isQFree (isQFree_qratExistCond P F l))
      (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm (reduceLit C l)) C
      (fun k hk => fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qratExistCond P F l)
        (substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k))
        (lemma21InnerLit P F C l hnl k hk))) ≤ 1000 * Q ^ 3 := by
    have hin : 450 * Q ^ 2 +
        2 * qListSize (C.map fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k)) +
        seqSize [qratExistCond P F l] [qclauseToQForm (reduceLit C l)] + 4 ≤ 500 * Q ^ 2 := by
      simp only [seqSize, qListSize]
      have hQ1_2 : Q ≤ Q ^ 2 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
      have hlin := Nat.le_trans
        (by omega : qSize (qratExistCond P F l) + qSize (qclauseToQForm (reduceLit C l)) + 5 ≤ 16 * Q)
        (Nat.mul_le_mul_left 16 hQ1_2)
      have ha := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (450 * Q ^ 2)) (Nat.mul_le_mul_left 2 hqlCW)) hlin
      rw [← Nat.mul_assoc 2 12, ← Nat.add_mul, ← Nat.add_mul] at ha
      omega
    exact Nat.le_trans hdisj (mul_lin_pow (by omega : C.length + 1 ≤ 2 * Q) hin)
  simp only [List.nil_append, List.cons_append, seqSize, qListSize]
  have hfw3 : 8 * qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 32 * Q ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_left 8 hFW) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 32 hQ2_3)
  have hcw3 : 10 * qSize (substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm C)) ≤ 120 * Q ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_left 10 hCW) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 120 hQ2_3)
  have hlin3 : 10 * qSize (qratExistCond P F l) + 10 * qSize (qclauseToQForm (reduceLit C l)) + 20 ≤
      100 * Q ^ 3 :=
    Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_3)
  have hsum := Nat.add_le_add (Nat.add_le_add hproj_b hdisj_b)
    (Nat.add_le_add (Nat.add_le_add hfw3 hcw3) hlin3)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  refine Nat.le_trans (by omega : _ ≤
    gDagSize (fullGConjProjMem
      (F.map fun c => substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm c))
      (List.mem_map_of_mem hCF) hφ_lc) +
      gDagSize (fullGDisjLMap
        (fun k => substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k))
        (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_of_isQFree (isQFree_qratExistCond P F l))
        (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm (reduceLit C l)) C
        (fun k hk => fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qratExistCond P F l)
          (substOneFVar l.var (qratUnivSubst P F l) (qlitToQForm k))
          (lemma21InnerLit P F C l hnl k hk))) +
      (8 * qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) +
       10 * qSize (substOneFVar l.var (qratUnivSubst P F l) (qclauseToQForm C)) +
       (10 * qSize (qratExistCond P F l) + 10 * qSize (qclauseToQForm (reduceLit C l)) + 20))) ?_
  exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 3) (by decide : 64 + 1000 + 32 + 120 + 100 ≤ 10 ^ 4))

/-- **Chew–Heule `Lemma 21`:** Given `C ∈ F`, `qlitNeg l ∉ C`, and
`hasQRAT P F (reduceLit C l) l H = true`, substituting the universal repair witness
`qratUnivSubst P F l` into `F` yields `[F[W/l.var]] ⊢ [reduceLit C l]` in `FullGProof`. -/
def fullG_lemma21 (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    FullGProof [substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)]
      [qclauseToQForm (reduceLit C l)] :=
  fullGCut (qratExistCond P F l) (lcQ_of_isQFree (isQFree_qratExistCond P F l))
    (lemma21OuterBranch P F C l H hqr) (lemma21InnerBranch P F C l hCF hnl)

/-- Explicit degree-5 polynomial size bound for `fullG_lemma21`. -/
theorem fullG_lemma21_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    gDagSize (fullG_lemma21 P F C l H hCF hnl hqr) ≤
      10 ^ 5 * (qSize (matrixToQForm F) + C.length + totalHints H + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + totalHints H + 2 ≤ Q →
      gDagSize (fullG_lemma21 P F C l H hCF hnl hqr) ≤ 10 ^ 5 * Q ^ 5 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos := qSize_pos (matrixToQForm F); have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ3_5 : Q ^ 3 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 5)
  have hQ2_5 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)) hQ3_5
  have hQ1_5 := Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_5
  dsimp only [fullG_lemma21]; rw [fullGCut_size]
  have ho := Nat.le_trans (lemma21OuterBranch_size P F C l H hqr)
    (Nat.mul_le_mul_left (5 * 10 ^ 4) (Nat.pow_le_pow_left hQle 5))
  have hi := Nat.le_trans (lemma21InnerBranch_size P F C l hCF hnl)
    (Nat.le_trans (Nat.mul_le_mul_left (10 ^ 4) (Nat.pow_le_pow_left (by omega) 3))
      (Nat.mul_le_mul_left (10 ^ 4) hQ3_5))
  have hFW : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 4 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q)
        (by have := qSize_qratUnivSubst_le P F l; omega : qSize (qratUnivSubst P F l) ≤ 4 * Q))
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  simp only [seqSize, qListSize]
  have hfw5 : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 4 * Q ^ 5 :=
    Nat.le_trans hFW (Nat.mul_le_mul_left 4 hQ2_5)
  have hcs5 : qSize (qclauseToQForm (reduceLit C l)) + 1 ≤ 5 * Q ^ 5 :=
    Nat.le_trans (by omega : _ ≤ 5 * Q) (Nat.mul_le_mul_left 5 hQ1_5)
  have hsum := Nat.add_le_add (Nat.add_le_add ho hi) (Nat.add_le_add hfw5 hcs5)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans (by omega) (Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 5) (by decide : 5 * 10 ^ 4 + 10 ^ 4 + 4 + 5 ≤ 10 ^ 5)))

private def qratuBody (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    FullGProof [substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)]
      [matrixToQForm (F ++ [reduceLit C l])] :=
  let W := qratUnivSubst P F l
  have hW : lcQ 0 W = true := lcQ_of_isQFree (isQFree_qratUnivSubst P F l)
  fullGCastR (eq_matrix_conj_local (F ++ [reduceLit C l]))
    (fullGCombineConjAppend qclauseToQForm lcQ_qclauseToQForm
      (lcQ_substOneFVar0 l.var hW (lcQ_matrixToQForm F)) F (reduceLit C l)
      (fullG_lemma22 P F l) (fullG_lemma21 P F C l H hCF hnl hqr))

private theorem qratuBody_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) (Q : Nat)
    (hQle : qSize (matrixToQForm F) + C.length + totalHints H + 2 ≤ Q) :
    gDagSize (qratuBody P F C l H hCF hnl hqr) ≤ 150000 * Q ^ 5 := by
  have hFl := matrix_length_le_qSize F; have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ3_5 : Q ^ 3 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 5)
  have hQ2_5 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)) hQ3_5
  have hW := qSize_qratUnivSubst_le P F l
  have hFW : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 4 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q) (by omega : qSize (qratUnivSubst P F l) ≤ 4 * Q))
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  dsimp only [qratuBody]; rw [fullGCastR_size]
  have hcomb := fullGCombineConjAppend_size qclauseToQForm lcQ_qclauseToQForm
    (lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_qratUnivSubst P F l)) (lcQ_matrixToQForm F))
    F (reduceLit C l) (fullG_lemma22 P F l) (fullG_lemma21 P F C l H hCF hnl hqr)
  have h22 := Nat.le_trans (fullG_lemma22_size P F l)
    (Nat.mul_le_mul_left (10 ^ 4) (Nat.pow_le_pow_left (by omega : qSize (matrixToQForm F) + 2 ≤ Q) 5))
  have h21 := Nat.le_trans (fullG_lemma21_size P F C l H hCF hnl hqr)
    (Nat.mul_le_mul_left (10 ^ 5) (Nat.pow_le_pow_left hQle 5))
  have hqeq : qSize (qConj (F.map qclauseToQForm)) = qSize (matrixToQForm F) := rfl
  rw [hqeq] at hcomb
  have hcomb_b : 20 * (F.length + 2) * (qSize (matrixToQForm F) +
      qSize (qclauseToQForm (reduceLit C l)) +
      qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) + 4) ≤ 400 * Q ^ 5 := by
    have hlin := Nat.le_trans (by omega : qSize (matrixToQForm F) + qSize (qclauseToQForm (reduceLit C l)) + 4 ≤ 6 * Q)
      (Nat.mul_le_mul_left 6 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
    have hin := Nat.add_le_add hlin hFW; rw [← Nat.add_mul] at hin
    have hrew : qSize (matrixToQForm F) + qSize (qclauseToQForm (reduceLit C l)) +
        qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) + 4 =
        (qSize (matrixToQForm F) + qSize (qclauseToQForm (reduceLit C l)) + 4) +
          qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) := by omega
    rw [hrew]
    exact Nat.le_trans (mul_lin_pow (by omega : 20 * (F.length + 2) ≤ 40 * Q) hin)
      (Nat.mul_le_mul_left 400 hQ3_5)
  have hsum := Nat.add_le_add (Nat.add_le_add h22 h21) hcomb_b
  rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans hcomb (Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 5) (by decide : 10 ^ 4 + 10 ^ 5 + 400 ≤ 150000)))

/-- **Chew–Heule `Theorem 2` (`QRATU`, add form):** Over a duplicate-free prefix `P`, any valid
`qratUniv` check derives `[wrapPrefix P (matrixToQForm F)] ⊢ [wrapPrefix P (matrixToQForm (F ++ [reduceLit C l]))]`. -/
def fullG_theorem2_qratu (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    FullGProof [wrapPrefix P (matrixToQForm F)]
      [wrapPrefix P (matrixToQForm (F ++ [reduceLit C l]))] :=
  let r := splitPrefixAt P l.var; let P₁ := r.1; let P₂ := r.2.2
  have hsp : r.2.1 = some .univ ∧ P = P₁ ++ (.univ, l.var) :: P₂ ∧ l.var ∉ prefixVars P₁ :=
    splitPrefixAt_spec P huniv
  have hdisj : l.var ∉ prefixVars P₂ ∧
      ∀ v ∈ prefixVars P₂, ∀ w, levelOf P w < levelOf P l.var → v ≠ w :=
    splitPrefixAt_inner_disjoint hnd huniv
  let W := qratUnivSubst P F l
  let hW_comm : ∀ v ∈ prefixVars P₂, usesVarQ v W = false := fun v hv =>
    usesVarQ_qratUnivSubst_false (fun heq => hdisj.1 (heq ▸ hv)) (hdisj.2 v hv)
  have dP2 : FullGProof [substOneFVar l.var W (wrapPrefix P₂ (matrixToQForm F))]
      [wrapPrefix P₂ (matrixToQForm (F ++ [reduceLit C l]))] :=
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_wrapPrefix_comm hdisj.1 hW_comm (matrixToQForm F)))
      (fullG_lemma12_prefix_mono P₂ (qratuBody P F C l H hCF hnl hqr))
  have dBind : FullGProof [bindQuant .univ l.var (wrapPrefix P₂ (matrixToQForm F))]
      [bindQuant .univ l.var (wrapPrefix P₂ (matrixToQForm (F ++ [reduceLit C l])))] :=
    fullG_all_witness_qf l.var W (isQFree_qratUnivSubst P F l) dP2
      (lcQ_wrapPrefix P₂ (lcQ_matrixToQForm F))
  have hPeqL : [wrapPrefix P₁ (bindQuant .univ l.var (wrapPrefix P₂ (matrixToQForm F)))] =
      [wrapPrefix P (matrixToQForm F)] := by rw [hsp.2.1, wrapPrefix_append]; rfl
  have hPeqR : [wrapPrefix P₁ (bindQuant .univ l.var
      (wrapPrefix P₂ (matrixToQForm (F ++ [reduceLit C l]))))] =
      [wrapPrefix P (matrixToQForm (F ++ [reduceLit C l]))] := by rw [hsp.2.1, wrapPrefix_append]; rfl
  fullGCastL hPeqL (fullGCastR hPeqR (fullG_lemma12_prefix_mono P₁ dBind))

/-- Explicit degree-5 polynomial size bound for `fullG_theorem2_qratu`. -/
theorem fullG_theorem2_qratu_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    gDagSize (fullG_theorem2_qratu P hnd F C l H huniv hCF hnl hqr) ≤
      2 * 10 ^ 5 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat,
      qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem2_qratu P hnd F C l H huniv hCF hnl hqr) ≤ 2 * 10 ^ 5 * Q ^ 5 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos := qSize_pos (matrixToQForm F); have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_5 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3))
    (Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 5))
  have hQ1_5 := Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_5
  have hsp := splitPrefixAt_spec P huniv
  have hPlen : (splitPrefixAt P l.var).1.length + (splitPrefixAt P l.var).2.2.length + 1 = P.length := by
    have := congrArg List.length hsp.2.1; simp only [List.length_append, List.length_cons] at this; omega
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hFC' := qSize_matrix_append_le F (reduceLit C l)
  have hW := qSize_qratUnivSubst_le P F l
  have hFW : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) ≤ 4 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q) (by omega : qSize (qratUnivSubst P F l) ≤ 4 * Q))
  dsimp only [fullG_theorem2_qratu]; rw [fullGCastL_size, fullGCastR_size]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size _ _) ?_
  rw [fullG_all_witness_qf_size, fullGCastL_size]
  have hp2 := fullG_lemma12_prefix_mono_size (splitPrefixAt P l.var).2.2
    (qratuBody P F C l H hCF hnl hqr)
  have hb := qratuBody_size P F C l H hCF hnl hqr Q (by omega)
  have hwrap_p2 : 2 * (splitPrefixAt P l.var).2.2.length *
      (qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) +
        qSize (matrixToQForm (F ++ [reduceLit C l])) +
        2 * (splitPrefixAt P l.var).2.2.length + 1) ≤ 100 * Q ^ 5 := by
    have hlin : qSize (matrixToQForm (F ++ [reduceLit C l])) +
        2 * (splitPrefixAt P l.var).2.2.length + 1 ≤ 6 * Q ^ 2 :=
      Nat.le_trans (by omega : _ ≤ 6 * Q)
        (Nat.mul_le_mul_left 6 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)))
    have hin : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) +
        (qSize (matrixToQForm (F ++ [reduceLit C l])) +
          2 * (splitPrefixAt P l.var).2.2.length + 1) ≤ 10 * Q ^ 2 := by
      have ha := Nat.add_le_add hFW hlin; rw [← Nat.add_mul] at ha; exact ha
    have hrew : qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) +
        qSize (matrixToQForm (F ++ [reduceLit C l])) + 2 * (splitPrefixAt P l.var).2.2.length + 1 =
        qSize (substOneFVar l.var (qratUnivSubst P F l) (matrixToQForm F)) +
          (qSize (matrixToQForm (F ++ [reduceLit C l])) + 2 * (splitPrefixAt P l.var).2.2.length + 1) := by omega
    rw [hrew]
    exact Nat.le_trans (mul_lin_pow (by omega : 2 * (splitPrefixAt P l.var).2.2.length ≤ 2 * Q) hin)
      (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 5)) |> fun hm =>
        Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ 5) (by decide : 20 ≤ 100)))
  have hwrap_p1 : 2 * (splitPrefixAt P l.var).1.length *
      (qSize (bindQuant .univ l.var (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F))) +
        qSize (bindQuant .univ l.var
          (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm (F ++ [reduceLit C l])))) +
        2 * (splitPrefixAt P l.var).1.length + 1) ≤ 40 * Q ^ 5 := by
    simp only [qSize_bindQuant, qSize_wrapPrefix]
    exact Nat.le_trans (mul_lin_lin (by omega : 2 * (splitPrefixAt P l.var).1.length ≤ 2 * Q)
      (by omega : qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 1 +
        (qSize (matrixToQForm (F ++ [reduceLit C l])) + (splitPrefixAt P l.var).2.2.length + 1) +
        2 * (splitPrefixAt P l.var).1.length + 1 ≤ 20 * Q))
      (Nat.mul_le_mul_left 40 hQ2_5)
  simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix] at hwrap_p1 ⊢
  have htail : qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 1 + 0 +
      (qSize (matrixToQForm (F ++ [reduceLit C l])) + (splitPrefixAt P l.var).2.2.length + 0) + 1 +
      (qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 1 + 0 +
        (qSize (matrixToQForm (F ++ [reduceLit C l])) + (splitPrefixAt P l.var).2.2.length + 1 + 0) + 1) ≤
      40 * Q ^ 5 :=
    Nat.le_trans (by omega : _ ≤ 40 * Q) (Nat.mul_le_mul_left 40 hQ1_5)
  have hsum := Nat.add_le_add (Nat.add_le_add hb hwrap_p2) (Nat.add_le_add htail hwrap_p1)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  have hfin := Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 5) (by decide : 150000 + 100 + 40 + 40 ≤ 2 * 10 ^ 5))
  omega

/-- **Chew–Heule `Theorem 2` (`QRATU`, replace form):** Derives
`[wrapPrefix P (matrixToQForm F)] ⊢ [wrapPrefix P (matrixToQForm (F.erase C ++ [reduceLit C l]))]`. -/
def fullG_theorem2_qratu_replace (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    FullGProof [wrapPrefix P (matrixToQForm F)]
      [wrapPrefix P (matrixToQForm (F.erase C ++ [reduceLit C l]))] :=
  fullGCutUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm (F ++ [reduceLit C l])))
    (fullG_theorem2_qratu P hnd F C l H huniv hCF hnl hqr)
    (fullG_theorem1_delete P (F ++ [reduceLit C l]) (F.erase C ++ [reduceLit C l]) fun _ hD =>
      (List.mem_append.mp hD).elim (fun h1 => List.mem_append_left _ (List.mem_of_mem_erase h1))
        (fun h2 => List.mem_append_right _ h2))

/-- Explicit degree-5 polynomial size bound for `fullG_theorem2_qratu_replace`. -/
theorem fullG_theorem2_qratu_replace_size (P : Prefix) (hnd : (prefixVars P).Nodup)
    (F : List QClause) (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hqr : hasQRAT P F (reduceLit C l) l H = true) :
    gDagSize (fullG_theorem2_qratu_replace P hnd F C l H huniv hCF hnl hqr) ≤
      3 * 10 ^ 5 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat,
      qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem2_qratu_replace P hnd F C l H huniv hCF hnl hqr) ≤ 3 * 10 ^ 5 * Q ^ 5 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos := qSize_pos (matrixToQForm F); have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ3_5 : Q ^ 3 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 5)
  have hQ1_5 := Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2))
    (Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)) hQ3_5)
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hFC' := qSize_matrix_append_le F (reduceLit C l)
  have her := qSize_matrix_erase_le F C
  have hFeC' := qSize_matrix_append_le (F.erase C) (reduceLit C l)
  dsimp only [fullG_theorem2_qratu_replace]
  have hdel := fullG_theorem1_delete_size P (F ++ [reduceLit C l]) (F.erase C ++ [reduceLit C l])
    fun _ hD => (List.mem_append.mp hD).elim
      (fun h1 => List.mem_append_left _ (List.mem_of_mem_erase h1))
      (fun h2 => List.mem_append_right _ h2)
  have hcu := fullGCutUnary_size (lcQ_wrapPrefix P (lcQ_matrixToQForm (F ++ [reduceLit C l])))
    (fullG_theorem2_qratu P hnd F C l H huniv hCF hnl hqr)
    (fullG_theorem1_delete P (F ++ [reduceLit C l]) (F.erase C ++ [reduceLit C l]) fun _ hD =>
      (List.mem_append.mp hD).elim (fun h1 => List.mem_append_left _ (List.mem_of_mem_erase h1))
        (fun h2 => List.mem_append_right _ h2))
  have h1 := Nat.le_trans (fullG_theorem2_qratu_size P hnd F C l H huniv hCF hnl hqr)
    (Nat.mul_le_mul_left (2 * 10 ^ 5) (Nat.pow_le_pow_left hQle 5))
  have h2_3 : gDagSize (fullG_theorem1_delete P (F ++ [reduceLit C l]) (F.erase C ++ [reduceLit C l])
      fun _ hD => (List.mem_append.mp hD).elim
        (fun h1 => List.mem_append_left _ (List.mem_of_mem_erase h1))
        (fun h2 => List.mem_append_right _ h2)) ≤ 51200 * Q ^ 3 := by
    have hm := Nat.le_trans hdel
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega :
        qSize (matrixToQForm (F ++ [reduceLit C l])) +
          qSize (matrixToQForm (F.erase C ++ [reduceLit C l])) + P.length + 2 ≤ 8 * Q) 3))
    rw [Nat.mul_pow, show (8 : Nat) ^ 3 = 512 from rfl, ← Nat.mul_assoc] at hm; exact hm
  have h2 := Nat.le_trans h2_3 (Nat.mul_le_mul_left 51200 hQ3_5)
  simp only [qSize_wrapPrefix] at hcu
  have h3 : 5 * (qSize (matrixToQForm F) + P.length + (qSize (matrixToQForm (F ++ [reduceLit C l])) + P.length) +
      (qSize (matrixToQForm (F.erase C ++ [reduceLit C l])) + P.length) + 1) ≤ 100 * Q ^ 5 :=
    Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_5)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3; rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans hcu (Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 5) (by decide : 2 * 10 ^ 5 + 51200 + 100 ≤ 3 * 10 ^ 5)))

/-! ## Section 2: Direct Universal Reduction (`∀-red` / `UR`) in `FullGProof` -/

private theorem usesVarQ_wrapPrefix_false_of_false {v : Nat} {φ : QForm} (h : usesVarQ v φ = false) :
    ∀ P : Prefix, usesVarQ v (wrapPrefix P φ) = false := by
  intro P; rw [usesVarQ_wrapPrefix]; split
  · rfl
  · exact h

/-- Push a clause/formula `B` whose free variables avoid all existential quantifiers of `P`
inside `wrapPrefix P (A.and B)`. Universal variables of `P` may appear freely in `B`. -/
def wrapPrefix_push_conj_unused : (P : Prefix) → (A B : QForm) → lcQ 0 A = true → lcQ 0 B = true →
    (∀ p ∈ P, p.1 = .exist → usesVarQ p.2 B = false) →
    FullGProof [wrapPrefix P A, wrapPrefix P B] [wrapPrefix P (A.and B)]
  | [], A, B, hA, hB, _ =>
      fullGCastL (eq_wrap_nil_pair_local A B)
        (fullGCastR (eq_wrap_nil_single_local (A.and B))
          (fullGAndR A B
            (fullGExchangeL (Γ₁ := []) (Γ₂ := []) B A (fullGWeakenL B hB (fullGAx A hA)))
            (fullGWeakenL A hA (fullGAx B hB))))
  | (.univ, u) :: rest, A, B, hA, hB, hU =>
      let rA := wrapPrefix rest A; let rB := wrapPrefix rest B; let rAB := wrapPrefix rest (A.and B)
      have hrA : lcQ 0 rA = true := lcQ_wrapPrefix rest hA
      have hrB : lcQ 0 rB = true := lcQ_wrapPrefix rest hB
      have hrAB : lcQ 0 rAB = true := lcQ_wrapPrefix rest (by simp only [lcQ, hA, hB, Bool.and_self])
      let ih := wrapPrefix_push_conj_unused rest A B hA hB fun p hp => hU p (List.mem_cons_of_mem _ hp)
      let d1 : FullGProof [bindQuant .univ u rA, rB] [rAB] :=
        fullGCastL (eq_bind_all_pair_local u rA rB)
          (fullGAllL (closeOne 0 u rA) (.fvar u) (isQFree_fvar_local u) (lcQ_closeOne u 0 rA hrA)
            (fullGCastL (congrArg (fun x => [x, rB]) (openQ_closeOne u 0 rA hrA).symm) ih))
      let d2 : FullGProof [bindQuant .univ u rB, bindQuant .univ u rA] [rAB] :=
        fullGCastL (eq_bind_all_pair_local u rB (bindQuant .univ u rA))
          (fullGAllL (closeOne 0 u rB) (.fvar u) (isQFree_fvar_local u) (lcQ_closeOne u 0 rB hrB)
            (fullGCastL (congrArg (fun x => [x, bindQuant .univ u rA]) (openQ_closeOne u 0 rB hrB).symm)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .univ u rA) rB d1)))
      let d3 : FullGProof [bindQuant .univ u rA, bindQuant .univ u rB] [rAB] :=
        fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .univ u rB) (bindQuant .univ u rA) d2
      have hFr : freshForSeq u [bindQuant .univ u rA, bindQuant .univ u rB] [] (closeOne 0 u rAB) = true := by
        have ha : usesVarQ u (bindQuant .univ u rA) = false := by simp [bindQuant, usesVarQ, usesVarQ_closeOne]
        have hb : usesVarQ u (bindQuant .univ u rB) = false := by simp [bindQuant, usesVarQ, usesVarQ_closeOne]
        have hc : usesVarQ u (closeOne 0 u rAB) = false := by simp [usesVarQ_closeOne]
        simp [freshForSeq, ha, hb, hc]
      fullGCastL (eq_wrap_cons_pair_local .univ u rest A B)
        (fullGCastR (eq_wrap_cons_local .univ u rest (A.and B))
          (fullGCastR (eq_bind_univ_local u rAB)
            (fullGAllR (closeOne 0 u rAB) u hFr (lcQ_closeOne u 0 rAB hrAB)
              (fullGCastR (congrArg (fun x => [x]) (openQ_closeOne u 0 rAB hrAB).symm) d3))))
  | (.exist, x) :: rest, A, B, hA, hB, hU =>
      let rA := wrapPrefix rest A; let rB := wrapPrefix rest B; let rAB := wrapPrefix rest (A.and B)
      have hrA : lcQ 0 rA = true := lcQ_wrapPrefix rest hA
      have hrB : lcQ 0 rB = true := lcQ_wrapPrefix rest hB
      have hrAB : lcQ 0 rAB = true := lcQ_wrapPrefix rest (by simp only [lcQ, hA, hB, Bool.and_self])
      have hxB : usesVarQ x B = false := hU (.exist, x) List.mem_cons_self rfl
      have hxrB : usesVarQ x rB = false := usesVarQ_wrapPrefix_false_of_false hxB rest
      let ih := wrapPrefix_push_conj_unused rest A B hA hB fun p hp => hU p (List.mem_cons_of_mem _ hp)
      let d1 : FullGProof [rA, rB] [bindQuant .exist x rAB] :=
        fullGCastR (eq_bind_exist_local x rAB)
          (fullGExR (closeOne 0 x rAB) (.fvar x) (isQFree_fvar_local x) (lcQ_closeOne x 0 rAB hrAB)
            (fullGCastR (congrArg (fun z => [z]) (openQ_closeOne x 0 rAB hrAB).symm) ih))
      have hF1 : freshForSeq x [rB] [bindQuant .exist x rAB] (closeOne 0 x rA) = true := by
        have hc : usesVarQ x (bindQuant .exist x rAB) = false := by simp [bindQuant, usesVarQ, usesVarQ_closeOne]
        have ha : usesVarQ x (closeOne 0 x rA) = false := by simp [usesVarQ_closeOne]
        simp [freshForSeq, hxrB, hc, ha]
      let d2 : FullGProof [bindQuant .exist x rA, rB] [bindQuant .exist x rAB] :=
        fullGCastL (eq_bind_ex_pair_local x rA rB)
          (fullGExL (closeOne 0 x rA) x hF1 (lcQ_closeOne x 0 rA hrA)
            (fullGCastL (congrArg (fun z => [z, rB]) (openQ_closeOne x 0 rA hrA).symm) d1))
      have hF2 : freshForSeq x [bindQuant .exist x rA] [bindQuant .exist x rAB] (closeOne 0 x rB) = true := by
        have ha : usesVarQ x (bindQuant .exist x rA) = false := by simp [bindQuant, usesVarQ, usesVarQ_closeOne]
        have hb : usesVarQ x (bindQuant .exist x rAB) = false := by simp [bindQuant, usesVarQ, usesVarQ_closeOne]
        have hc : usesVarQ x (closeOne 0 x rB) = false := by simp [usesVarQ_closeOne]
        simp [freshForSeq, ha, hb, hc]
      let d3 : FullGProof [bindQuant .exist x rB, bindQuant .exist x rA] [bindQuant .exist x rAB] :=
        fullGCastL (eq_bind_ex_pair_local x rB (bindQuant .exist x rA))
          (fullGExL (closeOne 0 x rB) x hF2 (lcQ_closeOne x 0 rB hrB)
            (fullGCastL (congrArg (fun z => [z, bindQuant .exist x rA]) (openQ_closeOne x 0 rB hrB).symm)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .exist x rA) rB d2)))
      fullGCastL (eq_wrap_cons_pair_local .exist x rest A B)
        (fullGCastR (eq_wrap_cons_local .exist x rest (A.and B))
          (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .exist x rB) (bindQuant .exist x rA) d3))

/-- Linear-in-`|P|` size bound for `wrapPrefix_push_conj_unused`. -/
theorem wrapPrefix_push_conj_unused_size :
    (P : Prefix) → (A B : QForm) → (hA : lcQ 0 A = true) → (hB : lcQ 0 B = true) →
    (hU : ∀ p ∈ P, p.1 = .exist → usesVarQ p.2 B = false) →
    gDagSize (wrapPrefix_push_conj_unused P A B hA hB hU) ≤
      (12 * P.length + 5) * (2 * qSize A + 2 * qSize B + 4 * P.length + 8)
  | [], A, B, hA, hB, _ => by
      dsimp only [wrapPrefix_push_conj_unused]
      rw [fullGCastL_size, fullGCastR_size,
        fullGAndR_size, fullGExchangeL_size, fullGWeakenL_size, fullGAx_size, fullGWeakenL_size, fullGAx_size]
      simp only [List.nil_append, seqSize, qListSize, qSize, List.length_nil]; omega
  | (.univ, u) :: rest, A, B, hA, hB, hU => by
      have ih := wrapPrefix_push_conj_unused_size rest A B hA hB fun p hp => hU p (List.mem_cons_of_mem _ hp)
      dsimp only [wrapPrefix_push_conj_unused]
      rw [fullGCastL_size, fullGCastR_size, fullGCastR_size, fullGAllR_size, fullGCastR_size,
        fullGExchangeL_size, fullGCastL_size, fullGAllL_size, fullGCastL_size, fullGExchangeL_size,
        fullGCastL_size, fullGAllL_size, fullGCastL_size]
      simp only [List.nil_append, seqSize, qListSize, qSize, bindQuant, qSize_closeOne,
        qSize_wrapPrefix, List.length_cons] at ih ⊢
      set S := 2 * qSize A + 2 * qSize B + 4 * (rest.length + 1) + 8
      have hS1 : 2 * qSize A + 2 * qSize B + 4 * rest.length + 8 ≤ S := by dsimp only [S]; omega
      have ih' := Nat.le_trans ih (Nat.mul_le_mul_left (12 * rest.length + 5) hS1)
      have h12 : 12 * (rest.length + 1) + 5 = (12 * rest.length + 5) + 12 := by omega
      rw [h12, Nat.add_mul]; omega
  | (.exist, x) :: rest, A, B, hA, hB, hU => by
      have ih := wrapPrefix_push_conj_unused_size rest A B hA hB fun p hp => hU p (List.mem_cons_of_mem _ hp)
      dsimp only [wrapPrefix_push_conj_unused]
      rw [fullGCastL_size, fullGCastR_size, fullGExchangeL_size,
        fullGCastL_size, fullGExL_size, fullGCastL_size, fullGExchangeL_size,
        fullGCastL_size, fullGExL_size, fullGCastL_size, fullGCastR_size, fullGExR_size, fullGCastR_size]
      simp only [List.nil_append, seqSize, qListSize, qSize, bindQuant, qSize_closeOne,
        qSize_wrapPrefix, List.length_cons] at ih ⊢
      set S := 2 * qSize A + 2 * qSize B + 4 * (rest.length + 1) + 8
      have hS1 : 2 * qSize A + 2 * qSize B + 4 * rest.length + 8 ≤ S := by dsimp only [S]; omega
      have ih' := Nat.le_trans ih (Nat.mul_le_mul_left (12 * rest.length + 5) hS1)
      have h12 : 12 * (rest.length + 1) + 5 = (12 * rest.length + 5) + 12 := by omega
      rw [h12, Nat.add_mul]; omega

private theorem quantOf_and_level_lt_of_mem_inner {P₁ P₂ : Prefix} {q : Quant} {u : Nat}
    (hnd : (prefixVars (P₁ ++ (q, u) :: P₂)).Nodup) {p : Quant × Nat} (hp : p ∈ P₂) :
    quantOf (P₁ ++ (q, u) :: P₂) p.2 = some p.1 ∧
      levelOf (P₁ ++ (q, u) :: P₂) p.2 > levelOf (P₁ ++ (q, u) :: P₂) u := by
  induction P₁ with
  | nil =>
      simp only [List.nil_append] at hnd ⊢
      obtain ⟨hu_not, hnd2⟩ := List.nodup_cons.mp hnd
      have hp_mem : p.2 ∈ prefixVars P₂ := List.mem_map.mpr ⟨p, hp, rfl⟩
      have hpne : p.2 ≠ u := fun h => hu_not (h ▸ hp_mem)
      have hinner : ∀ (R : Prefix) (hr : (prefixVars R).Nodup) {z : Quant × Nat}, z ∈ R →
          quantOf R z.2 = some z.1 := by
        intro R hr z hz
        induction R with
        | nil => cases hz
        | cons hd ts ih =>
            obtain ⟨hd_not, hts⟩ := List.nodup_cons.mp hr
            rcases List.mem_cons.mp hz with rfl | hzm
            · simp [quantOf]
            · have hne : z.2 ≠ hd.2 := fun h => hd_not (h ▸ List.mem_map.mpr ⟨z, hzm, rfl⟩)
              simp only [quantOf, hne, ↓reduceIte]; exact ih hts hzm
      simp only [quantOf, levelOf, hpne, ↓reduceIte]
      exact ⟨hinner P₂ hnd2 hp, by omega⟩
  | cons hd rest ih =>
      simp only [List.cons_append] at hnd ⊢
      obtain ⟨hd_not, hrest⟩ := List.nodup_cons.mp hnd
      have hp_mem : p.2 ∈ prefixVars (rest ++ (q, u) :: P₂) := by
        rw [prefixVars, List.map_append, List.map_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hu_mem : u ∈ prefixVars (rest ++ (q, u) :: P₂) := by
        rw [prefixVars, List.map_append, List.map_cons]
        exact List.mem_append_right _ List.mem_cons_self
      have hpne : p.2 ≠ hd.2 := fun h => hd_not (h ▸ hp_mem)
      have hune : u ≠ hd.2 := fun h => hd_not (h ▸ hu_mem)
      obtain ⟨hq, hlv⟩ := ih hrest
      simp only [quantOf, levelOf, hpne, hune, ↓reduceIte]
      exact ⟨hq, by omega⟩

private def univRedBotLit (C : QClause) (l : QLit) (hnl : qlitNeg l ∉ C) (k : QLit) (hk : k ∈ C) :
    FullGProof [substOneFVar l.var (substWitnessOfLit l .bot) (qlitToQForm k)]
      [qclauseToQForm (reduceLit C l)] :=
  let W₀ := substWitnessOfLit l .bot
  let C' := reduceLit C l
  have hC' : lcQ 0 (qclauseToQForm C') = true := lcQ_qclauseToQForm C'
  if hkl : k = l then
    fullGCastL (congrArg (fun m => [substOneFVar l.var W₀ (qlitToQForm m)]) hkl.symm)
      (fullGCutUnary (by rfl : lcQ 0 .bot = true) (substLitFromForm l .bot rfl)
        (fullGBotL List.mem_cons_self (fun _ h => by rw [List.mem_singleton.mp h]; rfl)
          (fun δ h => (List.mem_singleton.mp h) ▸ hC')))
  else
    have hkv : k.var ≠ l.var := fun heq =>
      (eq_or_eq_qlitNeg_of_var_eq heq).elim hkl fun hknl => hnl (hknl ▸ hk)
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_ne W₀ hkv).symm)
      (injLitToClause C' (mem_reduceLit.mpr ⟨hk, hkl⟩))

private theorem univRedBotLit_size (C : QClause) (l : QLit) (hnl : qlitNeg l ∉ C)
    (k : QLit) (hk : k ∈ C) :
    gDagSize (univRedBotLit C l hnl k hk) ≤ 20 * (C.length + 2) ^ 2 := by
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  have hW₀ : qSize (substWitnessOfLit l .bot) ≤ 2 := qSize_substWitnessOfLit_le l .bot
  dsimp only [univRedBotLit]
  by_cases hkl : k = l
  · simp only [hkl, ↓reduceDIte, fullGCastL_size]
    have hcu := fullGCutUnary_size (by rfl : lcQ 0 .bot = true) (substLitFromForm l .bot rfl)
      (fullGBotL (Γ := [.bot]) (Δ := [qclauseToQForm (reduceLit C l)]) List.mem_cons_self
        (fun _ h => by rw [List.mem_singleton.mp h]; rfl)
        (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm (reduceLit C l)))
    have hfr := substLitFromForm_size l .bot rfl
    rw [fullGBotL_size] at hcu
    have hsL : qSize (substOneFVar l.var (substWitnessOfLit l .bot) (qlitToQForm l)) ≤ 4 :=
      Nat.le_trans (qSize_substOneFVar_le l.var _ _)
        (Nat.le_trans (Nat.mul_le_mul (qSize_qlitToQForm_le l) hW₀) (by omega))
    simp only [seqSize, qListSize, qSize] at hcu hfr ⊢
    have h4 : 4 ≤ (C.length + 2) ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_left (by omega : 2 ≤ C.length + 2) 2)
    have h2 : 2 * (C.length + 2) ≤ (C.length + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [hkl, ↓reduceDIte, fullGCastL_size]
    have hi := injLitToClause_size (reduceLit C l) (mem_reduceLit.mpr ⟨hk, hkl⟩)
    have hle : (reduceLit C l).length + 2 ≤ C.length + 2 := by omega
    have hm : gDagSize (injLitToClause (reduceLit C l) (mem_reduceLit.mpr ⟨hk, hkl⟩)) ≤
        12 * (C.length + 2) ^ 2 := by
      refine Nat.le_trans hi ?_
      rw [Nat.pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 12 hle) hle
    have : 12 * (C.length + 2) ^ 2 ≤ 20 * (C.length + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega

private def univRedBotClause (C : QClause) (l : QLit) (hnl : qlitNeg l ∉ C) :
    FullGProof [substOneFVar l.var (substWitnessOfLit l .bot) (qclauseToQForm C)]
      [qclauseToQForm (reduceLit C l)] :=
  let W₀ := substWitnessOfLit l .bot
  let C' := reduceLit C l
  have hC' : lcQ 0 (qclauseToQForm C') = true := lcQ_qclauseToQForm C'
  fullGCastL (congrArg (fun x => [x]) (substOneFVar_qclauseToQForm l.var W₀ C).symm)
    (fullGDisjLMap (fun k => substOneFVar l.var W₀ (qlitToQForm k))
      (fun _ h => by cases h) (fun δ h => (List.mem_singleton.mp h) ▸ hC') C
      (univRedBotLit C l hnl))

private theorem univRedBotClause_size (C : QClause) (l : QLit) (hnl : qlitNeg l ∉ C) :
    gDagSize (univRedBotClause C l hnl) ≤ 40 * (C.length + 2) ^ 3 := by
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  have hW₀ : qSize (substWitnessOfLit l .bot) ≤ 2 := qSize_substWitnessOfLit_le l .bot
  have hCW : qSize (substOneFVar l.var (substWitnessOfLit l .bot) (qclauseToQForm C)) ≤
      6 * C.length + 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (Nat.le_trans (Nat.mul_le_mul (qSize_qclauseToQForm_le C) hW₀) (by omega))
  have hql : qListSize (C.map fun k => substOneFVar l.var (substWitnessOfLit l .bot) (qlitToQForm k)) ≤
      6 * C.length + 2 := by
    have heq : qSize (substOneFVar l.var (substWitnessOfLit l .bot) (qclauseToQForm C)) =
        qListSize (C.map fun k => substOneFVar l.var (substWitnessOfLit l .bot) (qlitToQForm k)) +
          C.length + 1 := by rw [substOneFVar_qclauseToQForm, qSize_qDisj, List.length_map]
    omega
  dsimp only [univRedBotClause]; rw [fullGCastL_size]
  have hdisj := fullGDisjLMap_size (fun k => substOneFVar l.var (substWitnessOfLit l .bot) (qlitToQForm k))
    (Γ := []) (Δ := [qclauseToQForm (reduceLit C l)])
    (fun _ h => by cases h) (fun δ h => (List.mem_singleton.mp h) ▸ lcQ_qclauseToQForm _)
    C (20 * (C.length + 2) ^ 2) (univRedBotLit C l hnl) (univRedBotLit_size C l hnl)
  have hin : 20 * (C.length + 2) ^ 2 + 2 * qListSize (C.map fun k =>
      substOneFVar l.var (substWitnessOfLit l .bot) (qlitToQForm k)) +
      seqSize [] [qclauseToQForm (reduceLit C l)] + 4 ≤ 40 * (C.length + 2) ^ 2 := by
    simp only [seqSize, qListSize]
    have h2 : C.length + 2 ≤ (C.length + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  calc _
      ≤ (C.length + 1) * (40 * (C.length + 2) ^ 2) := Nat.le_trans hdisj (Nat.mul_le_mul_left _ hin)
    _ ≤ (C.length + 2) * (40 * (C.length + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = 40 * ((C.length + 2) ^ 2 * (C.length + 2)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm (C.length + 2) ((C.length + 2) ^ 2)]
    _ = 40 * (C.length + 2) ^ 3 := rfl

private def splitConjL (F : List QClause) (C' : QClause) :
    FullGProof [(matrixToQForm F).and (qclauseToQForm C')] [matrixToQForm F] :=
  fullGAndL (matrixToQForm F) (qclauseToQForm C')
    (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qclauseToQForm C') (matrixToQForm F)
      (fullGWeakenL (qclauseToQForm C') (lcQ_qclauseToQForm C')
        (fullGAx (matrixToQForm F) (lcQ_matrixToQForm F))))

private theorem splitConjL_size (F : List QClause) (C' : QClause) :
    gDagSize (splitConjL F C') ≤ 8 * (qSize (matrixToQForm F) + qSize (qclauseToQForm C') + 2) := by
  dsimp only [splitConjL]
  rw [fullGAndL_size, fullGExchangeL_size, fullGWeakenL_size, fullGAx_size]
  simp only [List.nil_append, seqSize, qListSize, qSize]; omega

private def splitConjR (F : List QClause) (C' : QClause) :
    FullGProof [(matrixToQForm F).and (qclauseToQForm C')] [qclauseToQForm C'] :=
  fullGAndL (matrixToQForm F) (qclauseToQForm C')
    (fullGWeakenL (matrixToQForm F) (lcQ_matrixToQForm F)
      (fullGAx (qclauseToQForm C') (lcQ_qclauseToQForm C')))

private theorem splitConjR_size (F : List QClause) (C' : QClause) :
    gDagSize (splitConjR F C') ≤ 8 * (qSize (matrixToQForm F) + qSize (qclauseToQForm C') + 2) := by
  dsimp only [splitConjR]
  rw [fullGAndL_size, fullGWeakenL_size, fullGAx_size]
  simp only [seqSize, qListSize, qSize]; omega

private theorem conjSplitAppendH (F : List QClause) (C' : QClause) :
    lcQ 0 ((matrixToQForm F).and (qclauseToQForm C')) = true := by
  simp only [lcQ, lcQ_matrixToQForm, lcQ_qclauseToQForm, Bool.and_self]

private def conjSplitAppendLocal (F : List QClause) (C' : QClause) :
    FullGProof [(matrixToQForm F).and (qclauseToQForm C')] [matrixToQForm (F ++ [C'])] :=
  fullGCastR (eq_matrix_conj_local (F ++ [C']))
    (fullGCombineConjAppend qclauseToQForm lcQ_qclauseToQForm
      (conjSplitAppendH F C') F C' (splitConjL F C') (splitConjR F C'))

private theorem conjSplitAppendLocal_size (F : List QClause) (C' : QClause) :
    gDagSize (conjSplitAppendLocal F C') ≤
      60 * (F.length + 2) * (qSize (matrixToQForm F) + qSize (qclauseToQForm C') + 4) := by
  dsimp only [conjSplitAppendLocal]; rw [fullGCastR_size]
  have hcomb := fullGCombineConjAppend_size qclauseToQForm lcQ_qclauseToQForm
    (conjSplitAppendH F C') F C' (splitConjL F C') (splitConjR F C')
  have hl := splitConjL_size F C'; have hr := splitConjR_size F C'
  have hqeq : qSize (qConj (F.map qclauseToQForm)) = qSize (matrixToQForm F) := rfl
  rw [hqeq] at hcomb
  simp only [qSize] at hcomb
  set S := qSize (matrixToQForm F) + qSize (qclauseToQForm C') + 4
  have hlS : gDagSize (splitConjL F C') ≤ 8 * S := by dsimp only [S] at *; omega
  have hrS : gDagSize (splitConjR F C') ≤ 8 * S := by dsimp only [S] at *; omega
  have h3 : 20 * (F.length + 2) * (qSize (matrixToQForm F) + qSize (qclauseToQForm C') +
      (qSize (matrixToQForm F) + qSize (qclauseToQForm C') + 1) + 4) ≤ 40 * (F.length + 2) * S := by
    have hm := Nat.mul_le_mul_left (20 * (F.length + 2))
      (by dsimp only [S]; omega : qSize (matrixToQForm F) + qSize (qclauseToQForm C') +
        (qSize (matrixToQForm F) + qSize (qclauseToQForm C') + 1) + 4 ≤ 2 * S)
    have hrw : 20 * (F.length + 2) * (2 * S) = 40 * (F.length + 2) * S := by
      rw [← Nat.mul_assoc (20 * (F.length + 2)) 2 S, Nat.mul_right_comm 20 (F.length + 2) 2]
    exact Nat.le_trans hm (Nat.le_of_eq hrw)
  have h12 : 16 * S ≤ 20 * (F.length + 2) * S :=
    Nat.mul_le_mul_right S (by omega : 16 ≤ 20 * (F.length + 2))
  have htot := Nat.le_trans hcomb (Nat.add_le_add (Nat.add_le_add hlS hrS) h3)
  have h16 : 8 * S + 8 * S = 16 * S := by rw [← Nat.add_mul]
  rw [h16] at htot
  have h40 := Nat.add_le_add h12 (Nat.le_refl (40 * (F.length + 2) * S))
  rw [← Nat.add_mul (20 * (F.length + 2)), ← Nat.add_mul 20 40] at h40
  exact Nat.le_trans htot h40

private theorem univRed_unused_inner {P : Prefix} (hnd : (prefixVars P).Nodup)
    {C : QClause} {l : QLit} (huniv : quantOf P l.var = some .univ)
    (hok : univRedOk P C l = true) :
    ∀ p ∈ (splitPrefixAt P l.var).2.2, p.1 = .exist →
      usesVarQ p.2 (qclauseToQForm (reduceLit C l)) = false := by
  intro p hp hpe
  have hsp := splitPrefixAt_spec P huniv
  have hPeq : P = (splitPrefixAt P l.var).1 ++ (.univ, l.var) :: (splitPrefixAt P l.var).2.2 := hsp.2.1
  have hndP : (prefixVars ((splitPrefixAt P l.var).1 ++ (.univ, l.var) :: (splitPrefixAt P l.var).2.2)).Nodup :=
    hPeq ▸ hnd
  obtain ⟨hq, hlv⟩ := quantOf_and_level_lt_of_mem_inner hndP hp
  rw [← hPeq] at hq hlv
  rw [hpe] at hq
  rw [usesVarQ_qclauseToQForm, List.any_eq_false]
  intro k hk hkv
  have hkv' : k.var = p.2 := of_decide_eq_true hkv
  have hkC : k ∈ C := (mem_reduceLit.mp hk).1
  have hk_ok := List.all_eq_true.mp hok k hkC
  rw [hkv', hq] at hk_ok
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hk_ok
  omega

private def fullGCut2to1 {A B M D : QForm}
    (hA : lcQ 0 A = true) (hB : lcQ 0 B = true) (hM : lcQ 0 M = true) (hD : lcQ 0 D = true)
    (d1 : FullGProof [A, B] [M]) (d2 : FullGProof [M] [D]) : FullGProof [A, B] [D] :=
  fullGCut M hM
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) D M (fullGWeakenR D hD d1))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := [B]) A M
      (fullGExchangeL (Γ₁ := [A]) (Γ₂ := []) B M
        (fullGWeakenL A hA (fullGWeakenL B hB d2))))

private theorem fullGCut2to1_size {A B M D : QForm}
    (hA : lcQ 0 A = true) (hB : lcQ 0 B = true) (hM : lcQ 0 M = true) (hD : lcQ 0 D = true)
    (d1 : FullGProof [A, B] [M]) (d2 : FullGProof [M] [D]) :
    gDagSize (fullGCut2to1 hA hB hM hD d1 d2) ≤
      gDagSize d1 + gDagSize d2 + 12 * (qSize A + qSize B + qSize M + qSize D + 2) := by
  dsimp only [fullGCut2to1]
  rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size,
    fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size, fullGWeakenL_size]
  simp only [List.nil_append, List.cons_append, List.append, seqSize, qListSize]
  omega

private def univRedAllRhs (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F)
    (hnl : qlitNeg l ∉ C) :
    FullGProof [bindQuant .univ l.var (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F))]
      [wrapPrefix (splitPrefixAt P l.var).2.2 (qclauseToQForm (reduceLit C l))] :=
  let P₂ := (splitPrefixAt P l.var).2.2
  have hdisj := splitPrefixAt_inner_disjoint hnd huniv
  let C' := reduceLit C l
  let W₀ := substWitnessOfLit l .bot
  have hW₀_qf : IsQFree W₀ = true := isQFree_substWitnessOfLit l rfl
  have hW₀_lc : lcQ 0 W₀ = true := lcQ_of_isQFree hW₀_qf
  have hW₀_comm : ∀ v ∈ prefixVars P₂, usesVarQ v W₀ = false := fun v _ => by
    rw [usesVarQ_substWitnessOfLit]; rfl
  let uF := wrapPrefix P₂ (matrixToQForm F)
  have huF : lcQ 0 uF = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm F)
  let d_bot : FullGProof [substOneFVar l.var W₀ (matrixToQForm F)] [qclauseToQForm C'] :=
    fullGCutUnary (lcQ_substOneFVar0 l.var hW₀_lc (lcQ_qclauseToQForm C))
      (fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W₀ F).symm)
        (fullGConjProjMem (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c))
          (List.mem_map_of_mem hCF) fun φ hφ => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
            exact lcQ_substOneFVar0 l.var hW₀_lc (lcQ_qclauseToQForm c)))
      (univRedBotClause C l hnl)
  let d_p2_rhs : FullGProof [substOneFVar l.var W₀ uF] [wrapPrefix P₂ (qclauseToQForm C')] :=
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_wrapPrefix_comm hdisj.1 hW₀_comm (matrixToQForm F)))
      (fullG_lemma12_prefix_mono P₂ d_bot)
  fullGCastL (eq_bind_univ_local l.var uF)
    (fullGAllL (closeOne 0 l.var uF) W₀ hW₀_qf (lcQ_closeOne l.var 0 uF huF)
      (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne_eq_substOneFVar l.var W₀ 0 uF huF).symm)
        d_p2_rhs))

private theorem univRedAllRhs_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F)
    (hnl : qlitNeg l ∉ C) (Q : Nat)
    (hQle : qSize (matrixToQForm F) + C.length + P.length + 2 ≤ Q) :
    gDagSize (univRedAllRhs P hnd F C l huniv hCF hnl) ≤ 150 * Q ^ 3 := by
  have hFl := matrix_length_le_qSize F; have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_3
  have hsp := splitPrefixAt_spec P huniv
  have hPlen : (splitPrefixAt P l.var).1.length + (splitPrefixAt P l.var).2.2.length + 1 = P.length := by
    have := congrArg List.length hsp.2.1; simp only [List.length_append, List.length_cons] at this; omega
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  let W₀ := substWitnessOfLit l .bot
  have hW₀ : qSize W₀ ≤ 2 := qSize_substWitnessOfLit_le l .bot
  have hFW : qSize (substOneFVar l.var W₀ (matrixToQForm F)) ≤ 2 * Q :=
    Nat.le_trans (qSize_substOneFVar_le l.var W₀ (matrixToQForm F))
      (Nat.le_trans (Nat.mul_le_mul (by omega : qSize (matrixToQForm F) ≤ Q) hW₀) (by omega))
  have hqlFW : qListSize (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c)) ≤ 2 * Q := by
    have heq : qSize (substOneFVar l.var W₀ (matrixToQForm F)) =
        qListSize (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c)) + F.length + 1 := by
      rw [substOneFVar_matrixToQForm, qSize_qConj, List.length_map]
    omega
  dsimp only [univRedAllRhs]
  rw [fullGCastL_size, fullGAllL_size, fullGCastL_size, fullGCastL_size]
  have hp2 := fullG_lemma12_prefix_mono_size (splitPrefixAt P l.var).2.2
    (fullGCutUnary (lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_substWitnessOfLit l rfl))
        (lcQ_qclauseToQForm C))
      (fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W₀ F).symm)
        (fullGConjProjMem (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c))
          (List.mem_map_of_mem hCF) fun φ hφ => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
            exact lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_substWitnessOfLit l rfl))
              (lcQ_qclauseToQForm c)))
      (univRedBotClause C l hnl))
  have hcu := fullGCutUnary_size (lcQ_substOneFVar0 l.var
        (lcQ_of_isQFree (isQFree_substWitnessOfLit l rfl)) (lcQ_qclauseToQForm C))
    (fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W₀ F).symm)
      (fullGConjProjMem (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c))
        (List.mem_map_of_mem hCF) fun φ hφ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
          exact lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_substWitnessOfLit l rfl))
            (lcQ_qclauseToQForm c)))
    (univRedBotClause C l hnl)
  rw [fullGCastL_size] at hcu
  have hproj := fullGConjProjMem_size (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c))
    (List.mem_map_of_mem hCF) fun φ hφ => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
      exact lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_substWitnessOfLit l rfl)) (lcQ_qclauseToQForm c)
  rw [List.length_map] at hproj
  have hproj_b : gDagSize (fullGConjProjMem (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c)) _ _) ≤
      16 * Q ^ 3 :=
    Nat.le_trans (Nat.le_trans hproj (mul_lin_lin (by omega : 4 * (F.length + 1) ≤ 4 * Q)
      (by omega : qListSize (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c)) + F.length + 4 ≤ 4 * Q)))
      (Nat.mul_le_mul_left 16 hQ2_3)
  have hur := Nat.le_trans (univRedBotClause_size C l hnl)
    (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega : C.length + 2 ≤ Q) 3))
  have hCW : qSize (substOneFVar l.var W₀ (qclauseToQForm C)) ≤ 6 * C.length + 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W₀ _)
      (Nat.le_trans (Nat.mul_le_mul (qSize_qclauseToQForm_le C) hW₀) (by omega))
  have hov : 5 * (qSize (substOneFVar l.var W₀ (matrixToQForm F)) +
      qSize (substOneFVar l.var W₀ (qclauseToQForm C)) + qSize (qclauseToQForm (reduceLit C l)) + 1) ≤
      55 * Q ^ 3 :=
    Nat.le_trans (by omega : _ ≤ 55 * Q) (Nat.mul_le_mul_left 55 hQ1_3)
  have hmono2 : 2 * (splitPrefixAt P l.var).2.2.length *
      (qSize (substOneFVar l.var W₀ (matrixToQForm F)) + qSize (qclauseToQForm (reduceLit C l)) +
        2 * (splitPrefixAt P l.var).2.2.length + 1) ≤ 16 * Q ^ 3 :=
    Nat.le_trans (mul_lin_lin (by omega : 2 * (splitPrefixAt P l.var).2.2.length ≤ 2 * Q)
      (by omega : qSize (substOneFVar l.var W₀ (matrixToQForm F)) + qSize (qclauseToQForm (reduceLit C l)) +
        2 * (splitPrefixAt P l.var).2.2.length + 1 ≤ 8 * Q)) (Nat.mul_le_mul_left 16 hQ2_3)
  simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix]
  have hseq : qSize (substOneFVar l.var W₀ (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F))) +
      0 + (qSize (wrapPrefix (splitPrefixAt P l.var).2.2 (qclauseToQForm (reduceLit C l))) + 0) + 1 +
      (qSize (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F)) + 1 + 0 +
        (qSize (wrapPrefix (splitPrefixAt P l.var).2.2 (qclauseToQForm (reduceLit C l))) + 0) + 1) ≤ 10 * Q ^ 3 := by
    simp only [qSize_wrapPrefix]
    have hs := qSize_substOneFVar_le l.var W₀ (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F))
    rw [qSize_wrapPrefix] at hs
    have hFP2 : qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length ≤ Q := by omega
    have hmul : (qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length) * qSize W₀ ≤ 2 * Q := by
      rw [Nat.mul_comm 2 Q]
      exact Nat.mul_le_mul hFP2 hW₀
    have hss : qSize (substOneFVar l.var W₀ (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F))) ≤ 4 * Q :=
      Nat.le_trans hs (by omega)
    exact Nat.le_trans (by omega : _ ≤ 10 * Q) (Nat.mul_le_mul_left 10 hQ1_3)
  have hbot_tot : gDagSize (fullGCutUnary (lcQ_substOneFVar0 l.var
        (lcQ_of_isQFree (isQFree_substWitnessOfLit l rfl)) (lcQ_qclauseToQForm C))
      (fullGCastL (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W₀ F).symm)
        (fullGConjProjMem (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c))
          (List.mem_map_of_mem hCF) fun φ hφ => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
            exact lcQ_substOneFVar0 l.var (lcQ_of_isQFree (isQFree_substWitnessOfLit l rfl))
              (lcQ_qclauseToQForm c)))
      (univRedBotClause C l hnl)) ≤ 111 * Q ^ 3 := by
    have ha := Nat.add_le_add (Nat.add_le_add hproj_b hur) hov
    rw [← Nat.add_mul, ← Nat.add_mul] at ha
    have h111 : (16 + 40 + 55) * Q ^ 3 = 111 * Q ^ 3 := rfl
    rw [h111] at ha
    exact Nat.le_trans hcu ha
  dsimp only [W₀] at hp2 hmono2 hseq hbot_tot
  have hfin := Nat.add_le_add (Nat.add_le_add hbot_tot hmono2) hseq
  rw [← Nat.add_mul, ← Nat.add_mul] at hfin
  omega

private def univRedAllLhs (u : Nat) (uF : QForm) (huF : lcQ 0 uF = true) :
    FullGProof [bindQuant .univ u uF] [uF] :=
  fullGCastL (eq_bind_univ_local u uF)
    (fullGAllL (closeOne 0 u uF) (.fvar u) (isQFree_fvar_local u) (lcQ_closeOne u 0 uF huF)
      (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne u 0 uF huF).symm) (fullGAx uF huF)))

private theorem univRedAllLhs_size (u : Nat) (uF : QForm) (huF : lcQ 0 uF = true) :
    gDagSize (univRedAllLhs u uF huF) ≤ 6 * qSize uF + 10 := by
  dsimp only [univRedAllLhs]
  rw [fullGCastL_size, fullGAllL_size, fullGCastL_size, fullGAx_size]
  simp only [seqSize, qListSize, qSize, qSize_closeOne]
  omega

/-- **Chew–Heule `Theorem 2` (`∀-red` / `UR` direct simulation):** Over a duplicate-free prefix `P`,
any valid `univRed` step derives
`[wrapPrefix P (matrixToQForm F)] ⊢ [wrapPrefix P (matrixToQForm (F ++ [reduceLit C l]))]`
without invoking `QRATU` hints. -/
def fullG_theorem2_univRed (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F)
    (hnl : qlitNeg l ∉ C) (hok : univRedOk P C l = true) :
    FullGProof [wrapPrefix P (matrixToQForm F)]
      [wrapPrefix P (matrixToQForm (F ++ [reduceLit C l]))] :=
  let r := splitPrefixAt P l.var; let P₁ := r.1; let P₂ := r.2.2
  have hsp : r.2.1 = some .univ ∧ P = P₁ ++ (.univ, l.var) :: P₂ ∧ l.var ∉ prefixVars P₁ :=
    splitPrefixAt_spec P huniv
  have hdisj : l.var ∉ prefixVars P₂ ∧
      ∀ v ∈ prefixVars P₂, ∀ w, levelOf P w < levelOf P l.var → v ≠ w :=
    splitPrefixAt_inner_disjoint hnd huniv
  let C' := reduceLit C l
  let uF := wrapPrefix P₂ (matrixToQForm F)
  let uC' := wrapPrefix P₂ (qclauseToQForm C')
  let uFC' := wrapPrefix P₂ (matrixToQForm (F ++ [C']))
  have huF : lcQ 0 uF = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm F)
  have huC' : lcQ 0 uC' = true := lcQ_wrapPrefix P₂ (lcQ_qclauseToQForm C')
  have huFC' : lcQ 0 uFC' = true := lcQ_wrapPrefix P₂ (lcQ_matrixToQForm (F ++ [C']))
  let d_all_rhs : FullGProof [bindQuant .univ l.var uF] [uC'] :=
    univRedAllRhs P hnd F C l huniv hCF hnl
  let d_all_lhs : FullGProof [bindQuant .univ l.var uF] [uF] :=
    univRedAllLhs l.var uF huF
  let uAnd := wrapPrefix P₂ ((matrixToQForm F).and (qclauseToQForm C'))
  have huAnd : lcQ 0 uAnd = true :=
    lcQ_wrapPrefix P₂ (by simp only [lcQ, lcQ_matrixToQForm, lcQ_qclauseToQForm, Bool.and_self])
  let d_push : FullGProof [uF, uC'] [uAnd] :=
    wrapPrefix_push_conj_unused P₂ (matrixToQForm F) (qclauseToQForm C')
      (lcQ_matrixToQForm F) (lcQ_qclauseToQForm C') (univRed_unused_inner hnd huniv hok)
  let d_split : FullGProof [uAnd] [uFC'] := fullG_lemma12_prefix_mono P₂ (conjSplitAppendLocal F C')
  let d_fcp : FullGProof [uF, uC'] [uFC'] :=
    fullGCut2to1 huF huC' huAnd huFC' d_push d_split
  let d_comb1 : FullGProof [bindQuant .univ l.var uF, uC'] [uFC'] :=
    fullGCut uF huF
      (fullGExchangeR (Δ₁ := []) (Δ₂ := []) uFC' uF
        (fullGWeakenR uFC' huFC'
          (fullGExchangeL (Γ₁ := []) (Γ₂ := []) uC' (bindQuant .univ l.var uF)
            (fullGWeakenL uC' huC' d_all_lhs))))
      (fullGExchangeL (Γ₁ := []) (Γ₂ := [uC']) (bindQuant .univ l.var uF) uF
        (fullGWeakenL (bindQuant .univ l.var uF) (lcQ_bindQuant .univ l.var huF) d_fcp))
  let d_p2_full : FullGProof [bindQuant .univ l.var uF] [uFC'] :=
    fullGCut uC' huC'
      (fullGExchangeR (Δ₁ := []) (Δ₂ := []) uFC' uC' (fullGWeakenR uFC' huFC' d_all_rhs))
      (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (bindQuant .univ l.var uF) uC' d_comb1)
  have hFr : freshForSeq l.var [bindQuant .univ l.var uF] [] (closeOne 0 l.var uFC') = true := by
    have ha : usesVarQ l.var (bindQuant .univ l.var uF) = false := by
      simp [bindQuant, usesVarQ, usesVarQ_closeOne]
    have hb : usesVarQ l.var (closeOne 0 l.var uFC') = false := by simp [usesVarQ_closeOne]
    simp [freshForSeq, ha, hb]
  let dBind : FullGProof [bindQuant .univ l.var uF] [bindQuant .univ l.var uFC'] :=
    fullGCastR (eq_bind_univ_local l.var uFC')
      (fullGAllR (closeOne 0 l.var uFC') l.var hFr (lcQ_closeOne l.var 0 uFC' huFC')
        (fullGCastR (congrArg (fun x => [x]) (openQ_closeOne l.var 0 uFC' huFC').symm) d_p2_full))
  have hPeqL : [wrapPrefix P₁ (bindQuant .univ l.var uF)] = [wrapPrefix P (matrixToQForm F)] := by
    rw [hsp.2.1, wrapPrefix_append]; rfl
  have hPeqR : [wrapPrefix P₁ (bindQuant .univ l.var uFC')] =
      [wrapPrefix P (matrixToQForm (F ++ [C']))] := by
    rw [hsp.2.1, wrapPrefix_append]; rfl
  fullGCastL hPeqL (fullGCastR hPeqR (fullG_lemma12_prefix_mono P₁ dBind))

/-- Explicit cubic polynomial size bound for `fullG_theorem2_univRed`. -/
theorem fullG_theorem2_univRed_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F)
    (hnl : qlitNeg l ∉ C) (hok : univRedOk P C l = true) :
    gDagSize (fullG_theorem2_univRed P hnd F C l huniv hCF hnl hok) ≤
      10 ^ 4 * (qSize (matrixToQForm F) + C.length + P.length + 2) ^ 3 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem2_univRed P hnd F C l huniv hCF hnl hok) ≤ 10 ^ 4 * Q ^ 3 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hFl := matrix_length_le_qSize F; have hqF_pos := qSize_pos (matrixToQForm F)
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_3
  have hsp := splitPrefixAt_spec P huniv
  have hPlen : (splitPrefixAt P l.var).1.length + (splitPrefixAt P l.var).2.2.length + 1 = P.length := by
    have := congrArg List.length hsp.2.1; simp only [List.length_append, List.length_cons] at this; omega
  have hC'len : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  have hC's := qSize_qclauseToQForm_le (reduceLit C l)
  have hFC' := qSize_matrix_append_le F (reduceLit C l)
  let W₀ := substWitnessOfLit l .bot
  have hW₀ : qSize W₀ ≤ 2 := qSize_substWitnessOfLit_le l .bot
  have hFW : qSize (substOneFVar l.var W₀ (matrixToQForm F)) ≤ 2 * Q :=
    Nat.le_trans (qSize_substOneFVar_le l.var W₀ (matrixToQForm F))
      (Nat.le_trans (Nat.mul_le_mul (by omega : qSize (matrixToQForm F) ≤ Q) hW₀) (by omega))
  have hqlFW : qListSize (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c)) ≤ 2 * Q := by
    have heq : qSize (substOneFVar l.var W₀ (matrixToQForm F)) =
        qListSize (F.map fun c => substOneFVar l.var W₀ (qclauseToQForm c)) + F.length + 1 := by
      rw [substOneFVar_matrixToQForm, qSize_qConj, List.length_map]
    omega
  dsimp only [fullG_theorem2_univRed]; rw [fullGCastL_size, fullGCastR_size]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size _ _) ?_
  rw [fullGCastR_size, fullGAllR_size, fullGCastR_size, fullGCut_size, fullGExchangeR_size,
    fullGWeakenR_size, fullGExchangeL_size, fullGCut_size, fullGExchangeR_size, fullGWeakenR_size,
    fullGExchangeL_size, fullGWeakenL_size, fullGExchangeL_size, fullGWeakenL_size]
  have hcu_top := fullGCut2to1_size
    (lcQ_wrapPrefix (splitPrefixAt P l.var).2.2 (lcQ_matrixToQForm F))
    (lcQ_wrapPrefix (splitPrefixAt P l.var).2.2 (lcQ_qclauseToQForm (reduceLit C l)))
    (lcQ_wrapPrefix (splitPrefixAt P l.var).2.2
      (by simp only [lcQ, lcQ_matrixToQForm, lcQ_qclauseToQForm, Bool.and_self]))
    (lcQ_wrapPrefix (splitPrefixAt P l.var).2.2 (lcQ_matrixToQForm (F ++ [reduceLit C l])))
    (wrapPrefix_push_conj_unused (splitPrefixAt P l.var).2.2 (matrixToQForm F)
      (qclauseToQForm (reduceLit C l)) (lcQ_matrixToQForm F) (lcQ_qclauseToQForm (reduceLit C l))
      (univRed_unused_inner hnd huniv hok))
    (fullG_lemma12_prefix_mono (splitPrefixAt P l.var).2.2 (conjSplitAppendLocal F (reduceLit C l)))
  have hpush := wrapPrefix_push_conj_unused_size (splitPrefixAt P l.var).2.2 (matrixToQForm F)
    (qclauseToQForm (reduceLit C l)) (lcQ_matrixToQForm F) (lcQ_qclauseToQForm (reduceLit C l))
    (univRed_unused_inner hnd huniv hok)
  have hpush_b : gDagSize (wrapPrefix_push_conj_unused (splitPrefixAt P l.var).2.2 (matrixToQForm F)
      (qclauseToQForm (reduceLit C l)) (lcQ_matrixToQForm F) (lcQ_qclauseToQForm (reduceLit C l))
      (univRed_unused_inner hnd huniv hok)) ≤ 250 * Q ^ 3 :=
    Nat.le_trans (Nat.le_trans hpush (mul_lin_lin
      (by omega : 12 * (splitPrefixAt P l.var).2.2.length + 5 ≤ 16 * Q)
      (by omega : 2 * qSize (matrixToQForm F) + 2 * qSize (qclauseToQForm (reduceLit C l)) +
        4 * (splitPrefixAt P l.var).2.2.length + 8 ≤ 15 * Q)))
      (Nat.le_trans (Nat.mul_le_mul_left 240 hQ2_3)
        (Nat.mul_le_mul_right (Q ^ 3) (by decide : 240 ≤ 250)))
  have hsp2 := fullG_lemma12_prefix_mono_size (splitPrefixAt P l.var).2.2
    (conjSplitAppendLocal F (reduceLit C l))
  have hcsa := conjSplitAppendLocal_size F (reduceLit C l)
  have hsplit_b : gDagSize (fullG_lemma12_prefix_mono (splitPrefixAt P l.var).2.2
      (conjSplitAppendLocal F (reduceLit C l))) ≤ 600 * Q ^ 3 := by
    have hm1 := Nat.le_trans hcsa (mul_lin_lin (by omega : 60 * (F.length + 2) ≤ 60 * Q)
      (by omega : qSize (matrixToQForm F) + qSize (qclauseToQForm (reduceLit C l)) + 4 ≤ 6 * Q))
    have hm2 : 2 * (splitPrefixAt P l.var).2.2.length *
        (qSize ((matrixToQForm F).and (qclauseToQForm (reduceLit C l))) +
          qSize (matrixToQForm (F ++ [reduceLit C l])) +
          2 * (splitPrefixAt P l.var).2.2.length + 1) ≤ 30 * Q ^ 3 := by
      simp only [qSize]
      exact Nat.le_trans (mul_lin_lin (by omega : 2 * (splitPrefixAt P l.var).2.2.length ≤ 2 * Q)
        (by omega : qSize (matrixToQForm F) + qSize (qclauseToQForm (reduceLit C l)) + 1 +
          qSize (matrixToQForm (F ++ [reduceLit C l])) +
          2 * (splitPrefixAt P l.var).2.2.length + 1 ≤ 15 * Q)) (Nat.mul_le_mul_left 30 hQ2_3)
    have hsum := Nat.add_le_add (Nat.le_trans hm1 (Nat.mul_le_mul_left 360 hQ2_3)) hm2
    rw [← Nat.add_mul] at hsum; omega
  have hall_rhs_b := univRedAllRhs_size P hnd F C l huniv hCF hnl Q hQle
  have hall_lhs_b : gDagSize (univRedAllLhs l.var
      (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F))
      (lcQ_wrapPrefix _ (lcQ_matrixToQForm F))) ≤ 20 * Q ^ 3 :=
    Nat.le_trans (univRedAllLhs_size _ _ _) (by simp only [qSize_wrapPrefix]; omega :
      6 * qSize (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F)) + 10 ≤ 20 * Q ^ 3)
  simp only [List.nil_append, seqSize, qListSize, qSize,
    qSize_closeOne, qSize_wrapPrefix] at hcu_top ⊢
  simp only [qSize_bindQuant, qSize_wrapPrefix] at hcu_top ⊢
  have hov_all : 2 * (splitPrefixAt P l.var).1.length *
      (qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 1 +
        (qSize (matrixToQForm (F ++ [reduceLit C l])) + (splitPrefixAt P l.var).2.2.length + 1) +
        2 * (splitPrefixAt P l.var).1.length + 1) ≤ 30 * Q ^ 3 :=
    Nat.le_trans (mul_lin_lin (by omega : 2 * (splitPrefixAt P l.var).1.length ≤ 2 * Q)
      (by omega : qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 1 +
        (qSize (matrixToQForm (F ++ [reduceLit C l])) + (splitPrefixAt P l.var).2.2.length + 1) +
        2 * (splitPrefixAt P l.var).1.length + 1 ≤ 15 * Q)) (Nat.mul_le_mul_left 30 hQ2_3)
  have hrest_lin : 50 * qSize (matrixToQForm F) + 50 * qSize (qclauseToQForm (reduceLit C l)) +
      50 * qSize (matrixToQForm (F ++ [reduceLit C l])) +
      120 * (splitPrefixAt P l.var).2.2.length + 100 ≤ 600 * Q ^ 3 :=
    Nat.le_trans (by omega : _ ≤ 600 * Q) (Nat.mul_le_mul_left 600 hQ1_3)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpush_b hsplit_b)
    (Nat.add_le_add hall_rhs_b hall_lhs_b)) (Nat.add_le_add hov_all hrest_lin)
  have htot : (250 + 600 + (150 + 20) + (30 + 600)) * Q ^ 3 ≤ 10 ^ 4 * Q ^ 3 :=
    Nat.mul_le_mul_right (Q ^ 3) (by decide)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  omega

end PNP.CH22QRAT
