/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH22GQuantifierRulesCore

/-!
# `FullGProof` Simulations of `ATA`/`ATE` and Existential `QRAT` (`CH '22` Theorem 1)

This module extends `PNP.CH22GQuantifierRulesCore` with explicit, polynomially bounded
`FullGProof` derivations for `ATA`/`ATE`, `QRATA`/`QRATE`, and clause deletion/addition
(`SAT 2022` §4 & Appendix A.1; universal `QRATU` and direct `∀-red` follow in
`PNP.CH22GSimulatesQRATUCore`):

1. **Mapped Conjunction/Disjunction Combinators & Unit Propagation (`Lemma 18`, `Section 1`):**
   - `fullGDisjLMap` and `fullGConjRMap` avoid inverting compiled literals or clauses.
   - `fullG_lemma18`: translates any `rupCheck F A hints = true` trace into
     `FullGProof (matrixToQForm F :: A.map qlitToQForm) []` with linear-in-`hints` size.
   - `fullG_atCheck`: derives `FullGProof [matrixToQForm F] [qclauseToQForm C]` from
     `atCheck F C hints = true`.
   - `fullG_matrix_perm`: derives `FullGProof [matrixToQForm M₁] [matrixToQForm M₂]` whenever
     every clause of `M₂` belongs to `M₁`.
2. **Existential `QRAT`, `AT`, and Deletion Simulation (`Lemmas 19–20`, `Theorem 1`, `Section 2`):**
   - Handles `[CH22-E4]` (empty CNF `matrixToQForm [] = .top`, `⊤ ⊢ ⊤`, and empty outer-clause
     sets `⊤`), both literal signs (`substWitnessOfLit`), and arbitrary extra variables (`Lemma 15`).
   - Simulates `ATA`, `QRATA`, `delete`, `ATE`, `QRATE`, and `clauseAdd` in `FullGProof`.
-/

set_option autoImplicit false

namespace PNP.CH22QRAT

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QuantifiedFregeG

/-! ## Section 1: Mapped Combinators, Unit Propagation (`Lemma 18`), and `AT` Checks -/

private theorem eq_disj_map_nil {α : Type} (g : α → QForm) (Γ : List QForm) :
    .bot :: Γ = qDisj (([] : List α).map g) :: Γ := rfl

private theorem eq_disj_map_cons {α : Type} (g : α → QForm) (a : α) (rest : List α)
    (Γ : List QForm) :
    .or (g a) (qDisj (rest.map g)) :: Γ = qDisj ((a :: rest).map g) :: Γ := rfl

/-- Disjunction-left elimination directly over a source list `xs` mapped by `g`. -/
def fullGDisjLMap {α : Type} (g : α → QForm) {Γ Δ : List QForm}
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    (xs : List α) → ((a : α) → a ∈ xs → FullGProof (g a :: Γ) Δ) →
    FullGProof (qDisj (xs.map g) :: Γ) Δ
  | [], _ =>
      fullGCastL (eq_disj_map_nil g Γ)
        (fullGBotL (Γ := .bot :: Γ) List.mem_cons_self
          (fun γ h => (List.mem_cons.mp h).elim (· ▸ rfl) (hΓ γ)) hΔ)
  | a :: rest, h =>
      fullGCastL (eq_disj_map_cons g a rest Γ)
        (fullGOrL (g a) (qDisj (rest.map g)) (h a List.mem_cons_self)
          (fullGDisjLMap g hΓ hΔ rest fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Linear size bound for `fullGDisjLMap`. -/
theorem fullGDisjLMap_size {α : Type} (g : α → QForm) {Γ Δ : List QForm}
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true)
    (xs : List α) (B : Nat) (h : (a : α) → a ∈ xs → FullGProof (g a :: Γ) Δ)
    (hB : ∀ a (ha : a ∈ xs), gDagSize (h a ha) ≤ B) :
    gDagSize (fullGDisjLMap g hΓ hΔ xs h) ≤
      (xs.length + 1) * (B + 2 * qListSize (xs.map g) + seqSize Γ Δ + 4) := by
  induction xs with
  | nil =>
      dsimp only [fullGDisjLMap]
      rw [fullGCastL_size, fullGBotL_size]
      simp only [seqSize, qListSize, qSize, List.map_nil, List.length_nil]
      omega
  | cons a rest ih =>
      have ha := hB a List.mem_cons_self
      have hrest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        (fun b hb => hB b (List.mem_cons_of_mem _ hb))
      have hlen_le : ∀ fs : List QForm, fs.length ≤ qListSize fs := by
        intro fs; induction fs with
        | nil => simp [qListSize]
        | cons f fs ihf => have := qSize_pos f; simp only [qListSize, List.length_cons]; omega
      have hr := hlen_le (rest.map g)
      rw [List.length_map] at hr
      dsimp only [fullGDisjLMap]
      rw [fullGCastL_size, fullGOrL_size]
      simp only [seqSize, qListSize, List.map_cons, qSize, qSize_qDisj, List.length_cons,
        List.length_map] at hrest ⊢
      set S := B + 2 * (qSize (g a) + qListSize (rest.map g)) + (qListSize Γ + qListSize Δ + 1) + 4
      have hSr : B + 2 * qListSize (rest.map g) + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        omega
      have hr' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hSr)
      have hm := Nat.add_le_add ha hr'
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem eq_conj_map_nil {α : Type} (g : α → QForm) (Δ : List QForm) :
    .top :: Δ = qConj (([] : List α).map g) :: Δ := rfl

private theorem eq_conj_map_cons {α : Type} (g : α → QForm) (a : α) (rest : List α)
    (Δ : List QForm) :
    .and (g a) (qConj (rest.map g)) :: Δ = qConj ((a :: rest).map g) :: Δ := rfl

/-- Conjunction-right introduction directly over a source list `xs` mapped by `g`. -/
def fullGConjRMap {α : Type} (g : α → QForm) {Γ Δ : List QForm}
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    (xs : List α) → ((a : α) → a ∈ xs → FullGProof Γ (g a :: Δ)) →
    FullGProof Γ (qConj (xs.map g) :: Δ)
  | [], _ =>
      fullGCastR (eq_conj_map_nil g Δ)
        (fullGTopR (Δ := .top :: Δ) List.mem_cons_self hΓ
          (fun δ h => (List.mem_cons.mp h).elim (· ▸ rfl) (hΔ δ)))
  | a :: rest, h =>
      fullGCastR (eq_conj_map_cons g a rest Δ)
        (fullGAndR (g a) (qConj (rest.map g)) (h a List.mem_cons_self)
          (fullGConjRMap g hΓ hΔ rest fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Linear size bound for `fullGConjRMap`. -/
theorem fullGConjRMap_size {α : Type} (g : α → QForm) {Γ Δ : List QForm}
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true)
    (xs : List α) (B : Nat) (h : (a : α) → a ∈ xs → FullGProof Γ (g a :: Δ))
    (hB : ∀ a (ha : a ∈ xs), gDagSize (h a ha) ≤ B) :
    gDagSize (fullGConjRMap g hΓ hΔ xs h) ≤
      (xs.length + 1) * (B + 2 * qListSize (xs.map g) + seqSize Γ Δ + 4) := by
  induction xs with
  | nil =>
      dsimp only [fullGConjRMap]
      rw [fullGCastR_size, fullGTopR_size]
      simp only [seqSize, qListSize, qSize, List.map_nil, List.length_nil]
      omega
  | cons a rest ih =>
      have ha := hB a List.mem_cons_self
      have hrest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        (fun b hb => hB b (List.mem_cons_of_mem _ hb))
      have hlen_le : ∀ fs : List QForm, fs.length ≤ qListSize fs := by
        intro fs; induction fs with
        | nil => simp [qListSize]
        | cons f fs ihf => have := qSize_pos f; simp only [qListSize, List.length_cons]; omega
      have hr := hlen_le (rest.map g)
      rw [List.length_map] at hr
      dsimp only [fullGConjRMap]
      rw [fullGCastR_size, fullGAndR_size]
      simp only [seqSize, qListSize, List.map_cons, qSize, qSize_qConj, List.length_cons,
        List.length_map] at hrest ⊢
      set S := B + 2 * (qSize (g a) + qListSize (rest.map g)) + (qListSize Γ + qListSize Δ + 1) + 4
      have hSr : B + 2 * qListSize (rest.map g) + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by
        omega
      have hr' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hSr)
      have hm := Nat.add_le_add ha hr'
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem lcQ_fvar (v : Nat) : lcQ 0 (.fvar v) = true := rfl

private theorem eq_lit_pos (v : Nat) :
    ([] ++ [QForm.fvar v, QForm.neg (.fvar v)]) =
      [qlitToQForm ⟨v, true⟩, qlitToQForm (qlitNeg ⟨v, true⟩)] := rfl

private theorem eq_lit_neg (v : Nat) :
    [QForm.neg (.fvar v), QForm.fvar v] =
      [qlitToQForm ⟨v, false⟩, qlitToQForm (qlitNeg ⟨v, false⟩)] := rfl

/-- Derive `[qlitToQForm l, qlitToQForm (qlitNeg l)] ⊢ []` in `FullGProof`. -/
def fullG_lit_neg_unsat : (l : QLit) → FullGProof [qlitToQForm l, qlitToQForm (qlitNeg l)] []
  | ⟨v, true⟩ =>
      fullGCastL (eq_lit_pos v)
        (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (.neg (.fvar v)) (.fvar v)
          (fullGNegL (.fvar v) (fullGAx (.fvar v) (lcQ_fvar v))))
  | ⟨v, false⟩ =>
      fullGCastL (eq_lit_neg v)
        (fullGNegL (.fvar v) (fullGAx (.fvar v) (lcQ_fvar v)))

/-- Constant size bound for `fullG_lit_neg_unsat`. -/
theorem fullG_lit_neg_unsat_size : (l : QLit) → gDagSize (fullG_lit_neg_unsat l) ≤ 18
  | ⟨v, true⟩ => by
      dsimp only [fullG_lit_neg_unsat]
      rw [fullGCastL_size, fullGExchangeL_size, fullGNegL_size, fullGAx_size]
      simp only [seqSize, qListSize, qSize, List.nil_append]
      omega
  | ⟨v, false⟩ => by
      dsimp only [fullG_lit_neg_unsat]
      rw [fullGCastL_size, fullGNegL_size, fullGAx_size]
      simp only [seqSize, qListSize, qSize]
      omega

/-- Derive `[] ⊢ [qlitToQForm l, qlitToQForm (qlitNeg l)]` in `FullGProof`. -/
def fullG_lit_neg_taut : (l : QLit) → FullGProof [] [qlitToQForm l, qlitToQForm (qlitNeg l)]
  | ⟨v, true⟩ =>
      fullGCastR (eq_lit_pos v)
        (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (.neg (.fvar v)) (.fvar v)
          (fullGNegR (.fvar v) (fullGAx (.fvar v) (lcQ_fvar v))))
  | ⟨v, false⟩ =>
      fullGCastR (eq_lit_neg v)
        (fullGNegR (.fvar v) (fullGAx (.fvar v) (lcQ_fvar v)))

/-- Constant size bound for `fullG_lit_neg_taut`. -/
theorem fullG_lit_neg_taut_size : (l : QLit) → gDagSize (fullG_lit_neg_taut l) ≤ 18
  | ⟨v, true⟩ => by
      dsimp only [fullG_lit_neg_taut]
      rw [fullGCastR_size, fullGExchangeR_size, fullGNegR_size, fullGAx_size]
      simp only [seqSize, qListSize, qSize, List.nil_append]
      omega
  | ⟨v, false⟩ => by
      dsimp only [fullG_lit_neg_taut]
      rw [fullGCastR_size, fullGNegR_size, fullGAx_size]
      simp only [seqSize, qListSize, qSize]
      omega

private theorem all_lcQ_trail (A : List QLit) :
    ∀ γ ∈ A.map qlitToQForm, lcQ 0 γ = true := by
  intro γ h
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  exact lcQ_qlitToQForm k

/-- Every compiled clause of `F` is locally closed (`lcQ 0`). -/
theorem all_lcQ_matrix (F : List QClause) :
    ∀ φ ∈ F.map qclauseToQForm, lcQ 0 φ = true := by
  intro φ hφ; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ; exact lcQ_qclauseToQForm c

private theorem qClause_length_le_qSize (c : QClause) : c.length ≤ qSize (qclauseToQForm c) := by
  induction c with
  | nil => simp [qclauseToQForm, qDisj, qSize]
  | cons l ls ih =>
      have hl := qSize_pos (qlitToQForm l)
      simp only [qclauseToQForm, List.map_cons, qDisj, qSize, List.length_cons] at ih ⊢
      omega

private theorem qClause_length_le_matrixSize {c : QClause} {F : List QClause} (hc : c ∈ F) :
    c.length ≤ qSize (matrixToQForm F) := by
  have h1 := qClause_length_le_qSize c
  have h2 := qSize_le_qListSize_of_mem (List.mem_map_of_mem (f := qclauseToQForm) hc)
  have h3 : qListSize (F.map qclauseToQForm) ≤ qSize (matrixToQForm F) := by
    simp only [matrixToQForm, qSize_qConj]
    omega
  omega

private theorem qListSize_le_two_of_le2 {Δ : List QForm} (h : ∀ δ ∈ Δ, qSize δ ≤ 2) :
    qListSize Δ ≤ 2 * Δ.length := by
  induction Δ with
  | nil => simp [qListSize]
  | cons d ds ih =>
      have hd := h d List.mem_cons_self
      have hds := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [qListSize, List.length_cons]; omega

private def rupUnitBranch (A : List QLit) (D : QClause) (Δ : List QForm)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true)
    (hm_proof : ∀ (k : QLit), k ∈ D → litFalsified A k = false →
      FullGProof (qlitToQForm k :: A.map qlitToQForm) Δ) :
    FullGProof (qclauseToQForm D :: A.map qlitToQForm) Δ :=
  fullGDisjLMap qlitToQForm (all_lcQ_trail A) hΔ D fun k hkD =>
    if hd : litFalsified A k = true then
      have hmem : qlitToQForm (qlitNeg k) ∈ qlitToQForm k :: A.map qlitToQForm :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem (of_decide_eq_true hd))
      fullGStruct
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact List.mem_cons_self
          · exact hmem)
        (fun _ hg => by cases hg)
        (fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_qlitToQForm k) (all_lcQ_trail A γ))
        hΔ (fullG_lit_neg_unsat k)
    else
      hm_proof k hkD (Bool.eq_false_iff.mpr hd)

private theorem rupUnitBranch_size (A : List QLit) (D : QClause) (Δ : List QForm)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true)
    (hm_proof : ∀ (k : QLit), k ∈ D → litFalsified A k = false →
      FullGProof (qlitToQForm k :: A.map qlitToQForm) Δ)
    (Bm : Nat) (hBm : ∀ k hk hfl, gDagSize (hm_proof k hk hfl) ≤ Bm)
    (hΔ0 : ∀ δ ∈ Δ, qSize δ ≤ 2) :
    gDagSize (rupUnitBranch A D Δ hΔ hm_proof) ≤
      (D.length + 1) *
        (Bm + 4 * (A.length + Δ.length + 6) * (3 * A.length + 2 * Δ.length + 14) +
          7 * D.length + 2 * A.length + 2 * Δ.length + 28) := by
  dsimp only [rupUnitBranch]
  have hΔs := qListSize_le_two_of_le2 hΔ0
  refine Nat.le_trans (fullGDisjLMap_size qlitToQForm (all_lcQ_trail A) hΔ D
    (Bm + 4 * (A.length + Δ.length + 6) * (3 * A.length + 2 * Δ.length + 14) + 18) _ ?_) ?_
  · intro k hkD
    split
    · rename_i hfl
      have hst := fullGStruct_size
        (Γ := [qlitToQForm k, qlitToQForm (qlitNeg k)])
        (Γ' := qlitToQForm k :: A.map qlitToQForm)
        (Δ := []) (Δ' := Δ)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (of_decide_eq_true hfl)))
        (fun _ hg => by cases hg)
        (fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_qlitToQForm k) (all_lcQ_trail A γ))
        hΔ (fullG_lit_neg_unsat k)
      have hu := fullG_lit_neg_unsat_size k
      have hk1 := qSize_qlitToQForm_le k
      have hk2 := qSize_qlitToQForm_le (qlitNeg k)
      have hA := qListSize_map_qlitToQForm_le A
      simp only [List.length_cons, List.length_nil, List.length_map, qListSize, Nat.add_zero]
        at hst
      have hm1 : 2 + (A.length + 1) + 0 + Δ.length + 1 ≤ A.length + Δ.length + 6 := by omega
      have hm2 : qSize (qlitToQForm k) + qSize (qlitToQForm (qlitNeg k)) +
          (qSize (qlitToQForm k) + qListSize (A.map qlitToQForm)) + 0 + qListSize Δ + 2 + 0 + 4 ≤
          3 * A.length + 2 * Δ.length + 14 := by omega
      have hmul := Nat.le_trans hst
        (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm1) hm2) _)
      omega
    · rename_i hnfl
      exact Nat.le_trans (hBm k hkD (Bool.eq_false_iff.mpr hnfl)) (by omega)
  · have hD := qListSize_map_qlitToQForm_le D
    have hA := qListSize_map_qlitToQForm_le A
    simp only [seqSize]
    exact Nat.mul_le_mul_left (D.length + 1) (by omega)

private theorem eq_matrix_conj_L (F : List QClause) :
    [qConj (F.map qclauseToQForm)] = [matrixToQForm F] := rfl

private def stepRupLeft (F : List QClause) (A : List QLit) (D : QClause) (Δ : List QForm)
    (hD : D ∈ F) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    FullGProof (matrixToQForm F :: A.map qlitToQForm) (qclauseToQForm D :: Δ) :=
  have hproj := fullGCastL (eq_matrix_conj_L F)
    (fullGConjProjMem (F.map qclauseToQForm) (List.mem_map_of_mem hD) (all_lcQ_matrix F))
  fullGStruct
    (fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self)
    (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_cons_self)
    (fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_matrixToQForm F) (all_lcQ_trail A γ))
    (fun δ h => (List.mem_cons.mp h).elim (· ▸ lcQ_qclauseToQForm D) (hΔ δ))
    hproj

private theorem stepRupLeft_size (F : List QClause) (A : List QLit) (D : QClause) (Δ : List QForm)
    (hD : D ∈ F) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) (hΔs : qListSize Δ ≤ 2 * Δ.length) :
    gDagSize (stepRupLeft F A D Δ hD hΔ) ≤
      8 * ((F.length + A.length + Δ.length + 6) *
        (5 * qSize (matrixToQForm F) + 6 * A.length + 6 * Δ.length + F.length + 10)) := by
  dsimp only [stepRupLeft]
  refine Nat.le_trans (fullGStruct_size _ _ _ _ _) ?_
  rw [fullGCastL_size]
  have hproj := fullGConjProjMem_size (F.map qclauseToQForm) (List.mem_map_of_mem hD)
    (all_lcQ_matrix F)
  rw [List.length_map] at hproj
  have hDF : qSize (qclauseToQForm D) ≤ qListSize (F.map qclauseToQForm) :=
    qSize_le_qListSize_of_mem (List.mem_map_of_mem hD)
  have hqF : qSize (matrixToQForm F) = qListSize (F.map qclauseToQForm) + F.length + 1 := by
    simp only [matrixToQForm, qSize_qConj, List.length_map]
  have hA := qListSize_map_qlitToQForm_le A
  set K := F.length + A.length + Δ.length + 6
  set S := 5 * qSize (matrixToQForm F) + 6 * A.length + 6 * Δ.length + F.length + 10
  have hK1 : F.length + 1 ≤ K := by dsimp only [K]; omega
  have hS1 : qListSize (F.map qclauseToQForm) + F.length + 4 ≤ S := by
    dsimp only [S]; omega
  have hp' : 4 * (F.length + 1) * (qListSize (F.map qclauseToQForm) + F.length + 4) ≤ 4 * (K * S) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hK1) hS1
  have hK2 : [matrixToQForm F].length + (matrixToQForm F :: A.map qlitToQForm).length +
      [qclauseToQForm D].length + (qclauseToQForm D :: Δ).length + 1 ≤ K := by
    simp only [List.length_cons, List.length_nil, List.length_map]; dsimp only [K]; omega
  have hS2 : qListSize [matrixToQForm F] + qListSize (matrixToQForm F :: A.map qlitToQForm) +
      qListSize [qclauseToQForm D] + qListSize (qclauseToQForm D :: Δ) +
      [matrixToQForm F].length + [qclauseToQForm D].length + 4 ≤ S := by
    simp only [qListSize, List.length_cons, List.length_nil]; dsimp only [S]; omega
  have hs2 : 4 * ([matrixToQForm F].length + (matrixToQForm F :: A.map qlitToQForm).length +
      [qclauseToQForm D].length + (qclauseToQForm D :: Δ).length + 1) *
      (qListSize [matrixToQForm F] + qListSize (matrixToQForm F :: A.map qlitToQForm) +
        qListSize [qclauseToQForm D] + qListSize (qclauseToQForm D :: Δ) +
        [matrixToQForm F].length + [qclauseToQForm D].length + 4) ≤ 4 * (K * S) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hK2) hS2
  omega

private def stepRupMatrix (F : List QClause) (A : List QLit) (D : QClause) (Δ : List QForm)
    (hD : D ∈ F) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true)
    (dD : FullGProof (qclauseToQForm D :: A.map qlitToQForm) Δ) :
    FullGProof (matrixToQForm F :: A.map qlitToQForm) Δ :=
  have h1 := stepRupLeft F A D Δ hD hΔ
  have h2 := fullGExchangeL (Γ₁ := []) (Γ₂ := A.map qlitToQForm)
    (matrixToQForm F) (qclauseToQForm D)
    (fullGWeakenL (matrixToQForm F) (lcQ_matrixToQForm F) dD)
  fullGCut (qclauseToQForm D) (lcQ_qclauseToQForm D) h1 h2

private theorem stepRupMatrix_size (F : List QClause) (A : List QLit) (D : QClause)
    (Δ : List QForm) (hD : D ∈ F) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true)
    (dD : FullGProof (qclauseToQForm D :: A.map qlitToQForm) Δ)
    (hΔs : qListSize Δ ≤ 2 * Δ.length) :
    gDagSize (stepRupMatrix F A D Δ hD hΔ dD) ≤
      gDagSize dD + 16 * (F.length + A.length + Δ.length + 6) *
        (5 * qSize (matrixToQForm F) + 6 * A.length + 6 * Δ.length + F.length + 10) := by
  dsimp only [stepRupMatrix]
  rw [fullGCut_size, fullGExchangeL_size, fullGWeakenL_size]
  have h1 := stepRupLeft_size F A D Δ hD hΔ hΔs
  have hDF : qSize (qclauseToQForm D) ≤ qListSize (F.map qclauseToQForm) :=
    qSize_le_qListSize_of_mem (List.mem_map_of_mem hD)
  have hqF : qSize (matrixToQForm F) = qListSize (F.map qclauseToQForm) + F.length + 1 := by
    simp only [matrixToQForm, qSize_qConj, List.length_map]
  have hA := qListSize_map_qlitToQForm_le A
  set K := F.length + A.length + Δ.length + 6
  set S := 5 * qSize (matrixToQForm F) + 6 * A.length + 6 * Δ.length + F.length + 10
  simp only [seqSize, qListSize, List.nil_append]
  have hex : (qSize (matrixToQForm F) + (qSize (qclauseToQForm D) + qListSize (A.map qlitToQForm)) +
      qListSize Δ + 1) +
      (qSize (qclauseToQForm D) + (qSize (matrixToQForm F) + qListSize (A.map qlitToQForm)) +
      qListSize Δ + 1) +
      (qSize (matrixToQForm F) + qListSize (A.map qlitToQForm) + qListSize Δ + 1) ≤ 8 * S := by
    dsimp only [S]; omega
  have hS_K : 8 * S ≤ 8 * (K * S) :=
    Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left S (by dsimp only [K]; omega))
  rw [Nat.mul_assoc]
  omega

/-- Per-hint DAG size step budget for `fullG_lemma18`. -/
def rupStepBudget (F : List QClause) (nA : Nat) : Nat :=
  16 * (F.length + nA + 7) * (5 * qSize (matrixToQForm F) + 6 * nA + F.length + 16) +
    (qSize (matrixToQForm F) + 1) *
      (4 * (nA + 7) * (3 * nA + 16) + 7 * qSize (matrixToQForm F) + 4 * nA + 36) +
    3 * (qSize (matrixToQForm F) + 2 * nA + 8)

private theorem rupStepBudget_mono (F : List QClause) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    rupStepBudget F n₁ ≤ rupStepBudget F n₂ := by
  simp only [rupStepBudget]
  have h1 : 16 * (F.length + n₁ + 7) ≤ 16 * (F.length + n₂ + 7) := by omega
  have h2 : 5 * qSize (matrixToQForm F) + 6 * n₁ + F.length + 16 ≤
      5 * qSize (matrixToQForm F) + 6 * n₂ + F.length + 16 := by omega
  have hm1 := Nat.mul_le_mul h1 h2
  have h3 : 4 * (n₁ + 7) ≤ 4 * (n₂ + 7) := by omega
  have h4 : 3 * n₁ + 16 ≤ 3 * n₂ + 16 := by omega
  have hm_prod := Nat.mul_le_mul h3 h4
  have hmid : 4 * (n₁ + 7) * (3 * n₁ + 16) + 7 * qSize (matrixToQForm F) + 4 * n₁ + 36 ≤
      4 * (n₂ + 7) * (3 * n₂ + 16) + 7 * qSize (matrixToQForm F) + 4 * n₂ + 36 := by
    omega
  have hm2 := Nat.mul_le_mul_left (qSize (matrixToQForm F) + 1) hmid
  exact Nat.add_le_add (Nat.add_le_add hm1 hm2) (by omega)

private def rupConsLeaf (A : List QLit) (D : QClause) (m : QLit) (ks : List QLit)
    (hfl : D.filter (fun k => !litFalsified A k) = m :: ks)
    (hall : ks.all (fun k' => decide (k' = m)) = true) :
    FullGProof (qclauseToQForm D :: A.map qlitToQForm) [qlitToQForm m] :=
  rupUnitBranch A D [qlitToQForm m]
    (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact lcQ_qlitToQForm m)
    (fun k hkD hfk =>
      have hmem : k ∈ D.filter (fun k => !litFalsified A k) :=
        List.mem_filter.mpr ⟨hkD, by simp [hfk]⟩
      have hkm : k = m := by
        rw [hfl] at hmem
        rcases List.mem_cons.mp hmem with rfl | hks
        · rfl
        · exact of_decide_eq_true (List.all_eq_true.mp hall k hks)
      have hmemΔ : qlitToQForm k ∈ [qlitToQForm m] := by
        rw [hkm]; exact List.mem_cons_self
      fullGAxMem (qlitToQForm k) List.mem_cons_self hmemΔ
        (fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_qlitToQForm k) (all_lcQ_trail A γ))
        (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact lcQ_qlitToQForm m))

private theorem rupConsLeaf_size (A : List QLit) (D : QClause) (m : QLit) (ks : List QLit)
    (hfl : D.filter (fun k => !litFalsified A k) = m :: ks)
    (hall : ks.all (fun k' => decide (k' = m)) = true) :
    gDagSize (rupConsLeaf A D m ks hfl hall) ≤
      (D.length + 1) *
        ((2 * A.length + 5) + 4 * (A.length + 1 + 6) * (3 * A.length + 2 * 1 + 14) +
          7 * D.length + 2 * A.length + 2 * 1 + 28) := by
  dsimp only [rupConsLeaf]
  have hu := rupUnitBranch_size A D [qlitToQForm m]
    (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact lcQ_qlitToQForm m)
    (fun k hkD hfk =>
      have hmem : k ∈ D.filter (fun k => !litFalsified A k) :=
        List.mem_filter.mpr ⟨hkD, by simp [hfk]⟩
      have hkm : k = m := by
        rw [hfl] at hmem
        rcases List.mem_cons.mp hmem with rfl | hks
        · rfl
        · exact of_decide_eq_true (List.all_eq_true.mp hall k hks)
      have hmemΔ : qlitToQForm k ∈ [qlitToQForm m] := by
        rw [hkm]; exact List.mem_cons_self
      fullGAxMem (qlitToQForm k) List.mem_cons_self hmemΔ
        (fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_qlitToQForm k) (all_lcQ_trail A γ))
        (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact lcQ_qlitToQForm m))
    (2 * A.length + 5)
    (fun k hkD hfk => by
      rw [fullGAxMem_size]
      have hmem : k ∈ D.filter (fun k => !litFalsified A k) :=
        List.mem_filter.mpr ⟨hkD, by simp [hfk]⟩
      have hkm : k = m := by
        rw [hfl] at hmem
        rcases List.mem_cons.mp hmem with rfl | hks
        · rfl
        · exact of_decide_eq_true (List.all_eq_true.mp hall k hks)
      have hk1 := qSize_qlitToQForm_le k
      have hm1 := qSize_qlitToQForm_le m
      have hA := qListSize_map_qlitToQForm_le A
      simp only [seqSize, qListSize]; omega)
    (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact qSize_qlitToQForm_le m)
  simp only [List.length_cons, List.length_nil] at hu
  exact hu

private def rupConsStep (F : List QClause) (A : List QLit) (D : QClause) (hD : D ∈ F)
    (m : QLit) (ks : List QLit) (hfl : D.filter (fun k => !litFalsified A k) = m :: ks)
    (hall : ks.all (fun k' => decide (k' = m)) = true)
    (ih : FullGProof (matrixToQForm F :: (m :: A).map qlitToQForm) []) :
    FullGProof (matrixToQForm F :: A.map qlitToQForm) [] :=
  have d1 := stepRupMatrix F A D [qlitToQForm m] hD
    (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact lcQ_qlitToQForm m)
    (rupConsLeaf A D m ks hfl hall)
  have d2 := fullGExchangeL (Γ₁ := []) (Γ₂ := A.map qlitToQForm)
    (matrixToQForm F) (qlitToQForm m) ih
  fullGCut (qlitToQForm m) (lcQ_qlitToQForm m) d1 d2

private theorem rupConsStep_size (F : List QClause) (A : List QLit) (D : QClause) (hD : D ∈ F)
    (m : QLit) (ks : List QLit) (hfl : D.filter (fun k => !litFalsified A k) = m :: ks)
    (hall : ks.all (fun k' => decide (k' = m)) = true)
    (ih : FullGProof (matrixToQForm F :: (m :: A).map qlitToQForm) []) :
    gDagSize (rupConsStep F A D hD m ks hfl hall ih) ≤
      gDagSize ih +
        (16 * (F.length + A.length + 1 + 6) *
          (5 * qSize (matrixToQForm F) + 6 * A.length + 6 * 1 + F.length + 10) +
         (D.length + 1) *
          ((2 * A.length + 5) + 4 * (A.length + 1 + 6) * (3 * A.length + 2 * 1 + 14) +
            7 * D.length + 2 * A.length + 2 * 1 + 28) +
         3 * (qSize (matrixToQForm F) + 2 * A.length + 6)) := by
  dsimp only [rupConsStep]
  rw [fullGCut_size, fullGExchangeL_size]
  have hs1 := stepRupMatrix_size F A D [qlitToQForm m] hD
    (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact lcQ_qlitToQForm m)
    (rupConsLeaf A D m ks hfl hall)
    (qListSize_le_two_of_le2 fun δ hδ => by
      rw [List.mem_singleton.mp hδ]; exact qSize_qlitToQForm_le m)
  have hu1 := rupConsLeaf_size A D m ks hfl hall
  have hm1 := qSize_qlitToQForm_le m
  have hA := qListSize_map_qlitToQForm_le A
  simp only [seqSize, qListSize, List.length_cons, List.length_nil, Nat.zero_add,
    List.nil_append] at hs1 ⊢
  omega

/-- **Chew–Heule `Lemma 18`:** Any valid `rupCheck F A hints = true` trace compiles into
`FullGProof (matrixToQForm F :: A.map qlitToQForm) []` with size polynomial in `hints.length`,
`qSize (matrixToQForm F)`, and `A.length`. -/
def fullG_lemma18 (F : List QClause) : (A : List QLit) → (hints : List QClause) →
    rupCheck F A hints = true → FullGProof (matrixToQForm F :: A.map qlitToQForm) []
  | _, [], h => False.elim (Bool.false_ne_true h)
  | A, D :: hs, h =>
      have hD : D ∈ F := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      have hm : (match D.filter (fun k => !litFalsified A k) with
          | [] => true
          | k :: ks => ks.all (fun k' => decide (k' = k)) && rupCheck F (k :: A) hs) = true :=
        (Bool.and_eq_true_iff.mp h).2
      match hfl : D.filter (fun k => !litFalsified A k) with
      | [] =>
          have hnil : ∀ k ∈ D, litFalsified A k = true := by
            intro k hkD
            by_contra hnf
            have hmem : k ∈ D.filter (fun k => !litFalsified A k) :=
              List.mem_filter.mpr ⟨hkD, by rw [Bool.not_eq_true] at hnf; simp [hnf]⟩
            rw [hfl] at hmem
            cases hmem
          have dD := rupUnitBranch A D [] (fun _ h => by cases h)
            (fun k hk hfk => False.elim (by rw [hnil k hk] at hfk; cases hfk))
          stepRupMatrix F A D [] hD (fun _ h => by cases h) dD
      | m :: ks =>
          have hm' : ks.all (fun k' => decide (k' = m)) = true ∧
              rupCheck F (m :: A) hs = true := by
            rw [hfl] at hm
            exact Bool.and_eq_true_iff.mp hm
          rupConsStep F A D hD m ks hfl hm'.1 (fullG_lemma18 F (m :: A) hs hm'.2)

/-- Linear-in-hints polynomial DAG size bound for `fullG_lemma18`. -/
theorem fullG_lemma18_size (F : List QClause) : (A : List QLit) → (hints : List QClause) →
    (h : rupCheck F A hints = true) →
    gDagSize (fullG_lemma18 F A hints h) ≤
      hints.length * rupStepBudget F (A.length + hints.length)
  | _, [], h => False.elim (Bool.false_ne_true h)
  | A, D :: hs, h => by
      have hD : D ∈ F := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      have hDLen : D.length ≤ qSize (matrixToQForm F) := qClause_length_le_matrixSize hD
      dsimp only [fullG_lemma18]
      split
      · rename_i hfl
        refine Nat.le_trans (stepRupMatrix_size F A D [] hD (fun _ h => by cases h) _
          (by simp [qListSize])) ?_
        have hu1 := rupUnitBranch_size A D [] (fun _ h => by cases h)
          (fun k hk hfk => False.elim (by
            have hmem : k ∈ D.filter (fun k => !litFalsified A k) :=
              List.mem_filter.mpr ⟨hk, by simp [hfk]⟩
            rw [hfl] at hmem
            cases hmem))
          0
          (fun k hk hfk => by
            have hmem : k ∈ D.filter (fun k => !litFalsified A k) :=
              List.mem_filter.mpr ⟨hk, by simp [hfk]⟩
            rw [hfl] at hmem
            cases hmem)
          (fun _ h => by cases h)
        dsimp only [rupStepBudget]
        have hD1 := Nat.mul_le_mul_right
          (0 + 4 * (A.length + 0 + 6) * (3 * A.length + 2 * 0 + 14) +
            7 * D.length + 2 * A.length + 2 * 0 + 28)
          (Nat.add_le_add_right hDLen 1)
        have hstep : 16 * (F.length + A.length + 0 + 6) *
            (5 * qSize (matrixToQForm F) + 6 * A.length + 6 * 0 + F.length + 10) ≤
            16 * (F.length + (A.length + (D :: hs).length) + 7) *
              (5 * qSize (matrixToQForm F) + 6 * (A.length + (D :: hs).length) + F.length + 16) := by
          refine Nat.mul_le_mul (by simp; omega) (by simp; omega)
        have hu_in : 4 * (A.length + 0 + 6) * (3 * A.length + 2 * 0 + 14) ≤
            4 * (A.length + (D :: hs).length + 7) *
              (3 * (A.length + (D :: hs).length) + 16) :=
          Nat.mul_le_mul (by simp; omega) (by simp; omega)
        have hu2 : (qSize (matrixToQForm F) + 1) *
            (0 + 4 * (A.length + 0 + 6) * (3 * A.length + 2 * 0 + 14) +
              7 * D.length + 2 * A.length + 2 * 0 + 28) ≤
            (qSize (matrixToQForm F) + 1) *
              (4 * (A.length + (D :: hs).length + 7) *
                (3 * (A.length + (D :: hs).length) + 16) +
                7 * qSize (matrixToQForm F) + 4 * (A.length + (D :: hs).length) + 36) := by
          simp only [List.length_cons] at hu_in ⊢
          exact Nat.mul_le_mul_left _ (by omega)
        simp only [List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul] at *
        omega
      · next m ks hfl =>
          have hm : (match D.filter (fun k => !litFalsified A k) with
              | [] => true
              | k :: ks => ks.all (fun k' => decide (k' = k)) && rupCheck F (k :: A) hs) = true :=
            (Bool.and_eq_true_iff.mp h).2
          have hm' : ks.all (fun k' => decide (k' = m)) = true ∧
              rupCheck F (m :: A) hs = true := by
            rw [hfl] at hm; exact Bool.and_eq_true_iff.mp hm
          refine Nat.le_trans (rupConsStep_size F A D hD m ks hfl hm'.1 _) ?_
          have ih := fullG_lemma18_size F (m :: A) hs hm'.2
          have hinv : (m :: A).length + hs.length = A.length + (D :: hs).length := by
            simp only [List.length_cons]; omega
          have hdlen : (D :: hs).length = hs.length + 1 := rfl
          rw [hinv, hdlen] at ih
          have hD1 := Nat.mul_le_mul_right
            ((2 * A.length + 5) + 4 * (A.length + 1 + 6) * (3 * A.length + 2 * 1 + 14) +
              7 * D.length + 2 * A.length + 2 * 1 + 28)
            (Nat.add_le_add_right hDLen 1)
          have hm_in : 4 * (A.length + 1 + 6) * (3 * A.length + 2 * 1 + 14) ≤
              4 * (A.length + (hs.length + 1) + 7) *
                (3 * (A.length + (hs.length + 1)) + 16) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hu2 : (qSize (matrixToQForm F) + 1) *
              ((2 * A.length + 5) + 4 * (A.length + 1 + 6) * (3 * A.length + 2 * 1 + 14) +
                7 * D.length + 2 * A.length + 2 * 1 + 28) ≤
              (qSize (matrixToQForm F) + 1) *
                (4 * (A.length + (hs.length + 1) + 7) *
                  (3 * (A.length + (hs.length + 1)) + 16) +
                  7 * qSize (matrixToQForm F) + 4 * (A.length + (hs.length + 1)) + 36) :=
            Nat.mul_le_mul_left _ (by omega)
          have hs_step : 16 * (F.length + A.length + 1 + 6) *
              (5 * qSize (matrixToQForm F) + 6 * A.length + 6 * 1 + F.length + 10) ≤
              16 * (F.length + (A.length + (hs.length + 1)) + 7) *
                (5 * qSize (matrixToQForm F) + 6 * (A.length + (hs.length + 1)) + F.length + 16) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hstep_sum :
              16 * (F.length + A.length + 1 + 6) *
                (5 * qSize (matrixToQForm F) + 6 * A.length + 6 * 1 + F.length + 10) +
              (D.length + 1) *
                ((2 * A.length + 5) + 4 * (A.length + 1 + 6) * (3 * A.length + 2 * 1 + 14) +
                  7 * D.length + 2 * A.length + 2 * 1 + 28) +
              3 * (qSize (matrixToQForm F) + 2 * A.length + 6) ≤
              rupStepBudget F (A.length + (hs.length + 1)) := by
            dsimp only [rupStepBudget]
            have hlin : 3 * (qSize (matrixToQForm F) + 2 * A.length + 6) ≤
                3 * (qSize (matrixToQForm F) + 2 * (A.length + (hs.length + 1)) + 8) := by
              omega
            exact Nat.add_le_add (Nat.add_le_add hs_step (Nat.le_trans hD1 hu2)) hlin
          have hfin := Nat.add_le_add ih hstep_sum
          rw [hdlen, Nat.add_mul hs.length 1 (rupStepBudget F (A.length + (hs.length + 1))),
            Nat.one_mul]
          exact hfin

private def firstTautLit (C : QClause) :
    (xs : QClause) → xs.any (fun l => decide (qlitNeg l ∈ C)) = true →
    { l : QLit // l ∈ xs ∧ qlitNeg l ∈ C }
  | [], h => False.elim (Bool.false_ne_true h)
  | l :: ls, h =>
      if hneg : decide (qlitNeg l ∈ C) = true then
        ⟨l, List.mem_cons_self, of_decide_eq_true hneg⟩
      else
        have htail : ls.any (fun k => decide (qlitNeg k ∈ C)) = true := by
          simp only [List.any_cons, hneg, Bool.false_or] at h
          exact h
        let r := firstTautLit C ls htail
        ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

/-- Definitional equality rewriting `[qDisj (C.map qlitToQForm)]` to `[qclauseToQForm C]`. -/
theorem eq_qclause (C : QClause) : [qDisj (C.map qlitToQForm)] = [qclauseToQForm C] := rfl

/-- Project literal `l ∈ C` as a `FullGProof [qlitToQForm l] [qclauseToQForm C]`. -/
def injLitToClause (C : QClause) {l : QLit} (hl : l ∈ C) :
    FullGProof [qlitToQForm l] [qclauseToQForm C] :=
  fullGCastR (eq_qclause C)
    (fullGDisjInjMem (C.map qlitToQForm) (List.mem_map_of_mem hl) (all_lcQ_trail C))

/-- Quadratic size bound for `injLitToClause`. -/
theorem injLitToClause_size (C : QClause) {l : QLit} (hl : l ∈ C) :
    gDagSize (injLitToClause C hl) ≤ 12 * (C.length + 2) * (C.length + 2) := by
  dsimp only [injLitToClause]; rw [fullGCastR_size]
  have hi := fullGDisjInjMem_size (C.map qlitToQForm) (List.mem_map_of_mem hl) (all_lcQ_trail C)
  have hC := qListSize_map_qlitToQForm_le C; rw [List.length_map] at hi
  refine Nat.le_trans hi (Nat.le_trans (Nat.mul_le_mul (by omega : 4 * (C.length + 1) ≤ 4 * (C.length + 2))
    (by omega : qListSize (C.map qlitToQForm) + C.length + 4 ≤ 3 * (C.length + 2))) ?_)
  have hassoc : (4 * (C.length + 2)) * (3 * (C.length + 2)) =
      12 * (C.length + 2) * (C.length + 2) := by
    rw [Nat.mul_comm 3 (C.length + 2), ← Nat.mul_assoc,
      Nat.mul_right_comm (4 * (C.length + 2)) (C.length + 2) 3,
      Nat.mul_right_comm 4 (C.length + 2) 3]
  omega

private def litTautIntoClause (C : QClause) (l : QLit) :
    FullGProof [] [qlitToQForm l, qlitToQForm (qlitNeg l), qclauseToQForm C] :=
  fullGStruct
    (fun _ hx => by cases hx)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ hx => by cases hx)
    (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact lcQ_qlitToQForm l
      · exact lcQ_qlitToQForm (qlitNeg l)
      · exact lcQ_qclauseToQForm C)
    (fullG_lit_neg_taut l)

private theorem litTautIntoClause_size (C : QClause) (l : QLit) :
    gDagSize (litTautIntoClause C l) ≤ 18 + 24 * (3 * C.length + 16) := by
  dsimp only [litTautIntoClause]
  refine Nat.le_trans (fullGStruct_size _ _ _ _ _) ?_
  have ht := fullG_lit_neg_taut_size l
  have hl1 := qSize_qlitToQForm_le l
  have hl2 := qSize_qlitToQForm_le (qlitNeg l)
  have hCs := qSize_qclauseToQForm_le C
  simp only [qListSize, List.length_cons, List.length_nil]
  omega

/-- Derive `[] ⊢ [qclauseToQForm C]` whenever `isTautology C = true`. -/
def fullG_tautology_clause (C : QClause) (h : isTautology C = true) :
    FullGProof [] [qclauseToQForm C] :=
  let p := firstTautLit C C h
  have step1 : FullGProof [] [qlitToQForm (qlitNeg p.1), qclauseToQForm C] :=
    fullGCut (qlitToQForm p.1) (lcQ_qlitToQForm p.1) (litTautIntoClause C p.1)
      (fullGWeakenR (qlitToQForm (qlitNeg p.1)) (lcQ_qlitToQForm (qlitNeg p.1))
        (injLitToClause C p.2.1))
  fullGCut (qlitToQForm (qlitNeg p.1)) (lcQ_qlitToQForm (qlitNeg p.1)) step1
    (injLitToClause C p.2.2)

/-- Quadratic size bound for `fullG_tautology_clause`. -/
theorem fullG_tautology_clause_size (C : QClause) (h : isTautology C = true) :
    gDagSize (fullG_tautology_clause C h) ≤
      300 * (C.length + 2) * (C.length + 2) := by
  dsimp only [fullG_tautology_clause]
  rw [fullGCut_size, fullGCut_size, fullGWeakenR_size]
  have hst := litTautIntoClause_size C (firstTautLit C C h).1
  have hi1 := injLitToClause_size C (firstTautLit C C h).2.1
  have hi2 := injLitToClause_size C (firstTautLit C C h).2.2
  have hCs := qSize_qclauseToQForm_le C
  have hl1 := qSize_qlitToQForm_le (firstTautLit C C h).1
  have hl2 := qSize_qlitToQForm_le (qlitNeg (firstTautLit C C h).1)
  simp only [seqSize, qListSize]
  set sq := (C.length + 2) * (C.length + 2)
  have h12 : 12 * (C.length + 2) * (C.length + 2) = 12 * sq := by
    dsimp only [sq]; rw [Nat.mul_assoc]
  rw [h12] at hi1 hi2
  have h300 : 300 * (C.length + 2) * (C.length + 2) = 300 * sq := by
    dsimp only [sq]; rw [Nat.mul_assoc]
  rw [h300]
  have hlin : C.length + 2 ≤ sq :=
    Nat.le_trans (by omega) (Nat.mul_le_mul_left (C.length + 2) (by omega : 2 ≤ C.length + 2))
  have hsq4 : 4 ≤ sq := show 2 * 2 ≤ sq from Nat.mul_le_mul (by omega) (by omega)
  have hm192 : 192 * (C.length + 2) ≤ 192 * sq := Nat.mul_le_mul_left 192 hlin
  omega

private def dischargeNegLitClause (F : List QClause) (C : QClause) :
    (ks : List QLit) → (∀ k ∈ ks, k ∈ C) →
    FullGProof (matrixToQForm F :: (ks.map qlitNeg).map qlitToQForm) [qclauseToQForm C] →
    FullGProof [matrixToQForm F] [qclauseToQForm C]
  | [], _, d => d
  | k :: ks, hsub, d =>
      have hkC : k ∈ C := hsub k List.mem_cons_self
      have h_inj : FullGProof [] [qlitToQForm (qlitNeg k), qclauseToQForm C] :=
        fullGCut (qlitToQForm k) (lcQ_qlitToQForm k) (litTautIntoClause C k)
          (fullGWeakenR (qlitToQForm (qlitNeg k)) (lcQ_qlitToQForm (qlitNeg k))
            (injLitToClause C hkC))
      have h_wk : FullGProof (matrixToQForm F :: (ks.map qlitNeg).map qlitToQForm)
          [qlitToQForm (qlitNeg k), qclauseToQForm C] :=
        fullGCastL (List.append_nil _)
          (fullGWeakenLList (matrixToQForm F :: (ks.map qlitNeg).map qlitToQForm)
            (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ lcQ_matrixToQForm F)
              (all_lcQ_trail (ks.map qlitNeg) γ))
            h_inj)
      have d_sw : FullGProof (qlitToQForm (qlitNeg k) :: matrixToQForm F ::
          (ks.map qlitNeg).map qlitToQForm) [qclauseToQForm C] :=
        fullGExchangeL (Γ₁ := []) (Γ₂ := (ks.map qlitNeg).map qlitToQForm)
          (matrixToQForm F) (qlitToQForm (qlitNeg k)) d
      have d_next : FullGProof (matrixToQForm F :: (ks.map qlitNeg).map qlitToQForm)
          [qclauseToQForm C] :=
        fullGCut (qlitToQForm (qlitNeg k)) (lcQ_qlitToQForm (qlitNeg k)) h_wk d_sw
      dischargeNegLitClause F C ks (fun m hm => hsub m (List.mem_cons_of_mem _ hm)) d_next

private theorem dischargeNegLitClause_size (F : List QClause) (C : QClause) :
    (ks : List QLit) → (hsub : ∀ k ∈ ks, k ∈ C) →
    (d : FullGProof (matrixToQForm F :: (ks.map qlitNeg).map qlitToQForm) [qclauseToQForm C]) →
    gDagSize (dischargeNegLitClause F C ks hsub d) ≤
      gDagSize d + ks.length * (150 * (C.length + 2) * (C.length + 2) +
        (4 * ks.length + 32) * (qSize (matrixToQForm F) + 2 * ks.length + 9 * C.length + 24))
  | [], _, d => by simp [dischargeNegLitClause]
  | k :: ks, hsub, d => by
      dsimp only [dischargeNegLitClause]
      refine Nat.le_trans (dischargeNegLitClause_size F C ks
        (fun m hm => hsub m (List.mem_cons_of_mem _ hm)) _) ?_
      rw [fullGCut_size, fullGExchangeL_size, fullGCastL_size]
      have hwk_full := fullGWeakenLList_size
        (matrixToQForm F :: (ks.map qlitNeg).map qlitToQForm)
        (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ lcQ_matrixToQForm F)
          (all_lcQ_trail (ks.map qlitNeg) γ))
        (fullGCut (qlitToQForm k) (lcQ_qlitToQForm k) (litTautIntoClause C k)
          (fullGWeakenR (qlitToQForm (qlitNeg k)) (lcQ_qlitToQForm (qlitNeg k))
            (injLitToClause C (hsub k List.mem_cons_self))))
      rw [fullGCut_size, fullGWeakenR_size] at hwk_full
      have hst := litTautIntoClause_size C k
      have hi := injLitToClause_size C (hsub k List.mem_cons_self)
      have hk1 := qSize_qlitToQForm_le k
      have hk2 := qSize_qlitToQForm_le (qlitNeg k)
      have hCs := qSize_qclauseToQForm_le C
      have hks := qListSize_map_qlitToQForm_le (ks.map qlitNeg)
      simp only [List.length_map] at hks
      simp only [seqSize, qListSize, List.length_cons, List.length_map, List.nil_append,
        List.append_nil] at hwk_full ⊢
      set sq := (C.length + 2) * (C.length + 2)
      set S := qSize (matrixToQForm F) + 2 * (ks.length + 1) + 9 * C.length + 24
      have h12 : 12 * (C.length + 2) * (C.length + 2) = 12 * sq := by
        dsimp only [sq]; rw [Nat.mul_assoc]
      have h150_sq : 150 * (C.length + 2) * (C.length + 2) = 150 * sq := by
        dsimp only [sq]; rw [Nat.mul_assoc]
      rw [h12] at hi
      rw [h150_sq]
      have hsq : 4 ≤ sq := show 2 * 2 ≤ sq from Nat.mul_le_mul (by omega) (by omega)
      have htail : ks.length * (150 * sq +
          (4 * ks.length + 32) * (qSize (matrixToQForm F) + 2 * ks.length + 9 * C.length + 24)) ≤
          ks.length * (150 * sq + (4 * (ks.length + 1) + 32) * S) := by
        refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
        exact Nat.mul_le_mul (by omega) (by dsimp only [S]; omega)
      have hj : (ks.length + 1) *
          (qSize (matrixToQForm F) + qListSize (List.map qlitToQForm (List.map qlitNeg ks)) +
            (qSize (qlitToQForm (qlitNeg k)) + (qSize (qclauseToQForm C) + 0)) + 1) ≤
          (ks.length + 1) * S :=
        Nat.mul_le_mul_left (ks.length + 1) (by dsimp only [S]; omega)
      have h150 : 18 + 24 * (3 * C.length + 16) + 12 * sq ≤ 150 * sq := by
        have hcl : C.length + 2 ≤ sq :=
          Nat.le_trans (by omega) (Nat.mul_le_mul_left (C.length + 2) (by omega : 2 ≤ C.length + 2))
        have hm72 : 72 * (C.length + 2) ≤ 72 * sq := Nat.mul_le_mul_left 72 hcl
        omega
      have hm32 : (ks.length + 1) * S + 16 * S ≤ (4 * (ks.length + 1) + 32) * S :=
        calc
          (ks.length + 1) * S + 16 * S = (ks.length + 1 + 16) * S :=
            (Nat.add_mul (ks.length + 1) 16 S).symm
          _ ≤ (4 * (ks.length + 1) + 32) * S := Nat.mul_le_mul_right S (by omega)
      have hsmall : ((qSize (qlitToQForm k) + (qSize (qlitToQForm (qlitNeg k)) + qSize (qclauseToQForm C)) + 1) +
            ((qSize (qlitToQForm k) + qSize (qlitToQForm (qlitNeg k)) + 1) + 1) +
            ((qSize (qlitToQForm (qlitNeg k)) + qSize (qclauseToQForm C) + 1) + 1) +
            (qSize (qlitToQForm k) + qSize (qlitToQForm (qlitNeg k)) + 1 +
              (qSize (qlitToQForm (qlitNeg k)) + qSize (qclauseToQForm C) + 1) + 1) +
            ((qSize (qlitToQForm (qlitNeg k)) + qSize (qclauseToQForm C) + 1) +
              (qSize (matrixToQForm F) + qListSize (List.map qlitToQForm (List.map qlitNeg ks)) + 1) + 1) +
            (qSize (matrixToQForm F) + qListSize (List.map qlitToQForm (List.map qlitNeg ks)) + 1 +
              (qSize (qlitToQForm (qlitNeg k)) + qSize (qclauseToQForm C) + 1) + 1) +
            ((qSize (matrixToQForm F) + qListSize (List.map qlitToQForm (List.map qlitNeg ks)) + 1) +
              (qSize (qlitToQForm (qlitNeg k)) + qSize (qclauseToQForm C) + 1) + 1)) ≤ 16 * S := by
        dsimp only [S]; omega
      have hc : (ks.length + 1) * (150 * sq + (4 * (ks.length + 1) + 32) * S) =
          ks.length * (150 * sq + (4 * (ks.length + 1) + 32) * S) +
            (150 * sq + (4 * (ks.length + 1) + 32) * S) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Explicit polynomial DAG size budget for `fullG_atCheck`. -/
def atCheckBudget (F : List QClause) (C : QClause) (hints : List QClause) : Nat :=
  hints.length * rupStepBudget F (C.length + hints.length) +
    (C.length + 2) * (300 * (C.length + 2) * (C.length + 2) +
      (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24))

/-- **Asymmetric Tautology Compilation (`AT`):** Any valid `atCheck F C hints = true` check
compiles into a `FullGProof` sequent `[matrixToQForm F] ⊢ [qclauseToQForm C]`. -/
def fullG_atCheck (F : List QClause) (C : QClause) (hints : List QClause)
    (h : atCheck F C hints = true) : FullGProof [matrixToQForm F] [qclauseToQForm C] :=
  if ht : isTautology C = true then
    fullGWeakenL (matrixToQForm F) (lcQ_matrixToQForm F) (fullG_tautology_clause C ht)
  else
    have hr : rupCheck F (C.map qlitNeg) hints = true := by
      unfold atCheck at h
      simp only [ht, Bool.false_or] at h
      exact h
    dischargeNegLitClause F C C (fun _ hk => hk)
      (fullGWeakenR (qclauseToQForm C) (lcQ_qclauseToQForm C)
        (fullG_lemma18 F (C.map qlitNeg) hints hr))

/-- Explicit polynomial DAG size bound for `fullG_atCheck`. -/
theorem fullG_atCheck_size (F : List QClause) (C : QClause) (hints : List QClause)
    (h : atCheck F C hints = true) :
    gDagSize (fullG_atCheck F C hints h) ≤ atCheckBudget F C hints := by
  dsimp only [fullG_atCheck, atCheckBudget]
  split
  · rename_i ht
    rw [fullGWeakenL_size]
    have htau := fullG_tautology_clause_size C ht
    have hCs := qSize_qclauseToQForm_le C
    simp only [seqSize, qListSize]
    have h1 : 300 * (C.length + 2) * (C.length + 2) ≤
        (C.length + 2) * (300 * (C.length + 2) * (C.length + 2)) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < C.length + 2)
    have h2 : qSize (matrixToQForm F) + (qSize (qclauseToQForm C) + 0) + 1 ≤
        (C.length + 2) * ((4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) :=
      calc
        qSize (matrixToQForm F) + (qSize (qclauseToQForm C) + 0) + 1
          ≤ qSize (matrixToQForm F) + 11 * C.length + 24 := by omega
        _ ≤ (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (C.length + 2) * ((4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) :=
            Nat.le_mul_of_pos_left _ (by omega)
    have hdist : (C.length + 2) * (300 * (C.length + 2) * (C.length + 2) +
        (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) =
        (C.length + 2) * (300 * (C.length + 2) * (C.length + 2)) +
        (C.length + 2) * ((4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) := by
      rw [Nat.mul_add]
    refine Nat.le_trans (Nat.add_le_add (Nat.le_trans htau h1) h2) ?_
    rw [← hdist]
    exact Nat.le_add_left _ _
  · rename_i hnt
    refine Nat.le_trans (dischargeNegLitClause_size F C C (fun _ hk => hk) _) ?_
    rw [fullGWeakenR_size]
    have hr : rupCheck F (C.map qlitNeg) hints = true := by
      unfold atCheck at h; simp only [hnt, Bool.false_or] at h; exact h
    have hl18 := fullG_lemma18_size F (C.map qlitNeg) hints hr
    rw [List.length_map] at hl18
    have hCs := qSize_qclauseToQForm_le C
    have hC := qListSize_map_qlitToQForm_le (C.map qlitNeg)
    simp only [List.length_map] at hC
    simp only [seqSize, qListSize]
    have hm1 : C.length * (150 * (C.length + 2) * (C.length + 2) +
        (4 * C.length + 32) * (qSize (matrixToQForm F) + 2 * C.length + 9 * C.length + 24)) ≤
        (C.length + 1) * (300 * (C.length + 2) * (C.length + 2) +
          (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) := by
      refine Nat.mul_le_mul (by omega) (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 150 ≤ 300)))
        (Nat.mul_le_mul (by omega) (by omega)))
    have hwk : qSize (matrixToQForm F) + qListSize (List.map qlitToQForm (C.map qlitNeg)) +
        qSize (qclauseToQForm C) + 1 ≤
        1 * (300 * (C.length + 2) * (C.length + 2) +
          (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) := by
      have h1 : qSize (matrixToQForm F) + qListSize (List.map qlitToQForm (C.map qlitNeg)) +
          qSize (qclauseToQForm C) + 1 ≤ qSize (matrixToQForm F) + 11 * C.length + 24 := by omega
      have h2 := Nat.le_mul_of_pos_left (qSize (matrixToQForm F) + 11 * C.length + 24)
        (by omega : 0 < 4 * C.length + 34)
      omega
    have hdist : (C.length + 2) * (300 * (C.length + 2) * (C.length + 2) +
        (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) =
        (C.length + 1) * (300 * (C.length + 2) * (C.length + 2) +
          (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) +
        1 * (300 * (C.length + 2) * (C.length + 2) +
          (4 * C.length + 34) * (qSize (matrixToQForm F) + 11 * C.length + 24)) := by
      rw [← Nat.add_mul]
    rw [hdist]
    omega

/-- Derive `FullGProof [matrixToQForm M₁] [matrixToQForm M₂]` whenever `∀ c ∈ M₂, c ∈ M₁`. -/
def fullG_matrix_perm (M₁ M₂ : List QClause) (hsub : ∀ c ∈ M₂, c ∈ M₁) :
    FullGProof [matrixToQForm M₁] [matrixToQForm M₂] :=
  fullGCastR (eq_matrix_conj_L M₂)
    (fullGConjRMap qclauseToQForm
      (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm M₁)
      (fun _ h => by cases h) M₂ fun c hc =>
        fullGConjProjMem (M₁.map qclauseToQForm) (List.mem_map_of_mem (hsub c hc))
          (all_lcQ_matrix M₁))

/-- Explicit polynomial size bound for `fullG_matrix_perm`. -/
theorem fullG_matrix_perm_size (M₁ M₂ : List QClause) (hsub : ∀ c ∈ M₂, c ∈ M₁) :
    gDagSize (fullG_matrix_perm M₁ M₂ hsub) ≤
      (M₂.length + 1) *
        (4 * (M₁.length + 1) * (qSize (matrixToQForm M₁) + M₁.length + 4) +
          2 * qSize (matrixToQForm M₂) + qSize (matrixToQForm M₁) + 6) := by
  dsimp only [fullG_matrix_perm]
  rw [fullGCastR_size]
  refine Nat.le_trans (fullGConjRMap_size qclauseToQForm _ _ M₂
    (4 * (M₁.length + 1) * (qSize (matrixToQForm M₁) + M₁.length + 4)) _ ?_) ?_
  · intro c hc
    have hp := fullGConjProjMem_size (M₁.map qclauseToQForm) (List.mem_map_of_mem (hsub c hc))
      (all_lcQ_matrix M₁)
    have hqF : qListSize (M₁.map qclauseToQForm) ≤ qSize (matrixToQForm M₁) := by
      simp only [matrixToQForm, qSize_qConj]; omega
    rw [List.length_map] at hp
    exact Nat.le_trans hp (Nat.mul_le_mul_left _ (by omega))
  · have hqM2 : qListSize (M₂.map qclauseToQForm) ≤ qSize (matrixToQForm M₂) := by
      simp only [matrixToQForm, qSize_qConj]; omega
    simp only [seqSize, qListSize]
    exact Nat.mul_le_mul_left _ (by omega)

/-! ## Section 2: Prefix Splitting, Witness Substitution, `Lemmas 19–20`, and `Theorem 1` -/

/-- Split quantifier prefix `P` at the first binding of variable `x`. -/
def splitPrefixAt : Prefix → Nat → Prefix × Option Quant × Prefix
  | [], _ => ([], none, [])
  | (q, w) :: rest, x =>
      if w = x then ([], some q, rest)
      else
        let r := splitPrefixAt rest x
        ((q, w) :: r.1, r.2.1, r.2.2)

/-- `levelOf` in `P₁ ++ P₂` for a variable already bound in `P₁`. -/
theorem levelOf_append_left :
    ∀ (P₁ P₂ : Prefix) {w : Nat}, w ∈ prefixVars P₁ → levelOf (P₁ ++ P₂) w = levelOf P₁ w
  | [], _, _, h => by cases h
  | (q, u) :: rest, P₂, w, hw => by
      simp only [prefixVars, List.map_cons, List.mem_cons] at hw
      simp only [List.cons_append, levelOf]
      by_cases hwu : w = u
      · simp [hwu]
      · simp only [hwu, ↓reduceIte]
        exact congrArg (1 + ·) (levelOf_append_left rest P₂ (hw.resolve_left hwu))

/-- `levelOf` in `P₁ ++ P₂` for a variable absent from `P₁`. -/
theorem levelOf_append_not_mem :
    ∀ (P₁ P₂ : Prefix) {w : Nat}, w ∉ prefixVars P₁ →
      levelOf (P₁ ++ P₂) w = P₁.length + levelOf P₂ w
  | [], _, _, _ => by simp
  | (q, u) :: rest, P₂, w, hw => by
      simp only [prefixVars, List.map_cons, List.mem_cons] at hw
      have hwu : w ≠ u := fun heq => hw (Or.inl heq)
      have hwr : w ∉ prefixVars rest := fun h => hw (Or.inr h)
      simp only [List.cons_append, List.length_cons, levelOf, hwu, ↓reduceIte,
        levelOf_append_not_mem rest P₂ hwr]
      omega

/-- Exact decomposition of `splitPrefixAt P x` when `quantOf P x = some q`. -/
theorem splitPrefixAt_spec :
    ∀ (P : Prefix) {x : Nat} {q : Quant}, quantOf P x = some q →
      let r := splitPrefixAt P x
      r.2.1 = some q ∧ P = r.1 ++ (q, x) :: r.2.2 ∧ x ∉ prefixVars r.1
  | [], _, _, h => by cases h
  | (q', w) :: rest, x, q, h => by
      by_cases hxw : x = w
      · subst hxw
        simp only [quantOf, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [splitPrefixAt, ↓reduceIte, List.nil_append, prefixVars, List.map_nil,
          List.not_mem_nil, not_false_eq_true, and_self]
      · have hwx : w ≠ x := fun heq => hxw heq.symm
        simp only [quantOf, hxw, ↓reduceIte] at h
        have ⟨h1, h2, h3⟩ := splitPrefixAt_spec rest h
        simp only [splitPrefixAt, hwx, ↓reduceIte]
        refine ⟨h1, congrArg ((q', w) :: ·) h2, ?_⟩
        simp only [prefixVars, List.map_cons, List.mem_cons]
        rintro (heq | hm)
        · exact hxw heq
        · exact h3 hm

/-- If `(prefixVars P).Nodup` and `quantOf P x = some q`, then every variable `v` in the inner
prefix `P₂ = (splitPrefixAt P x).2.2` avoids `x` and every variable at level `< levelOf P x`. -/
theorem splitPrefixAt_inner_disjoint {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {q : Quant} (hq : quantOf P x = some q) :
    let P₂ := (splitPrefixAt P x).2.2
    x ∉ prefixVars P₂ ∧ ∀ v ∈ prefixVars P₂, ∀ w, levelOf P w < levelOf P x → v ≠ w := by
  intro P₂
  have hsp := splitPrefixAt_spec P hq
  set P₁ := (splitPrefixAt P x).1
  have hP : P = P₁ ++ (q, x) :: P₂ := hsp.2.1
  have hx1 : x ∉ prefixVars P₁ := hsp.2.2
  have hnd' : (prefixVars P₁ ++ x :: prefixVars P₂).Nodup := by
    rw [hP, prefixVars, List.map_append, List.map_cons] at hnd
    exact hnd
  have hcons_nd : (x :: prefixVars P₂).Nodup := (List.nodup_append.mp hnd').2.1
  have hx2 : x ∉ prefixVars P₂ := (List.nodup_cons.mp hcons_nd).1
  have hdisj := (List.nodup_append.mp hnd').2.2
  refine ⟨hx2, fun v hv w hlt heq => ?_⟩
  subst heq
  have hlevx : levelOf P x = P₁.length := by
    rw [hP, levelOf_append_not_mem P₁ ((q, x) :: P₂) hx1]
    simp [levelOf]
  by_cases hv1 : v ∈ prefixVars P₁
  · exact absurd rfl (hdisj v hv1 v (List.mem_cons_of_mem _ hv))
  · have hlevv : P₁.length ≤ levelOf P v := by
      rw [hP, levelOf_append_not_mem P₁ ((q, x) :: P₂) hv1]
      omega
    omega

/-- Wrapping `P₁ ++ P₂` decomposes as `wrapPrefix P₁ (wrapPrefix P₂ φ)`. -/
theorem wrapPrefix_append (P₁ P₂ : Prefix) (φ : QForm) :
    wrapPrefix (P₁ ++ P₂) φ = wrapPrefix P₁ (wrapPrefix P₂ φ) := by
  induction P₁ with
  | nil => rfl
  | cons hd rest ih => simp only [List.cons_append, wrapPrefix, ih]

/-- Witness formula encoding `l ↦ lForm`: substitutes `lForm` when `l.sign` and `.neg lForm`
when `!l.sign`. -/
def substWitnessOfLit (l : QLit) (lForm : QForm) : QForm :=
  if l.sign then lForm else .neg lForm

/-- `substWitnessOfLit` preserves `IsQFree`. -/
theorem isQFree_substWitnessOfLit (l : QLit) {lForm : QForm} (h : IsQFree lForm = true) :
    IsQFree (substWitnessOfLit l lForm) = true := by
  cases hs : l.sign
  · simp [substWitnessOfLit, hs, IsQFree, noQuant, lcQ] at h ⊢
    exact h
  · simp [substWitnessOfLit, hs, h]

/-- `substWitnessOfLit` preserves `lcQ 0`. -/
theorem lcQ_substWitnessOfLit (l : QLit) {lForm : QForm} (h : lcQ 0 lForm = true) :
    lcQ 0 (substWitnessOfLit l lForm) = true := by
  cases hs : l.sign <;> simp [substWitnessOfLit, hs, lcQ, h]

/-- `qSize (substWitnessOfLit l lForm) ≤ qSize lForm + 1`. -/
theorem qSize_substWitnessOfLit_le (l : QLit) (lForm : QForm) :
    qSize (substWitnessOfLit l lForm) ≤ qSize lForm + 1 := by
  cases hs : l.sign <;> simp [substWitnessOfLit, hs, qSize]

/-- `substWitnessOfLit` preserves `usesVarQ`. -/
theorem usesVarQ_substWitnessOfLit (v : Nat) (l : QLit) (lForm : QForm) :
    usesVarQ v (substWitnessOfLit l lForm) = usesVarQ v lForm := by
  cases hs : l.sign <;> simp [substWitnessOfLit, hs, usesVarQ]

/-- Locally closedness is preserved by single free-variable substitution. -/
theorem lcQ_substOneFVar_aux (x : Nat) (W : QForm) (hW : lcQ 0 W = true) :
    ∀ (k : Nat) (φ : QForm), lcQ k φ = true → lcQ k (substOneFVar x W φ) = true
  | _, .bot, h | _, .top, h | _, .bvar _, h => h
  | k, .fvar v, _ => by
      dsimp only [substOneFVar, substFVar]
      split
      · exact lcQ_mono (Nat.zero_le k) W hW
      · rfl
  | k, .neg φ, h | k, .ex φ, h | k, .all φ, h =>
      lcQ_substOneFVar_aux x W hW _ φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h => by
      simp only [substOneFVar, substFVar, lcQ, Bool.and_eq_true] at h ⊢
      exact ⟨lcQ_substOneFVar_aux x W hW k φ h.1, lcQ_substOneFVar_aux x W hW k ψ h.2⟩

/-- Substitution of a locally closed formula preserves `lcQ 0`. -/
theorem lcQ_substOneFVar0 (x : Nat) {W φ : QForm} (hW : lcQ 0 W = true)
    (hφ : lcQ 0 φ = true) : lcQ 0 (substOneFVar x W φ) = true :=
  lcQ_substOneFVar_aux x W hW 0 φ hφ

/-- Multiplicative size bound `qSize (substOneFVar x W φ) ≤ qSize φ * qSize W`. -/
theorem qSize_substOneFVar_le (x : Nat) (W : QForm) :
    ∀ φ : QForm, qSize (substOneFVar x W φ) ≤ qSize φ * qSize W
  | .bot | .top | .bvar _ => by
      have hW := qSize_pos W
      simp [substOneFVar, substFVar, qSize]; exact hW
  | .fvar v => by
      have hW := qSize_pos W
      dsimp only [substOneFVar, substFVar]
      split
      · simp [qSize]
      · simp [qSize]; exact hW
  | .neg φ | .ex φ | .all φ => by
      have ih := qSize_substOneFVar_le x W φ
      have hW := qSize_pos W
      simp only [substOneFVar, substFVar, qSize, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have ih1 := qSize_substOneFVar_le x W φ
      have ih2 := qSize_substOneFVar_le x W ψ
      have hW := qSize_pos W
      simp only [substOneFVar, substFVar, qSize, Nat.add_mul, Nat.one_mul] at ih1 ih2 ⊢
      omega

/-- `substOneFVar` distributes across `qDisj`. -/
theorem substOneFVar_qDisj (x : Nat) (W : QForm) :
    ∀ fs : List QForm, substOneFVar x W (qDisj fs) = qDisj (fs.map (substOneFVar x W))
  | [] => rfl
  | f :: fs => by
      have ih := substOneFVar_qDisj x W fs
      simp only [qDisj, List.map_cons, substOneFVar, substFVar] at ih ⊢
      exact congrArg _ ih

/-- `substOneFVar` distributes across `qConj`. -/
theorem substOneFVar_qConj (x : Nat) (W : QForm) :
    ∀ fs : List QForm, substOneFVar x W (qConj fs) = qConj (fs.map (substOneFVar x W))
  | [] => rfl
  | f :: fs => by
      have ih := substOneFVar_qConj x W fs
      simp only [qConj, List.map_cons, substOneFVar, substFVar] at ih ⊢
      exact congrArg _ ih

/-- `substOneFVar` distributes across `qclauseToQForm`. -/
theorem substOneFVar_qclauseToQForm (x : Nat) (W : QForm) (c : QClause) :
    substOneFVar x W (qclauseToQForm c) =
      qDisj (c.map fun k => substOneFVar x W (qlitToQForm k)) := by
  rw [qclauseToQForm, substOneFVar_qDisj, List.map_map]
  rfl

/-- `substOneFVar` distributes across `matrixToQForm`. -/
theorem substOneFVar_matrixToQForm (x : Nat) (W : QForm) (M : List QClause) :
    substOneFVar x W (matrixToQForm M) =
      qConj (M.map fun c => substOneFVar x W (qclauseToQForm c)) := by
  rw [matrixToQForm, substOneFVar_qConj, List.map_map]
  rfl

/-- Substituting for `l.var` leaves literals on any other variable unchanged. -/
theorem substOneFVar_qlit_ne {k l : QLit} (W : QForm) (hne : k.var ≠ l.var) :
    substOneFVar l.var W (qlitToQForm k) = qlitToQForm k := by
  cases ks : k.sign <;> simp [qlitToQForm, ks, substOneFVar, substFVar, hne]

/-- Substituting `substWitnessOfLit l lForm` for `l.var` turns `qlitNeg l` into `.neg lForm`
for both signs of `l`. -/
theorem substOneFVar_qlit_neg (l : QLit) (lForm : QForm) :
    substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm (qlitNeg l)) = .neg lForm := by
  cases hs : l.sign <;> simp [qlitToQForm, qlitNeg, substWitnessOfLit, hs, substOneFVar, substFVar]

private theorem eq_subst_lit_pos (v : Nat) (lForm : QForm) :
    [lForm] = [substOneFVar v (substWitnessOfLit ⟨v, true⟩ lForm) (qlitToQForm ⟨v, true⟩)] := by
  simp [qlitToQForm, substWitnessOfLit, substOneFVar, substFVar]

private theorem eq_subst_lit_neg (v : Nat) (lForm : QForm) :
    [.neg (.neg lForm)] =
      [substOneFVar v (substWitnessOfLit ⟨v, false⟩ lForm) (qlitToQForm ⟨v, false⟩)] := by
  simp [qlitToQForm, substWitnessOfLit, substOneFVar, substFVar]

/-- Derive `[lForm] ⊢ [substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)]`. -/
def substLitToForm : (l : QLit) → (lForm : QForm) → lcQ 0 lForm = true →
    FullGProof [lForm] [substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)]
  | ⟨v, true⟩, lForm, hlF => fullGCastR (eq_subst_lit_pos v lForm) (fullGAx lForm hlF)
  | ⟨v, false⟩, lForm, hlF => fullGCastR (eq_subst_lit_neg v lForm) (fullGDNIntro lForm hlF)

/-- Linear size bound for `substLitToForm`. -/
theorem substLitToForm_size : (l : QLit) → (lForm : QForm) → (hlF : lcQ 0 lForm = true) →
    gDagSize (substLitToForm l lForm hlF) ≤ 6 * qSize lForm + 6
  | ⟨v, true⟩, lForm, hlF => by
      dsimp only [substLitToForm]
      rw [fullGCastR_size, fullGAx_size]
      simp only [seqSize, qListSize]
      omega
  | ⟨v, false⟩, lForm, hlF => by
      dsimp only [substLitToForm]
      rw [fullGCastR_size, fullGDNIntro_size]

/-- Derive `[substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)] ⊢ [lForm]`. -/
def substLitFromForm : (l : QLit) → (lForm : QForm) → lcQ 0 lForm = true →
    FullGProof [substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)] [lForm]
  | ⟨v, true⟩, lForm, hlF => fullGCastL (eq_subst_lit_pos v lForm) (fullGAx lForm hlF)
  | ⟨v, false⟩, lForm, hlF => fullGCastL (eq_subst_lit_neg v lForm) (fullGDNElim lForm hlF)

/-- Linear size bound for `substLitFromForm`. -/
theorem substLitFromForm_size : (l : QLit) → (lForm : QForm) → (hlF : lcQ 0 lForm = true) →
    gDagSize (substLitFromForm l lForm hlF) ≤ 6 * qSize lForm + 6
  | ⟨v, true⟩, lForm, hlF => by
      dsimp only [substLitFromForm]
      rw [fullGCastL_size, fullGAx_size]
      simp only [seqSize, qListSize]
      omega
  | ⟨v, false⟩, lForm, hlF => by
      dsimp only [substLitFromForm]
      rw [fullGCastL_size, fullGDNElim_size]

/-- Unary cut composition `[A] ⊢ [B]` and `[B] ⊢ [C]` yielding `[A] ⊢ [C]`. -/
def fullGCutUnary {A B C : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [A] [B]) (d₂ : FullGProof [B] [C]) : FullGProof [A] [C] :=
  have hA : lcQ 0 A = true := (fullGProof_all_lcQ d₁).1 A List.mem_cons_self
  have hC : lcQ 0 C = true := (fullGProof_all_lcQ d₂).2 C List.mem_cons_self
  fullGCut B hB
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) C B (fullGWeakenR C hC d₁))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := []) A B (fullGWeakenL A hA d₂))

/-- Linear size bound for `fullGCutUnary`. -/
theorem fullGCutUnary_size {A B C : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [A] [B]) (d₂ : FullGProof [B] [C]) :
    gDagSize (fullGCutUnary hB d₁ d₂) ≤
      gDagSize d₁ + gDagSize d₂ + 5 * (qSize A + qSize B + qSize C + 1) := by
  dsimp only [fullGCutUnary]
  rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGExchangeL_size, fullGWeakenL_size]
  simp only [List.nil_append, seqSize, qListSize]; omega

/-- Sum of hint-list lengths across a `hasQRAT` hint table `H`. -/
def totalHints (H : List (QClause × List QClause)) : Nat :=
  (H.map fun p => p.2.length).sum

/-- Every `lookupHints H D` list has length at most `totalHints H`. -/
theorem length_lookupHints_le (H : List (QClause × List QClause)) (D : QClause) :
    (lookupHints H D).length ≤ totalHints H := by
  unfold lookupHints totalHints
  cases h : H.find? (fun p => decide (p.1 = D)) with
  | none => exact Nat.zero_le _
  | some p =>
      have hmem : p ∈ H := List.mem_of_find?_eq_some h
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun q : QClause × List QClause => q.2.length) hmem)

/-- Length-parameterized polynomial bound corresponding to `atCheckBudget`. -/
def atCheckLenBudget (F : List QClause) (nC nHints : Nat) : Nat :=
  nHints * rupStepBudget F (nC + nHints) +
    (nC + 2) * (300 * (nC + 2) * (nC + 2) +
      (4 * nC + 34) * (qSize (matrixToQForm F) + 11 * nC + 24))

/-- Monotonicity of `atCheckLenBudget` in clause length and hint count. -/
theorem atCheckLenBudget_mono (F : List QClause) {c₁ c₂ h₁ h₂ : Nat}
    (hc : c₁ ≤ c₂) (hh : h₁ ≤ h₂) :
    atCheckLenBudget F c₁ h₁ ≤ atCheckLenBudget F c₂ h₂ := by
  simp only [atCheckLenBudget]
  have hm1 : h₁ * rupStepBudget F (c₁ + h₁) ≤ h₂ * rupStepBudget F (c₂ + h₂) :=
    Nat.mul_le_mul hh (rupStepBudget_mono F (by omega))
  have hm2 : (c₁ + 2) * (300 * (c₁ + 2) * (c₁ + 2) +
      (4 * c₁ + 34) * (qSize (matrixToQForm F) + 11 * c₁ + 24)) ≤
      (c₂ + 2) * (300 * (c₂ + 2) * (c₂ + 2) +
        (4 * c₂ + 34) * (qSize (matrixToQForm F) + 11 * c₂ + 24)) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left 300 (by omega)) (by omega))
      (Nat.mul_le_mul (by omega) (by omega)))
  exact Nat.add_le_add hm1 hm2

/-- Clauses of `F` containing the negated literal `qlitNeg l`. -/
def negClauses (F : List QClause) (l : QLit) : List QClause :=
  F.filter (fun D => decide (qlitNeg l ∈ D))

/-- Compiled outer-part clause `O_D` relative to variable `x`. -/
abbrev outerClauseQForm (P : Prefix) (x : Nat) (D : QClause) : QForm :=
  qclauseToQForm (outerPart P x D)

/-- Outer-satisfaction conjunction `⋀_{D ∈ negClauses F l} O_D` for `QRATA`. -/
abbrev qratExistCond (P : Prefix) (F : List QClause) (l : QLit) : QForm :=
  qConj ((negClauses F l).map (outerClauseQForm P l.var))

/-- Positive literal witness `l ∨ ⋀_{D ∈ negClauses F l} O_D` for `QRATA`. -/
abbrev qratExistLitForm (P : Prefix) (F : List QClause) (l : QLit) : QForm :=
  .or (qlitToQForm l) (qratExistCond P F l)

/-- Existential repair substitution `W` for `l.var` in `QRATA`. -/
abbrev qratExistSubst (P : Prefix) (F : List QClause) (l : QLit) : QForm :=
  substWitnessOfLit l (qratExistLitForm P F l)

/-- Filtering a list does not increase its mapped `qListSize`. -/
theorem qListSize_filter_le {α : Type} (g : α → QForm) (p : α → Bool) :
    ∀ xs : List α, qListSize ((xs.filter p).map g) ≤ qListSize (xs.map g)
  | [] => by simp [qListSize]
  | x :: xs => by
      have ih := qListSize_filter_le g p xs
      by_cases hx : p x = true
      · simp [hx, qListSize]; omega
      · simp only [Bool.not_eq_true] at hx; simp [hx, qListSize]; omega

/-- Upper bound on the size of compiled outer-part clause `O_D`. -/
theorem qSize_outerClause_le (P : Prefix) (x : Nat) (D : QClause) :
    qSize (outerClauseQForm P x D) ≤ 3 * D.length + 1 :=
  Nat.le_trans (qSize_qclauseToQForm_le (outerPart P x D))
    (by have : (outerPart P x D).length ≤ D.length := List.length_filter_le _ D; omega)

/-- Total mapped size bound for outer-part clauses over a clause list. -/
theorem qListSize_map_outer_le (P : Prefix) (x : Nat) :
    ∀ (xs : List QClause),
      qListSize (xs.map (outerClauseQForm P x)) ≤ 3 * qListSize (xs.map qclauseToQForm) + xs.length
  | [] => by simp [qListSize]
  | D :: Ds => by
      have h1 := qSize_outerClause_le P x D; have h2 := qClause_length_le_qSize D
      have ih := qListSize_map_outer_le P x Ds; simp only [List.map_cons, qListSize, List.length_cons]; omega

/-- `qratExistCond P F l` is quantifier-free (`IsQFree`). -/
theorem isQFree_qratExistCond (P : Prefix) (F : List QClause) (l : QLit) :
    IsQFree (qratExistCond P F l) = true := by
  refine isQFree_qConj fun φ hφ => ?_
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hφ
  exact isQFree_qclauseToQForm (outerPart P l.var D)

/-- `qratExistLitForm P F l` is quantifier-free (`IsQFree`). -/
theorem isQFree_qratExistLitForm (P : Prefix) (F : List QClause) (l : QLit) :
    IsQFree (qratExistLitForm P F l) = true := by
  have h1 := isQFree_qlitToQForm l
  have h2 := isQFree_qratExistCond P F l
  simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `qratExistSubst P F l` is quantifier-free (`IsQFree`). -/
theorem isQFree_qratExistSubst (P : Prefix) (F : List QClause) (l : QLit) :
    IsQFree (qratExistSubst P F l) = true :=
  isQFree_substWitnessOfLit l (isQFree_qratExistLitForm P F l)

/-- `qratExistCond P F l` has size `≤ 3 * qSize (matrixToQForm F) + 1`. -/
theorem qSize_qratExistCond_le (P : Prefix) (F : List QClause) (l : QLit) :
    qSize (qratExistCond P F l) ≤ 3 * qSize (matrixToQForm F) + 1 := by
  dsimp only [qratExistCond, negClauses]
  rw [qSize_qConj, List.length_map]
  have h1 := qListSize_map_outer_le P l.var (F.filter fun D => decide (qlitNeg l ∈ D))
  have h2 := qListSize_filter_le qclauseToQForm (fun D => decide (qlitNeg l ∈ D)) F
  have h3 : (F.filter fun D => decide (qlitNeg l ∈ D)).length ≤ F.length :=
    List.length_filter_le _ F
  have hqF : qSize (matrixToQForm F) = qListSize (F.map qclauseToQForm) + F.length + 1 := by
    simp only [matrixToQForm, qSize_qConj, List.length_map]
  omega

/-- `qratExistSubst P F l` has size `≤ 4 * qSize (matrixToQForm F) + 6`. -/
theorem qSize_qratExistSubst_le (P : Prefix) (F : List QClause) (l : QLit) :
    qSize (qratExistSubst P F l) ≤ 4 * qSize (matrixToQForm F) + 6 := by
  dsimp only [qratExistSubst]
  have h1 := qSize_substWitnessOfLit_le l (qratExistLitForm P F l)
  have h2 := qSize_qratExistCond_le P F l
  have h3 := qSize_qlitToQForm_le l
  have hlit : qSize (qratExistLitForm P F l) =
      qSize (qlitToQForm l) + qSize (qratExistCond P F l) + 1 := rfl
  omega

/-- If every formula in `fs` avoids free variable `v`, so does `qConj fs`. -/
theorem usesVarQ_qConj_false {v : Nat} :
    ∀ {fs : List QForm}, (∀ f ∈ fs, usesVarQ v f = false) → usesVarQ v (qConj fs) = false
  | [], _ => rfl
  | f :: fs, h => by
      simp only [qConj, usesVarQ, Bool.or_eq_false_iff]
      exact ⟨h f List.mem_cons_self, usesVarQ_qConj_false fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Every variable `v ≠ l.var` with `¬ levelOf P v < levelOf P l.var` is absent from
`qratExistCond P F l` and `qratExistSubst P F l`. -/
theorem usesVarQ_qratExistSubst_false {P : Prefix} {F : List QClause} {l : QLit} {v : Nat}
    (hne : v ≠ l.var) (hlev : ∀ w, levelOf P w < levelOf P l.var → v ≠ w) :
    usesVarQ v (qratExistSubst P F l) = false := by
  dsimp only [qratExistSubst, qratExistLitForm]
  rw [usesVarQ_substWitnessOfLit, usesVarQ]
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

private theorem all_lcQ_subst_clause (x : Nat) (W : QForm) (hW : lcQ 0 W = true) (C : QClause) :
    ∀ f ∈ C.map (fun k => substOneFVar x W (qlitToQForm k)), lcQ 0 f = true := by
  intro f hf
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  exact lcQ_substOneFVar0 x hW (lcQ_qlitToQForm k)

private theorem eq_subst_clause (x : Nat) (W : QForm) (C : QClause) :
    [qDisj (C.map (fun k => substOneFVar x W (qlitToQForm k)))] =
      [substOneFVar x W (qclauseToQForm C)] := by
  rw [substOneFVar_qclauseToQForm]

/-- Inject substituted literal `k ∈ C` into substituted clause `C[W/l.var]`. -/
def injSubstLitToClause (l : QLit) (lForm : QForm) (hlF : lcQ 0 lForm = true)
    (C : QClause) {k : QLit} (hk : k ∈ C) :
    FullGProof [substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm k)]
      [substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)] :=
  let W := substWitnessOfLit l lForm
  fullGCastR (eq_subst_clause l.var W C)
    (fullGDisjInjMem (C.map fun m => substOneFVar l.var W (qlitToQForm m))
      (List.mem_map_of_mem hk)
      (all_lcQ_subst_clause l.var W (lcQ_substWitnessOfLit l hlF) C))

/-- Cubic size bound for `injSubstLitToClause`. -/
theorem injSubstLitToClause_size (l : QLit) (lForm : QForm) (hlF : lcQ 0 lForm = true)
    (C : QClause) {k : QLit} (hk : k ∈ C) :
    gDagSize (injSubstLitToClause l lForm hlF C hk) ≤
      16 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) := by
  dsimp only [injSubstLitToClause]; rw [fullGCastR_size]
  have hi := fullGDisjInjMem_size
    (C.map fun m => substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm m))
    (List.mem_map_of_mem hk) (all_lcQ_subst_clause l.var _ (lcQ_substWitnessOfLit l hlF) C)
  rw [List.length_map] at hi; have hW := qSize_substWitnessOfLit_le l lForm
  have hql : qListSize (C.map fun m => substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm m)) ≤
      (3 * C.length + 1) * (qSize lForm + 1) := by
    have hq1 : qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)) =
        qListSize (C.map fun m => substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm m)) +
          C.length + 1 := by rw [substOneFVar_qclauseToQForm, qSize_qDisj, List.length_map]
    have hq2 := qSize_substOneFVar_le l.var (substWitnessOfLit l lForm) (qclauseToQForm C)
    have hq3 := qSize_qclauseToQForm_le C; have hm := Nat.mul_le_mul hq3 hW; omega
  have h31 : (3 * C.length + 1) * (qSize lForm + 1) + C.length + 4 ≤
      4 * (C.length + 2) * (qSize lForm + 2) := by
    have hm1 : (3 * C.length + 1) * (qSize lForm + 1) ≤ 3 * ((C.length + 2) * (qSize lForm + 2)) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
    have hm2 : C.length + 4 ≤ (C.length + 2) * (qSize lForm + 2) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ qSize lForm + 2))
    have h4e : 4 * (C.length + 2) * (qSize lForm + 2) =
        3 * ((C.length + 2) * (qSize lForm + 2)) + (C.length + 2) * (qSize lForm + 2) := by
      rw [Nat.mul_assoc 4, Nat.succ_mul]
    omega
  have hql_step : qListSize
      (C.map fun m => substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm m)) +
      C.length + 4 ≤ (3 * C.length + 1) * (qSize lForm + 1) + C.length + 4 := by
    omega
  have hmul := Nat.mul_le_mul (by omega : 4 * (C.length + 1) ≤ 4 * (C.length + 2))
    (Nat.le_trans hql_step h31)
  have hassoc : 4 * (C.length + 2) * (4 * (C.length + 2) * (qSize lForm + 2)) =
      16 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) := by
    calc 4 * (C.length + 2) * (4 * (C.length + 2) * (qSize lForm + 2))
        = (4 * (C.length + 2) * 4) * (C.length + 2) * (qSize lForm + 2) := by simp only [Nat.mul_assoc]
      _ = (4 * 4 * (C.length + 2)) * (C.length + 2) * (qSize lForm + 2) := by
          rw [Nat.mul_assoc 4 (C.length + 2) 4, Nat.mul_comm (C.length + 2) 4]; simp only [Nat.mul_assoc]
      _ = 16 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) := rfl
  exact Nat.le_trans hi (Nat.le_trans hmul (Nat.le_of_eq hassoc))

/-- Size bound for substituted clause `substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)`. -/
theorem qSize_substClause_le (l : QLit) (lForm : QForm) (C : QClause) :
    qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)) ≤
      (3 * C.length + 1) * (qSize lForm + 1) :=
  Nat.le_trans (qSize_substOneFVar_le l.var (substWitnessOfLit l lForm) (qclauseToQForm C))
    (Nat.mul_le_mul (qSize_qclauseToQForm_le C) (qSize_substWitnessOfLit_le l lForm))

private def litToSubstClause (l : QLit) (lForm : QForm) (hlF : lcQ 0 lForm = true)
    (C : QClause) (hlC : l ∈ C) (k : QLit)
    (h_fromLit : FullGProof [qlitToQForm l] [lForm])
    (hkC : k ∈ C) :
    FullGProof [qlitToQForm k]
      [substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)] :=
  let W := substWitnessOfLit l lForm
  let hW := lcQ_substWitnessOfLit l hlF
  let C_W := substOneFVar l.var W (qclauseToQForm C)
  if hkv : k.var = l.var then
    if hkl : k = l then
      have hstep1 : FullGProof [qlitToQForm l] [substOneFVar l.var W (qlitToQForm l)] :=
        fullGCutUnary hlF h_fromLit (substLitToForm l lForm hlF)
      have hstep2 : FullGProof [qlitToQForm l] [C_W] :=
        fullGCutUnary (lcQ_substOneFVar0 l.var hW (lcQ_qlitToQForm l))
          hstep1 (injSubstLitToClause l lForm hlF C hlC)
      fullGCastL (congrArg (fun m => [qlitToQForm m]) hkl.symm) hstep2
    else
      have hknl : k = qlitNeg l := (eq_or_eq_qlitNeg_of_var_eq hkv).resolve_left hkl
      have hl_inj : FullGProof [lForm] [C_W] :=
        fullGCutUnary (lcQ_substOneFVar0 l.var hW (lcQ_qlitToQForm l))
          (substLitToForm l lForm hlF) (injSubstLitToClause l lForm hlF C hlC)
      have hnl_mem : qlitNeg l ∈ C := hknl ▸ hkC
      have hnl_inj : FullGProof [.neg lForm] [C_W] :=
        fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_neg l lForm))
          (injSubstLitToClause l lForm hlF C hnl_mem)
      have h_em : FullGProof [] [.neg lForm, lForm] :=
        fullGNegR lForm (fullGAx lForm hlF)
      have h_st : FullGProof [] [.neg lForm, lForm, C_W] :=
        fullGStruct
          (fun _ hx => by cases hx)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ hx => by cases hx)
          (fun δ hδ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
            rcases hδ with rfl | rfl | rfl
            · simp [lcQ, hlF]
            · exact hlF
            · exact lcQ_substOneFVar0 l.var hW (lcQ_qclauseToQForm C))
          h_em
      have step1 : FullGProof [] [lForm, C_W] :=
        fullGCut (.neg lForm) (by simp [lcQ, hlF]) h_st
          (fullGWeakenR lForm hlF hnl_inj)
      have step2 : FullGProof [] [C_W] := fullGCut lForm hlF step1 hl_inj
      fullGWeakenL (qlitToQForm k) (lcQ_qlitToQForm k) step2
  else
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_ne W hkv))
      (injSubstLitToClause l lForm hlF C hkC)

private theorem litToSubstClause_size (l : QLit) (lForm : QForm) (hlF : lcQ 0 lForm = true)
    (C : QClause) (hlC : l ∈ C) (k : QLit)
    (h_fromLit : FullGProof [qlitToQForm l] [lForm])
    (hkC : k ∈ C) :
    gDagSize (litToSubstClause l lForm hlF C hlC k h_fromLit hkC) ≤
      gDagSize h_fromLit + 180 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) := by
  dsimp only [litToSubstClause]
  have hk0 := qSize_qlitToQForm_le k
  have hl0 := qSize_qlitToQForm_le l
  have hsW : qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) ≤
      2 * (qSize lForm + 1) :=
    Nat.le_trans (qSize_substOneFVar_le l.var (substWitnessOfLit l lForm) (qlitToQForm l))
      (Nat.mul_le_mul hl0 (qSize_substWitnessOfLit_le l lForm))
  have hsC := qSize_substClause_le l lForm C
  set sqL := (C.length + 2) * (C.length + 2) * (qSize lForm + 2)
  have h16 : 16 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) = 16 * sqL := by
    dsimp only [sqL]; simp only [Nat.mul_assoc]
  have h180 : 180 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) = 180 * sqL := by
    dsimp only [sqL]; simp only [Nat.mul_assoc]
  rw [h180]
  have hCL_sq : (3 * C.length + 1) * (qSize lForm + 1) ≤ 3 * sqL := by
    have h1 : 3 * C.length + 1 ≤ 3 * (C.length + 2) := by omega
    have h2 : (C.length + 2) * (qSize lForm + 2) ≤ sqL := by
      dsimp only [sqL]; rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega : 0 < C.length + 2)
    have h3 : 3 * (C.length + 2) * (qSize lForm + 1) ≤ 3 * sqL :=
      Nat.le_trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul_left 3 h2)
    exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h3
  have hL_sq : qSize lForm + 2 ≤ sqL :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h4L_sq : 4 * (qSize lForm + 2) ≤ sqL :=
    Nat.mul_le_mul_right (qSize lForm + 2)
      (show 4 ≤ (C.length + 2) * (C.length + 2) from
        Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega)))
  have h1_sq : 1 ≤ sqL := by omega
  split
  · split
    · rw [fullGCastL_size]
      have hcu2 := fullGCutUnary_size
        (lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qlitToQForm l))
        (fullGCutUnary hlF h_fromLit (substLitToForm l lForm hlF))
        (injSubstLitToClause l lForm hlF C hlC)
      have hcu1 := fullGCutUnary_size hlF h_fromLit (substLitToForm l lForm hlF)
      have hto := substLitToForm_size l lForm hlF
      have hi := injSubstLitToClause_size l lForm hlF C hlC
      rw [h16] at hi
      omega
    · rename_i hkv hkl
      rw [fullGWeakenL_size, fullGCut_size, fullGCut_size, fullGWeakenR_size]
      have hhl := fullGCutUnary_size
        (lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qlitToQForm l))
        (substLitToForm l lForm hlF) (injSubstLitToClause l lForm hlF C hlC)
      have hst := fullGStruct_size
        (Γ := []) (Γ' := [])
        (Δ := [.neg lForm, lForm])
        (Δ' := [.neg lForm, lForm,
          substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)])
        (fun _ hx => by cases hx)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ hx => by cases hx)
        (fun δ hδ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · simp [lcQ, hlF]
          · exact hlF
          · exact lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm C))
        (fullGNegR lForm (fullGAx lForm hlF))
      have hto := substLitToForm_size l lForm hlF
      have hi1 := injSubstLitToClause_size l lForm hlF C hlC
      have hi2 := injSubstLitToClause_size l lForm hlF C
        (((eq_or_eq_qlitNeg_of_var_eq hkv).resolve_left hkl) ▸ hkC)
      rw [h16] at hi1 hi2
      rw [fullGNegR_size, fullGAx_size] at hst
      rw [fullGCastL_size]
      simp only [seqSize, qListSize, qSize, List.length_cons, List.length_nil] at hst ⊢
      have hst_b : 4 * (0 + 0 + (0 + 1 + 1) + (0 + 1 + 1 + 1) + 1) *
          (0 + 0 + (qSize lForm + 1 + (qSize lForm + 0)) +
            (qSize lForm + 1 + (qSize lForm +
              (qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)) + 0))) +
            0 + 3 + 4) ≤ 100 * sqL := by
        have hb1 : 24 * (4 * qSize lForm +
            qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)) + 8) ≤
            24 * (4 * (qSize lForm + 2) + 3 * sqL) := by
          refine Nat.mul_le_mul_left 24 ?_
          omega
        have hb2 : 24 * (4 * (qSize lForm + 2) + 3 * sqL) =
            24 * (4 * (qSize lForm + 2)) + 24 * (3 * sqL) := Nat.mul_add 24 _ _
        have hm1 : 24 * (4 * (qSize lForm + 2)) ≤ 24 * sqL := Nat.mul_le_mul_left 24 h4L_sq
        omega
      omega
  · rw [fullGCastL_size]
    have hi := injSubstLitToClause_size l lForm hlF C hkC
    rw [h16] at hi
    omega

/-- Lift `[C ∨ O_D] ⊢ [O_D, C[W/l.var]]` using any `[qlitToQForm l] ⊢ [lForm]` derivation. -/
def clauseWithOuterToSubst (P : Prefix) (l : QLit) (lForm : QForm)
    (hlF : lcQ 0 lForm = true) (C D : QClause) (hlC : l ∈ C)
    (h_fromLit : FullGProof [qlitToQForm l] [lForm]) :
    FullGProof [qclauseToQForm (C ++ outerPart P l.var D)]
      [outerClauseQForm P l.var D,
        substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)] :=
  let O_D := outerClauseQForm P l.var D
  let C_W := substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)
  have hO_lc : lcQ 0 O_D = true := lcQ_qclauseToQForm (outerPart P l.var D)
  have hCW_lc : lcQ 0 C_W = true :=
    lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm C)
  have hcast : [qDisj ((C ++ outerPart P l.var D).map qlitToQForm)] =
      [qclauseToQForm (C ++ outerPart P l.var D)] := eq_qclause (C ++ outerPart P l.var D)
  fullGCastL hcast
    (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
      (fun δ hδ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl <;> assumption)
      (C ++ outerPart P l.var D) fun k hk =>
        if hkC : k ∈ C then
          fullGWeakenR O_D hO_lc (litToSubstClause l lForm hlF C hlC k h_fromLit hkC)
        else
          have hkO : k ∈ outerPart P l.var D := (List.mem_append.mp hk).resolve_left hkC
          fullGExchangeR (Δ₁ := []) (Δ₂ := []) C_W O_D
            (fullGWeakenR C_W hCW_lc (injLitToClause (outerPart P l.var D) hkO)))

/-- Polynomial size bound for `clauseWithOuterToSubst`. -/
theorem clauseWithOuterToSubst_size (P : Prefix) (l : QLit) (lForm : QForm)
    (hlF : lcQ 0 lForm = true) (C D : QClause) (hlC : l ∈ C)
    (h_fromLit : FullGProof [qlitToQForm l] [lForm]) :
    gDagSize (clauseWithOuterToSubst P l lForm hlF C D hlC h_fromLit) ≤
      (C.length + D.length + 1) *
        (gDagSize h_fromLit + 200 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) +
          24 * (D.length + 2) * (D.length + 2)) := by
  dsimp only [clauseWithOuterToSubst]
  rw [fullGCastL_size]
  have hOD_le : qSize (outerClauseQForm P l.var D) ≤ 3 * D.length + 1 :=
    qSize_outerClause_le P l.var D
  have hCW_le : qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)) ≤
      (3 * C.length + 1) * (qSize lForm + 1) := qSize_substClause_le l lForm C
  set sqL := (C.length + 2) * (C.length + 2) * (qSize lForm + 2)
  set Dsq := (D.length + 2) * (D.length + 2)
  have h2D_sq : 2 * (D.length + 2) ≤ Dsq :=
    Nat.mul_le_mul (by omega) (Nat.le_refl _)
  have hCW_sq : (3 * C.length + 1) * (qSize lForm + 1) ≤ 3 * sqL := by
    have h1 : 3 * C.length + 1 ≤ 3 * (C.length + 2) := by omega
    have h2 : (C.length + 2) * (qSize lForm + 2) ≤ sqL := by
      dsimp only [sqL]; rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega : 0 < C.length + 2)
    have h3 : 3 * (C.length + 2) * (qSize lForm + 1) ≤ 3 * sqL :=
      Nat.le_trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul_left 3 h2)
    exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h3
  set B_leaf := gDagSize h_fromLit + 188 * sqL + 20 * Dsq
  refine Nat.le_trans (fullGDisjLMap_size qlitToQForm _ _ (C ++ outerPart P l.var D) B_leaf _ ?_) ?_
  · intro k hk
    split
    · rename_i hkC
      rw [fullGWeakenR_size]
      have hl1 := litToSubstClause_size l lForm hlF C hlC k h_fromLit hkC
      have hk0 := qSize_qlitToQForm_le k
      simp only [seqSize, qListSize]
      have h180 : 180 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) = 180 * sqL := by
        dsimp only [sqL]; simp only [Nat.mul_assoc]
      rw [h180] at hl1
      dsimp only [B_leaf]
      omega
    · rename_i hnkC
      rw [fullGExchangeR_size, fullGWeakenR_size]
      have hkO : k ∈ outerPart P l.var D := (List.mem_append.mp hk).resolve_left hnkC
      have hi := injLitToClause_size (outerPart P l.var D) hkO
      have hOlen : (outerPart P l.var D).length ≤ D.length := by
        dsimp only [outerPart]; exact List.length_filter_le _ D
      have h12 : 12 * ((outerPart P l.var D).length + 2) * ((outerPart P l.var D).length + 2) ≤
          12 * Dsq := by
        have hm := Nat.mul_le_mul
          (Nat.mul_le_mul_left 12 (by omega : (outerPart P l.var D).length + 2 ≤ D.length + 2))
          (by omega : (outerPart P l.var D).length + 2 ≤ D.length + 2)
        dsimp only [Dsq]
        rw [Nat.mul_assoc 12 (D.length + 2)] at hm
        exact hm
      have hk0 := qSize_qlitToQForm_le k
      simp only [seqSize, qListSize, List.nil_append]
      dsimp only [B_leaf]
      omega
  · have hlen : (C ++ outerPart P l.var D).length ≤ C.length + D.length := by
      rw [List.length_append]
      have : (outerPart P l.var D).length ≤ D.length := by
        dsimp only [outerPart]; exact List.length_filter_le _ D
      omega
    have hql := qListSize_map_qlitToQForm_le (C ++ outerPart P l.var D)
    simp only [seqSize, qListSize]
    have h200 : 200 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) = 200 * sqL := by
      dsimp only [sqL]; simp only [Nat.mul_assoc]
    have h24 : 24 * (D.length + 2) * (D.length + 2) = 24 * Dsq := by
      dsimp only [Dsq]; rw [Nat.mul_assoc]
    rw [h200, h24]
    refine Nat.mul_le_mul (by omega) ?_
    dsimp only [B_leaf]
    have hC_sq : C.length + 2 ≤ sqL :=
      Nat.le_trans (Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ C.length + 2)))
        (Nat.le_mul_of_pos_right _ (by omega : 0 < qSize lForm + 2))
    omega

/-- Cut `[A] ⊢ [B]` with `[B] ⊢ [R₁, R₂]` in `FullGProof`. -/
def fullGCut1to2 {A B R₁ R₂ : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [A] [B]) (d₂ : FullGProof [B] [R₁, R₂]) : FullGProof [A] [R₁, R₂] :=
  have hd1 := fullGProof_all_lcQ d₁
  have hd2 := fullGProof_all_lcQ d₂
  have d1' : FullGProof [A] [B, R₁, R₂] :=
    fullGStruct (fun _ h => h)
      (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_cons_self) hd1.1
      (fun δ hδ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hd1.2 _ List.mem_cons_self
        · exact hd2.2 _ List.mem_cons_self
        · exact hd2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)) d₁
  have d2' : FullGProof [B, A] [R₁, R₂] :=
    fullGStruct
      (fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self) (fun _ h => h)
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl
        · exact hd2.1 _ List.mem_cons_self
        · exact hd1.1 _ List.mem_cons_self) hd2.2 d₂
  fullGCut B hB d1' d2'

/-- Linear size bound for `fullGCut1to2`. -/
theorem fullGCut1to2_size {A B R₁ R₂ : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [A] [B]) (d₂ : FullGProof [B] [R₁, R₂]) :
    gDagSize (fullGCut1to2 hB d₁ d₂) ≤
      gDagSize d₁ + gDagSize d₂ + 120 * (qSize A + qSize B + qSize R₁ + qSize R₂ + 6) := by
  dsimp only [fullGCut1to2]; rw [fullGCut_size]
  have hs1 := fullGStruct_size
    (Γ := [A]) (Γ' := [A]) (Δ := [B]) (Δ' := [B, R₁, R₂])
    (fun _ h => h) (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_cons_self)
    (fullGProof_all_lcQ d₁).1
    (fun δ hδ => by
      have hd1 := fullGProof_all_lcQ d₁; have hd2 := fullGProof_all_lcQ d₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact hd1.2 _ List.mem_cons_self
      · exact hd2.2 _ List.mem_cons_self
      · exact hd2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)) d₁
  have hs2 := fullGStruct_size
    (Γ := [B]) (Γ' := [B, A]) (Δ := [R₁, R₂]) (Δ' := [R₁, R₂])
    (fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self) (fun _ h => h)
    (fun γ hγ => by
      have hd1 := fullGProof_all_lcQ d₁; have hd2 := fullGProof_all_lcQ d₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact hd2.1 _ List.mem_cons_self
      · exact hd1.1 _ List.mem_cons_self)
    (fullGProof_all_lcQ d₂).2 d₂
  simp only [seqSize, qListSize, List.length_cons, List.length_nil] at hs1 hs2 ⊢; omega

/-- `F.length + 1 ≤ qSize (matrixToQForm F)`. -/
theorem matrix_length_le_qSize (F : List QClause) : F.length + 1 ≤ qSize (matrixToQForm F) := by
  simp only [matrixToQForm, qSize_qConj, List.length_map]; omega

/-- Product bound `(k₁ * Q) * (k₂ * Q) = (k₁ * k₂) * Q ^ 2`. -/
theorem mul_lin_lin {a b k₁ k₂ Q : Nat} (ha : a ≤ k₁ * Q) (hb : b ≤ k₂ * Q) :
    a * b ≤ (k₁ * k₂) * Q ^ 2 :=
  Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq (by
    rw [Nat.mul_assoc k₁, Nat.mul_left_comm Q k₂ Q, ← Nat.mul_assoc k₁ k₂, Nat.pow_two]))

/-- Product bound `(k₁ * Q) * (k₂ * Q ^ n) = (k₁ * k₂) * Q ^ (n + 1)`. -/
theorem mul_lin_pow {a b k₁ k₂ Q n : Nat} (ha : a ≤ k₁ * Q) (hb : b ≤ k₂ * Q ^ n) :
    a * b ≤ (k₁ * k₂) * Q ^ (n + 1) :=
  Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq (by
    rw [Nat.mul_assoc k₁, Nat.mul_left_comm Q k₂ (Q ^ n), ← Nat.mul_assoc k₁ k₂,
      Nat.pow_succ, Nat.mul_comm (Q ^ n) Q]))

/-- Product bound `(k₁ * Q ^ n) * (k₂ * Q) = (k₁ * k₂) * Q ^ (n + 1)`. -/
theorem mul_pow_lin {a b k₁ k₂ Q n : Nat} (ha : a ≤ k₁ * Q ^ n) (hb : b ≤ k₂ * Q) :
    a * b ≤ (k₁ * k₂) * Q ^ (n + 1) :=
  Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq (by
    rw [Nat.mul_assoc k₁, Nat.mul_left_comm (Q ^ n) k₂ Q, ← Nat.mul_assoc k₁ k₂, Nat.pow_succ]))

/-- Quartic polynomial upper bound for `atCheckLenBudget`. -/
theorem atCheckLenBudget_poly_le (F : List QClause) (nC nHints : Nat) :
    atCheckLenBudget F nC nHints ≤
      1300 * (qSize (matrixToQForm F) + nC + nHints + 2) ^ 4 := by
  dsimp only [atCheckLenBudget, rupStepBudget]
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + nC + nHints + 2 ≤ Q →
      nHints *
        (16 * (F.length + (nC + nHints) + 7) *
            (5 * qSize (matrixToQForm F) + 6 * (nC + nHints) + F.length + 16) +
          (qSize (matrixToQForm F) + 1) *
            (4 * ((nC + nHints) + 7) * (3 * (nC + nHints) + 16) +
              7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36) +
          3 * (qSize (matrixToQForm F) + 2 * (nC + nHints) + 8)) +
        (nC + 2) *
          (300 * (nC + 2) * (nC + 2) +
            (4 * nC + 34) * (qSize (matrixToQForm F) + 11 * nC + 24)) ≤
      1300 * Q ^ 4 by
    exact hmain (qSize (matrixToQForm F) + nC + nHints + 2) (Nat.le_refl _)
  intro Q hQle
  have hqF_pos := qSize_pos (matrixToQForm F)
  have hFl := matrix_length_le_qSize F
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ3_4 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
  have hQ1_3 : Q ≤ Q ^ 3 := Nat.le_trans hQ1_2 hQ2_3
  have hrup :
      16 * (F.length + (nC + nHints) + 7) *
          (5 * qSize (matrixToQForm F) + 6 * (nC + nHints) + F.length + 16) +
        (qSize (matrixToQForm F) + 1) *
          (4 * ((nC + nHints) + 7) * (3 * (nC + nHints) + 16) +
            7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36) +
        3 * (qSize (matrixToQForm F) + 2 * (nC + nHints) + 8) ≤ 700 * Q ^ 3 := by
    have ht1 : 16 * (F.length + (nC + nHints) + 7) *
        (5 * qSize (matrixToQForm F) + 6 * (nC + nHints) + F.length + 16) ≤ 512 * Q ^ 3 :=
      Nat.le_trans (mul_lin_lin (by omega : 16 * (F.length + (nC + nHints) + 7) ≤ 64 * Q)
        (by omega : 5 * qSize (matrixToQForm F) + 6 * (nC + nHints) + F.length + 16 ≤ 8 * Q))
        (Nat.mul_le_mul_left 512 hQ2_3)
    have ht2_in : 4 * ((nC + nHints) + 7) * (3 * (nC + nHints) + 16) +
        (7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36) ≤ 146 * Q ^ 2 := by
      have hin1 : 4 * ((nC + nHints) + 7) * (3 * (nC + nHints) + 16) ≤ 128 * Q ^ 2 :=
        mul_lin_lin (by omega : 4 * ((nC + nHints) + 7) ≤ 16 * Q)
          (by omega : 3 * (nC + nHints) + 16 ≤ 8 * Q)
      have hin2 : 7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36 ≤ 18 * Q ^ 2 :=
        Nat.le_trans (by omega : 7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36 ≤ 18 * Q)
          (Nat.mul_le_mul_left 18 hQ1_2)
      have ha := Nat.add_le_add hin1 hin2
      rw [← Nat.add_mul] at ha
      exact ha
    have ht2 : (qSize (matrixToQForm F) + 1) *
        (4 * ((nC + nHints) + 7) * (3 * (nC + nHints) + 16) +
          7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36) ≤ 146 * Q ^ 3 := by
      have hrew : 4 * ((nC + nHints) + 7) * (3 * (nC + nHints) + 16) +
          7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36 =
          4 * ((nC + nHints) + 7) * (3 * (nC + nHints) + 16) +
          (7 * qSize (matrixToQForm F) + 4 * (nC + nHints) + 36) := by omega
      rw [hrew]
      exact mul_lin_pow (by omega : qSize (matrixToQForm F) + 1 ≤ 1 * Q) ht2_in
    have ht3 : 3 * (qSize (matrixToQForm F) + 2 * (nC + nHints) + 8) ≤ 12 * Q ^ 3 :=
      Nat.le_trans (by omega : 3 * (qSize (matrixToQForm F) + 2 * (nC + nHints) + 8) ≤ 12 * Q)
        (Nat.mul_le_mul_left 12 hQ1_3)
    have hsum := Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
    rw [← Nat.add_mul, ← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 3) (by decide : 512 + 146 + 12 ≤ 700))
  have hm1 := mul_lin_pow (by omega : nHints ≤ 1 * Q) hrup
  have hm2 : (nC + 2) * (300 * (nC + 2) * (nC + 2) +
      (4 * nC + 34) * (qSize (matrixToQForm F) + 11 * nC + 24)) ≤ 504 * Q ^ 4 := by
    have ha : 300 * (nC + 2) * (nC + 2) ≤ 300 * Q ^ 2 :=
      mul_lin_lin (by omega : 300 * (nC + 2) ≤ 300 * Q) (by omega : nC + 2 ≤ 1 * Q)
    have hb : (4 * nC + 34) * (qSize (matrixToQForm F) + 11 * nC + 24) ≤ 204 * Q ^ 2 :=
      mul_lin_lin (by omega : 4 * nC + 34 ≤ 17 * Q)
        (by omega : qSize (matrixToQForm F) + 11 * nC + 24 ≤ 12 * Q)
    have hin := Nat.add_le_add ha hb
    rw [← Nat.add_mul] at hin
    exact Nat.le_trans (mul_lin_pow (by omega : nC + 2 ≤ 1 * Q) hin) (Nat.mul_le_mul_left 504 hQ3_4)
  have hsum := Nat.add_le_add hm1 hm2
  rw [← Nat.add_mul] at hsum
  exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 4) (by decide : 700 + 504 ≤ 1300))

/-- Membership iff in `negClauses F l`. -/
theorem mem_negClauses_iff {F : List QClause} {l : QLit} {D : QClause} :
    D ∈ negClauses F l ↔ D ∈ F ∧ qlitNeg l ∈ D := by
  simp only [negClauses, List.mem_filter, decide_eq_true_eq]

/-- Extract individual `atCheck` proof obligation from `hasQRAT P F C l H = true`. -/
theorem atCheck_of_hasQRAT {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)} (hqr : hasQRAT P F C l H = true)
    {D : QClause} (hDF : D ∈ F) (hnl : qlitNeg l ∈ D) :
    atCheck F (C ++ outerPart P l.var D) (lookupHints H D) = true := by
  have hD' := List.all_eq_true.mp hqr D hDF; rwa [decide_eq_true hnl, Bool.not_true, Bool.false_or] at hD'

private def existLitFormFromLit (P : Prefix) (F : List QClause) (l : QLit) :
    FullGProof [qlitToQForm l] [qratExistLitForm P F l] :=
  let kCond := qratExistCond P F l
  have hk : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  fullGOrR (qlitToQForm l) kCond
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) kCond (qlitToQForm l)
      (fullGWeakenR kCond hk (fullGAx (qlitToQForm l) (lcQ_qlitToQForm l))))

private theorem existLitFormFromLit_size (P : Prefix) (F : List QClause) (l : QLit) :
    gDagSize (existLitFormFromLit P F l) ≤ 10 * qSize (matrixToQForm F) + 30 := by
  dsimp only [existLitFormFromLit]
  rw [fullGOrR_size, fullGExchangeR_size, fullGWeakenR_size, fullGAx_size]
  have h1 := qSize_qratExistCond_le P F l
  have h2 := qSize_qlitToQForm_le l
  simp only [List.nil_append, seqSize, qListSize, qSize]
  omega

private def existLitFormFromCond (P : Prefix) (F : List QClause) (l : QLit) :
    FullGProof [qratExistCond P F l] [qratExistLitForm P F l] :=
  let kCond := qratExistCond P F l
  have hk : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  fullGOrR (qlitToQForm l) kCond
    (fullGWeakenR (qlitToQForm l) (lcQ_qlitToQForm l) (fullGAx kCond hk))

private theorem existLitFormFromCond_size (P : Prefix) (F : List QClause) (l : QLit) :
    gDagSize (existLitFormFromCond P F l) ≤ 20 * qSize (matrixToQForm F) + 20 := by
  dsimp only [existLitFormFromCond]
  rw [fullGOrR_size, fullGWeakenR_size, fullGAx_size]
  have h1 := qSize_qratExistCond_le P F l
  have h2 := qSize_qlitToQForm_le l
  simp only [seqSize, qListSize, qSize]
  omega

private def existCondToClauseSubst (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (hlC : l ∈ C) :
    FullGProof [qratExistCond P F l]
      [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm C)] :=
  let lForm := qratExistLitForm P F l
  have hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hW : lcQ 0 (substWitnessOfLit l lForm) = true := lcQ_substWitnessOfLit l hlF
  fullGCutUnary (lcQ_substOneFVar0 l.var hW (lcQ_qlitToQForm l))
    (fullGCutUnary hlF (existLitFormFromCond P F l) (substLitToForm l lForm hlF))
    (injSubstLitToClause l lForm hlF C hlC)

private theorem existCondToClauseSubst_size (P : Prefix) (F : List QClause) (C : QClause)
    (l : QLit) (hlC : l ∈ C) :
    gDagSize (existCondToClauseSubst P F C l hlC) ≤
      140 * (C.length + 2) * (C.length + 2) * (qSize (matrixToQForm F) + 2) := by
  dsimp only [existCondToClauseSubst]
  let lForm := qratExistLitForm P F l
  have hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hW : lcQ 0 (substWitnessOfLit l lForm) = true := lcQ_substWitnessOfLit l hlF
  have hcu2 := fullGCutUnary_size (lcQ_substOneFVar0 l.var hW (lcQ_qlitToQForm l))
    (fullGCutUnary hlF (existLitFormFromCond P F l) (substLitToForm l lForm hlF))
    (injSubstLitToClause l lForm hlF C hlC)
  have hcu1 := fullGCutUnary_size hlF (existLitFormFromCond P F l) (substLitToForm l lForm hlF)
  have hfc := existLitFormFromCond_size P F l
  have hto := substLitToForm_size l lForm hlF
  have hinj := injSubstLitToClause_size l lForm hlF C hlC
  have hk := qSize_qratExistCond_le P F l
  have hl0 := qSize_qlitToQForm_le l
  have hlit : qSize lForm ≤ 3 * qSize (matrixToQForm F) + 4 := by
    dsimp only [lForm]; simp only [qSize]; omega
  have hw := qSize_substWitnessOfLit_le l lForm
  have hsL : qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) ≤
      6 * (qSize (matrixToQForm F) + 2) :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ (qlitToQForm l))
      (Nat.le_trans (Nat.mul_le_mul hl0 hw) (by omega))
  have hsC := qSize_substClause_le l lForm C
  set sqF := (C.length + 2) * (C.length + 2) * (qSize (matrixToQForm F) + 2)
  have h140 : 140 * (C.length + 2) * (C.length + 2) * (qSize (matrixToQForm F) + 2) = 140 * sqF := by
    dsimp only [sqF]; simp only [Nat.mul_assoc]
  rw [h140]
  have h4F : 4 * (qSize (matrixToQForm F) + 2) ≤ sqF :=
    Nat.mul_le_mul_right _ (show 4 ≤ (C.length + 2) * (C.length + 2) from
      Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega)))
  have hqF_sq : qSize (matrixToQForm F) + 2 ≤ sqF := by omega
  have hm3 : (3 * C.length + 1) * (qSize lForm + 1) ≤ 9 * sqF := by
    have h1 := Nat.mul_le_mul (by omega : 3 * C.length + 1 ≤ 3 * (C.length + 2))
      (by omega : qSize lForm + 1 ≤ 3 * (qSize (matrixToQForm F) + 2))
    have h2 : (C.length + 2) * (qSize (matrixToQForm F) + 2) ≤ sqF := by
      dsimp only [sqF]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have h3 : 3 * (C.length + 2) * (3 * (qSize (matrixToQForm F) + 2)) =
        9 * ((C.length + 2) * (qSize (matrixToQForm F) + 2)) := by
      rw [Nat.mul_assoc 3, Nat.mul_left_comm (C.length + 2) 3, ← Nat.mul_assoc 3 3]
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h3) (Nat.mul_le_mul_left 9 h2))
  have hm16 : 16 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) ≤ 48 * sqF := by
    have h1 := Nat.mul_le_mul_left (16 * (C.length + 2) * (C.length + 2))
      (by omega : qSize lForm + 2 ≤ 3 * (qSize (matrixToQForm F) + 2))
    have heq1 : 16 * (C.length + 2) * (C.length + 2) * (3 * (qSize (matrixToQForm F) + 2)) =
        48 * sqF := by
      simp only [sqF, Nat.mul_assoc]
      rw [Nat.mul_left_comm (C.length + 2) 3, Nat.mul_left_comm (C.length + 2) 3,
        Nat.mul_left_comm 16 3, ← Nat.mul_assoc 3 16, show 3 * 16 = 48 from rfl]
    exact Nat.le_trans h1 (Nat.le_of_eq heq1)
  have h1sq : 1 ≤ sqF := by
    dsimp only [sqF]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hfc_sq : gDagSize (existLitFormFromCond P F l) ≤ 5 * sqF := by omega
  have hto_sq : gDagSize (substLitToForm l lForm hlF) ≤ 5 * sqF := by omega
  have hinj_sq : gDagSize (injSubstLitToClause l lForm hlF C hlC) ≤ 48 * sqF :=
    Nat.le_trans hinj hm16
  have hcu1_ov : 5 * (qSize (qratExistCond P F l) + qSize lForm +
      qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) + 1) ≤ 17 * sqF := by
    omega
  have hcu2_ov : 5 * (qSize (qratExistCond P F l) +
      qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) +
      qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm C)) + 1) ≤
      60 * sqF := by
    omega
  have hs1 : gDagSize (existLitFormFromCond P F l) + gDagSize (substLitToForm l lForm hlF) +
      5 * (qSize (qratExistCond P F l) + qSize lForm +
        qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) + 1) ≤
      27 * sqF := by omega
  have hs2 : 27 * sqF + 48 * sqF + 60 * sqF ≤ 140 * sqF := by omega
  exact Nat.le_trans hcu2 (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans hcu1 hs1) hinj_sq) hcu2_ov) hs2)

/-- **Chew–Heule `Lemma 19`:** Given `hasQRAT P F C l H = true` (`l ∈ C`), substituting the
existential repair witness `qratExistSubst P F l` into `C` makes `[matrixToQForm F] ⊢ [C[W/l.var]]`
constructively derivable in `FullGProof`. -/
def fullG_lemma19 (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hlC : l ∈ C) (hqr : hasQRAT P F C l H = true) :
    FullGProof [matrixToQForm F]
      [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm C)] :=
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  let kCond := qratExistCond P F l
  let hkCond : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let C_W := substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm C)
  have hCW : lcQ 0 C_W = true :=
    lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm C)
  have hAllCond : FullGProof [matrixToQForm F] [kCond, C_W] :=
    fullGConjRMap (outerClauseQForm P l.var)
      (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
      (fun δ h => (List.mem_singleton.mp h) ▸ hCW)
      (negClauses F l) fun D hD =>
        have hDm := mem_negClauses_iff.mp hD
        fullGCut1to2 (lcQ_qclauseToQForm (C ++ outerPart P l.var D))
          (fullG_atCheck F (C ++ outerPart P l.var D) (lookupHints H D)
            (atCheck_of_hasQRAT hqr hDm.1 hDm.2))
          (clauseWithOuterToSubst P l lForm hlF C D hlC (existLitFormFromLit P F l))
  have hCondStr : FullGProof [kCond, matrixToQForm F] [C_W] :=
    fullGStruct (fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self)
      (fun _ h => h)
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl
        · exact hkCond
        · exact lcQ_matrixToQForm F)
      (fun δ hδ => (List.mem_singleton.mp hδ) ▸ hCW)
      (existCondToClauseSubst P F C l hlC)
  fullGCut kCond hkCond hAllCond hCondStr

/-- Clause length of any `D ∈ F` is bounded by `qSize (matrixToQForm F)`. -/
theorem max_clause_len_of_mem {F : List QClause} {D : QClause} (hDF : D ∈ F) :
    D.length ≤ qSize (matrixToQForm F) := by
  have hc := qClause_length_le_qSize D
  have hm := qSize_le_qListSize_of_mem (List.mem_map_of_mem (f := qclauseToQForm) hDF)
  have hq : qSize (matrixToQForm F) = qListSize (F.map qclauseToQForm) + F.length + 1 := by
    simp only [matrixToQForm, qSize_qConj, List.length_map]
  omega

/-- Explicit degree-5 polynomial size bound for `fullG_lemma19`. -/
theorem fullG_lemma19_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hlC : l ∈ C) (hqr : hasQRAT P F C l H = true) :
    gDagSize (fullG_lemma19 P F C l H hlC hqr) ≤
      10 ^ 5 * (qSize (matrixToQForm F) + C.length + totalHints H + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat,
      qSize (matrixToQForm F) + C.length + totalHints H + 2 ≤ Q →
      gDagSize (fullG_lemma19 P F C l H hlC hqr) ≤ 10 ^ 5 * Q ^ 5 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ3_4 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
  have hQ4_5 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5)
  have hQ3_5 := Nat.le_trans hQ3_4 hQ4_5; have hQ2_4 := Nat.le_trans hQ2_3 hQ3_4
  have hQ2_5 := Nat.le_trans hQ2_4 hQ4_5; have hQ1_3 := Nat.le_trans hQ2 hQ2_3
  have hQ1_4 := Nat.le_trans hQ1_3 hQ3_4; have hQ1_5 := Nat.le_trans hQ1_4 hQ4_5
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  let kCond := qratExistCond P F l
  let hkCond : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let C_W := substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm C)
  have hCW : lcQ 0 C_W = true :=
    lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm C)
  have hkCond_le : qSize kCond ≤ 3 * qSize (matrixToQForm F) + 1 := qSize_qratExistCond_le P F l
  have hlForm_le : qSize lForm ≤ 3 * qSize (matrixToQForm F) + 4 := by
    have h1 := qSize_qlitToQForm_le l
    have h2 : qSize lForm = qSize (qlitToQForm l) + qSize kCond + 1 := rfl
    omega
  have hCW_le9 : qSize C_W ≤ 9 * Q ^ 2 :=
    Nat.le_trans (qSize_substClause_le l lForm C)
      (mul_lin_lin (by omega : 3 * C.length + 1 ≤ 3 * Q) (by omega : qSize lForm + 1 ≤ 3 * Q))
  have hBranch_bound : ∀ D (hD : D ∈ negClauses F l),
      gDagSize (fullGCut1to2 (lcQ_qclauseToQForm (C ++ outerPart P l.var D))
        (fullG_atCheck F (C ++ outerPart P l.var D) (lookupHints H D)
          (atCheck_of_hasQRAT hqr (mem_negClauses_iff.mp hD).1 (mem_negClauses_iff.mp hD).2))
        (clauseWithOuterToSubst P l lForm hlF C D hlC (existLitFormFromLit P F l))) ≤
        26000 * Q ^ 4 := by
    intro D hD
    have hDm := mem_negClauses_iff.mp hD
    have hDl : D.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem hDm.1
    have hHl : (lookupHints H D).length ≤ totalHints H := length_lookupHints_le H D
    have hcut := fullGCut1to2_size (lcQ_qclauseToQForm (C ++ outerPart P l.var D))
      (fullG_atCheck F (C ++ outerPart P l.var D) (lookupHints H D)
        (atCheck_of_hasQRAT hqr hDm.1 hDm.2))
      (clauseWithOuterToSubst P l lForm hlF C D hlC (existLitFormFromLit P F l))
    have hat1 := fullG_atCheck_size F (C ++ outerPart P l.var D) (lookupHints H D)
      (atCheck_of_hasQRAT hqr hDm.1 hDm.2)
    have hat2 : atCheckBudget F (C ++ outerPart P l.var D) (lookupHints H D) ≤
        atCheckLenBudget F (C.length + qSize (matrixToQForm F)) (totalHints H) := by
      have hOlen : (outerPart P l.var D).length ≤ D.length := by
        dsimp only [outerPart]; exact List.length_filter_le _ D
      dsimp only [atCheckBudget]
      exact atCheckLenBudget_mono F (by rw [List.length_append]; omega) hHl
    have hat3 := atCheckLenBudget_poly_le F (C.length + qSize (matrixToQForm F)) (totalHints H)
    have hat4 : 1300 * (qSize (matrixToQForm F) + (C.length + qSize (matrixToQForm F)) +
        totalHints H + 2) ^ 4 ≤ 20800 * Q ^ 4 := by
      have hp := Nat.pow_le_pow_left
        (by omega : qSize (matrixToQForm F) + (C.length + qSize (matrixToQForm F)) +
          totalHints H + 2 ≤ 2 * Q) 4
      have hr : 1300 * (2 * Q) ^ 4 = 20800 * Q ^ 4 := by
        rw [Nat.mul_pow, show (2 : Nat) ^ 4 = 16 from rfl, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left 1300 hp) (Nat.le_of_eq hr)
    have hat_fin := Nat.le_trans hat1 (Nat.le_trans hat2 (Nat.le_trans hat3 hat4))
    have hcw := clauseWithOuterToSubst_size P l lForm hlF C D hlC (existLitFormFromLit P F l)
    have hlit := existLitFormFromLit_size P F l
    have hcw_b : (C.length + D.length + 1) *
        (gDagSize (existLitFormFromLit P F l) +
          200 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) +
          24 * (D.length + 2) * (D.length + 2)) ≤ 1400 * Q ^ 4 := by
      have hmul1 : 200 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) ≤ 600 * Q ^ 3 :=
        mul_pow_lin (mul_lin_lin (by omega : 200 * (C.length + 2) ≤ 200 * Q)
          (by omega : C.length + 2 ≤ 1 * Q)) (by omega : qSize lForm + 2 ≤ 3 * Q)
      have hmul2 : 24 * (D.length + 2) * (D.length + 2) ≤ 24 * Q ^ 3 :=
        Nat.le_trans (mul_lin_lin (by omega : 24 * (D.length + 2) ≤ 24 * Q)
          (by omega : D.length + 2 ≤ 1 * Q)) (Nat.mul_le_mul_left 24 hQ2_3)
      have hlit3 : gDagSize (existLitFormFromLit P F l) ≤ 30 * Q ^ 3 :=
        Nat.le_trans (Nat.le_trans hlit (by omega : 10 * qSize (matrixToQForm F) + 30 ≤ 30 * Q))
          (Nat.mul_le_mul_left 30 hQ1_3)
      have hsum : gDagSize (existLitFormFromLit P F l) +
          200 * (C.length + 2) * (C.length + 2) * (qSize lForm + 2) +
          24 * (D.length + 2) * (D.length + 2) ≤ 700 * Q ^ 3 := by
        have ha := Nat.add_le_add (Nat.add_le_add hlit3 hmul1) hmul2
        rw [← Nat.add_mul, ← Nat.add_mul] at ha
        exact Nat.le_trans ha (Nat.mul_le_mul_right (Q ^ 3) (by decide : 30 + 600 + 24 ≤ 700))
      exact mul_lin_pow (by omega : C.length + D.length + 1 ≤ 2 * Q) hsum
    have hcw_fin := Nat.le_trans hcw hcw_b
    have hmid : qSize (qclauseToQForm (C ++ outerPart P l.var D)) ≤ 6 * Q := by
      have := qSize_qclauseToQForm_le (C ++ outerPart P l.var D)
      have hOlen : (outerPart P l.var D).length ≤ D.length := by
        dsimp only [outerPart]; exact List.length_filter_le _ D
      rw [List.length_append] at this; omega
    have ho : qSize (outerClauseQForm P l.var D) ≤ 3 * Q := by
      have := qSize_outerClause_le P l.var D; omega
    have hov : 120 * (qSize (matrixToQForm F) + qSize (qclauseToQForm (C ++ outerPart P l.var D)) +
        qSize (outerClauseQForm P l.var D) + qSize C_W + 6) ≤ 3800 * Q ^ 4 := by
      have hlin := Nat.le_trans (by omega :
          qSize (matrixToQForm F) + qSize (qclauseToQForm (C ++ outerPart P l.var D)) +
          qSize (outerClauseQForm P l.var D) + 6 ≤ 16 * Q) (Nat.mul_le_mul_left 16 hQ2)
      have hrew : qSize (matrixToQForm F) + qSize (qclauseToQForm (C ++ outerPart P l.var D)) +
          qSize (outerClauseQForm P l.var D) + qSize C_W + 6 =
          (qSize (matrixToQForm F) + qSize (qclauseToQForm (C ++ outerPart P l.var D)) +
            qSize (outerClauseQForm P l.var D) + 6) + qSize C_W := by omega
      rw [hrew]
      have ha2 := Nat.add_le_add hlin hCW_le9
      rw [← Nat.add_mul] at ha2
      have hm := Nat.mul_le_mul_left 120 (Nat.le_trans ha2
        (Nat.le_trans (Nat.mul_le_mul_right (Q ^ 2) (by decide : 16 + 9 ≤ 25))
          (Nat.mul_le_mul_left 25 hQ2_4)))
      rw [← Nat.mul_assoc] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ 4) (by decide : 120 * 25 ≤ 3800))
    have hfin := Nat.add_le_add (Nat.add_le_add hat_fin hcw_fin) hov
    rw [← Nat.add_mul, ← Nat.add_mul] at hfin
    exact Nat.le_trans hcut (Nat.le_trans hfin
      (Nat.mul_le_mul_right (Q ^ 4) (by decide : 20800 + 1400 + 3800 ≤ 26000)))
  dsimp only [fullG_lemma19]
  rw [fullGCut_size]
  have hall := fullGConjRMap_size (outerClauseQForm P l.var)
    (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
    (fun δ h => (List.mem_singleton.mp h) ▸ hCW)
    (negClauses F l) (26000 * Q ^ 4) _ hBranch_bound
  have hstr := fullGStruct_size
    (Γ := [kCond]) (Γ' := [kCond, matrixToQForm F]) (Δ := [C_W]) (Δ' := [C_W])
    (fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self) (fun _ h => h)
    (fun γ hγ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact hkCond
      · exact lcQ_matrixToQForm F)
    (fun δ hδ => (List.mem_singleton.mp hδ) ▸ hCW)
    (existCondToClauseSubst P F C l hlC)
  have hcs_b : gDagSize (existCondToClauseSubst P F C l hlC) ≤ 140 * Q ^ 3 :=
    mul_pow_lin (mul_lin_lin (by omega : 140 * (C.length + 2) ≤ 140 * Q)
      (by omega : C.length + 2 ≤ 1 * Q)) (by omega : qSize (matrixToQForm F) + 2 ≤ 1 * Q)
      |> Nat.le_trans (existCondToClauseSubst_size P F C l hlC)
  have hneg_len : (negClauses F l).length ≤ Q := by
    have h1 : (negClauses F l).length ≤ F.length := List.length_filter_le _ F
    have h2 := matrix_length_le_qSize F; omega
  have hneg_q : qListSize ((negClauses F l).map (outerClauseQForm P l.var)) ≤ 3 * Q := by
    have h1 : qSize kCond =
        qListSize ((negClauses F l).map (outerClauseQForm P l.var)) + (negClauses F l).length + 1 := by
      dsimp only [kCond]; simp only [qSize_qConj, List.length_map]
    omega
  have hseq_eq : seqSize [matrixToQForm F] [C_W] = qSize (matrixToQForm F) + qSize C_W + 1 := by
    simp only [seqSize, qListSize]; omega
  have hall_rhs : ((negClauses F l).length + 1) *
      (26000 * Q ^ 4 + 2 * qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
        seqSize [matrixToQForm F] [C_W] + 4) ≤ 54000 * Q ^ 5 := by
    have h1q : 2 * qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
        qSize (matrixToQForm F) + 5 ≤ 15 * Q ^ 4 :=
      Nat.le_trans (by omega : _ ≤ 15 * Q) (Nat.mul_le_mul_left 15 hQ1_4)
    have hcw4 : qSize C_W ≤ 9 * Q ^ 4 := Nat.le_trans hCW_le9 (Nat.mul_le_mul_left 9 hQ2_4)
    have hin : 26000 * Q ^ 4 + 2 * qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
        seqSize [matrixToQForm F] [C_W] + 4 ≤ 27000 * Q ^ 4 := by
      rw [hseq_eq]
      have hrew : 26000 * Q ^ 4 + 2 * qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
          (qSize (matrixToQForm F) + qSize C_W + 1) + 4 =
          26000 * Q ^ 4 + (2 * qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
            qSize (matrixToQForm F) + 5) + qSize C_W := by omega
      rw [hrew]
      have ha := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (26000 * Q ^ 4)) h1q) hcw4
      rw [← Nat.add_mul, ← Nat.add_mul] at ha
      exact Nat.le_trans ha (Nat.mul_le_mul_right (Q ^ 4) (by decide : 26000 + 15 + 9 ≤ 27000))
    exact mul_lin_pow (by omega : (negClauses F l).length + 1 ≤ 2 * Q) hin
  have hall_b := Nat.le_trans hall hall_rhs
  have hstr_rhs : gDagSize (existCondToClauseSubst P F C l hlC) +
      4 * ([kCond].length + [kCond, matrixToQForm F].length + [C_W].length + [C_W].length + 1) *
        (qListSize [kCond] + qListSize [kCond, matrixToQForm F] + qListSize [C_W] + qListSize [C_W] +
          [kCond].length + [C_W].length + 4) ≤ 2000 * Q ^ 5 := by
    have hrew : 4 * ([kCond].length + [kCond, matrixToQForm F].length +
        [C_W].length + [C_W].length + 1) *
        (qListSize [kCond] + qListSize [kCond, matrixToQForm F] + qListSize [C_W] + qListSize [C_W] +
          [kCond].length + [C_W].length + 4) =
        24 * (2 * qSize kCond + qSize (matrixToQForm F) + 6) + 48 * qSize C_W := by
      simp only [qListSize, List.length_cons, List.length_nil]
      omega
    have hlin5 : 24 * (2 * qSize kCond + qSize (matrixToQForm F) + 6) ≤ 300 * Q ^ 5 :=
      Nat.le_trans (by omega : _ ≤ 300 * Q) (Nat.mul_le_mul_left 300 hQ1_5)
    have hcw5 : 48 * qSize C_W ≤ 432 * Q ^ 5 :=
      Nat.le_trans (Nat.mul_le_mul_left 48 hCW_le9)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 432 hQ2_5)
    have hcs5 := Nat.le_trans hcs_b (Nat.mul_le_mul_left 140 hQ3_5)
    have hsum := Nat.add_le_add (Nat.add_le_add hcs5 hlin5) hcw5
    rw [← Nat.add_mul, ← Nat.add_mul] at hsum
    rw [hrew, ← Nat.add_assoc]
    exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 5) (by decide : 140 + 300 + 432 ≤ 2000))
  have hstr_b := Nat.le_trans hstr hstr_rhs
  have hcov : seqSize [matrixToQForm F] [C_W] ≤ 200 * Q ^ 5 := by
    rw [hseq_eq]
    have hlin := Nat.le_trans (by omega : qSize (matrixToQForm F) + 1 ≤ 10 * Q)
      (Nat.mul_le_mul_left 10 hQ1_5)
    have hcw5 := Nat.le_trans hCW_le9 (Nat.mul_le_mul_left 9 hQ2_5)
    have ha := Nat.add_le_add hlin hcw5
    rw [← Nat.add_mul] at ha
    rw [show qSize (matrixToQForm F) + qSize C_W + 1 = (qSize (matrixToQForm F) + 1) + qSize C_W by omega]
    exact Nat.le_trans ha (Nat.mul_le_mul_right (Q ^ 5) (by decide : 10 + 9 ≤ 200))
  have hfin := Nat.add_le_add (Nat.add_le_add hall_b hstr_b) hcov
  rw [← Nat.add_mul, ← Nat.add_mul] at hfin
  exact Nat.le_trans hfin
    (Nat.mul_le_mul_right (Q ^ 5) (by decide : 54000 + 2000 + 200 ≤ 10 ^ 5))

/-- Translate outer part `outerClauseQForm P l.var D` to substituted clause `D[W/l.var]`. -/
def outerToClauseSubst (P : Prefix) (l : QLit) (lForm : QForm)
    (hlF : lcQ 0 lForm = true) (D : QClause) :
    FullGProof [outerClauseQForm P l.var D]
      [substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm D)] :=
  let W := substWitnessOfLit l lForm
  have hDW : lcQ 0 (substOneFVar l.var W (qclauseToQForm D)) = true :=
    lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm D)
  fullGCastL (eq_qclause (outerPart P l.var D))
    (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
      (fun δ hδ => (List.mem_singleton.mp hδ) ▸ hDW)
      (outerPart P l.var D) fun m hm =>
        have hm_ne : m.var ≠ l.var := fun h => Nat.lt_irrefl _ (h ▸ levelOf_lt_of_mem_outerPart hm)
        fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_ne W hm_ne))
          (injSubstLitToClause l lForm hlF D (mem_of_mem_outerPart hm)))

/-- Quartic size bound for `outerToClauseSubst`. -/
theorem outerToClauseSubst_size (P : Prefix) (l : QLit) (lForm : QForm)
    (hlF : lcQ 0 lForm = true) (D : QClause) :
    gDagSize (outerToClauseSubst P l lForm hlF D) ≤
      24 * (D.length + 2) * (D.length + 2) * (D.length + 2) * (qSize lForm + 2) := by
  dsimp only [outerToClauseSubst]
  rw [fullGCastL_size]
  set DsqL := (D.length + 2) * (D.length + 2) * (qSize lForm + 2)
  have hOlen : (outerPart P l.var D).length ≤ D.length := by
    dsimp only [outerPart]; exact List.length_filter_le _ D
  have hDW := qSize_substClause_le l lForm D
  have hDW_le : (3 * D.length + 1) * (qSize lForm + 1) ≤ 3 * DsqL := by
    have h1 := Nat.mul_le_mul (by omega : 3 * D.length + 1 ≤ 3 * (D.length + 2))
      (by omega : qSize lForm + 1 ≤ qSize lForm + 2)
    have h2 : (D.length + 2) * (qSize lForm + 2) ≤ DsqL := by
      dsimp only [DsqL]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.le_trans h1 (Nat.le_trans (by rw [Nat.mul_assoc]) (Nat.mul_le_mul_left 3 h2))
  have hD_le : D.length + 2 ≤ DsqL :=
    Nat.le_trans (Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ D.length + 2)))
      (Nat.le_mul_of_pos_right _ (by omega : 0 < qSize lForm + 2))
  have hql := qListSize_map_qlitToQForm_le (outerPart P l.var D)
  refine Nat.le_trans (fullGDisjLMap_size qlitToQForm _ _ (outerPart P l.var D) (16 * DsqL) _ ?_) ?_
  · intro m hm
    rw [fullGCastL_size]
    have hi := injSubstLitToClause_size l lForm hlF D (mem_of_mem_outerPart hm)
    dsimp only [DsqL]; simp only [← Nat.mul_assoc]; exact hi
  · have hinner : 16 * DsqL + 2 * qListSize ((outerPart P l.var D).map qlitToQForm) +
        seqSize [] [substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm D)] + 4 ≤
        24 * DsqL := by
      simp only [seqSize, qListSize]
      omega
    have hmul := Nat.mul_le_mul (by omega : (outerPart P l.var D).length + 1 ≤ D.length + 2) hinner
    have heq : (D.length + 2) * (24 * DsqL) =
        24 * (D.length + 2) * (D.length + 2) * (D.length + 2) * (qSize lForm + 2) := by
      dsimp only [DsqL]
      rw [Nat.mul_left_comm (D.length + 2) 24]
      simp only [Nat.mul_assoc]
    exact Nat.le_trans hmul (Nat.le_of_eq heq)

private def lemma20NegKDW (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDm : D ∈ negClauses F l) :
    FullGProof [.neg (qratExistCond P F l), qlitToQForm (qlitNeg l)]
      [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)] :=
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  let kCond := qratExistCond P F l
  let hkCond : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let nlQ := qlitToQForm (qlitNeg l)
  let hnlQ : lcQ 0 nlQ = true := lcQ_qlitToQForm (qlitNeg l)
  let lQ := qlitToQForm l
  let D_W := substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)
  let hDW : lcQ 0 D_W = true :=
    lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm D)
  let hLeftOr : FullGProof [lQ, nlQ, .neg kCond] [] :=
    fullGExchangeL (Γ₁ := [lQ]) (Γ₂ := []) (.neg kCond) nlQ
      (fullGExchangeL (Γ₁ := []) (Γ₂ := [nlQ]) (.neg kCond) lQ
        (fullGWeakenL (.neg kCond) (by simp only [lcQ]; exact hkCond) (fullG_lit_neg_unsat l)))
  let hRightOr : FullGProof [kCond, nlQ, .neg kCond] [] :=
    fullGExchangeL (Γ₁ := []) (Γ₂ := [.neg kCond]) nlQ kCond
      (fullGExchangeL (Γ₁ := [nlQ]) (Γ₂ := []) (.neg kCond) kCond
        (fullGWeakenL nlQ hnlQ (fullGNegL kCond (fullGAx kCond hkCond))))
  let hNegLForm : FullGProof [nlQ, .neg kCond] [.neg lForm] :=
    fullGNegR lForm (fullGOrL lQ kCond hLeftOr hRightOr)
  let hNlDW : FullGProof [.neg lForm] [D_W] :=
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_neg l lForm))
      (injSubstLitToClause l lForm hlF D (mem_negClauses_iff.mp hDm).2)
  fullGCut (.neg lForm) (by simp only [lcQ]; exact hlF)
    (fullGExchangeR (Δ₁ := []) (Δ₂ := []) D_W (.neg lForm)
      (fullGWeakenR D_W hDW
        (fullGExchangeL (Γ₁ := []) (Γ₂ := []) nlQ (.neg kCond) hNegLForm)))
    (fullGExchangeL (Γ₁ := []) (Γ₂ := [nlQ]) (.neg kCond) (.neg lForm)
      (fullGExchangeL (Γ₁ := [.neg kCond]) (Γ₂ := []) nlQ (.neg lForm)
        (fullGWeakenL (.neg kCond) (by simp only [lcQ]; exact hkCond)
          (fullGWeakenL nlQ hnlQ hNlDW))))

private theorem lemma20NegKDW_size (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDm : D ∈ negClauses F l) :
    gDagSize (lemma20NegKDW P F l D hDm) ≤ 380 * (qSize (matrixToQForm F) + 2) ^ 3 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + 2 ≤ Q →
      gDagSize (lemma20NegKDW P F l D hDm) ≤ 380 * Q ^ 3 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hDF := (mem_negClauses_iff.mp hDm).1
  have hDl : D.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem hDF
  have hQ2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 := Nat.le_trans hQ2 hQ2_3
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hk := qSize_qratExistCond_le P F l
  have hl0 := qSize_qlitToQForm_le l; have hnl0 := qSize_qlitToQForm_le (qlitNeg l)
  have hlit : qSize lForm ≤ 3 * qSize (matrixToQForm F) + 4 := by
    have h2 : qSize lForm = qSize (qlitToQForm l) + qSize (qratExistCond P F l) + 1 := rfl; omega
  have hDW : qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) ≤ 9 * Q ^ 2 :=
    Nat.le_trans (qSize_substClause_le l lForm D)
      (mul_lin_lin (by omega : 3 * D.length + 1 ≤ 3 * Q) (by omega : qSize lForm + 1 ≤ 3 * Q))
  have hinj := injSubstLitToClause_size l lForm hlF D (mem_negClauses_iff.mp hDm).2
  have hinj_b : gDagSize (injSubstLitToClause l lForm hlF D (mem_negClauses_iff.mp hDm).2) ≤
      48 * Q ^ 3 :=
    mul_pow_lin (mul_lin_lin (by omega : 16 * (D.length + 2) ≤ 16 * Q)
      (by omega : D.length + 2 ≤ 1 * Q)) (by omega : qSize lForm + 2 ≤ 3 * Q) |> Nat.le_trans hinj
  have hlnu := fullG_lit_neg_unsat_size l
  have hnil_app : ∀ xs : List QForm, [].append xs = xs := fun _ => rfl
  dsimp only [lForm] at hinj hinj_b hDW hlit
  dsimp only [lemma20NegKDW]
  simp only [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGExchangeL_size,
    fullGWeakenL_size, fullGCastL_size, fullGNegR_size, fullGOrL_size, fullGNegL_size,
    fullGAx_size, seqSize, qListSize, qSize, hnil_app, List.nil_append, List.cons_append]
  have hlin : 40 * qSize (qlitToQForm l) + 30 * qSize (qlitToQForm (qlitNeg l)) +
      36 * qSize (qratExistCond P F l) + 20 * qSize (qratExistLitForm P F l) + 200 ≤ 240 * Q ^ 3 :=
    Nat.le_trans (by omega : _ ≤ 240 * Q) (Nat.mul_le_mul_left 240 hQ1_3)
  have hdw3 : 8 * qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) ≤
      72 * Q ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_left 8 hDW)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 72 hQ2_3)
  have hsum := Nat.add_le_add (Nat.add_le_add hinj_b hlin) hdw3
  rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  refine Nat.le_trans (by omega : _ ≤
    gDagSize (injSubstLitToClause l (qratExistLitForm P F l) hlF D (mem_negClauses_iff.mp hDm).2) +
      (40 * qSize (qlitToQForm l) + 30 * qSize (qlitToQForm (qlitNeg l)) +
        36 * qSize (qratExistCond P F l) + 20 * qSize (qratExistLitForm P F l) + 200) +
      8 * qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D))) ?_
  exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 3) (by decide : 48 + 240 + 72 ≤ 380))

private def lemma20NegLitBranch (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDm : D ∈ negClauses F l) :
    FullGProof [qlitToQForm (qlitNeg l)]
      [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)] :=
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  let kCond := qratExistCond P F l
  let hkCond : lcQ 0 kCond = true := lcQ_of_isQFree (isQFree_qratExistCond P F l)
  let nlQ := qlitToQForm (qlitNeg l)
  let hnlQ : lcQ 0 nlQ = true := lcQ_qlitToQForm (qlitNeg l)
  let D_W := substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)
  let hDW : lcQ 0 D_W = true :=
    lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm D)
  let hProj : FullGProof [kCond] [outerClauseQForm P l.var D] :=
    fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var))
      (List.mem_map_of_mem hDm) fun g hg => by
        obtain ⟨E, _, rfl⟩ := List.mem_map.mp hg
        exact lcQ_qclauseToQForm (outerPart P l.var E)
  let hCondDW : FullGProof [kCond] [D_W] :=
    fullGCutUnary (lcQ_qclauseToQForm (outerPart P l.var D)) hProj
      (outerToClauseSubst P l lForm hlF D)
  let hEM2 : FullGProof [nlQ] [.neg kCond, kCond, D_W] :=
    fullGExchangeR (Δ₁ := [.neg kCond]) (Δ₂ := []) D_W kCond
      (fullGExchangeR (Δ₁ := []) (Δ₂ := [kCond]) D_W (.neg kCond)
        (fullGWeakenL nlQ hnlQ
          (fullGWeakenR D_W hDW (fullGNegR kCond (fullGAx kCond hkCond)))))
  let hStep1 : FullGProof [nlQ] [kCond, D_W] :=
    fullGCut (.neg kCond) (by simp only [lcQ]; exact hkCond) hEM2
      (fullGWeakenR kCond hkCond (lemma20NegKDW P F l D hDm))
  fullGCut kCond hkCond hStep1
    (fullGExchangeL (Γ₁ := []) (Γ₂ := []) nlQ kCond (fullGWeakenL nlQ hnlQ hCondDW))

private theorem lemma20NegLitBranch_size (P : Prefix) (F : List QClause) (l : QLit)
    (D : QClause) (hDm : D ∈ negClauses F l) :
    gDagSize (lemma20NegLitBranch P F l D hDm) ≤
      1200 * (qSize (matrixToQForm F) + 2) ^ 4 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + 2 ≤ Q →
      gDagSize (lemma20NegLitBranch P F l D hDm) ≤ 1200 * Q ^ 4 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hDF := (mem_negClauses_iff.mp hDm).1
  have hDl : D.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem hDF
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ3_4 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
  have hQ2_4 := Nat.le_trans hQ2_3 hQ3_4; have hQ1_4 := Nat.le_trans hQ2 hQ2_4
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hk := qSize_qratExistCond_le P F l; have hl0 := qSize_qlitToQForm_le l
  have hnl0 := qSize_qlitToQForm_le (qlitNeg l); have hOD := qSize_outerClause_le P l.var D
  have hlit : qSize lForm ≤ 3 * qSize (matrixToQForm F) + 4 := by
    have h2 : qSize lForm = qSize (qlitToQForm l) + qSize (qratExistCond P F l) + 1 := rfl; omega
  have hDW : qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) ≤ 9 * Q ^ 2 :=
    Nat.le_trans (qSize_substClause_le l lForm D)
      (mul_lin_lin (by omega : 3 * D.length + 1 ≤ 3 * Q) (by omega : qSize lForm + 1 ≤ 3 * Q))
  have hneg_len : (negClauses F l).length ≤ Q := by
    have h1 : (negClauses F l).length ≤ F.length := List.length_filter_le _ F
    have h2 := matrix_length_le_qSize F; omega
  have hneg_q : qListSize ((negClauses F l).map (outerClauseQForm P l.var)) ≤ 3 * Q := by
    have h1 : qSize (qratExistCond P F l) =
        qListSize ((negClauses F l).map (outerClauseQForm P l.var)) + (negClauses F l).length + 1 := by
      simp only [qratExistCond, qSize_qConj, List.length_map]
    omega
  have hProj := fullGConjProjMem_size ((negClauses F l).map (outerClauseQForm P l.var))
    (List.mem_map_of_mem hDm) fun g hg => by
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hg
      exact lcQ_qclauseToQForm (outerPart P l.var E)
  rw [List.length_map] at hProj
  have hProj_b : gDagSize (fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var)) _ _) ≤
      48 * Q ^ 2 :=
    Nat.le_trans hProj (mul_lin_lin (by omega : 4 * ((negClauses F l).length + 1) ≤ 8 * Q)
      (by omega : qListSize ((negClauses F l).map (outerClauseQForm P l.var)) +
        (negClauses F l).length + 4 ≤ 6 * Q))
  have hOut := outerToClauseSubst_size P l lForm hlF D
  have hOut_b : gDagSize (outerToClauseSubst P l lForm hlF D) ≤ 72 * Q ^ 4 :=
    mul_pow_lin (mul_pow_lin (mul_lin_lin (by omega : 24 * (D.length + 2) ≤ 24 * Q)
      (by omega : D.length + 2 ≤ 1 * Q)) (by omega : D.length + 2 ≤ 1 * Q))
      (by omega : qSize lForm + 2 ≤ 3 * Q) |> Nat.le_trans hOut
  have hCondDW := fullGCutUnary_size (lcQ_qclauseToQForm (outerPart P l.var D))
    (fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var))
      (List.mem_map_of_mem hDm) fun g hg => by
        obtain ⟨E, _, rfl⟩ := List.mem_map.mp hg
        exact lcQ_qclauseToQForm (outerPart P l.var E))
    (outerToClauseSubst P l lForm hlF D)
  have ht : qSize (qConj ((negClauses F l).map (outerClauseQForm P l.var))) =
      qSize (qratExistCond P F l) := rfl
  have hu : qSize (qclauseToQForm (outerPart P l.var D)) = qSize (outerClauseQForm P l.var D) := rfl
  have hv : qSize (substOneFVar l.var (substWitnessOfLit l (qratExistLitForm P F l))
      (qclauseToQForm D)) =
      qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) := rfl
  have hkdw := lemma20NegKDW_size P F l D hDm
  have hkdw4 : gDagSize (lemma20NegKDW P F l D hDm) ≤ 380 * Q ^ 4 :=
    Nat.le_trans (Nat.le_trans hkdw (Nat.mul_le_mul_left 380 (Nat.pow_le_pow_left hQle 3)))
      (Nat.mul_le_mul_left 380 hQ3_4)
  dsimp only [lForm] at hCondDW hDW hlit hOut hOut_b
  dsimp only [lemma20NegLitBranch]
  rw [fullGCut_size, fullGExchangeL_size, fullGWeakenL_size,
    fullGCut_size, fullGWeakenR_size, fullGExchangeR_size, fullGExchangeR_size,
    fullGWeakenL_size, fullGWeakenR_size, fullGNegR_size, fullGAx_size]
  simp only [seqSize, qListSize, qSize, List.nil_append, List.cons_append] at hCondDW ⊢
  rw [ht, hu, hv] at hCondDW
  have hlin : 22 * qSize (qratExistCond P F l) + 12 * qSize (qlitToQForm (qlitNeg l)) +
      10 * qSize (outerClauseQForm P l.var D) + 60 ≤ 120 * Q ^ 4 :=
    Nat.le_trans (by omega : _ ≤ 120 * Q) (Nat.mul_le_mul_left 120 hQ1_4)
  have hdw4 : 15 * qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) ≤
      135 * Q ^ 4 :=
    Nat.le_trans (Nat.mul_le_mul_left 15 hDW)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 135 hQ2_4)
  have hproj4 : gDagSize (fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var)) _ _) ≤
      48 * Q ^ 4 := Nat.le_trans hProj_b (Nat.mul_le_mul_left 48 hQ2_4)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hkdw4 hproj4) hOut_b)
    (Nat.add_le_add hlin hdw4)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  refine Nat.le_trans (by omega : _ ≤
    gDagSize (lemma20NegKDW P F l D hDm) +
      gDagSize (fullGConjProjMem ((negClauses F l).map (outerClauseQForm P l.var)) _ _) +
      gDagSize (outerToClauseSubst P l (qratExistLitForm P F l) hlF D) +
      ((22 * qSize (qratExistCond P F l) + 12 * qSize (qlitToQForm (qlitNeg l)) +
        10 * qSize (outerClauseQForm P l.var D) + 60) +
       15 * qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)))) ?_
  exact Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 4) (by decide : 380 + 48 + 72 + 120 + 135 ≤ 1200))

private def lemma20ClauseLit (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDF : D ∈ F) (k : QLit) (hk : k ∈ D) :
    FullGProof [qlitToQForm k]
      [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)] :=
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  if hkv : k.var = l.var then
    if hkl : k = l then
      fullGCastL (congrArg (fun m => [qlitToQForm m]) hkl.symm)
        (fullGCutUnary
          (lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qlitToQForm l))
          (fullGCutUnary hlF (existLitFormFromLit P F l) (substLitToForm l lForm hlF))
          (injSubstLitToClause l lForm hlF D (hkl ▸ hk)))
    else
      have hknl : k = qlitNeg l := (eq_or_eq_qlitNeg_of_var_eq hkv).resolve_left hkl
      have hDm : D ∈ negClauses F l := mem_negClauses_iff.mpr ⟨hDF, hknl ▸ hk⟩
      fullGCastL (congrArg (fun m => [qlitToQForm m]) hknl.symm)
        (lemma20NegLitBranch P F l D hDm)
  else
    fullGCastL (congrArg (fun x => [x]) (substOneFVar_qlit_ne (qratExistSubst P F l) hkv))
      (injSubstLitToClause l lForm hlF D hk)

private theorem lemma20ClauseLit_size (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDF : D ∈ F) (k : QLit) (hk : k ∈ D) (Q : Nat) (hQle : qSize (matrixToQForm F) + 2 ≤ Q) :
    gDagSize (lemma20ClauseLit P F l D hDF k hk) ≤ 1300 * Q ^ 4 := by
  have hDl : D.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem hDF
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ3_4 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
  have hQ2_4 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)) hQ3_4
  have hQ1_4 := Nat.le_trans hQ2 hQ2_4
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hlit : qSize lForm ≤ 3 * qSize (matrixToQForm F) + 4 := by
    have hk' := qSize_qratExistCond_le P F l; have hl0 := qSize_qlitToQForm_le l
    have h2 : qSize lForm = qSize (qlitToQForm l) + qSize (qratExistCond P F l) + 1 := rfl; omega
  have hDW : qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm D)) ≤ 9 * Q ^ 2 :=
    Nat.le_trans (qSize_substClause_le l lForm D)
      (mul_lin_lin (by omega : 3 * D.length + 1 ≤ 3 * Q) (by omega : qSize lForm + 1 ≤ 3 * Q))
  dsimp only [lemma20ClauseLit]
  by_cases hkv : k.var = l.var
  · simp only [hkv, ↓reduceDIte]
    by_cases hkl : k = l
    · simp only [hkl, ↓reduceDIte]
      rw [fullGCastL_size]
      have hcu2 := fullGCutUnary_size
        (lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qlitToQForm l))
        (fullGCutUnary hlF (existLitFormFromLit P F l) (substLitToForm l lForm hlF))
        (injSubstLitToClause l lForm hlF D (hkl ▸ hk))
      have hcu1 := fullGCutUnary_size hlF (existLitFormFromLit P F l) (substLitToForm l lForm hlF)
      have hfl := existLitFormFromLit_size P F l; have hto := substLitToForm_size l lForm hlF
      have hinj := injSubstLitToClause_size l lForm hlF D (hkl ▸ hk)
      have hl0 := qSize_qlitToQForm_le l
      have hsL : qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) ≤ 6 * Q :=
        Nat.le_trans (qSize_substOneFVar_le l.var (substWitnessOfLit l lForm) (qlitToQForm l))
          (Nat.le_trans (Nat.mul_le_mul hl0 (qSize_substWitnessOfLit_le l lForm)) (by omega))
      have hinj_b : gDagSize (injSubstLitToClause l lForm hlF D (hkl ▸ hk)) ≤ 48 * Q ^ 4 :=
        Nat.le_trans hinj (Nat.le_trans (mul_pow_lin
          (mul_lin_lin (by omega : 16 * (D.length + 2) ≤ 16 * Q)
            (by omega : D.length + 2 ≤ 1 * Q))
          (by omega : qSize lForm + 2 ≤ 3 * Q)) (Nat.mul_le_mul_left 48 hQ3_4))
      have hov1 : gDagSize (existLitFormFromLit P F l) + gDagSize (substLitToForm l lForm hlF) +
          5 * (qSize (qlitToQForm l) + qSize lForm +
            qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) + 1) +
          5 * (qSize (qlitToQForm l) +
            qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qlitToQForm l)) + 1) ≤
          200 * Q ^ 4 := Nat.le_trans (by omega : _ ≤ 200 * Q) (Nat.mul_le_mul_left 200 hQ1_4)
      have hdw4 : 5 * qSize (substOneFVar l.var (substWitnessOfLit l lForm) (qclauseToQForm D)) ≤
          45 * Q ^ 4 :=
        Nat.le_trans (Nat.mul_le_mul_left 5 hDW)
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 45 hQ2_4)
      have hsum := Nat.add_le_add (Nat.add_le_add hinj_b hov1) hdw4
      rw [← Nat.add_mul, ← Nat.add_mul] at hsum
      have htot := Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 4) (by decide : 48 + 200 + 45 ≤ 1300))
      dsimp only [lForm] at hcu2 hcu1 hinj_b hov1 hdw4 htot
      omega
    · simp only [hkl, ↓reduceDIte, fullGCastL_size]
      have hDm : D ∈ negClauses F l :=
        mem_negClauses_iff.mpr ⟨hDF, (eq_or_eq_qlitNeg_of_var_eq hkv).resolve_left hkl ▸ hk⟩
      exact Nat.le_trans (lemma20NegLitBranch_size P F l D hDm)
        (Nat.le_trans (Nat.mul_le_mul_left 1200 (Nat.pow_le_pow_left hQle 4))
          (Nat.mul_le_mul_right (Q ^ 4) (by decide : 1200 ≤ 1300)))
  · simp only [hkv, ↓reduceDIte, fullGCastL_size]
    have hinj := injSubstLitToClause_size l lForm hlF D hk
    have hinj_b : 16 * (D.length + 2) * (D.length + 2) * (qSize lForm + 2) ≤ 48 * Q ^ 3 :=
      mul_pow_lin (mul_lin_lin (by omega : 16 * (D.length + 2) ≤ 16 * Q)
        (by omega : D.length + 2 ≤ 1 * Q)) (by omega : qSize lForm + 2 ≤ 3 * Q)
    exact Nat.le_trans hinj (Nat.le_trans hinj_b
      (Nat.le_trans (Nat.mul_le_mul_left 48 hQ3_4) (Nat.mul_le_mul_right _ (by decide))))

private def lemma20Clause (P : Prefix) (F : List QClause) (l : QLit) (D : QClause) (hDF : D ∈ F) :
    FullGProof [qclauseToQForm D]
      [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)] :=
  let hlF : lcQ 0 (qratExistLitForm P F l) = true :=
    lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hDW : lcQ 0 (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) = true :=
    lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm D)
  fullGCastL (eq_qclause D)
    (fullGDisjLMap qlitToQForm (fun _ h => by cases h)
      (fun δ hδ => (List.mem_singleton.mp hδ) ▸ hDW)
      D (lemma20ClauseLit P F l D hDF))

private theorem lemma20Clause_size (P : Prefix) (F : List QClause) (l : QLit) (D : QClause)
    (hDF : D ∈ F) :
    gDagSize (lemma20Clause P F l D hDF) ≤ 4000 * (qSize (matrixToQForm F) + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + 2 ≤ Q →
      gDagSize (lemma20Clause P F l D hDF) ≤ 4000 * Q ^ 5 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hDl : D.length ≤ qSize (matrixToQForm F) := max_clause_len_of_mem hDF
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2 : Q ≤ Q ^ 2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_4 : Q ^ 2 ≤ Q ^ 4 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3))
    (Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4))
  have hQ1_4 : Q ≤ Q ^ 4 := Nat.le_trans hQ2 hQ2_4
  let lForm := qratExistLitForm P F l
  let hlF : lcQ 0 lForm = true := lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hlit : qSize lForm ≤ 3 * qSize (matrixToQForm F) + 4 := by
    have hk := qSize_qratExistCond_le P F l; have hl0 := qSize_qlitToQForm_le l
    have h2 : qSize lForm = qSize (qlitToQForm l) + qSize (qratExistCond P F l) + 1 := rfl
    omega
  have hDW : qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) ≤ 9 * Q ^ 2 :=
    Nat.le_trans (qSize_substClause_le l lForm D)
      (mul_lin_lin (by omega : 3 * D.length + 1 ≤ 3 * Q) (by omega : qSize lForm + 1 ≤ 3 * Q))
  have hql := qListSize_map_qlitToQForm_le D
  dsimp only [lemma20Clause]
  rw [fullGCastL_size]
  have hdisj := fullGDisjLMap_size qlitToQForm (Γ := [])
    (Δ := [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)])
    (fun _ h => by cases h)
    (fun δ hδ => (List.mem_singleton.mp hδ) ▸
      lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l hlF) (lcQ_qclauseToQForm D))
    D (1300 * Q ^ 4) (lemma20ClauseLit P F l D hDF)
    (fun k hk => lemma20ClauseLit_size P F l D hDF k hk Q hQle)
  have hlin : 2 * qListSize (D.map qlitToQForm) + 5 ≤ 15 * Q ^ 4 :=
    Nat.le_trans (by omega : _ ≤ 15 * Q) (Nat.mul_le_mul_left 15 hQ1_4)
  have hdw4 : qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) ≤ 9 * Q ^ 4 :=
    Nat.le_trans hDW (Nat.mul_le_mul_left 9 hQ2_4)
  have hin : 1300 * Q ^ 4 + 2 * qListSize (D.map qlitToQForm) +
      seqSize [] [substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)] + 4 ≤
      1400 * Q ^ 4 := by
    simp only [seqSize, qListSize]
    have ha := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (1300 * Q ^ 4)) hlin) hdw4
    rw [← Nat.add_mul, ← Nat.add_mul] at ha
    have hrew : 1300 * Q ^ 4 + 2 * qListSize (D.map qlitToQForm) +
        (0 + (qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) + 0) +
          0 + 1) + 4 =
        1300 * Q ^ 4 + (2 * qListSize (D.map qlitToQForm) + 5) +
          qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) := by omega
    rw [hrew]
    exact Nat.le_trans ha (Nat.mul_le_mul_right (Q ^ 4) (by decide : 1300 + 15 + 9 ≤ 1400))
  have hle := Nat.le_trans hdisj (mul_lin_pow (by omega : D.length + 1 ≤ 2 * Q) hin)
  exact Nat.le_trans hle (Nat.mul_le_mul_right (Q ^ 5) (by decide : 2 * 1400 ≤ 4000))

/-- **Chew–Heule `Lemma 20`:** Substituting the existential repair witness `qratExistSubst P F l`
for `l.var` in the matrix preserves derivability `[matrixToQForm F] ⊢ [matrixToQForm F [W/l.var]]`
unconditionally in `FullGProof`. -/
def fullG_lemma20 (P : Prefix) (F : List QClause) (l : QLit) :
    FullGProof [matrixToQForm F]
      [substOneFVar l.var (qratExistSubst P F l) (matrixToQForm F)] :=
  let W := qratExistSubst P F l
  let hlF : lcQ 0 (qratExistLitForm P F l) = true :=
    lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  let hW : lcQ 0 W = true := lcQ_substWitnessOfLit l hlF
  fullGCastR (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W F).symm)
    (fullGConjRMap (fun D => substOneFVar l.var W (qclauseToQForm D))
      (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
      (fun _ h => by cases h)
      F fun D hDF =>
        fullGCutUnary (lcQ_qclauseToQForm D)
          (fullGConjProjMem (F.map qclauseToQForm) (List.mem_map_of_mem hDF) (all_lcQ_matrix F))
          (lemma20Clause P F l D hDF))

/-- Explicit degree-6 polynomial size bound for `fullG_lemma20`. -/
theorem fullG_lemma20_size (P : Prefix) (F : List QClause) (l : QLit) :
    gDagSize (fullG_lemma20 P F l) ≤ 20000 * (qSize (matrixToQForm F) + 2) ^ 6 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + 2 ≤ Q →
      gDagSize (fullG_lemma20 P F l) ≤ 20000 * Q ^ 6 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2 : Q ≤ Q ^ 2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_5 : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 5)
  have hFl := matrix_length_le_qSize F
  let W := qratExistSubst P F l
  let lForm := qratExistLitForm P F l
  have hlit : qSize lForm ≤ 3 * Q := by
    have hk := qSize_qratExistCond_le P F l
    have hl0 := qSize_qlitToQForm_le l
    dsimp only [lForm]; simp only [qSize]; omega
  have hW_le : qSize W ≤ 6 * Q := by
    have := qSize_qratExistSubst_le P F l; dsimp only [W]; omega
  have hFW : qSize (substOneFVar l.var W (matrixToQForm F)) ≤ 6 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var W (matrixToQForm F))
      (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q) hW_le)
  have hqlF : qListSize (F.map fun D => substOneFVar l.var W (qclauseToQForm D)) ≤ 6 * Q ^ 2 := by
    have h1 : qSize (substOneFVar l.var W (matrixToQForm F)) =
        qListSize (F.map fun D => substOneFVar l.var W (qclauseToQForm D)) + F.length + 1 := by
      rw [substOneFVar_matrixToQForm, qSize_qConj, List.length_map]
    omega
  dsimp only [fullG_lemma20]
  rw [fullGCastR_size]
  have hconj := fullGConjRMap_size (fun D => substOneFVar l.var W (qclauseToQForm D))
    (Γ := [matrixToQForm F]) (Δ := [])
    (fun γ h => (List.mem_singleton.mp h) ▸ lcQ_matrixToQForm F)
    (fun _ h => by cases h)
    F (6000 * Q ^ 5) _ (fun D hDF => by
      have hcu := fullGCutUnary_size (lcQ_qclauseToQForm D)
        (fullGConjProjMem (F.map qclauseToQForm) (List.mem_map_of_mem hDF) (all_lcQ_matrix F))
        (lemma20Clause P F l D hDF)
      have hproj := fullGConjProjMem_size (F.map qclauseToQForm) (List.mem_map_of_mem hDF)
        (all_lcQ_matrix F)
      rw [List.length_map] at hproj
      have hqF : qListSize (F.map qclauseToQForm) ≤ qSize (matrixToQForm F) := by
        simp only [matrixToQForm, qSize_qConj]; omega
      have hproj_b : gDagSize (fullGConjProjMem (F.map qclauseToQForm) _ _) ≤ 16 * Q ^ 5 :=
        Nat.le_trans hproj (Nat.le_trans (mul_lin_lin (by omega : 4 * (F.length + 1) ≤ 4 * Q)
          (by omega : qListSize (F.map qclauseToQForm) + F.length + 4 ≤ 4 * Q))
          (Nat.mul_le_mul_left 16 hQ2_5))
      have hl20 : gDagSize (lemma20Clause P F l D hDF) ≤ 4000 * Q ^ 5 :=
        Nat.le_trans (lemma20Clause_size P F l D hDF)
          (Nat.mul_le_mul_left 4000 (Nat.pow_le_pow_left hQle 5))
      have hDl := max_clause_len_of_mem hDF
      have hDW : qSize (substOneFVar l.var W (qclauseToQForm D)) ≤ 18 * Q ^ 2 :=
        Nat.le_trans (qSize_substClause_le l lForm D)
          (mul_lin_lin (by omega : 3 * D.length + 1 ≤ 3 * Q) (by omega : qSize lForm + 1 ≤ 6 * Q))
      have hqD : qSize (qclauseToQForm D) ≤ 3 * Q := by
        have := qSize_qclauseToQForm_le D; omega
      have hov_l : 5 * (qSize (qConj (F.map qclauseToQForm)) + qSize (qclauseToQForm D) + 1) ≤
          30 * Q ^ 5 := by
        have hqF_eq : qSize (qConj (F.map qclauseToQForm)) = qSize (matrixToQForm F) := rfl
        rw [hqF_eq]
        exact Nat.le_trans (by omega : _ ≤ 30 * Q) (Nat.mul_le_mul_left 30 (Nat.le_trans hQ2 hQ2_5))
      have hov_r : 5 * qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)) ≤
          90 * Q ^ 5 := by
        dsimp only [W] at hDW
        exact Nat.le_trans (Nat.mul_le_mul_left 5 hDW)
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 90 hQ2_5)
      have hsum := Nat.add_le_add (Nat.add_le_add hproj_b hl20) (Nat.add_le_add hov_l hov_r)
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
      refine Nat.le_trans hcu (Nat.le_trans (by omega : _ ≤
        gDagSize (fullGConjProjMem (F.map qclauseToQForm) _ _) +
          gDagSize (lemma20Clause P F l D hDF) +
          (5 * (qSize (qConj (F.map qclauseToQForm)) + qSize (qclauseToQForm D) + 1) +
           5 * qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D)))) ?_)
      exact Nat.le_trans hsum
        (Nat.mul_le_mul_right (Q ^ 5) (by decide : 16 + 4000 + 30 + 90 ≤ 6000)))
  have hql5 : 2 * qListSize (F.map fun D => substOneFVar l.var W (qclauseToQForm D)) ≤ 12 * Q ^ 5 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 hqlF)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 hQ2_5)
  have hlin5 : seqSize [matrixToQForm F] [] + 4 ≤ 10 * Q ^ 5 := by
    simp only [seqSize, qListSize]
    exact Nat.le_trans (by omega : qSize (matrixToQForm F) + 5 ≤ 10 * Q)
      (Nat.mul_le_mul_left 10 (Nat.le_trans hQ2 hQ2_5))
  have hin : 6000 * Q ^ 5 + 2 * qListSize (F.map fun D => substOneFVar l.var W (qclauseToQForm D)) +
      seqSize [matrixToQForm F] [] + 4 ≤ 7000 * Q ^ 5 := by
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (6000 * Q ^ 5)) hql5) hlin5
    rw [← Nat.add_mul, ← Nat.add_mul] at hsum
    have h7000 := Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 5) (by decide : 6000 + 12 + 10 ≤ 7000))
    omega
  exact Nat.le_trans hconj (Nat.le_trans (mul_lin_pow (by omega : F.length + 1 ≤ 2 * Q) hin)
    (Nat.mul_le_mul_right (Q ^ 6) (by decide : 2 * 7000 ≤ 20000)))

private theorem eq_qConj_nil_L {α : Type} (g : α → QForm) (a : α) :
    [.top, g a] = [qConj (([] : List α).map g), g a] := rfl
private theorem eq_qConj_nil_R {α : Type} (g : α → QForm) (a : α) :
    [(g a).and .top] = [qConj ((([] : List α) ++ [a]).map g)] := rfl
private theorem eq_qConj_cons_L {α : Type} (g : α → QForm) (x : α) (rest : List α) (a : α) :
    [(g x).and (qConj (rest.map g)), g a] = [qConj ((x :: rest).map g), g a] := rfl
private theorem eq_qConj_cons_R {α : Type} (g : α → QForm) (x : α) (rest : List α) (a : α) :
    [(g x).and (qConj ((rest ++ [a]).map g))] = [qConj (((x :: rest) ++ [a]).map g)] := rfl

private def fullGConjSplitAppend {α : Type} (g : α → QForm) (hg : ∀ a, lcQ 0 (g a) = true) :
    (xs : List α) → (a : α) → FullGProof [qConj (xs.map g), g a] [qConj ((xs ++ [a]).map g)]
  | [], a =>
      have htop : lcQ 0 .top = true := by decide
      fullGCastL (eq_qConj_nil_L g a)
        (fullGCastR (eq_qConj_nil_R g a)
          (fullGAndR (g a) .top (fullGWeakenL .top htop (fullGAx (g a) (hg a)))
            (fullGTopR List.mem_cons_self
              (fun γ h => (List.mem_cons.mp h).elim (· ▸ htop)
                (fun h' => (List.mem_singleton.mp h') ▸ hg a))
              (fun δ h => (List.mem_singleton.mp h) ▸ htop))))
  | x :: rest, a =>
      let L_rest := qConj (rest.map g)
      let R_rest := qConj ((rest ++ [a]).map g)
      have hLr : lcQ 0 L_rest = true :=
        lcQ_qConj fun f hf => by obtain ⟨z, _, rfl⟩ := List.mem_map.mp hf; exact hg z
      have ih := fullGConjSplitAppend g hg rest a
      have hx_branch : FullGProof [g x, L_rest, g a] [g x] :=
        fullGExchangeL (Γ₁ := [g x]) (Γ₂ := []) (g a) L_rest
          (fullGExchangeL (Γ₁ := []) (Γ₂ := [L_rest]) (g a) (g x)
            (fullGWeakenL (g a) (hg a)
              (fullGExchangeL (Γ₁ := []) (Γ₂ := []) L_rest (g x)
                (fullGWeakenL L_rest hLr (fullGAx (g x) (hg x))))))
      fullGCastL (eq_qConj_cons_L g x rest a)
        (fullGCastR (eq_qConj_cons_R g x rest a)
          (fullGAndL (g x) L_rest
            (fullGAndR (g x) R_rest hx_branch (fullGWeakenL (g x) (hg x) ih))))

private theorem fullGConjSplitAppend_size {α : Type} (g : α → QForm)
    (hg : ∀ a, lcQ 0 (g a) = true) :
    (xs : List α) → (a : α) →
      gDagSize (fullGConjSplitAppend g hg xs a) ≤
        20 * (xs.length + 1) * (qSize (qConj (xs.map g)) + qSize (g a) + 4)
  | [], a => by
      dsimp only [fullGConjSplitAppend]
      rw [fullGCastL_size, fullGCastR_size, fullGAndR_size, fullGWeakenL_size, fullGAx_size,
        fullGTopR_size]
      simp only [seqSize, qListSize, qSize, qConj, List.map_nil, List.length_nil]
      omega
  | x :: rest, a => by
      have ih := fullGConjSplitAppend_size g hg rest a
      have hrest_le : qSize (qConj ((rest ++ [a]).map g)) =
          qSize (qConj (rest.map g)) + qSize (g a) + 1 := by
        simp only [qSize_qConj, List.map_append, List.map_singleton, List.length_map,
          qListSize_append, qListSize, List.length_append, List.length_singleton]; omega
      dsimp only [fullGConjSplitAppend]
      rw [fullGCastL_size, fullGCastR_size, fullGAndL_size, fullGAndR_size,
        fullGExchangeL_size, fullGExchangeL_size, fullGWeakenL_size,
        fullGExchangeL_size, fullGWeakenL_size, fullGAx_size, fullGWeakenL_size]
      simp only [List.nil_append, List.cons_append, seqSize, qListSize, qSize, qConj, List.map_cons,
        List.length_cons] at ih ⊢
      rw [hrest_le]
      set S := qSize (g x) + qSize (qConj (rest.map g)) + 1 + qSize (g a) + 4
      have hs : qSize (qConj (rest.map g)) + qSize (g a) + 4 ≤ S := by dsimp only [S]; omega
      have ih' := Nat.le_trans ih (Nat.mul_le_mul_left (20 * (rest.length + 1)) hs)
      have hr : 20 * (rest.length + 1) * S + 20 * S = 20 * (rest.length + 1 + 1) * S := by
        rw [show 20 * (rest.length + 1 + 1) = 20 * (rest.length + 1) + 20 by omega, Nat.add_mul]
      omega

/-- Combine `[H] ⊢ [qConj (xs.map g)]` and `[H] ⊢ [g a]` into `[H] ⊢ [qConj ((xs ++ [a]).map g)]`. -/
def fullGCombineConjAppend {α : Type} (g : α → QForm) (hg : ∀ a, lcQ 0 (g a) = true)
    {H : QForm} (hH : lcQ 0 H = true) (xs : List α) (a : α)
    (d₁ : FullGProof [H] [qConj (xs.map g)]) (d₂ : FullGProof [H] [g a]) :
    FullGProof [H] [qConj ((xs ++ [a]).map g)] :=
  let F' := qConj (xs.map g); let C' := g a; let R' := qConj ((xs ++ [a]).map g)
  have hF' : lcQ 0 F' = true :=
    lcQ_qConj fun f hf => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hf; exact hg y
  have hR' : lcQ 0 R' = true :=
    lcQ_qConj fun f hf => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hf; exact hg y
  have hL_d1 : FullGProof [H] [F', R'] :=
    fullGExchangeR (Δ₁ := []) (Δ₂ := []) R' F' (fullGWeakenR R' hR' d₁)
  have hL_d2 : FullGProof [F', H] [C', R'] :=
    fullGExchangeR (Δ₁ := []) (Δ₂ := []) R' C' (fullGWeakenR R' hR' (fullGWeakenL F' hF' d₂))
  have hSplit : FullGProof [C', F', H] [R'] :=
    fullGExchangeL (Γ₁ := []) (Γ₂ := [H]) F' C' (fullGExchangeL (Γ₁ := [F']) (Γ₂ := []) H C'
      (fullGExchangeL (Γ₁ := []) (Γ₂ := [C']) H F' (fullGWeakenL H hH (fullGConjSplitAppend g hg xs a))))
  fullGCut F' hF' hL_d1 (fullGCut C' (hg a) hL_d2 hSplit)

/-- Linear-in-`xs.length` size bound for `fullGCombineConjAppend`. -/
theorem fullGCombineConjAppend_size {α : Type} (g : α → QForm)
    (hg : ∀ a, lcQ 0 (g a) = true) {H : QForm} (hH : lcQ 0 H = true) (xs : List α) (a : α)
    (d₁ : FullGProof [H] [qConj (xs.map g)]) (d₂ : FullGProof [H] [g a]) :
    gDagSize (fullGCombineConjAppend g hg hH xs a d₁ d₂) ≤
      gDagSize d₁ + gDagSize d₂ +
        20 * (xs.length + 2) * (qSize (qConj (xs.map g)) + qSize (g a) + qSize H + 4) := by
  have hrest_le : qSize (qConj ((xs ++ [a]).map g)) = qSize (qConj (xs.map g)) + qSize (g a) + 1 := by
    simp only [qSize_qConj, List.map_append, List.map_singleton, List.length_map,
      qListSize_append, qListSize, List.length_append, List.length_singleton]; omega
  dsimp only [fullGCombineConjAppend]
  rw [fullGCut_size, fullGCut_size, fullGExchangeR_size, fullGWeakenR_size, fullGExchangeR_size,
    fullGWeakenR_size, fullGWeakenL_size, fullGExchangeL_size, fullGExchangeL_size,
    fullGExchangeL_size, fullGWeakenL_size]
  have hs := fullGConjSplitAppend_size g hg xs a
  simp only [List.nil_append, List.cons_append, seqSize, qListSize, hrest_le] at hs ⊢
  set S := qSize (qConj (xs.map g)) + qSize (g a) + qSize H + 4
  have hsp : qSize (qConj (xs.map g)) + qSize (g a) + 4 ≤ S := by dsimp only [S]; omega
  have hs' := Nat.le_trans hs (Nat.mul_le_mul_left (20 * (xs.length + 1)) hsp)
  have hadd : 20 * (xs.length + 1) * S + 20 * S = 20 * (xs.length + 2) * S := by
    rw [show 20 * (xs.length + 2) = 20 * (xs.length + 1) + 20 by omega, Nat.add_mul]
  omega

/-- Size bound for appending one clause `C` to `matrixToQForm F`. -/
theorem qSize_matrix_append_le (F : List QClause) (C : QClause) :
    qSize (matrixToQForm (F ++ [C])) ≤ qSize (matrixToQForm F) + 3 * C.length + 4 := by
  have hC := qSize_qclauseToQForm_le C
  simp only [matrixToQForm, List.map_append, List.map_singleton, qSize_qConj, List.length_map,
    qListSize_append, qListSize, List.length_append, List.length_singleton]; omega

/-- **Chew–Heule `Theorem 1` (`ATA` rule):** Any valid asymmetric tautology addition
`atCheck F C hs = true` preserves wrapped provability `[Π F] ⊢ [Π (F ++ [C])]` in `FullGProof`. -/
def fullG_theorem1_ata (P : Prefix) (F : List QClause) (C : QClause) (hs : List QClause)
    (hat : atCheck F C hs = true) :
    FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm (F ++ [C]))] :=
  fullG_lemma12_prefix_mono P
    (fullGCastR (congrArg (fun x => [x]) (rfl : qConj ((F ++ [C]).map qclauseToQForm) =
        matrixToQForm (F ++ [C])))
      (fullGCombineConjAppend qclauseToQForm lcQ_qclauseToQForm (lcQ_matrixToQForm F) F C
        (fullGAx (matrixToQForm F) (lcQ_matrixToQForm F)) (fullG_atCheck F C hs hat)))

/-- Explicit polynomial size bound for `fullG_theorem1_ata`. -/
theorem fullG_theorem1_ata_size (P : Prefix) (F : List QClause) (C : QClause) (hs : List QClause)
    (hat : atCheck F C hs = true) :
    gDagSize (fullG_theorem1_ata P F C hs hat) ≤
      10 ^ 5 * (qSize (matrixToQForm F) + C.length + hs.length + P.length + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + hs.length + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem1_ata P F C hs hat) ≤ 10 ^ 5 * Q ^ 5 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ2_4 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)
  have hQ4_5 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5)
  have hQ2_5 : Q ^ 2 ≤ Q ^ 5 := Nat.le_trans hQ2_4 hQ4_5
  have hQ1_5 : Q ≤ Q ^ 5 := Nat.le_trans
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)) hQ2_5
  have hFl := matrix_length_le_qSize F
  have hC := qSize_qclauseToQForm_le C
  have hFC := qSize_matrix_append_le F C
  dsimp only [fullG_theorem1_ata]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size P _) ?_
  rw [fullGCastR_size]
  have hcomb := fullGCombineConjAppend_size qclauseToQForm lcQ_qclauseToQForm
    (lcQ_matrixToQForm F) F C (fullGAx (matrixToQForm F) (lcQ_matrixToQForm F))
    (fullG_atCheck F C hs hat)
  have hcomb_ax : gDagSize (fullGCombineConjAppend qclauseToQForm lcQ_qclauseToQForm
      (lcQ_matrixToQForm F) F C (fullGAx (matrixToQForm F) (lcQ_matrixToQForm F))
      (fullG_atCheck F C hs hat)) ≤
      seqSize [matrixToQForm F] [matrixToQForm F] + gDagSize (fullG_atCheck F C hs hat) +
        20 * (F.length + 2) * (qSize (qConj (F.map qclauseToQForm)) + qSize (qclauseToQForm C) +
          qSize (matrixToQForm F) + 4) := by
    rw [← fullGAx_size (matrixToQForm F) (lcQ_matrixToQForm F)]
    exact hcomb
  have hat1 := fullG_atCheck_size F C hs hat
  have hat2 : atCheckBudget F C hs ≤ atCheckLenBudget F C.length hs.length := Nat.le_refl _
  have hat3 := atCheckLenBudget_poly_le F C.length hs.length
  have hat4 : 1300 * (qSize (matrixToQForm F) + C.length + hs.length + 2) ^ 4 ≤ 1300 * Q ^ 5 :=
    Nat.le_trans (Nat.mul_le_mul_left 1300 (Nat.pow_le_pow_left (by omega) 4))
      (Nat.mul_le_mul_left 1300 hQ4_5)
  have hat_fin := Nat.le_trans hat1 (Nat.le_trans hat2 (Nat.le_trans hat3 hat4))
  have hcomb_b : 20 * (F.length + 2) * (qSize (qConj (F.map qclauseToQForm)) +
      qSize (qclauseToQForm C) + qSize (matrixToQForm F) + 4) ≤ 240 * Q ^ 5 :=
    Nat.le_trans (mul_lin_lin (by omega : 20 * (F.length + 2) ≤ 40 * Q)
      (by have h : qSize (qConj (F.map qclauseToQForm)) = qSize (matrixToQForm F) := rfl
          omega : qSize (qConj (F.map qclauseToQForm)) + qSize (qclauseToQForm C) +
            qSize (matrixToQForm F) + 4 ≤ 6 * Q))
      (Nat.mul_le_mul_left 240 hQ2_5)
  have hmono_b : 2 * P.length * (qSize (matrixToQForm F) + qSize (matrixToQForm (F ++ [C])) +
      2 * P.length + 1) ≤ 16 * Q ^ 5 :=
    Nat.le_trans (mul_lin_lin (by omega : 2 * P.length ≤ 2 * Q)
      (by omega : qSize (matrixToQForm F) + qSize (matrixToQForm (F ++ [C])) +
        2 * P.length + 1 ≤ 8 * Q))
      (Nat.mul_le_mul_left 16 hQ2_5)
  have hqF_eq : qSize (qConj (F.map qclauseToQForm)) = qSize (matrixToQForm F) := rfl
  simp only [seqSize, qListSize, hqF_eq] at hcomb_ax hcomb_b
  have hax5 : 2 * qSize (matrixToQForm F) + 1 ≤ 4 * Q ^ 5 :=
    Nat.le_trans (by omega : _ ≤ 4 * Q) (Nat.mul_le_mul_left 4 hQ1_5)
  have hsum := Nat.add_le_add (Nat.add_le_add hat_fin hcomb_b) (Nat.add_le_add hmono_b hax5)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  refine Nat.le_trans (Nat.add_le_add_right hcomb_ax _) ?_
  refine Nat.le_trans (by omega : _ ≤
    gDagSize (fullG_atCheck F C hs hat) +
      20 * (F.length + 2) * (qSize (matrixToQForm F) +
        qSize (qclauseToQForm C) + qSize (matrixToQForm F) + 4) +
      (2 * P.length * (qSize (matrixToQForm F) + qSize (matrixToQForm (F ++ [C])) +
        2 * P.length + 1) + (2 * qSize (matrixToQForm F) + 1))) ?_
  exact Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 5) (by decide : 1300 + 240 + 16 + 4 ≤ 10 ^ 5))

private def qrataBody (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hlC : l ∈ C) (hqr : hasQRAT P F C l H = true) :
    FullGProof [matrixToQForm F]
      [substOneFVar l.var (qratExistSubst P F l) (matrixToQForm (F ++ [C]))] :=
  let W := qratExistSubst P F l
  have hlF : lcQ 0 (qratExistLitForm P F l) = true :=
    lcQ_of_isQFree (isQFree_qratExistLitForm P F l)
  have hW_lc : lcQ 0 W = true := lcQ_substWitnessOfLit l hlF
  fullGCastR (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W (F ++ [C])).symm)
    (fullGCombineConjAppend (fun D => substOneFVar l.var W (qclauseToQForm D))
      (fun D => lcQ_substOneFVar0 l.var hW_lc (lcQ_qclauseToQForm D))
      (lcQ_matrixToQForm F) F C
      (fullGCastR (congrArg (fun x => [x]) (substOneFVar_matrixToQForm l.var W F))
        (fullG_lemma20 P F l))
      (fullG_lemma19 P F C l H hlC hqr))

private theorem qrataBody_size (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) (hlC : l ∈ C) (hqr : hasQRAT P F C l H = true)
    (Q : Nat) (hQle : qSize (matrixToQForm F) + C.length + totalHints H + 2 ≤ Q) :
    gDagSize (qrataBody P F C l H hlC hqr) ≤ 150000 * Q ^ 6 := by
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ3_6 : Q ^ 3 ≤ Q ^ 6 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 6)
  have hQ5_6 : Q ^ 5 ≤ Q ^ 6 := Nat.pow_le_pow_right hQ1 (by decide : 5 ≤ 6)
  have hFl := matrix_length_le_qSize F; have hC := qSize_qclauseToQForm_le C
  have hW := qSize_qratExistSubst_le P F l
  have hW_lin : qSize (qratExistSubst P F l) ≤ 7 * Q := by omega
  have hCW : qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm C)) ≤ 21 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by omega : qSize (qclauseToQForm C) ≤ 3 * Q) hW_lin)
  dsimp only [qrataBody]
  rw [fullGCastR_size]
  have hcomb := fullGCombineConjAppend_size
    (fun D => substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D))
    (fun D => lcQ_substOneFVar0 l.var (lcQ_substWitnessOfLit l
      (lcQ_of_isQFree (isQFree_qratExistLitForm P F l))) (lcQ_qclauseToQForm D))
    (lcQ_matrixToQForm F) F C
    (fullGCastR (congrArg (fun x => [x])
      (substOneFVar_matrixToQForm l.var (qratExistSubst P F l) F)) (fullG_lemma20 P F l))
    (fullG_lemma19 P F C l H hlC hqr)
  rw [fullGCastR_size] at hcomb
  have h19_b : gDagSize (fullG_lemma19 P F C l H hlC hqr) ≤ 10 ^ 5 * Q ^ 6 :=
    Nat.le_trans (fullG_lemma19_size P F C l H hlC hqr)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5))
        (Nat.mul_le_mul_left _ hQ5_6))
  have h20_b : gDagSize (fullG_lemma20 P F l) ≤ 20000 * Q ^ 6 :=
    Nat.le_trans (fullG_lemma20_size P F l)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6))
  have hqFw : qSize (qConj (F.map fun D =>
      substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D))) ≤ 7 * Q ^ 2 := by
    have heq := substOneFVar_matrixToQForm l.var (qratExistSubst P F l) F
    have hFW : qSize (substOneFVar l.var (qratExistSubst P F l) (matrixToQForm F)) ≤ 7 * Q ^ 2 :=
      Nat.le_trans (qSize_substOneFVar_le l.var _ _)
        (mul_lin_lin (by omega : qSize (matrixToQForm F) ≤ 1 * Q) hW_lin)
    rwa [← heq]
  have hcomb_b : 20 * (F.length + 2) * (qSize (qConj (F.map fun D =>
      substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm D))) +
      qSize (substOneFVar l.var (qratExistSubst P F l) (qclauseToQForm C)) +
      qSize (matrixToQForm F) + 4) ≤ 1600 * Q ^ 6 := by
    have hqF2 : qSize (matrixToQForm F) + 4 ≤ 3 * Q ^ 2 :=
      Nat.le_trans (by omega : _ ≤ 3 * Q) (Nat.mul_le_mul_left 3 hQ1_2)
    have hin := Nat.add_le_add (Nat.add_le_add hqFw hCW) hqF2
    rw [← Nat.add_mul, ← Nat.add_mul] at hin
    rw [Nat.add_assoc (_ + _) (qSize (matrixToQForm F)) 4]
    exact Nat.le_trans (mul_lin_pow (by omega : 20 * (F.length + 2) ≤ 40 * Q)
      (Nat.le_trans hin (Nat.mul_le_mul_right (Q ^ 2) (by decide : 7 + 21 + 3 ≤ 40))))
      (Nat.mul_le_mul_left 1600 hQ3_6)
  have hsum := Nat.add_le_add (Nat.add_le_add h20_b h19_b) hcomb_b
  rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans hcomb (Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 6) (by decide : 20000 + 10 ^ 5 + 1600 ≤ 150000)))

/-- **Chew–Heule `Theorem 1` (`QRATA` rule):** Any valid existential `QRAT` addition (`QRATA`)
over a duplicate-free prefix `P` preserves wrapped provability `[Π F] ⊢ [Π (F ++ [C])]` in
`FullGProof`. -/
def fullG_theorem1_qrata (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (hex : quantOf P l.var = some .exist) (hlC : l ∈ C) (hqr : hasQRAT P F C l H = true) :
    FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm (F ++ [C]))] :=
  let r := splitPrefixAt P l.var; let P₁ := r.1; let P₂ := r.2.2
  have hsp : r.2.1 = some .exist ∧ P = P₁ ++ (.exist, l.var) :: P₂ ∧ l.var ∉ prefixVars P₁ :=
    splitPrefixAt_spec P hex
  have hdisj : l.var ∉ prefixVars P₂ ∧
      ∀ v ∈ prefixVars P₂, ∀ w, levelOf P w < levelOf P l.var → v ≠ w :=
    splitPrefixAt_inner_disjoint hnd hex
  let W := qratExistSubst P F l
  let hW_comm : ∀ v ∈ prefixVars P₂, usesVarQ v W = false := fun v hv =>
    usesVarQ_qratExistSubst_false (fun heq => hdisj.1 (heq ▸ hv)) (hdisj.2 v hv)
  have dP2 : FullGProof [wrapPrefix P₂ (matrixToQForm F)]
      [substOneFVar l.var W (wrapPrefix P₂ (matrixToQForm (F ++ [C])))] :=
    fullGCastR (congrArg (fun x => [x])
        (substOneFVar_wrapPrefix_comm hdisj.1 hW_comm (matrixToQForm (F ++ [C]))))
      (fullG_lemma12_prefix_mono P₂ (qrataBody P F C l H hlC hqr))
  have dBind : FullGProof [bindQuant .exist l.var (wrapPrefix P₂ (matrixToQForm F))]
      [bindQuant .exist l.var (wrapPrefix P₂ (matrixToQForm (F ++ [C])))] :=
    fullG_ex_witness l.var W (isQFree_qratExistSubst P F l) dP2
      (lcQ_wrapPrefix P₂ (lcQ_matrixToQForm (F ++ [C])))
  have hPeqL : [wrapPrefix P₁ (bindQuant .exist l.var (wrapPrefix P₂ (matrixToQForm F)))] =
      [wrapPrefix P (matrixToQForm F)] := by rw [hsp.2.1, wrapPrefix_append]; rfl
  have hPeqR : [wrapPrefix P₁ (bindQuant .exist l.var (wrapPrefix P₂ (matrixToQForm (F ++ [C]))))] =
      [wrapPrefix P (matrixToQForm (F ++ [C]))] := by rw [hsp.2.1, wrapPrefix_append]; rfl
  fullGCastL hPeqL (fullGCastR hPeqR (fullG_lemma12_prefix_mono P₁ dBind))

/-- Explicit degree-6 polynomial size bound for `fullG_theorem1_qrata`. -/
theorem fullG_theorem1_qrata_size (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (hex : quantOf P l.var = some .exist) (hlC : l ∈ C) (hqr : hasQRAT P F C l H = true) :
    gDagSize (fullG_theorem1_qrata P hnd F C l H hex hlC hqr) ≤
      10 ^ 6 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 6 := by
  suffices hmain : ∀ Q : Nat,
      qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem1_qrata P hnd F C l H hex hlC hqr) ≤ 10 ^ 6 * Q ^ 6 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ3_6 : Q ^ 3 ≤ Q ^ 6 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 6)
  have hQ2_6 := Nat.le_trans (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)) hQ3_6
  have hQ1_6 := Nat.le_trans hQ1_2 hQ2_6
  have hsp := splitPrefixAt_spec P hex
  have hPlen : (splitPrefixAt P l.var).1.length + (splitPrefixAt P l.var).2.2.length + 1 =
      P.length := by
    have := congrArg List.length hsp.2.1; simp only [List.length_append, List.length_cons] at this; omega
  have hFl := matrix_length_le_qSize F; have hC := qSize_qclauseToQForm_le C
  have hFC := qSize_matrix_append_le F C; have hW := qSize_qratExistSubst_le P F l
  have hW_lin : qSize (qratExistSubst P F l) ≤ 7 * Q := by omega
  have hFCW : qSize (substOneFVar l.var (qratExistSubst P F l) (matrixToQForm (F ++ [C]))) ≤
      28 * Q ^ 2 :=
    Nat.le_trans (qSize_substOneFVar_le l.var _ _)
      (mul_lin_lin (by omega : qSize (matrixToQForm (F ++ [C])) ≤ 4 * Q) hW_lin)
  dsimp only [fullG_theorem1_qrata]
  rw [fullGCastL_size, fullGCastR_size]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size _ _) ?_
  rw [fullG_ex_witness_size, fullGCastR_size]
  have hp2 := fullG_lemma12_prefix_mono_size (splitPrefixAt P l.var).2.2 (qrataBody P F C l H hlC hqr)
  have hb := qrataBody_size P F C l H hlC hqr Q (by omega)
  have hwrap_p2 : 2 * (splitPrefixAt P l.var).2.2.length *
      (qSize (matrixToQForm F) +
        qSize (substOneFVar l.var (qratExistSubst P F l) (matrixToQForm (F ++ [C]))) +
        2 * (splitPrefixAt P l.var).2.2.length + 1) ≤ 100 * Q ^ 6 := by
    have hqF2 : qSize (matrixToQForm F) + 2 * (splitPrefixAt P l.var).2.2.length + 1 ≤ 4 * Q ^ 2 :=
      Nat.le_trans (by omega : _ ≤ 4 * Q) (Nat.mul_le_mul_left 4 hQ1_2)
    have hin := Nat.add_le_add hFCW hqF2
    rw [← Nat.add_mul] at hin
    have hrew : qSize (matrixToQForm F) +
        qSize (substOneFVar l.var (qratExistSubst P F l) (matrixToQForm (F ++ [C]))) +
        2 * (splitPrefixAt P l.var).2.2.length + 1 =
        qSize (substOneFVar l.var (qratExistSubst P F l) (matrixToQForm (F ++ [C]))) +
        (qSize (matrixToQForm F) + 2 * (splitPrefixAt P l.var).2.2.length + 1) := by omega
    rw [hrew]
    exact Nat.le_trans (mul_lin_pow (by omega : 2 * (splitPrefixAt P l.var).2.2.length ≤ 2 * Q)
      (Nat.le_trans hin (Nat.mul_le_mul_right (Q ^ 2) (by decide : 28 + 4 ≤ 50))))
      (Nat.mul_le_mul_left 100 hQ3_6)
  have hwrap_p1 : 2 * (splitPrefixAt P l.var).1.length *
      (qSize (bindQuant .exist l.var (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm F))) +
        qSize (bindQuant .exist l.var (wrapPrefix (splitPrefixAt P l.var).2.2 (matrixToQForm (F ++ [C])))) +
        2 * (splitPrefixAt P l.var).1.length + 1) ≤ 20 * Q ^ 6 := by
    simp only [qSize_bindQuant, qSize_wrapPrefix]
    exact Nat.le_trans (mul_lin_lin (by omega : 2 * (splitPrefixAt P l.var).1.length ≤ 2 * Q)
      (by omega : qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 1 +
        (qSize (matrixToQForm (F ++ [C])) + (splitPrefixAt P l.var).2.2.length + 1) +
        2 * (splitPrefixAt P l.var).1.length + 1 ≤ 10 * Q))
      (Nat.mul_le_mul_left 20 hQ2_6)
  simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix] at hwrap_p1 ⊢
  have htail : qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 0 +
      (qSize (matrixToQForm (F ++ [C])) + (splitPrefixAt P l.var).2.2.length + 1 + 0) + 1 +
      (qSize (matrixToQForm F) + (splitPrefixAt P l.var).2.2.length + 1 + 0 +
        (qSize (matrixToQForm (F ++ [C])) + (splitPrefixAt P l.var).2.2.length + 1 + 0) + 1) ≤
      40 * Q ^ 6 :=
    Nat.le_trans (by omega : _ ≤ 40 * Q) (Nat.mul_le_mul_left 40 hQ1_6)
  have hsum := Nat.add_le_add (Nat.add_le_add hb hwrap_p2) (Nat.add_le_add htail hwrap_p1)
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  have hfin := Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 6)
    (by decide : 150000 + 100 + 40 + 20 ≤ 10 ^ 6))
  omega

/-- **Clause deletion / sub-matrix projection (`delete` rule):** If every clause of `M₂` belongs to
`M₁`, then `[wrapPrefix P (matrixToQForm M₁)] ⊢ [wrapPrefix P (matrixToQForm M₂)]`. -/
def fullG_theorem1_delete (P : Prefix) (M₁ M₂ : List QClause) (hsub : ∀ c ∈ M₂, c ∈ M₁) :
    FullGProof [wrapPrefix P (matrixToQForm M₁)] [wrapPrefix P (matrixToQForm M₂)] :=
  fullG_lemma12_prefix_mono P (fullG_matrix_perm M₁ M₂ hsub)

/-- Cubic polynomial size bound for `fullG_theorem1_delete`. -/
theorem fullG_theorem1_delete_size (P : Prefix) (M₁ M₂ : List QClause) (hsub : ∀ c ∈ M₂, c ∈ M₁) :
    gDagSize (fullG_theorem1_delete P M₁ M₂ hsub) ≤
      100 * (qSize (matrixToQForm M₁) + qSize (matrixToQForm M₂) + P.length + 2) ^ 3 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm M₁) + qSize (matrixToQForm M₂) + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem1_delete P M₁ M₂ hsub) ≤ 100 * Q ^ 3 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hM1_pos : 1 ≤ qSize (matrixToQForm M₁) := qSize_pos _; have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hM1 := matrix_length_le_qSize M₁; have hM2 := matrix_length_le_qSize M₂
  dsimp only [fullG_theorem1_delete]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size P _) ?_
  have hp := fullG_matrix_perm_size M₁ M₂ hsub
  have hp_b : (M₂.length + 1) * (4 * (M₁.length + 1) * (qSize (matrixToQForm M₁) + M₁.length + 4) +
      2 * qSize (matrixToQForm M₂) + qSize (matrixToQForm M₁) + 6) ≤ 50 * Q ^ 3 := by
    have h4 : 4 * (M₁.length + 1) * (qSize (matrixToQForm M₁) + M₁.length + 4) ≤ 16 * Q ^ 2 :=
      mul_lin_lin (by omega : 4 * (M₁.length + 1) ≤ 4 * Q)
        (by omega : qSize (matrixToQForm M₁) + M₁.length + 4 ≤ 4 * Q)
    have hrest : 2 * qSize (matrixToQForm M₂) + qSize (matrixToQForm M₁) + 6 ≤ 6 * Q ^ 2 :=
      Nat.le_trans (by omega : _ ≤ 6 * Q) (Nat.mul_le_mul_left 6 hQ1_2)
    have hin := Nat.add_le_add h4 hrest; rw [← Nat.add_mul] at hin
    have hrew : 4 * (M₁.length + 1) * (qSize (matrixToQForm M₁) + M₁.length + 4) +
        (2 * qSize (matrixToQForm M₂) + qSize (matrixToQForm M₁) + 6) =
        4 * (M₁.length + 1) * (qSize (matrixToQForm M₁) + M₁.length + 4) +
          2 * qSize (matrixToQForm M₂) + qSize (matrixToQForm M₁) + 6 := by omega
    rw [hrew] at hin
    exact Nat.le_trans (mul_lin_pow (by omega : M₂.length + 1 ≤ 1 * Q) hin)
      (Nat.mul_le_mul_right (Q ^ 3) (by decide : 16 + 6 ≤ 50))
  have hm_b : 2 * P.length * (qSize (matrixToQForm M₁) + qSize (matrixToQForm M₂) + 2 * P.length + 1) ≤
      6 * Q ^ 3 :=
    Nat.le_trans (mul_lin_lin (by omega : 2 * P.length ≤ 2 * Q)
      (by omega : qSize (matrixToQForm M₁) + qSize (matrixToQForm M₂) + 2 * P.length + 1 ≤ 3 * Q))
      (Nat.mul_le_mul_left 6 hQ2_3)
  have hsum := Nat.add_le_add (Nat.le_trans hp hp_b) hm_b; rw [← Nat.add_mul] at hsum
  exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 3) (by decide : 50 + 6 ≤ 100))

/-- Erasing a clause does not increase `qSize (matrixToQForm _)`. -/
theorem qSize_matrix_erase_le (F : List QClause) (C : QClause) :
    qSize (matrixToQForm (F.erase C)) ≤ qSize (matrixToQForm F) := by
  simp only [matrixToQForm, qSize_qConj, List.length_map]
  have hl : (F.erase C).length ≤ F.length := List.length_erase_le
  have hql : ∀ xs : List QClause, qListSize ((xs.erase C).map qclauseToQForm) ≤
      qListSize (xs.map qclauseToQForm) := by
    intro xs; induction xs with
    | nil => simp [qListSize]
    | cons x rest ih => rw [List.erase_cons]; split <;> simp only [List.map_cons, qListSize] <;> omega
  have := hql F; omega

/-- Every member of `F` belongs to `F.erase C ++ [C]`. -/
theorem mem_erase_append_of_mem {F : List QClause} {C c : QClause} (hc : c ∈ F) :
    c ∈ F.erase C ++ [C] := by
  by_cases heq : c = C
  · exact List.mem_append_right _ (List.mem_singleton.mpr heq)
  · exact List.mem_append_left _ ((List.mem_erase_of_ne heq).mpr hc)

/-- **Chew–Heule `Theorem 1` (`ATE` reverse step for true-QBF mode):** From `C ∈ F` and
`atCheck (F.erase C) C hs = true`, derive `[Π (F.erase C)] ⊢ [Π F]` in `FullGProof`. -/
def fullG_theorem1_ate_rev (P : Prefix) (F : List QClause) (C : QClause) (hs : List QClause)
    (hat : atCheck (F.erase C) C hs = true) :
    FullGProof [wrapPrefix P (matrixToQForm (F.erase C))] [wrapPrefix P (matrixToQForm F)] :=
  fullGCutUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm (F.erase C ++ [C])))
    (fullG_theorem1_ata P (F.erase C) C hs hat)
    (fullG_theorem1_delete P (F.erase C ++ [C]) F fun _ hc => mem_erase_append_of_mem hc)

/-- Explicit polynomial size bound for `fullG_theorem1_ate_rev`. -/
theorem fullG_theorem1_ate_rev_size (P : Prefix) (F : List QClause) (C : QClause) (hs : List QClause)
    (hat : atCheck (F.erase C) C hs = true) :
    gDagSize (fullG_theorem1_ate_rev P F C hs hat) ≤
      2 * 10 ^ 5 * (qSize (matrixToQForm F) + C.length + hs.length + P.length + 2) ^ 5 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + hs.length + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem1_ate_rev P F C hs hat) ≤ 2 * 10 ^ 5 * Q ^ 5 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _; have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_5 : Q ≤ Q ^ 5 := Nat.le_trans
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2))
    (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 5))
  have hQ3_5 : Q ^ 3 ≤ Q ^ 5 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 5)
  have herase_le := qSize_matrix_erase_le F C; have hFC := qSize_matrix_append_le (F.erase C) C
  dsimp only [fullG_theorem1_ate_rev]
  have hcu := fullGCutUnary_size (lcQ_wrapPrefix P (lcQ_matrixToQForm (F.erase C ++ [C])))
    (fullG_theorem1_ata P (F.erase C) C hs hat)
    (fullG_theorem1_delete P (F.erase C ++ [C]) F fun _ hc => mem_erase_append_of_mem hc)
  have h1 := Nat.le_trans (fullG_theorem1_ata_size P (F.erase C) C hs hat)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by omega : qSize (matrixToQForm (F.erase C)) + C.length + hs.length + P.length + 2 ≤ Q) 5))
  have h2_3 : gDagSize (fullG_theorem1_delete P (F.erase C ++ [C]) F
      fun _ hc => mem_erase_append_of_mem hc) ≤ 21600 * Q ^ 3 := by
    have hm := Nat.le_trans (fullG_theorem1_delete_size P (F.erase C ++ [C]) F
        fun _ hc => mem_erase_append_of_mem hc)
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega :
        qSize (matrixToQForm (F.erase C ++ [C])) + qSize (matrixToQForm F) + P.length + 2 ≤ 6 * Q) 3))
    rw [Nat.mul_pow, show (6 : Nat) ^ 3 = 216 from rfl, ← Nat.mul_assoc] at hm; exact hm
  have h2 := Nat.le_trans h2_3 (Nat.mul_le_mul_left 21600 hQ3_5)
  simp only [qSize_wrapPrefix] at hcu
  have h3 : 5 * (qSize (matrixToQForm (F.erase C)) + P.length +
      (qSize (matrixToQForm (F.erase C ++ [C])) + P.length) +
      (qSize (matrixToQForm F) + P.length) + 1) ≤ 100 * Q ^ 5 :=
    Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_5)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3; rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans hcu (Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 5) (by decide : 10 ^ 5 + 21600 + 100 ≤ 2 * 10 ^ 5)))

/-- **Chew–Heule `Theorem 1` (`QRATE` reverse step for true-QBF mode):** From `quantOf P l.var = some .exist`,
`l ∈ C`, and `hasQRAT P (F.erase C) C l H = true`, derive `[Π (F.erase C)] ⊢ [Π F]` in `FullGProof`. -/
def fullG_theorem1_qrate_rev (P : Prefix) (hnd : (prefixVars P).Nodup) (F : List QClause)
    (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (hex : quantOf P l.var = some .exist) (hlC : l ∈ C)
    (hqr : hasQRAT P (F.erase C) C l H = true) :
    FullGProof [wrapPrefix P (matrixToQForm (F.erase C))] [wrapPrefix P (matrixToQForm F)] :=
  fullGCutUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm (F.erase C ++ [C])))
    (fullG_theorem1_qrata P hnd (F.erase C) C l H hex hlC hqr)
    (fullG_theorem1_delete P (F.erase C ++ [C]) F fun _ hc => mem_erase_append_of_mem hc)

/-- Explicit degree-6 polynomial size bound for `fullG_theorem1_qrate_rev`. -/
theorem fullG_theorem1_qrate_rev_size (P : Prefix) (hnd : (prefixVars P).Nodup)
    (F : List QClause) (C : QClause) (l : QLit) (H : List (QClause × List QClause))
    (hex : quantOf P l.var = some .exist) (hlC : l ∈ C)
    (hqr : hasQRAT P (F.erase C) C l H = true) :
    gDagSize (fullG_theorem1_qrate_rev P hnd F C l H hex hlC hqr) ≤
      2 * 10 ^ 6 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 6 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem1_qrate_rev P hnd F C l H hex hlC hqr) ≤ 2 * 10 ^ 6 * Q ^ 6 from
    hmain _ (Nat.le_refl _)
  intro Q hQle
  have hqF_pos : 1 ≤ qSize (matrixToQForm F) := qSize_pos _; have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_6 : Q ≤ Q ^ 6 := Nat.le_trans
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2))
    (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 6))
  have hQ3_6 : Q ^ 3 ≤ Q ^ 6 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 6)
  have herase_le := qSize_matrix_erase_le F C; have hFC := qSize_matrix_append_le (F.erase C) C
  dsimp only [fullG_theorem1_qrate_rev]
  have hcu := fullGCutUnary_size (lcQ_wrapPrefix P (lcQ_matrixToQForm (F.erase C ++ [C])))
    (fullG_theorem1_qrata P hnd (F.erase C) C l H hex hlC hqr)
    (fullG_theorem1_delete P (F.erase C ++ [C]) F fun _ hc => mem_erase_append_of_mem hc)
  have h1 := Nat.le_trans (fullG_theorem1_qrata_size P hnd (F.erase C) C l H hex hlC hqr)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by omega : qSize (matrixToQForm (F.erase C)) + C.length + totalHints H + P.length + 2 ≤ Q) 6))
  have h2_3 : gDagSize (fullG_theorem1_delete P (F.erase C ++ [C]) F
      fun _ hc => mem_erase_append_of_mem hc) ≤ 21600 * Q ^ 3 := by
    have hm := Nat.le_trans (fullG_theorem1_delete_size P (F.erase C ++ [C]) F
        fun _ hc => mem_erase_append_of_mem hc)
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega :
        qSize (matrixToQForm (F.erase C ++ [C])) + qSize (matrixToQForm F) + P.length + 2 ≤ 6 * Q) 3))
    rw [Nat.mul_pow, show (6 : Nat) ^ 3 = 216 from rfl, ← Nat.mul_assoc] at hm; exact hm
  have h2 := Nat.le_trans h2_3 (Nat.mul_le_mul_left 21600 hQ3_6)
  simp only [qSize_wrapPrefix] at hcu
  have h3 : 5 * (qSize (matrixToQForm (F.erase C)) + P.length +
      (qSize (matrixToQForm (F.erase C ++ [C])) + P.length) +
      (qSize (matrixToQForm F) + P.length) + 1) ≤ 100 * Q ^ 6 :=
    Nat.le_trans (by omega : _ ≤ 100 * Q) (Nat.mul_le_mul_left 100 hQ1_6)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3; rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans hcu (Nat.le_trans hsum
    (Nat.mul_le_mul_right (Q ^ 6) (by decide : 10 ^ 6 + 21600 + 100 ≤ 2 * 10 ^ 6)))

/-- **Chew–Heule `Theorem 1` (`clauseAdd` reverse step for true-QBF mode):** Projection
`[wrapPrefix P (matrixToQForm (F ++ [C]))] ⊢ [wrapPrefix P (matrixToQForm F)]`. -/
def fullG_theorem1_clauseAdd_rev (P : Prefix) (F : List QClause) (C : QClause) :
    FullGProof [wrapPrefix P (matrixToQForm (F ++ [C]))] [wrapPrefix P (matrixToQForm F)] :=
  fullG_theorem1_delete P (F ++ [C]) F fun _ hc => List.mem_append_left [C] hc

/-- Cubic polynomial size bound for `fullG_theorem1_clauseAdd_rev`. -/
theorem fullG_theorem1_clauseAdd_rev_size (P : Prefix) (F : List QClause) (C : QClause) :
    gDagSize (fullG_theorem1_clauseAdd_rev P F C) ≤
      10 ^ 4 * (qSize (matrixToQForm F) + C.length + P.length + 2) ^ 3 := by
  suffices hmain : ∀ Q : Nat, qSize (matrixToQForm F) + C.length + P.length + 2 ≤ Q →
      gDagSize (fullG_theorem1_clauseAdd_rev P F C) ≤ 10 ^ 4 * Q ^ 3 from hmain _ (Nat.le_refl _)
  intro Q hQle
  have hFC := qSize_matrix_append_le F C
  dsimp only [fullG_theorem1_clauseAdd_rev]
  have h1 := fullG_theorem1_delete_size P (F ++ [C]) F fun _ hc => List.mem_append_left [C] hc
  have h2 : qSize (matrixToQForm (F ++ [C])) + qSize (matrixToQForm F) + P.length + 2 ≤ 4 * Q := by
    omega
  have hm := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h2 3)
  rw [Nat.mul_pow, show (4 : Nat) ^ 3 = 64 from rfl, ← Nat.mul_assoc] at hm
  exact Nat.le_trans h1 (Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ 3) (by decide : 100 * 64 ≤ 10 ^ 4)))

end PNP.CH22QRAT

