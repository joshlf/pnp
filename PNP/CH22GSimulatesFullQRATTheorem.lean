/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH22GSimulatesEURAndQRATTheorem

/-!
# Full `QRAT` (`+ EUR` and True-QBF Mode) p-Simulation by `G` (`CH '22` Theorem 5)

This module completes the Chew–Heule (*Relating Existing Powerful Proof Systems for QBF*, SAT 2022,
LIPIcs Vol. 236, `doi:10.4230/LIPIcs.SAT.2022.10` / ECCC TR20-159) proof of `FullQRAT ≤_p G`
(`Theorem 5`) in `FullGProof` (`GDAGProofBound none`):

1. **Prefix-Wrapped Endgames (`Section 1`):**
   - `fullG_strip_prefix_bot`: strips any quantifier prefix `P` from `Π ⊥ ⊢ []` in `O(|P|²)` size.
   - `fullG_empty_clause_refute`: derives `Π F ⊢ []` whenever `[] ∈ F`.
   - `fullG_intro_prefix_top` (`[CH22-E4]`): derives `[] ⊢ Π []` for any prefix `P` in `O(|P|²)` size.
2. **Existential Prefix Extension Lifting (`Section 2`):**
   - `fullG_existPrefixExt_lift`: derives `Π φ ⊢ Π' φ` whenever `isExistPrefixExt P P' = true`,
     `(prefixVars P').Nodup`, and inserted existential variables do not appear free in `φ`.
   - `fullG_existPrefixExt_drop`: dual derivation `Π' φ ⊢ Π φ` for true-QBF proofs.
3. **Full `QRAT (+ EUR)` Simulation & Soundness (`Sections 3–5`):**
   - `fullG_theorem5_refute` and `fullG_theorem5_true`: compile any `FullQRATRefutation Φ` into
     `FullGProof [pcnfToQForm Φ] []` and any `FullQRATTrueProof Φ` into
     `FullGProof [] [pcnfToQForm Φ]` with explicit `O(S⁷)` DAG size.
   - Strict 5-variable `EUR` vs `UR` / `QRATU` separation witness compiled directly to `FullGProof`.
   - Corollaries for `ExtQRATProof`, `PaddedQRATProof`, `QRATProof`, and syntactic soundness of
     both refutation and true-QBF `FullQRAT` proofs via `gDagProof_sound`.
-/

set_option autoImplicit false

namespace PNP.CH22QRAT

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QuantifiedFregeG

/-! ## Section 1: Prefix-Wrapped `⊥` Refutation and `[CH22-E4]` `⊤` Introduction Endgames -/

private theorem isQFree_fvar_full (v : Nat) : IsQFree (.fvar v) = true := rfl

private def fullGCutUnaryBot {A B : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [A] [B]) (d₂ : FullGProof [B] []) : FullGProof [A] [] :=
  have hA : lcQ 0 A = true := (fullGProof_all_lcQ d₁).1 A List.mem_cons_self
  fullGCut B hB d₁ (fullGExchangeL (Γ₁ := []) (Γ₂ := []) A B (fullGWeakenL A hA d₂))

private theorem fullGCutUnaryBot_size {A B : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [A] [B]) (d₂ : FullGProof [B] []) :
    gDagSize (fullGCutUnaryBot hB d₁ d₂) =
      gDagSize d₁ + gDagSize d₂ + 3 * qSize A + 2 * qSize B + 3 := by
  dsimp only [fullGCutUnaryBot]
  rw [fullGCut_size, fullGExchangeL_size, fullGWeakenL_size]
  simp only [List.nil_append, seqSize, qListSize]
  omega

private def fullGCutTopUnary {B C : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [] [B]) (d₂ : FullGProof [B] [C]) : FullGProof [] [C] :=
  have hC : lcQ 0 C = true := (fullGProof_all_lcQ d₂).2 C List.mem_cons_self
  fullGCut B hB (fullGExchangeR (Δ₁ := []) (Δ₂ := []) C B (fullGWeakenR C hC d₁)) d₂

private theorem fullGCutTopUnary_size {B C : QForm} (hB : lcQ 0 B = true)
    (d₁ : FullGProof [] [B]) (d₂ : FullGProof [B] [C]) :
    gDagSize (fullGCutTopUnary hB d₁ d₂) =
      gDagSize d₁ + gDagSize d₂ + 2 * qSize B + 3 * qSize C + 3 := by
  dsimp only [fullGCutTopUnary]
  rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size]
  simp only [List.nil_append, seqSize, qListSize]
  omega

/-- Strip any quantifier prefix `P` from `[wrapPrefix P .bot] ⊢ []` in `FullGProof`. -/
def fullG_strip_prefix_bot : (P : Prefix) → FullGProof [wrapPrefix P .bot] []
  | [] =>
      fullGCastL (show [.bot] = [wrapPrefix [] .bot] from rfl)
        (fullGBotL List.mem_cons_self (fun γ h => by rw [List.mem_singleton.mp h]; rfl)
          (fun _ h => by cases h))
  | (.exist, v) :: rest =>
      let φ := wrapPrefix rest .bot
      have hφ : lcQ 0 φ = true := lcQ_wrapPrefix rest rfl
      have hFr : freshForSeq v [] [] (closeOne 0 v φ) = true := by
        have hv : usesVarQ v (closeOne 0 v φ) = false := by simp [usesVarQ_closeOne]
        simp [freshForSeq, hv]
      fullGCastL (show [.ex (closeOne 0 v φ)] = [wrapPrefix ((.exist, v) :: rest) .bot] from rfl)
        (fullGExL (closeOne 0 v φ) v hFr (lcQ_closeOne v 0 φ hφ)
          (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne v 0 φ hφ).symm)
            (fullG_strip_prefix_bot rest)))
  | (.univ, v) :: rest =>
      let φ := wrapPrefix rest .bot
      have hφ : lcQ 0 φ = true := lcQ_wrapPrefix rest rfl
      fullGCastL (show [.all (closeOne 0 v φ)] = [wrapPrefix ((.univ, v) :: rest) .bot] from rfl)
        (fullGAllL (closeOne 0 v φ) (.fvar v) (isQFree_fvar_full v) (lcQ_closeOne v 0 φ hφ)
          (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne v 0 φ hφ).symm)
            (fullG_strip_prefix_bot rest)))

private theorem sq_step_4_le (n : Nat) :
    4 * (n + 1) ^ 2 + (n + 4) ≤ 4 * (n + 2) ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two]; nlinarith

/-- Quadratic DAG size bound for `fullG_strip_prefix_bot`. -/
theorem fullG_strip_prefix_bot_size : (P : Prefix) →
    gDagSize (fullG_strip_prefix_bot P) ≤ 4 * (P.length + 1) ^ 2
  | [] => by
      dsimp only [fullG_strip_prefix_bot]
      rw [fullGCastL_size, fullGBotL_size]; simp [seqSize, qListSize, qSize]
  | (.exist, v) :: rest => by
      have ih := fullG_strip_prefix_bot_size rest
      calc
        gDagSize (fullG_strip_prefix_bot ((.exist, v) :: rest))
          = gDagSize (fullG_strip_prefix_bot rest) + (rest.length + 3) := by
              dsimp only [fullG_strip_prefix_bot]
              rw [fullGCastL_size, fullGExL_size, fullGCastL_size]
              simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix]
              omega
        _ ≤ 4 * (rest.length + 1) ^ 2 + (rest.length + 4) := by omega
        _ ≤ 4 * (((Quant.exist, v) :: rest).length + 1) ^ 2 := by
              simpa only [List.length_cons] using sq_step_4_le rest.length
  | (.univ, v) :: rest => by
      have ih := fullG_strip_prefix_bot_size rest
      calc
        gDagSize (fullG_strip_prefix_bot ((.univ, v) :: rest))
          = gDagSize (fullG_strip_prefix_bot rest) + (rest.length + 3) := by
              dsimp only [fullG_strip_prefix_bot]
              rw [fullGCastL_size, fullGAllL_size, fullGCastL_size]
              simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix]
              omega
        _ ≤ 4 * (rest.length + 1) ^ 2 + (rest.length + 4) := by omega
        _ ≤ 4 * (((Quant.univ, v) :: rest).length + 1) ^ 2 := by
              simpa only [List.length_cons] using sq_step_4_le rest.length

private def emptyClauseProj (F : List QClause) (hnil : [] ∈ F) :
    FullGProof [matrixToQForm F] [.bot] :=
  fullGConjProjMem (F.map qclauseToQForm) (List.mem_map_of_mem hnil) fun φ hφ => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
    exact lcQ_qclauseToQForm c

/-- Derive `[wrapPrefix P (matrixToQForm F)] ⊢ []` whenever `[] ∈ F`. -/
def fullG_empty_clause_refute (P : Prefix) (F : List QClause) (hnil : [] ∈ F) :
    FullGProof [wrapPrefix P (matrixToQForm F)] [] :=
  fullGCutUnaryBot (lcQ_wrapPrefix P rfl)
    (fullG_lemma12_prefix_mono P (emptyClauseProj F hnil))
    (fullG_strip_prefix_bot P)

/-- Explicit cubic DAG size bound for `fullG_empty_clause_refute`. -/
theorem fullG_empty_clause_refute_size (P : Prefix) (F : List QClause) (hnil : [] ∈ F) :
    gDagSize (fullG_empty_clause_refute P F hnil) ≤
      50 * (qSize (matrixToQForm F) + P.length + 2) ^ 3 := by
  set Q := qSize (matrixToQForm F) + P.length + 2
  have hqF : 1 ≤ qSize (matrixToQForm F) := qSize_pos _
  have hQ3 : 3 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := Nat.le_trans (by decide : 1 ≤ 3) hQ3
  have hQ1_2 : Q ≤ Q ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2)
  have hQ2_3 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)
  have hQ1_3 : Q ≤ Q ^ 3 := Nat.le_trans hQ1_2 hQ2_3
  have hFl := matrix_length_le_qSize F
  have hqlF : qListSize (F.map qclauseToQForm) ≤ qSize (matrixToQForm F) := by
    simp [matrixToQForm, qSize_qConj]; omega
  dsimp only [fullG_empty_clause_refute]
  rw [fullGCutUnaryBot_size]
  have hmono := fullG_lemma12_prefix_mono_size P (emptyClauseProj F hnil)
  change gDagSize (fullG_lemma12_prefix_mono P (emptyClauseProj F hnil)) ≤
      gDagSize (emptyClauseProj F hnil) +
        2 * P.length * (qSize (matrixToQForm F) + qSize QForm.bot + 2 * P.length + 1) at hmono
  have hpj := fullGConjProjMem_size (F.map qclauseToQForm) (List.mem_map_of_mem hnil)
    fun φ hφ => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ; exact lcQ_qclauseToQForm c
  rw [List.length_map] at hpj
  have hpj_b : gDagSize (emptyClauseProj F hnil) ≤ 12 * Q ^ 3 := by
    have hm := mul_lin_lin (by omega : 4 * (F.length + 1) ≤ 4 * Q)
      (by omega : qListSize (F.map qclauseToQForm) + F.length + 4 ≤ 3 * Q)
    exact Nat.le_trans hpj (Nat.le_trans hm (Nat.mul_le_mul_left 12 hQ2_3))
  have hst := fullG_strip_prefix_bot_size P
  have hst_b : gDagSize (fullG_strip_prefix_bot P) ≤ 4 * Q ^ 3 :=
    Nat.le_trans hst (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega :
      P.length + 1 ≤ Q) 2)) (Nat.mul_le_mul_left 4 hQ2_3))
  have hm_tail : 2 * P.length * (qSize (matrixToQForm F) + qSize QForm.bot + 2 * P.length + 1) ≤
      8 * Q ^ 3 :=
    Nat.le_trans (mul_lin_lin (by omega : 2 * P.length ≤ 2 * Q)
      (by simp [qSize]; omega : qSize (matrixToQForm F) + qSize QForm.bot + 2 * P.length + 1 ≤ 4 * Q))
      (Nat.mul_le_mul_left 8 hQ2_3)
  simp only [qSize_wrapPrefix, qSize]
  have hlin : 3 * (qSize (matrixToQForm F) + P.length) + 2 * (1 + P.length) + 3 ≤ 20 * Q ^ 3 :=
    Nat.le_trans (by omega : _ ≤ 20 * Q) (Nat.mul_le_mul_left 20 hQ1_3)
  omega

/-- **`[CH22-E4]` True-QBF Top Introduction:** derives `[] ⊢ [wrapPrefix P (matrixToQForm [])]`
in `FullGProof` for any quantifier prefix `P` (vacuous binder introduction on `.top`). -/
def fullG_intro_prefix_top : (P : Prefix) → FullGProof [] [wrapPrefix P (matrixToQForm [])]
  | [] =>
      fullGCastR (show [.top] = [wrapPrefix [] (matrixToQForm [])] from rfl)
        (fullGTopR List.mem_cons_self (fun _ h => by cases h)
          (fun δ h => by rw [List.mem_singleton.mp h]; rfl))
  | (.exist, v) :: rest =>
      let φ := wrapPrefix rest (matrixToQForm [])
      have hφ : lcQ 0 φ = true := lcQ_wrapPrefix rest rfl
      fullGCastR (show [.ex (closeOne 0 v φ)] =
            [wrapPrefix ((.exist, v) :: rest) (matrixToQForm [])] from rfl)
        (fullGExR (closeOne 0 v φ) (.fvar v) (isQFree_fvar_full v) (lcQ_closeOne v 0 φ hφ)
          (fullGCastR (congrArg (fun x => [x]) (openQ_closeOne v 0 φ hφ).symm)
            (fullG_intro_prefix_top rest)))
  | (.univ, v) :: rest =>
      let φ := wrapPrefix rest (matrixToQForm [])
      have hφ : lcQ 0 φ = true := lcQ_wrapPrefix rest rfl
      have hFr : freshForSeq v [] [] (closeOne 0 v φ) = true := by
        have hv : usesVarQ v (closeOne 0 v φ) = false := by simp [usesVarQ_closeOne]
        simp [freshForSeq, hv]
      fullGCastR (show [.all (closeOne 0 v φ)] =
            [wrapPrefix ((.univ, v) :: rest) (matrixToQForm [])] from rfl)
        (fullGAllR (closeOne 0 v φ) v hFr (lcQ_closeOne v 0 φ hφ)
          (fullGCastR (congrArg (fun x => [x]) (openQ_closeOne v 0 φ hφ).symm)
            (fullG_intro_prefix_top rest)))

/-- Quadratic DAG size bound for `fullG_intro_prefix_top`. -/
theorem fullG_intro_prefix_top_size : (P : Prefix) →
    gDagSize (fullG_intro_prefix_top P) ≤ 4 * (P.length + 1) ^ 2
  | [] => by
      dsimp only [fullG_intro_prefix_top]
      rw [fullGCastR_size, fullGTopR_size]; simp [seqSize, qListSize, qSize]
  | (.exist, v) :: rest => by
      have ih := fullG_intro_prefix_top_size rest
      have h1 : gDagSize (fullG_intro_prefix_top ((.exist, v) :: rest)) =
          gDagSize (fullG_intro_prefix_top rest) + (rest.length + 3) := by
        dsimp only [fullG_intro_prefix_top]
        rw [fullGCastR_size, fullGExR_size, fullGCastR_size]
        simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix,
          matrixToQForm, qConj, List.map_nil]
        omega
      rw [h1]
      exact Nat.le_trans (by omega : gDagSize (fullG_intro_prefix_top rest) + (rest.length + 3) ≤
          4 * (rest.length + 1) ^ 2 + (rest.length + 4))
        (by simpa only [List.length_cons] using sq_step_4_le rest.length)
  | (.univ, v) :: rest => by
      have ih := fullG_intro_prefix_top_size rest
      have h1 : gDagSize (fullG_intro_prefix_top ((.univ, v) :: rest)) =
          gDagSize (fullG_intro_prefix_top rest) + (rest.length + 3) := by
        dsimp only [fullG_intro_prefix_top]
        rw [fullGCastR_size, fullGAllR_size, fullGCastR_size]
        simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix,
          matrixToQForm, qConj, List.map_nil]
        omega
      rw [h1]
      exact Nat.le_trans (by omega : gDagSize (fullG_intro_prefix_top rest) + (rest.length + 3) ≤
          4 * (rest.length + 1) ^ 2 + (rest.length + 4))
        (by simpa only [List.length_cons] using sq_step_4_le rest.length)

/-! ## Section 2: Existential Prefix Extension Lifting in `FullGProof` -/

private theorem mem_prefixVars_sublist {P₁ P₂ : Prefix} (hsub : P₁.Sublist P₂) {v : Nat}
    (hv : v ∈ prefixVars P₁) : v ∈ prefixVars P₂ := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨p, hsub.subset hp, rfl⟩

private theorem ext_lift_vac_cons_match {p : Quant × Nat} {P rest' : Prefix} {φ : QForm}
    (hnd : (prefixVars (p :: rest')).Nodup)
    (hvac : ∀ z ∈ prefixVars (p :: rest'), z ∉ prefixVars (p :: P) → usesVarQ z φ = false) :
    ∀ z ∈ prefixVars rest', z ∉ prefixVars P → usesVarQ z φ = false := by
  intro z hz1 hz2
  have hnin : p.2 ∉ prefixVars rest' := (List.nodup_cons.mp hnd).1
  have hne : z ≠ p.2 := fun heq => hnin (heq ▸ hz1)
  exact hvac z (List.mem_cons_of_mem _ hz1) fun hm => by
    rcases List.mem_cons.mp hm with hzp | hzP
    · exact hne hzp
    · exact hz2 hzP

private theorem ext_lift_vac_cons_ins {p : Quant × Nat} {z : Nat} {P rest' : Prefix} {φ : QForm}
    (hext : isExistPrefixExt (p :: P) rest' = true) (hnd : (prefixVars ((.exist, z) :: rest')).Nodup)
    (hvac : ∀ w ∈ prefixVars ((.exist, z) :: rest'), w ∉ prefixVars (p :: P) → usesVarQ w φ = false) :
    usesVarQ z (wrapPrefix rest' φ) = false := by
  have hznin : z ∉ prefixVars rest' := (List.nodup_cons.mp hnd).1
  have hnotP : z ∉ prefixVars (p :: P) := fun hm =>
    hznin (mem_prefixVars_sublist (isExistPrefixExt_sublist hext) hm)
  have hzφ : usesVarQ z φ = false := hvac z List.mem_cons_self hnotP
  rw [usesVarQ_wrapPrefix]
  simp [hznin, hzφ]

private theorem isExistPrefixExt_step_univ_false {p : Quant × Nat} {u : Nat} {P rest' : Prefix}
    (hne : p ≠ (.univ, u)) (h : isExistPrefixExt (p :: P) ((.univ, u) :: rest') = true) : False := by
  have hbeq : (p == (.univ, u)) = false := beq_false_of_ne hne
  simp [isExistPrefixExt, hbeq] at h

/-- **Existential Prefix Extension (`lift` for Refutation Mode):**
whenever `isExistPrefixExt P P' = true`, `(prefixVars P').Nodup`, and every variable in
`prefixVars P' \ prefixVars P` does not appear free in `φ`, `FullGProof` derives
`[wrapPrefix P φ] ⊢ [wrapPrefix P' φ]` in `O(|P'|² · (|φ| + |P'|))` size. -/
def fullG_existPrefixExt_lift : (P' P : Prefix) → (φ : QForm) → lcQ 0 φ = true →
    isExistPrefixExt P P' = true → (prefixVars P').Nodup →
    (∀ z ∈ prefixVars P', z ∉ prefixVars P → usesVarQ z φ = false) →
    FullGProof [wrapPrefix P φ] [wrapPrefix P' φ]
  | [], [], φ, hφ, _, _, _ =>
      fullGCastL (show [φ] = [wrapPrefix [] φ] from rfl)
        (fullGCastR (show [φ] = [wrapPrefix [] φ] from rfl) (fullGAx φ hφ))
  | [], _ :: _, _, _, hext, _, _ => False.elim (by cases hext)
  | (.univ, _) :: _, [], _, _, hext, _, _ => False.elim (by cases hext)
  | (.exist, z) :: rest', [], φ, hφ, hext, hnd, hvac =>
      have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
      have hznin : z ∉ prefixVars rest' := (List.nodup_cons.mp hnd).1
      have hzφ : usesVarQ z φ = false := hvac z List.mem_cons_self List.not_mem_nil
      have hzW : usesVarQ z (wrapPrefix rest' φ) = false := by
        rw [usesVarQ_wrapPrefix]; simp [hznin, hzφ]
      have ih := fullG_existPrefixExt_lift rest' [] φ hφ hext hnd'
        fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
      fullGCutUnary (lcQ_wrapPrefix rest' hφ) ih
        (fullG_lemma15_vacant_quant [] z (wrapPrefix rest' φ) (lcQ_wrapPrefix rest' hφ) hzW .plain .ex)
  | q :: rest', p :: P, φ, hφ, hext, hnd, hvac =>
      if hpq : p = q then
        let _ := hpq
        have hext' : isExistPrefixExt P rest' = true := by
          subst hpq; simpa [isExistPrefixExt] using hext
        have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
        have hvac' : ∀ z ∈ prefixVars rest', z ∉ prefixVars P → usesVarQ z φ = false := by
          subst hpq; exact ext_lift_vac_cons_match hnd hvac
        have ih := fullG_existPrefixExt_lift rest' P φ hφ hext' hnd' hvac'
        hpq ▸ fullG_lemma12_prefix_mono [p] ih
      else
        match q with
        | (.univ, u) => False.elim (isExistPrefixExt_step_univ_false hpq hext)
        | (.exist, z) =>
            have hext' : isExistPrefixExt (p :: P) rest' = true := by
              have hbeq : (p == (.exist, z)) = false := beq_false_of_ne hpq
              simpa [isExistPrefixExt, hbeq] using hext
            have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
            have hzW := ext_lift_vac_cons_ins hext' hnd hvac
            have ih := fullG_existPrefixExt_lift rest' (p :: P) φ hφ hext' hnd'
              fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
            fullGCutUnary (lcQ_wrapPrefix rest' hφ) ih
              (fullG_lemma15_vacant_quant [] z (wrapPrefix rest' φ)
                (lcQ_wrapPrefix rest' hφ) hzW .plain .ex)

private theorem cut_vac_step_40_le (a S : Nat) :
    40 * (a + 1) ^ 2 * S + 35 * S ≤ 40 * (a + 2) ^ 2 * S := by
  have h1 : (a + 1) ^ 2 + 1 ≤ (a + 2) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; nlinarith
  have h2 := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 40 h1)
  rw [Nat.mul_add, Nat.add_mul] at h2
  omega

/-- Cubic DAG size bound for `fullG_existPrefixExt_lift`. -/
theorem fullG_existPrefixExt_lift_size : (P' P : Prefix) → (φ : QForm) → (hφ : lcQ 0 φ = true) →
    (hext : isExistPrefixExt P P' = true) → (hnd : (prefixVars P').Nodup) →
    (hvac : ∀ z ∈ prefixVars P', z ∉ prefixVars P → usesVarQ z φ = false) →
    gDagSize (fullG_existPrefixExt_lift P' P φ hφ hext hnd hvac) ≤
      40 * (P'.length + 1) ^ 2 * (qSize φ + P'.length + 2)
  | [], [], φ, hφ, _, _, _ => by
      dsimp only [fullG_existPrefixExt_lift]
      rw [fullGCastL_size, fullGCastR_size, fullGAx_size]
      simp [seqSize, qListSize]; omega
  | [], _ :: _, _, _, hext, _, _ => False.elim (by cases hext)
  | (.univ, _) :: _, [], _, _, hext, _, _ => False.elim (by cases hext)
  | (.exist, z) :: rest', [], φ, hφ, hext, hnd, hvac => by
      set S := qSize φ + ((Quant.exist, z) :: rest').length + 2
      have ih := fullG_existPrefixExt_lift_size rest' [] φ hφ hext (List.nodup_cons.mp hnd).2
        fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
      have ih' := Nat.le_trans ih (Nat.mul_le_mul_left _ (by
        dsimp only [S]; simp only [List.length_cons]; omega : qSize φ + rest'.length + 2 ≤ S))
      dsimp only [fullG_existPrefixExt_lift]
      refine Nat.le_trans (fullGCutUnary_size _ _ _) ?_
      have h15 := fullG_lemma15_vacant_quant_size [] z (wrapPrefix rest' φ)
        (lcQ_wrapPrefix rest' hφ)
        (by rw [usesVarQ_wrapPrefix]; simp [(List.nodup_cons.mp hnd).1,
          hvac z List.mem_cons_self List.not_mem_nil]) .plain .ex
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add ih' h15) Nat.le.refl) ?_
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, qSize_wrapPrefix, List.length_cons]
      refine Nat.le_trans (by dsimp only [S]; simp only [List.length_cons]; omega :
        _ ≤ 40 * (rest'.length + 1) ^ 2 * S + 35 * S) ?_
      simpa only [List.length_cons] using cut_vac_step_40_le rest'.length S
  | q :: rest', p :: P, φ, hφ, hext, hnd, hvac => by
      set S := qSize φ + (q :: rest').length + 2
      have hsub : (p :: P).Sublist (q :: rest') := isExistPrefixExt_sublist hext
      have hPlen : P.length ≤ rest'.length := by
        have := hsub.length_le; simp only [List.length_cons] at this; omega
      unfold fullG_existPrefixExt_lift
      by_cases hpq : p = q
      · subst hpq
        have hext' : isExistPrefixExt P rest' = true := by simpa [isExistPrefixExt] using hext
        have ih := fullG_existPrefixExt_lift_size rest' P φ hφ hext' (List.nodup_cons.mp hnd).2
          (ext_lift_vac_cons_match hnd hvac)
        have ih' := Nat.le_trans ih (Nat.mul_le_mul_left _ (by
          dsimp only [S]; simp only [List.length_cons]; omega : qSize φ + rest'.length + 2 ≤ S))
        simp only [↓reduceDIte]
        refine Nat.le_trans (fullG_lemma12_prefix_mono_size [p] _) ?_
        refine Nat.le_trans (Nat.add_le_add ih' Nat.le.refl) ?_
        simp only [qSize_wrapPrefix, List.length_cons, List.length_nil, Nat.zero_add]
        have hstep : 2 * 1 * (qSize φ + P.length + (qSize φ + rest'.length) + 2 * 1 + 1) ≤
            35 * S := by
          dsimp only [S]; simp only [List.length_cons]; omega
        exact Nat.le_trans (Nat.add_le_add_left hstep _) (cut_vac_step_40_le rest'.length S)
      · rcases q with ⟨qk, u⟩
        cases qk with
        | univ => exact False.elim (isExistPrefixExt_step_univ_false hpq hext)
        | exist =>
            have hext' : isExistPrefixExt (p :: P) rest' = true := by
              have hbeq : (p == (.exist, u)) = false := beq_false_of_ne hpq
              simpa [isExistPrefixExt, hbeq] using hext
            have ih := fullG_existPrefixExt_lift_size rest' (p :: P) φ hφ hext'
              (List.nodup_cons.mp hnd).2
              fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
            have ih' := Nat.le_trans ih (Nat.mul_le_mul_left _ (by
              dsimp only [S]; simp only [List.length_cons]; omega : qSize φ + rest'.length + 2 ≤ S))
            simp only [hpq, ↓reduceDIte]
            refine Nat.le_trans (fullGCutUnary_size _ _ _) ?_
            have h15 := fullG_lemma15_vacant_quant_size [] u (wrapPrefix rest' φ)
              (lcQ_wrapPrefix rest' hφ) (ext_lift_vac_cons_ins hext' hnd hvac) .plain .ex
            refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add ih' h15) Nat.le.refl) ?_
            simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, qSize_wrapPrefix, List.length_cons]
            exact Nat.le_trans (by dsimp only [S]; simp only [List.length_cons]; omega :
              _ ≤ 40 * (rest'.length + 1) ^ 2 * S + 35 * S) (cut_vac_step_40_le rest'.length S)

/-- **Dual Existential Prefix Extension (`drop` for True-QBF Mode):**
whenever `isExistPrefixExt P P' = true`, `(prefixVars P').Nodup`, and every inserted existential
variable avoids free variables of `φ`, derives `[wrapPrefix P' φ] ⊢ [wrapPrefix P φ]`. -/
def fullG_existPrefixExt_drop : (P' P : Prefix) → (φ : QForm) → lcQ 0 φ = true →
    isExistPrefixExt P P' = true → (prefixVars P').Nodup →
    (∀ z ∈ prefixVars P', z ∉ prefixVars P → usesVarQ z φ = false) →
    FullGProof [wrapPrefix P' φ] [wrapPrefix P φ]
  | [], [], φ, hφ, _, _, _ =>
      fullGCastL (show [φ] = [wrapPrefix [] φ] from rfl)
        (fullGCastR (show [φ] = [wrapPrefix [] φ] from rfl) (fullGAx φ hφ))
  | [], _ :: _, _, _, hext, _, _ => False.elim (by cases hext)
  | (.univ, _) :: _, [], _, _, hext, _, _ => False.elim (by cases hext)
  | (.exist, z) :: rest', [], φ, hφ, hext, hnd, hvac =>
      have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
      have hznin : z ∉ prefixVars rest' := (List.nodup_cons.mp hnd).1
      have hzφ : usesVarQ z φ = false := hvac z List.mem_cons_self List.not_mem_nil
      have hzW : usesVarQ z (wrapPrefix rest' φ) = false := by
        rw [usesVarQ_wrapPrefix]; simp [hznin, hzφ]
      have ih := fullG_existPrefixExt_drop rest' [] φ hφ hext hnd'
        fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
      fullGCutUnary (lcQ_wrapPrefix rest' hφ)
        (fullG_lemma15_vacant_quant [] z (wrapPrefix rest' φ) (lcQ_wrapPrefix rest' hφ) hzW .ex .plain)
        ih
  | q :: rest', p :: P, φ, hφ, hext, hnd, hvac =>
      if hpq : p = q then
        let _ := hpq
        have hext' : isExistPrefixExt P rest' = true := by
          subst hpq; simpa [isExistPrefixExt] using hext
        have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
        have hvac' : ∀ z ∈ prefixVars rest', z ∉ prefixVars P → usesVarQ z φ = false := by
          subst hpq; exact ext_lift_vac_cons_match hnd hvac
        have ih := fullG_existPrefixExt_drop rest' P φ hφ hext' hnd' hvac'
        hpq ▸ fullG_lemma12_prefix_mono [p] ih
      else
        match q with
        | (.univ, u) => False.elim (isExistPrefixExt_step_univ_false hpq hext)
        | (.exist, z) =>
            have hext' : isExistPrefixExt (p :: P) rest' = true := by
              have hbeq : (p == (.exist, z)) = false := beq_false_of_ne hpq
              simpa [isExistPrefixExt, hbeq] using hext
            have hnd' : (prefixVars rest').Nodup := (List.nodup_cons.mp hnd).2
            have hzW := ext_lift_vac_cons_ins hext' hnd hvac
            have ih := fullG_existPrefixExt_drop rest' (p :: P) φ hφ hext' hnd'
              fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
            fullGCutUnary (lcQ_wrapPrefix rest' hφ)
              (fullG_lemma15_vacant_quant [] z (wrapPrefix rest' φ)
                (lcQ_wrapPrefix rest' hφ) hzW .ex .plain)
              ih

/-- Cubic DAG size bound for `fullG_existPrefixExt_drop`. -/
theorem fullG_existPrefixExt_drop_size : (P' P : Prefix) → (φ : QForm) → (hφ : lcQ 0 φ = true) →
    (hext : isExistPrefixExt P P' = true) → (hnd : (prefixVars P').Nodup) →
    (hvac : ∀ z ∈ prefixVars P', z ∉ prefixVars P → usesVarQ z φ = false) →
    gDagSize (fullG_existPrefixExt_drop P' P φ hφ hext hnd hvac) ≤
      40 * (P'.length + 1) ^ 2 * (qSize φ + P'.length + 2)
  | [], [], φ, hφ, _, _, _ => by
      dsimp only [fullG_existPrefixExt_drop]
      rw [fullGCastL_size, fullGCastR_size, fullGAx_size]
      simp [seqSize, qListSize]; omega
  | [], _ :: _, _, _, hext, _, _ => False.elim (by cases hext)
  | (.univ, _) :: _, [], _, _, hext, _, _ => False.elim (by cases hext)
  | (.exist, z) :: rest', [], φ, hφ, hext, hnd, hvac => by
      set S := qSize φ + ((Quant.exist, z) :: rest').length + 2
      have ih := fullG_existPrefixExt_drop_size rest' [] φ hφ hext (List.nodup_cons.mp hnd).2
        fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
      have ih' := Nat.le_trans ih (Nat.mul_le_mul_left _ (by
        dsimp only [S]; simp only [List.length_cons]; omega : qSize φ + rest'.length + 2 ≤ S))
      dsimp only [fullG_existPrefixExt_drop]
      refine Nat.le_trans (fullGCutUnary_size _ _ _) ?_
      have h15 := fullG_lemma15_vacant_quant_size [] z (wrapPrefix rest' φ)
        (lcQ_wrapPrefix rest' hφ)
        (by rw [usesVarQ_wrapPrefix]; simp [(List.nodup_cons.mp hnd).1,
          hvac z List.mem_cons_self List.not_mem_nil]) .ex .plain
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add h15 ih') Nat.le.refl) ?_
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, qSize_wrapPrefix, List.length_cons]
      refine Nat.le_trans (by dsimp only [S]; simp only [List.length_cons]; omega :
        _ ≤ 40 * (rest'.length + 1) ^ 2 * S + 35 * S) ?_
      simpa only [List.length_cons] using cut_vac_step_40_le rest'.length S
  | q :: rest', p :: P, φ, hφ, hext, hnd, hvac => by
      set S := qSize φ + (q :: rest').length + 2
      have hsub : (p :: P).Sublist (q :: rest') := isExistPrefixExt_sublist hext
      have hPlen : P.length ≤ rest'.length := by
        have := hsub.length_le; simp only [List.length_cons] at this; omega
      unfold fullG_existPrefixExt_drop
      by_cases hpq : p = q
      · subst hpq
        have hext' : isExistPrefixExt P rest' = true := by simpa [isExistPrefixExt] using hext
        have ih := fullG_existPrefixExt_drop_size rest' P φ hφ hext' (List.nodup_cons.mp hnd).2
          (ext_lift_vac_cons_match hnd hvac)
        have ih' := Nat.le_trans ih (Nat.mul_le_mul_left _ (by
          dsimp only [S]; simp only [List.length_cons]; omega : qSize φ + rest'.length + 2 ≤ S))
        simp only [↓reduceDIte]
        refine Nat.le_trans (fullG_lemma12_prefix_mono_size [p] _) ?_
        refine Nat.le_trans (Nat.add_le_add ih' Nat.le.refl) ?_
        simp only [qSize_wrapPrefix, List.length_cons, List.length_nil, Nat.zero_add]
        have hstep : 2 * 1 * (qSize φ + rest'.length + (qSize φ + P.length) + 2 * 1 + 1) ≤
            35 * S := by
          dsimp only [S]; simp only [List.length_cons]; omega
        exact Nat.le_trans (Nat.add_le_add_left hstep _) (cut_vac_step_40_le rest'.length S)
      · rcases q with ⟨qk, u⟩
        cases qk with
        | univ => exact False.elim (isExistPrefixExt_step_univ_false hpq hext)
        | exist =>
            have hext' : isExistPrefixExt (p :: P) rest' = true := by
              have hbeq : (p == (.exist, u)) = false := beq_false_of_ne hpq
              simpa [isExistPrefixExt, hbeq] using hext
            have ih := fullG_existPrefixExt_drop_size rest' (p :: P) φ hφ hext'
              (List.nodup_cons.mp hnd).2
              fun w hw hnot => hvac w (List.mem_cons_of_mem _ hw) hnot
            have ih' := Nat.le_trans ih (Nat.mul_le_mul_left _ (by
              dsimp only [S]; simp only [List.length_cons]; omega : qSize φ + rest'.length + 2 ≤ S))
            simp only [hpq, ↓reduceDIte]
            refine Nat.le_trans (fullGCutUnary_size _ _ _) ?_
            have h15 := fullG_lemma15_vacant_quant_size [] u (wrapPrefix rest' φ)
              (lcQ_wrapPrefix rest' hφ) (ext_lift_vac_cons_ins hext' hnd hvac) .ex .plain
            refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add h15 ih') Nat.le.refl) ?_
            simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, qSize_wrapPrefix, List.length_cons]
            exact Nat.le_trans (by dsimp only [S]; simp only [List.length_cons]; omega :
              _ ≤ 40 * (rest'.length + 1) ^ 2 * S + 35 * S) (cut_vac_step_40_le rest'.length S)

/-! ## Section 3: Strict `EUR` vs `UR` / `QRATU` Witness & Full `QRAT` Symbol Size -/

/-- Quantifier prefix `∀ u ∃ e₁ e₂ e₃ e₄` of the 5-variable `EUR` separation instance. -/
def eurSepPrefix : Prefix :=
  [(.univ, 0), (.exist, 1), (.exist, 2), (.exist, 3), (.exist, 4)]

/-- Matrix `(u ∨ e₁) ∧ (¬u ∨ e₄) ∧ (¬e₁ ∨ e₂) ∧ (¬e₂ ∨ e₃) ∧ (¬e₃)` separating `EUR` from `UR`
and `QRATU` on the step `(C₀ = [u, e₁], l = u)`. -/
def eurSepMatrix : List QClause :=
  [[⟨0, true⟩, ⟨1, true⟩],
   [⟨0, false⟩, ⟨4, true⟩],
   [⟨1, false⟩, ⟨2, true⟩],
   [⟨2, false⟩, ⟨3, true⟩],
   [⟨3, false⟩]]

/-- Closed 5-variable false `PCNF` separating `EUR` from `UR` and `QRATU`. -/
def eurSepPCNF : PCNF where
  qprefix := eurSepPrefix
  matrix := eurSepMatrix
  wf_prefix := by decide
  wf_matrix := by decide

/-- Target clause `C₀ = [u, e₁]` reduced by `EUR` on `u`. -/
def eurSepTargetClause : QClause := [⟨0, true⟩, ⟨1, true⟩]

/-- Target universal literal `u = ⟨0, true⟩`. -/
def eurSepTargetLit : QLit := ⟨0, true⟩

/-- The 5-variable separation QBF is genuinely false (`evalPCNF eurSepPCNF = false`). -/
theorem eurSep_false : evalPCNF eurSepPCNF = false := by
  decide

/-- **`EUR` succeeds on `(C₀, u)`:** `eurCheck eurSepPrefix eurSepMatrix C₀ u = true`. -/
theorem eurSep_eurCheck :
    eurCheck eurSepPrefix eurSepMatrix eurSepTargetClause eurSepTargetLit = true := by
  decide

/-- **Standard `UR` is completely disabled:** every universal literal in every clause of
`eurSepMatrix` fails `univRedOk eurSepPrefix`. -/
theorem eurSep_no_univRed :
    ∀ C ∈ eurSepMatrix, ∀ l ∈ C, quantOf eurSepPrefix l.var = some .univ →
      univRedOk eurSepPrefix C l = false := by
  decide

/-- **`QRATU` fails for ALL hint tables `H` on `(C₀, u)`:** assignment `u ↦ T, e₄ ↦ T,
e₁,e₂,e₃ ↦ F` satisfies `eurSepMatrix` while falsifying `reduceLit C₀ u = [e₁]` and the outer
part `O_{[¬u, e₄]} = []`. -/
theorem eurSep_not_qratu (H : List (QClause × List QClause)) :
    hasQRAT eurSepPrefix eurSepMatrix
      (reduceLit eurSepTargetClause eurSepTargetLit) eurSepTargetLit H = false := by
  cases hq : hasQRAT eurSepPrefix eurSepMatrix
      (reduceLit eurSepTargetClause eurSepTargetLit) eurSepTargetLit H with
  | false => rfl
  | true =>
      let a : QAssign := fun v => (v == 0) || (v == 4)
      have haM : evalMatrix eurSepMatrix a = true := by decide
      have hD : [⟨0, false⟩, ⟨4, true⟩] ∈ eurSepMatrix := by decide
      have hlD : qlitNeg eurSepTargetLit ∈ [⟨0, false⟩, ⟨4, true⟩] := by decide
      rcases hasQRAT_sound hq haM hD hlD with hC | hO
      · have hf : QClause.eval (reduceLit eurSepTargetClause eurSepTargetLit) a = false := by
          decide
        rw [hf] at hC; cases hC
      · have hf : QClause.eval (outerPart eurSepPrefix eurSepTargetLit.var [⟨0, false⟩, ⟨4, true⟩]) a =
            false := by decide
        rw [hf] at hO; cases hO

/-- Explicit 4-step `FullQRATRefutation` refuting `eurSepPCNF` (starting with `.eur`, then 3 `ATA`
propagations). -/
def eurSep_fullQRAT_refutation : FullQRATRefutation eurSepPCNF where
  extPrefix := eurSepPrefix
  prefix_nodup := by decide
  prefix_ext := by decide
  steps :=
    [.eur eurSepTargetClause eurSepTargetLit,
     .atAdd [⟨2, true⟩] [[⟨1, true⟩], [⟨1, false⟩, ⟨2, true⟩]],
     .atAdd [⟨3, true⟩] [[⟨2, true⟩], [⟨2, false⟩, ⟨3, true⟩]],
     .atAdd [] [[⟨3, true⟩], [⟨3, false⟩]]]
  refutes := by decide

/-- Syntactic symbol size of one `FullQRATStep`. -/
def fullQRATStepSymSize : FullQRATStep → Nat
  | .atAdd C hs => 4 * C.length + hs.foldr (fun c a => c.length + 1 + a) 0 + 4
  | .atElim C hs => 4 * C.length + hs.foldr (fun c a => c.length + 1 + a) 0 + 4
  | .qratAdd C _ H => 4 * C.length + totalHints H + 4
  | .qratElim C _ H => 4 * C.length + totalHints H + 4
  | .qratUniv C _ H => 4 * C.length + totalHints H + 4
  | .univRed C _ => 4 * C.length + 4
  | .eur C _ => 4 * C.length + 4
  | .delete C => 4 * C.length + 4
  | .clauseAdd C => 4 * C.length + 4

/-- Total syntactic symbol size of a `FullQRATRefutation Φ`. -/
def fullQRATRefuteSymSize {Φ : PCNF} (π : FullQRATRefutation Φ) : Nat :=
  qSize (matrixToQForm Φ.matrix) + Φ.qprefix.length + π.extPrefix.length +
    (π.steps.map fullQRATStepSymSize).sum + 4

/-- Total syntactic symbol size of a `FullQRATTrueProof Φ`. -/
def fullQRATTrueSymSize {Φ : PCNF} (π : FullQRATTrueProof Φ) : Nat :=
  qSize (matrixToQForm Φ.matrix) + Φ.qprefix.length + π.extPrefix.length +
    (π.steps.map fullQRATStepSymSize).sum + 4

private theorem length_le_hintListSum (hs : List QClause) :
    hs.length ≤ hs.foldr (fun c a => c.length + 1 + a) 0 := by
  induction hs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih => simp only [List.length_cons, List.foldr_cons]; omega

private theorem length_le_stepSymSum (ss : List FullQRATStep) :
    ss.length ≤ (ss.map fullQRATStepSymSize).sum := by
  induction ss with
  | nil => exact Nat.le_refl 0
  | cons s rest ih =>
      have hs : 4 ≤ fullQRATStepSymSize s := by cases s <;> simp [fullQRATStepSymSize]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem qSize_matrix_append_qclause_full (M : List QClause) (C : QClause) :
    qSize (matrixToQForm (M ++ [C])) ≤ qSize (matrixToQForm M) + 3 * C.length + 2 := by
  have h1 : qSize (matrixToQForm (M ++ [C])) ≤
      qSize (matrixToQForm M) + qSize (qclauseToQForm C) + 1 := by
    simp [matrixToQForm, qSize_qConj, qListSize_append, qListSize]; omega
  have h2 := qSize_qclauseToQForm_le C
  omega

private theorem qSize_matrix_erase_append_reduce_full (F : List QClause) (C : QClause) (l : QLit) :
    qSize (matrixToQForm (F.erase C ++ [reduceLit C l])) ≤
      qSize (matrixToQForm F) + 3 * C.length + 2 := by
  have h1 := qSize_matrix_append_qclause_full (F.erase C) (reduceLit C l)
  have h2 := qSize_matrix_erase_le F C
  have h3 : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
  omega

/-! ## Section 4: `Theorem 5` — Full `QRAT` (`+ EUR` and True-QBF Mode) `≤_p FullGProof` -/

private theorem applyRefute_atAdd {P : Prefix} {F F' : List QClause} {C : QClause}
    {hs : List QClause} (h : (FullQRATStep.atAdd C hs).applyRefute P F = some F') :
    atCheck F C hs = true ∧ F' = F ++ [C] := by
  dsimp only [FullQRATStep.applyRefute] at h
  cases hc : atCheck F C hs <;> simp [hc] at h
  exact ⟨rfl, h.symm⟩

private theorem applyRefute_qratAdd {P : Prefix} {F F' : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)}
    (h : (FullQRATStep.qratAdd C l H).applyRefute P F = some F') :
    (quantOf P l.var = some .exist ∧ l ∈ C ∧ hasQRAT P F C l H = true) ∧ F' = F ++ [C] := by
  dsimp only [FullQRATStep.applyRefute] at h
  cases hc : (quantOf P l.var == some .exist) && decide (l ∈ C) && hasQRAT P F C l H <;>
    simp [hc] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact ⟨⟨hc.1.1, hc.1.2, hc.2⟩, h.symm⟩

private theorem applyRefute_qratUniv {P : Prefix} {F F' : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)}
    (h : (FullQRATStep.qratUniv C l H).applyRefute P F = some F') :
    (C ∈ F ∧ quantOf P l.var = some .univ ∧ qlitNeg l ∉ C ∧
      hasQRAT P F (reduceLit C l) l H = true) ∧ F' = F ++ [reduceLit C l] := by
  dsimp only [FullQRATStep.applyRefute] at h
  cases hc : decide (C ∈ F) && (quantOf P l.var == some .univ) &&
      !decide (qlitNeg l ∈ C) && hasQRAT P F (reduceLit C l) l H <;> simp [hc] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hc
  exact ⟨⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩, h.symm⟩

private theorem applyRefute_univRed {P : Prefix} {F F' : List QClause} {C : QClause} {l : QLit}
    (h : (FullQRATStep.univRed C l).applyRefute P F = some F') :
    (C ∈ F ∧ quantOf P l.var = some .univ ∧ qlitNeg l ∉ C ∧ univRedOk P C l = true) ∧
      F' = F ++ [reduceLit C l] := by
  dsimp only [FullQRATStep.applyRefute] at h
  cases hc : decide (C ∈ F) && (quantOf P l.var == some .univ) &&
      !decide (qlitNeg l ∈ C) && univRedOk P C l <;> simp [hc] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hc
  exact ⟨⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩, h.symm⟩

private theorem applyRefute_eur {P : Prefix} {F F' : List QClause} {C : QClause} {l : QLit}
    (h : (FullQRATStep.eur C l).applyRefute P F = some F') :
    eurCheck P F C l = true ∧ F' = F.erase C ++ [reduceLit C l] := by
  dsimp only [FullQRATStep.applyRefute] at h
  cases hc : eurCheck P F C l <;> simp [hc] at h
  exact ⟨rfl, h.symm⟩

private theorem applyRefute_atElim {P : Prefix} {F F' : List QClause} {C : QClause}
    {hs : List QClause} (h : (FullQRATStep.atElim C hs).applyRefute P F = some F') :
    F' = F.erase C := by
  dsimp only [FullQRATStep.applyRefute] at h
  cases hc : decide (C ∈ F) && atCheck (F.erase C) C hs <;> simp [hc] at h
  exact h.symm

private theorem applyRefute_qratElim {P : Prefix} {F F' : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)}
    (h : (FullQRATStep.qratElim C l H).applyRefute P F = some F') :
    F' = F.erase C := by
  dsimp only [FullQRATStep.applyRefute] at h
  cases hc : decide (C ∈ F) && (quantOf P l.var == some .exist) && decide (l ∈ C) &&
      hasQRAT P (F.erase C) C l H <;> simp [hc] at h
  exact h.symm

private def castStepR {P : Prefix} {F F' G' : List QClause} (heq : G' = F')
    (d : FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm G')]) :
    FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm F')] :=
  fullGCastR (congrArg (fun x => [wrapPrefix P (matrixToQForm x)]) heq) d

private theorem castStepR_size {P : Prefix} {F F' G' : List QClause} (heq : G' = F')
    (d : FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm G')]) :
    gDagSize (castStepR heq d) = gDagSize d :=
  fullGCastR_size _ d

private def fullQRATStepRefuteProof (P : Prefix) (hnd : (prefixVars P).Nodup)
    (F F' : List QClause) (s : FullQRATStep) (happ : s.applyRefute P F = some F') :
    FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm F')] :=
  match s with
  | .atAdd C hs =>
      let hr := applyRefute_atAdd happ
      castStepR hr.2.symm (fullG_theorem1_ata P F C hs hr.1)
  | .qratAdd C l H =>
      let hr := applyRefute_qratAdd happ
      castStepR hr.2.symm (fullG_theorem1_qrata P hnd F C l H hr.1.1 hr.1.2.1 hr.1.2.2)
  | .qratUniv C l H =>
      let hr := applyRefute_qratUniv happ
      castStepR hr.2.symm
        (fullG_theorem2_qratu P hnd F C l H hr.1.2.1 hr.1.1 hr.1.2.2.1 hr.1.2.2.2)
  | .univRed C l =>
      let hr := applyRefute_univRed happ
      castStepR hr.2.symm
        (fullG_theorem2_univRed P hnd F C l hr.1.2.1 hr.1.1 hr.1.2.2.1 hr.1.2.2.2)
  | .eur C l =>
      let hr := applyRefute_eur happ
      castStepR hr.2.symm (fullG_theorem4_eur P hnd F C l hr.1)
  | .delete C =>
      castStepR (Option.some.inj happ)
        (fullG_theorem1_delete P F (F.erase C) fun _ h => mem_of_mem_erase h)
  | .atElim C _ =>
      castStepR (applyRefute_atElim happ).symm
        (fullG_theorem1_delete P F (F.erase C) fun _ h => mem_of_mem_erase h)
  | .qratElim C _ _ =>
      castStepR (applyRefute_qratElim happ).symm
        (fullG_theorem1_delete P F (F.erase C) fun _ h => mem_of_mem_erase h)
  | .clauseAdd _ => False.elim (by cases happ)

private theorem fullQRATStepRefute_qSize_le (P : Prefix) (F F' : List QClause) (s : FullQRATStep)
    (happ : s.applyRefute P F = some F') :
    qSize (matrixToQForm F') ≤ qSize (matrixToQForm F) + fullQRATStepSymSize s := by
  cases s with
  | atAdd C hs =>
      rcases applyRefute_atAdd happ with ⟨_, rfl⟩
      have := qSize_matrix_append_qclause_full F C
      simp only [fullQRATStepSymSize]; omega
  | qratAdd C l H =>
      rcases applyRefute_qratAdd happ with ⟨_, rfl⟩
      have := qSize_matrix_append_qclause_full F C
      simp only [fullQRATStepSymSize]; omega
  | qratUniv C l H =>
      rcases applyRefute_qratUniv happ with ⟨_, rfl⟩
      have := qSize_matrix_append_qclause_full F (reduceLit C l)
      have h2 : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
      simp only [fullQRATStepSymSize]; omega
  | univRed C l =>
      rcases applyRefute_univRed happ with ⟨_, rfl⟩
      have := qSize_matrix_append_qclause_full F (reduceLit C l)
      have h2 : (reduceLit C l).length ≤ C.length := List.length_filter_le _ C
      simp only [fullQRATStepSymSize]; omega
  | eur C l =>
      rcases applyRefute_eur happ with ⟨_, rfl⟩
      have := qSize_matrix_erase_append_reduce_full F C l
      simp only [fullQRATStepSymSize]; omega
  | delete C =>
      injection happ with h'; subst h'
      have := qSize_matrix_erase_le F C; omega
  | atElim C hs =>
      rw [applyRefute_atElim happ]
      have := qSize_matrix_erase_le F C; omega
  | qratElim C l H =>
      rw [applyRefute_qratElim happ]
      have := qSize_matrix_erase_le F C; omega
  | clauseAdd _ => cases happ

private theorem fullQRATStepRefuteProof_size (P : Prefix) (hnd : (prefixVars P).Nodup)
    (F F' : List QClause) (s : FullQRATStep) (happ : s.applyRefute P F = some F')
    (S : Nat) (hS : qSize (matrixToQForm F) + fullQRATStepSymSize s + P.length + 2 ≤ S) :
    gDagSize (fullQRATStepRefuteProof P hnd F F' s happ) ≤ 2 * 10 ^ 6 * S ^ 6 := by
  have hS3 : 3 ≤ S := by have := qSize_pos (matrixToQForm F); omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 3) hS3
  have hS3_6 : S ^ 3 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide : 3 ≤ 6)
  have hS5_6 : S ^ 5 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide : 5 ≤ 6)
  cases s with
  | atAdd C hs =>
      dsimp only [fullQRATStepRefuteProof]; rw [castStepR_size]
      have h1 := fullG_theorem1_ata_size P F C hs (applyRefute_atAdd happ).1
      have hl := length_le_hintListSum hs
      have hq : qSize (matrixToQForm F) + C.length + hs.length + P.length + 2 ≤ S := by
        simp only [fullQRATStepSymSize] at hS; omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left (10 ^ 5) (Nat.pow_le_pow_left hq 5))
      exact Nat.le_trans hm (Nat.le_trans (Nat.mul_le_mul_left (10 ^ 5) hS5_6)
        (Nat.mul_le_mul_right (S ^ 6) (by decide)))
  | qratAdd C l H =>
      dsimp only [fullQRATStepRefuteProof]; rw [castStepR_size]
      have h1 := fullG_theorem1_qrata_size P hnd F C l H
        (applyRefute_qratAdd happ).1.1 (applyRefute_qratAdd happ).1.2.1
        (applyRefute_qratAdd happ).1.2.2
      have hq : qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2 ≤ S := by
        simp only [fullQRATStepSymSize] at hS; omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left (10 ^ 6) (Nat.pow_le_pow_left hq 6))
      exact Nat.le_trans hm (Nat.mul_le_mul_right (S ^ 6) (by decide))
  | qratUniv C l H =>
      dsimp only [fullQRATStepRefuteProof]; rw [castStepR_size]
      have h1 := fullG_theorem2_qratu_size P hnd F C l H
        (applyRefute_qratUniv happ).1.2.1 (applyRefute_qratUniv happ).1.1
        (applyRefute_qratUniv happ).1.2.2.1 (applyRefute_qratUniv happ).1.2.2.2
      have hq : qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2 ≤ S := by
        simp only [fullQRATStepSymSize] at hS; omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left (2 * 10 ^ 5) (Nat.pow_le_pow_left hq 5))
      exact Nat.le_trans hm (Nat.le_trans (Nat.mul_le_mul_left (2 * 10 ^ 5) hS5_6)
        (Nat.mul_le_mul_right (S ^ 6) (by decide)))
  | univRed C l =>
      dsimp only [fullQRATStepRefuteProof]; rw [castStepR_size]
      have h1 := fullG_theorem2_univRed_size P hnd F C l
        (applyRefute_univRed happ).1.2.1 (applyRefute_univRed happ).1.1
        (applyRefute_univRed happ).1.2.2.1 (applyRefute_univRed happ).1.2.2.2
      have hq : qSize (matrixToQForm F) + C.length + P.length + 2 ≤ S := by
        simp only [fullQRATStepSymSize] at hS; omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left (10 ^ 4) (Nat.pow_le_pow_left hq 3))
      exact Nat.le_trans hm (Nat.le_trans (Nat.mul_le_mul_left (10 ^ 4) hS3_6)
        (Nat.mul_le_mul_right (S ^ 6) (by decide)))
  | eur C l =>
      dsimp only [fullQRATStepRefuteProof]; rw [castStepR_size]
      have h1 := fullG_theorem4_eur_size P hnd F C l (applyRefute_eur happ).1
      have hq : qSize (matrixToQForm F) + P.length + 2 ≤ S := by omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left (10 ^ 6) (Nat.pow_le_pow_left hq 5))
      exact Nat.le_trans hm (Nat.le_trans (Nat.mul_le_mul_left (10 ^ 6) hS5_6)
        (Nat.mul_le_mul_right (S ^ 6) (by decide)))
  | delete C | atElim C _ | qratElim C _ _ =>
      dsimp only [fullQRATStepRefuteProof]; rw [castStepR_size]
      have h1 := fullG_theorem1_delete_size P F (F.erase C) fun _ h => mem_of_mem_erase h
      have her := qSize_matrix_erase_le F C
      have hq : qSize (matrixToQForm F) + qSize (matrixToQForm (F.erase C)) + P.length + 2 ≤ 2 * S := by
        omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hq 3))
      rw [Nat.mul_pow, show (2 : Nat) ^ 3 = 8 from rfl, ← Nat.mul_assoc] at hm
      exact Nat.le_trans hm (Nat.le_trans (Nat.mul_le_mul_left 800 hS3_6)
        (Nat.mul_le_mul_right (S ^ 6) (by decide)))
  | clauseAdd _ => cases happ

private def runFullQRATRefuteProof (P : Prefix) (hnd : (prefixVars P).Nodup) :
    (ss : List FullQRATStep) → (F F' : List QClause) →
    runFullQRATRefute P F ss = some F' →
    FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm F')]
  | [], F, F', h =>
      let heq : F = F' := Option.some.inj h
      castStepR heq (fullGAx (wrapPrefix P (matrixToQForm F)) (lcQ_wrapPrefix P (lcQ_matrixToQForm F)))
  | s :: rest, F, F'', h =>
      match happ : s.applyRefute P F with
      | none => False.elim (by simp [runFullQRATRefute, happ] at h)
      | some F' =>
          have hrest : runFullQRATRefute P F' rest = some F'' := by
            simpa only [runFullQRATRefute, happ] using h
          fullGCutUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm F'))
            (fullQRATStepRefuteProof P hnd F F' s happ)
            (runFullQRATRefuteProof P hnd rest F' F'' hrest)

private theorem runFullQRATRefute_cons_elim {P : Prefix} {s : FullQRATStep}
    {rest : List FullQRATStep} {F F'' : List QClause}
    (h : runFullQRATRefute P F (s :: rest) = some F'') :
    ∃ F', s.applyRefute P F = some F' ∧ runFullQRATRefute P F' rest = some F'' := by
  dsimp only [runFullQRATRefute] at h
  cases happ : s.applyRefute P F with
  | none => rw [happ] at h; cases h
  | some F' => rw [happ] at h; exact ⟨F', rfl, h⟩

private theorem runFullQRATRefuteProof_cons_eq {P : Prefix} {hnd : (prefixVars P).Nodup}
    {s : FullQRATStep} {rest : List FullQRATStep} {F F' F'' : List QClause}
    (happ : s.applyRefute P F = some F') (hrest : runFullQRATRefute P F' rest = some F'')
    (h : runFullQRATRefute P F (s :: rest) = some F'') :
    runFullQRATRefuteProof P hnd (s :: rest) F F'' h =
      fullGCutUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm F'))
        (fullQRATStepRefuteProof P hnd F F' s happ)
        (runFullQRATRefuteProof P hnd rest F' F'' hrest) := by
  dsimp only [runFullQRATRefuteProof]
  split
  · next hnone => rw [hnone] at happ; cases happ
  · next F₁ h₁ =>
      have heq : F₁ = F' := Option.some.inj (h₁.symm.trans happ)
      subst heq; rfl

private theorem runFullQRATRefute_qSize_le (P : Prefix) :
    (ss : List FullQRATStep) → (F F' : List QClause) →
    runFullQRATRefute P F ss = some F' →
    qSize (matrixToQForm F') ≤ qSize (matrixToQForm F) + (ss.map fullQRATStepSymSize).sum
  | [], F, F', h => by
      have heq : F = F' := Option.some.inj h
      subst heq; simp
  | s :: rest, F, F'', h => by
      obtain ⟨F', happ, hrest⟩ := runFullQRATRefute_cons_elim h
      have h1 := fullQRATStepRefute_qSize_le P F F' s happ
      have h2 := runFullQRATRefute_qSize_le P rest F' F'' hrest
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem runFullQRATRefuteProof_size (P : Prefix) (hnd : (prefixVars P).Nodup) :
    (ss : List FullQRATStep) → (F F'' : List QClause) →
    (h : runFullQRATRefute P F ss = some F'') →
    ∀ S : Nat, qSize (matrixToQForm F) + P.length + (ss.map fullQRATStepSymSize).sum + 4 ≤ S →
    gDagSize (runFullQRATRefuteProof P hnd ss F F'' h) ≤
      (ss.length + 1) * (3 * 10 ^ 6 * S ^ 6)
  | [], F, F'', h, S, hS => by
      have heq : F = F'' := Option.some.inj h
      subst heq
      dsimp only [runFullQRATRefuteProof]
      rw [castStepR_size, fullGAx_size]
      have hS3 : 3 ≤ S := by have := qSize_pos (matrixToQForm F); omega
      have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 3) hS3
      have hS1_6 : S ≤ S ^ 6 := Nat.le_trans
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2))
        (Nat.pow_le_pow_right hS1 (by decide : 2 ≤ 6))
      simp only [seqSize, qListSize, qSize_wrapPrefix, List.length_nil]
      have hlin : 2 * (qSize (matrixToQForm F) + P.length) + 1 ≤ 4 * S ^ 6 :=
        Nat.le_trans (by omega : _ ≤ 4 * S) (Nat.mul_le_mul_left 4 hS1_6)
      omega
  | s :: rest, F, F'', h, S, hS => by
      have hS4 : 4 ≤ S := by have := qSize_pos (matrixToQForm F); omega
      have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 4) hS4
      have hS1_6 : S ≤ S ^ 6 := Nat.le_trans
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2))
        (Nat.pow_le_pow_right hS1 (by decide : 2 ≤ 6))
      obtain ⟨F', happ, hrest⟩ := runFullQRATRefute_cons_elim h
      rw [runFullQRATRefuteProof_cons_eq happ hrest h]
      have hq1 := fullQRATStepRefute_qSize_le P F F' s happ
      have hq2 := runFullQRATRefute_qSize_le P rest F' F'' hrest
      simp only [List.map_cons, List.sum_cons] at hS
      have hS' : qSize (matrixToQForm F') + P.length + (rest.map fullQRATStepSymSize).sum + 4 ≤ S := by
        omega
      have hS_step : qSize (matrixToQForm F) + fullQRATStepSymSize s + P.length + 2 ≤ S := by omega
      have hih := runFullQRATRefuteProof_size P hnd rest F' F'' hrest S hS'
      have hst := fullQRATStepRefuteProof_size P hnd F F' s happ S hS_step
      have hcu := fullGCutUnary_size (lcQ_wrapPrefix P (lcQ_matrixToQForm F'))
        (fullQRATStepRefuteProof P hnd F F' s happ)
        (runFullQRATRefuteProof P hnd rest F' F'' hrest)
      simp only [qSize_wrapPrefix] at hcu
      have hlin : 5 * (qSize (matrixToQForm F) + P.length + (qSize (matrixToQForm F') + P.length) +
          (qSize (matrixToQForm F'') + P.length) + 1) ≤ 30 * S ^ 6 :=
        Nat.le_trans (by omega : _ ≤ 30 * S) (Nat.mul_le_mul_left 30 hS1_6)
      simp only [List.length_cons]
      have hsum := Nat.add_le_add hst (Nat.add_le_add hih hlin)
      rw [show (rest.length + 1 + 1) * (3 * 10 ^ 6 * S ^ 6) =
          (rest.length + 1) * (3 * 10 ^ 6 * S ^ 6) + 3 * 10 ^ 6 * S ^ 6 by
        rw [Nat.add_mul, Nat.one_mul]]
      omega

private theorem pcnf_vac_ext {Φ : PCNF} {P' : Prefix} :
    ∀ z ∈ prefixVars P', z ∉ prefixVars Φ.qprefix → usesVarQ z (matrixToQForm Φ.matrix) = false := by
  intro z _ hnot
  rw [usesVarQ_matrixToQForm]
  refine List.any_eq_false.mpr fun c hc hdec => ?_
  rw [List.any_eq_true] at hdec
  obtain ⟨l, hl, hlv⟩ := hdec
  exact hnot ((of_decide_eq_true hlv) ▸ Φ.wf_matrix c hc l hl)

private theorem exists_of_fullQRATRefutes {P : Prefix} {F : List QClause} {ss : List FullQRATStep}
    (h : fullQRATRefutes P F ss = true) : ∃ F', runFullQRATRefute P F ss = some F' ∧ [] ∈ F' := by
  unfold fullQRATRefutes at h
  split at h
  · rename_i F' hF'; exact ⟨F', hF', of_decide_eq_true h⟩
  · cases h

/-- **Chew–Heule `Theorem 5` (`SAT 2022` §6, Full `QRAT + EUR ≤_p FullGProof` Refutations):**
every `FullQRATRefutation Φ` translates constructively into a `FullGProof [pcnfToQForm Φ] []`. -/
def fullG_theorem5_refute {Φ : PCNF} (π : FullQRATRefutation Φ) :
    FullGProof [pcnfToQForm Φ] [] :=
  let dExt : FullGProof [pcnfToQForm Φ] [wrapPrefix π.extPrefix (matrixToQForm Φ.matrix)] :=
    fullG_existPrefixExt_lift π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
      (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext
  let dBody : FullGProof [wrapPrefix π.extPrefix (matrixToQForm Φ.matrix)] [] :=
    match hrun : runFullQRATRefute π.extPrefix Φ.matrix π.steps with
    | none => False.elim (by have hr := π.refutes; simp [fullQRATRefutes, hrun] at hr)
    | some Ffin =>
        have hnil : [] ∈ Ffin := by
          have hr := π.refutes; simpa [fullQRATRefutes, hrun, decide_eq_true_eq] using hr
        fullGCutUnaryBot (lcQ_wrapPrefix π.extPrefix (lcQ_matrixToQForm Ffin))
          (runFullQRATRefuteProof π.extPrefix π.prefix_nodup π.steps Φ.matrix Ffin hrun)
          (fullG_empty_clause_refute π.extPrefix Ffin hnil)
  fullGCutUnaryBot (lcQ_wrapPrefix π.extPrefix (lcQ_matrixToQForm Φ.matrix)) dExt dBody

private theorem fullG_theorem5_refute_size_eq {Φ : PCNF} (π : FullQRATRefutation Φ)
    {Ffin : List QClause} (hrun : runFullQRATRefute π.extPrefix Φ.matrix π.steps = some Ffin)
    (hnil : [] ∈ Ffin) :
    gDagSize (fullG_theorem5_refute π) =
      gDagSize (fullGCutUnaryBot (lcQ_wrapPrefix π.extPrefix (lcQ_matrixToQForm Φ.matrix))
        (fullG_existPrefixExt_lift π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
          (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext)
        (fullGCutUnaryBot (lcQ_wrapPrefix π.extPrefix (lcQ_matrixToQForm Ffin))
          (runFullQRATRefuteProof π.extPrefix π.prefix_nodup π.steps Φ.matrix Ffin hrun)
          (fullG_empty_clause_refute π.extPrefix Ffin hnil))) := by
  dsimp only [fullG_theorem5_refute, pcnfToQForm]
  congr 2
  split
  · next hnone => rw [hnone] at hrun; cases hrun
  · next F₁ h₁ =>
      have heq : F₁ = Ffin := Option.some.inj (h₁.symm.trans hrun)
      subst heq; rfl

/-- Explicit polynomial `O(S⁷)` DAG size bound for `fullG_theorem5_refute`. -/
theorem fullG_theorem5_refute_size {Φ : PCNF} (π : FullQRATRefutation Φ) :
    gDagSize (fullG_theorem5_refute π) ≤ 10 ^ 7 * (fullQRATRefuteSymSize π) ^ 7 := by
  set S := fullQRATRefuteSymSize π
  have hS5 : 5 ≤ S := by have := qSize_pos (matrixToQForm Φ.matrix); simp [S, fullQRATRefuteSymSize]; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 5) hS5
  have hS1_7 : S ≤ S ^ 7 := Nat.le_trans
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2))
    (Nat.pow_le_pow_right hS1 (by decide : 2 ≤ 7))
  have hS3_7 : S ^ 3 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide : 3 ≤ 7)
  obtain ⟨Ffin, hrun, hnil⟩ := exists_of_fullQRATRefutes π.refutes
  have hqFin := runFullQRATRefute_qSize_le π.extPrefix π.steps Φ.matrix Ffin hrun
  have hF_le : qSize (matrixToQForm Ffin) + π.extPrefix.length + 2 ≤ S := by
    simp only [S, fullQRATRefuteSymSize]; omega
  have hqP : Φ.qprefix.length ≤ π.extPrefix.length := (isExistPrefixExt_sublist π.prefix_ext).length_le
  rw [fullG_theorem5_refute_size_eq π hrun hnil, fullGCutUnaryBot_size, fullGCutUnaryBot_size]
  have hExt : gDagSize (fullG_existPrefixExt_lift π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
      (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext) ≤ 40 * S ^ 7 := by
    have h1 := fullG_existPrefixExt_lift_size π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
      (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext
    have h2 : (π.extPrefix.length + 1) ^ 2 ≤ S ^ 2 :=
      Nat.pow_le_pow_left (by simp [S, fullQRATRefuteSymSize]; omega) 2
    have hm := Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left 40 h2)
      (by simp [S, fullQRATRefuteSymSize]; omega :
        qSize (matrixToQForm Φ.matrix) + π.extPrefix.length + 2 ≤ S))
    rw [show 40 * S ^ 2 * S = 40 * (S ^ 2 * S) from Nat.mul_assoc 40 _ S, ← Nat.pow_succ] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_left 40 hS3_7)
  have hSt : gDagSize (runFullQRATRefuteProof π.extPrefix π.prefix_nodup π.steps Φ.matrix
      Ffin hrun) ≤ 6 * 10 ^ 6 * S ^ 7 := by
    have h1 := runFullQRATRefuteProof_size π.extPrefix π.prefix_nodup π.steps Φ.matrix Ffin
      hrun S (by simp [S, fullQRATRefuteSymSize])
    have hl : π.steps.length + 1 ≤ S := by
      have := length_le_stepSymSum π.steps; simp [S, fullQRATRefuteSymSize]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right _ hl) (by
      rw [Nat.mul_left_comm, show S * S ^ 6 = S ^ 7 from by rw [Nat.mul_comm]; rfl]
      exact Nat.mul_le_mul_right _ (by decide)))
  have hBot : gDagSize (fullG_empty_clause_refute π.extPrefix Ffin hnil) ≤ 50 * S ^ 7 :=
    Nat.le_trans (fullG_empty_clause_refute_size π.extPrefix Ffin hnil)
      (Nat.le_trans (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left hF_le 3))
        (Nat.mul_le_mul_left 50 hS3_7))
  simp only [qSize_wrapPrefix]
  have hlin1 : 3 * (qSize (matrixToQForm Φ.matrix) + Φ.qprefix.length +
      (qSize (matrixToQForm Φ.matrix) + π.extPrefix.length)) + 6 ≤ 20 * S ^ 7 :=
    Nat.le_trans (by simp [S, fullQRATRefuteSymSize] at hqP ⊢; omega : _ ≤ 20 * S)
      (Nat.mul_le_mul_left 20 hS1_7)
  have hlin2 : 3 * (qSize (matrixToQForm Φ.matrix) + π.extPrefix.length +
      (qSize (matrixToQForm Ffin) + π.extPrefix.length)) + 6 ≤ 20 * S ^ 7 :=
    Nat.le_trans (by simp [S, fullQRATRefuteSymSize] at *; omega : _ ≤ 20 * S)
      (Nat.mul_le_mul_left 20 hS1_7)
  omega

private theorem applyTrue_atElim {P : Prefix} {F F' : List QClause} {C : QClause}
    {hs : List QClause} (h : (FullQRATStep.atElim C hs).applyTrue P F = some F') :
    atCheck (F.erase C) C hs = true ∧ F' = F.erase C := by
  dsimp only [FullQRATStep.applyTrue] at h
  cases hc : decide (C ∈ F) && atCheck (F.erase C) C hs <;> simp [hc] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.2, h.symm⟩

private theorem applyTrue_qratElim {P : Prefix} {F F' : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)}
    (h : (FullQRATStep.qratElim C l H).applyTrue P F = some F') :
    (quantOf P l.var = some .exist ∧ l ∈ C ∧ hasQRAT P (F.erase C) C l H = true) ∧
      F' = F.erase C := by
  dsimp only [FullQRATStep.applyTrue] at h
  cases hc : decide (C ∈ F) && (quantOf P l.var == some .exist) && decide (l ∈ C) &&
      hasQRAT P (F.erase C) C l H <;> simp [hc] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact ⟨⟨hc.1.1.2, hc.1.2, hc.2⟩, h.symm⟩

private def castStepL {P : Prefix} {F' G' F : List QClause} (heq : G' = F')
    (d : FullGProof [wrapPrefix P (matrixToQForm G')] [wrapPrefix P (matrixToQForm F)]) :
    FullGProof [wrapPrefix P (matrixToQForm F')] [wrapPrefix P (matrixToQForm F)] :=
  fullGCastL (congrArg (fun x => [wrapPrefix P (matrixToQForm x)]) heq) d

private theorem castStepL_size {P : Prefix} {F' G' F : List QClause} (heq : G' = F')
    (d : FullGProof [wrapPrefix P (matrixToQForm G')] [wrapPrefix P (matrixToQForm F)]) :
    gDagSize (castStepL heq d) = gDagSize d :=
  fullGCastL_size _ d

private def fullQRATStepTrueProof (P : Prefix) (hnd : (prefixVars P).Nodup)
    (F F' : List QClause) (s : FullQRATStep) (happ : s.applyTrue P F = some F') :
    FullGProof [wrapPrefix P (matrixToQForm F')] [wrapPrefix P (matrixToQForm F)] :=
  match s with
  | .atElim C hs =>
      let hr := applyTrue_atElim happ
      castStepL hr.2.symm (fullG_theorem1_ate_rev P F C hs hr.1)
  | .qratElim C l H =>
      let hr := applyTrue_qratElim happ
      castStepL hr.2.symm
        (fullG_theorem1_qrate_rev P hnd F C l H hr.1.1 hr.1.2.1 hr.1.2.2)
  | .clauseAdd C =>
      castStepL (Option.some.inj happ) (fullG_theorem1_clauseAdd_rev P F C)
  | .atAdd _ _ | .qratAdd _ _ _ | .qratUniv _ _ _ | .univRed _ _ | .eur _ _ | .delete _ =>
      False.elim (by cases happ)

private theorem fullQRATStepTrue_qSize_le (P : Prefix) (F F' : List QClause) (s : FullQRATStep)
    (happ : s.applyTrue P F = some F') :
    qSize (matrixToQForm F') ≤ qSize (matrixToQForm F) + fullQRATStepSymSize s := by
  cases s with
  | atElim C hs =>
      rw [(applyTrue_atElim happ).2]; have := qSize_matrix_erase_le F C; omega
  | qratElim C l H =>
      rw [(applyTrue_qratElim happ).2]; have := qSize_matrix_erase_le F C; omega
  | clauseAdd C =>
      injection happ with h'; subst h'
      have := qSize_matrix_append_qclause_full F C
      simp only [fullQRATStepSymSize]; omega
  | atAdd _ _ | qratAdd _ _ _ | qratUniv _ _ _ | univRed _ _ | eur _ _ | delete _ =>
      cases happ

private theorem fullQRATStepTrueProof_size (P : Prefix) (hnd : (prefixVars P).Nodup)
    (F F' : List QClause) (s : FullQRATStep) (happ : s.applyTrue P F = some F')
    (S : Nat) (hS : qSize (matrixToQForm F) + fullQRATStepSymSize s + P.length + 2 ≤ S) :
    gDagSize (fullQRATStepTrueProof P hnd F F' s happ) ≤ 2 * 10 ^ 6 * S ^ 6 := by
  have hS3 : 3 ≤ S := by have := qSize_pos (matrixToQForm F); omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 3) hS3
  have hS3_6 : S ^ 3 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide : 3 ≤ 6)
  have hS5_6 : S ^ 5 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide : 5 ≤ 6)
  cases s with
  | atElim C hs =>
      dsimp only [fullQRATStepTrueProof]; rw [castStepL_size]
      have h1 := fullG_theorem1_ate_rev_size P F C hs (applyTrue_atElim happ).1
      have hl := length_le_hintListSum hs
      have hq : qSize (matrixToQForm F) + C.length + hs.length + P.length + 2 ≤ S := by
        simp only [fullQRATStepSymSize] at hS; omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left (2 * 10 ^ 5) (Nat.pow_le_pow_left hq 5))
      exact Nat.le_trans hm (Nat.le_trans (Nat.mul_le_mul_left (2 * 10 ^ 5) hS5_6)
        (Nat.mul_le_mul_right (S ^ 6) (by decide)))
  | qratElim C l H =>
      dsimp only [fullQRATStepTrueProof]; rw [castStepL_size]
      have h1 := fullG_theorem1_qrate_rev_size P hnd F C l H
        (applyTrue_qratElim happ).1.1 (applyTrue_qratElim happ).1.2.1
        (applyTrue_qratElim happ).1.2.2
      have hq : qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2 ≤ S := by
        simp only [fullQRATStepSymSize] at hS; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_left (2 * 10 ^ 6) (Nat.pow_le_pow_left hq 6))
  | clauseAdd C =>
      dsimp only [fullQRATStepTrueProof]; rw [castStepL_size]
      have h1 := fullG_theorem1_clauseAdd_rev_size P F C
      have hq : qSize (matrixToQForm F) + C.length + P.length + 2 ≤ S := by
        simp only [fullQRATStepSymSize] at hS; omega
      have hm := Nat.le_trans h1 (Nat.mul_le_mul_left (10 ^ 4) (Nat.pow_le_pow_left hq 3))
      exact Nat.le_trans hm (Nat.le_trans (Nat.mul_le_mul_left (10 ^ 4) hS3_6)
        (Nat.mul_le_mul_right (S ^ 6) (by decide)))
  | atAdd _ _ | qratAdd _ _ _ | qratUniv _ _ _ | univRed _ _ | eur _ _ | delete _ =>
      cases happ

private def runFullQRATTrueProof (P : Prefix) (hnd : (prefixVars P).Nodup) :
    (ss : List FullQRATStep) → (F : List QClause) →
    runFullQRATTrue P F ss = some [] →
    FullGProof [] [wrapPrefix P (matrixToQForm F)]
  | [], F, h =>
      let heq : [] = F := (Option.some.inj h).symm
      fullGCastR (congrArg (fun x => [wrapPrefix P (matrixToQForm x)]) heq)
        (fullG_intro_prefix_top P)
  | s :: rest, F, h =>
      match happ : s.applyTrue P F with
      | none => False.elim (by simp [runFullQRATTrue, happ] at h)
      | some F' =>
          have hrest : runFullQRATTrue P F' rest = some [] := by
            simpa only [runFullQRATTrue, happ] using h
          fullGCutTopUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm F'))
            (runFullQRATTrueProof P hnd rest F' hrest)
            (fullQRATStepTrueProof P hnd F F' s happ)

private theorem runFullQRATTrue_cons_elim {P : Prefix} {s : FullQRATStep}
    {rest : List FullQRATStep} {F : List QClause}
    (h : runFullQRATTrue P F (s :: rest) = some []) :
    ∃ F', s.applyTrue P F = some F' ∧ runFullQRATTrue P F' rest = some [] := by
  dsimp only [runFullQRATTrue] at h
  cases happ : s.applyTrue P F with
  | none => rw [happ] at h; cases h
  | some F' => rw [happ] at h; exact ⟨F', rfl, h⟩

private theorem runFullQRATTrueProof_cons_eq {P : Prefix} {hnd : (prefixVars P).Nodup}
    {s : FullQRATStep} {rest : List FullQRATStep} {F F' : List QClause}
    (happ : s.applyTrue P F = some F') (hrest : runFullQRATTrue P F' rest = some [])
    (h : runFullQRATTrue P F (s :: rest) = some []) :
    runFullQRATTrueProof P hnd (s :: rest) F h =
      fullGCutTopUnary (lcQ_wrapPrefix P (lcQ_matrixToQForm F'))
        (runFullQRATTrueProof P hnd rest F' hrest)
        (fullQRATStepTrueProof P hnd F F' s happ) := by
  dsimp only [runFullQRATTrueProof]
  split
  · next hnone => rw [hnone] at happ; cases happ
  · next F₁ h₁ =>
      have heq : F₁ = F' := Option.some.inj (h₁.symm.trans happ)
      subst heq; rfl

private theorem runFullQRATTrueProof_size (P : Prefix) (hnd : (prefixVars P).Nodup) :
    (ss : List FullQRATStep) → (F : List QClause) →
    (h : runFullQRATTrue P F ss = some []) →
    ∀ S : Nat, qSize (matrixToQForm F) + P.length + (ss.map fullQRATStepSymSize).sum + 4 ≤ S →
    gDagSize (runFullQRATTrueProof P hnd ss F h) ≤
      (ss.length + 1) * (3 * 10 ^ 6 * S ^ 6)
  | [], F, h, S, hS => by
      have heq : F = [] := Option.some.inj h
      subst heq
      dsimp only [runFullQRATTrueProof]
      rw [fullGCastR_size]
      have h1 := fullG_intro_prefix_top_size P
      have hS4 : 4 ≤ S := by omega
      have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 4) hS4
      have hS2_6 : S ^ 2 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide : 2 ≤ 6)
      have h2 := Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
        (by omega : P.length + 1 ≤ S) 2)) (Nat.mul_le_mul_left 4 hS2_6))
      simp only [List.length_nil]
      omega
  | s :: rest, F, h, S, hS => by
      have hS4 : 4 ≤ S := by have := qSize_pos (matrixToQForm F); omega
      have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 4) hS4
      have hS1_6 : S ≤ S ^ 6 := Nat.le_trans
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2))
        (Nat.pow_le_pow_right hS1 (by decide : 2 ≤ 6))
      obtain ⟨F', happ, hrest⟩ := runFullQRATTrue_cons_elim h
      rw [runFullQRATTrueProof_cons_eq happ hrest h]
      have hq1 := fullQRATStepTrue_qSize_le P F F' s happ
      simp only [List.map_cons, List.sum_cons] at hS
      have hS' : qSize (matrixToQForm F') + P.length + (rest.map fullQRATStepSymSize).sum + 4 ≤ S := by
        omega
      have hS_step : qSize (matrixToQForm F) + fullQRATStepSymSize s + P.length + 2 ≤ S := by omega
      have hih := runFullQRATTrueProof_size P hnd rest F' hrest S hS'
      have hst := fullQRATStepTrueProof_size P hnd F F' s happ S hS_step
      have hcu := fullGCutTopUnary_size (lcQ_wrapPrefix P (lcQ_matrixToQForm F'))
        (runFullQRATTrueProof P hnd rest F' hrest)
        (fullQRATStepTrueProof P hnd F F' s happ)
      simp only [qSize_wrapPrefix] at hcu
      have hlin : 3 * (qSize (matrixToQForm F') + P.length + (qSize (matrixToQForm F) + P.length)) +
          6 ≤ 20 * S ^ 6 :=
        Nat.le_trans (by omega : _ ≤ 20 * S) (Nat.mul_le_mul_left 20 hS1_6)
      simp only [List.length_cons]
      have hsum := Nat.add_le_add hih (Nat.add_le_add hst hlin)
      rw [show (rest.length + 1 + 1) * (3 * 10 ^ 6 * S ^ 6) =
          (rest.length + 1) * (3 * 10 ^ 6 * S ^ 6) + 3 * 10 ^ 6 * S ^ 6 by
        rw [Nat.add_mul, Nat.one_mul]]
      omega

private theorem run_eq_some_nil_of_fullQRATProvesTrue {P : Prefix} {F : List QClause}
    {ss : List FullQRATStep} (h : fullQRATProvesTrue P F ss = true) :
    runFullQRATTrue P F ss = some [] := by
  unfold fullQRATProvesTrue at h
  cases hr : runFullQRATTrue P F ss with
  | none => rw [hr] at h; cases h
  | some xs =>
      rw [hr] at h
      cases xs with
      | nil => rfl
      | cons _ _ => cases h

/-- **Chew–Heule `Theorem 5` (True-QBF Mode: `FullQRATTrueProof ≤_p FullGProof`):**
every `FullQRATTrueProof Φ` translates constructively into `FullGProof [] [pcnfToQForm Φ]`. -/
def fullG_theorem5_true {Φ : PCNF} (π : FullQRATTrueProof Φ) :
    FullGProof [] [pcnfToQForm Φ] :=
  let dSteps : FullGProof [] [wrapPrefix π.extPrefix (matrixToQForm Φ.matrix)] :=
    runFullQRATTrueProof π.extPrefix π.prefix_nodup π.steps Φ.matrix
      (run_eq_some_nil_of_fullQRATProvesTrue π.proves)
  let dDrop : FullGProof [wrapPrefix π.extPrefix (matrixToQForm Φ.matrix)] [pcnfToQForm Φ] :=
    fullG_existPrefixExt_drop π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
      (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext
  fullGCutTopUnary (lcQ_wrapPrefix π.extPrefix (lcQ_matrixToQForm Φ.matrix)) dSteps dDrop

private theorem fullG_theorem5_true_size_eq {Φ : PCNF} (π : FullQRATTrueProof Φ) :
    gDagSize (fullG_theorem5_true π) =
      gDagSize (fullGCutTopUnary (lcQ_wrapPrefix π.extPrefix (lcQ_matrixToQForm Φ.matrix))
        (runFullQRATTrueProof π.extPrefix π.prefix_nodup π.steps Φ.matrix
          (run_eq_some_nil_of_fullQRATProvesTrue π.proves))
        (fullG_existPrefixExt_drop π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
          (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext)) :=
  rfl

/-- Explicit polynomial `O(S⁷)` DAG size bound for `fullG_theorem5_true`. -/
theorem fullG_theorem5_true_size {Φ : PCNF} (π : FullQRATTrueProof Φ) :
    gDagSize (fullG_theorem5_true π) ≤ 10 ^ 7 * (fullQRATTrueSymSize π) ^ 7 := by
  set S := fullQRATTrueSymSize π
  have hS5 : 5 ≤ S := by have := qSize_pos (matrixToQForm Φ.matrix); simp [S, fullQRATTrueSymSize]; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide : 1 ≤ 5) hS5
  have hS1_7 : S ≤ S ^ 7 := Nat.le_trans
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2))
    (Nat.pow_le_pow_right hS1 (by decide : 2 ≤ 7))
  have hS3_7 : S ^ 3 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide : 3 ≤ 7)
  have hqP : Φ.qprefix.length ≤ π.extPrefix.length := (isExistPrefixExt_sublist π.prefix_ext).length_le
  rw [fullG_theorem5_true_size_eq π, fullGCutTopUnary_size]
  have hSt : gDagSize (runFullQRATTrueProof π.extPrefix π.prefix_nodup π.steps Φ.matrix
      (run_eq_some_nil_of_fullQRATProvesTrue π.proves)) ≤ 6 * 10 ^ 6 * S ^ 7 := by
    have h1 := runFullQRATTrueProof_size π.extPrefix π.prefix_nodup π.steps Φ.matrix
      (run_eq_some_nil_of_fullQRATProvesTrue π.proves) S (by simp [S, fullQRATTrueSymSize])
    have hl : π.steps.length + 1 ≤ S := by
      have := length_le_stepSymSum π.steps; simp [S, fullQRATTrueSymSize]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right _ hl) (by
      rw [Nat.mul_left_comm, show S * S ^ 6 = S ^ 7 from by rw [Nat.mul_comm]; rfl]
      exact Nat.mul_le_mul_right _ (by decide)))
  have hDrop : gDagSize (fullG_existPrefixExt_drop π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
      (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext) ≤ 40 * S ^ 7 := by
    have h1 := fullG_existPrefixExt_drop_size π.extPrefix Φ.qprefix (matrixToQForm Φ.matrix)
      (lcQ_matrixToQForm Φ.matrix) π.prefix_ext π.prefix_nodup pcnf_vac_ext
    have h2 : (π.extPrefix.length + 1) ^ 2 ≤ S ^ 2 :=
      Nat.pow_le_pow_left (by simp [S, fullQRATTrueSymSize]; omega) 2
    have hm := Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left 40 h2)
      (by simp [S, fullQRATTrueSymSize]; omega :
        qSize (matrixToQForm Φ.matrix) + π.extPrefix.length + 2 ≤ S))
    rw [show 40 * S ^ 2 * S = 40 * (S ^ 2 * S) from Nat.mul_assoc 40 _ S, ← Nat.pow_succ] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_left 40 hS3_7)
  simp only [qSize_wrapPrefix]
  have hlin : 2 * (qSize (matrixToQForm Φ.matrix) + π.extPrefix.length) +
      3 * (qSize (matrixToQForm Φ.matrix) + Φ.qprefix.length) + 3 ≤ 20 * S ^ 7 :=
    Nat.le_trans (by simp [S, fullQRATTrueSymSize] at hqP ⊢; omega : _ ≤ 20 * S)
      (Nat.mul_le_mul_left 20 hS1_7)
  omega

/-- Compiled `FullGProof` refuting the 5-variable `EUR` separation witness `eurSepPCNF`. -/
def eurSep_fullG_refutation : FullGProof [pcnfToQForm eurSepPCNF] [] :=
  fullG_theorem5_refute eurSep_fullQRAT_refutation

/-- Explicit polynomial size bound for `eurSep_fullG_refutation`. -/
theorem eurSep_fullG_refutation_size :
    gDagSize eurSep_fullG_refutation ≤ 10 ^ 7 * (fullQRATRefuteSymSize eurSep_fullQRAT_refutation) ^ 7 :=
  fullG_theorem5_refute_size eurSep_fullQRAT_refutation

/-! ## Section 5: `ExtQRAT`/`QRAT` Corollaries and Constructive Soundness -/

/-- **Polynomial Simulation (`ExtQRAT ≤_p FullGProof`):** every `ExtQRATProof Φ` yields a
`FullGProof [pcnfToQForm Φ] []` of size `≤ 10 ^ 7 * (fullQRATRefuteSymSize (extQRATToFull π)) ^ 7`. -/
theorem extQRAT_p_simulated_by_fullG {Φ : PCNF} (π : ExtQRATProof Φ) :
    ∃ p : FullGProof [pcnfToQForm Φ] [],
      gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize (extQRATToFull π)) ^ 7 :=
  ⟨fullG_theorem5_refute (extQRATToFull π), fullG_theorem5_refute_size (extQRATToFull π)⟩

/-- **Polynomial Simulation (`PaddedQRAT ≤_p FullGProof`):** every `PaddedQRATProof Φ` yields a
`FullGProof [pcnfToQForm Φ] []` of polynomial DAG size. -/
theorem paddedQRAT_p_simulated_by_fullG {Φ : PCNF} (π : PaddedQRATProof Φ) :
    ∃ p : FullGProof [pcnfToQForm Φ] [],
      gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize (paddedQRATToFull π)) ^ 7 :=
  ⟨fullG_theorem5_refute (paddedQRATToFull π), fullG_theorem5_refute_size (paddedQRATToFull π)⟩

/-- **Polynomial Simulation (`QRAT ≤_p FullGProof`):** every `QRATProof Φ` yields a
`FullGProof [pcnfToQForm Φ] []` of polynomial DAG size. -/
theorem qrat_p_simulated_by_fullG {Φ : PCNF} (π : QRATProof Φ) :
    ∃ p : FullGProof [pcnfToQForm Φ] [],
      gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize (qratToFull π)) ^ 7 :=
  ⟨fullG_theorem5_refute (qratToFull π), fullG_theorem5_refute_size (qratToFull π)⟩

/-- **Refutational Soundness of `FullGProof` on `PCNF`:** any `FullGProof [pcnfToQForm Φ] []`
certifies `evalPCNF Φ = false`. -/
theorem fullG_refutes_implies_pcnf_false (Φ : PCNF) (π : FullGProof [pcnfToQForm Φ] []) :
    evalPCNF Φ = false := by
  have hv := gDagProof_sound π (fun _ => false)
  cases h : evalPCNF Φ with
  | false => rfl
  | true =>
      have hq : qEval (fun _ => false) (pcnfToQForm Φ) = true :=
        (qEval_pcnfToQForm Φ (fun _ => false)).trans h
      obtain ⟨δ, hδ, _⟩ := hv fun γ hγ => by rw [List.mem_singleton.mp hγ]; exact hq
      cases hδ

/-- **Truth Soundness of `FullGProof` on `PCNF`:** any `FullGProof [] [pcnfToQForm Φ]`
certifies `evalPCNF Φ = true`. -/
theorem fullG_proves_implies_pcnf_true (Φ : PCNF) (π : FullGProof [] [pcnfToQForm Φ]) :
    evalPCNF Φ = true := by
  obtain ⟨δ, hδ, hev⟩ := gDagProof_sound π (fun _ => false) fun _ h => by cases h
  rw [List.mem_singleton.mp hδ] at hev
  exact (qEval_pcnfToQForm Φ (fun _ => false)).symm.trans hev

/-- **Soundness of Full `QRAT + EUR` Refutations:** every `FullQRATRefutation Φ` implies
`evalPCNF Φ = false` via translation into `FullGProof`. -/
theorem fullQRATRefutation_sound {Φ : PCNF} (π : FullQRATRefutation Φ) : evalPCNF Φ = false :=
  fullG_refutes_implies_pcnf_false Φ (fullG_theorem5_refute π)

/-- **Soundness of Full `QRAT` True-QBF Proofs:** every `FullQRATTrueProof Φ` implies
`evalPCNF Φ = true` via translation into `FullGProof`. -/
theorem fullQRATTrueProof_sound {Φ : PCNF} (π : FullQRATTrueProof Φ) : evalPCNF Φ = true :=
  fullG_proves_implies_pcnf_true Φ (fullG_theorem5_true π)

end PNP.CH22QRAT
