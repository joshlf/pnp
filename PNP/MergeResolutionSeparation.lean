/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG
import PNP.MergeResolutionPrune
import PNP.MergeResolutionLowerBound

/-!
# Interval Decomposition & Block-Counting Lower Bound (`[VLFK23, Lemmas 5.7–5.10]`)

This module formalizes the interval decomposition and block-counting lower-bound core of Vinyals,
Li, Fleming, Kolokolova, and Ganesh (*SAT 2023*, `https://doi.org/10.4230/LIPIcs.SAT.2023.27`;
preprint `arXiv:2304.09422v1`, `https://doi.org/10.48550/arXiv.2304.09422`):

1. **Interval Restriction `sigma_i` & `r(C)` (`[VLFK23-E5]`, `Lemma 5.7`):**
   Maps `ChainCNF k m n hasTail` under interval restriction `sigmaRestrict i` into
   `ChainCNF k 1 n false`, proving `lemma_5_7_rClauseVars` (`rClauseVars C` avoiding `X_i`
   forces `C|_{sigma_i}` to be purely `W`-supported).
2. **`psi_i` Decomposition & Syntactic Interval Derivations (`Lemmas 5.8–5.10`):**
   Bounds overlap of `psi_i` over resolution nodes (`lemma_5_8_partCount`), extracts pruned
   derivations `eta_i` (`lemma_5_9_partETA`), and proves `(n - 2)(k - mu) <= 4 * resolveCount`
   (`lemma_5_10_wAx_lower_bound`).
-/

set_option autoImplicit false

namespace PNP.MergeResolutionSeparation

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore
open PNP.MergeResolutionDAG
open PNP.MergeResolutionPrune
open PNP.MergeResolutionLowerBound

/-! ## Section 1: Interval Restriction `sigmaRestrict` & `Lemma 5.7` (`[VLFK23-E5]`) -/

/-- Interval restriction `sigma_i` (`i : Fin m`) keeping block `i` of `X`-variables active and
assigning earlier `X`-variables to `true` and later ones to `false`, leaving `W` untouched. -/
def sigmaRestrict (k m n : Nat) (hasTail : Bool) (hn : 0 < n) (i : Fin m) :
    Fin (chainNumVars k m n hasTail) → Sum (Fin (chainNumVars k 1 n false)) Bool := fun u =>
  if _hu : u.1 < xVarCount k m hasTail then
    if _hlo : u.1 < i.1 * k then .inr true
    else if hhi : u.1 < i.1 * k + (k - 1) then
      .inl (xVarIdx (u.1 - i.1 * k) (by unfold xVarCount; simp; omega))
    else .inr false
  else
    let off := u.1 - xVarCount k m hasTail
    have hoff : off < k * n := by have := u.2; unfold chainNumVars at this; omega
    .inl (wVarIdx ⟨off / n, (Nat.div_lt_iff_lt_mul hn).mpr hoff⟩ ⟨off % n, Nat.mod_lt _ hn⟩)

private theorem sigmaRestrict_xVarIdx {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {r : Nat} (hr : r < xVarCount k m hasTail) :
    sigmaRestrict k m n hasTail hn i (xVarIdx r hr) =
      if _hlo : r < i.1 * k then .inr true
      else if hhi : r < i.1 * k + (k - 1) then
        .inl (xVarIdx (r - i.1 * k) (by unfold xVarCount; simp; omega))
      else .inr false := by
  unfold sigmaRestrict xVarIdx
  simp only [hr, ↓reduceDIte]

private theorem sigmaRestrict_wVarIdx {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) (j : Fin k) (q : Fin n) :
    sigmaRestrict k m n hasTail hn i (wVarIdx j q) =
      .inl (wVarIdx (k := k) (m := 1) (n := n) (hasTail := false) j q) := by
  unfold sigmaRestrict wVarIdx
  have hge : ¬ (xVarCount k m hasTail + j.1 * n + q.1 < xVarCount k m hasTail) := by omega
  simp only [hge, ↓reduceDIte]
  have hoff : xVarCount k m hasTail + j.1 * n + q.1 - xVarCount k m hasTail = j.1 * n + q.1 := by
    omega
  have hdiv : (j.1 * n + q.1) / n = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q.2, Nat.zero_add]
  have hmod : (j.1 * n + q.1) % n = q.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]
  simp only [hoff, hdiv, hmod]

private theorem wVarIdx_inj_s {k m n : Nat} {hasTail : Bool} {j₁ j₂ : Fin k} {q₁ q₂ : Fin n}
    (h : @wVarIdx k m n hasTail j₁ q₁ = wVarIdx j₂ q₂) : j₁ = j₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [wVarIdx] at hv
  have hmod : j₁.1 * n + q₁.1 = j₂.1 * n + q₂.1 := by omega
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.2
  have h1 := congrArg (· / n) hmod
  have h2 := congrArg (· % n) hmod
  rw [Nat.add_comm (j₁.1 * n) q₁.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q₁.2,
    Nat.add_comm (j₂.1 * n) q₂.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q₂.2,
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * n) q₁.1, Nat.add_comm (j₂.1 * n) q₂.1,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₁.2,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₂.2] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem xVarIdx_ne_wVarIdx_s {k m n : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (q : Fin n) :
    @xVarIdx k m n hasTail i hi ≠ wVarIdx j q := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [xVarIdx, wVarIdx] at hv; omega

private theorem sigmaRestrict_isWVar_eq {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {u : Fin (chainNumVars k m n hasTail)}
    {v' : Fin (chainNumVars k 1 n false)}
    (hmap : sigmaRestrict k m n hasTail hn i u = .inl v') :
    isWVar u = isWVar v' ∧
      (∀ u2, sigmaRestrict k m n hasTail hn i u2 = .inl v' → u2 = u) := by
  by_cases hu : u.1 < xVarCount k m hasTail
  · have hu_eq : sigmaRestrict k m n hasTail hn i u =
        sigmaRestrict k m n hasTail hn i (xVarIdx u.1 hu) := rfl
    rw [hu_eq, sigmaRestrict_xVarIdx] at hmap
    by_cases hlo : u.1 < i.1 * k
    · simp only [hlo, ↓reduceDIte] at hmap; cases hmap
    · by_cases hhi : u.1 < i.1 * k + (k - 1)
      · simp only [hlo, hhi, ↓reduceDIte] at hmap
        have hv' := Sum.inl.inj hmap
        have hwu : isWVar u = false := decide_eq_false (by omega)
        have hwv : isWVar v' = false := by
          rw [← hv']; dsimp [isWVar, xVarIdx]; exact decide_eq_false (by unfold xVarCount; simp; omega)
        refine ⟨by rw [hwu, hwv], fun u2 hu2 => ?_⟩
        by_cases hu2x : u2.1 < xVarCount k m hasTail
        · have hu2_eq : sigmaRestrict k m n hasTail hn i u2 =
              sigmaRestrict k m n hasTail hn i (xVarIdx u2.1 hu2x) := rfl
          rw [hu2_eq, sigmaRestrict_xVarIdx] at hu2
          by_cases hlo2 : u2.1 < i.1 * k
          · simp only [hlo2, ↓reduceDIte] at hu2; cases hu2
          · by_cases hhi2 : u2.1 < i.1 * k + (k - 1)
            · simp only [hlo2, hhi2, ↓reduceDIte] at hu2
              have hv2 := congrArg Fin.val (Sum.inl.inj (hu2.trans hmap.symm))
              dsimp [xVarIdx] at hv2
              exact Fin.ext (by omega)
            · simp only [hlo2, hhi2, ↓reduceDIte] at hu2; cases hu2
        · have hj2 : (u2.1 - xVarCount k m hasTail) / n < k := by
            have := u2.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
          let j2 : Fin k := ⟨(u2.1 - xVarCount k m hasTail) / n, hj2⟩
          let q2 : Fin n := ⟨(u2.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ hn⟩
          have hu2w : u2 = wVarIdx j2 q2 := by
            apply Fin.ext; dsimp [wVarIdx, j2, q2]
            have hdm := Nat.div_add_mod (u2.1 - xVarCount k m hasTail) n
            rw [Nat.mul_comm n _] at hdm; omega
          rw [hu2w, sigmaRestrict_wVarIdx] at hu2
          have heq := (Sum.inl.inj hu2).trans hv'.symm
          exact absurd heq (wVarIdx_ne_xVarIdx j2 q2 _)
      · simp only [hlo, hhi, ↓reduceDIte] at hmap; cases hmap
  · have hj1 : (u.1 - xVarCount k m hasTail) / n < k := by
      have := u.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    let j1 : Fin k := ⟨(u.1 - xVarCount k m hasTail) / n, hj1⟩
    let q1 : Fin n := ⟨(u.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ hn⟩
    have huw : u = wVarIdx j1 q1 := by
      apply Fin.ext; dsimp [wVarIdx, j1, q1]
      have hdm := Nat.div_add_mod (u.1 - xVarCount k m hasTail) n
      rw [Nat.mul_comm n _] at hdm; omega
    rw [huw, sigmaRestrict_wVarIdx] at hmap
    have hv' := Sum.inl.inj hmap
    have hwu : isWVar u = true := decide_eq_true (by omega)
    have hwv : isWVar v' = true := by
      rw [← hv']; dsimp [isWVar, wVarIdx]; exact decide_eq_true (by omega)
    refine ⟨by rw [hwu, hwv], fun u2 hu2 => ?_⟩
    by_cases hu2x : u2.1 < xVarCount k m hasTail
    · have hu2_eq : sigmaRestrict k m n hasTail hn i u2 =
          sigmaRestrict k m n hasTail hn i (xVarIdx u2.1 hu2x) := rfl
      rw [hu2_eq, sigmaRestrict_xVarIdx] at hu2
      by_cases hlo2 : u2.1 < i.1 * k
      · simp only [hlo2, ↓reduceDIte] at hu2; cases hu2
      · by_cases hhi2 : u2.1 < i.1 * k + (k - 1)
        · simp only [hlo2, hhi2, ↓reduceDIte] at hu2
          have heq := (Sum.inl.inj hu2).trans hv'.symm
          exact absurd heq (xVarIdx_ne_wVarIdx_s _ _ _)
        · simp only [hlo2, hhi2, ↓reduceDIte] at hu2; cases hu2
    · have hj2 : (u2.1 - xVarCount k m hasTail) / n < k := by
        have := u2.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
      let j2 : Fin k := ⟨(u2.1 - xVarCount k m hasTail) / n, hj2⟩
      let q2 : Fin n := ⟨(u2.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ hn⟩
      have hu2w : u2 = wVarIdx j2 q2 := by
        apply Fin.ext; dsimp [wVarIdx, j2, q2]
        have hdm := Nat.div_add_mod (u2.1 - xVarCount k m hasTail) n
        rw [Nat.mul_comm n _] at hdm; omega
      rw [hu2w, sigmaRestrict_wVarIdx] at hu2
      have heq := wVarIdx_inj_s ((Sum.inl.inj hu2).trans hv'.symm)
      rw [hu2w, huw, heq.1, heq.2]
where
  wVarIdx_ne_xVarIdx {k1 m1 n1 : Nat} {ht1 : Bool} (j : Fin k1) (q : Fin n1)
      {r : Nat} (hr : r < xVarCount k1 m1 ht1) :
      @wVarIdx k1 m1 n1 ht1 j q ≠ xVarIdx r hr :=
    fun h => xVarIdx_ne_wVarIdx_s hr j q h.symm

private theorem clauseRestrictBool_eq_some_of_map_s {n n' : Nat}
    {ρ : Fin n → Sum (Fin n') Bool} {c : Clause n} {c' : Clause n'}
    (hnd : c'.Nodup) (hnt : IsNonTaut c')
    (hmap : ((c.map (substLit ρ)).any (fun r => decide (r = .inr true))) = false)
    (hlits : ((c.map (substLit ρ)).filterMap (Sum.elim some (fun _ => none))) = c') :
    clauseRestrictBool ρ c = some c' := by
  have hc_fm : ∀ (f : Sum (Lit n') Bool → Option (Lit n')),
      (∀ r, f r = Sum.elim some (fun _ => none) r) →
      dedupLits ((c.map (substLit ρ)).filterMap f) = c' := fun f hf => by
    have hfeq : f = Sum.elim some (fun _ => none) := funext hf
    rw [hfeq, hlits, dedupLits_of_nodup_s hnd]
  unfold clauseRestrictBool; dsimp only
  split_ifs with hif hntb
  · exfalso
    obtain ⟨r, hr, hrt⟩ := List.any_eq_true.mp hif
    have hrf := List.any_eq_false.mp hmap r hr
    cases r with
    | inl _ => cases hrt
    | inr b => cases b <;> simp at hrt hrf
  · congr 1; apply hc_fm; intro r; cases r <;> rfl
  · exfalso; apply hntb
    rw [hc_fm _ (fun r => by cases r <;> rfl)]
    exact isNonTautBool_iff.mpr hnt
where
  dedupLits_of_nodup_s {α : Type} [DecidableEq α] :
      ∀ {xs : List α}, xs.Nodup → dedupLits xs = xs
    | [], _ => rfl
    | x :: xs, hnd => by
        rw [List.nodup_cons] at hnd
        have hmb : memBool x xs = false :=
          Bool.eq_false_iff.mpr fun hm => hnd.1 ((dagMemBool_eq_true x xs).mp hm)
        dsimp only [dedupLits]
        rw [hmb]; simp only [Bool.false_eq_true, ↓reduceIte, dedupLits_of_nodup_s hnd.2]

private theorem sigmaRestrict_axiom_spec {k m n : Nat} (hk : 2 ≤ k) (hm : 0 < m) (hn : 2 ≤ n)
    (hasTail : Bool) (i : Fin m) {c : Clause (chainNumVars k m n hasTail)}
    (hc : c ∈ ChainCNF k m n (by omega) hm (by omega) hasTail)
    {c' : Clause (chainNumVars k 1 n false)}
    (hc' : clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i) c = some c') :
    c' ∈ ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false ∧
    (isWClauseBool isWVar c = false → isWClauseBool isWVar c' = false) := by
  let ρ := sigmaRestrict k m n hasTail (by omega) i
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := by omega
  unfold ChainCNF at hc
  rcases List.mem_append.mp hc with hW | hX
  · have hwc : isWClauseBool isWVar c = true := List.all_eq_true.mpr (chainWClauses_all_wVars c hW)
    refine ⟨?_, fun hnw => by rw [hwc] at hnw; cases hnw⟩
    unfold chainWClauses at hW
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hW
    obtain ⟨j, _, q, _, hcb⟩ := hW
    have hsub_w : ∀ q0 : Fin n, ∀ sg : Bool,
        substLit ρ ⟨wVarIdx j q0, sg⟩ =
          .inl ⟨wVarIdx (k := k) (m := 1) (n := n) (hasTail := false) j q0, sg⟩ := by
      intro q0 sg; simp [substLit, ρ, sigmaRestrict_wVarIdx]
    have hweq : ∀ b : Bool, clauseRestrictBool ρ
        (@wEqClause k m n hasTail j q.1 (Nat.add_lt_of_lt_sub q.2) b) =
        some (@wEqClause k 1 n false j q.1 (Nat.add_lt_of_lt_sub q.2) b) := fun b => by
      refine clauseRestrictBool_eq_some_of_map_s ?_ ?_ ?_ ?_
      · unfold wEqClause
        rw [List.nodup_cons]
        refine ⟨fun h => ?_, List.nodup_singleton _⟩
        rw [List.mem_singleton] at h
        have hv : q.1 = q.1 + 1 := by
          have := congrArg Fin.val (wVarIdx_inj_s (congrArg Lit.var h)).2; dsimp at this; exact this
        omega
      · intro ⟨lt, hl1, hl2⟩
        simp only [wEqClause, List.mem_cons, List.not_mem_nil, or_false] at hl1 hl2
        dsimp only [litNeg] at hl2
        rcases hl1 with rfl | rfl <;> rcases hl2 with h2 | h2
        · have hs := congrArg Lit.sign h2; dsimp at hs; cases b <;> cases hs
        · have hv : q.1 = q.1 + 1 := by
            have := congrArg Fin.val (wVarIdx_inj_s (congrArg Lit.var h2)).2; dsimp at this; exact this
          omega
        · have hv : q.1 + 1 = q.1 := by
            have := congrArg Fin.val (wVarIdx_inj_s (congrArg Lit.var h2)).2; dsimp at this; exact this
          omega
        · have hs := congrArg Lit.sign h2; dsimp at hs; cases b <;> cases hs
      · simp [wEqClause, hsub_w]
      · simp [wEqClause, hsub_w, Sum.elim_inl]
    unfold ChainCNF
    rcases hcb with rfl | rfl <;> [rw [hweq true] at hc'; rw [hweq false] at hc'] <;>
      cases hc' <;> refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_flatMap.mpr ⟨q, List.mem_finRange q, by simp⟩⟩)
  · unfold chainXClauses at hX
    rcases List.mem_append.mp hX with hXi | hXt
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hXi
      obtain ⟨r, _, hrb⟩ := hXi
      have hx_ok : ∀ b : Bool,
          clauseRestrictBool ρ (xChainClause (k := k) (m := m) (n := n) (hasTail := hasTail)
            hk_pos hn_pos r b) = some c' →
          c' ∈ chainXClauses k 1 n hk_pos Nat.one_pos hn_pos false ∧
          isWClauseBool isWVar c' = false := fun b hcb => by
        by_cases hlt_lo : r.1 < i.1 * k
        · have hmk_i : i.1 * k + k ≤ m * k := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k i.2
          have hnx : r.1 < xVarCount k m hasTail := by
            unfold xVarCount; cases hasTail <;> (simp; try omega)
          have hnone : clauseRestrictBool ρ (xChainClause (k := k) (m := m) (n := n)
              (hasTail := hasTail) hk_pos hn_pos r b) = none := by
            rw [clauseRestrict_none_iff]; left
            refine ⟨⟨xVarIdx r.1 hnx, true⟩,
              List.mem_append_right _ (List.mem_append_right _ (by simp [hnx])), ?_⟩
            dsimp only [substLit, ρ]; rw [sigmaRestrict_xVarIdx]; simp [hlt_lo]
          rw [hnone] at hcb; cases hcb
        · by_cases hge_hi : (i.1 + 1) * k ≤ r.1
          · have hr_pos : 0 < r.1 := by
              have : i.1 * k + k ≤ r.1 := by rw [Nat.succ_mul] at hge_hi; exact hge_hi
              omega
            have h1_lo : ¬ (r.1 - 1 < i.1 * k) := by
              rw [Nat.succ_mul] at hge_hi; omega
            have h1_hi : ¬ (r.1 - 1 < i.1 * k + (k - 1)) := by
              rw [Nat.succ_mul] at hge_hi; omega
            have hxb : r.1 - 1 < xVarCount k m hasTail := by
              have := r.2; unfold xVarCount; cases hasTail <;> simp <;> omega
            have hnone : clauseRestrictBool ρ (xChainClause (k := k) (m := m) (n := n)
                (hasTail := hasTail) hk_pos hn_pos r b) = none := by
              rw [clauseRestrict_none_iff]; left
              refine ⟨⟨xVarIdx (r.1 - 1) hxb, false⟩,
                List.mem_append_right _ (List.mem_append_left _ (by simp [hr_pos])), ?_⟩
              dsimp only [substLit, ρ]; rw [sigmaRestrict_xVarIdx]; simp [h1_lo, h1_hi]
            rw [hnone] at hcb; cases hcb
          · let r' : Fin (1 * k) := ⟨r.1 - i.1 * k, by rw [Nat.succ_mul] at hge_hi; omega⟩
            have hmod : r.1 % k = r'.1 := by
              dsimp [r']
              have heq : r.1 = (r.1 - i.1 * k) + i.1 * k := by omega
              conv_lhs => rw [heq]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [Nat.succ_mul] at hge_hi; omega)]
            have hj_eq : (⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ := by
              apply Fin.ext; dsimp
              have hrk : r'.1 < k := by dsimp [r']; rw [Nat.succ_mul] at hge_hi; omega
              rw [hmod, Nat.mod_eq_of_lt hrk]
            have hsub_w : ∀ q0 : Fin n, ∀ sg : Bool,
                substLit ρ ⟨wVarIdx ⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ q0, sg⟩ =
                  .inl ⟨wVarIdx (k := k) (m := 1) (n := n) (hasTail := false)
                    ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ q0, sg⟩ := fun q0 sg => by
              simp [substLit, ρ, sigmaRestrict_wVarIdx, hj_eq]
            have hprev :
                (let ps := if hp : 0 < r.1 then
                    [⟨xVarIdx (r.1 - 1) (by have := r.2; unfold xVarCount; cases hasTail <;> simp <;> omega), false⟩]
                  else [];
                 let ev := ps.map (substLit ρ);
                 ev.any (fun z => decide (z = .inr true)) = false ∧
                 ev.filterMap (Sum.elim some (fun _ => none)) =
                   if hp' : 0 < r'.1 then
                     [⟨xVarIdx (r'.1 - 1) (by have := r'.2; unfold xVarCount; simp; omega), false⟩]
                   else []) := by
              by_cases hrp' : 0 < r'.1
              · have hrp : 0 < r.1 := by dsimp [r'] at hrp'; omega
                have hlo1 : ¬ (r.1 - 1 < i.1 * k) := by dsimp [r'] at hrp'; omega
                have hhi1 : r.1 - 1 < i.1 * k + (k - 1) := by
                  dsimp [r'] at hrp'; rw [Nat.succ_mul] at hge_hi; omega
                simp only [hrp, hrp', ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ,
                  sigmaRestrict_xVarIdx, hlo1, hhi1, List.any_cons, List.any_nil, Bool.or_false,
                  List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
                refine ⟨by simp, ?_⟩
                have hxf : xVarIdx (k := k) (m := 1) (n := n) (hasTail := false) (r.1 - 1 - i.1 * k)
                    (by unfold xVarCount; simp; dsimp [r'] at hrp' ⊢; omega) =
                    xVarIdx (r'.1 - 1) (by have := r'.2; unfold xVarCount; simp; omega) :=
                  Fin.ext (by dsimp [xVarIdx, r']; omega)
                rw [hxf]
              · have hrz : r'.1 = 0 := by omega
                simp only [hrp', ↓reduceDIte]
                by_cases hrp : 0 < r.1
                · have hlo1 : r.1 - 1 < i.1 * k := by dsimp [r'] at hrz; omega
                  simp [hrp, ρ, substLit, sigmaRestrict_xVarIdx, hlo1]
                · simp [hrp]
            have hnext :
                (let ns := if hnx : r.1 < xVarCount k m hasTail then
                    [⟨xVarIdx r.1 hnx, true⟩] else [];
                 let ev := ns.map (substLit ρ);
                 ev.any (fun z => decide (z = .inr true)) = false ∧
                 ev.filterMap (Sum.elim some (fun _ => none)) =
                   if hnx' : r'.1 < xVarCount k 1 false then
                     [⟨xVarIdx r'.1 hnx', true⟩] else []) := by
              have hmk_le : (i.1 + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.2
              rw [Nat.succ_mul] at hmk_le
              by_cases hnx' : r'.1 < xVarCount k 1 false
              · have hhi : r.1 < i.1 * k + (k - 1) := by
                  unfold xVarCount at hnx'; simp at hnx'; dsimp [r'] at hnx'; omega
                have hnx : r.1 < xVarCount k m hasTail := by
                  unfold xVarCount; cases hasTail <;> (simp; try omega)
                simp only [hnx, hnx', ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ,
                  sigmaRestrict_xVarIdx, hlt_lo, hhi, List.any_cons, List.any_nil, Bool.or_false,
                  List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
                refine ⟨by simp, ?_⟩
                have hxf : xVarIdx (k := k) (m := 1) (n := n) (hasTail := false) (r.1 - i.1 * k)
                    (by unfold xVarCount; simp; dsimp [r'] at hnx'; unfold xVarCount at hnx'; simp at hnx'; omega) =
                    xVarIdx r'.1 hnx' := Fin.ext rfl
                rw [hxf]
              · have hhi : ¬ (r.1 < i.1 * k + (k - 1)) := by
                  unfold xVarCount at hnx'; simp at hnx'; dsimp [r'] at hnx'; omega
                simp only [hnx', ↓reduceDIte]
                by_cases hnx : r.1 < xVarCount k m hasTail
                · simp [hnx, ρ, substLit, sigmaRestrict_xVarIdx, hlt_lo, hhi]
                · simp [hnx]
            have hx_nd : (xChainClause (k := k) (m := 1) (n := n) (hasTail := false)
                hk_pos hn_pos r' b).Nodup := by
              let g1 : Lit (chainNumVars k 1 n false) :=
                ⟨wVarIdx ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ ⟨0, hn_pos⟩, !b⟩
              let g2 : Lit (chainNumVars k 1 n false) :=
                ⟨wVarIdx ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩, !b⟩
              have hg12 : g1 ≠ g2 := fun h => by
                have hv := congrArg Fin.val (wVarIdx_inj_s (congrArg Lit.var h)).2
                dsimp [g1, g2] at hv; omega
              have hwx : ∀ {t : Nat} (ht : t < xVarCount k 1 false) (sg : Bool),
                  let xl : Lit (chainNumVars k 1 n false) := ⟨xVarIdx t ht, sg⟩
                  xl ≠ g1 ∧ xl ≠ g2 := fun ht sg =>
                ⟨fun h => xVarIdx_ne_wVarIdx_s ht _ _ (congrArg Lit.var h),
                 fun h => xVarIdx_ne_wVarIdx_s ht _ _ (congrArg Lit.var h)⟩
              unfold xChainClause aGuardLits aXStepLits
              by_cases h0' : 0 < r'.1 <;> by_cases hx' : r'.1 < xVarCount k 1 false
              · have hx1_b : r'.1 - 1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
                have hx1 := hwx hx1_b false; have hx2 := hwx hx' true
                simp only [h0', hx', ↓reduceDIte, List.cons_append, List.nil_append, List.nodup_cons,
                  List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
                  List.nodup_nil, and_self, and_true]
                exact ⟨⟨hg12, hx1.1.symm, hx2.1.symm⟩, ⟨hx1.2.symm, hx2.2.symm⟩,
                  fun h => by cases congrArg Lit.sign h⟩
              · have hx1_b : r'.1 - 1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
                have hx1 := hwx hx1_b false
                simp only [h0', hx', ↓reduceDIte, List.append_nil, List.cons_append, List.nil_append,
                  List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  not_false_eq_true, List.nodup_nil, and_self, and_true]
                exact ⟨⟨hg12, hx1.1.symm⟩, hx1.2.symm⟩
              · have hx2 := hwx hx' true
                simp only [h0', hx', ↓reduceDIte, List.nil_append, List.cons_append, List.nodup_cons,
                  List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
                  List.nodup_nil, and_self, and_true]
                exact ⟨⟨hg12, hx2.1.symm⟩, hx2.2.symm⟩
              · exfalso; unfold xVarCount at hx'; simp at hx'; have := r'.2; omega
            have hnt_r' : IsNonTaut (xChainClause (k := k) (m := 1) (n := n) (hasTail := false)
                hk_pos hn_pos r' b) :=
              chainCNF_isNonTaut hk_pos Nat.one_pos hn false _
                (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
                  ⟨r', List.mem_finRange r', by
                    cases b <;> [exact List.mem_cons_of_mem _ List.mem_cons_self; exact List.mem_cons_self]⟩)))
            have hcr_eq : clauseRestrictBool ρ (xChainClause hk_pos hn_pos r b) =
                some (xChainClause (k := k) (m := 1) (n := n) (hasTail := false)
                  hk_pos hn_pos r' b) := by
              refine clauseRestrictBool_eq_some_of_map_s hx_nd hnt_r' ?_ ?_
              · unfold xChainClause aXStepLits
                rw [List.map_append, List.any_append, Bool.or_eq_false_iff,
                  List.map_append, List.any_append, Bool.or_eq_false_iff]
                have hgd : ((aGuardLits hn_pos ⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ b).map
                    (substLit ρ)).any (fun z => decide (z = .inr true)) = false := by
                  simp [aGuardLits, hsub_w]
                exact ⟨hgd, hprev.1, hnext.1⟩
              · unfold xChainClause aXStepLits
                rw [List.map_append, List.filterMap_append, List.map_append, List.filterMap_append]
                have hgd : (List.map (substLit ρ)
                    (aGuardLits hn_pos ⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ b)).filterMap
                      (Sum.elim some (fun _ => none)) =
                    aGuardLits hn_pos ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ b := by
                  simp [aGuardLits, hsub_w, Sum.elim_inl]
                rw [hgd, hprev.2, hnext.2]
            rw [hcr_eq] at hcb; cases hcb
            refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨r', List.mem_finRange r',
              by cases b <;> simp⟩), ?_⟩
            unfold isWClauseBool
            rw [Bool.eq_false_iff]; intro hall
            by_cases hr0 : 0 < r'.1
            · have hxb' : r'.1 - 1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
              have hmem : (⟨xVarIdx (r'.1 - 1) hxb', false⟩ : Lit (chainNumVars k 1 n false)) ∈
                  xChainClause hk_pos hn_pos r' b := by
                unfold xChainClause aXStepLits
                exact List.mem_append_right _ (List.mem_append_left _ (by simp [hr0]))
              have hwt := List.all_eq_true.mp hall _ hmem
              dsimp [isWVar, xVarIdx] at hwt
              have := of_decide_eq_true hwt; omega
            · have hxb' : r'.1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
              have hmem : (⟨xVarIdx r'.1 hxb', true⟩ : Lit (chainNumVars k 1 n false)) ∈
                  xChainClause hk_pos hn_pos r' b := by
                unfold xChainClause aXStepLits
                exact List.mem_append_right _ (List.mem_append_right _ (by simp [hxb']))
              have hwt := List.all_eq_true.mp hall _ hmem
              dsimp [isWVar, xVarIdx] at hwt
              have := of_decide_eq_true hwt; omega
      rcases hrb with rfl | rfl
      · have h1 := hx_ok true hc'; unfold ChainCNF; exact ⟨List.mem_append_right _ h1.1, fun _ => h1.2⟩
      · have h1 := hx_ok false hc'; unfold ChainCNF; exact ⟨List.mem_append_right _ h1.1, fun _ => h1.2⟩
    · unfold xTailClauses at hXt
      split_ifs at hXt with ht
      · simp only [List.mem_singleton] at hXt; subst hXt
        have hxb : m * k - 1 < xVarCount k m hasTail := by
          have hmk : 0 < m * k := Nat.mul_pos hm hk_pos
          unfold xVarCount; rw [ht]; simp only [↓reduceIte]; omega
        have hlo : ¬ (m * k - 1 < i.1 * k) := by
          have := i.2
          have hmk : i.1 * k + k ≤ m * k := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k this
          omega
        have hhi : ¬ (m * k - 1 < i.1 * k + (k - 1)) := by
          have := i.2
          have hmk : i.1 * k + k ≤ m * k := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k this
          omega
        have hnone : clauseRestrictBool ρ [⟨xVarIdx (m * k - 1) hxb, false⟩] = none := by
          rw [clauseRestrict_none_iff]; left
          exact ⟨⟨xVarIdx (m * k - 1) hxb, false⟩, List.mem_singleton.mpr rfl, by
            dsimp only [substLit, ρ]; rw [sigmaRestrict_xVarIdx]; simp [hlo, hhi]⟩
        rw [hnone] at hc'; cases hc'
      · cases hXt

private def listMin? : List Nat → Option Nat
  | [] => none
  | x :: xs =>
      match listMin? xs with
      | none => some x
      | some m => some (Nat.min x m)

private theorem listMin_spec : ∀ {xs : List Nat} {m : Nat},
    listMin? xs = some m → m ∈ xs ∧ ∀ y ∈ xs, m ≤ y
  | [], _, h => by cases h
  | x :: xs, m, h => by
      dsimp only [listMin?] at h
      cases hx : listMin? xs with
      | none =>
          rw [hx] at h; cases h
          have hnil : xs = [] := by
            cases xs with
            | nil => rfl
            | cons hd tl =>
                dsimp only [listMin?] at hx
                cases htl : listMin? tl <;> rw [htl] at hx <;> cases hx
          subst hnil
          exact ⟨List.mem_cons_self, fun y hy => by
            cases hy with | head => exact Nat.le_refl _ | tail _ h => cases h⟩
      | some m' =>
          rw [hx] at h; cases h
          obtain ⟨hm'_mem, hm'_le⟩ := listMin_spec hx
          refine ⟨?_, fun y hy => ?_⟩
          · by_cases hxm : x ≤ m'
            · simp only [Nat.min_eq_left hxm]; exact List.mem_cons_self
            · simp only [Nat.min_eq_right (Nat.le_of_not_le hxm)]
              exact List.mem_cons_of_mem _ hm'_mem
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.min_le_left _ _
            · exact Nat.le_trans (Nat.min_le_right _ _) (hm'_le y hy')

private theorem listMin_eq_none_iff : ∀ {xs : List Nat}, listMin? xs = none ↔ xs = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: xs => by
      dsimp only [listMin?]
      cases hx : listMin? xs <;> simp

private def listMax? : List Nat → Option Nat
  | [] => none
  | x :: xs =>
      match listMax? xs with
      | none => some x
      | some m => some (Nat.max x m)

private theorem listMax_spec : ∀ {xs : List Nat} {m : Nat},
    listMax? xs = some m → m ∈ xs ∧ ∀ y ∈ xs, y ≤ m
  | [], _, h => by cases h
  | x :: xs, m, h => by
      dsimp only [listMax?] at h
      cases hx : listMax? xs with
      | none =>
          rw [hx] at h; cases h
          have hnil : xs = [] := by
            cases xs with
            | nil => rfl
            | cons hd tl =>
                dsimp only [listMax?] at hx
                cases htl : listMax? tl <;> rw [htl] at hx <;> cases hx
          subst hnil
          exact ⟨List.mem_cons_self, fun y hy => by
            cases hy with | head => exact Nat.le_refl _ | tail _ h => cases h⟩
      | some m' =>
          rw [hx] at h; cases h
          obtain ⟨hm'_mem, hm'_le⟩ := listMax_spec hx
          refine ⟨?_, fun y hy => ?_⟩
          · by_cases hxm : m' ≤ x
            · simp only [Nat.max_eq_left hxm]; exact List.mem_cons_self
            · simp only [Nat.max_eq_right (Nat.le_of_not_le hxm)]
              exact List.mem_cons_of_mem _ hm'_mem
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.le_max_left _ _
            · exact Nat.le_trans (hm'_le y hy') (Nat.le_max_right _ _)

private theorem listMax_eq_none_iff : ∀ {xs : List Nat}, listMax? xs = none ↔ xs = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: xs => by
      dsimp only [listMax?]
      cases hx : listMax? xs <;> simp

/-- Representative `X`-variable pair `r(C)` (`minPos?, maxNeg?`) of clause `c` (`[VLFK23]`, eq. 12). -/
def rClauseVars (k m n : Nat) (hasTail : Bool) (c : Clause (chainNumVars k m n hasTail)) :
    Option Nat × Option Nat :=
  let posXs := c.filterMap fun lt =>
    if lt.var.1 < xVarCount k m hasTail && lt.sign then some lt.var.1 else none
  let negXs := c.filterMap fun lt =>
    if lt.var.1 < xVarCount k m hasTail && !lt.sign then some lt.var.1 else none
  (listMin? posXs, listMax? negXs)

/-- Decidable check whether `X`-index `u` lies in active interval `X_i` (`i * k ≤ u < i * k + k - 1`). -/
def inXi (k : Nat) (i u : Nat) : Bool :=
  decide (i * k ≤ u && u < i * k + (k - 1))

/-- Check whether `rClauseVars` of clause `c` intersects active interval `X_i`. -/
def rClauseHasXi (k m n : Nat) (hasTail : Bool) (i : Fin m)
    (c : Clause (chainNumVars k m n hasTail)) : Bool :=
  let (mn?, mx?) := rClauseVars k m n hasTail c
  mn?.any (inXi k i.1) || mx?.any (inXi k i.1)

/-- **`[VLFK23, Lemma 5.7]`:** If `c|_{sigma_i} = some c'` and `r(c)` avoids `X_i`, then `c'` is
supported purely on `W`-variables. -/
theorem lemma_5_7_rClauseVars {k m n : Nat} (hasTail : Bool) (hn : 0 < n)
    (i : Fin m) {c : Clause (chainNumVars k m n hasTail)} {c' : Clause (chainNumVars k 1 n false)}
    (hc' : clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c = some c')
    (hno : rClauseHasXi k m n hasTail i c = false) :
    isWClauseBool isWVar c' = true := by
  unfold rClauseHasXi rClauseVars at hno
  rw [Bool.or_eq_false_iff] at hno
  unfold isWClauseBool
  rw [List.all_eq_true]
  intro lt' hlt'
  obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
  by_cases hx : lt.var.1 < xVarCount k m hasTail
  · exfalso
    have hns : substLit (sigmaRestrict k m n hasTail hn i) lt ≠ .inr true := fun h => by
      rw [h] at hsl; cases hsl
    cases hsg : lt.sign
    · have hlt_in : lt.var.1 ∈ c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && !l.sign then some l.var.1 else none :=
        List.mem_filterMap.mpr ⟨lt, hlt, by simp [hx, hsg]⟩
      cases hmx : listMax? (c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && !l.sign then some l.var.1 else none) with
      | none =>
          rw [listMax_eq_none_iff.mp hmx] at hlt_in; cases hlt_in
      | some mx =>
          obtain ⟨hmx_mem, hmx_le⟩ := listMax_spec hmx
          obtain ⟨lmax, hlmax_c, hlmax_eq⟩ := List.mem_filterMap.mp hmx_mem
          by_cases hcond : (lmax.var.1 < xVarCount k m hasTail && !lmax.sign) = true
          · simp only [hcond, ↓reduceIte] at hlmax_eq
            cases hlmax_eq
            rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
            have hle := hmx_le lt.var.1 hlt_in
            have hmx_not_xi : inXi k i.1 lmax.var.1 = false := by
              have h2 := hno.2; rw [hmx] at h2; exact h2
            have hmax_lt_hi : lmax.var.1 < i.1 * k + (k - 1) := by
              by_contra hge
              have hsub_m : substLit (sigmaRestrict k m n hasTail hn i) lmax = .inr true := by
                have heq : sigmaRestrict k m n hasTail hn i lmax.var =
                    sigmaRestrict k m n hasTail hn i (xVarIdx lmax.var.1 hcond.1) := rfl
                dsimp only [substLit]; rw [heq, sigmaRestrict_xVarIdx]
                by_cases hlo : lmax.var.1 < i.1 * k
                · simp only [hlo, ↓reduceDIte]; omega
                · have hhi : ¬ (lmax.var.1 < i.1 * k + (k - 1)) := hge
                  simp only [hlo, hhi, ↓reduceDIte]; rw [hcond.2]; rfl
              have hbad := clauseRestrict_none_iff.mpr (Or.inl ⟨lmax, hlmax_c, hsub_m⟩)
              rw [hbad] at hc'; cases hc'
            have hmax_lo : lmax.var.1 < i.1 * k := by
              unfold inXi at hmx_not_xi
              rw [decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq,
                decide_eq_true_eq] at hmx_not_xi
              omega
            have hlt_lo : lt.var.1 < i.1 * k := Nat.lt_of_le_of_lt hle hmax_lo
            have heq : sigmaRestrict k m n hasTail hn i lt.var =
                sigmaRestrict k m n hasTail hn i (xVarIdx lt.var.1 hx) := rfl
            dsimp only [substLit] at hsl
            rw [heq, sigmaRestrict_xVarIdx] at hsl
            simp only [hlt_lo, ↓reduceDIte] at hsl
            cases hsl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlmax_eq
            cases hlmax_eq
    · have hlt_in : lt.var.1 ∈ c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && l.sign then some l.var.1 else none :=
        List.mem_filterMap.mpr ⟨lt, hlt, by simp [hx, hsg]⟩
      cases hmn : listMin? (c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && l.sign then some l.var.1 else none) with
      | none =>
          rw [listMin_eq_none_iff.mp hmn] at hlt_in; cases hlt_in
      | some mn =>
          obtain ⟨hmn_mem, hmn_le⟩ := listMin_spec hmn
          obtain ⟨lmin, hlmin_c, hlmin_eq⟩ := List.mem_filterMap.mp hmn_mem
          by_cases hcond : (lmin.var.1 < xVarCount k m hasTail && lmin.sign) = true
          · simp only [hcond, ↓reduceIte] at hlmin_eq
            cases hlmin_eq
            rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hle := hmn_le lt.var.1 hlt_in
            have hmn_not_xi : inXi k i.1 lmin.var.1 = false := by
              have h1 := hno.1; rw [hmn] at h1; exact h1
            have hmin_ge_lo : i.1 * k ≤ lmin.var.1 := by
              by_contra hlt_m
              have hlo : lmin.var.1 < i.1 * k := Nat.lt_of_not_le hlt_m
              have hsub_m : substLit (sigmaRestrict k m n hasTail hn i) lmin = .inr true := by
                have heq : sigmaRestrict k m n hasTail hn i lmin.var =
                    sigmaRestrict k m n hasTail hn i (xVarIdx lmin.var.1 hcond.1) := rfl
                dsimp only [substLit]; rw [heq, sigmaRestrict_xVarIdx]
                simp only [hlo, ↓reduceDIte]; rw [hcond.2]; rfl
              have hbad := clauseRestrict_none_iff.mpr (Or.inl ⟨lmin, hlmin_c, hsub_m⟩)
              rw [hbad] at hc'; cases hc'
            have hmin_hi : i.1 * k + (k - 1) ≤ lmin.var.1 := by
              unfold inXi at hmn_not_xi
              rw [decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq,
                decide_eq_true_eq] at hmn_not_xi
              omega
            have hlt_lo : ¬ (lt.var.1 < i.1 * k) := by omega
            have hlt_hi : ¬ (lt.var.1 < i.1 * k + (k - 1)) := by omega
            have heq : sigmaRestrict k m n hasTail hn i lt.var =
                sigmaRestrict k m n hasTail hn i (xVarIdx lt.var.1 hx) := rfl
            dsimp only [substLit] at hsl
            rw [heq, sigmaRestrict_xVarIdx] at hsl
            simp only [hlt_lo, hlt_hi, ↓reduceDIte] at hsl
            cases hsl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlmin_eq
            cases hlmin_eq
  · have hge : xVarCount k m hasTail ≤ lt.var.1 := Nat.le_of_not_lt hx
    have hj : (lt.var.1 - xVarCount k m hasTail) / n < k := by
      have := lt.var.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    let j : Fin k := ⟨(lt.var.1 - xVarCount k m hasTail) / n, hj⟩
    let q : Fin n := ⟨(lt.var.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ hn⟩
    have hlt_w : lt.var = wVarIdx j q := by
      apply Fin.ext; dsimp [wVarIdx, j, q]
      have hdm := Nat.div_add_mod (lt.var.1 - xVarCount k m hasTail) n
      rw [Nat.mul_comm n _] at hdm; omega
    dsimp only [substLit] at hsl
    rw [hlt_w, sigmaRestrict_wVarIdx] at hsl
    cases hsl
    dsimp [isWVar, wVarIdx]
    exact decide_eq_true (by omega)

/-! ## Section 2: Part Decomposition `inPart` & Overlap Bound (`Lemma 5.8`) -/

/-- Finds the first immediate consumer `s > u` of node `u` in `nodes`. -/
def uniqueSucc? {N : Nat} (nodes : List (ExactDAGNode N)) (u : Nat) : Option Nat :=
  (List.range nodes.length).find? fun s =>
    match nodes[s]? with
    | some (.resolveNode iL iR _ _) => decide (iL = u) || decide (iR = u)
    | _ => false

/-- Indicator `u ∈ psi_i` for resolution nodes in a pruned `W`-only-non-reused derivation (`[VLFK23]`, p. 12). -/
def inPart (k m n : Nat) (hasTail : Bool) (hn : 0 < n)
    (nodes : List (ExactDAGNode (chainNumVars k m n hasTail)))
    (i : Fin m) : Nat → Bool
  | u =>
      match nodes[u]? with
      | some (.resolveNode _ _ piv cl) =>
          if exactNodeDependsX isWVar nodes u then
            if isWVar piv then rClauseHasXi k m n hasTail i cl
            else match sigmaRestrict k m n hasTail hn i piv with
                 | .inl _ => true
                 | .inr _ => false
          else
            match uniqueSucc? nodes u with
            | some s =>
                if _h : u < s ∧ s < nodes.length then inPart k m n hasTail hn nodes i s else false
            | none => false
      | _ => false
termination_by u => nodes.length - u

private theorem uniqueSucc_of_outdegree_le_one {N : Nat} {cnf : CNF N}
    {nodes : List (ExactDAGNode N)} (hv : exactDAGNodesValid cnf nodes)
    {u s : Nat} (hs : s < nodes.length) (hout : exactDAGOutdegree nodes u ≤ 1)
    (huse : match nodes[s]'hs with
            | .axiomNode _ => False
            | .resolveNode iL iR _ _ => iL = u ∨ iR = u) :
    uniqueSucc? nodes u = some s ∧ u < s ∧ s < nodes.length := by
  let pred : Nat → Bool := fun z =>
    match nodes[z]? with
    | some (.resolveNode iL iR _ _) => decide (iL = u) || decide (iR = u)
    | _ => false
  have hps : pred s = true := by
    dsimp only [pred]; rw [List.getElem?_eq_getElem hs]
    cases hnd : nodes[s]'hs with
    | axiomNode _ => rw [hnd] at huse; cases huse
    | resolveNode iL iR _ _ =>
        rw [hnd] at huse
        rcases huse with rfl | rfl <;> simp
  have hus : u < s := by
    have hsv := hv s hs
    cases hnd : nodes[s]'hs with
    | axiomNode _ => rw [hnd] at huse; cases huse
    | resolveNode iL iR _ _ =>
        rw [hnd] at hsv huse
        rcases huse with rfl | rfl <;> omega
  cases hf : uniqueSucc? nodes u with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf s (List.mem_range.mpr hs)
      dsimp only [pred] at hps
      rw [hps] at hnone
      exact hnone rfl
  | some s' =>
      have hs'_mem := List.mem_of_find?_eq_some hf
      have hs'_lt := List.mem_range.mp hs'_mem
      have hs'_p := List.find?_some (p := pred) hf
      have hsame : s' = s := by
        by_contra hne
        let q : ExactDAGNode N → Bool := fun nd => match nd with
          | .axiomNode _ => false
          | .resolveNode iL iR _ _ => decide (iL = u) || decide (iR = u)
        have hnd_s : q (nodes[s]'hs) = true := by
          dsimp only [q]
          cases hnd : nodes[s]'hs with
          | axiomNode _ => rw [hnd] at huse; cases huse
          | resolveNode iL iR _ _ => rw [hnd] at huse; rcases huse with rfl | rfl <;> simp
        have hnd_s' : q (nodes[s']'hs'_lt) = true := by
          dsimp only [q, pred] at hs'_p ⊢
          rw [List.getElem?_eq_getElem hs'_lt] at hs'_p
          cases hnd' : nodes[s']'hs'_lt with
          | axiomNode _ => simp [hnd'] at hs'_p
          | resolveNode _ _ _ _ => simp [hnd'] at hs'_p ⊢; exact hs'_p
        have hsum_ge2 : 2 ≤ exactDAGOutdegree nodes u := by
          have hpair : ∀ (a b : Nat), (ha : a < nodes.length) → (hb : b < nodes.length) → a < b →
              q (nodes[a]'ha) = true → q (nodes[b]'hb) = true → 2 ≤ nodes.countP q := by
            intro a b ha hb hab hqa hqb
            clear hv hout hps hs'_p hnd_s hnd_s' huse pred hf hne hus hs hs'_lt hs'_mem s s'
            induction nodes generalizing a b with
            | nil => cases ha
            | cons x xs ih =>
                rw [List.countP_cons]
                cases a with
                | zero =>
                    cases b with
                    | zero => omega
                    | succ b' =>
                        have hqb' : q (xs[b']'(Nat.lt_of_succ_lt_succ hb)) = true := hqb
                        have hex : 1 ≤ xs.countP q :=
                          Nat.succ_le_of_lt (List.countP_pos_iff.mpr
                            ⟨_, List.getElem_mem (Nat.lt_of_succ_lt_succ hb), hqb'⟩)
                        have hqx : q x = true := hqa
                        rw [hqx]; simp only [↓reduceIte]; exact Nat.succ_le_succ hex
                | succ a' =>
                    cases b with
                    | zero => omega
                    | succ b' =>
                        have h1 := ih a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
                          (Nat.lt_of_succ_lt_succ hab) hqa hqb
                        exact Nat.le_trans h1 (Nat.le_add_right _ _)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpair s' s hs'_lt hs hlt hnd_s' hnd_s
          · exact hpair s s' hs hs'_lt hgt hnd_s hnd_s'
        omega
      subst hsame
      exact ⟨rfl, hus, hs⟩

private theorem lemma_5_8_partCount_at {k m n : Nat} {hasTail : Bool} (hk : 2 ≤ k) (hn : 0 < n)
    (nodes : List (ExactDAGNode (chainNumVars k m n hasTail))) :
    ∀ u, u < nodes.length →
      ((List.finRange m).filter (fun i => inPart k m n hasTail hn nodes i u)).length ≤ 2 := by
  have hstrong : ∀ d u, nodes.length - u ≤ d → u < nodes.length →
      ((List.finRange m).filter (fun i => inPart k m n hasTail hn nodes i u)).length ≤ 2 := by
    intro d
    induction d with
    | zero => intro u hd hu; omega
    | succ d ih =>
        intro u hd hu
        cases hnd : nodes[u]'hu with
        | axiomNode c =>
            have h0 : (List.finRange m).filter (fun i => inPart k m n hasTail hn nodes i u) = [] := by
              rw [List.filter_eq_nil_iff]
              intro i _; rw [inPart, List.getElem?_eq_getElem hu, hnd]; simp
            rw [h0]; exact Nat.zero_le _
        | resolveNode iL iR piv cl =>
            by_cases hdx : exactNodeDependsX isWVar nodes u = true
            · by_cases hwp : isWVar piv = true
              · let mn? := (rClauseVars k m n hasTail cl).1
                let mx? := (rClauseVars k m n hasTail cl).2
                let cand : List (Fin m) :=
                  (match mn? with
                   | none => []
                   | some a => if h : a / k < m then [⟨a / k, h⟩] else []) ++
                  (match mx? with
                   | none => []
                   | some b => if h : b / k < m then [⟨b / k, h⟩] else [])
                have hcand_len : cand.length ≤ 2 := by
                  have hl1 : (match mn? with
                      | none => ([] : List (Fin m))
                      | some a => if h : a / k < m then [⟨a / k, h⟩] else []).length ≤ 1 := by
                    rcases mn? with _ | a <;> [exact Nat.zero_le _; (dsimp only; split_ifs <;> simp)]
                  have hl2 : (match mx? with
                      | none => ([] : List (Fin m))
                      | some b => if h : b / k < m then [⟨b / k, h⟩] else []).length ≤ 1 := by
                    rcases mx? with _ | b <;> [exact Nat.zero_le _; (dsimp only; split_ifs <;> simp)]
                  dsimp only [cand]; rw [List.length_append]; omega
                have hsub : ∀ i ∈ (List.finRange m).filter
                    (fun i => inPart k m n hasTail hn nodes i u), i ∈ cand := by
                  intro i hi
                  have hip := (List.mem_filter.mp hi).2
                  rw [inPart, List.getElem?_eq_getElem hu, hnd] at hip
                  simp only [hdx, hwp, ↓reduceIte] at hip
                  unfold rClauseHasXi at hip
                  dsimp only at hip
                  rw [Bool.or_eq_true] at hip
                  have hdiv_of_inXi : ∀ {u0 : Nat}, inXi k i.1 u0 = true → u0 / k = i.1 := by
                    intro u0 hu0
                    unfold inXi at hu0
                    rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hu0
                    have heq : u0 = (u0 - i.1 * k) + i.1 * k := by omega
                    rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
                  rcases hip with hmn | hmx
                  · cases hq : (rClauseVars k m n hasTail cl).1 with
                    | none => rw [hq] at hmn; cases hmn
                    | some a =>
                        rw [hq] at hmn
                        have hda := hdiv_of_inXi hmn
                        refine List.mem_append_left _ ?_
                        rw [show mn? = some a from hq]
                        dsimp only
                        split_ifs with hlt
                        · exact List.mem_singleton.mpr (Fin.ext hda.symm)
                        · exact absurd (hda ▸ i.2) hlt
                  · cases hq : (rClauseVars k m n hasTail cl).2 with
                    | none => rw [hq] at hmx; cases hmx
                    | some b =>
                        rw [hq] at hmx
                        have hdb := hdiv_of_inXi hmx
                        refine List.mem_append_right _ ?_
                        rw [show mx? = some b from hq]
                        dsimp only
                        split_ifs with hlt
                        · exact List.mem_singleton.mpr (Fin.ext hdb.symm)
                        · exact absurd (hdb ▸ i.2) hlt
                exact Nat.le_trans (nodup_length_le_of_subset _ cand
                  (List.Nodup.filter _ (List.nodup_finRange m)) hsub) hcand_len
              · have hwp_f : isWVar piv = false := Bool.eq_false_iff.mpr hwp
                have hpiv_x : piv.1 < xVarCount k m hasTail := by
                  unfold isWVar at hwp_f; rw [decide_eq_false_iff_not] at hwp_f; omega
                let cand : List (Fin m) :=
                  if h : piv.1 / k < m then [⟨piv.1 / k, h⟩] else []
                have hcand_len : cand.length ≤ 1 := by dsimp [cand]; split_ifs <;> simp
                have hsub : ∀ i ∈ (List.finRange m).filter
                    (fun i => inPart k m n hasTail hn nodes i u), i ∈ cand := by
                  intro i hi
                  have hip := (List.mem_filter.mp hi).2
                  rw [inPart, List.getElem?_eq_getElem hu, hnd] at hip
                  simp only [hdx, hwp_f, ↓reduceIte, Bool.false_eq_true] at hip
                  have hpeq : sigmaRestrict k m n hasTail hn i piv =
                      sigmaRestrict k m n hasTail hn i (xVarIdx piv.1 hpiv_x) := rfl
                  rw [hpeq, sigmaRestrict_xVarIdx] at hip
                  by_cases hlo : piv.1 < i.1 * k
                  · simp only [hlo, ↓reduceDIte] at hip; cases hip
                  · by_cases hhi : piv.1 < i.1 * k + (k - 1)
                    · have hdiv : piv.1 / k = i.1 := by
                        have heq : piv.1 = (piv.1 - i.1 * k) + i.1 * k := by omega
                        rw [heq, Nat.add_mul_div_right _ _ (by omega),
                          Nat.div_eq_of_lt (by omega), Nat.zero_add]
                      dsimp [cand]
                      split_ifs with hlt
                      · exact List.mem_singleton.mpr (Fin.ext hdiv.symm)
                      · exact absurd (hdiv ▸ i.2) hlt
                    · simp only [hlo, hhi, ↓reduceDIte] at hip; cases hip
                exact Nat.le_trans (nodup_length_le_of_subset _ cand
                  (List.Nodup.filter _ (List.nodup_finRange m)) hsub) (by omega)
            · have hdx_f : exactNodeDependsX isWVar nodes u = false := Bool.eq_false_iff.mpr hdx
              cases hs : uniqueSucc? nodes u with
              | none =>
                  have h0 : (List.finRange m).filter (fun i => inPart k m n hasTail hn nodes i u) = [] := by
                    rw [List.filter_eq_nil_iff]; intro i _
                    rw [inPart, List.getElem?_eq_getElem hu, hnd, hs]
                    simp [hdx_f]
                  rw [h0]; exact Nat.zero_le _
              | some s =>
                  by_cases hus : u < s ∧ s < nodes.length
                  · have hfeq : (fun i => inPart k m n hasTail hn nodes i u) =
                        (fun i => inPart k m n hasTail hn nodes i s) := by
                      funext i
                      rw [inPart, List.getElem?_eq_getElem hu, hnd, hs]
                      simp [hdx_f, hus]
                    rw [hfeq]
                    exact ih s (by omega) hus.2
                  · have h0 : (List.finRange m).filter (fun i => inPart k m n hasTail hn nodes i u) = [] := by
                      rw [List.filter_eq_nil_iff]; intro i _
                      rw [inPart, List.getElem?_eq_getElem hu, hnd, hs]
                      simp [hdx_f, hus]
                    rw [h0]; exact Nat.zero_le _
  exact fun u hu => hstrong nodes.length u (by omega) hu

private theorem list_filter_le_of_imp {α : Type} (l : List α) (f g : α → Bool)
    (himp : ∀ a ∈ l, f a = true → g a = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      rw [List.filter_cons, List.filter_cons]
      have iha := ih fun y hy => himp y (List.mem_cons_of_mem _ hy)
      have ha := himp a List.mem_cons_self
      cases hfa : f a <;> cases hga : g a
      · simp [iha]
      · simp; omega
      · exact absurd (ha hfa) (by rw [hga]; decide)
      · simp; omega

private theorem countP_range_filter {α : Type} (xs : List α) (f : Nat → Bool) (q : α → Bool)
    (hf : ∀ u, (hu : u < xs.length) → f u = true → q (xs[u]'hu) = true) :
    ((List.range xs.length).filter f).length ≤ xs.countP q := by
  have hle : ((List.range xs.length).filter f).length ≤
      ((List.range xs.length).filter (fun u =>
        match xs[u]? with | some nd => q nd | none => false)).length := by
    apply list_filter_le_of_imp
    intro u hu hfu
    have hult := List.mem_range.mp hu
    rw [List.getElem?_eq_getElem hult]
    exact hf u hult hfu
  have heq : ((List.range xs.length).filter (fun u =>
      match xs[u]? with | some nd => q nd | none => false)).length = xs.countP q := by
    clear hle hf f
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.countP_cons]
        simp only [List.getElem?_cons_zero]
        by_cases hqx : q x = true
        · simp only [hqx, ↓reduceIte, List.length_cons]
          congr 1
          rw [List.filter_map, List.length_map, ← ih]
          apply congrArg List.length; apply List.filter_congr; intro u _; rfl
        · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
          simp only [hqf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [List.filter_map, List.length_map, ← ih]
          apply congrArg List.length; apply List.filter_congr; intro u _; rfl
  exact Nat.le_trans hle (Nat.le_of_eq heq)

/-- **`[VLFK23, Lemma 5.8]`:** Total number of resolution nodes across all `m` parts `psi_i`
is at most `2 * nodes.countP exactDAGNodeIsResolve`. -/
theorem lemma_5_8_partCount {k m n : Nat} {hasTail : Bool} (hk : 2 ≤ k) (hn : 0 < n)
    (nodes : List (ExactDAGNode (chainNumVars k m n hasTail))) :
    ((List.finRange m).map fun i =>
      ((List.range nodes.length).filter fun u =>
        inPart k m n hasTail hn nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length).sum ≤
      2 * nodes.countP exactDAGNodeIsResolve := by
  let isResU : Nat → Bool := fun u =>
    match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false
  let cell (i : Fin m) (u : Nat) : Nat :=
    if inPart k m n hasTail hn nodes i u && isResU u then 1 else 0
  have hrow : ∀ i : Fin m,
      ((List.range nodes.length).filter fun u => inPart k m n hasTail hn nodes i u && isResU u).length =
      ((List.range nodes.length).map fun u => cell i u).sum := by
    intro i
    induction (List.range nodes.length) with
    | nil => rfl
    | cons u us ih =>
        rw [List.filter_cons, List.map_cons]
        by_cases h : (inPart k m n hasTail hn nodes i u && isResU u) = true
        · simp only [h, ↓reduceIte, List.length_cons, List.sum_cons, ih]
          dsimp only [cell]; simp [h, Nat.add_comm]
        · simp only [h, Bool.false_eq_true, ↓reduceIte, List.sum_cons, ih]
          dsimp only [cell]; simp [h]
  have hcol : ∀ u ∈ List.range nodes.length,
      ((List.finRange m).map fun i => cell i u).sum ≤ if isResU u then 2 else 0 := by
    intro u hu
    have hu_lt := List.mem_range.mp hu
    by_cases hru : isResU u = true
    · simp only [hru, ↓reduceIte]
      have hcnt : ((List.finRange m).map fun i => cell i u).sum =
          ((List.finRange m).filter (fun i => inPart k m n hasTail hn nodes i u)).length := by
        induction (List.finRange m) with
        | nil => rfl
        | cons a as iha =>
            rw [List.map_cons, List.filter_cons, List.sum_cons]
            by_cases ha : inPart k m n hasTail hn nodes a u = true
            · simp only [ha, ↓reduceIte, List.length_cons, iha]
              dsimp only [cell]; simp [hru, ha, Nat.add_comm]
            · simp only [ha, iha]
              dsimp only [cell]; simp [hru, ha]
      rw [hcnt]
      exact lemma_5_8_partCount_at hk hn nodes u hu_lt
    · have hrf : isResU u = false := Bool.eq_false_iff.mpr hru
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      have hz : ((List.finRange m).map fun i => cell i u).sum = 0 := by
        induction (List.finRange m) with
        | nil => rfl
        | cons a as iha =>
            rw [List.map_cons, List.sum_cons, iha]
            dsimp only [cell]
            simp [hrf]
      omega
  have hswap : ∀ (is : List (Fin m)) (us : List Nat),
      (is.map fun i => (us.map fun u => cell i u).sum).sum =
      (us.map fun u => (is.map fun i => cell i u).sum).sum := by
    intro is us
    induction is with
    | nil =>
        have h0s : ∀ ws : List Nat,
            (ws.map fun u => (([] : List (Fin m)).map fun i => cell i u).sum).sum = 0 := by
          intro ws; induction ws with
          | nil => rfl
          | cons w ws ihw => rw [List.map_cons, List.sum_cons, ihw]; rfl
        rw [List.map_nil, List.sum_nil, h0s]
    | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, iha]
        have hadd : ∀ xs : List Nat, (xs.map fun u => cell a u).sum +
            (xs.map fun u => (as.map fun i => cell i u).sum).sum =
            (xs.map fun u => cell a u + (as.map fun i => cell i u).sum).sum := by
          intro xs; induction xs with
          | nil => rfl
          | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
        rw [hadd]
  have hsum_rows :
      ((List.finRange m).map fun i =>
        ((List.range nodes.length).filter fun u => inPart k m n hasTail hn nodes i u && isResU u).length).sum =
      ((List.finRange m).map fun i => (List.range nodes.length |>.map fun u => cell i u).sum).sum := by
    congr 1; exact List.map_congr_left fun i _ => hrow i
  have hsum_cols :
      ((List.range nodes.length).map fun u => ((List.finRange m).map fun i => cell i u).sum).sum ≤
      ((List.range nodes.length).map fun u => if isResU u then 2 else 0).sum := by
    have hmap_le : ∀ (us : List Nat) (f g : Nat → Nat), (∀ u ∈ us, f u ≤ g u) →
        (us.map f).sum ≤ (us.map g).sum := fun us f g h => by
      induction us with
      | nil => exact Nat.le_refl 0
      | cons a as iha =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a List.mem_cons_self) (iha fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact hmap_le _ _ _ hcol
  have h2cnt : ((List.range nodes.length).map fun u => if isResU u then 2 else 0).sum =
      2 * ((List.range nodes.length).filter isResU).length := by
    induction (List.range nodes.length) with
    | nil => rfl
    | cons u us ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        split_ifs <;> (simp [ih]; try omega)
  have hcpr : ((List.range nodes.length).filter isResU).length ≤ nodes.countP exactDAGNodeIsResolve :=
    countP_range_filter nodes isResU exactDAGNodeIsResolve fun u hu hru => by
      dsimp only [isResU] at hru
      rw [List.getElem?_eq_getElem hu] at hru
      exact hru
  rw [hsum_rows, hswap]
  exact Nat.le_trans hsum_cols (h2cnt ▸ Nat.mul_le_mul_left 2 hcpr)

/-! ## Section 3: Syntactic Interval Derivations `eta_i` (`Lemma 5.9`) -/

private theorem sep_clauseSubset_isNonTaut {n : Nat} {c₁ c₂ : Clause n}
    (hsub : ClauseSubset c₁ c₂) (hnt : IsNonTaut c₂) : IsNonTaut c₁ :=
  fun ⟨lt, h1, h2⟩ => hnt ⟨lt, hsub lt h1, hsub (litNeg lt) h2⟩

private theorem sep_clauseRestrict_nonTaut {n n' : Nat} {ρ : Fin n → Sum (Fin n') Bool}
    {c : Clause n} {c' : Clause n'} (hc : clauseRestrictBool ρ c = some c') :
    IsNonTaut c' := by
  intro ⟨lt', h1, h2⟩
  obtain ⟨m1, hm1, hs1⟩ := (mem_clauseRestrict_iff hc lt').mp h1
  obtain ⟨m2, hm2, hs2⟩ := (mem_clauseRestrict_iff hc (litNeg lt')).mp h2
  have hne : clauseRestrictBool ρ c ≠ none := by rw [hc]; simp
  exact (not_congr clauseRestrict_none_iff).mp hne (Or.inr ⟨m1, hm1, m2, hm2, lt', hs1, hs2⟩)

private theorem sep_clauseSubset_isWClause {n : Nat} (isW : Fin n → Bool) {c₁ c₂ : Clause n}
    (hsub : ClauseSubset c₁ c₂) (hW : isWClauseBool isW c₂ = true) : isWClauseBool isW c₁ = true := by
  unfold isWClauseBool at hW ⊢
  rw [List.all_eq_true] at hW ⊢
  exact fun lt hlt => hW lt (hsub lt hlt)

private theorem sep_wBlockCount_mono {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    {c₁ c₂ : Clause (chainNumVars k m n hasTail)} (hsub : ClauseSubset c₁ c₂) :
    wBlockCount k m n hasTail hn c₁ ≤ wBlockCount k m n hasTail hn c₂ := by
  unfold wBlockCount wBlocksOfClause
  apply list_filter_le_of_imp
  intro j _ hj
  rw [List.any_eq_true] at hj ⊢
  obtain ⟨lt, hlt, hl⟩ := hj
  exact ⟨lt, hsub lt hlt, hl⟩

private theorem wBlockCount_sigmaRestrict_le {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {c : Clause (chainNumVars k m n hasTail)} {c' : Clause (chainNumVars k 1 n false)}
    (hc' : clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c = some c') :
    wBlockCount k 1 n false hn c' ≤ wBlockCount k m n hasTail hn c := by
  unfold wBlockCount wBlocksOfClause
  apply list_filter_le_of_imp
  intro j _ hj
  rw [List.any_eq_true] at hj ⊢
  obtain ⟨lt', hlt', hwb'⟩ := hj
  rw [decide_eq_true_eq] at hwb'
  obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
  have hlt_v : ∃ v', sigmaRestrict k m n hasTail hn i lt.var = .inl v' ∧ lt' = ⟨v', lt.sign⟩ := by
    dsimp only [substLit] at hsl
    cases hv : sigmaRestrict k m n hasTail hn i lt.var with
    | inr b => rw [hv] at hsl; cases hsl
    | inl v' => rw [hv] at hsl; exact ⟨v', rfl, (Sum.inl.inj hsl).symm⟩
  obtain ⟨v', hv', rfl⟩ := hlt_v
  have hxw := (sigmaRestrict_isWVar_eq hn i hv').1
  have hlt'_w : isWVar (k := k) (m := 1) (n := n) (hasTail := false) v' = true := by
    unfold wBlockOf? at hwb'
    by_cases hge : xVarCount k 1 false ≤ v'.1
    · dsimp [isWVar]; exact decide_eq_true hge
    · simp only [hge, ↓reduceDIte] at hwb'; cases hwb'
  have hlt_w : isWVar (k := k) (m := m) (n := n) (hasTail := hasTail) lt.var = true := by
    rw [hxw]; exact hlt'_w
  have hge : xVarCount k m hasTail ≤ lt.var.1 := by
    unfold isWVar at hlt_w; exact of_decide_eq_true hlt_w
  have hj0 : (lt.var.1 - xVarCount k m hasTail) / n < k := by
    have := lt.var.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  let j0 : Fin k := ⟨(lt.var.1 - xVarCount k m hasTail) / n, hj0⟩
  let q0 : Fin n := ⟨(lt.var.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ hn⟩
  have hlt_eq : lt.var = wVarIdx j0 q0 := by
    apply Fin.ext; dsimp [wVarIdx, j0, q0]
    have hdm := Nat.div_add_mod (lt.var.1 - xVarCount k m hasTail) n
    rw [Nat.mul_comm n _] at hdm; omega
  have hv'_eq : v' = wVarIdx (k := k) (m := 1) (n := n) (hasTail := false) j0 q0 := by
    rw [hlt_eq, sigmaRestrict_wVarIdx] at hv'; exact (Sum.inl.inj hv').symm
  rw [hv'_eq, wBlockOf_wVarIdx] at hwb'
  have hj_eq : j0 = j := Option.some.inj hwb'
  subst hj_eq
  exact ⟨lt, hlt, decide_eq_true (by rw [hlt_eq, wBlockOf_wVarIdx])⟩

private theorem sep_exactDAGNodesValid_push_axiom {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {c : Clause n} (hc : c ∈ cnf) (hnt : IsNonTaut c) :
    exactDAGNodesValid cnf (nodes ++ [.axiomNode c]) := by
  let ns := nodes ++ [.axiomNode c]
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjlt : j < nodes.length
  · have hj_ns : j < ns.length := by dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    have hget : ns[j]'hj_ns = nodes[j]'hjlt := List.getElem_append_left hjlt
    rw [hget]
    have hs := hv j hjlt
    cases hnd : nodes[j]'hjlt with
    | axiomNode c0 => rw [hnd] at hs; exact hs
    | resolveNode iL iR v0 c0 =>
        rw [hnd] at hs
        obtain ⟨hL, hR, nL, nR, hnL, hnR, hres, hnt0⟩ := hs
        refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hnt0⟩
        · rw [List.getElem?_append_left (Nat.lt_trans hL hjlt)]; exact hnL
        · rw [List.getElem?_append_left (Nat.lt_trans hR hjlt)]; exact hnR
  · have hj_eq : j = nodes.length := by omega
    subst hj_eq
    have hj_ns : nodes.length < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    have hget : ns[nodes.length]'hj_ns = .axiomNode c := by
      dsimp only [ns]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
    rw [hget]
    exact ⟨hc, hnt⟩

private theorem sep_exactDAGNodesValid_push_resolve {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {iL iR : Nat} (hL : iL < nodes.length) (hR : iR < nodes.length)
    {nL nR : ExactDAGNode n} (hnL : nodes[iL]? = some nL) (hnR : nodes[iR]? = some nR)
    {v : Fin n} {c : Clause n} (hres : IsExactResolve nL.clause nR.clause v c)
    (hnt : IsNonTaut c) :
    exactDAGNodesValid cnf (nodes ++ [.resolveNode iL iR v c]) := by
  let ns := nodes ++ [.resolveNode iL iR v c]
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjlt : j < nodes.length
  · have hj_ns : j < ns.length := by dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    have hget : ns[j]'hj_ns = nodes[j]'hjlt :=
      List.getElem_append_left hjlt
    rw [hget]
    have hs := hv j hjlt
    cases hnd : nodes[j]'hjlt with
    | axiomNode c0 => rw [hnd] at hs; exact hs
    | resolveNode aL aR v0 c0 =>
        rw [hnd] at hs
        obtain ⟨haL, haR, pL, pR, hpL, hpR, hres0, hnt0⟩ := hs
        refine ⟨haL, haR, pL, pR, ?_, ?_, hres0, hnt0⟩
        · rw [List.getElem?_append_left (Nat.lt_trans haL hjlt)]; exact hpL
        · rw [List.getElem?_append_left (Nat.lt_trans haR hjlt)]; exact hpR
  · have hj_eq : j = nodes.length := by omega
    subst hj_eq
    have hj_ns : nodes.length < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    have hget : ns[nodes.length]'hj_ns =
        .resolveNode iL iR v c := by
      dsimp only [ns]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
    rw [hget]
    refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hnt⟩
    · rw [List.getElem?_append_left hL]; exact hnL
    · rw [List.getElem?_append_left hR]; exact hnR

private theorem sep_depX_push_axiom {n : Nat} (isW : Fin n → Bool)
    (nodes : List (ExactDAGNode n)) (cl : Clause n) :
    exactNodeDependsX isW (nodes ++ [.axiomNode cl]) nodes.length = !(isWClauseBool isW cl) := by
  let ns := nodes ++ [.axiomNode cl]
  have hget : ns[nodes.length]? = some (.axiomNode cl) := by
    dsimp only [ns]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  exact exactNodeDependsX_axiom isW ns hget

private theorem sep_depX_push_resolve {n : Nat} (isW : Fin n → Bool)
    (nodes : List (ExactDAGNode n)) {iL iR : Nat} (v : Fin n) (cl : Clause n)
    (hL : iL < nodes.length) (hR : iR < nodes.length) :
    exactNodeDependsX isW (nodes ++ [.resolveNode iL iR v cl]) nodes.length =
      (exactNodeDependsX isW nodes iL || exactNodeDependsX isW nodes iR) := by
  let ns := nodes ++ [.resolveNode iL iR v cl]
  have hget : ns[nodes.length]? = some (.resolveNode iL iR v cl) := by
    dsimp only [ns]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [exactNodeDependsX_resolve isW ns hget hL hR,
    exactNodeDependsX_push isW nodes _ hL, exactNodeDependsX_push isW nodes _ hR]

private theorem sep_chainCNF_noDepX_isWClause {n : Nat} (isW : Fin n → Bool) {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes) :
    ∀ j, (hj : j < nodes.length) → exactNodeDependsX isW nodes j = false →
      isWClauseBool isW (nodes[j]'hj).clause = true := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj hdx
      have hs := hv j hj
      cases hnd : nodes[j]'hj with
      | axiomNode c =>
          have hq : nodes[j]? = some (.axiomNode c) := by rw [List.getElem?_eq_getElem hj, hnd]
          rw [exactNodeDependsX_axiom isW nodes hq, Bool.not_eq_false'] at hdx
          exact hdx
      | resolveNode iL iR v c =>
          rw [hnd] at hs
          obtain ⟨hLi, hRi, nL, nR, hnL, hnR, hres, _⟩ := hs
          have hq : nodes[j]? = some (.resolveNode iL iR v c) := by
            rw [List.getElem?_eq_getElem hj, hnd]
          rw [exactNodeDependsX_resolve isW nodes hq hLi hRi, Bool.or_eq_false_iff] at hdx
          have hiL_lt : iL < nodes.length := Nat.lt_trans hLi hj
          have hiR_lt : iR < nodes.length := Nat.lt_trans hRi hj
          have hnL_eq : nodes[iL]'hiL_lt = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
          have hnR_eq : nodes[iR]'hiR_lt = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
          have hWL := ih iL hLi hiL_lt hdx.1
          have hWR := ih iR hRi hiR_lt hdx.2
          rw [hnL_eq] at hWL; rw [hnR_eq] at hWR
          unfold isWClauseBool at hWL hWR ⊢
          rw [List.all_eq_true] at hWL hWR ⊢
          intro lt hlt
          rcases (hres.2.2 lt).mp hlt with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hWL lt h1
          · exact hWR lt h2

private theorem sep_sigmaRestrict_w_clause {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {c : Clause (chainNumVars k m n hasTail)}
    (hW : isWClauseBool isWVar c = true) (hnt : IsNonTaut c) :
    ∃ c' : Clause (chainNumVars k 1 n false),
      clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c = some c' ∧
      isWClauseBool isWVar c' = true ∧
      (∀ lt ∈ c, ∃ v', sigmaRestrict k m n hasTail hn i lt.var = .inl v' ∧
        isWVar v' = true ∧ ⟨v', lt.sign⟩ ∈ c') := by
  let ρ := sigmaRestrict k m n hasTail hn i
  have hmap_w : ∀ lt ∈ c, ∃ v', ρ lt.var = .inl v' ∧ isWVar v' = true ∧
      substLit ρ lt = .inl ⟨v', lt.sign⟩ := by
    intro lt hlt
    have hwl := (List.all_eq_true.mp hW) lt hlt
    have hge : xVarCount k m hasTail ≤ lt.var.1 := of_decide_eq_true hwl
    have hj0 : (lt.var.1 - xVarCount k m hasTail) / n < k := by
      have := lt.var.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    let j0 : Fin k := ⟨(lt.var.1 - xVarCount k m hasTail) / n, hj0⟩
    let q0 : Fin n := ⟨(lt.var.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ hn⟩
    have hlt_eq : lt.var = wVarIdx j0 q0 := by
      apply Fin.ext; dsimp [wVarIdx, j0, q0]
      have hdm := Nat.div_add_mod (lt.var.1 - xVarCount k m hasTail) n
      rw [Nat.mul_comm n _] at hdm; omega
    let v' : Fin (chainNumVars k 1 n false) :=
      wVarIdx (k := k) (m := 1) (n := n) (hasTail := false) j0 q0
    have hv' : ρ lt.var = .inl v' := by dsimp [ρ, v']; rw [hlt_eq, sigmaRestrict_wVarIdx]
    have hwv' : isWVar v' = true := by dsimp [isWVar, v', wVarIdx]; exact decide_eq_true (by omega)
    refine ⟨v', hv', hwv', ?_⟩
    dsimp only [substLit]; rw [hv']
  have hnot_none : clauseRestrictBool ρ c ≠ none := by
    intro hn_eq
    rcases clauseRestrict_none_iff.mp hn_eq with ⟨lt, hlt, hsat⟩ | ⟨lt₁, h1, lt₂, h2, lt', hs1, hs2⟩
    · obtain ⟨v', _, _, hs⟩ := hmap_w lt hlt
      rw [hs] at hsat; cases hsat
    · obtain ⟨v₁, hv1, _, hs1'⟩ := hmap_w lt₁ h1
      obtain ⟨v₂, hv2, _, hs2'⟩ := hmap_w lt₂ h2
      rw [hs1'] at hs1; rw [hs2'] at hs2
      have hv2_eq : ρ lt₂.var = .inl v₁ := by
        have h1e := Sum.inl.inj hs1
        have h2e := Sum.inl.inj hs2
        have hvv : v₂ = v₁ := by
          have := congrArg Lit.var (h2e.trans (congrArg litNeg h1e).symm)
          dsimp [litNeg] at this; exact this
        rw [hv2, hvv]
      have hvar_eq := ((sigmaRestrict_isWVar_eq hn i hv1).2 lt₂.var hv2_eq).symm
      have hsgn_eq : lt₂.sign = !lt₁.sign := by
        have := congrArg Lit.sign ((Sum.inl.inj hs2).trans (congrArg litNeg (Sum.inl.inj hs1)).symm)
        dsimp [litNeg] at this; exact this
      have hlt2_eq : lt₂ = litNeg lt₁ := by
        rcases lt₁ with ⟨v, sg⟩; rcases lt₂ with ⟨v', sg'⟩
        dsimp at hvar_eq hsgn_eq; subst hvar_eq hsgn_eq; rfl
      rw [hlt2_eq] at h2
      exact hnt ⟨lt₁, h1, h2⟩
  cases hc_res : clauseRestrictBool ρ c with
  | none => exact absurd hc_res hnot_none
  | some c' =>
      refine ⟨c', rfl, ?_, fun lt hlt => ?_⟩
      · unfold isWClauseBool; rw [List.all_eq_true]; intro lt' hlt'
        obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc_res lt').mp hlt'
        obtain ⟨v', _, hwv', hs⟩ := hmap_w lt hlt
        rw [hs] at hsl; cases hsl; exact hwv'
      · obtain ⟨v', hv', hwv', hs⟩ := hmap_w lt hlt
        exact ⟨v', hv', hwv', (mem_clauseRestrict_iff hc_res _).mpr ⟨lt, hlt, hs⟩⟩

private theorem sep_clauseRestrict_no_cancel_inj {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {c₁ c₂ c : Clause (chainNumVars k m n hasTail)}
    {p : Fin (chainNumVars k m n hasTail)} {p' : Fin (chainNumVars k 1 n false)}
    (hres : IsExactResolve c₁ c₂ p c) (hnt1 : IsNonTaut c₁) (hnt2 : IsNonTaut c₂)
    (hp : sigmaRestrict k m n hasTail hn i p = .inl p')
    {c' : Clause (chainNumVars k 1 n false)}
    (hc : clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c = some c') :
    (∃ c₁', clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c₁ = some c₁') ∧
    (∃ c₂', clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c₂ = some c₂') := by
  have hp_inj := (sigmaRestrict_isWVar_eq hn i hp).2
  have hn1 : clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c₁ ≠ none := fun h => by
    have hbad := subst_survive_no_cancel_when_piv_inj (sigmaRestrict k m n hasTail hn i) true
      (fun lt hl hne => (hres.2.2 lt).mpr (Or.inl ⟨hl, hne⟩)) hres.1 hnt1 hp hp_inj h
    rw [hbad] at hc; cases hc
  have hn2 : clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c₂ ≠ none := fun h => by
    have hbad := subst_survive_no_cancel_when_piv_inj (sigmaRestrict k m n hasTail hn i) false
      (fun lt hr hne => (hres.2.2 lt).mpr (Or.inr ⟨hr, hne⟩)) hres.2.1 hnt2 hp hp_inj h
    rw [hbad] at hc; cases hc
  constructor
  · cases h1 : clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c₁ with
    | none => exact absurd h1 hn1
    | some c₁' => exact ⟨c₁', rfl⟩
  · cases h2 : clauseRestrictBool (sigmaRestrict k m n hasTail hn i) c₂ with
    | none => exact absurd h2 hn2
    | some c₂' => exact ⟨c₂', rfl⟩

private structure PartState (k n : Nat) where
  pNodes : List (ExactDAGNode (chainNumVars k 1 n false))
  mapNode : List (Option Nat)
  done : Option Nat

private def partStep (k m n : Nat) (hasTail : Bool) (hn : 0 < n) (i : Fin m)
    (nodes : List (ExactDAGNode (chainNumVars k m n hasTail)))
    (u : Nat) (st : PartState k n) : PartState k n :=
  if st.done.isSome then
    ⟨st.pNodes, st.mapNode ++ [none], st.done⟩
  else
    let σ := sigmaRestrict k m n hasTail hn i
    match nodes[u]? with
    | none => ⟨st.pNodes, st.mapNode ++ [none], st.done⟩
    | some (.axiomNode c) =>
        match clauseRestrictBool σ c with
        | none => ⟨st.pNodes, st.mapNode ++ [none], st.done⟩
        | some c' =>
            let idx := st.pNodes.length
            ⟨st.pNodes ++ [.axiomNode c'], st.mapNode ++ [some idx], none⟩
    | some (.resolveNode iL iR piv cl) =>
        if exactNodeDependsX isWVar nodes u = false then
          if inPart k m n hasTail hn nodes i u then
            match st.mapNode[iL]?.join, st.mapNode[iR]?.join, σ piv with
            | some iL', some iR', .inl piv' =>
                match st.pNodes[iL']?, st.pNodes[iR']? with
                | some nL', some nR' =>
                    let newC := exactResolve nL'.clause nR'.clause piv'
                    let idx := st.pNodes.length
                    ⟨st.pNodes ++ [.resolveNode iL' iR' piv' newC], st.mapNode ++ [some idx], none⟩
                | _, _ => ⟨st.pNodes, st.mapNode ++ [none], none⟩
            | _, _, _ => ⟨st.pNodes, st.mapNode ++ [none], none⟩
          else
            ⟨st.pNodes, st.mapNode ++ [none], none⟩
        else
          match clauseRestrictBool σ cl with
          | none => ⟨st.pNodes, st.mapNode ++ [none], none⟩
          | some _c' =>
              match σ piv with
              | .inr true => ⟨st.pNodes, st.mapNode ++ [st.mapNode[iR]?.join], none⟩
              | .inr false => ⟨st.pNodes, st.mapNode ++ [st.mapNode[iL]?.join], none⟩
              | .inl piv' =>
                  if inPart k m n hasTail hn nodes i u then
                    match st.mapNode[iL]?.join, st.mapNode[iR]?.join with
                    | some iL', some iR' =>
                        match st.pNodes[iL']?, st.pNodes[iR']? with
                        | some nL', some nR' =>
                            if !memBool ⟨piv', true⟩ nL'.clause then
                              ⟨st.pNodes, st.mapNode ++ [some iL'], none⟩
                            else if !memBool ⟨piv', false⟩ nR'.clause then
                              ⟨st.pNodes, st.mapNode ++ [some iR'], none⟩
                            else
                              let newC := exactResolve nL'.clause nR'.clause piv'
                              let pNodes' := st.pNodes ++ [.resolveNode iL' iR' piv' newC]
                              let idx := st.pNodes.length
                              let done' :=
                                if exactNodeDependsX isWVar pNodes' idx &&
                                   isWClauseBool isWVar newC then some idx else none
                              ⟨pNodes', st.mapNode ++ [some idx], done'⟩
                        | _, _ => ⟨st.pNodes, st.mapNode ++ [none], none⟩
                    | _, _ => ⟨st.pNodes, st.mapNode ++ [none], none⟩
                  else
                    ⟨st.pNodes, st.mapNode ++ [none], none⟩

private def partRun (k m n : Nat) (hasTail : Bool) (hn : 0 < n) (i : Fin m)
    (nodes : List (ExactDAGNode (chainNumVars k m n hasTail))) :
    Nat → PartState k n
  | 0 => ⟨[], [], none⟩
  | s + 1 => partStep k m n hasTail hn i nodes s (partRun k m n hasTail hn i nodes s)

private structure PartInv {k m n : Nat} {hasTail : Bool} (hk : 2 ≤ k) (hm : 0 < m) (hn : 2 ≤ n)
    (i : Fin m) (nodes : List (ExactDAGNode (chainNumVars k m n hasTail)))
    (s : Nat) (st : PartState k n) : Prop where
  map_len : st.mapNode.length = s
  valid : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) st.pNodes
  res_bound : st.pNodes.countP exactDAGNodeIsResolve ≤
    ((List.range s).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
      match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length
  node_src : ∀ idx, (hidx : idx < st.pNodes.length) →
    ∃ u < s, ∃ hu : u < nodes.length, ∃ c',
      clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i) (nodes[u]'hu).clause = some c' ∧
      ClauseSubset (st.pNodes[idx]'hidx).clause c'
  done_spec : match st.done with
    | some t =>
        ∃ ht : t < st.pNodes.length,
          isWClauseBool isWVar (st.pNodes[t]'ht).clause = true ∧
          exactNodeDependsX isWVar st.pNodes t = true
    | none =>
        (∀ idx, (hidx : idx < st.pNodes.length) →
          exactNodeDependsX isWVar st.pNodes idx = true →
          isWClauseBool isWVar (st.pNodes[idx]'hidx).clause = false) ∧
        (∀ u < s, ∀ hu : u < nodes.length,
          (exactNodeDependsX isWVar nodes u = false →
            (inPart k m n hasTail (by omega) nodes i u = true ∨
              ∃ c, nodes[u]? = some (.axiomNode c)) →
            ∃ idx, ∃ hidx : idx < st.pNodes.length,
              st.mapNode[u]? = some (some idx) ∧
              exactNodeDependsX isWVar st.pNodes idx = false ∧
              ∀ c', clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i)
                  (nodes[u]'hu).clause = some c' →
                ClauseEquiv (st.pNodes[idx]'hidx).clause c') ∧
          (exactNodeDependsX isWVar nodes u = true →
            ∀ c', clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i)
                (nodes[u]'hu).clause = some c' →
              ∃ idx, ∃ hidx : idx < st.pNodes.length,
                st.mapNode[u]? = some (some idx) ∧
                exactNodeDependsX isWVar st.pNodes idx = true ∧
                ClauseSubset (st.pNodes[idx]'hidx).clause c'))

private theorem sep_clauseEquiv_resolve {n : Nat} {a a' b b' c' : Clause n} {p : Fin n}
    (h1 : ClauseEquiv a a') (h2 : ClauseEquiv b b')
    (hc : ClauseSubset (exactResolve a b p) c')
    (hc_rev : ∀ lt ∈ c', (lt ∈ a' ∧ lt ≠ ⟨p, true⟩) ∨ (lt ∈ b' ∧ lt ≠ ⟨p, false⟩)) :
    ClauseEquiv (exactResolve a b p) c' := by
  intro lt
  refine ⟨hc lt, fun hlt => ?_⟩
  rw [mem_exactResolve]
  rcases hc_rev lt hlt with ⟨h, hne⟩ | ⟨h, hne⟩
  · exact Or.inl ⟨(h1 lt).mpr h, hne⟩
  · exact Or.inr ⟨(h2 lt).mpr h, hne⟩

private theorem partStep_keep_inv {k m n : Nat} {hasTail : Bool} {hk : 2 ≤ k} {hm : 0 < m}
    {hn : 2 ≤ n} {i : Fin m} {nodes : List (ExactDAGNode (chainNumVars k m n hasTail))}
    {s : Nat} (hs : s ≤ nodes.length) {st : PartState k n}
    (inv : PartInv hk hm hn i nodes s st) (entry : Option Nat)
    (hres : ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
      st.pNodes.countP exactDAGNodeIsResolve)
    (hdone : st.done = none →
      (∀ hu : s < nodes.length,
        (exactNodeDependsX isWVar nodes s = false →
          (inPart k m n hasTail (by omega) nodes i s = true ∨
            ∃ c, nodes[s]? = some (.axiomNode c)) →
          ∃ idx, ∃ hidx : idx < st.pNodes.length,
            entry = some idx ∧
            exactNodeDependsX isWVar st.pNodes idx = false ∧
            ∀ c', clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i)
                (nodes[s]'hu).clause = some c' →
              ClauseEquiv (st.pNodes[idx]'hidx).clause c') ∧
        (exactNodeDependsX isWVar nodes s = true →
          ∀ c', clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i)
              (nodes[s]'hu).clause = some c' →
            ∃ idx, ∃ hidx : idx < st.pNodes.length,
              entry = some idx ∧
              exactNodeDependsX isWVar st.pNodes idx = true ∧
              ClauseSubset (st.pNodes[idx]'hidx).clause c'))) :
    PartInv hk hm hn i nodes (s + 1) ⟨st.pNodes, st.mapNode ++ [entry], st.done⟩ where
  map_len := by simp [inv.map_len]
  valid := inv.valid
  res_bound := hres
  node_src := fun idx hidx => by
    obtain ⟨u, hus, hu, c', hc', hsub⟩ := inv.node_src idx hidx
    exact ⟨u, Nat.lt_succ_of_lt hus, hu, c', hc', hsub⟩
  done_spec := by
    cases hd : st.done with
    | some t =>
        have hd' := inv.done_spec
        rw [hd] at hd'
        exact hd'
    | none =>
        have hd' := inv.done_spec
        rw [hd] at hd'
        refine ⟨hd'.1, fun u hus hu => ?_⟩
        let m' := st.mapNode ++ [entry]
        by_cases hus_lt : u < s
        · have hget : m'[u]? = st.mapNode[u]? :=
            List.getElem?_append_left (by rw [inv.map_len]; exact hus_lt)
          rw [hget]
          exact hd'.2 u hus_lt hu
        · have hue : u = s := by omega
          subst hue
          have hget : m'[u]? = some entry := by
            dsimp only [m']
            rw [List.getElem?_append_right (by rw [inv.map_len]),
              inv.map_len, Nat.sub_self]
            rfl
          dsimp only
          dsimp only [m'] at hget
          simp only [hget, Option.some.injEq]
          exact hdone hd hu

private theorem partStep_keep_inv_none {k m n : Nat} {hasTail : Bool} {hk : 2 ≤ k} {hm : 0 < m}
    {hn : 2 ≤ n} {i : Fin m} {nodes : List (ExactDAGNode (chainNumVars k m n hasTail))}
    {s : Nat} (hs : s ≤ nodes.length) {st : PartState k n}
    (inv : PartInv hk hm hn i nodes s st) (hd : st.done = none) (entry : Option Nat)
    (hres : ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
      st.pNodes.countP exactDAGNodeIsResolve)
    (hdone : ∀ hu : s < nodes.length,
      (exactNodeDependsX isWVar nodes s = false →
        (inPart k m n hasTail (by omega) nodes i s = true ∨
          ∃ c, nodes[s]? = some (.axiomNode c)) →
        ∃ idx, ∃ hidx : idx < st.pNodes.length,
          entry = some idx ∧
          exactNodeDependsX isWVar st.pNodes idx = false ∧
          ∀ c', clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i)
              (nodes[s]'hu).clause = some c' →
            ClauseEquiv (st.pNodes[idx]'hidx).clause c') ∧
      (exactNodeDependsX isWVar nodes s = true →
        ∀ c', clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i)
            (nodes[s]'hu).clause = some c' →
          ∃ idx, ∃ hidx : idx < st.pNodes.length,
            entry = some idx ∧
            exactNodeDependsX isWVar st.pNodes idx = true ∧
            ClauseSubset (st.pNodes[idx]'hidx).clause c')) :
    PartInv hk hm hn i nodes (s + 1) ⟨st.pNodes, st.mapNode ++ [entry], none⟩ := by
  have hp := partStep_keep_inv hs inv entry hres (fun _ => hdone)
  rwa [hd] at hp

private theorem range_filter_succ_ge {p : Nat → Bool} (s : Nat) :
    ((List.range s).filter p).length ≤ ((List.range (s + 1)).filter p).length := by
  rw [List.range_succ, List.filter_append]
  rw [List.length_append]
  exact Nat.le_add_right _ _

private theorem range_filter_succ_eq_add_one {p : Nat → Bool} (s : Nat) (hps : p s = true) :
    ((List.range (s + 1)).filter p).length = ((List.range s).filter p).length + 1 := by
  rw [List.range_succ, List.filter_append, List.filter_cons, hps]
  simp [List.length_append]

private theorem partStep_step_inv {k m n : Nat} {hasTail : Bool} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 2 ≤ n) (i : Fin m)
    {nodes : List (ExactDAGNode (chainNumVars k m n hasTail))}
    (hv : exactDAGNodesValid (ChainCNF k m n (by omega) hm (by omega) hasTail) nodes)
    (hwout : ∀ u, (hu : u < nodes.length) →
      isWClauseBool isWVar (nodes[u]'hu).clause = true →
      (∃ iL iR v c, nodes[u] = .resolveNode iL iR v c) → exactDAGOutdegree nodes u ≤ 1)
    (s : Nat) (hs : s < nodes.length) (st : PartState k n)
    (inv : PartInv hk hm hn i nodes s st) :
    PartInv hk hm hn i nodes (s + 1) (partStep k m n hasTail (by omega) i nodes s st) := by
  let σ := sigmaRestrict k m n hasTail (by omega) i
  unfold partStep
  cases hd : st.done with
  | some t =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hres_ge : ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
          match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
          st.pNodes.countP exactDAGNodeIsResolve :=
        Nat.le_trans inv.res_bound (range_filter_succ_ge s)
      have hkp := partStep_keep_inv (Nat.le_of_lt hs) inv none hres_ge (fun h => by rw [hd] at h; cases h)
      simpa [hd] using hkp
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hd_inv := inv.done_spec
      rw [hd] at hd_inv
      have hget_s : nodes[s]? = some (nodes[s]'hs) := List.getElem?_eq_getElem hs
      have hs_v := hv s hs
      cases hnd : nodes[s]'hs with
      | axiomNode c =>
          rw [hget_s, hnd]
          dsimp only
          rw [hnd] at hs_v
          cases hcr : clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i) c with
          | none =>
              have hnone_res : ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
                  match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                  st.pNodes.countP exactDAGNodeIsResolve :=
                Nat.le_trans inv.res_bound (range_filter_succ_ge s)
              refine partStep_keep_inv_none (Nat.le_of_lt hs) inv hd none hnone_res fun hu => ?_
              refine ⟨fun hdx _ => ?_, fun hdx c' hc' => ?_⟩
              · exfalso
                have hw := sep_chainCNF_noDepX_isWClause isWVar hv s hu hdx
                obtain ⟨c', hc', _⟩ := sep_sigmaRestrict_w_clause (by omega) i hw (by rw [hnd]; exact hs_v.2)
                have hc_s : (nodes[s]'hu).clause = c := by rw [hnd]; rfl
                rw [hc_s] at hc'; rw [hc'] at hcr; cases hcr
              · have hc_s : (nodes[s]'hu).clause = c := by rw [hnd]; rfl
                rw [hc_s, hcr] at hc'; cases hc'
          | some c' =>
              have hax_spec := sigmaRestrict_axiom_spec hk hm hn hasTail i hs_v.1 hcr
              have hnt' := sep_clauseRestrict_nonTaut hcr
              let pNodes' := st.pNodes ++ [.axiomNode c']
              let idx := st.pNodes.length
              have hplen : pNodes'.length = idx + 1 := by dsimp [pNodes', idx]; simp
              have hidx_lt : idx < pNodes'.length := by omega
              have hv' : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) pNodes' :=
                sep_exactDAGNodesValid_push_axiom inv.valid hax_spec.1 hnt'
              have hres' : pNodes'.countP exactDAGNodeIsResolve ≤
                  ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
                    match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length := by
                dsimp only [pNodes']
                rw [List.countP_append, List.countP_singleton]
                exact Nat.le_trans inv.res_bound (range_filter_succ_ge s)
              have hdep_idx : exactNodeDependsX isWVar pNodes' idx = !(isWClauseBool isWVar c') :=
                sep_depX_push_axiom isWVar st.pNodes c'
              have hget_idx : pNodes'[idx]'hidx_lt = .axiomNode c' := by
                dsimp only [pNodes', idx]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
              dsimp only
              dsimp only [pNodes'] at hget_idx
              refine ⟨by simp [inv.map_len], hv', hres', ?_, ?_⟩
              · intro j hj
                by_cases hjlt : j < st.pNodes.length
                · obtain ⟨u, hus, hu, c0, hc0, hsub0⟩ := inv.node_src j hjlt
                  have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                  rw [hge]
                  exact ⟨u, Nat.lt_succ_of_lt hus, hu, c0, hc0, hsub0⟩
                · have hje : j = idx := by
                    try dsimp only [pNodes'] at hj
                    rw [List.length_append, List.length_singleton] at hj
                    dsimp only [idx]; omega
                  subst hje
                  rw [hget_idx]
                  exact ⟨s, Nat.lt_succ_self s, hs, c', by rw [hnd]; exact hcr, fun lt h => h⟩
              · dsimp only
                refine ⟨fun j hj hdxj => ?_, fun u hus hu => ?_⟩
                · by_cases hjlt : j < st.pNodes.length
                  · rw [exactNodeDependsX_push isWVar st.pNodes (.axiomNode c') hjlt] at hdxj
                    have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                    rw [hge]
                    exact hd_inv.1 j hjlt hdxj
                  · have hje : j = idx := by
                      try dsimp only [pNodes'] at hj
                      rw [List.length_append, List.length_singleton] at hj
                      dsimp only [idx]; omega
                    subst hje
                    rw [hdep_idx, Bool.not_eq_true'] at hdxj
                    rw [hget_idx]
                    exact hdxj
                · by_cases hus_lt : u < s
                  · rw [List.getElem?_append_left (by rw [inv.map_len]; exact hus_lt)]
                    have hprev := hd_inv.2 u hus_lt hu
                    refine ⟨fun hdx hu_cond => ?_, fun hdx c0 hc0 => ?_⟩
                    · obtain ⟨j, hjlt, hmap, hdxj, heqv⟩ := hprev.1 hdx hu_cond
                      have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                      have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                      refine ⟨j, hj', hmap, ?_, ?_⟩
                      · rw [exactNodeDependsX_push isWVar st.pNodes (.axiomNode c') hjlt]; exact hdxj
                      · intro c1 hc1; rw [hge]; exact heqv c1 hc1
                    · obtain ⟨j, hjlt, hmap, hdxj, hsub⟩ := hprev.2 hdx c0 hc0
                      have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                      have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                      refine ⟨j, hj', hmap, ?_, ?_⟩
                      · rw [exactNodeDependsX_push isWVar st.pNodes (.axiomNode c') hjlt]; exact hdxj
                      · rw [hge]; exact hsub
                  · have hue : u = s := by omega
                    subst hue
                    let m' := st.mapNode ++ [some idx]
                    have hget_map : m'[u]? = some (some idx) := by
                      dsimp only [m']
                      rw [List.getElem?_append_right (by rw [inv.map_len]),
                        inv.map_len, Nat.sub_self]; rfl
                    change match m'[u]? with | _ => _
                    rw [hget_map]
                    refine ⟨fun hdx _ => ?_, fun hdx c0 hc0 => ?_⟩
                    · have hw : isWClauseBool isWVar c = true := by
                        have := sep_chainCNF_noDepX_isWClause isWVar hv u hu hdx
                        rw [hnd] at this; exact this
                      obtain ⟨c'', hc'', hw'', _⟩ := sep_sigmaRestrict_w_clause (by omega) i hw hs_v.2
                      have hc''_eq : c'' = c' := Option.some.inj (hc''.symm.trans hcr)
                      subst hc''_eq
                      refine ⟨idx, hidx_lt, rfl, ?_, fun c1 hc1 => ?_⟩
                      · rw [hdep_idx, hw'']; rfl
                      · have hc1' : c1 = c'' := Option.some.inj (by rw [hnd] at hc1; exact hc1.symm.trans hcr)
                        subst hc1'; rw [hget_idx]; exact fun lt => Iff.rfl
                    · have hnw : isWClauseBool isWVar c = false := by
                        have hq : nodes[u]? = some (.axiomNode c) := by rw [hget_s, hnd]
                        rw [exactNodeDependsX_axiom isWVar nodes hq, Bool.not_eq_true'] at hdx
                        exact hdx
                      have hnw' := hax_spec.2 hnw
                      refine ⟨idx, hidx_lt, rfl, ?_, ?_⟩
                      · rw [hdep_idx, hnw']; rfl
                      · have hc0_eq : c0 = c' := Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq; rw [hget_idx]; exact fun lt h => h
      | resolveNode iL iR piv cl =>
          rw [hget_s, hnd]
          dsimp only
          rw [hnd] at hs_v
          obtain ⟨hLs, hRs, nL, nR, hnL, hnR, hres, hnt⟩ := hs_v
          have hiL_lt : iL < nodes.length := Nat.lt_trans hLs hs
          have hiR_lt : iR < nodes.length := Nat.lt_trans hRs hs
          have hq_s : nodes[s]? = some (.resolveNode iL iR piv cl) := by rw [hget_s, hnd]
          have hnL_eq : nodes[iL]'hiL_lt = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
          have hnR_eq : nodes[iR]'hiR_lt = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
          have hntL : IsNonTaut nL.clause := by
            rw [← hnL_eq]; exact exactDAGNodesValid_isNonTaut hv hiL_lt
          have hntR : IsNonTaut nR.clause := by
            rw [← hnR_eq]; exact exactDAGNodesValid_isNonTaut hv hiR_lt
          by_cases hdx : exactNodeDependsX isWVar nodes s = false
          · simp only [hdx, ↓reduceIte]
            have hdx_LR : exactNodeDependsX isWVar nodes iL = false ∧
                exactNodeDependsX isWVar nodes iR = false := by
              rw [exactNodeDependsX_resolve isWVar nodes hq_s hLs hRs, Bool.or_eq_false_iff] at hdx
              exact hdx
            have hw_L : isWClauseBool isWVar nL.clause = true := by
              have := sep_chainCNF_noDepX_isWClause isWVar hv iL hiL_lt hdx_LR.1
              rw [hnL_eq] at this; exact this
            have hw_R : isWClauseBool isWVar nR.clause = true := by
              have := sep_chainCNF_noDepX_isWClause isWVar hv iR hiR_lt hdx_LR.2
              rw [hnR_eq] at this; exact this
            have hpiv_w : isWVar piv = true := (List.all_eq_true.mp hw_L) ⟨piv, true⟩ hres.1
            have hpiv_map : ∃ piv', σ piv = .inl piv' ∧ isWVar piv' = true := by
              have hge : xVarCount k m hasTail ≤ piv.1 := of_decide_eq_true hpiv_w
              have hj0 : (piv.1 - xVarCount k m hasTail) / n < k := by
                have := piv.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
              let j0 : Fin k := ⟨(piv.1 - xVarCount k m hasTail) / n, hj0⟩
              let q0 : Fin n := ⟨(piv.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ (by omega)⟩
              have hp_eq : piv = wVarIdx j0 q0 := by
                apply Fin.ext; dsimp [wVarIdx, j0, q0]
                have hdm := Nat.div_add_mod (piv.1 - xVarCount k m hasTail) n
                rw [Nat.mul_comm n _] at hdm; omega
              refine ⟨wVarIdx (k := k) (m := 1) (n := n) (hasTail := false) j0 q0,
                by dsimp [σ]; rw [hp_eq, sigmaRestrict_wVarIdx],
                by dsimp [isWVar, wVarIdx]; exact decide_eq_true (by omega)⟩
            obtain ⟨piv', hpiv_inl, _⟩ := hpiv_map
            by_cases hip : inPart k m n hasTail (by omega) nodes i s = true
            · simp only [hip, ↓reduceIte]
              have hparent_mapped : ∀ (v : Nat) (hvs : v < s) (hv_lt : v < nodes.length)
                  (hdxv : exactNodeDependsX isWVar nodes v = false)
                  (huse : nodes[s]'hs = .resolveNode iL iR piv cl → v = iL ∨ v = iR),
                  ∃ idx, ∃ hidx : idx < st.pNodes.length,
                    st.mapNode[v]? = some (some idx) ∧
                    exactNodeDependsX isWVar st.pNodes idx = false ∧
                    ∀ c', clauseRestrictBool σ (nodes[v]'hv_lt).clause = some c' →
                      ClauseEquiv (st.pNodes[idx]'hidx).clause c' := by
                intro v hvs hv_lt hdxv huse
                have hcond : inPart k m n hasTail (by omega) nodes i v = true ∨
                    ∃ c, nodes[v]? = some (.axiomNode c) := by
                  cases hnv : nodes[v]'hv_lt with
                  | axiomNode cv => exact Or.inr ⟨cv, by rw [List.getElem?_eq_getElem hv_lt, hnv]⟩
                  | resolveNode vL vR vp vc =>
                      left
                      have hwv : isWClauseBool isWVar (nodes[v]'hv_lt).clause = true :=
                        sep_chainCNF_noDepX_isWClause isWVar hv v hv_lt hdxv
                      have hout := hwout v hv_lt hwv ⟨vL, vR, vp, vc, hnv⟩
                      have hsucc := uniqueSucc_of_outdegree_le_one hv hs hout (by
                        rw [hnd]; rcases huse hnd with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
                      rw [inPart, List.getElem?_eq_getElem hv_lt, hnv, hsucc.1]
                      simp [hdxv, hsucc.2.1, hsucc.2.2]; exact hip
                exact (hd_inv.2 v hvs hv_lt).1 hdxv hcond
              obtain ⟨iL', hiL'_lt, hmapL, hdxL', heqvL⟩ :=
                hparent_mapped iL hLs hiL_lt hdx_LR.1 (fun _ => Or.inl rfl)
              obtain ⟨iR', hiR'_lt, hmapR, hdxR', heqvR⟩ :=
                hparent_mapped iR hRs hiR_lt hdx_LR.2 (fun _ => Or.inr rfl)
              obtain ⟨cL', hcL', hwL', hmemL'⟩ := sep_sigmaRestrict_w_clause (by omega) i hw_L hntL
              obtain ⟨cR', hcR', hwR', hmemR'⟩ := sep_sigmaRestrict_w_clause (by omega) i hw_R hntR
              have hnL_cl : (nodes[iL]'hiL_lt).clause = nL.clause := by rw [hnL_eq]
              have hnR_cl : (nodes[iR]'hiR_lt).clause = nR.clause := by rw [hnR_eq]
              have heL := heqvL cL' (by rw [hnL_cl]; exact hcL')
              have heR := heqvR cR' (by rw [hnR_cl]; exact hcR')
              have hpiv_cL : ⟨piv', true⟩ ∈ cL' := (mem_clauseRestrict_iff hcL' _).mpr ⟨⟨piv, true⟩, hres.1, by
                dsimp only [substLit]; dsimp only [σ] at hpiv_inl; rw [hpiv_inl]⟩
              have hpiv_cR : ⟨piv', false⟩ ∈ cR' := (mem_clauseRestrict_iff hcR' _).mpr ⟨⟨piv, false⟩, hres.2.1, by
                dsimp only [substLit]; dsimp only [σ] at hpiv_inl; rw [hpiv_inl]⟩
              have hpiv_pL : ⟨piv', true⟩ ∈ (st.pNodes[iL']'hiL'_lt).clause := (heL _).mpr hpiv_cL
              have hpiv_pR : ⟨piv', false⟩ ∈ (st.pNodes[iR']'hiR'_lt).clause := (heR _).mpr hpiv_cR
              have hjoinL : st.mapNode[iL]?.join = some iL' := by rw [hmapL]; rfl
              have hjoinR : st.mapNode[iR]?.join = some iR' := by rw [hmapR]; rfl
              have hgetL : st.pNodes[iL']? = some (st.pNodes[iL']'hiL'_lt) := List.getElem?_eq_getElem hiL'_lt
              have hgetR : st.pNodes[iR']? = some (st.pNodes[iR']'hiR'_lt) := List.getElem?_eq_getElem hiR'_lt
              dsimp only [σ] at hpiv_inl
              rw [hjoinL, hjoinR, hpiv_inl]
              dsimp only
              rw [hgetL, hgetR]
              dsimp only
              let newC := exactResolve (st.pNodes[iL']'hiL'_lt).clause (st.pNodes[iR']'hiR'_lt).clause piv'
              let pNodes' := st.pNodes ++ [.resolveNode iL' iR' piv' newC]
              let idx := st.pNodes.length
              have hplen : pNodes'.length = idx + 1 := by dsimp [pNodes', idx]; simp
              have hidx_lt : idx < pNodes'.length := by omega
              have hw_s : isWClauseBool isWVar (nodes[s]'hs).clause = true :=
                sep_chainCNF_noDepX_isWClause isWVar hv s hs hdx
              obtain ⟨c', hc', hw_c', _⟩ :=
                sep_sigmaRestrict_w_clause (by omega) i hw_s (by rw [hnd]; exact hnt)
              have hc_cl : clauseRestrictBool σ cl = some c' := by rw [hnd] at hc'; exact hc'
              have hcr_res := (clauseRestrict_resolve σ hres hntL hntR hc_cl).2.2 cL' cR' hcL' hcR'
              obtain ⟨p'', hp'', _, _, hsub_ex⟩ := hcr_res
              have hp_eq : p'' = piv' := Sum.inl.inj (hp''.symm.trans hpiv_inl)
              subst p''
              have hsub_new : ClauseSubset newC c' := fun lt hlt => by
                dsimp only [newC] at hlt
                rw [mem_exactResolve] at hlt
                apply hsub_ex
                rw [mem_exactResolve]
                rcases hlt with ⟨hl, hne⟩ | ⟨hr, hne⟩
                · exact Or.inl ⟨(heL lt).mp hl, hne⟩
                · exact Or.inr ⟨(heR lt).mp hr, hne⟩
              have hrev_new : ∀ lt ∈ c',
                  (lt ∈ cL' ∧ lt ≠ ⟨piv', true⟩) ∨ (lt ∈ cR' ∧ lt ≠ ⟨piv', false⟩) := fun lt hlt => by
                obtain ⟨m0, hm0, hms0⟩ := (mem_clauseRestrict_iff hc_cl lt).mp hlt
                have hp_inj := (sigmaRestrict_isWVar_eq (by omega) i hpiv_inl).2
                rcases (hres.2.2 m0).mp hm0 with ⟨hmL, hne⟩ | ⟨hmR, hne⟩
                · refine Or.inl ⟨(mem_clauseRestrict_iff hcL' lt).mpr ⟨m0, hmL, hms0⟩, fun heq => hne ?_⟩
                  rw [heq] at hms0
                  dsimp only [substLit] at hms0
                  cases hv0 : σ m0.var with
                  | inr _ => rw [hv0] at hms0; cases hms0
                  | inl w0 =>
                      rw [hv0] at hms0
                      have h_inj := Sum.inl.inj hms0
                      have hw0 : w0 = piv' := congrArg Lit.var h_inj
                      have hv_m0 : m0.var = piv := hp_inj m0.var (by rw [← hw0]; exact hv0)
                      have hs_m0 : m0.sign = true := congrArg Lit.sign h_inj
                      rcases m0 with ⟨mv, ms⟩; dsimp at hv_m0 hs_m0; subst hv_m0 hs_m0; rfl
                · refine Or.inr ⟨(mem_clauseRestrict_iff hcR' lt).mpr ⟨m0, hmR, hms0⟩, fun heq => hne ?_⟩
                  rw [heq] at hms0
                  dsimp only [substLit] at hms0
                  cases hv0 : σ m0.var with
                  | inr _ => rw [hv0] at hms0; cases hms0
                  | inl w0 =>
                      rw [hv0] at hms0
                      have h_inj := Sum.inl.inj hms0
                      have hw0 : w0 = piv' := congrArg Lit.var h_inj
                      have hv_m0 : m0.var = piv := hp_inj m0.var (by rw [← hw0]; exact hv0)
                      have hs_m0 : m0.sign = false := congrArg Lit.sign h_inj
                      rcases m0 with ⟨mv, ms⟩; dsimp at hv_m0 hs_m0; subst hv_m0 hs_m0; rfl
              have heqv_new : ClauseEquiv newC c' := sep_clauseEquiv_resolve heL heR hsub_new hrev_new
              have hnt_new : IsNonTaut newC := sep_clauseSubset_isNonTaut hsub_new (sep_clauseRestrict_nonTaut hc_cl)
              have hv' : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) pNodes' :=
                sep_exactDAGNodesValid_push_resolve inv.valid hiL'_lt hiR'_lt hgetL hgetR
                  (exactResolve_spec hpiv_pL hpiv_pR) hnt_new
              have hres' : pNodes'.countP exactDAGNodeIsResolve ≤
                  ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
                    match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length := by
                dsimp only [pNodes']
                rw [List.countP_append, List.countP_singleton]
                have hps : (inPart k m n hasTail (by omega) nodes i s &&
                    match nodes[s]? with | some nd => exactDAGNodeIsResolve nd | none => false) = true := by
                  rw [hget_s, hnd]; simp [hip, exactDAGNodeIsResolve]
                rw [range_filter_succ_eq_add_one s hps]
                exact Nat.add_le_add_right inv.res_bound 1
              have hdx_idx : exactNodeDependsX isWVar pNodes' idx = false := by
                rw [sep_depX_push_resolve isWVar st.pNodes piv' newC hiL'_lt hiR'_lt, hdxL', hdxR']; rfl
              have hget_idx : pNodes'[idx]'hidx_lt = .resolveNode iL' iR' piv' newC := by
                dsimp only [pNodes', idx]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
              refine ⟨by simp [inv.map_len], hv', hres', ?_, ?_⟩
              · intro j hj
                by_cases hjlt : j < st.pNodes.length
                · obtain ⟨u, hus, hu, c0, hc0, hsub0⟩ := inv.node_src j hjlt
                  have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                  rw [hge]; exact ⟨u, Nat.lt_succ_of_lt hus, hu, c0, hc0, hsub0⟩
                · have hje : j = idx := by
                    try dsimp only [pNodes'] at hj
                    rw [List.length_append, List.length_singleton] at hj
                    dsimp only [idx]; omega
                  subst hje
                  rw [hget_idx]
                  exact ⟨s, Nat.lt_succ_self s, hs, c', by rw [hnd]; exact hc_cl, hsub_new⟩
              · dsimp only
                refine ⟨fun j hj hdxj => ?_, fun u hus hu => ?_⟩
                · by_cases hjlt : j < st.pNodes.length
                  · rw [exactNodeDependsX_push isWVar st.pNodes _ hjlt] at hdxj
                    have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                    rw [hge]; exact hd_inv.1 j hjlt hdxj
                  · have hje : j = idx := by
                      try dsimp only [pNodes'] at hj
                      rw [List.length_append, List.length_singleton] at hj
                      dsimp only [idx]; omega
                    subst hje; rw [hdx_idx] at hdxj; cases hdxj
                · by_cases hus_lt : u < s
                  · rw [List.getElem?_append_left (by rw [inv.map_len]; exact hus_lt)]
                    have hprev := hd_inv.2 u hus_lt hu
                    refine ⟨fun hdxu hu_cond => ?_, fun hdxu c0 hc0 => ?_⟩
                    · obtain ⟨j, hjlt, hmap, hdxj, heqv⟩ := hprev.1 hdxu hu_cond
                      have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                      have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                      refine ⟨j, hj', hmap, ?_, fun c1 hc1 => ?_⟩
                      · rw [exactNodeDependsX_push isWVar st.pNodes _ hjlt]; exact hdxj
                      · rw [hge]; exact heqv c1 hc1
                    · obtain ⟨j, hjlt, hmap, hdxj, hsub⟩ := hprev.2 hdxu c0 hc0
                      have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                      have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                      refine ⟨j, hj', hmap, ?_, ?_⟩
                      · rw [exactNodeDependsX_push isWVar st.pNodes _ hjlt]; exact hdxj
                      · rw [hge]; exact hsub
                  · have hue : u = s := by omega
                    subst hue
                    let m' := st.mapNode ++ [some idx]
                    have hget_map : m'[u]? = some (some idx) := by
                      dsimp only [m']
                      rw [List.getElem?_append_right (by rw [inv.map_len]),
                        inv.map_len, Nat.sub_self]; rfl
                    change match m'[u]? with | _ => _
                    rw [hget_map]
                    refine ⟨fun _ _ => ⟨idx, hidx_lt, rfl, hdx_idx, fun c1 hc1 => ?_⟩,
                      fun hdx_t => absurd hdx (by rw [hdx_t]; decide)⟩
                    have hc1' : c1 = c' := Option.some.inj (by rw [hnd] at hc1; exact hc1.symm.trans hc_cl)
                    subst hc1'; rw [hget_idx]; exact heqv_new
            · have hip_f : inPart k m n hasTail (by omega) nodes i s = false := Bool.eq_false_iff.mpr hip
              simp only [hip_f, Bool.false_eq_true, ↓reduceIte]
              have hres_ge : ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
                  match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                  st.pNodes.countP exactDAGNodeIsResolve :=
                Nat.le_trans inv.res_bound (range_filter_succ_ge s)
              refine partStep_keep_inv_none (Nat.le_of_lt hs) inv hd none hres_ge fun hu => ?_
              refine ⟨fun _ hor => ?_, fun hdx_t => absurd hdx (by rw [hdx_t]; decide)⟩
              exfalso
              rcases hor with hip_t | ⟨c0, hax⟩
              · rw [hip_t] at hip_f; cases hip_f
              · rw [hget_s, hnd] at hax; cases hax
          · have hdx_t : exactNodeDependsX isWVar nodes s = true := Bool.eq_true_of_not_eq_false hdx
            simp only [hdx_t, Bool.true_eq_false, ↓reduceIte]
            cases hcr : clauseRestrictBool (sigmaRestrict k m n hasTail (by omega) i) cl with
            | none =>
                have hres_ge : ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
                    match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                    st.pNodes.countP exactDAGNodeIsResolve :=
                  Nat.le_trans inv.res_bound (range_filter_succ_ge s)
                refine partStep_keep_inv_none (Nat.le_of_lt hs) inv hd none hres_ge fun hu => ?_
                refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                have hc_s : (nodes[s]'hu).clause = cl := by rw [hnd]; rfl
                rw [hc_s, hcr] at hc0; cases hc0
            | some c' =>
                dsimp only
                have hres_ge : ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
                    match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                    st.pNodes.countP exactDAGNodeIsResolve :=
                  Nat.le_trans inv.res_bound (range_filter_succ_ge s)
                cases hpv : sigmaRestrict k m n hasTail (by omega) i piv with
                | inr b =>
                    have hp_nw : isWVar piv = false := by
                      by_contra hw
                      have hge : xVarCount k m hasTail ≤ piv.1 := of_decide_eq_true (Bool.eq_true_of_not_eq_false hw)
                      have hj0 : (piv.1 - xVarCount k m hasTail) / n < k := by
                        have := piv.2; unfold chainNumVars at this
                        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
                      let j0 : Fin k := ⟨(piv.1 - xVarCount k m hasTail) / n, hj0⟩
                      let q0 : Fin n := ⟨(piv.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ (by omega)⟩
                      have hp_eq : piv = wVarIdx j0 q0 := by
                        apply Fin.ext; dsimp [wVarIdx, j0, q0]
                        have hdm := Nat.div_add_mod (piv.1 - xVarCount k m hasTail) n
                        rw [Nat.mul_comm n _] at hdm; omega
                      rw [hp_eq, sigmaRestrict_wVarIdx] at hpv; cases hpv
                    have hdx_both : exactNodeDependsX isWVar nodes iL = true ∧
                        exactNodeDependsX isWVar nodes iR = true := by
                      constructor <;> by_contra hno <;>
                      · have hbf := Bool.eq_false_iff.mpr hno
                        have hw := sep_chainCNF_noDepX_isWClause isWVar hv _ (by assumption) hbf
                        try (rw [hnL_eq] at hw
                             have hwp := (List.all_eq_true.mp hw) ⟨piv, true⟩ hres.1
                             rw [hwp] at hp_nw; cases hp_nw)
                        try (rw [hnR_eq] at hw
                             have hwp := (List.all_eq_true.mp hw) ⟨piv, false⟩ hres.2.1
                             rw [hwp] at hp_nw; cases hp_nw)
                    cases b with
                    | true =>
                        have hL_none : clauseRestrictBool σ nL.clause = none :=
                          clauseRestrict_none_iff.mpr (Or.inl ⟨⟨piv, true⟩, hres.1, by
                            dsimp only [substLit, σ]; rw [hpv]; rfl⟩)
                        obtain ⟨cR', hcR', hsubR⟩ := (clauseRestrict_resolve σ hres hntL hntR hcr).1 hL_none
                        obtain ⟨iR', hiR'_lt, hmapR, hdxR', hsubR'⟩ :=
                          (hd_inv.2 iR hRs hiR_lt).2 hdx_both.2 cR' (by rw [hnR_eq]; exact hcR')
                        have hjoinR : st.mapNode[iR]?.join = some iR' := by rw [hmapR]; rfl
                        rw [hjoinR]
                        refine partStep_keep_inv_none (Nat.le_of_lt hs) inv hd (some iR') hres_ge fun hu => ?_
                        refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                        have hc0_eq : c0 = c' := Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq
                        exact ⟨iR', hiR'_lt, rfl, hdxR', fun lt hlt => hsubR lt (hsubR' lt hlt)⟩
                    | false =>
                        have hR_none : clauseRestrictBool σ nR.clause = none :=
                          clauseRestrict_none_iff.mpr (Or.inl ⟨⟨piv, false⟩, hres.2.1, by
                            dsimp only [substLit, σ]; rw [hpv]; rfl⟩)
                        obtain ⟨cL', hcL', hsubL⟩ := (clauseRestrict_resolve σ hres hntL hntR hcr).2.1 hR_none
                        obtain ⟨iL', hiL'_lt, hmapL, hdxL', hsubL'⟩ :=
                          (hd_inv.2 iL hLs hiL_lt).2 hdx_both.1 cL' (by rw [hnL_eq]; exact hcL')
                        have hjoinL : st.mapNode[iL]?.join = some iL' := by rw [hmapL]; rfl
                        rw [hjoinL]
                        refine partStep_keep_inv_none (Nat.le_of_lt hs) inv hd (some iL') hres_ge fun hu => ?_
                        refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                        have hc0_eq : c0 = c' := Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq
                        exact ⟨iL', hiL'_lt, rfl, hdxL', fun lt hlt => hsubL lt (hsubL' lt hlt)⟩
                | inl piv' =>
                    obtain ⟨⟨cL', hcL'⟩, ⟨cR', hcR'⟩⟩ :=
                      sep_clauseRestrict_no_cancel_inj (by omega) i hres hntL hntR hpv hcr
                    have hip : inPart k m n hasTail (by omega) nodes i s = true := by
                      by_contra hno
                      have hbf := Bool.eq_false_iff.mpr hno
                      rw [inPart, hget_s, hnd] at hbf
                      simp only [hdx_t, ↓reduceIte] at hbf
                      have hwp : isWVar piv = true := by
                        cases hw : isWVar piv with
                        | true => rfl
                        | false => rw [hw] at hbf; simp [hpv] at hbf
                      rw [hwp] at hbf
                      have hwc' := lemma_5_7_rClauseVars hasTail (by omega) i hcr hbf
                      have hw_piv' : isWVar piv' = true := by
                        rw [← (sigmaRestrict_isWVar_eq (by omega) i hpv).1]; exact hwp
                      have hparents_dx : exactNodeDependsX isWVar nodes iL = true ∨
                          exactNodeDependsX isWVar nodes iR = true := by
                        rw [exactNodeDependsX_resolve isWVar nodes hq_s hLs hRs, Bool.or_eq_true] at hdx_t
                        exact hdx_t
                      have hwc_sub : ∀ {cP : Clause (chainNumVars k m n hasTail)}
                          {pivL : Lit (chainNumVars k m n hasTail)},
                          (∀ lt ∈ cP, lt ≠ pivL → lt ∈ cl) →
                          (∃ pivL', substLit σ pivL = .inl pivL' ∧ isWVar pivL'.var = true) →
                          ∀ {cP' : Clause (chainNumVars k 1 n false)},
                            clauseRestrictBool σ cP = some cP' →
                            isWClauseBool isWVar cP' = true := by
                        intro cP pivL hsubP ⟨pivL', hpL', hwL'⟩ cP' hcP'
                        unfold isWClauseBool; rw [List.all_eq_true]; intro lt' hlt'
                        obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hcP' lt').mp hlt'
                        by_cases heq : lt = pivL
                        · rw [heq, hpL'] at hsl; cases hsl; exact hwL'
                        · have hmem := (mem_clauseRestrict_iff hcr lt').mpr ⟨lt, hsubP lt hlt heq, hsl⟩
                          exact (List.all_eq_true.mp hwc') lt' hmem
                      rcases hparents_dx with hdxL | hdxR
                      · have hwcL' := hwc_sub (fun lt h1 hne => (hres.2.2 lt).mpr (Or.inl ⟨h1, hne⟩))
                          ⟨⟨piv', true⟩, by dsimp [substLit, σ]; rw [hpv], hw_piv'⟩ hcL'
                        obtain ⟨iL', hiL'_lt, _, hdxL', hsubL'⟩ :=
                          (hd_inv.2 iL hLs hiL_lt).2 hdxL cL' (by rw [hnL_eq]; exact hcL')
                        have hbad := hd_inv.1 iL' hiL'_lt hdxL'
                        rw [sep_clauseSubset_isWClause isWVar hsubL' hwcL'] at hbad; cases hbad
                      · have hwcR' := hwc_sub (fun lt h2 hne => (hres.2.2 lt).mpr (Or.inr ⟨h2, hne⟩))
                          ⟨⟨piv', false⟩, by dsimp [substLit, σ]; rw [hpv], hw_piv'⟩ hcR'
                        obtain ⟨iR', hiR'_lt, _, hdxR', hsubR'⟩ :=
                          (hd_inv.2 iR hRs hiR_lt).2 hdxR cR' (by rw [hnR_eq]; exact hcR')
                        have hbad := hd_inv.1 iR' hiR'_lt hdxR'
                        rw [sep_clauseSubset_isWClause isWVar hsubR' hwcR'] at hbad; cases hbad
                    simp only [hip, ↓reduceIte]
                    have hparent_info : ∀ (v : Nat) (hvs : v < s) (hv_lt : v < nodes.length)
                        {cV' : Clause (chainNumVars k 1 n false)}
                        (hcV' : clauseRestrictBool σ (nodes[v]'hv_lt).clause = some cV')
                        (huse : nodes[s]'hs = .resolveNode iL iR piv cl → v = iL ∨ v = iR),
                        ∃ idx, ∃ hidx : idx < st.pNodes.length,
                          st.mapNode[v]? = some (some idx) ∧
                          exactNodeDependsX isWVar st.pNodes idx = exactNodeDependsX isWVar nodes v ∧
                          ClauseSubset (st.pNodes[idx]'hidx).clause cV' ∧
                          (exactNodeDependsX isWVar nodes v = false →
                            ClauseEquiv (st.pNodes[idx]'hidx).clause cV') := by
                      intro v hvs hv_lt cV' hcV' huse
                      cases hdxv : exactNodeDependsX isWVar nodes v with
                      | true =>
                          obtain ⟨idx, hidx, hm, hdx_i, hsub⟩ := (hd_inv.2 v hvs hv_lt).2 hdxv cV' hcV'
                          exact ⟨idx, hidx, hm, hdx_i, hsub, fun h => by cases h⟩
                      | false =>
                          have hcond : inPart k m n hasTail (by omega) nodes i v = true ∨
                              ∃ c, nodes[v]? = some (.axiomNode c) := by
                            cases hnv : nodes[v]'hv_lt with
                            | axiomNode cv => exact Or.inr ⟨cv, by rw [List.getElem?_eq_getElem hv_lt, hnv]⟩
                            | resolveNode vL vR vp vc =>
                                left
                                have hwv : isWClauseBool isWVar (nodes[v]'hv_lt).clause = true :=
                                  sep_chainCNF_noDepX_isWClause isWVar hv v hv_lt hdxv
                                have hout := hwout v hv_lt hwv ⟨vL, vR, vp, vc, hnv⟩
                                have hsucc := uniqueSucc_of_outdegree_le_one hv hs hout (by
                                  rw [hnd]; rcases huse hnd with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
                                rw [inPart, List.getElem?_eq_getElem hv_lt, hnv, hsucc.1]
                                simp [hdxv, hsucc.2.1, hsucc.2.2]; exact hip
                          obtain ⟨idx, hidx, hm, hdx_i, heqv⟩ := (hd_inv.2 v hvs hv_lt).1 hdxv hcond
                          exact ⟨idx, hidx, hm, hdx_i, fun lt h => ((heqv cV' hcV') lt).mp h,
                            fun _ => heqv cV' hcV'⟩
                    obtain ⟨iL', hiL'_lt, hmapL, hdxL'_eq, hsubL', heqvL_fn⟩ :=
                      hparent_info iL hLs hiL_lt (by rw [hnL_eq]; exact hcL') (fun _ => Or.inl rfl)
                    obtain ⟨iR', hiR'_lt, hmapR, hdxR'_eq, hsubR', heqvR_fn⟩ :=
                      hparent_info iR hRs hiR_lt (by rw [hnR_eq]; exact hcR') (fun _ => Or.inr rfl)
                    have hjoinL : st.mapNode[iL]?.join = some iL' := by rw [hmapL]; rfl
                    have hjoinR : st.mapNode[iR]?.join = some iR' := by rw [hmapR]; rfl
                    have hgetL : st.pNodes[iL']? = some (st.pNodes[iL']'hiL'_lt) := List.getElem?_eq_getElem hiL'_lt
                    have hgetR : st.pNodes[iR']? = some (st.pNodes[iR']'hiR'_lt) := List.getElem?_eq_getElem hiR'_lt
                    rw [hjoinL, hjoinR]
                    dsimp only
                    rw [hgetL, hgetR]
                    dsimp only
                    obtain ⟨p'', hp'', hpL_in, hpR_in, hsub_ex⟩ :=
                      (clauseRestrict_resolve σ hres hntL hntR hcr).2.2 cL' cR' hcL' hcR'
                    have hp_eq : p'' = piv' := Sum.inl.inj (hp''.symm.trans hpv)
                    subst p''
                    by_cases hmemL : memBool ⟨piv', true⟩ (st.pNodes[iL']'hiL'_lt).clause = true
                    · have hmLb : (!memBool ⟨piv', true⟩ (st.pNodes[iL']'hiL'_lt).clause) = false := by
                        rw [hmemL]; rfl
                      simp only [hmLb, Bool.false_eq_true, ↓reduceIte]
                      by_cases hmemR : memBool ⟨piv', false⟩ (st.pNodes[iR']'hiR'_lt).clause = true
                      · have hmRb : (!memBool ⟨piv', false⟩ (st.pNodes[iR']'hiR'_lt).clause) = false := by
                          rw [hmemR]; rfl
                        simp only [hmRb, Bool.false_eq_true, ↓reduceIte]
                        have hpL_mem : ⟨piv', true⟩ ∈ (st.pNodes[iL']'hiL'_lt).clause :=
                          (dagMemBool_eq_true _ _).mp hmemL
                        have hpR_mem : ⟨piv', false⟩ ∈ (st.pNodes[iR']'hiR'_lt).clause :=
                          (dagMemBool_eq_true _ _).mp hmemR
                        let newC := exactResolve (st.pNodes[iL']'hiL'_lt).clause
                          (st.pNodes[iR']'hiR'_lt).clause piv'
                        let pNodes' := st.pNodes ++ [.resolveNode iL' iR' piv' newC]
                        let idx := st.pNodes.length
                        have hplen : pNodes'.length = idx + 1 := by dsimp [pNodes', idx]; simp
                        have hidx_lt : idx < pNodes'.length := by omega
                        have hsub_new : ClauseSubset newC c' := fun lt hlt => by
                          dsimp only [newC] at hlt
                          rw [mem_exactResolve] at hlt
                          apply hsub_ex
                          rw [mem_exactResolve]
                          rcases hlt with ⟨hl, hne⟩ | ⟨hr, hne⟩
                          · exact Or.inl ⟨hsubL' lt hl, hne⟩
                          · exact Or.inr ⟨hsubR' lt hr, hne⟩
                        have hnt_new : IsNonTaut newC :=
                          sep_clauseSubset_isNonTaut hsub_new (sep_clauseRestrict_nonTaut hcr)
                        have hv' : exactDAGNodesValid
                            (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) pNodes' :=
                          sep_exactDAGNodesValid_push_resolve inv.valid hiL'_lt hiR'_lt hgetL hgetR
                            (exactResolve_spec hpL_mem hpR_mem) hnt_new
                        have hres' : pNodes'.countP exactDAGNodeIsResolve ≤
                            ((List.range (s + 1)).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
                              match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length := by
                          dsimp only [pNodes']
                          rw [List.countP_append, List.countP_singleton]
                          have hps : (inPart k m n hasTail (by omega) nodes i s &&
                              match nodes[s]? with | some nd => exactDAGNodeIsResolve nd | none => false) = true := by
                            rw [hget_s, hnd]; simp [hip, exactDAGNodeIsResolve]
                          rw [range_filter_succ_eq_add_one s hps]
                          exact Nat.add_le_add_right inv.res_bound 1
                        have hdx_idx : exactNodeDependsX isWVar pNodes' idx = true := by
                          rw [sep_depX_push_resolve isWVar st.pNodes piv' newC hiL'_lt hiR'_lt,
                            hdxL'_eq, hdxR'_eq, ← exactNodeDependsX_resolve isWVar nodes hq_s hLs hRs]
                          exact hdx_t
                        have hget_idx : pNodes'[idx]'hidx_lt = .resolveNode iL' iR' piv' newC := by
                          dsimp only [pNodes', idx]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
                        refine ⟨by simp [inv.map_len], hv', hres', ?_, ?_⟩
                        · intro j hj
                          by_cases hjlt : j < st.pNodes.length
                          · obtain ⟨u, hus, hu, c0, hc0, hsub0⟩ := inv.node_src j hjlt
                            have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                            rw [hge]; exact ⟨u, Nat.lt_succ_of_lt hus, hu, c0, hc0, hsub0⟩
                          · have hje : j = idx := by
                              try dsimp only [pNodes'] at hj
                              rw [List.length_append, List.length_singleton] at hj
                              dsimp only [idx]; omega
                            subst hje
                            rw [hget_idx]
                            exact ⟨s, Nat.lt_succ_self s, hs, c', by rw [hnd]; exact hcr, hsub_new⟩
                        · dsimp only
                          by_cases hwn : isWClauseBool isWVar newC = true
                          · have hdn : (if exactNodeDependsX isWVar pNodes' idx &&
                                isWClauseBool isWVar newC then some idx else none) = some idx := by
                              rw [hdx_idx, hwn]; rfl
                            rw [hdn]
                            refine ⟨hidx_lt, ?_, hdx_idx⟩
                            rw [hget_idx]; exact hwn
                          · have hwf : isWClauseBool isWVar newC = false := Bool.eq_false_iff.mpr hwn
                            have hdn : (if exactNodeDependsX isWVar pNodes' idx &&
                                isWClauseBool isWVar newC then some idx else none) = none := by
                              rw [hdx_idx, hwf]; rfl
                            rw [hdn]
                            refine ⟨fun j hj hdxj => ?_, fun u hus hu => ?_⟩
                            · by_cases hjlt : j < st.pNodes.length
                              · rw [exactNodeDependsX_push isWVar st.pNodes _ hjlt] at hdxj
                                have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                                rw [hge]; exact hd_inv.1 j hjlt hdxj
                              · have hje : j = idx := by
                                  try dsimp only [pNodes'] at hj
                                  rw [List.length_append, List.length_singleton] at hj
                                  dsimp only [idx]; omega
                                subst hje; rw [hget_idx]; exact hwf
                            · by_cases hus_lt : u < s
                              · rw [List.getElem?_append_left (by rw [inv.map_len]; exact hus_lt)]
                                have hprev := hd_inv.2 u hus_lt hu
                                refine ⟨fun hdxu hu_cond => ?_, fun hdxu c0 hc0 => ?_⟩
                                · obtain ⟨j, hjlt, hmap, hdxj, heqv⟩ := hprev.1 hdxu hu_cond
                                  have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                                  have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                                  refine ⟨j, hj', hmap, ?_, fun c1 hc1 => ?_⟩
                                  · rw [exactNodeDependsX_push isWVar st.pNodes _ hjlt]; exact hdxj
                                  · rw [hge]; exact heqv c1 hc1
                                · obtain ⟨j, hjlt, hmap, hdxj, hsub⟩ := hprev.2 hdxu c0 hc0
                                  have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                                  have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                                  refine ⟨j, hj', hmap, ?_, ?_⟩
                                  · rw [exactNodeDependsX_push isWVar st.pNodes _ hjlt]; exact hdxj
                                  · rw [hge]; exact hsub
                              · have hue : u = s := by omega
                                subst hue
                                let m' := st.mapNode ++ [some idx]
                                have hget_map : m'[u]? = some (some idx) := by
                                  dsimp only [m']
                                  rw [List.getElem?_append_right (by rw [inv.map_len]),
                                    inv.map_len, Nat.sub_self]; rfl
                                change match m'[u]? with | _ => _
                                rw [hget_map]
                                refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                                have hc0_eq : c0 = c' :=
                                  Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                                subst hc0_eq
                                refine ⟨idx, hidx_lt, rfl, hdx_idx, ?_⟩
                                rw [hget_idx]; exact hsub_new
                      · have hmRb : (!memBool ⟨piv', false⟩ (st.pNodes[iR']'hiR'_lt).clause) = true := by
                          have hrf := Bool.eq_false_iff.mpr hmemR; rw [hrf]; rfl
                        simp only [hmRb, ↓reduceIte]
                        have hdx_R : exactNodeDependsX isWVar nodes iR = true := by
                          by_contra hno
                          have hbf := Bool.eq_false_iff.mpr hno
                          have hmem' := ((heqvR_fn hbf) ⟨piv', false⟩).mpr hpR_in
                          exact hmemR ((dagMemBool_eq_true _ _).mpr hmem')
                        have hsubR_c' : ClauseSubset (st.pNodes[iR']'hiR'_lt).clause c' := fun lt hlt => by
                          have hmem_cR := hsubR' lt hlt
                          have hne : lt ≠ ⟨piv', false⟩ := fun heq => by
                            rw [heq] at hlt; exact hmemR ((dagMemBool_eq_true _ _).mpr hlt)
                          exact hsub_ex lt (mem_exactResolve.mpr (Or.inr ⟨hmem_cR, hne⟩))
                        refine partStep_keep_inv_none (Nat.le_of_lt hs) inv hd (some iR') hres_ge fun hu => ?_
                        refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                        have hc0_eq : c0 = c' :=
                          Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq
                        exact ⟨iR', hiR'_lt, rfl, by rw [hdxR'_eq, hdx_R], hsubR_c'⟩
                    · have hmLb : (!memBool ⟨piv', true⟩ (st.pNodes[iL']'hiL'_lt).clause) = true := by
                        have hlf := Bool.eq_false_iff.mpr hmemL; rw [hlf]; rfl
                      simp only [hmLb, ↓reduceIte]
                      have hdx_L : exactNodeDependsX isWVar nodes iL = true := by
                        by_contra hno
                        have hbf := Bool.eq_false_iff.mpr hno
                        have hmem' := ((heqvL_fn hbf) ⟨piv', true⟩).mpr hpL_in
                        exact hmemL ((dagMemBool_eq_true _ _).mpr hmem')
                      have hsubL_c' : ClauseSubset (st.pNodes[iL']'hiL'_lt).clause c' := fun lt hlt => by
                        have hmem_cL := hsubL' lt hlt
                        have hne : lt ≠ ⟨piv', true⟩ := fun heq => by
                          rw [heq] at hlt; exact hmemL ((dagMemBool_eq_true _ _).mpr hlt)
                        exact hsub_ex lt (mem_exactResolve.mpr (Or.inl ⟨hmem_cL, hne⟩))
                      refine partStep_keep_inv_none (Nat.le_of_lt hs) inv hd (some iL') hres_ge fun hu => ?_
                      refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                      have hc0_eq : c0 = c' :=
                        Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                      subst hc0_eq
                      exact ⟨iL', hiL'_lt, rfl, by rw [hdxL'_eq, hdx_L], hsubL_c'⟩

/-- **`[VLFK23, Lemma 5.9]`:** Each part `psi_i` (`i : Fin m`) yields a valid pruned resolution
derivation `eta_i` from `ChainCNF k 1 n false` whose root is `W`-supported, depends on an
`X`-axiom, has resolution count bounded by the `inPart i` resolution nodes of `nodes`, and
inherits `wBlockCount ≤ mu` from `nodes`. -/
theorem lemma_5_9_partETA {k m n mu : Nat} {hasTail : Bool} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 2 ≤ n) (i : Fin m)
    {nodes : List (ExactDAGNode (chainNumVars k m n hasTail))}
    (hv : exactDAGNodesValid (ChainCNF k m n (by omega) hm (by omega) hasTail) nodes)
    (hne : nodes ≠ [])
    (hlastW : isWClauseBool isWVar (nodes.getLast hne).clause = true)
    (hlastDepX : exactNodeDependsX isWVar nodes (nodes.length - 1) = true)
    (hwout : ∀ u, (hu : u < nodes.length) →
      isWClauseBool isWVar (nodes[u]'hu).clause = true →
      (∃ iL iR v c, nodes[u] = .resolveNode iL iR v c) → exactDAGOutdegree nodes u ≤ 1)
    (hmu : ∀ u, (hu : u < nodes.length) →
      wBlockCount k m n hasTail (by omega) (nodes[u]'hu).clause ≤ mu) :
    ∃ etaNodes : List (ExactDAGNode (chainNumVars k 1 n false)),
      exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) etaNodes ∧
      ∃ hne_e : etaNodes ≠ [],
        isWClauseBool isWVar (etaNodes.getLast hne_e).clause = true ∧
        exactNodeDependsX isWVar etaNodes (etaNodes.length - 1) = true ∧
        (∀ u < etaNodes.length, ExactDAGAncestor etaNodes u (etaNodes.length - 1)) ∧
        etaNodes.countP exactDAGNodeIsResolve ≤
          ((List.range nodes.length).filter fun u =>
            inPart k m n hasTail (by omega) nodes i u &&
            match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ∧
        wBlockCount k 1 n false (by omega) (etaNodes.getLast hne_e).clause ≤ mu := by
  have hinv : ∀ s, s ≤ nodes.length →
      PartInv hk hm hn i nodes s (partRun k m n hasTail (by omega) i nodes s) := by
    intro s
    induction s with
    | zero =>
        intro _
        dsimp only [partRun]
        exact {
          map_len := rfl
          valid := fun j hj => by cases hj
          res_bound := Nat.zero_le _
          node_src := fun idx hidx => by cases hidx
          done_spec := ⟨fun idx hidx => (by cases hidx), fun u hu => (by cases hu)⟩
        }
    | succ s ih =>
        intro hs
        exact partStep_step_inv hk hm hn i hv hwout s hs _ (ih (Nat.le_of_lt hs))
  let st := partRun k m n hasTail (by omega) i nodes nodes.length
  have inv := hinv nodes.length (Nat.le_refl _)
  have hdone_some : ∃ target, st.done = some target := by
    cases hd : st.done with
    | some target => exact ⟨target, rfl⟩
    | none =>
        exfalso
        have hd_inv := inv.done_spec
        rw [hd] at hd_inv
        have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
        have hlast_lt : nodes.length - 1 < nodes.length := Nat.sub_lt hlen_pos Nat.one_pos
        have hlast_eq : (nodes[nodes.length - 1]'hlast_lt).clause = (nodes.getLast hne).clause := by
          rw [List.getLast_eq_getElem]
        have hlastW' : isWClauseBool isWVar (nodes[nodes.length - 1]'hlast_lt).clause = true := by
          rw [hlast_eq]; exact hlastW
        have hnt_last : IsNonTaut (nodes[nodes.length - 1]'hlast_lt).clause :=
          exactDAGNodesValid_isNonTaut hv hlast_lt
        obtain ⟨c', hc', hw_c', _⟩ := sep_sigmaRestrict_w_clause (by omega) i hlastW' hnt_last
        obtain ⟨idx, hidx, _, hdx_idx, hsub⟩ :=
          (hd_inv.2 (nodes.length - 1) hlast_lt hlast_lt).2 hlastDepX c' hc'
        have hbad := hd_inv.1 idx hidx hdx_idx
        rw [sep_clauseSubset_isWClause isWVar hsub hw_c'] at hbad; cases hbad
  obtain ⟨target, hdone⟩ := hdone_some
  have hd_spec := inv.done_spec
  rw [hdone] at hd_spec
  obtain ⟨ht_lt, htW, htdx⟩ := hd_spec
  let eta := exactDAGPruneToAncestors st.pNodes target
  have hpr := prunePrefix_spec inv.valid isWVar target (target + 1) (Nat.succ_le_of_lt ht_lt)
  have ht_anc : exactNodeIsAncestor st.pNodes target target = true :=
    (exactNodeIsAncestor_iff inv.valid target target).mpr (.refl target ht_lt)
  have heta_len : eta.length = pruneRemap st.pNodes target target + 1 := by
    dsimp only [eta, exactDAGPruneToAncestors]
    rw [prunePrefix_length, pruneRemap_succ, ht_anc]; rfl
  have heta_ne : eta ≠ [] := fun h => by rw [h] at heta_len; cases heta_len
  have hlast_eta : eta.length - 1 = pruneRemap st.pNodes target target := by omega
  have heta_last_get : eta[eta.length - 1]? =
      some (pruneNode st.pNodes target (st.pNodes[target]'ht_lt)) := by
    rw [hlast_eta]
    dsimp only [eta, exactDAGPruneToAncestors]
    rw [prunePrefix_getElem? st.pNodes target (target + 1) target (Nat.succ_le_of_lt ht_lt)
      (Nat.lt_succ_self target) ht_anc, List.getElem?_eq_getElem ht_lt]; rfl
  have heta_last_lt : eta.length - 1 < eta.length := by omega
  have heta_last_eq : eta.getLast heta_ne =
      pruneNode st.pNodes target (st.pNodes[target]'ht_lt) := by
    rw [List.getLast_eq_getElem]
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem heta_last_lt, heta_last_get])
  have hcl_pr : (pruneNode st.pNodes target (st.pNodes[target]'ht_lt)).clause =
      (st.pNodes[target]'ht_lt).clause := by
    cases st.pNodes[target]'ht_lt <;> rfl
  have heta_W : isWClauseBool isWVar (eta.getLast heta_ne).clause = true := by
    rw [heta_last_eq, hcl_pr]; exact htW
  have heta_dx : exactNodeDependsX isWVar eta (eta.length - 1) = true := by
    rw [hlast_eta]
    exact hpr.2.2.2 target (Nat.lt_succ_self target) ht_anc ▸ htdx
  have heta_anc : ∀ u < eta.length, ExactDAGAncestor eta u (eta.length - 1) := by
    intro u hu
    obtain ⟨a, _, ha_anc, rfl⟩ := prunePrefix_mem_exists st.pNodes target (target + 1) u hu
    rw [hlast_eta]
    exact exactDAGPrune_ancestor_forward inv.valid target ht_lt
      ((exactNodeIsAncestor_iff inv.valid a target).mp ha_anc) ht_anc
  have heta_res : eta.countP exactDAGNodeIsResolve ≤
      ((List.range nodes.length).filter fun u => inPart k m n hasTail (by omega) nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length :=
    Nat.le_trans hpr.2.1 (Nat.le_trans (dagCountP_mono_list _ st.pNodes (target + 1)) inv.res_bound)
  obtain ⟨u0, _, hu0_lt, c0', hc0', hsub0⟩ := inv.node_src target ht_lt
  have heta_mu : wBlockCount k 1 n false (by omega) (eta.getLast heta_ne).clause ≤ mu := by
    rw [heta_last_eq, hcl_pr]
    exact Nat.le_trans (sep_wBlockCount_mono (by omega) hsub0)
      (Nat.le_trans (wBlockCount_sigmaRestrict_le (by omega) i hc0') (hmu u0 hu0_lt))
  exact ⟨eta, hpr.1, heta_ne, heta_W, heta_dx, heta_anc, heta_res, heta_mu⟩

/-! ## Section 4: Block-Counting Lower Bound on `eta_i` (`Lemma 5.10`) -/

private def nodeIsAnyWAx (k n : Nat) :
    ExactDAGNode (chainNumVars k 1 n false) → Bool
  | .axiomNode c => isWClauseBool isWVar c
  | .resolveNode _ _ _ _ => false

private def nodeIsWBlockAx (k n : Nat) (hn : 0 < n) (j : Fin k) :
    ExactDAGNode (chainNumVars k 1 n false) → Bool
  | .axiomNode c =>
      isWClauseBool isWVar c &&
      match c with
      | lt :: _ => decide (wBlockOf? k 1 n false hn lt.var = some j)
      | [] => false
  | .resolveNode _ _ _ _ => false

private def wAxHits (k n : Nat) (hn : 0 < n) (j : Fin k)
    (nd : ExactDAGNode (chainNumVars k 1 n false)) (qStar : Nat) : Bool :=
  nodeIsWBlockAx k n hn j nd &&
  match nd with
  | .axiomNode c =>
      c.any (fun lt => decide (lt.var.1 = xVarCount k 1 false + j.1 * n + qStar))
  | .resolveNode _ _ _ _ => false

private def adjSign (k n : Nat) (j : Fin k) (qStar : Nat)
    (lt : Lit (chainNumVars k 1 n false)) : Bool :=
  if lt.var.1 < xVarCount k 1 false + j.1 * n + qStar then lt.sign else !lt.sign

private def HasEffectivePosNeg {k n : Nat} (hn : 0 < n) (j : Fin k) (qStar : Nat)
    (c : Clause (chainNumVars k 1 n false)) : Prop :=
  (∃ lt ∈ c, wBlockOf? k 1 n false hn lt.var = some j ∧ adjSign k n j qStar lt = true) ∧
  (∃ lt ∈ c, wBlockOf? k 1 n false hn lt.var = some j ∧ adjSign k n j qStar lt = false)

private def EmptyInBlock {k n : Nat} (hn : 0 < n) (j : Fin k)
    (c : Clause (chainNumVars k 1 n false)) : Prop :=
  ∀ lt ∈ c, wBlockOf? k 1 n false hn lt.var ≠ some j

private theorem list_sum_ite_one_le_of_unique {β : Type} (p : β → Bool) :
    ∀ us : List β, us.Nodup → (∀ a ∈ us, ∀ b ∈ us, p a = true → p b = true → a = b) →
      (us.map (fun u => if p u then 1 else 0)).sum ≤ 1
  | [], _, _ => Nat.zero_le _
  | a :: as, hnd, hu => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons]
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact list_sum_ite_one_le_of_unique p as hnd.2 fun x hx y hy =>
            hu x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      | true =>
          have hz : ∀ ys : List β, (∀ y ∈ ys, p y = false) →
              (ys.map (fun u => if p u then 1 else 0)).sum = 0 := by
            intro ys hy; induction ys with
            | nil => rfl
            | cons y ys' ih =>
                rw [List.map_cons, List.sum_cons, hy y List.mem_cons_self]
                simp [ih fun z hz' => hy z (List.mem_cons_of_mem _ hz')]
          have hrest : (as.map (fun u => if p u then 1 else 0)).sum = 0 :=
            hz as fun y hy => Bool.eq_false_iff.mpr fun hpy =>
              hnd.1 (hu y (List.mem_cons_of_mem _ hy) a List.mem_cons_self hpy hpa ▸ hy)
          rw [hrest]; simp

private theorem sum_fin_countP_le_countP {k : Nat} {α : Type} (xs : List α)
    (f : Fin k → α → Bool) (g : α → Bool)
    (huniq : ∀ a j₁ j₂, f j₁ a = true → f j₂ a = true → j₁ = j₂)
    (himp : ∀ j a, f j a = true → g a = true) :
    ((List.finRange k).map (fun j => xs.countP (f j))).sum ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hadd : ((List.finRange k).map (fun j => (x :: xs).countP (f j))).sum =
          ((List.finRange k).map (fun j => if f j x then 1 else 0)).sum +
          ((List.finRange k).map (fun j => xs.countP (f j))).sum := by
        have hstep : ∀ is : List (Fin k),
            (is.map (fun j => xs.countP (f j) + if f j x then 1 else 0)).sum =
            (is.map (fun j => if f j x then 1 else 0)).sum +
            (is.map (fun j => xs.countP (f j))).sum := by
          intro is; induction is with
          | nil => rfl
          | cons a as iha => simp only [List.map_cons, List.sum_cons]; omega
        rw [← hstep]
        congr 1; apply List.map_congr_left; intro j _; rw [List.countP_cons]
      have hhead : ((List.finRange k).map (fun j => if f j x then 1 else 0)).sum ≤
          if g x then 1 else 0 := by
        by_cases hgx : g x = true
        · simp only [hgx, ↓reduceIte]
          exact list_sum_ite_one_le_of_unique (fun j => f j x) (List.finRange k)
            (List.nodup_finRange k) (fun a _ b _ => huniq x a b)
        · have hgf : g x = false := Bool.eq_false_iff.mpr hgx
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ is : List (Fin k), (is.map (fun j => if f j x then 1 else 0)).sum = 0 := by
            intro is; induction is with
            | nil => rfl
            | cons a as iha =>
                rw [List.map_cons, List.sum_cons, iha]
                have hfa : f a x = false := Bool.eq_false_iff.mpr fun h => by
                  rw [himp a x h] at hgf; cases hgf
                rw [hfa]; rfl
          rw [hz]
      rw [hadd, List.countP_cons]; omega

private theorem wAx_count_le_two_mul_resolve {k n : Nat} (hk : 0 < k) (hn : 2 ≤ n)
    {nodes : List (ExactDAGNode (chainNumVars k 1 n false))}
    (hv : exactDAGNodesValid (ChainCNF k 1 n hk Nat.one_pos (by omega) false) nodes)
    (hne : nodes ≠ [])
    (hdepX : exactNodeDependsX isWVar nodes (nodes.length - 1) = true)
    (hanc : ∀ u < nodes.length, ExactDAGAncestor nodes u (nodes.length - 1)) :
    nodes.countP (nodeIsAnyWAx k n) ≤ 2 * nodes.countP exactDAGNodeIsResolve := by
  have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
  have h1 : nodes.countP (nodeIsAnyWAx k n) ≤
      ((List.range nodes.length).map (fun u =>
        if match nodes[u]? with | some nd => nodeIsAnyWAx k n nd | none => false then 1 else 0)).sum := by
    have hcnt : nodes.countP (nodeIsAnyWAx k n) =
        ((List.range nodes.length).filter (fun u =>
          match nodes[u]? with | some nd => nodeIsAnyWAx k n nd | none => false)).length := by
      clear hdepX hanc hv hne hlen_pos
      induction nodes with
      | nil => rfl
      | cons x xs ih =>
          rw [List.countP_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons,
            List.getElem?_cons_zero]
          by_cases hx : nodeIsAnyWAx k n x = true
          · simp only [hx, ↓reduceIte, List.length_cons, List.filter_map, List.length_map]
            rw [ih]; apply congrArg Nat.succ; apply congrArg List.length
            apply List.filter_congr; intro u _; rfl
          · have hxf : nodeIsAnyWAx k n x = false := Bool.eq_false_iff.mpr hx
            simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.filter_map, List.length_map]
            rw [ih]; apply congrArg List.length; apply List.filter_congr; intro u _; rfl
    rw [hcnt]
    induction List.range nodes.length with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        cases match nodes[a]? with | some nd => nodeIsAnyWAx k n nd | none => false <;>
          simp <;> omega
  have h2 : ((List.range nodes.length).map (fun u =>
        if match nodes[u]? with | some nd => nodeIsAnyWAx k n nd | none => false then 1 else 0)).sum ≤
      ((List.range nodes.length).map (fun u => exactDAGOutdegree nodes u)).sum := by
    have hle : ∀ (us : List Nat) (f g : Nat → Nat), (∀ u ∈ us, f u ≤ g u) →
        (us.map f).sum ≤ (us.map g).sum := fun us f g h => by
      induction us with
      | nil => exact Nat.le_refl 0
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    apply hle
    intro u hu
    have hu_lt := List.mem_range.mp hu
    rw [List.getElem?_eq_getElem hu_lt]
    by_cases hax : nodeIsAnyWAx k n (nodes[u]'hu_lt) = true
    · simp only [hax, ↓reduceIte]
      have hne_last : u < nodes.length - 1 := by
        by_contra hge
        have hue : u = nodes.length - 1 := by omega
        subst hue
        cases hnd : nodes[nodes.length - 1]'hu_lt with
        | resolveNode _ _ _ _ => rw [hnd] at hax; cases hax
        | axiomNode c =>
            rw [hnd] at hax
            have hq : nodes[nodes.length - 1]? = some (.axiomNode c) := by
              rw [List.getElem?_eq_getElem hu_lt, hnd]
            rw [exactNodeDependsX_axiom isWVar nodes hq] at hdepX
            dsimp only [nodeIsAnyWAx] at hax
            rw [hax] at hdepX; cases hdepX
      exact exactDAG_outdegree_pos_of_lt_ancestor hv (hanc u hu_lt) hne_last
    · have haxf : nodeIsAnyWAx k n (nodes[u]'hu_lt) = false := Bool.eq_false_iff.mpr hax
      simp only [haxf, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
  exact Nat.le_trans h1 (Nat.le_trans h2 (exactDAG_sum_outdegree_le_two_mul_resolve nodes nodes.length))

private theorem exists_false_of_filter_lt {α : Type} {l : List α} {p : α → Bool}
    (hlt : (l.filter p).length < l.length) : ∃ x ∈ l, p x = false := by
  induction l with
  | nil => simp at hlt
  | cons a as ih =>
      rw [List.filter_cons, List.length_cons] at hlt
      cases hpa : p a with
      | false => exact ⟨a, List.mem_cons_self, hpa⟩
      | true =>
          simp only [hpa, ↓reduceIte, List.length_cons] at hlt
          obtain ⟨x, hx, hpx⟩ := ih (by omega)
          exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

private theorem wAxHits_sum_le_two {k n : Nat} (hk : 2 ≤ k) (hn : 2 ≤ n) (j : Fin k)
    {nodes : List (ExactDAGNode (chainNumVars k 1 n false))}
    (hv : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) nodes)
    (nd : ExactDAGNode (chainNumVars k 1 n false)) (hnd : nd ∈ nodes) :
    ((List.range (n - 2)).map (fun q0 => if wAxHits k n (by omega) j nd (q0 + 1) then 1 else 0)).sum ≤
      if nodeIsWBlockAx k n (by omega) j nd then 2 else 0 := by
  by_cases hwb : nodeIsWBlockAx k n (by omega) j nd = true
  · simp only [hwb, ↓reduceIte]
    have hnd_get : ∃ idx, ∃ hidx : idx < nodes.length, nodes[idx]'hidx = nd := by
      obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hnd
      exact ⟨idx, hlt, heq⟩
    obtain ⟨idx, hidx, rfl⟩ := hnd_get
    have hvs := hv idx hidx
    cases hne : nodes[idx]'hidx with
    | resolveNode _ _ _ _ => rw [hne] at hwb; cases hwb
    | axiomNode c =>
        rw [hne] at hvs hwb
        have hW : isWClauseBool isWVar c = true := (Bool.and_eq_true _ _).mp hwb |>.1
        have hcW : c ∈ chainWClauses k 1 n false := by
          unfold ChainCNF at hvs
          rcases List.mem_append.mp hvs.1 with hW0 | hX0
          · exact hW0
          · exfalso
            unfold chainXClauses xTailClauses at hX0
            simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
              List.mem_cons, List.not_mem_nil, or_false] at hX0
            obtain ⟨r, _, hr⟩ := hX0
            have hx0_mem : ∃ x0 : Nat, ∃ hx0 : x0 < xVarCount k 1 false,
                ∃ sg, (⟨xVarIdx x0 hx0, sg⟩ : Lit (chainNumVars k 1 n false)) ∈ c := by
              by_cases hx0 : r.1 < xVarCount k 1 false
              · refine ⟨r.1, hx0, true, ?_⟩
                rcases hr with rfl | rfl <;>
                · unfold xChainClause aXStepLits
                  exact List.mem_append_right _ (List.mem_append_right _ (by simp [hx0]))
              · have hrk : r.1 < k := by simpa using r.2
                have hr0 : 0 < r.1 := by unfold xVarCount at hx0; simp at hx0; omega
                have hx1 : r.1 - 1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
                refine ⟨r.1 - 1, hx1, false, ?_⟩
                rcases hr with rfl | rfl <;>
                · unfold xChainClause aXStepLits
                  exact List.mem_append_right _ (List.mem_append_left _ (by simp [hr0]))
            obtain ⟨x0, hx0, sg, hmem⟩ := hx0_mem
            have hwt := (List.all_eq_true.mp hW) _ hmem
            dsimp [isWVar, xVarIdx] at hwt; exact absurd (of_decide_eq_true hwt) (by omega)
        unfold chainWClauses at hcW
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hcW
        obtain ⟨j0, _, q, _, hceq⟩ := hcW
        have hhit_lit : ∀ (l : Lit (chainNumVars k 1 n false)),
            ((List.range (n - 2)).map (fun q0 =>
              if decide (l.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) then 1 else 0)).sum ≤ 1 := by
          intro l
          refine list_sum_ite_one_le_of_unique
            (fun q0 => decide (l.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)))
            (List.range (n - 2)) List.nodup_range fun a _ b _ ha hb => ?_
          have ha' := of_decide_eq_true ha
          have hb' := of_decide_eq_true hb
          omega
        have hstep_c : ∀ l₁ l₂ : Lit (chainNumVars k 1 n false), c = [l₁, l₂] →
            ((List.range (n - 2)).map (fun q0 =>
              if wAxHits k n (by omega) j (.axiomNode c) (q0 + 1) then 1 else 0)).sum ≤ 2 := by
          intro l₁ l₂ rfl
          have hle1 : ((List.range (n - 2)).map (fun q0 =>
              if wAxHits k n (by omega) j (.axiomNode [l₁, l₂]) (q0 + 1) then 1 else 0)).sum ≤
              ((List.range (n - 2)).map (fun q0 =>
                (if decide (l₁.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) then 1 else 0) +
                (if decide (l₂.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) then 1 else 0))).sum := by
            have hmap_le : ∀ (us : List Nat) (f g : Nat → Nat), (∀ u ∈ us, f u ≤ g u) →
                (us.map f).sum ≤ (us.map g).sum := fun us f g h => by
              induction us with
              | nil => exact Nat.le_refl 0
              | cons a as ihu =>
                  simp only [List.map_cons, List.sum_cons]
                  exact Nat.add_le_add (h a List.mem_cons_self) (ihu fun y hy => h y (List.mem_cons_of_mem _ hy))
            apply hmap_le; intro q0 _
            dsimp only [wAxHits]
            cases hc1 : decide (l₁.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) <;>
              cases hc2 : decide (l₂.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) <;>
              simp [hc1, hc2, hwb]
          have hsplit : ∀ us : List Nat,
              (us.map (fun q0 =>
                (if decide (l₁.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) then 1 else 0) +
                (if decide (l₂.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) then 1 else 0))).sum =
              (us.map (fun q0 =>
                if decide (l₁.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) then 1 else 0)).sum +
              (us.map (fun q0 =>
                if decide (l₂.var.1 = xVarCount k 1 false + j.1 * n + (q0 + 1)) then 1 else 0)).sum := by
            intro us; induction us with
            | nil => rfl
            | cons a as ihu => simp only [List.map_cons, List.sum_cons]; omega
          rw [hsplit] at hle1
          exact Nat.le_trans hle1 (Nat.add_le_add (hhit_lit l₁) (hhit_lit l₂))
        rcases hceq with rfl | rfl <;> [exact hstep_c _ _ rfl; exact hstep_c _ _ rfl]
  · have hwbf : nodeIsWBlockAx k n (by omega) j nd = false := Bool.eq_false_iff.mpr hwb
    simp only [hwbf, Bool.false_eq_true, ↓reduceIte]
    have hz : ∀ us : List Nat,
        (us.map (fun q0 => if wAxHits k n (by omega) j nd (q0 + 1) then 1 else 0)).sum = 0 := by
      intro us; induction us with
      | nil => rfl
      | cons a as ih => rw [List.map_cons, List.sum_cons, ih]; simp [wAxHits, hwbf]
    rw [hz]

private theorem sep_lemma_5_10_step_hasEff {k n : Nat} (hn : 2 ≤ n) (j : Fin k) (qStar : Nat)
    {c₁ c₂ c : Clause (chainNumVars k 1 n false)} {piv : Fin (chainNumVars k 1 n false)}
    (hres : IsExactResolve c₁ c₂ piv c)
    (h1 : EmptyInBlock (by omega) j c₁ ∨ HasEffectivePosNeg (by omega) j qStar c₁)
    (h2 : EmptyInBlock (by omega) j c₂ ∨ HasEffectivePosNeg (by omega) j qStar c₂) :
    (HasEffectivePosNeg (by omega) j qStar c₁ → HasEffectivePosNeg (by omega) j qStar c) ∧
    (HasEffectivePosNeg (by omega) j qStar c₂ → HasEffectivePosNeg (by omega) j qStar c) ∧
    (EmptyInBlock (by omega) j c ∨ HasEffectivePosNeg (by omega) j qStar c) := by
  have hL : HasEffectivePosNeg (by omega) j qStar c₁ → HasEffectivePosNeg (by omega) j qStar c := by
    intro hpn1
    rcases h2 with hemp2 | hpn2
    · have hp_ne : wBlockOf? k 1 n false (by omega) piv ≠ some j := hemp2 ⟨piv, false⟩ hres.2.1
      refine ⟨?_, ?_⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.1
        have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.2
        have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
    · by_cases hpj : wBlockOf? k 1 n false (by omega) piv = some j
      · have hopp : adjSign k n j qStar ⟨piv, true⟩ = !adjSign k n j qStar ⟨piv, false⟩ := by
          dsimp only [adjSign]; split_ifs <;> rfl
        cases hsg : adjSign k n j qStar ⟨piv, true⟩ with
        | true =>
            have hsf : adjSign k n j qStar ⟨piv, false⟩ = false := by
              rw [hsg] at hopp; exact Bool.eq_false_iff.mpr fun h => by rw [h] at hopp; cases hopp
            obtain ⟨lt1, hlt1, hwb1, ha1⟩ := hpn1.2
            obtain ⟨lt2, hlt2, hwb2, ha2⟩ := hpn2.1
            have hne1 : lt1 ≠ ⟨piv, true⟩ := fun heq => by rw [heq, hsg] at ha1; cases ha1
            have hne2 : lt2 ≠ ⟨piv, false⟩ := fun heq => by rw [heq, hsf] at ha2; cases ha2
            exact ⟨⟨lt2, (hres.2.2 lt2).mpr (Or.inr ⟨hlt2, hne2⟩), hwb2, ha2⟩,
                   ⟨lt1, (hres.2.2 lt1).mpr (Or.inl ⟨hlt1, hne1⟩), hwb1, ha1⟩⟩
        | false =>
            have hst : adjSign k n j qStar ⟨piv, false⟩ = true := by
              rw [hsg] at hopp; exact Bool.eq_true_of_not_eq_false fun h => by rw [h] at hopp; cases hopp
            obtain ⟨lt1, hlt1, hwb1, ha1⟩ := hpn1.1
            obtain ⟨lt2, hlt2, hwb2, ha2⟩ := hpn2.2
            have hne1 : lt1 ≠ ⟨piv, true⟩ := fun heq => by rw [heq, hsg] at ha1; cases ha1
            have hne2 : lt2 ≠ ⟨piv, false⟩ := fun heq => by rw [heq, hst] at ha2; cases ha2
            exact ⟨⟨lt1, (hres.2.2 lt1).mpr (Or.inl ⟨hlt1, hne1⟩), hwb1, ha1⟩,
                   ⟨lt2, (hres.2.2 lt2).mpr (Or.inr ⟨hlt2, hne2⟩), hwb2, ha2⟩⟩
      · refine ⟨?_, ?_⟩
        · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.1
          have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hpj hwb
          exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
        · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.2
          have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hpj hwb
          exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
  have hR : HasEffectivePosNeg (by omega) j qStar c₂ → HasEffectivePosNeg (by omega) j qStar c := by
    intro hpn2
    rcases h1 with hemp1 | hpn1
    · have hp_ne : wBlockOf? k 1 n false (by omega) piv ≠ some j := hemp1 ⟨piv, true⟩ hres.1
      refine ⟨?_, ?_⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn2.1
        have hne : lt ≠ ⟨piv, false⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inr ⟨hlt, hne⟩), hwb, hadj⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn2.2
        have hne : lt ≠ ⟨piv, false⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inr ⟨hlt, hne⟩), hwb, hadj⟩
    · exact hL hpn1
  refine ⟨hL, hR, ?_⟩
  rcases h1 with hemp1 | hpn1
  · rcases h2 with hemp2 | hpn2
    · left; intro lt hlt
      rcases (hres.2.2 lt).mp hlt with ⟨hl, _⟩ | ⟨hr, _⟩
      · exact hemp1 lt hl
      · exact hemp2 lt hr
    · right; exact hR hpn2
  · right; exact hL hpn1

/-- **`[VLFK23, Lemma 5.10]`:** Every pruned `ChainCNF k 1 n false` derivation of a `W`-supported
clause that depends on an `X`-axiom uses at least `(n - 2)(k - µ(C))/4` resolution inferences. -/
theorem lemma_5_10_wAx_lower_bound {k n : Nat} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {nodes : List (ExactDAGNode (chainNumVars k 1 n false))}
    (hv : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) nodes)
    (hne : nodes ≠ [])
    (hW : isWClauseBool isWVar (nodes.getLast hne).clause = true)
    (hdepX : exactNodeDependsX isWVar nodes (nodes.length - 1) = true)
    (hanc : ∀ u < nodes.length, ExactDAGAncestor nodes u (nodes.length - 1)) :
    (n - 2) * (k - wBlockCount k 1 n false (by omega) (nodes.getLast hne).clause) ≤
      4 * nodes.countP exactDAGNodeIsResolve := by
  let hn_pos : 0 < n := by omega
  have hper_j : ∀ j : Fin k, j ∉ wBlocksOfClause k 1 n false hn_pos (nodes.getLast hne).clause →
      n - 2 ≤ 2 * nodes.countP (nodeIsWBlockAx k n hn_pos j) := by
    intro j hj_not
    by_contra hlt_cnt
    have hlt_n : 2 * nodes.countP (nodeIsWBlockAx k n hn_pos j) < n - 2 := Nat.lt_of_not_le hlt_cnt
    let hitQ : Nat → Bool := fun q0 => nodes.any (fun nd => wAxHits k n hn_pos j nd (q0 + 1))
    have hsum_rows :
        ((List.range (n - 2)).filter hitQ).length ≤
        ((List.range (n - 2)).map (fun q0 =>
          (nodes.map (fun nd => if wAxHits k n hn_pos j nd (q0 + 1) then 1 else 0)).sum)).sum := by
      have h1 : ((List.range (n - 2)).filter hitQ).length =
          ((List.range (n - 2)).map (fun q0 => if hitQ q0 then 1 else 0)).sum := by
        induction List.range (n - 2) with
        | nil => rfl
        | cons a as iha =>
            rw [List.filter_cons, List.map_cons, List.sum_cons]
            cases ha : hitQ a <;> (simp [iha]; try omega)
      rw [h1]
      have hmap_le : ∀ (us : List Nat) (f g : Nat → Nat), (∀ u ∈ us, f u ≤ g u) →
          (us.map f).sum ≤ (us.map g).sum := fun us f g h => by
        induction us with
        | nil => exact Nat.le_refl 0
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      apply hmap_le
      intro q0 _
      by_cases hhq : hitQ q0 = true
      · simp only [hhq, ↓reduceIte]
        obtain ⟨nd, hnd_m, hnd_t⟩ := List.any_eq_true.mp hhq
        have hany_ge : ∀ (nds : List (ExactDAGNode (chainNumVars k 1 n false)))
            (p : ExactDAGNode (chainNumVars k 1 n false) → Bool),
            (∃ y ∈ nds, p y = true) → 1 ≤ (nds.map (fun y => if p y then 1 else 0)).sum := by
          intro nds p ⟨y, hy, hpy⟩
          induction nds with
          | nil => cases hy
          | cons x xs ihx =>
              rw [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hy with rfl | hm'
              · rw [hpy]; simp
              · have := ihx hm'; omega
        exact hany_ge nodes (fun nd => wAxHits k n hn_pos j nd (q0 + 1)) ⟨nd, hnd_m, hnd_t⟩
      · have hhqf : hitQ q0 = false := Bool.eq_false_iff.mpr hhq
        simp only [hhqf, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
    have hswap : ∀ (qs : List Nat) (nds : List (ExactDAGNode (chainNumVars k 1 n false))),
        (qs.map (fun q0 => (nds.map (fun nd => if wAxHits k n hn_pos j nd (q0 + 1) then 1 else 0)).sum)).sum =
        (nds.map (fun nd => (qs.map (fun q0 => if wAxHits k n hn_pos j nd (q0 + 1) then 1 else 0)).sum)).sum := by
      intro qs nds
      induction qs with
      | nil =>
          rw [List.map_nil, List.sum_nil]
          have h0 : ∀ ys : List (ExactDAGNode (chainNumVars k 1 n false)),
              (ys.map (fun _ => 0)).sum = 0 := fun ys => by
            induction ys with
            | nil => rfl
            | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
          exact (h0 nds).symm
      | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, iha]
          have hadd : ∀ xs : List (ExactDAGNode (chainNumVars k 1 n false)),
              (xs.map (fun nd => if wAxHits k n hn_pos j nd (a + 1) then 1 else 0)).sum +
              (xs.map (fun nd => (as.map (fun q0 =>
                if wAxHits k n hn_pos j nd (q0 + 1) then 1 else 0)).sum)).sum =
              (xs.map (fun nd => (if wAxHits k n hn_pos j nd (a + 1) then 1 else 0) +
                (as.map (fun q0 => if wAxHits k n hn_pos j nd (q0 + 1) then 1 else 0)).sum)).sum := by
            intro xs; induction xs with
            | nil => rfl
            | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
          rw [hadd]
    have hsum_cols :
        (nodes.map (fun nd => ((List.range (n - 2)).map (fun q0 =>
          if wAxHits k n hn_pos j nd (q0 + 1) then 1 else 0)).sum)).sum ≤
        2 * nodes.countP (nodeIsWBlockAx k n hn_pos j) := by
      have h2m : 2 * nodes.countP (nodeIsWBlockAx k n hn_pos j) =
          (nodes.map (fun nd => if nodeIsWBlockAx k n hn_pos j nd then 2 else 0)).sum := by
        have hgen : ∀ (nds : List (ExactDAGNode (chainNumVars k 1 n false)))
            (p : ExactDAGNode (chainNumVars k 1 n false) → Bool),
            2 * nds.countP p = (nds.map (fun nd => if p nd then 2 else 0)).sum := fun nds p => by
          induction nds with
          | nil => rfl
          | cons a as ih =>
              rw [List.countP_cons, List.map_cons, List.sum_cons]
              cases hpa : p a <;> (simp; try omega)
        exact hgen nodes (nodeIsWBlockAx k n hn_pos j)
      rw [h2m]
      have hle_nd : ∀ nd ∈ nodes,
          ((List.range (n - 2)).map (fun q0 => if wAxHits k n hn_pos j nd (q0 + 1) then 1 else 0)).sum ≤
          if nodeIsWBlockAx k n hn_pos j nd then 2 else 0 := fun nd hnd =>
        wAxHits_sum_le_two hk hn j hv nd hnd
      have hgen_sum : ∀ (nds : List (ExactDAGNode (chainNumVars k 1 n false)))
          (f g : ExactDAGNode (chainNumVars k 1 n false) → Nat), (∀ nd ∈ nds, f nd ≤ g nd) →
          (nds.map f).sum ≤ (nds.map g).sum := fun nds f g h => by
        induction nds with
        | nil => exact Nat.le_refl 0
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact hgen_sum nodes _ _ hle_nd
    rw [hswap] at hsum_rows
    have hlt_filt : ((List.range (n - 2)).filter hitQ).length < (List.range (n - 2)).length := by
      rw [List.length_range]; exact Nat.lt_of_le_of_lt (Nat.le_trans hsum_rows hsum_cols) hlt_n
    obtain ⟨q0, hq0_m, hq0_f⟩ := exists_false_of_filter_lt hlt_filt
    have hq0_lt := List.mem_range.mp hq0_m
    let qStar := q0 + 1
    have hno_hit : ∀ nd ∈ nodes, wAxHits k n hn_pos j nd qStar = false := fun nd hnd =>
      Bool.eq_false_iff.mpr fun h => by
        have ht : hitQ q0 = true := List.any_eq_true.mpr ⟨nd, hnd, h⟩
        rw [ht] at hq0_f; cases hq0_f
    have h_inv : ∀ u, (hu : u < nodes.length) →
        EmptyInBlock hn_pos j (nodes[u]'hu).clause ∨
        HasEffectivePosNeg hn_pos j qStar (nodes[u]'hu).clause := by
      intro u
      induction u using Nat.strong_induction_on with
      | h u ih =>
          intro hu
          have hsu := hv u hu
          cases hnd : nodes[u]'hu with
          | axiomNode c =>
              rw [hnd] at hsu
              unfold ChainCNF at hsu
              rcases List.mem_append.mp hsu.1 with hW0 | hX0
              · have hW0_orig := hW0
                unfold chainWClauses at hW0
                simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hW0
                obtain ⟨j0, _, q, _, hceq⟩ := hW0
                by_cases hj0 : j0 = j
                · subst j0
                  have hwb_true : nodeIsWBlockAx k n hn_pos j (nodes[u]'hu) = true := by
                    rw [hnd]; dsimp only [nodeIsWBlockAx]; rw [Bool.and_eq_true]
                    have hw_c := List.all_eq_true.mpr (chainWClauses_all_wVars c hW0_orig)
                    refine ⟨hw_c, ?_⟩
                    rcases hceq with rfl | rfl <;>
                    · dsimp [wEqClause]; exact decide_eq_true (wBlockOf_wVarIdx hn_pos j _)
                  have hnh := hno_hit (nodes[u]'hu) (List.getElem_mem hu)
                  rw [hnd] at hwb_true hnh
                  dsimp only [wAxHits] at hnh
                  rw [hwb_true, Bool.true_and, List.any_eq_false] at hnh
                  have hne_q0 : q.1 ≠ qStar := fun heq => by
                    rcases hceq with rfl | rfl <;>
                    · have := hnh _ List.mem_cons_self
                      apply this; simp [wVarIdx, heq]
                  have hne_q1 : q.1 + 1 ≠ qStar := fun heq => by
                    rcases hceq with rfl | rfl <;>
                    · have := hnh _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      apply this; simp [wVarIdx, heq]
                  right
                  have hlt_lt_or_gt : (q.1 < qStar ∧ q.1 + 1 < qStar) ∨ (qStar < q.1 ∧ qStar < q.1 + 1) := by
                    omega
                  have hmk : ∀ sg : Bool,
                      (c = wEqClause j q.1 (Nat.add_lt_of_lt_sub q.2) sg) →
                      HasEffectivePosNeg hn_pos j qStar c := fun sg hce => by
                    subst hce
                    rcases hlt_lt_or_gt with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · have hadj1 : adjSign k n j qStar ⟨wVarIdx j ⟨q.1, by omega⟩, sg⟩ = sg := by
                        dsimp [adjSign, wVarIdx]
                        simp [(by omega : xVarCount k 1 false + j.1 * n + q.1 <
                          xVarCount k 1 false + j.1 * n + qStar)]
                      have hadj2 : adjSign k n j qStar ⟨wVarIdx j ⟨q.1 + 1, by have := q.2; omega⟩, !sg⟩ =
                          !sg := by
                        dsimp [adjSign, wVarIdx]
                        simp [(by omega : xVarCount k 1 false + j.1 * n + (q.1 + 1) <
                          xVarCount k 1 false + j.1 * n + qStar)]
                      cases sg
                      · exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj2⟩,
                               ⟨_, List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj1⟩⟩
                      · exact ⟨⟨_, List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj1⟩,
                               ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj2⟩⟩
                    · have hadj1 : adjSign k n j qStar ⟨wVarIdx j ⟨q.1, by omega⟩, sg⟩ = !sg := by
                        dsimp [adjSign, wVarIdx]
                        have hnlt : ¬ (xVarCount k 1 false + j.1 * n + q.1 <
                            xVarCount k 1 false + j.1 * n + qStar) := by omega
                        simp [hnlt]
                      have hadj2 : adjSign k n j qStar ⟨wVarIdx j ⟨q.1 + 1, by have := q.2; omega⟩, !sg⟩ =
                          sg := by
                        dsimp [adjSign, wVarIdx]
                        have hnlt : ¬ (xVarCount k 1 false + j.1 * n + (q.1 + 1) <
                            xVarCount k 1 false + j.1 * n + qStar) := by omega
                        simp [hnlt]
                      cases sg
                      · exact ⟨⟨_, List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj1⟩,
                               ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj2⟩⟩
                      · exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj2⟩,
                               ⟨_, List.mem_cons_self, wBlockOf_wVarIdx (by omega) j _, hadj1⟩⟩
                  rcases hceq with hce | hce <;> [exact hmk true hce; exact hmk false hce]
                · left; intro lt hlt hwb
                  rcases hceq with rfl | rfl <;>
                  · cases hlt with
                    | head => rw [wBlockOf_wVarIdx] at hwb; exact hj0 (Option.some.inj hwb)
                    | tail _ hlt =>
                        cases hlt with
                        | head => rw [wBlockOf_wVarIdx] at hwb; exact hj0 (Option.some.inj hwb)
                        | tail _ h => cases h
              · unfold chainXClauses xTailClauses at hX0
                simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
                  List.mem_cons, List.not_mem_nil, or_false] at hX0
                obtain ⟨r, _, hrb⟩ := hX0
                by_cases hrj : r.1 % k = j.1
                · right
                  have hj_eq : (⟨r.1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hrj
                  have hmkX : ∀ b : Bool,
                      c = xChainClause (k := k) (m := 1) (n := n) (hasTail := false)
                        (by omega) (by omega) r b →
                      HasEffectivePosNeg (by omega) j qStar c := fun b hce => by
                    subst hce
                    have hm0 : (⟨wVarIdx j ⟨0, by omega⟩, !b⟩ : Lit (chainNumVars k 1 n false)) ∈
                        xChainClause (by omega) (by omega) r b := by
                      unfold xChainClause aGuardLits; rw [← hj_eq]
                      exact List.mem_append_left _ List.mem_cons_self
                    have hmn1 : (⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩ : Lit (chainNumVars k 1 n false)) ∈
                        xChainClause (by omega) (by omega) r b := by
                      unfold xChainClause aGuardLits; rw [← hj_eq]
                      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have ha0 : adjSign k n j qStar ⟨wVarIdx j ⟨0, by omega⟩, !b⟩ = !b := by
                      dsimp [adjSign, wVarIdx]; split_ifs <;> [rfl; omega]
                    have han1 : adjSign k n j qStar ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩ = b := by
                      dsimp [adjSign, wVarIdx]
                      have hnlt : ¬ (xVarCount k 1 false + j.1 * n + (n - 1) <
                          xVarCount k 1 false + j.1 * n + qStar) := by omega
                      simp [hnlt]
                    cases b
                    · exact ⟨⟨_, hm0, wBlockOf_wVarIdx (by omega) j _, ha0⟩,
                             ⟨_, hmn1, wBlockOf_wVarIdx (by omega) j _, han1⟩⟩
                    · exact ⟨⟨_, hmn1, wBlockOf_wVarIdx (by omega) j _, han1⟩,
                             ⟨_, hm0, wBlockOf_wVarIdx (by omega) j _, ha0⟩⟩
                  rcases hrb with hce | hce <;> [exact hmkX true hce; exact hmkX false hce]
                · left; intro lt hlt hwb
                  have hxmem : ∀ b : Bool,
                      c = xChainClause (k := k) (m := 1) (n := n) (hasTail := false)
                        (by omega) (by omega) r b → False := fun b hce => by
                    subst hce
                    unfold xChainClause aGuardLits aXStepLits at hlt
                    rcases List.mem_append.mp hlt with hgd | hxs
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgd
                      rcases hgd with rfl | rfl <;>
                      · rw [wBlockOf_wVarIdx] at hwb; exact hrj (congrArg Fin.val (Option.some.inj hwb))
                    rcases List.mem_append.mp hxs with hl | hr
                    · split_ifs at hl <;> simp at hl
                      subst hl; rw [wBlockOf_xVarIdx] at hwb; cases hwb
                    · split_ifs at hr <;> simp at hr
                      subst hr; rw [wBlockOf_xVarIdx] at hwb; cases hwb
                  rcases hrb with hce | hce <;> [exact hxmem true hce; exact hxmem false hce]
          | resolveNode iL iR piv cl =>
              rw [hnd] at hsu
              obtain ⟨hLu, hRu, nL, nR, hnL, hnR, hres, _⟩ := hsu
              have hiL_lt : iL < nodes.length := Nat.lt_trans hLu hu
              have hiR_lt : iR < nodes.length := Nat.lt_trans hRu hu
              have hnL_eq : nodes[iL]'hiL_lt = nL :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
              have hnR_eq : nodes[iR]'hiR_lt = nR :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
              have h1 := ih iL hLu hiL_lt; rw [hnL_eq] at h1
              have h2 := ih iR hRu hiR_lt; rw [hnR_eq] at h2
              exact (sep_lemma_5_10_step_hasEff hn j qStar hres h1 h2).2.2
    have h_anc_mono : ∀ {a u : Nat}, ExactDAGAncestor nodes a u →
        ∀ ha : a < nodes.length, ∀ hu : u < nodes.length,
        HasEffectivePosNeg (by omega) j qStar (nodes[a]'ha).clause →
        HasEffectivePosNeg (by omega) j qStar (nodes[u]'hu).clause := by
      intro a u hanc_au
      induction hanc_au with
      | refl _ => intro _ _ h; exact h
      | @stepL iL iR j0 v0 c0 hj0 hget _ ih =>
          intro ha0 hj0' hstart
          have hsu := hv j0 hj0
          have hnd : nodes[j0]'hj0 = .resolveNode iL iR v0 c0 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hj0, hget])
          rw [hnd] at hsu
          obtain ⟨hLj, hRj, nL, nR, hnL, hnR, hres, _⟩ := hsu
          have hiL_lt : iL < nodes.length := Nat.lt_trans hLj hj0
          have hiR_lt : iR < nodes.length := Nat.lt_trans hRj hj0
          have hnL_eq : nodes[iL]'hiL_lt = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
          have hnR_eq : nodes[iR]'hiR_lt = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
          have hL_eff := ih ha0 hiL_lt hstart; rw [hnL_eq] at hL_eff
          have h1 := h_inv iL hiL_lt; rw [hnL_eq] at h1
          have h2 := h_inv iR hiR_lt; rw [hnR_eq] at h2
          have hstep := (sep_lemma_5_10_step_hasEff hn j qStar hres h1 h2).1 hL_eff
          rw [hnd]; exact hstep
      | @stepR iL iR j0 v0 c0 hj0 hget _ ih =>
          intro ha0 hj0' hstart
          have hsu := hv j0 hj0
          have hnd : nodes[j0]'hj0 = .resolveNode iL iR v0 c0 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hj0, hget])
          rw [hnd] at hsu
          obtain ⟨hLj, hRj, nL, nR, hnL, hnR, hres, _⟩ := hsu
          have hiL_lt : iL < nodes.length := Nat.lt_trans hLj hj0
          have hiR_lt : iR < nodes.length := Nat.lt_trans hRj hj0
          have hnL_eq : nodes[iL]'hiL_lt = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
          have hnR_eq : nodes[iR]'hiR_lt = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
          have hR_eff := ih ha0 hiR_lt hstart; rw [hnR_eq] at hR_eff
          have h1 := h_inv iL hiL_lt; rw [hnL_eq] at h1
          have h2 := h_inv iR hiR_lt; rw [hnR_eq] at h2
          have hstep := (sep_lemma_5_10_step_hasEff hn j qStar hres h1 h2).2.1 hR_eff
          rw [hnd]; exact hstep
    obtain ⟨a, b, ha_anc, ha_ax⟩ := lemma_5_4_uses_all_A hk hn hv hne hW hdepX j
    have ha_le := (exactDAGAncestor_le (fun m hm => by
      have hs := hv m hm
      cases hnd : nodes[m] with
      | axiomNode _ => trivial
      | resolveNode _ _ _ _ => rw [hnd] at hs; exact ⟨hs.1, hs.2.1⟩) ha_anc).1
    have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
    have hlast_lt : nodes.length - 1 < nodes.length := Nat.sub_lt hlen_pos Nat.one_pos
    have ha_lt : a < nodes.length := Nat.lt_of_le_of_lt ha_le hlast_lt
    have ha_nd : nodes[a]'ha_lt =
        .axiomNode (xChainClause (by omega) (by omega) ⟨j.1, by have := j.2; omega⟩ b) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem ha_lt, ha_ax])
    have ha_eff : HasEffectivePosNeg (by omega) j qStar (nodes[a]'ha_lt).clause := by
      rw [ha_nd]
      have hm0 : (⟨wVarIdx j ⟨0, by omega⟩, !b⟩ : Lit (chainNumVars k 1 n false)) ∈
          xChainClause (by omega) (by omega) ⟨j.1, by have := j.2; omega⟩ b := by
        unfold xChainClause aGuardLits
        have hjf : (⟨j.1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.2)
        rw [hjf]; exact List.mem_append_left _ List.mem_cons_self
      have hmn1 : (⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩ : Lit (chainNumVars k 1 n false)) ∈
          xChainClause (by omega) (by omega) ⟨j.1, by have := j.2; omega⟩ b := by
        unfold xChainClause aGuardLits
        have hjf : (⟨j.1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.2)
        rw [hjf]; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha0 : adjSign k n j qStar ⟨wVarIdx j ⟨0, by omega⟩, !b⟩ = !b := by
        dsimp [adjSign, wVarIdx]; split_ifs <;> [rfl; omega]
      have han1 : adjSign k n j qStar ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩ = b := by
        dsimp [adjSign, wVarIdx]
        have hnlt : ¬ (xVarCount k 1 false + j.1 * n + (n - 1) <
            xVarCount k 1 false + j.1 * n + qStar) := by omega
        simp [hnlt]
      cases b
      · exact ⟨⟨_, hm0, wBlockOf_wVarIdx (by omega) j _, ha0⟩,
               ⟨_, hmn1, wBlockOf_wVarIdx (by omega) j _, han1⟩⟩
      · exact ⟨⟨_, hmn1, wBlockOf_wVarIdx (by omega) j _, han1⟩,
               ⟨_, hm0, wBlockOf_wVarIdx (by omega) j _, ha0⟩⟩
    have hlast_eff := h_anc_mono ha_anc ha_lt hlast_lt ha_eff
    rw [← List.getLast_eq_getElem hne] at hlast_eff
    obtain ⟨lt, hlt, hwb, _⟩ := hlast_eff.1
    exact hj_not (by
      unfold wBlocksOfClause
      exact List.mem_filter.mpr ⟨List.mem_finRange j,
        List.any_eq_true.mpr ⟨lt, hlt, decide_eq_true hwb⟩⟩)
  let J := wBlocksOfClause k 1 n false hn_pos (nodes.getLast hne).clause
  let Jbar := (List.finRange k).filter (fun j => !memBool j J)
  have hk_le : k - wBlockCount k 1 n false hn_pos (nodes.getLast hne).clause ≤ Jbar.length := by
    have hpart : ∀ (xs : List (Fin k)) (p : Fin k → Bool),
        (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
      intro xs p; induction xs with
      | nil => rfl
      | cons a as ih =>
          rw [List.filter_cons, List.filter_cons, List.length_cons]
          cases hpa : p a <;> (simp; try omega)
    have htot : ((List.finRange k).filter (fun j => memBool j J)).length + Jbar.length = k := by
      simpa [List.length_finRange] using hpart (List.finRange k) (fun j => memBool j J)
    have hJ_le : ((List.finRange k).filter (fun j => memBool j J)).length ≤
        wBlockCount k 1 n false hn_pos (nodes.getLast hne).clause := by
      apply nodup_length_le_of_subset _ J (List.Nodup.filter _ (List.nodup_finRange k))
      intro j hj
      exact (dagMemBool_eq_true _ _).mp (List.mem_filter.mp hj).2
    omega
  have hsum_jbar : (n - 2) * Jbar.length ≤
      2 * (Jbar.map (fun j => nodes.countP (nodeIsWBlockAx k n hn_pos j))).sum := by
    have hjbar_mem : ∀ j ∈ Jbar, n - 2 ≤ 2 * nodes.countP (nodeIsWBlockAx k n hn_pos j) := fun j hj =>
      hper_j j (fun hmem => by
        have hf := (List.mem_filter.mp hj).2
        rw [(dagMemBool_eq_true j J).mpr hmem] at hf; cases hf)
    have hgen_jbar : ∀ (js : List (Fin k)) (f : Fin k → Nat), (∀ j ∈ js, n - 2 ≤ 2 * f j) →
        (n - 2) * js.length ≤ 2 * (js.map f).sum := fun js f hf => by
      induction js with
      | nil => simp
      | cons a as ih =>
          rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.mul_add]
          have h1 := hf a List.mem_cons_self
          have h2 := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
          omega
    exact hgen_jbar Jbar (fun j => nodes.countP (nodeIsWBlockAx k n hn_pos j)) hjbar_mem
  have hsub_sum : (Jbar.map (fun j => nodes.countP (nodeIsWBlockAx k n hn_pos j))).sum ≤
      ((List.finRange k).map (fun j => nodes.countP (nodeIsWBlockAx k n hn_pos j))).sum := by
    have hnodup : Jbar.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
    have hsub : ∀ j ∈ Jbar, j ∈ List.finRange k := fun j _ => List.mem_finRange j
    have hgen : ∀ (xs ys : List (Fin k)) (f : Fin k → Nat),
        xs.Nodup → (∀ x ∈ xs, x ∈ ys) → (xs.map f).sum ≤ (ys.map f).sum := by
      intro xs ys f hnd hsub
      induction xs generalizing ys with
      | nil => exact Nat.zero_le _
      | cons a as ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons]
          have ha : a ∈ ys := hsub a List.mem_cons_self
          obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem ha
          have ih' := ih (ys1 ++ ys2) hnd.2 fun b hb => by
            have hm := hsub b (List.mem_cons_of_mem _ hb)
            rcases List.mem_append.mp hm with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact absurd hb hnd.1
              · exact List.mem_append_right _ h2'
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih' ⊢
          omega
    exact hgen Jbar (List.finRange k) _ hnodup hsub
  have hfin_sum : ((List.finRange k).map (fun j => nodes.countP (nodeIsWBlockAx k n hn_pos j))).sum ≤
      nodes.countP (nodeIsAnyWAx k n) := by
    refine sum_fin_countP_le_countP nodes (nodeIsWBlockAx k n hn_pos) (nodeIsAnyWAx k n) ?_ ?_
    · intro nd j₁ j₂ h1 h2
      cases nd with
      | resolveNode _ _ _ _ => cases h1
      | axiomNode c =>
          dsimp only [nodeIsWBlockAx] at h1 h2
          rw [Bool.and_eq_true] at h1 h2
          cases c with
          | nil => cases h1.2
          | cons lt _ =>
              exact Option.some.inj ((of_decide_eq_true h1.2).symm.trans (of_decide_eq_true h2.2))
    · intro j nd h
      cases nd with
      | resolveNode _ _ _ _ => cases h
      | axiomNode c => dsimp only [nodeIsWBlockAx, nodeIsAnyWAx] at h ⊢; exact (Bool.and_eq_true _ _).mp h |>.1
  have hax_res := wAx_count_le_two_mul_resolve (by omega) hn hv hne hdepX hanc
  calc (n - 2) * (k - wBlockCount k 1 n false hn_pos (nodes.getLast hne).clause)
      ≤ (n - 2) * Jbar.length := Nat.mul_le_mul_left _ hk_le
    _ ≤ 2 * (Jbar.map (fun j => nodes.countP (nodeIsWBlockAx k n hn_pos j))).sum := hsum_jbar
    _ ≤ 2 * ((List.finRange k).map (fun j => nodes.countP (nodeIsWBlockAx k n hn_pos j))).sum :=
          Nat.mul_le_mul_left 2 hsub_sum
    _ ≤ 2 * nodes.countP (nodeIsAnyWAx k n) := Nat.mul_le_mul_left 2 hfin_sum
    _ ≤ 4 * nodes.countP exactDAGNodeIsResolve := by omega

end PNP.MergeResolutionSeparation

