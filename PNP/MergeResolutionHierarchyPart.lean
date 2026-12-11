/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG
import PNP.MergeResolutionPrune
import PNP.MergeResolutionLowerBound
import PNP.MergeResolutionSeparation
import PNP.MergeResolutionConsequences
import PNP.MergeResolutionHierarchyBase

/-!
# Generalized Partitioning & Block-Counting Engine for Merge Resolution (`Section 6`)

This module formalizes the generalized `Lemmas 5.7–5.9` interval decomposition and pruned
derivation extraction for `ExtChainCNF spec` (extending `MergeResolutionSeparation` &
`MergeResolutionHierarchyBase`) used across the `Section 6` separating formulas of Vinyals, Li,
Fleming, Kolokolova, and Ganesh (*SAT 2023*, `https://doi.org/10.4230/LIPIcs.SAT.2023.27`;
preprint `arXiv:2304.09422v1`, `https://doi.org/10.48550/arXiv.2304.09422`):

1. **`sigmaRestrictExt` & `rClauseVarsExt` (`Lemma 5.7`):** Interval restriction keeping block `i`
   of `X`-variables while preserving all `W`-variables and per-block `extra` variables.
2. **`inPartExt` & Overlap Bound (`Lemma 5.8`):** At most two parts own any resolution node.
3. **`partRunExt` (`Lemma 5.9`):** Extracts pruned single-chain derivations `eta_i` over
   `ExtChainCNF spec k 1 n false` preserving `W`-support, `X`-dependence, and `wBlockCountExt`.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionHierarchyPart

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.CDCLAssertingLearningCore
open PNP.MergeResolutionCore
open PNP.MergeResolutionDAG
open PNP.MergeResolutionPrune
open PNP.MergeResolutionLowerBound
open PNP.MergeResolutionSeparation
open PNP.MergeResolutionConsequences
open PNP.MergeResolutionHierarchyBase

/-! ## Section 1: `sigmaRestrictExt`, `rClauseVarsExt`, & `Lemma 5.7` -/

/-- Interval restriction `sigma_i` (`i : Fin m`) on `ExtChainCNF`: keeps block `i` of `X` active,
fixes earlier `X` to `true` and later `X` to `false`, and maps all `w_{j, q}` and `extra j e`
injectively. -/
def sigmaRestrictExt (k m n extra : Nat) (hasTail : Bool) (hn : 0 < n) (i : Fin m) :
    Fin (extNumVars k m n hasTail extra) →
      Sum (Fin (extNumVars k 1 n false extra)) Bool := fun u =>
  if _hu : u.1 < xVarCount k m hasTail then
    if _hlo : u.1 < i.1 * k then .inr true
    else if _hhi : u.1 < i.1 * k + (k - 1) then
      .inl (xVarExtIdx (u.1 - i.1 * k) (by unfold xVarCount; simp; omega))
    else .inr false
  else
    let off := u.1 - xVarCount k m hasTail
    have hoff : off < k * (n + extra) := by have := u.2; unfold extNumVars at this; omega
    let j : Fin k := ⟨off / (n + extra),
      (Nat.div_lt_iff_lt_mul (by omega : 0 < n + extra)).mpr hoff⟩
    let r := off % (n + extra)
    have hr : r < n + extra := Nat.mod_lt _ (by omega : 0 < n + extra)
    if hrn : r < n then .inl (wVarExtIdx j ⟨r, hrn⟩)
    else .inl (extraVarExtIdx j ⟨r - n, by omega⟩)

private theorem sigmaRestrictExt_xVarIdx {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {r : Nat} (hr : r < xVarCount k m hasTail) :
    sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx r hr) =
      if _hlo : r < i.1 * k then .inr true
      else if _hhi : r < i.1 * k + (k - 1) then
        .inl (xVarExtIdx (r - i.1 * k) (by unfold xVarCount; simp; omega))
      else .inr false := by
  unfold sigmaRestrictExt xVarExtIdx
  simp only [hr, ↓reduceDIte]

private theorem sigmaRestrictExt_wVarIdx {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) (j : Fin k) (q : Fin n) :
    sigmaRestrictExt k m n extra hasTail hn i (wVarExtIdx j q) =
      .inl (wVarExtIdx (k := k) (m := 1) (n := n) (hasTail := false) (extra := extra) j q) := by
  unfold sigmaRestrictExt wVarExtIdx
  have hge : ¬ (xVarCount k m hasTail + j.1 * (n + extra) + q.1 < xVarCount k m hasTail) := by
    omega
  have hoff : xVarCount k m hasTail + j.1 * (n + extra) + q.1 - xVarCount k m hasTail =
      q.1 + j.1 * (n + extra) := by omega
  have hpos : 0 < n + extra := by omega
  have hdiv : (q.1 + j.1 * (n + extra)) / (n + extra) = j.1 := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (q.1 + j.1 * (n + extra)) % (n + extra) = q.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [hge, ↓reduceDIte, hoff, hdiv, hmod, q.2]

private theorem sigmaRestrictExt_extraVarIdx {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) (j : Fin k) (e : Fin extra) :
    sigmaRestrictExt k m n extra hasTail hn i (extraVarExtIdx j e) =
      .inl (extraVarExtIdx (k := k) (m := 1) (n := n) (hasTail := false)
        (extra := extra) j e) := by
  unfold sigmaRestrictExt extraVarExtIdx
  have hge : ¬ (xVarCount k m hasTail + j.1 * (n + extra) + n + e.1 <
      xVarCount k m hasTail) := by omega
  have hoff : xVarCount k m hasTail + j.1 * (n + extra) + n + e.1 - xVarCount k m hasTail =
      (n + e.1) + j.1 * (n + extra) := by omega
  have hpos : 0 < n + extra := by omega
  have hdiv : ((n + e.1) + j.1 * (n + extra)) / (n + extra) = j.1 := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((n + e.1) + j.1 * (n + extra)) % (n + extra) = n + e.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hnle : ¬ n + e.1 < n := by omega
  simp only [hge, ↓reduceDIte, hoff, hdiv, hmod, hnle, show n + e.1 - n = e.1 by omega]

private theorem extWVarIdx_inj {k m n extra : Nat} {hasTail : Bool} {j₁ j₂ : Fin k}
    {q₁ q₂ : Fin n} (h : @wVarExtIdx k m n hasTail extra j₁ q₁ = wVarExtIdx j₂ q₂) :
    j₁ = j₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + q₁.1 = j₂.1 * (n + extra) + q₂.1 := by omega
  have hpos : 0 < n + extra := by omega
  have h1 := congrArg (· / (n + extra)) hmod
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) q₁.1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) q₂.1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * _) q₁.1, Nat.add_comm (j₂.1 * _) q₂.1,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem extExtraVarIdx_inj {k m n extra : Nat} {hasTail : Bool} {j₁ j₂ : Fin k}
    {e₁ e₂ : Fin extra} (h : @extraVarExtIdx k m n hasTail extra j₁ e₁ = extraVarExtIdx j₂ e₂) :
    j₁ = j₂ ∧ e₁ = e₂ := by
  have hv := congrArg Fin.val h
  dsimp only [extraVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + (n + e₁.1) = j₂.1 * (n + extra) + (n + e₂.1) := by omega
  have hpos : 0 < n + extra := by omega
  have h1 := congrArg (· / (n + extra)) hmod
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_comm (j₂.1 * _) _,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨Fin.ext h1, Fin.ext (by omega)⟩

private theorem extWVar_ne_extraVar {k m n extra : Nat} {hasTail : Bool} (j₁ j₂ : Fin k)
    (q : Fin n) (e : Fin extra) :
    @wVarExtIdx k m n hasTail extra j₁ q ≠ extraVarExtIdx j₂ e := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx, extraVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + q.1 = j₂.1 * (n + extra) + (n + e.1) := by omega
  have hpos : 0 < n + extra := by omega
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  omega

private theorem extXVar_ne_wVar {k m n extra : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (q : Fin n) :
    @xVarExtIdx k m n hasTail extra i hi ≠ wVarExtIdx j q := fun h => by
  have hv := congrArg Fin.val h; dsimp only [xVarExtIdx, wVarExtIdx] at hv; omega

private theorem extXVar_ne_extraVar {k m n extra : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (e : Fin extra) :
    @xVarExtIdx k m n hasTail extra i hi ≠ extraVarExtIdx j e := fun h => by
  have hv := congrArg Fin.val h; dsimp only [xVarExtIdx, extraVarExtIdx] at hv; omega

private theorem extWVarSplit {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (u : Fin (extNumVars k m n hasTail extra)) (hu : ¬ u.1 < xVarCount k m hasTail) :
    ∃ j : Fin k, (∃ q : Fin n, u = wVarExtIdx j q) ∨ (∃ e : Fin extra, u = extraVarExtIdx j e) := by
  let off := u.1 - xVarCount k m hasTail
  have hj_lt : off / (n + extra) < k := by
    have := u.2; unfold extNumVars at this
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n + extra)).mpr (by omega)
  let j : Fin k := ⟨off / (n + extra), hj_lt⟩
  let rem := off % (n + extra)
  have hdm : off = rem + j.1 * (n + extra) := by
    dsimp only [rem, j]; rw [Nat.add_comm, Nat.mul_comm (off / (n + extra)), Nat.div_add_mod]
  have hrem : rem < n + extra := Nat.mod_lt _ (by omega : 0 < n + extra)
  refine ⟨j, ?_⟩
  by_cases hrn : rem < n
  · exact Or.inl ⟨⟨rem, hrn⟩, Fin.ext (by dsimp [wVarExtIdx]; omega)⟩
  · exact Or.inr ⟨⟨rem - n, by omega⟩, Fin.ext (by dsimp [extraVarExtIdx]; omega)⟩

private theorem sigmaRestrictExt_isWVar_eq {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {u : Fin (extNumVars k m n hasTail extra)}
    {v' : Fin (extNumVars k 1 n false extra)}
    (hmap : sigmaRestrictExt k m n extra hasTail hn i u = .inl v') :
    isWExtVar u = isWExtVar v' ∧
      (∀ u2, sigmaRestrictExt k m n extra hasTail hn i u2 = .inl v' → u2 = u) := by
  by_cases hu : u.1 < xVarCount k m hasTail
  · have hu_eq : sigmaRestrictExt k m n extra hasTail hn i u =
        sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx u.1 hu) := rfl
    rw [hu_eq, sigmaRestrictExt_xVarIdx] at hmap
    by_cases hlo : u.1 < i.1 * k
    · simp only [hlo, ↓reduceDIte] at hmap; cases hmap
    · by_cases hhi : u.1 < i.1 * k + (k - 1)
      · simp only [hlo, hhi, ↓reduceDIte] at hmap
        have hv' := Sum.inl.inj hmap
        have hwu : isWExtVar u = false := decide_eq_false (by omega)
        have hwv : isWExtVar v' = false := by
          rw [← hv']; dsimp [isWExtVar, xVarExtIdx]
          exact decide_eq_false (by unfold xVarCount; simp; omega)
        refine ⟨by rw [hwu, hwv], fun u2 hu2 => ?_⟩
        by_cases hu2x : u2.1 < xVarCount k m hasTail
        · have hu2_eq : sigmaRestrictExt k m n extra hasTail hn i u2 =
              sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx u2.1 hu2x) := rfl
          rw [hu2_eq, sigmaRestrictExt_xVarIdx] at hu2
          by_cases hlo2 : u2.1 < i.1 * k
          · simp only [hlo2, ↓reduceDIte] at hu2; cases hu2
          · by_cases hhi2 : u2.1 < i.1 * k + (k - 1)
            · simp only [hlo2, hhi2, ↓reduceDIte] at hu2
              have hv2 := congrArg Fin.val (Sum.inl.inj (hu2.trans hmap.symm))
              dsimp [xVarExtIdx] at hv2; exact Fin.ext (by omega)
            · simp only [hlo2, hhi2, ↓reduceDIte] at hu2; cases hu2
        · obtain ⟨j2, h2⟩ := extWVarSplit hn u2 hu2x
          rcases h2 with ⟨q2, hu2w⟩ | ⟨e2, hu2e⟩
          · rw [hu2w, sigmaRestrictExt_wVarIdx] at hu2
            exact absurd ((Sum.inl.inj hu2).trans hv'.symm) (extXVar_ne_wVar _ j2 q2).symm
          · rw [hu2e, sigmaRestrictExt_extraVarIdx] at hu2
            exact absurd ((Sum.inl.inj hu2).trans hv'.symm) (extXVar_ne_extraVar _ j2 e2).symm
      · simp only [hlo, hhi, ↓reduceDIte] at hmap; cases hmap
  · obtain ⟨j1, h1⟩ := extWVarSplit hn u hu
    have hwu : isWExtVar u = true := decide_eq_true (by omega)
    rcases h1 with ⟨q1, huw⟩ | ⟨e1, hue⟩
    · rw [huw, sigmaRestrictExt_wVarIdx] at hmap
      have hv' := Sum.inl.inj hmap
      have hwv : isWExtVar v' = true := by
        rw [← hv']; dsimp [isWExtVar, wVarExtIdx]; exact decide_eq_true (by omega)
      refine ⟨by rw [hwu, hwv], fun u2 hu2 => ?_⟩
      by_cases hu2x : u2.1 < xVarCount k m hasTail
      · have hu2_eq : sigmaRestrictExt k m n extra hasTail hn i u2 =
            sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx u2.1 hu2x) := rfl
        rw [hu2_eq, sigmaRestrictExt_xVarIdx] at hu2
        by_cases hlo2 : u2.1 < i.1 * k
        · simp only [hlo2, ↓reduceDIte] at hu2; cases hu2
        · by_cases hhi2 : u2.1 < i.1 * k + (k - 1)
          · simp only [hlo2, hhi2, ↓reduceDIte] at hu2
            exact absurd ((Sum.inl.inj hu2).trans hv'.symm) (extXVar_ne_wVar _ _ _)
          · simp only [hlo2, hhi2, ↓reduceDIte] at hu2; cases hu2
      · obtain ⟨j2, h2⟩ := extWVarSplit hn u2 hu2x
        rcases h2 with ⟨q2, hu2w⟩ | ⟨e2, hu2e⟩
        · rw [hu2w, sigmaRestrictExt_wVarIdx] at hu2
          have heq := extWVarIdx_inj ((Sum.inl.inj hu2).trans hv'.symm)
          rw [hu2w, huw, heq.1, heq.2]
        · rw [hu2e, sigmaRestrictExt_extraVarIdx] at hu2
          exact absurd ((Sum.inl.inj hu2).trans hv'.symm) (extWVar_ne_extraVar _ _ _ _).symm
    · rw [hue, sigmaRestrictExt_extraVarIdx] at hmap
      have hv' := Sum.inl.inj hmap
      have hwv : isWExtVar v' = true := by
        rw [← hv']; dsimp [isWExtVar, extraVarExtIdx]; exact decide_eq_true (by omega)
      refine ⟨by rw [hwu, hwv], fun u2 hu2 => ?_⟩
      by_cases hu2x : u2.1 < xVarCount k m hasTail
      · have hu2_eq : sigmaRestrictExt k m n extra hasTail hn i u2 =
            sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx u2.1 hu2x) := rfl
        rw [hu2_eq, sigmaRestrictExt_xVarIdx] at hu2
        by_cases hlo2 : u2.1 < i.1 * k
        · simp only [hlo2, ↓reduceDIte] at hu2; cases hu2
        · by_cases hhi2 : u2.1 < i.1 * k + (k - 1)
          · simp only [hlo2, hhi2, ↓reduceDIte] at hu2
            exact absurd ((Sum.inl.inj hu2).trans hv'.symm) (extXVar_ne_extraVar _ _ _)
          · simp only [hlo2, hhi2, ↓reduceDIte] at hu2; cases hu2
      · obtain ⟨j2, h2⟩ := extWVarSplit hn u2 hu2x
        rcases h2 with ⟨q2, hu2w⟩ | ⟨e2, hu2e⟩
        · rw [hu2w, sigmaRestrictExt_wVarIdx] at hu2
          exact absurd ((Sum.inl.inj hu2).trans hv'.symm) (extWVar_ne_extraVar _ _ _ _)
        · rw [hu2e, sigmaRestrictExt_extraVarIdx] at hu2
          have heq := extExtraVarIdx_inj ((Sum.inl.inj hu2).trans hv'.symm)
          rw [hu2e, hue, heq.1, heq.2]

private theorem hp_clauseRestrictBool_eq_some {n n' : Nat}
    {ρ : Fin n → Sum (Fin n') Bool} {c : Clause n} {c' : Clause n'}
    (hnd : c'.Nodup) (hnt : IsNonTaut c')
    (hmap : ((c.map (substLit ρ)).any (fun r => decide (r = .inr true))) = false)
    (hlits : ((c.map (substLit ρ)).filterMap (Sum.elim some (fun _ => none))) = c') :
    clauseRestrictBool ρ c = some c' := by
  have hded : ∀ {xs : List (Lit n')}, xs.Nodup → dedupLits xs = xs := by
    intro xs hx
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.nodup_cons] at hx
        have hmb : memBool x xs = false :=
          Bool.eq_false_iff.mpr fun hm => hx.1 ((dagMemBool_eq_true x xs).mp hm)
        dsimp only [dedupLits]; rw [hmb]
        simp only [Bool.false_eq_true, ↓reduceIte, ih hx.2]
  have hc_fm : ∀ (f : Sum (Lit n') Bool → Option (Lit n')),
      (∀ r, f r = Sum.elim some (fun _ => none) r) →
      dedupLits ((c.map (substLit ρ)).filterMap f) = c' := fun f hf => by
    have hfeq : f = Sum.elim some (fun _ => none) := funext hf
    rw [hfeq, hlits, hded hnd]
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

private theorem hp_extChainCNF_isNonTaut_wrap {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    (hasTail : Bool) {c : Clause (extNumVars k m n hasTail extra)}
    (hc : c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq hasTail) : IsNonTaut c :=
  extChainCNF_isNonTaut spec k m n hk hm hn hnq hasTail hc

private theorem sigmaRestrictExt_axiom_spec {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 2 ≤ k) (hm : 0 < m) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    (hasTail : Bool) (i : Fin m) {c : Clause (extNumVars k m n hasTail extra)}
    (hc : c ∈ ExtChainCNF spec k m n (by omega) hm (by omega) hnq hasTail)
    {c' : Clause (extNumVars k 1 n false extra)}
    (hc' : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i) c = some c') :
    c' ∈ ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false ∧
    (isWClauseBool isWExtVar c = false → isWClauseBool isWExtVar c' = false) := by
  let ρ := sigmaRestrictExt k m n extra hasTail (by omega) i
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := by omega
  unfold ExtChainCNF at hc
  rcases List.mem_append.mp hc with hWE | hX
  · have hwc : isWClauseBool isWExtVar c = true := by
      rcases List.mem_append.mp hWE with hW | hE
      · unfold chainWClausesExt at hW
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at hW
        obtain ⟨j, q, rfl | rfl⟩ := hW <;>
          unfold wEqClauseExt isWClauseBool <;>
          simp only [List.all_cons, List.all_nil, Bool.and_true, isWExtVar, wVarExtIdx] <;>
          exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      · unfold allExtraWClauses extraBlockClauses at hE
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE
        obtain ⟨j, c_s, _, rfl⟩ := hE
        unfold isWClauseBool; rw [List.all_eq_true]
        intro lt hlt; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt
        rcases p with ⟨p1, p2⟩
        cases p1 <;>
          simp only [instExtLit, isWExtVar, wVarExtIdx, extraVarExtIdx] <;>
          exact decide_eq_true (by omega)
    refine ⟨?_, fun hnw => by rw [hwc] at hnw; cases hnw⟩
    rcases List.mem_append.mp hWE with hW | hE
    · unfold chainWClausesExt at hW
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hW
      obtain ⟨j, q, hcb⟩ := hW
      have hsub_w : ∀ q0 : Fin n, ∀ sg : Bool,
          substLit ρ ⟨wVarExtIdx j q0, sg⟩ =
            .inl ⟨wVarExtIdx (k := k) (m := 1) (n := n) (hasTail := false)
              (extra := extra) j q0, sg⟩ := fun q0 sg => by
        simp [substLit, ρ, sigmaRestrictExt_wVarIdx]
      have hweq : ∀ b : Bool, clauseRestrictBool ρ
          (@wEqClauseExt k m n extra hasTail j q.1 (Nat.add_lt_of_lt_sub q.2) b) =
          some (@wEqClauseExt k 1 n extra false j q.1 (Nat.add_lt_of_lt_sub q.2) b) := fun b => by
        refine hp_clauseRestrictBool_eq_some ?_ ?_ ?_ ?_
        · unfold wEqClauseExt; rw [List.nodup_cons]
          refine ⟨fun h => ?_, List.nodup_singleton _⟩
          rw [List.mem_singleton] at h
          have hv := congrArg Fin.val (extWVarIdx_inj (congrArg Lit.var h)).2
          dsimp at hv; omega
        · refine hp_extChainCNF_isNonTaut_wrap spec (by omega) Nat.one_pos (by omega) hnq false ?_
          apply List.mem_append_left; apply List.mem_append_left
          unfold chainWClausesExt
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨j, q, by cases b <;> [exact Or.inr rfl; exact Or.inl rfl]⟩
        · simp [wEqClauseExt, hsub_w]
        · simp [wEqClauseExt, hsub_w, Sum.elim_inl]
      apply List.mem_append_left; apply List.mem_append_left
      rcases hcb with rfl | rfl <;> [rw [hweq true] at hc'; rw [hweq false] at hc'] <;>
        cases hc' <;> unfold chainWClausesExt <;>
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] <;>
        exact ⟨j, q, by simp⟩
    · unfold allExtraWClauses extraBlockClauses at hE
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE
      obtain ⟨j, c_s, hc_sm, rfl⟩ := hE
      let mapped : Clause (extNumVars k 1 n false extra) :=
        c_s.map (instExtLit (k := k) (m := 1) (n := n) (hasTail := false) (extra := extra) hnq j)
      have hc_mem' : mapped ∈ ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false := by
        apply List.mem_append_left; apply List.mem_append_right
        unfold allExtraWClauses extraBlockClauses
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact ⟨j, c_s, hc_sm, rfl⟩
      have hnt_map := hp_extChainCNF_isNonTaut_wrap spec (by omega) Nat.one_pos (by omega)
        hnq false hc_mem'
      have hnd_prod : (c_s.map Prod.fst).Nodup :=
        of_decide_eq_true (by simpa using List.all_eq_true.mp spec.clausesNodup c_s hc_sm)
      have hnd_map : mapped.Nodup := by
        have hinj : ∀ a b : Sum (Fin extraMinQ) (Fin extra) × Bool,
            instExtLit (k := k) (m := 1) (n := n) (hasTail := false) (extra := extra) hnq j a =
            instExtLit (k := k) (m := 1) (n := n) (hasTail := false) (extra := extra) hnq j b →
            a.1 = b.1 := fun ⟨a1, a2⟩ ⟨b1, b2⟩ heq => by
          have hv := congrArg Lit.var heq
          cases a1 with
          | inl qa =>
              cases b1 with
              | inl qb =>
                  have hv0 : qa.1 = qb.1 :=
                    @congrArg (Fin n) Nat _ _ Fin.val (extWVarIdx_inj hv).2
                  exact congrArg Sum.inl (Fin.ext hv0)
              | inr eb => exact absurd hv (extWVar_ne_extraVar j j _ eb)
          | inr ea =>
              cases b1 with
              | inl qb => exact absurd hv.symm (extWVar_ne_extraVar j j _ ea)
              | inr eb => exact congrArg Sum.inr (extExtraVarIdx_inj hv).2
        have hnd_gen : ∀ cs : List (Sum (Fin extraMinQ) (Fin extra) × Bool),
            (cs.map Prod.fst).Nodup →
            (cs.map (instExtLit (k := k) (m := 1) (n := n) (hasTail := false)
              (extra := extra) hnq j)).Nodup := fun cs => by
          induction cs with
          | nil => intro _; exact List.nodup_nil
          | cons a as ih =>
              intro hndp; simp only [List.map_cons, List.nodup_cons] at hndp ⊢
              refine ⟨fun hm => ?_, ih hndp.2⟩
              obtain ⟨b, hb_m, hb_eq⟩ := List.mem_map.mp hm
              exact hndp.1 (hinj b a hb_eq ▸ List.mem_map.mpr ⟨b, hb_m, rfl⟩)
        exact hnd_gen c_s hnd_prod
      have hsub_map : ∀ p ∈ c_s,
          substLit ρ (instExtLit hnq j p) = .inl (instExtLit hnq j p) := fun ⟨p1, p2⟩ _ => by
        dsimp only [substLit, ρ]
        cases p1 with
        | inl q0 => dsimp only [instExtLit]; rw [sigmaRestrictExt_wVarIdx]
        | inr e0 => dsimp only [instExtLit]; rw [sigmaRestrictExt_extraVarIdx]
      have hmap_none : ((c_s.map (instExtLit hnq j)).map (substLit ρ)).any
          (fun r => decide (r = .inr true)) = false := by
        rw [List.any_eq_false]; intro r hr
        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlt
        rw [hsub_map p hp]; simp
      have hmap_fm : ((c_s.map (instExtLit hnq j)).map (substLit ρ)).filterMap
          (Sum.elim some (fun _ => none)) = mapped := by
        have hfm : ∀ cs : List (Sum (Fin extraMinQ) (Fin extra) × Bool),
            (∀ p ∈ cs, substLit ρ (instExtLit hnq j p) = .inl (instExtLit hnq j p)) →
            ((cs.map (instExtLit hnq j)).map (substLit ρ)).filterMap
              (Sum.elim some (fun _ => none)) =
              cs.map (instExtLit (k := k) (m := 1) (n := n) (hasTail := false)
                (extra := extra) hnq j) := fun cs => by
          induction cs with
          | nil => intro _; rfl
          | cons a as ih =>
              intro hs; simp only [List.map_cons, hs a List.mem_cons_self,
                List.filterMap_cons, Sum.elim_inl]
              rw [ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))]
        exact hfm c_s hsub_map
      have hceq := hp_clauseRestrictBool_eq_some hnd_map hnt_map hmap_none hmap_fm
      have hcm : mapped = c' := Option.some.inj (hceq.symm.trans hc')
      rw [← hcm]; exact hc_mem'
  · unfold chainXClausesExt at hX
    rcases List.mem_append.mp hX with hXi | hXt
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hXi
      obtain ⟨r, hrb⟩ := hXi
      have hx_ok : ∀ b : Bool,
          clauseRestrictBool ρ (xChainClauseExt (k := k) (m := m) (n := n) (hasTail := hasTail)
            (extra := extra) hk_pos hn_pos r b) = some c' →
          c' ∈ chainXClausesExt k 1 n hk_pos Nat.one_pos hn_pos false extra ∧
          isWClauseBool isWExtVar c' = false := fun b hcb => by
        by_cases hlt_lo : r.1 < i.1 * k
        · have hmk_i : i.1 * k + k ≤ m * k := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k i.2
          have hnx : r.1 < xVarCount k m hasTail := by
            unfold xVarCount; cases hasTail <;> (simp; try omega)
          have hnone : clauseRestrictBool ρ (xChainClauseExt (k := k) (m := m) (n := n)
              (hasTail := hasTail) (extra := extra) hk_pos hn_pos r b) = none := by
            rw [clauseRestrict_none_iff]; left
            refine ⟨⟨xVarExtIdx r.1 hnx, true⟩,
              List.mem_append_right _ (List.mem_append_right _ (by simp [hnx])), ?_⟩
            dsimp only [substLit, ρ]; rw [sigmaRestrictExt_xVarIdx]; simp [hlt_lo]
          rw [hnone] at hcb; cases hcb
        · by_cases hge_hi : (i.1 + 1) * k ≤ r.1
          · have hr_pos : 0 < r.1 := by
              have : i.1 * k + k ≤ r.1 := by rw [Nat.succ_mul] at hge_hi; exact hge_hi
              omega
            have h1_lo : ¬ (r.1 - 1 < i.1 * k) := by rw [Nat.succ_mul] at hge_hi; omega
            have h1_hi : ¬ (r.1 - 1 < i.1 * k + (k - 1)) := by rw [Nat.succ_mul] at hge_hi; omega
            have hxb : r.1 - 1 < xVarCount k m hasTail := by
              have := r.2; unfold xVarCount; cases hasTail <;> simp <;> omega
            have hnone : clauseRestrictBool ρ (xChainClauseExt (k := k) (m := m) (n := n)
                (hasTail := hasTail) (extra := extra) hk_pos hn_pos r b) = none := by
              rw [clauseRestrict_none_iff]; left
              refine ⟨⟨xVarExtIdx (r.1 - 1) hxb, false⟩,
                List.mem_append_right _ (List.mem_append_left _ (by simp [hr_pos])), ?_⟩
              dsimp only [substLit, ρ]; rw [sigmaRestrictExt_xVarIdx]; simp [h1_lo, h1_hi]
            rw [hnone] at hcb; cases hcb
          · let r' : Fin (1 * k) := ⟨r.1 - i.1 * k, by rw [Nat.succ_mul] at hge_hi; omega⟩
            have hmod : r.1 % k = r'.1 := by
              dsimp [r']; have heq : r.1 = (r.1 - i.1 * k) + i.1 * k := by omega
              conv_lhs => rw [heq]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [Nat.succ_mul] at hge_hi; omega)]
            have hj_eq : (⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ := by
              apply Fin.ext; dsimp
              have hrk : r'.1 < k := by dsimp [r']; rw [Nat.succ_mul] at hge_hi; omega
              rw [hmod, Nat.mod_eq_of_lt hrk]
            have hsub_w : ∀ q0 : Fin n, ∀ sg : Bool,
                substLit ρ ⟨wVarExtIdx ⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ q0, sg⟩ =
                  .inl ⟨wVarExtIdx (k := k) (m := 1) (n := n) (hasTail := false)
                    (extra := extra) ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ q0, sg⟩ := fun q0 sg => by
              simp [substLit, ρ, sigmaRestrictExt_wVarIdx, hj_eq]
            have hprev :
                (let ps := if hp : 0 < r.1 then
                    [⟨xVarExtIdx (r.1 - 1) (by
                      have := r.2; unfold xVarCount; cases hasTail <;> simp <;> omega), false⟩]
                  else [];
                 let ev := ps.map (substLit ρ);
                 ev.any (fun z => decide (z = .inr true)) = false ∧
                 ev.filterMap (Sum.elim some (fun _ => none)) =
                   if hp' : 0 < r'.1 then
                     [⟨xVarExtIdx (r'.1 - 1) (by
                       have := r'.2; unfold xVarCount; simp; omega), false⟩]
                   else []) := by
              by_cases hrp' : 0 < r'.1
              · have hrp : 0 < r.1 := by dsimp [r'] at hrp'; omega
                have hlo1 : ¬ (r.1 - 1 < i.1 * k) := by dsimp [r'] at hrp'; omega
                have hhi1 : r.1 - 1 < i.1 * k + (k - 1) := by
                  dsimp [r'] at hrp'; rw [Nat.succ_mul] at hge_hi; omega
                simp only [hrp, hrp', ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ,
                  sigmaRestrictExt_xVarIdx, hlo1, hhi1, List.any_cons, List.any_nil, Bool.or_false,
                  List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
                refine ⟨by simp, ?_⟩
                have hxf : xVarExtIdx (k := k) (m := 1) (n := n) (hasTail := false)
                    (extra := extra) (r.1 - 1 - i.1 * k)
                    (by unfold xVarCount; simp; dsimp [r'] at hrp' ⊢; omega) =
                    xVarExtIdx (r'.1 - 1) (by have := r'.2; unfold xVarCount; simp; omega) :=
                  Fin.ext (by dsimp [xVarExtIdx, r']; omega)
                rw [hxf]
              · have hrz : r'.1 = 0 := by omega
                simp only [hrp', ↓reduceDIte]
                by_cases hrp : 0 < r.1
                · have hlo1 : r.1 - 1 < i.1 * k := by dsimp [r'] at hrz; omega
                  simp [hrp, ρ, substLit, sigmaRestrictExt_xVarIdx, hlo1]
                · simp [hrp]
            have hnext :
                (let ns := if hnx : r.1 < xVarCount k m hasTail then
                    [⟨xVarExtIdx r.1 hnx, true⟩] else [];
                 let ev := ns.map (substLit ρ);
                 ev.any (fun z => decide (z = .inr true)) = false ∧
                 ev.filterMap (Sum.elim some (fun _ => none)) =
                   if hnx' : r'.1 < xVarCount k 1 false then
                     [⟨xVarExtIdx r'.1 hnx', true⟩] else []) := by
              have hmk_le : (i.1 + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.2
              rw [Nat.succ_mul] at hmk_le
              by_cases hnx' : r'.1 < xVarCount k 1 false
              · have hhi : r.1 < i.1 * k + (k - 1) := by
                  unfold xVarCount at hnx'; simp at hnx'; dsimp [r'] at hnx'; omega
                have hnx : r.1 < xVarCount k m hasTail := by
                  unfold xVarCount; cases hasTail <;> (simp; try omega)
                simp only [hnx, hnx', ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ,
                  sigmaRestrictExt_xVarIdx, hlt_lo, hhi, List.any_cons, List.any_nil, Bool.or_false,
                  List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
                refine ⟨by simp, ?_⟩
                have hxf : xVarExtIdx (k := k) (m := 1) (n := n) (hasTail := false)
                    (extra := extra) (r.1 - i.1 * k)
                    (by unfold xVarCount; simp; dsimp [r'] at hnx'; unfold xVarCount at hnx'
                        simp at hnx'; omega) = xVarExtIdx r'.1 hnx' := Fin.ext rfl
                rw [hxf]
              · have hhi : ¬ (r.1 < i.1 * k + (k - 1)) := by
                  unfold xVarCount at hnx'; simp at hnx'; dsimp [r'] at hnx'; omega
                simp only [hnx', ↓reduceDIte]
                by_cases hnx : r.1 < xVarCount k m hasTail
                · simp [hnx, ρ, substLit, sigmaRestrictExt_xVarIdx, hlt_lo, hhi]
                · simp [hnx]
            have hx_nd : (xChainClauseExt (k := k) (m := 1) (n := n) (hasTail := false)
                (extra := extra) hk_pos hn_pos r' b).Nodup := by
              let g1 : Lit (extNumVars k 1 n false extra) :=
                ⟨wVarExtIdx ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ ⟨0, hn_pos⟩, !b⟩
              let g2 : Lit (extNumVars k 1 n false extra) :=
                ⟨wVarExtIdx ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩, !b⟩
              have hg12 : g1 ≠ g2 := fun h => by
                have hv := congrArg Fin.val (extWVarIdx_inj (congrArg Lit.var h)).2
                dsimp [g1, g2] at hv; omega
              have hwx : ∀ {t : Nat} (ht : t < xVarCount k 1 false) (sg : Bool),
                  let xl : Lit (extNumVars k 1 n false extra) := ⟨xVarExtIdx t ht, sg⟩
                  xl ≠ g1 ∧ xl ≠ g2 := fun ht sg =>
                ⟨fun h => extXVar_ne_wVar ht _ _ (congrArg Lit.var h),
                 fun h => extXVar_ne_wVar ht _ _ (congrArg Lit.var h)⟩
              unfold xChainClauseExt aGuardLitsExt aXStepLitsExt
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
            have hnt_r' : IsNonTaut (xChainClauseExt (k := k) (m := 1) (n := n) (hasTail := false)
                (extra := extra) hk_pos hn_pos r' b) :=
              hp_extChainCNF_isNonTaut_wrap spec hk_pos Nat.one_pos hn hnq false
                (List.mem_append_right _ (by
                  unfold chainXClausesExt
                  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r', List.mem_finRange r',
                    by cases b <;> simp⟩)))
            have hcr_eq : clauseRestrictBool ρ (xChainClauseExt hk_pos hn_pos r b) =
                some (xChainClauseExt (k := k) (m := 1) (n := n) (hasTail := false)
                  (extra := extra) hk_pos hn_pos r' b) := by
              refine hp_clauseRestrictBool_eq_some hx_nd hnt_r' ?_ ?_
              · unfold xChainClauseExt aXStepLitsExt
                rw [List.map_append, List.any_append, Bool.or_eq_false_iff,
                  List.map_append, List.any_append, Bool.or_eq_false_iff]
                have hgd : ((aGuardLitsExt hn_pos ⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ b).map
                    (substLit ρ)).any (fun z => decide (z = .inr true)) = false := by
                  simp [aGuardLitsExt, hsub_w]
                exact ⟨hgd, hprev.1, hnext.1⟩
              · unfold xChainClauseExt aXStepLitsExt
                rw [List.map_append, List.filterMap_append, List.map_append, List.filterMap_append]
                have hgd : (List.map (substLit ρ)
                    (aGuardLitsExt hn_pos ⟨r.1 % k, Nat.mod_lt _ hk_pos⟩ b)).filterMap
                      (Sum.elim some (fun _ => none)) =
                    aGuardLitsExt hn_pos ⟨r'.1 % k, Nat.mod_lt _ hk_pos⟩ b := by
                  simp [aGuardLitsExt, hsub_w, Sum.elim_inl]
                rw [hgd, hprev.2, hnext.2]
            rw [hcr_eq] at hcb; cases hcb
            refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨r', List.mem_finRange r',
              by cases b <;> simp⟩), ?_⟩
            unfold isWClauseBool; rw [Bool.eq_false_iff]; intro hall
            by_cases hr0 : 0 < r'.1
            · have hxb' : r'.1 - 1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
              have hmem : (⟨xVarExtIdx (r'.1 - 1) hxb', false⟩ :
                  Lit (extNumVars k 1 n false extra)) ∈ xChainClauseExt hk_pos hn_pos r' b := by
                unfold xChainClauseExt aXStepLitsExt
                exact List.mem_append_right _ (List.mem_append_left _ (by simp [hr0]))
              have hwt := List.all_eq_true.mp hall _ hmem
              dsimp [isWExtVar, xVarExtIdx] at hwt
              have := of_decide_eq_true hwt; omega
            · have hxb' : r'.1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
              have hmem : (⟨xVarExtIdx r'.1 hxb', true⟩ :
                  Lit (extNumVars k 1 n false extra)) ∈ xChainClauseExt hk_pos hn_pos r' b := by
                unfold xChainClauseExt aXStepLitsExt
                exact List.mem_append_right _ (List.mem_append_right _ (by simp [hxb']))
              have hwt := List.all_eq_true.mp hall _ hmem
              dsimp [isWExtVar, xVarExtIdx] at hwt
              have := of_decide_eq_true hwt; omega
      rcases hrb with rfl | rfl
      · have h1 := hx_ok true hc'; exact ⟨List.mem_append_right _ h1.1, fun _ => h1.2⟩
      · have h1 := hx_ok false hc'; exact ⟨List.mem_append_right _ h1.1, fun _ => h1.2⟩
    · unfold xTailClausesExt at hXt
      split_ifs at hXt with ht
      · simp only [List.mem_singleton] at hXt; subst hXt
        have hxb : m * k - 1 < xVarCount k m hasTail := by
          have hmk : 0 < m * k := Nat.mul_pos hm hk_pos
          unfold xVarCount; rw [ht]; simp only [↓reduceIte]; omega
        have hlo : ¬ (m * k - 1 < i.1 * k) := by
          have hmk : i.1 * k + k ≤ m * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k i.2
          omega
        have hhi : ¬ (m * k - 1 < i.1 * k + (k - 1)) := by
          have hmk : i.1 * k + k ≤ m * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k i.2
          omega
        have hnone : clauseRestrictBool ρ [⟨xVarExtIdx (m * k - 1) hxb, false⟩] = none := by
          rw [clauseRestrict_none_iff]; left
          exact ⟨⟨xVarExtIdx (m * k - 1) hxb, false⟩, List.mem_singleton.mpr rfl, by
            dsimp only [substLit, ρ]; rw [sigmaRestrictExt_xVarIdx]; simp [hlo, hhi]⟩
        rw [hnone] at hc'; cases hc'
      · cases hXt

private def hpListMin? : List Nat → Option Nat
  | [] => none
  | x :: xs =>
      match hpListMin? xs with
      | none => some x
      | some m => some (min x m)

private theorem hpListMin_spec : ∀ {xs : List Nat} {m : Nat},
    hpListMin? xs = some m → m ∈ xs ∧ ∀ y ∈ xs, m ≤ y
  | [], _, h => by cases h
  | x :: xs, m, h => by
      dsimp only [hpListMin?] at h
      cases hx : hpListMin? xs with
      | none =>
          rw [hx] at h; cases h
          have hnil : xs = [] := by
            cases xs with
            | nil => rfl
            | cons a as =>
                dsimp only [hpListMin?] at hx
                cases htl : hpListMin? as <;> rw [htl] at hx <;> cases hx
          subst hnil
          exact ⟨List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]⟩
      | some m' =>
          rw [hx] at h; cases h
          obtain ⟨hm_mem, hm'_le⟩ := hpListMin_spec hx
          refine ⟨?_, fun y hy => ?_⟩
          · by_cases hle : x ≤ m'
            · rw [Nat.min_eq_left hle]; exact List.mem_cons_self
            · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact List.mem_cons_of_mem _ hm_mem
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.min_le_left _ _
            · exact Nat.le_trans (Nat.min_le_right _ _) (hm'_le y hy')

private theorem hpListMin_eq_none_iff : ∀ {xs : List Nat}, hpListMin? xs = none ↔ xs = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: xs => by dsimp only [hpListMin?]; cases hx : hpListMin? xs <;> simp

private def hpListMax? : List Nat → Option Nat
  | [] => none
  | x :: xs =>
      match hpListMax? xs with
      | none => some x
      | some m => some (max x m)

private theorem hpListMax_spec : ∀ {xs : List Nat} {m : Nat},
    hpListMax? xs = some m → m ∈ xs ∧ ∀ y ∈ xs, y ≤ m
  | [], _, h => by cases h
  | x :: xs, m, h => by
      dsimp only [hpListMax?] at h
      cases hx : hpListMax? xs with
      | none =>
          rw [hx] at h; cases h
          have hnil : xs = [] := by
            cases xs with
            | nil => rfl
            | cons a as =>
                dsimp only [hpListMax?] at hx
                cases htl : hpListMax? as <;> rw [htl] at hx <;> cases hx
          subst hnil
          exact ⟨List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]⟩
      | some m' =>
          rw [hx] at h; cases h
          obtain ⟨hm_mem, hm'_le⟩ := hpListMax_spec hx
          refine ⟨?_, fun y hy => ?_⟩
          · by_cases hle : m' ≤ x
            · rw [Nat.max_eq_left hle]; exact List.mem_cons_self
            · rw [Nat.max_eq_right (Nat.le_of_not_le hle)]; exact List.mem_cons_of_mem _ hm_mem
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.le_max_left _ _
            · exact Nat.le_trans (hm'_le y hy') (Nat.le_max_right _ _)

private theorem hpListMax_eq_none_iff : ∀ {xs : List Nat}, hpListMax? xs = none ↔ xs = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: xs => by dsimp only [hpListMax?]; cases hx : hpListMax? xs <;> simp

/-- Representative `X`-variable pair `r(C)` (`minPos?, maxNeg?`) of extended clause `c`. -/
def rClauseVarsExt (k m n extra : Nat) (hasTail : Bool)
    (c : Clause (extNumVars k m n hasTail extra)) : Option Nat × Option Nat :=
  let posXs := c.filterMap fun lt =>
    if lt.var.1 < xVarCount k m hasTail && lt.sign then some lt.var.1 else none
  let negXs := c.filterMap fun lt =>
    if lt.var.1 < xVarCount k m hasTail && !lt.sign then some lt.var.1 else none
  (hpListMin? posXs, hpListMax? negXs)

/-- Check whether `rClauseVarsExt` of extended clause `c` intersects active interval `X_i`. -/
def rClauseHasXiExt (k m n extra : Nat) (hasTail : Bool) (i : Fin m)
    (c : Clause (extNumVars k m n hasTail extra)) : Bool :=
  let (mn?, mx?) := rClauseVarsExt k m n extra hasTail c
  mn?.any (inXi k i.1) || mx?.any (inXi k i.1)

/-- **`[VLFK23, Lemma 5.7]` for `ExtChainCNF`:** If `c|_{sigma_i} = some c'` and `r(c)` avoids
`X_i`, then `c'` is supported purely on extended `W`-variables. -/
theorem lemma_5_7_ext_rClauseVars {k m n extra : Nat} (hasTail : Bool) (hn : 0 < n) (i : Fin m)
    {c : Clause (extNumVars k m n hasTail extra)} {c' : Clause (extNumVars k 1 n false extra)}
    (hc' : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c = some c')
    (hno : rClauseHasXiExt k m n extra hasTail i c = false) :
    isWClauseBool isWExtVar c' = true := by
  unfold rClauseHasXiExt rClauseVarsExt at hno
  rw [Bool.or_eq_false_iff] at hno
  unfold isWClauseBool
  rw [List.all_eq_true]
  intro lt' hlt'
  obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
  by_cases hx : lt.var.1 < xVarCount k m hasTail
  · exfalso
    cases hsg : lt.sign
    · have hlt_in : lt.var.1 ∈ c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && !l.sign then some l.var.1 else none :=
        List.mem_filterMap.mpr ⟨lt, hlt, by simp [hx, hsg]⟩
      cases hmx : hpListMax? (c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && !l.sign then some l.var.1 else none) with
      | none => rw [hpListMax_eq_none_iff.mp hmx] at hlt_in; cases hlt_in
      | some mx =>
          obtain ⟨hmx_mem, hmx_le⟩ := hpListMax_spec hmx
          obtain ⟨lmax, hlmax_c, hlmax_eq⟩ := List.mem_filterMap.mp hmx_mem
          by_cases hcond : (lmax.var.1 < xVarCount k m hasTail && !lmax.sign) = true
          · simp only [hcond, ↓reduceIte] at hlmax_eq; cases hlmax_eq
            rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
            have hle := hmx_le lt.var.1 hlt_in
            have hmx_not_xi : inXi k i.1 lmax.var.1 = false := by
              have h2 := hno.2; rw [hmx] at h2; exact h2
            have hmax_lt_hi : lmax.var.1 < i.1 * k + (k - 1) := by
              by_contra hge
              have hsub_m : substLit (sigmaRestrictExt k m n extra hasTail hn i) lmax = .inr true := by
                have heq : sigmaRestrictExt k m n extra hasTail hn i lmax.var =
                    sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx lmax.var.1 hcond.1) := rfl
                dsimp only [substLit]; rw [heq, sigmaRestrictExt_xVarIdx]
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
            have heq : sigmaRestrictExt k m n extra hasTail hn i lt.var =
                sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx lt.var.1 hx) := rfl
            dsimp only [substLit] at hsl
            rw [heq, sigmaRestrictExt_xVarIdx] at hsl
            simp only [hlt_lo, ↓reduceDIte] at hsl; cases hsl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlmax_eq; cases hlmax_eq
    · have hlt_in : lt.var.1 ∈ c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && l.sign then some l.var.1 else none :=
        List.mem_filterMap.mpr ⟨lt, hlt, by simp [hx, hsg]⟩
      cases hmn : hpListMin? (c.filterMap fun l =>
          if l.var.1 < xVarCount k m hasTail && l.sign then some l.var.1 else none) with
      | none => rw [hpListMin_eq_none_iff.mp hmn] at hlt_in; cases hlt_in
      | some mn =>
          obtain ⟨hmn_mem, hmn_le⟩ := hpListMin_spec hmn
          obtain ⟨lmin, hlmin_c, hlmin_eq⟩ := List.mem_filterMap.mp hmn_mem
          by_cases hcond : (lmin.var.1 < xVarCount k m hasTail && lmin.sign) = true
          · simp only [hcond, ↓reduceIte] at hlmin_eq; cases hlmin_eq
            rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hle := hmn_le lt.var.1 hlt_in
            have hmn_not_xi : inXi k i.1 lmin.var.1 = false := by
              have h1 := hno.1; rw [hmn] at h1; exact h1
            have hmin_ge_lo : i.1 * k ≤ lmin.var.1 := by
              by_contra hlt_m
              have hlo : lmin.var.1 < i.1 * k := Nat.lt_of_not_le hlt_m
              have hsub_m : substLit (sigmaRestrictExt k m n extra hasTail hn i) lmin = .inr true := by
                have heq : sigmaRestrictExt k m n extra hasTail hn i lmin.var =
                    sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx lmin.var.1 hcond.1) := rfl
                dsimp only [substLit]; rw [heq, sigmaRestrictExt_xVarIdx]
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
            have heq : sigmaRestrictExt k m n extra hasTail hn i lt.var =
                sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx lt.var.1 hx) := rfl
            dsimp only [substLit] at hsl
            rw [heq, sigmaRestrictExt_xVarIdx] at hsl
            simp only [hlt_lo, hlt_hi, ↓reduceDIte] at hsl; cases hsl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlmin_eq; cases hlmin_eq
  · obtain ⟨j, hj⟩ := extWVarSplit hn lt.var hx
    dsimp only [substLit] at hsl
    rcases hj with ⟨q, hw⟩ | ⟨e, he⟩
    · rw [hw, sigmaRestrictExt_wVarIdx] at hsl; cases hsl
      dsimp [isWExtVar, wVarExtIdx]; exact decide_eq_true (by omega)
    · rw [he, sigmaRestrictExt_extraVarIdx] at hsl; cases hsl
      dsimp [isWExtVar, extraVarExtIdx]; exact decide_eq_true (by omega)

/-! ## Section 2: Part Decomposition `inPartExt` & Overlap Bound (`Lemma 5.8`) -/

/-- Indicator `u ∈ psi_i` for resolution nodes in a pruned `W`-only-non-reused derivation over
`ExtChainCNF`. -/
def inPartExt (k m n extra : Nat) (hasTail : Bool) (hn : 0 < n)
    (nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))) (i : Fin m) : Nat → Bool
  | u =>
      match nodes[u]? with
      | some (.resolveNode _ _ piv cl) =>
          if exactNodeDependsX isWExtVar nodes u then
            if isWExtVar piv then rClauseHasXiExt k m n extra hasTail i cl
            else match sigmaRestrictExt k m n extra hasTail hn i piv with
                 | .inl _ => true
                 | .inr _ => false
          else
            match uniqueSucc? nodes u with
            | some s =>
                if _h : u < s ∧ s < nodes.length then
                  inPartExt k m n extra hasTail hn nodes i s
                else false
            | none => false
      | _ => false
termination_by u => nodes.length - u

private theorem hp_uniqueSucc_of_outdegree_le_one {N : Nat} {cnf : CNF N}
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
    | resolveNode iL iR _ _ => rw [hnd] at huse; rcases huse with rfl | rfl <;> simp
  have hus : u < s := by
    have hsv := hv s hs
    cases hnd : nodes[s]'hs with
    | axiomNode _ => rw [hnd] at huse; cases huse
    | resolveNode iL iR _ _ => rw [hnd] at hsv huse; rcases huse with rfl | rfl <;> omega
  cases hf : uniqueSucc? nodes u with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf s (List.mem_range.mpr hs)
      exact absurd hps hnone
  | some s' =>
      have hs'_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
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
            clear hv hout hps hs'_p hnd_s hnd_s' huse pred hf hne hus hs hs'_lt s s'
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
                        have hex : 1 ≤ xs.countP q := Nat.succ_le_of_lt (List.countP_pos_iff.mpr
                          ⟨_, List.getElem_mem (Nat.lt_of_succ_lt_succ hb), hqb'⟩)
                        have hqx : q x = true := hqa
                        rw [hqx]; simp only [↓reduceIte]; exact Nat.succ_le_succ hex
                | succ a' =>
                    cases b with
                    | zero => omega
                    | succ b' =>
                        exact Nat.le_trans (ih a' b' (Nat.lt_of_succ_lt_succ ha)
                          (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hab) hqa hqb)
                          (Nat.le_add_right _ _)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hpair s' s hs'_lt hs hlt hnd_s' hnd_s
          · exact hpair s s' hs hs'_lt hgt hnd_s hnd_s'
        omega
      subst hsame; exact ⟨rfl, hus, hs⟩

private theorem hp_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem _ hx))
      have ih := hp_nodup_length_le_of_subset as (l₂.erase a) hnd.2 hsub'
      have hlen : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
      rw [List.length_cons]; omega

private theorem lemma_5_8_ext_partCount_at {k m n extra : Nat} {hasTail : Bool}
    (hk : 2 ≤ k) (hn : 0 < n)
    (nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))) :
    ∀ u, u < nodes.length →
      ((List.finRange m).filter (fun i => inPartExt k m n extra hasTail hn nodes i u)).length ≤ 2 := by
  have hstrong : ∀ d u, nodes.length - u ≤ d → u < nodes.length →
      ((List.finRange m).filter (fun i => inPartExt k m n extra hasTail hn nodes i u)).length ≤ 2 := by
    intro d
    induction d with
    | zero => intro u hd hu; omega
    | succ d ih =>
        intro u hd hu
        cases hnd : nodes[u]'hu with
        | axiomNode c =>
            have h0 : (List.finRange m).filter
                (fun i => inPartExt k m n extra hasTail hn nodes i u) = [] := by
              rw [List.filter_eq_nil_iff]
              intro i _; rw [inPartExt, List.getElem?_eq_getElem hu, hnd]; simp
            rw [h0]; exact Nat.zero_le _
        | resolveNode iL iR piv cl =>
            by_cases hdx : exactNodeDependsX isWExtVar nodes u = true
            · by_cases hwp : isWExtVar piv = true
              · let mn? := (rClauseVarsExt k m n extra hasTail cl).1
                let mx? := (rClauseVarsExt k m n extra hasTail cl).2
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
                    (fun i => inPartExt k m n extra hasTail hn nodes i u), i ∈ cand := by
                  intro i hi
                  have hip := (List.mem_filter.mp hi).2
                  rw [inPartExt, List.getElem?_eq_getElem hu, hnd] at hip
                  simp only [hdx, hwp, ↓reduceIte] at hip
                  unfold rClauseHasXiExt at hip; dsimp only at hip
                  rw [Bool.or_eq_true] at hip
                  have hdiv_of_inXi : ∀ {u0 : Nat}, inXi k i.1 u0 = true → u0 / k = i.1 := by
                    intro u0 hu0; unfold inXi at hu0
                    rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq,
                      decide_eq_true_eq] at hu0
                    have heq : u0 = (u0 - i.1 * k) + i.1 * k := by omega
                    rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
                      Nat.zero_add]
                  rcases hip with hmn | hmx
                  · cases hq : (rClauseVarsExt k m n extra hasTail cl).1 with
                    | none => rw [hq] at hmn; cases hmn
                    | some a =>
                        rw [hq] at hmn; have hda := hdiv_of_inXi hmn
                        refine List.mem_append_left _ ?_
                        rw [show mn? = some a from hq]; dsimp only
                        split_ifs with hlt
                        · exact List.mem_singleton.mpr (Fin.ext hda.symm)
                        · exact absurd (hda ▸ i.2) hlt
                  · cases hq : (rClauseVarsExt k m n extra hasTail cl).2 with
                    | none => rw [hq] at hmx; cases hmx
                    | some b =>
                        rw [hq] at hmx; have hdb := hdiv_of_inXi hmx
                        refine List.mem_append_right _ ?_
                        rw [show mx? = some b from hq]; dsimp only
                        split_ifs with hlt
                        · exact List.mem_singleton.mpr (Fin.ext hdb.symm)
                        · exact absurd (hdb ▸ i.2) hlt
                exact Nat.le_trans (hp_nodup_length_le_of_subset _ cand
                  (List.Nodup.filter _ (List.nodup_finRange m)) hsub) hcand_len
              · have hwp_f : isWExtVar piv = false := Bool.eq_false_iff.mpr hwp
                have hpiv_x : piv.1 < xVarCount k m hasTail := by
                  unfold isWExtVar at hwp_f; rw [decide_eq_false_iff_not] at hwp_f; omega
                let cand : List (Fin m) :=
                  if h : piv.1 / k < m then [⟨piv.1 / k, h⟩] else []
                have hcand_len : cand.length ≤ 1 := by dsimp [cand]; split_ifs <;> simp
                have hsub : ∀ i ∈ (List.finRange m).filter
                    (fun i => inPartExt k m n extra hasTail hn nodes i u), i ∈ cand := by
                  intro i hi
                  have hip := (List.mem_filter.mp hi).2
                  rw [inPartExt, List.getElem?_eq_getElem hu, hnd] at hip
                  simp only [hdx, hwp_f, ↓reduceIte, Bool.false_eq_true] at hip
                  have hpeq : sigmaRestrictExt k m n extra hasTail hn i piv =
                      sigmaRestrictExt k m n extra hasTail hn i (xVarExtIdx piv.1 hpiv_x) := rfl
                  rw [hpeq, sigmaRestrictExt_xVarIdx] at hip
                  by_cases hlo : piv.1 < i.1 * k
                  · simp only [hlo, ↓reduceDIte] at hip; cases hip
                  · by_cases hhi : piv.1 < i.1 * k + (k - 1)
                    · have hdiv : piv.1 / k = i.1 := by
                        have heq : piv.1 = (piv.1 - i.1 * k) + i.1 * k := by omega
                        rw [heq, Nat.add_mul_div_right _ _ (by omega),
                          Nat.div_eq_of_lt (by omega), Nat.zero_add]
                      dsimp [cand]; split_ifs with hlt
                      · exact List.mem_singleton.mpr (Fin.ext hdiv.symm)
                      · exact absurd (hdiv ▸ i.2) hlt
                    · simp only [hlo, hhi, ↓reduceDIte] at hip; cases hip
                exact Nat.le_trans (hp_nodup_length_le_of_subset _ cand
                  (List.Nodup.filter _ (List.nodup_finRange m)) hsub) (by omega)
            · have hdx_f : exactNodeDependsX isWExtVar nodes u = false := Bool.eq_false_iff.mpr hdx
              cases hs : uniqueSucc? nodes u with
              | none =>
                  have h0 : (List.finRange m).filter
                      (fun i => inPartExt k m n extra hasTail hn nodes i u) = [] := by
                    rw [List.filter_eq_nil_iff]; intro i _
                    rw [inPartExt, List.getElem?_eq_getElem hu, hnd, hs]; simp [hdx_f]
                  rw [h0]; exact Nat.zero_le _
              | some s =>
                  by_cases hus : u < s ∧ s < nodes.length
                  · have hfeq : (fun i => inPartExt k m n extra hasTail hn nodes i u) =
                        (fun i => inPartExt k m n extra hasTail hn nodes i s) := by
                      funext i
                      rw [inPartExt, List.getElem?_eq_getElem hu, hnd, hs]; simp [hdx_f, hus]
                    rw [hfeq]; exact ih s (by omega) hus.2
                  · have h0 : (List.finRange m).filter
                        (fun i => inPartExt k m n extra hasTail hn nodes i u) = [] := by
                      rw [List.filter_eq_nil_iff]; intro i _
                      rw [inPartExt, List.getElem?_eq_getElem hu, hnd, hs]; simp [hdx_f, hus]
                    rw [h0]; exact Nat.zero_le _
  exact fun u hu => hstrong nodes.length u (by omega) hu

private theorem hp_list_filter_le_of_imp {α : Type} (l : List α) (f g : α → Bool)
    (himp : ∀ a ∈ l, f a = true → g a = true) : (l.filter f).length ≤ (l.filter g).length := by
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

private theorem hp_countP_range_filter {α : Type} (xs : List α) (f : Nat → Bool) (q : α → Bool)
    (hf : ∀ u, (hu : u < xs.length) → f u = true → q (xs[u]'hu) = true) :
    ((List.range xs.length).filter f).length ≤ xs.countP q := by
  have hle : ((List.range xs.length).filter f).length ≤
      ((List.range xs.length).filter (fun u =>
        match xs[u]? with | some nd => q nd | none => false)).length := by
    apply hp_list_filter_le_of_imp
    intro u hu hfu; have hult := List.mem_range.mp hu
    rw [List.getElem?_eq_getElem hult]; exact hf u hult hfu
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
          congr 1; rw [List.filter_map, List.length_map, ← ih]
          apply congrArg List.length; apply List.filter_congr; intro u _; rfl
        · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
          simp only [hqf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [List.filter_map, List.length_map, ← ih]
          apply congrArg List.length; apply List.filter_congr; intro u _; rfl
  exact Nat.le_trans hle (Nat.le_of_eq heq)

/-- **`[VLFK23, Lemma 5.8]` for `ExtChainCNF`:** Total resolution count summed across all `m`
parts `psi_i` is at most `2 * nodes.countP exactDAGNodeIsResolve`. -/
theorem lemma_5_8_ext_partCount {k m n extra : Nat} {hasTail : Bool} (hk : 2 ≤ k) (hn : 0 < n)
    (nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))) :
    ((List.finRange m).map fun i =>
      ((List.range nodes.length).filter fun u =>
        inPartExt k m n extra hasTail hn nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length).sum ≤
      2 * nodes.countP exactDAGNodeIsResolve := by
  let isResU : Nat → Bool := fun u =>
    match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false
  let cell (i : Fin m) (u : Nat) : Nat :=
    if inPartExt k m n extra hasTail hn nodes i u && isResU u then 1 else 0
  have hrow : ∀ i : Fin m,
      ((List.range nodes.length).filter fun u =>
        inPartExt k m n extra hasTail hn nodes i u && isResU u).length =
      ((List.range nodes.length).map fun u => cell i u).sum := by
    intro i
    induction (List.range nodes.length) with
    | nil => rfl
    | cons u us ih =>
        rw [List.filter_cons, List.map_cons]
        by_cases h : (inPartExt k m n extra hasTail hn nodes i u && isResU u) = true
        · simp only [h, ↓reduceIte, List.length_cons, List.sum_cons, ih]
          dsimp only [cell]; simp [h, Nat.add_comm]
        · simp only [h, Bool.false_eq_true, ↓reduceIte, List.sum_cons, ih]
          dsimp only [cell]; simp [h]
  have hcol : ∀ u ∈ List.range nodes.length,
      ((List.finRange m).map fun i => cell i u).sum ≤ if isResU u then 2 else 0 := by
    intro u hu; have hu_lt := List.mem_range.mp hu
    by_cases hru : isResU u = true
    · simp only [hru, ↓reduceIte]
      have hcnt : ((List.finRange m).map fun i => cell i u).sum =
          ((List.finRange m).filter
            (fun i => inPartExt k m n extra hasTail hn nodes i u)).length := by
        induction (List.finRange m) with
        | nil => rfl
        | cons a as iha =>
            rw [List.map_cons, List.filter_cons, List.sum_cons]
            by_cases ha : inPartExt k m n extra hasTail hn nodes a u = true
            · simp only [ha, ↓reduceIte, List.length_cons, iha]; dsimp only [cell]
              simp [hru, ha, Nat.add_comm]
            · simp only [ha, iha]; dsimp only [cell]; simp [hru, ha]
      rw [hcnt]; exact lemma_5_8_ext_partCount_at hk hn nodes u hu_lt
    · have hrf : isResU u = false := Bool.eq_false_iff.mpr hru
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      have hz : ((List.finRange m).map fun i => cell i u).sum = 0 := by
        induction (List.finRange m) with
        | nil => rfl
        | cons a as iha =>
            rw [List.map_cons, List.sum_cons, iha]; dsimp only [cell]; simp [hrf]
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
        ((List.range nodes.length).filter fun u =>
          inPartExt k m n extra hasTail hn nodes i u && isResU u).length).sum =
      ((List.finRange m).map fun i => (List.range nodes.length |>.map fun u => cell i u).sum).sum :=
    by congr 1; exact List.map_congr_left fun i _ => hrow i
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
        rw [List.map_cons, List.sum_cons, List.filter_cons]; split_ifs <;> (simp [ih]; try omega)
  have hcpr : ((List.range nodes.length).filter isResU).length ≤ nodes.countP exactDAGNodeIsResolve :=
    hp_countP_range_filter nodes isResU exactDAGNodeIsResolve fun u hu hru => by
      dsimp only [isResU] at hru; rw [List.getElem?_eq_getElem hu] at hru; exact hru
  rw [hsum_rows, hswap]
  exact Nat.le_trans hsum_cols (h2cnt ▸ Nat.mul_le_mul_left 2 hcpr)


/-! ## Section 3: Syntactic Interval Derivations `eta_i` (`Lemma 5.9`) -/

private theorem hp_clauseSubset_isNonTaut {n : Nat} {c₁ c₂ : Clause n}
    (hsub : ClauseSubset c₁ c₂) (hnt : IsNonTaut c₂) : IsNonTaut c₁ :=
  fun ⟨lt, h1, h2⟩ => hnt ⟨lt, hsub lt h1, hsub (litNeg lt) h2⟩

private theorem hp_clauseRestrict_nonTaut {n n' : Nat} {ρ : Fin n → Sum (Fin n') Bool}
    {c : Clause n} {c' : Clause n'} (hc : clauseRestrictBool ρ c = some c') :
    IsNonTaut c' := by
  intro ⟨lt', h1, h2⟩
  obtain ⟨m1, hm1, hs1⟩ := (mem_clauseRestrict_iff hc lt').mp h1
  obtain ⟨m2, hm2, hs2⟩ := (mem_clauseRestrict_iff hc (litNeg lt')).mp h2
  have hne : clauseRestrictBool ρ c ≠ none := by rw [hc]; simp
  exact (not_congr clauseRestrict_none_iff).mp hne (Or.inr ⟨m1, hm1, m2, hm2, lt', hs1, hs2⟩)

private theorem hp_clauseSubset_isWClause {n : Nat} (isW : Fin n → Bool) {c₁ c₂ : Clause n}
    (hsub : ClauseSubset c₁ c₂) (hW : isWClauseBool isW c₂ = true) : isWClauseBool isW c₁ = true := by
  unfold isWClauseBool at hW ⊢
  rw [List.all_eq_true] at hW ⊢
  exact fun lt hlt => hW lt (hsub lt hlt)

private theorem hp_wBlockCountExt_mono {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    {c₁ c₂ : Clause (extNumVars k m n hasTail extra)} (hsub : ClauseSubset c₁ c₂) :
    wBlockCountExt k m n extra hasTail hn c₁ ≤ wBlockCountExt k m n extra hasTail hn c₂ := by
  unfold wBlockCountExt wBlocksOfClauseExt
  apply hp_list_filter_le_of_imp
  intro j _ hj
  rw [List.any_eq_true] at hj ⊢
  obtain ⟨lt, hlt, hl⟩ := hj
  exact ⟨lt, hsub lt hlt, hl⟩

private theorem hp_wBlockCountExt_sigmaRestrictExt_le {k m n extra : Nat} {hasTail : Bool}
    (hn : 0 < n) (i : Fin m)
    {c : Clause (extNumVars k m n hasTail extra)} {c' : Clause (extNumVars k 1 n false extra)}
    (hc' : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c = some c') :
    wBlockCountExt k 1 n extra false hn c' ≤ wBlockCountExt k m n extra hasTail hn c := by
  unfold wBlockCountExt wBlocksOfClauseExt
  apply hp_list_filter_le_of_imp
  intro j _ hj
  rw [List.any_eq_true] at hj ⊢
  obtain ⟨lt', hlt', hwb'⟩ := hj
  rw [decide_eq_true_eq] at hwb'
  obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
  have hlt_v : ∃ v', sigmaRestrictExt k m n extra hasTail hn i lt.var = .inl v' ∧
      lt' = ⟨v', lt.sign⟩ := by
    dsimp only [substLit] at hsl
    cases hv : sigmaRestrictExt k m n extra hasTail hn i lt.var with
    | inr b => rw [hv] at hsl; cases hsl
    | inl v' => rw [hv] at hsl; exact ⟨v', rfl, (Sum.inl.inj hsl).symm⟩
  obtain ⟨v', hv', rfl⟩ := hlt_v
  have hxw := (sigmaRestrictExt_isWVar_eq hn i hv').1
  have hv'_nx : ¬ v'.1 < xVarCount k 1 false := by
    dsimp only at hwb'
    rw [wBlockExtOf?] at hwb'
    split_ifs at hwb' with hge
    omega
  have hlt'_w : isWExtVar (k := k) (m := 1) (n := n) (hasTail := false) (extra := extra) v' =
      true := by
    dsimp [isWExtVar]; exact decide_eq_true (by omega)
  have hlt_w : isWExtVar (k := k) (m := m) (n := n) (hasTail := hasTail) (extra := extra) lt.var =
      true := by rw [hxw]; exact hlt'_w
  have hlt_nx : ¬ lt.var.1 < xVarCount k m hasTail := by
    have := of_decide_eq_true hlt_w; omega
  obtain ⟨j0, hj0⟩ := extWVarSplit hn v' hv'_nx
  obtain ⟨j1, hj1⟩ := extWVarSplit hn lt.var hlt_nx
  have hj0_eq : j0 = j := by
    rcases hj0 with ⟨q0, hv0⟩ | ⟨e0, hv0⟩
    · rw [hv0, wBlockExtOf_wVar] at hwb'; exact Option.some.inj hwb'
    · rw [hv0, wBlockExtOf_extraVar] at hwb'; exact Option.some.inj hwb'
  have hj1_eq : j1 = j := by
    rw [← hj0_eq]
    rcases hj1 with ⟨q1, hu1⟩ | ⟨e1, hu1⟩ <;> rcases hj0 with ⟨q0, hv0⟩ | ⟨e0, hv0⟩
    · rw [hu1, sigmaRestrictExt_wVarIdx] at hv'
      exact (extWVarIdx_inj ((Sum.inl.inj hv').trans hv0)).1
    · rw [hu1, sigmaRestrictExt_wVarIdx] at hv'
      exact absurd ((Sum.inl.inj hv').trans hv0) (extWVar_ne_extraVar _ _ _ _)
    · rw [hu1, sigmaRestrictExt_extraVarIdx] at hv'
      exact absurd ((Sum.inl.inj hv').trans hv0).symm (extWVar_ne_extraVar _ _ _ _)
    · rw [hu1, sigmaRestrictExt_extraVarIdx] at hv'
      exact (extExtraVarIdx_inj ((Sum.inl.inj hv').trans hv0)).1
  have hjb : j1 = j := hj1_eq
  refine ⟨lt, hlt, decide_eq_true ?_⟩
  rcases hj1 with ⟨q1, hu1⟩ | ⟨e1, hu1⟩
  · rw [hu1, wBlockExtOf_wVar, hjb]
  · rw [hu1, wBlockExtOf_extraVar, hjb]

private theorem hp_exactDAGNodesValid_push_axiom {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {c : Clause n} (hc : c ∈ cnf) (hnt : IsNonTaut c) :
    exactDAGNodesValid cnf (nodes ++ [.axiomNode c]) := by
  let ns := nodes ++ [.axiomNode c]
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjlt : j < nodes.length
  · have hj_ns : j < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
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
    rw [hget]; exact ⟨hc, hnt⟩

private theorem hp_exactDAGNodesValid_push_resolve {n : Nat} {cnf : CNF n}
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
  · have hj_ns : j < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    have hget : ns[j]'hj_ns = nodes[j]'hjlt := List.getElem_append_left hjlt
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
    have hget : ns[nodes.length]'hj_ns = .resolveNode iL iR v c := by
      dsimp only [ns]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
    rw [hget]
    refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hnt⟩
    · rw [List.getElem?_append_left hL]; exact hnL
    · rw [List.getElem?_append_left hR]; exact hnR

private theorem hp_depX_push_axiom {n : Nat} (isW : Fin n → Bool)
    (nodes : List (ExactDAGNode n)) (cl : Clause n) :
    exactNodeDependsX isW (nodes ++ [.axiomNode cl]) nodes.length = !(isWClauseBool isW cl) := by
  let ns := nodes ++ [.axiomNode cl]
  have hget : ns[nodes.length]? = some (.axiomNode cl) := by
    dsimp only [ns]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  exact exactNodeDependsX_axiom isW ns hget

private theorem hp_depX_push_resolve {n : Nat} (isW : Fin n → Bool)
    (nodes : List (ExactDAGNode n)) {iL iR : Nat} (v : Fin n) (cl : Clause n)
    (hL : iL < nodes.length) (hR : iR < nodes.length) :
    exactNodeDependsX isW (nodes ++ [.resolveNode iL iR v cl]) nodes.length =
      (exactNodeDependsX isW nodes iL || exactNodeDependsX isW nodes iR) := by
  let ns := nodes ++ [.resolveNode iL iR v cl]
  have hget : ns[nodes.length]? = some (.resolveNode iL iR v cl) := by
    dsimp only [ns]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [exactNodeDependsX_resolve isW ns hget hL hR,
    exactNodeDependsX_push isW nodes _ hL, exactNodeDependsX_push isW nodes _ hR]

private theorem hp_chainCNF_noDepX_isWClause {n : Nat} (isW : Fin n → Bool) {cnf : CNF n}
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

private theorem hp_sigmaRestrictExt_of_isWVar {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {u : Fin (extNumVars k m n hasTail extra)} (hw : isWExtVar u = true) :
    ∃ v' : Fin (extNumVars k 1 n false extra),
      sigmaRestrictExt k m n extra hasTail hn i u = .inl v' ∧ isWExtVar v' = true := by
  have hnx : ¬ u.1 < xVarCount k m hasTail := by
    have := of_decide_eq_true hw; omega
  obtain ⟨j0, hj0⟩ := extWVarSplit hn u hnx
  rcases hj0 with ⟨q0, rfl⟩ | ⟨e0, rfl⟩
  · exact ⟨wVarExtIdx j0 q0, sigmaRestrictExt_wVarIdx hn i j0 q0,
      by dsimp [isWExtVar, wVarExtIdx]; exact decide_eq_true (by omega)⟩
  · exact ⟨extraVarExtIdx j0 e0, sigmaRestrictExt_extraVarIdx hn i j0 e0,
      by dsimp [isWExtVar, extraVarExtIdx]; exact decide_eq_true (by omega)⟩

private theorem hp_isWVar_false_of_sigmaRestrictExt_inr {k m n extra : Nat} {hasTail : Bool}
    (hn : 0 < n) (i : Fin m) {u : Fin (extNumVars k m n hasTail extra)} {b : Bool}
    (hb : sigmaRestrictExt k m n extra hasTail hn i u = .inr b) : isWExtVar u = false := by
  by_contra hw
  obtain ⟨_, hm, _⟩ := hp_sigmaRestrictExt_of_isWVar hn i (Bool.eq_true_of_not_eq_false hw)
  rw [hm] at hb; cases hb

private theorem hp_sigmaRestrictExt_w_clause {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Fin m) {c : Clause (extNumVars k m n hasTail extra)}
    (hW : isWClauseBool isWExtVar c = true) (hnt : IsNonTaut c) :
    ∃ c' : Clause (extNumVars k 1 n false extra),
      clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c = some c' ∧
      isWClauseBool isWExtVar c' = true ∧
      (∀ lt ∈ c, ∃ v', sigmaRestrictExt k m n extra hasTail hn i lt.var = .inl v' ∧
        isWExtVar v' = true ∧ ⟨v', lt.sign⟩ ∈ c') := by
  let ρ := sigmaRestrictExt k m n extra hasTail hn i
  have hmap_w : ∀ lt ∈ c, ∃ v', ρ lt.var = .inl v' ∧ isWExtVar v' = true ∧
      substLit ρ lt = .inl ⟨v', lt.sign⟩ := by
    intro lt hlt
    obtain ⟨v', hv', hwv'⟩ := hp_sigmaRestrictExt_of_isWVar hn i ((List.all_eq_true.mp hW) lt hlt)
    exact ⟨v', hv', hwv', by dsimp only [substLit, ρ]; rw [hv']⟩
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
      have hvar_eq := ((sigmaRestrictExt_isWVar_eq hn i hv1).2 lt₂.var hv2_eq).symm
      have hsgn_eq : lt₂.sign = !lt₁.sign := by
        have := congrArg Lit.sign
          ((Sum.inl.inj hs2).trans (congrArg litNeg (Sum.inl.inj hs1)).symm)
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

private theorem hp_clauseRestrictExt_no_cancel_inj {k m n extra : Nat} {hasTail : Bool}
    (hn : 0 < n) (i : Fin m) {c₁ c₂ c : Clause (extNumVars k m n hasTail extra)}
    {p : Fin (extNumVars k m n hasTail extra)} {p' : Fin (extNumVars k 1 n false extra)}
    (hres : IsExactResolve c₁ c₂ p c) (hnt1 : IsNonTaut c₁) (hnt2 : IsNonTaut c₂)
    (hp : sigmaRestrictExt k m n extra hasTail hn i p = .inl p')
    {c' : Clause (extNumVars k 1 n false extra)}
    (hc : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c = some c') :
    (∃ c₁', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c₁ = some c₁') ∧
    (∃ c₂', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c₂ = some c₂') := by
  have hp_inj := (sigmaRestrictExt_isWVar_eq hn i hp).2
  have hn1 : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c₁ ≠ none := fun h => by
    have hbad := subst_survive_no_cancel_when_piv_inj
      (sigmaRestrictExt k m n extra hasTail hn i) true
      (fun lt hl hne => (hres.2.2 lt).mpr (Or.inl ⟨hl, hne⟩)) hres.1 hnt1 hp hp_inj h
    rw [hbad] at hc; cases hc
  have hn2 : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c₂ ≠ none := fun h => by
    have hbad := subst_survive_no_cancel_when_piv_inj
      (sigmaRestrictExt k m n extra hasTail hn i) false
      (fun lt hr hne => (hres.2.2 lt).mpr (Or.inr ⟨hr, hne⟩)) hres.2.1 hnt2 hp hp_inj h
    rw [hbad] at hc; cases hc
  constructor
  · cases h1 : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c₁ with
    | none => exact absurd h1 hn1
    | some c₁' => exact ⟨c₁', rfl⟩
  · cases h2 : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail hn i) c₂ with
    | none => exact absurd h2 hn2
    | some c₂' => exact ⟨c₂', rfl⟩

private structure PartStateExt (k n extra : Nat) where
  pNodes : List (ExactDAGNode (extNumVars k 1 n false extra))
  mapNode : List (Option Nat)
  done : Option Nat

private def partStepExt (k m n extra : Nat) (hasTail : Bool) (hn : 0 < n) (i : Fin m)
    (nodes : List (ExactDAGNode (extNumVars k m n hasTail extra)))
    (u : Nat) (st : PartStateExt k n extra) : PartStateExt k n extra :=
  if st.done.isSome then
    ⟨st.pNodes, st.mapNode ++ [none], st.done⟩
  else
    let σ := sigmaRestrictExt k m n extra hasTail hn i
    match nodes[u]? with
    | none => ⟨st.pNodes, st.mapNode ++ [none], st.done⟩
    | some (.axiomNode c) =>
        match clauseRestrictBool σ c with
        | none => ⟨st.pNodes, st.mapNode ++ [none], st.done⟩
        | some c' =>
            let idx := st.pNodes.length
            ⟨st.pNodes ++ [.axiomNode c'], st.mapNode ++ [some idx], none⟩
    | some (.resolveNode iL iR piv cl) =>
        if exactNodeDependsX isWExtVar nodes u = false then
          if inPartExt k m n extra hasTail hn nodes i u then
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
                  if inPartExt k m n extra hasTail hn nodes i u then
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
                                if exactNodeDependsX isWExtVar pNodes' idx &&
                                   isWClauseBool isWExtVar newC then some idx else none
                              ⟨pNodes', st.mapNode ++ [some idx], done'⟩
                        | _, _ => ⟨st.pNodes, st.mapNode ++ [none], none⟩
                    | _, _ => ⟨st.pNodes, st.mapNode ++ [none], none⟩
                  else
                    ⟨st.pNodes, st.mapNode ++ [none], none⟩

private def partRunExt (k m n extra : Nat) (hasTail : Bool) (hn : 0 < n) (i : Fin m)
    (nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))) :
    Nat → PartStateExt k n extra
  | 0 => ⟨[], [], none⟩
  | s + 1 => partStepExt k m n extra hasTail hn i nodes s (partRunExt k m n extra hasTail hn i nodes s)

private structure PartInvExt {extra extraMinQ k m n : Nat} (spec : ExtSpec extra extraMinQ)
    {hasTail : Bool} (hk : 2 ≤ k) (hm : 0 < m) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    (i : Fin m) (nodes : List (ExactDAGNode (extNumVars k m n hasTail extra)))
    (s : Nat) (st : PartStateExt k n extra) : Prop where
  map_len : st.mapNode.length = s
  valid : exactDAGNodesValid
    (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) st.pNodes
  res_bound : st.pNodes.countP exactDAGNodeIsResolve ≤
    ((List.range s).filter fun u => inPartExt k m n extra hasTail (by omega) nodes i u &&
      match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length
  node_src : ∀ idx, (hidx : idx < st.pNodes.length) →
    ∃ u < s, ∃ hu : u < nodes.length, ∃ c',
      clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i)
        (nodes[u]'hu).clause = some c' ∧ ClauseSubset (st.pNodes[idx]'hidx).clause c'
  done_spec : match st.done with
    | some t =>
        ∃ ht : t < st.pNodes.length,
          isWClauseBool isWExtVar (st.pNodes[t]'ht).clause = true ∧
          exactNodeDependsX isWExtVar st.pNodes t = true
    | none =>
        (∀ idx, (hidx : idx < st.pNodes.length) →
          exactNodeDependsX isWExtVar st.pNodes idx = true →
          isWClauseBool isWExtVar (st.pNodes[idx]'hidx).clause = false) ∧
        (∀ u < s, ∀ hu : u < nodes.length,
          (exactNodeDependsX isWExtVar nodes u = false →
            (inPartExt k m n extra hasTail (by omega) nodes i u = true ∨
              ∃ c, nodes[u]? = some (.axiomNode c)) →
            ∃ idx, ∃ hidx : idx < st.pNodes.length,
              st.mapNode[u]? = some (some idx) ∧
              exactNodeDependsX isWExtVar st.pNodes idx = false ∧
              ∀ c', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i)
                  (nodes[u]'hu).clause = some c' →
                ClauseEquiv (st.pNodes[idx]'hidx).clause c') ∧
          (exactNodeDependsX isWExtVar nodes u = true →
            ∀ c', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i)
                (nodes[u]'hu).clause = some c' →
              ∃ idx, ∃ hidx : idx < st.pNodes.length,
                st.mapNode[u]? = some (some idx) ∧
                exactNodeDependsX isWExtVar st.pNodes idx = true ∧
                ClauseSubset (st.pNodes[idx]'hidx).clause c'))

private theorem hp_clauseEquiv_resolve {n : Nat} {a a' b b' c' : Clause n} {p : Fin n}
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

private theorem partStepExt_keep_inv {extra extraMinQ k m n : Nat}
    {spec : ExtSpec extra extraMinQ} {hasTail : Bool} {hk : 2 ≤ k} {hm : 0 < m}
    {hn : 2 ≤ n} {hnq : extraMinQ ≤ n} {i : Fin m}
    {nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))}
    {s : Nat} (hs : s ≤ nodes.length) {st : PartStateExt k n extra}
    (inv : PartInvExt spec hk hm hn hnq i nodes s st) (entry : Option Nat)
    (hres : ((List.range (s + 1)).filter fun u =>
        inPartExt k m n extra hasTail (by omega) nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
      st.pNodes.countP exactDAGNodeIsResolve)
    (hdone : st.done = none →
      (∀ hu : s < nodes.length,
        (exactNodeDependsX isWExtVar nodes s = false →
          (inPartExt k m n extra hasTail (by omega) nodes i s = true ∨
            ∃ c, nodes[s]? = some (.axiomNode c)) →
          ∃ idx, ∃ hidx : idx < st.pNodes.length,
            entry = some idx ∧
            exactNodeDependsX isWExtVar st.pNodes idx = false ∧
            ∀ c', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i)
                (nodes[s]'hu).clause = some c' →
              ClauseEquiv (st.pNodes[idx]'hidx).clause c') ∧
        (exactNodeDependsX isWExtVar nodes s = true →
          ∀ c', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i)
              (nodes[s]'hu).clause = some c' →
            ∃ idx, ∃ hidx : idx < st.pNodes.length,
              entry = some idx ∧
              exactNodeDependsX isWExtVar st.pNodes idx = true ∧
              ClauseSubset (st.pNodes[idx]'hidx).clause c'))) :
    PartInvExt spec hk hm hn hnq i nodes (s + 1) ⟨st.pNodes, st.mapNode ++ [entry], st.done⟩ where
  map_len := by simp [inv.map_len]
  valid := inv.valid
  res_bound := hres
  node_src := fun idx hidx => by
    obtain ⟨u, hus, hu, c', hc', hsub⟩ := inv.node_src idx hidx
    exact ⟨u, Nat.lt_succ_of_lt hus, hu, c', hc', hsub⟩
  done_spec := by
    cases hd : st.done with
    | some t =>
        have hd' := inv.done_spec; rw [hd] at hd'; exact hd'
    | none =>
        have hd' := inv.done_spec; rw [hd] at hd'
        refine ⟨hd'.1, fun u hus hu => ?_⟩
        let m' := st.mapNode ++ [entry]
        by_cases hus_lt : u < s
        · have hget : m'[u]? = st.mapNode[u]? :=
            List.getElem?_append_left (by rw [inv.map_len]; exact hus_lt)
          rw [hget]; exact hd'.2 u hus_lt hu
        · have hue : u = s := by omega
          subst hue
          have hget : m'[u]? = some entry := by
            dsimp only [m']
            rw [List.getElem?_append_right (by rw [inv.map_len]), inv.map_len, Nat.sub_self]; rfl
          dsimp only; dsimp only [m'] at hget
          simp only [hget, Option.some.injEq]
          exact hdone hd hu

private theorem partStepExt_keep_inv_none {extra extraMinQ k m n : Nat}
    {spec : ExtSpec extra extraMinQ} {hasTail : Bool} {hk : 2 ≤ k} {hm : 0 < m}
    {hn : 2 ≤ n} {hnq : extraMinQ ≤ n} {i : Fin m}
    {nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))}
    {s : Nat} (hs : s ≤ nodes.length) {st : PartStateExt k n extra}
    (inv : PartInvExt spec hk hm hn hnq i nodes s st) (hd : st.done = none) (entry : Option Nat)
    (hres : ((List.range (s + 1)).filter fun u =>
        inPartExt k m n extra hasTail (by omega) nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
      st.pNodes.countP exactDAGNodeIsResolve)
    (hdone : ∀ hu : s < nodes.length,
      (exactNodeDependsX isWExtVar nodes s = false →
        (inPartExt k m n extra hasTail (by omega) nodes i s = true ∨
          ∃ c, nodes[s]? = some (.axiomNode c)) →
        ∃ idx, ∃ hidx : idx < st.pNodes.length,
          entry = some idx ∧
          exactNodeDependsX isWExtVar st.pNodes idx = false ∧
          ∀ c', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i)
              (nodes[s]'hu).clause = some c' →
            ClauseEquiv (st.pNodes[idx]'hidx).clause c') ∧
      (exactNodeDependsX isWExtVar nodes s = true →
        ∀ c', clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i)
            (nodes[s]'hu).clause = some c' →
          ∃ idx, ∃ hidx : idx < st.pNodes.length,
            entry = some idx ∧
            exactNodeDependsX isWExtVar st.pNodes idx = true ∧
            ClauseSubset (st.pNodes[idx]'hidx).clause c')) :
    PartInvExt spec hk hm hn hnq i nodes (s + 1) ⟨st.pNodes, st.mapNode ++ [entry], none⟩ := by
  have hp := partStepExt_keep_inv hs inv entry hres (fun _ => hdone)
  rwa [hd] at hp

private theorem hp_range_filter_succ_ge {p : Nat → Bool} (s : Nat) :
    ((List.range s).filter p).length ≤ ((List.range (s + 1)).filter p).length := by
  rw [List.range_succ, List.filter_append, List.length_append]; exact Nat.le_add_right _ _

private theorem hp_range_filter_succ_eq_add_one {p : Nat → Bool} (s : Nat) (hps : p s = true) :
    ((List.range (s + 1)).filter p).length = ((List.range s).filter p).length + 1 := by
  rw [List.range_succ, List.filter_append, List.filter_cons, hps]; simp [List.length_append]

private theorem partStepExt_step_inv {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) {hasTail : Bool} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 2 ≤ n) (hnq : extraMinQ ≤ n) (i : Fin m)
    {nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))}
    (hv : exactDAGNodesValid (ExtChainCNF spec k m n (by omega) hm (by omega) hnq hasTail) nodes)
    (hwout : ∀ u, (hu : u < nodes.length) →
      isWClauseBool isWExtVar (nodes[u]'hu).clause = true →
      (∃ iL iR v c, nodes[u] = .resolveNode iL iR v c) → exactDAGOutdegree nodes u ≤ 1)
    (s : Nat) (hs : s < nodes.length) (st : PartStateExt k n extra)
    (inv : PartInvExt spec hk hm hn hnq i nodes s st) :
    PartInvExt spec hk hm hn hnq i nodes (s + 1)
      (partStepExt k m n extra hasTail (by omega) i nodes s st) := by
  let σ := sigmaRestrictExt k m n extra hasTail (by omega) i
  unfold partStepExt
  cases hd : st.done with
  | some t =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hres_ge : ((List.range (s + 1)).filter fun u =>
          inPartExt k m n extra hasTail (by omega) nodes i u &&
          match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
          st.pNodes.countP exactDAGNodeIsResolve :=
        Nat.le_trans inv.res_bound (hp_range_filter_succ_ge s)
      have hkp := partStepExt_keep_inv (Nat.le_of_lt hs) inv none hres_ge
        (fun h => by rw [hd] at h; cases h)
      simpa [hd] using hkp
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hd_inv := inv.done_spec
      rw [hd] at hd_inv
      have hget_s : nodes[s]? = some (nodes[s]'hs) := List.getElem?_eq_getElem hs
      have hs_v := hv s hs
      cases hnd : nodes[s]'hs with
      | axiomNode c =>
          rw [hget_s, hnd]; dsimp only
          rw [hnd] at hs_v
          cases hcr : clauseRestrictBool (sigmaRestrictExt k m n extra hasTail (by omega) i) c with
          | none =>
              have hnone_res : ((List.range (s + 1)).filter fun u =>
                  inPartExt k m n extra hasTail (by omega) nodes i u &&
                  match nodes[u]? with
                  | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                  st.pNodes.countP exactDAGNodeIsResolve :=
                Nat.le_trans inv.res_bound (hp_range_filter_succ_ge s)
              refine partStepExt_keep_inv_none (Nat.le_of_lt hs) inv hd none hnone_res fun hu => ?_
              refine ⟨fun hdx _ => ?_, fun hdx c' hc' => ?_⟩
              · exfalso
                have hw := hp_chainCNF_noDepX_isWClause isWExtVar hv s hu hdx
                obtain ⟨c', hc', _⟩ := hp_sigmaRestrictExt_w_clause (by omega) i hw
                  (by rw [hnd]; exact hs_v.2)
                have hc_s : (nodes[s]'hu).clause = c := by rw [hnd]; rfl
                rw [hc_s] at hc'; rw [hc'] at hcr; cases hcr
              · have hc_s : (nodes[s]'hu).clause = c := by rw [hnd]; rfl
                rw [hc_s, hcr] at hc'; cases hc'
          | some c' =>
              have hax_spec := sigmaRestrictExt_axiom_spec spec hk hm hn hnq hasTail i hs_v.1 hcr
              have hnt' := hp_clauseRestrict_nonTaut hcr
              let pNodes' := st.pNodes ++ [.axiomNode c']
              let idx := st.pNodes.length
              have hidx_lt : idx < pNodes'.length := by dsimp [pNodes', idx]; simp
              have hv' : exactDAGNodesValid
                  (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) pNodes' :=
                hp_exactDAGNodesValid_push_axiom inv.valid hax_spec.1 hnt'
              have hres' : pNodes'.countP exactDAGNodeIsResolve ≤
                  ((List.range (s + 1)).filter fun u =>
                    inPartExt k m n extra hasTail (by omega) nodes i u &&
                    match nodes[u]? with
                    | some nd => exactDAGNodeIsResolve nd | none => false).length := by
                dsimp only [pNodes']
                rw [List.countP_append, List.countP_singleton]
                exact Nat.le_trans inv.res_bound (hp_range_filter_succ_ge s)
              have hdep_idx : exactNodeDependsX isWExtVar pNodes' idx =
                  !(isWClauseBool isWExtVar c') :=
                hp_depX_push_axiom isWExtVar st.pNodes c'
              have hget_idx : pNodes'[idx]'hidx_lt = .axiomNode c' := by
                dsimp only [pNodes', idx]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
              dsimp only; dsimp only [pNodes'] at hget_idx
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
                  subst hje; rw [hget_idx]
                  exact ⟨s, Nat.lt_succ_self s, hs, c', by rw [hnd]; exact hcr, fun lt h => h⟩
              · dsimp only
                refine ⟨fun j hj hdxj => ?_, fun u hus hu => ?_⟩
                · by_cases hjlt : j < st.pNodes.length
                  · rw [exactNodeDependsX_push isWExtVar st.pNodes (.axiomNode c') hjlt] at hdxj
                    have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                    rw [hge]; exact hd_inv.1 j hjlt hdxj
                  · have hje : j = idx := by
                      try dsimp only [pNodes'] at hj
                      rw [List.length_append, List.length_singleton] at hj
                      dsimp only [idx]; omega
                    subst hje; rw [hdep_idx, Bool.not_eq_true'] at hdxj
                    rw [hget_idx]; exact hdxj
                · by_cases hus_lt : u < s
                  · rw [List.getElem?_append_left (by rw [inv.map_len]; exact hus_lt)]
                    have hprev := hd_inv.2 u hus_lt hu
                    refine ⟨fun hdx hu_cond => ?_, fun hdx c0 hc0 => ?_⟩
                    · obtain ⟨j, hjlt, hmap, hdxj, heqv⟩ := hprev.1 hdx hu_cond
                      have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                      have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                      refine ⟨j, hj', hmap, ?_, ?_⟩
                      · rw [exactNodeDependsX_push isWExtVar st.pNodes (.axiomNode c') hjlt]
                        exact hdxj
                      · intro c1 hc1; rw [hge]; exact heqv c1 hc1
                    · obtain ⟨j, hjlt, hmap, hdxj, hsub⟩ := hprev.2 hdx c0 hc0
                      have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                      have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                      refine ⟨j, hj', hmap, ?_, ?_⟩
                      · rw [exactNodeDependsX_push isWExtVar st.pNodes (.axiomNode c') hjlt]
                        exact hdxj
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
                    · have hw : isWClauseBool isWExtVar c = true := by
                        have := hp_chainCNF_noDepX_isWClause isWExtVar hv u hu hdx
                        rw [hnd] at this; exact this
                      obtain ⟨c'', hc'', hw'', _⟩ :=
                        hp_sigmaRestrictExt_w_clause (by omega) i hw hs_v.2
                      have hc''_eq : c'' = c' := Option.some.inj (hc''.symm.trans hcr)
                      subst hc''_eq
                      refine ⟨idx, hidx_lt, rfl, ?_, fun c1 hc1 => ?_⟩
                      · rw [hdep_idx, hw'']; rfl
                      · have hc1' : c1 = c'' :=
                          Option.some.inj (by rw [hnd] at hc1; exact hc1.symm.trans hcr)
                        subst hc1'; rw [hget_idx]; exact fun lt => Iff.rfl
                    · have hnw : isWClauseBool isWExtVar c = false := by
                        have hq : nodes[u]? = some (.axiomNode c) := by rw [hget_s, hnd]
                        rw [exactNodeDependsX_axiom isWExtVar nodes hq, Bool.not_eq_true'] at hdx
                        exact hdx
                      have hnw' := hax_spec.2 hnw
                      refine ⟨idx, hidx_lt, rfl, ?_, ?_⟩
                      · rw [hdep_idx, hnw']; rfl
                      · have hc0_eq : c0 = c' :=
                          Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq; rw [hget_idx]; exact fun lt h => h
      | resolveNode iL iR piv cl =>
          rw [hget_s, hnd]; dsimp only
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
          by_cases hdx : exactNodeDependsX isWExtVar nodes s = false
          · simp only [hdx, ↓reduceIte]
            have hdx_LR : exactNodeDependsX isWExtVar nodes iL = false ∧
                exactNodeDependsX isWExtVar nodes iR = false := by
              rw [exactNodeDependsX_resolve isWExtVar nodes hq_s hLs hRs, Bool.or_eq_false_iff] at hdx
              exact hdx
            have hw_L : isWClauseBool isWExtVar nL.clause = true := by
              have := hp_chainCNF_noDepX_isWClause isWExtVar hv iL hiL_lt hdx_LR.1
              rw [hnL_eq] at this; exact this
            have hw_R : isWClauseBool isWExtVar nR.clause = true := by
              have := hp_chainCNF_noDepX_isWClause isWExtVar hv iR hiR_lt hdx_LR.2
              rw [hnR_eq] at this; exact this
            have hpiv_w : isWExtVar piv = true := (List.all_eq_true.mp hw_L) ⟨piv, true⟩ hres.1
            obtain ⟨piv', hpiv_inl, _⟩ := hp_sigmaRestrictExt_of_isWVar (by omega) i hpiv_w
            by_cases hip : inPartExt k m n extra hasTail (by omega) nodes i s = true
            · simp only [hip, ↓reduceIte]
              have hparent_mapped : ∀ (v : Nat) (hvs : v < s) (hv_lt : v < nodes.length)
                  (hdxv : exactNodeDependsX isWExtVar nodes v = false)
                  (huse : nodes[s]'hs = .resolveNode iL iR piv cl → v = iL ∨ v = iR),
                  ∃ idx, ∃ hidx : idx < st.pNodes.length,
                    st.mapNode[v]? = some (some idx) ∧
                    exactNodeDependsX isWExtVar st.pNodes idx = false ∧
                    ∀ c', clauseRestrictBool σ (nodes[v]'hv_lt).clause = some c' →
                      ClauseEquiv (st.pNodes[idx]'hidx).clause c' := by
                intro v hvs hv_lt hdxv huse
                have hcond : inPartExt k m n extra hasTail (by omega) nodes i v = true ∨
                    ∃ c, nodes[v]? = some (.axiomNode c) := by
                  cases hnv : nodes[v]'hv_lt with
                  | axiomNode cv => exact Or.inr ⟨cv, by rw [List.getElem?_eq_getElem hv_lt, hnv]⟩
                  | resolveNode vL vR vp vc =>
                      left
                      have hwv : isWClauseBool isWExtVar (nodes[v]'hv_lt).clause = true :=
                        hp_chainCNF_noDepX_isWClause isWExtVar hv v hv_lt hdxv
                      have hout := hwout v hv_lt hwv ⟨vL, vR, vp, vc, hnv⟩
                      have hsucc := hp_uniqueSucc_of_outdegree_le_one hv hs hout (by
                        rw [hnd]; rcases huse hnd with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
                      rw [inPartExt, List.getElem?_eq_getElem hv_lt, hnv, hsucc.1]
                      simp [hdxv, hsucc.2.1, hsucc.2.2]; exact hip
                exact (hd_inv.2 v hvs hv_lt).1 hdxv hcond
              obtain ⟨iL', hiL'_lt, hmapL, hdxL', heqvL⟩ :=
                hparent_mapped iL hLs hiL_lt hdx_LR.1 (fun _ => Or.inl rfl)
              obtain ⟨iR', hiR'_lt, hmapR, hdxR', heqvR⟩ :=
                hparent_mapped iR hRs hiR_lt hdx_LR.2 (fun _ => Or.inr rfl)
              obtain ⟨cL', hcL', _, _⟩ := hp_sigmaRestrictExt_w_clause (by omega) i hw_L hntL
              obtain ⟨cR', hcR', _, _⟩ := hp_sigmaRestrictExt_w_clause (by omega) i hw_R hntR
              have hnL_cl : (nodes[iL]'hiL_lt).clause = nL.clause := by rw [hnL_eq]
              have hnR_cl : (nodes[iR]'hiR_lt).clause = nR.clause := by rw [hnR_eq]
              have heL := heqvL cL' (by rw [hnL_cl]; exact hcL')
              have heR := heqvR cR' (by rw [hnR_cl]; exact hcR')
              have hpiv_cL : ⟨piv', true⟩ ∈ cL' := (mem_clauseRestrict_iff hcL' _).mpr
                ⟨⟨piv, true⟩, hres.1, by dsimp only [substLit, σ]; rw [hpiv_inl]⟩
              have hpiv_cR : ⟨piv', false⟩ ∈ cR' := (mem_clauseRestrict_iff hcR' _).mpr
                ⟨⟨piv, false⟩, hres.2.1, by dsimp only [substLit, σ]; rw [hpiv_inl]⟩
              have hpiv_pL : ⟨piv', true⟩ ∈ (st.pNodes[iL']'hiL'_lt).clause := (heL _).mpr hpiv_cL
              have hpiv_pR : ⟨piv', false⟩ ∈ (st.pNodes[iR']'hiR'_lt).clause := (heR _).mpr hpiv_cR
              have hjoinL : st.mapNode[iL]?.join = some iL' := by rw [hmapL]; rfl
              have hjoinR : st.mapNode[iR]?.join = some iR' := by rw [hmapR]; rfl
              have hgetL : st.pNodes[iL']? = some (st.pNodes[iL']'hiL'_lt) :=
                List.getElem?_eq_getElem hiL'_lt
              have hgetR : st.pNodes[iR']? = some (st.pNodes[iR']'hiR'_lt) :=
                List.getElem?_eq_getElem hiR'_lt
              rw [hjoinL, hjoinR, hpiv_inl]; dsimp only
              rw [hgetL, hgetR]; dsimp only
              let newC := exactResolve
                (st.pNodes[iL']'hiL'_lt).clause (st.pNodes[iR']'hiR'_lt).clause piv'
              let pNodes' := st.pNodes ++ [.resolveNode iL' iR' piv' newC]
              let idx := st.pNodes.length
              have hidx_lt : idx < pNodes'.length := by dsimp [pNodes', idx]; simp
              have hw_s : isWClauseBool isWExtVar (nodes[s]'hs).clause = true :=
                hp_chainCNF_noDepX_isWClause isWExtVar hv s hs hdx
              obtain ⟨c', hc', _, _⟩ :=
                hp_sigmaRestrictExt_w_clause (by omega) i hw_s (by rw [hnd]; exact hnt)
              have hc_cl : clauseRestrictBool σ cl = some c' := by rw [hnd] at hc'; exact hc'
              have hcr_res := (clauseRestrict_resolve σ hres hntL hntR hc_cl).2.2 cL' cR' hcL' hcR'
              obtain ⟨p'', hp'', _, _, hsub_ex⟩ := hcr_res
              have hp_eq : p'' = piv' := Sum.inl.inj (hp''.symm.trans hpiv_inl)
              subst p''
              have hsub_new : ClauseSubset newC c' := fun lt hlt => by
                dsimp only [newC] at hlt; rw [mem_exactResolve] at hlt
                apply hsub_ex; rw [mem_exactResolve]
                rcases hlt with ⟨hl, hne⟩ | ⟨hr, hne⟩
                · exact Or.inl ⟨(heL lt).mp hl, hne⟩
                · exact Or.inr ⟨(heR lt).mp hr, hne⟩
              have hrev_new : ∀ lt ∈ c',
                  (lt ∈ cL' ∧ lt ≠ ⟨piv', true⟩) ∨ (lt ∈ cR' ∧ lt ≠ ⟨piv', false⟩) := fun lt hlt => by
                obtain ⟨m0, hm0, hms0⟩ := (mem_clauseRestrict_iff hc_cl lt).mp hlt
                have hp_inj := (sigmaRestrictExt_isWVar_eq (by omega) i hpiv_inl).2
                rcases (hres.2.2 m0).mp hm0 with ⟨hmL, hne⟩ | ⟨hmR, hne⟩
                · refine Or.inl ⟨(mem_clauseRestrict_iff hcL' lt).mpr ⟨m0, hmL, hms0⟩, fun heq => hne ?_⟩
                  rw [heq] at hms0; dsimp only [substLit] at hms0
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
                  rw [heq] at hms0; dsimp only [substLit] at hms0
                  cases hv0 : σ m0.var with
                  | inr _ => rw [hv0] at hms0; cases hms0
                  | inl w0 =>
                      rw [hv0] at hms0
                      have h_inj := Sum.inl.inj hms0
                      have hw0 : w0 = piv' := congrArg Lit.var h_inj
                      have hv_m0 : m0.var = piv := hp_inj m0.var (by rw [← hw0]; exact hv0)
                      have hs_m0 : m0.sign = false := congrArg Lit.sign h_inj
                      rcases m0 with ⟨mv, ms⟩; dsimp at hv_m0 hs_m0; subst hv_m0 hs_m0; rfl
              have heqv_new : ClauseEquiv newC c' := hp_clauseEquiv_resolve heL heR hsub_new hrev_new
              have hnt_new : IsNonTaut newC :=
                hp_clauseSubset_isNonTaut hsub_new (hp_clauseRestrict_nonTaut hc_cl)
              have hv' : exactDAGNodesValid
                  (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) pNodes' :=
                hp_exactDAGNodesValid_push_resolve inv.valid hiL'_lt hiR'_lt hgetL hgetR
                  (exactResolve_spec hpiv_pL hpiv_pR) hnt_new
              have hres' : pNodes'.countP exactDAGNodeIsResolve ≤
                  ((List.range (s + 1)).filter fun u =>
                    inPartExt k m n extra hasTail (by omega) nodes i u &&
                    match nodes[u]? with
                    | some nd => exactDAGNodeIsResolve nd | none => false).length := by
                dsimp only [pNodes']; rw [List.countP_append, List.countP_singleton]
                have hps : (inPartExt k m n extra hasTail (by omega) nodes i s &&
                    match nodes[s]? with
                    | some nd => exactDAGNodeIsResolve nd | none => false) = true := by
                  rw [hget_s, hnd]; simp [hip, exactDAGNodeIsResolve]
                rw [hp_range_filter_succ_eq_add_one s hps]
                exact Nat.add_le_add_right inv.res_bound 1
              have hdx_idx : exactNodeDependsX isWExtVar pNodes' idx = false := by
                rw [hp_depX_push_resolve isWExtVar st.pNodes piv' newC hiL'_lt hiR'_lt,
                  hdxL', hdxR']; rfl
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
                  subst hje; rw [hget_idx]
                  exact ⟨s, Nat.lt_succ_self s, hs, c', by rw [hnd]; exact hc_cl, hsub_new⟩
              · dsimp only
                refine ⟨fun j hj hdxj => ?_, fun u hus hu => ?_⟩
                · by_cases hjlt : j < st.pNodes.length
                  · rw [exactNodeDependsX_push isWExtVar st.pNodes _ hjlt] at hdxj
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
                      · rw [exactNodeDependsX_push isWExtVar st.pNodes _ hjlt]; exact hdxj
                      · rw [hge]; exact heqv c1 hc1
                    · obtain ⟨j, hjlt, hmap, hdxj, hsub⟩ := hprev.2 hdxu c0 hc0
                      have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                      have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt := List.getElem_append_left hjlt
                      refine ⟨j, hj', hmap, ?_, ?_⟩
                      · rw [exactNodeDependsX_push isWExtVar st.pNodes _ hjlt]; exact hdxj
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
                    have hc1' : c1 = c' :=
                      Option.some.inj (by rw [hnd] at hc1; exact hc1.symm.trans hc_cl)
                    subst hc1'; rw [hget_idx]; exact heqv_new
            · have hip_f : inPartExt k m n extra hasTail (by omega) nodes i s = false :=
                Bool.eq_false_iff.mpr hip
              simp only [hip_f, Bool.false_eq_true, ↓reduceIte]
              have hres_ge : ((List.range (s + 1)).filter fun u =>
                  inPartExt k m n extra hasTail (by omega) nodes i u &&
                  match nodes[u]? with
                  | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                  st.pNodes.countP exactDAGNodeIsResolve :=
                Nat.le_trans inv.res_bound (hp_range_filter_succ_ge s)
              refine partStepExt_keep_inv_none (Nat.le_of_lt hs) inv hd none hres_ge fun hu => ?_
              refine ⟨fun _ hor => ?_, fun hdx_t => absurd hdx (by rw [hdx_t]; decide)⟩
              exfalso
              rcases hor with hip_t | ⟨c0, hax⟩
              · rw [hip_t] at hip_f; cases hip_f
              · rw [hget_s, hnd] at hax; cases hax
          · have hdx_t : exactNodeDependsX isWExtVar nodes s = true :=
              Bool.eq_true_of_not_eq_false hdx
            simp only [hdx_t, Bool.true_eq_false, ↓reduceIte]
            cases hcr : clauseRestrictBool
                (sigmaRestrictExt k m n extra hasTail (by omega) i) cl with
            | none =>
                have hres_ge : ((List.range (s + 1)).filter fun u =>
                    inPartExt k m n extra hasTail (by omega) nodes i u &&
                    match nodes[u]? with
                    | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                    st.pNodes.countP exactDAGNodeIsResolve :=
                  Nat.le_trans inv.res_bound (hp_range_filter_succ_ge s)
                refine partStepExt_keep_inv_none (Nat.le_of_lt hs) inv hd none hres_ge fun hu => ?_
                refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                have hc_s : (nodes[s]'hu).clause = cl := by rw [hnd]; rfl
                rw [hc_s, hcr] at hc0; cases hc0
            | some c' =>
                dsimp only
                have hres_ge : ((List.range (s + 1)).filter fun u =>
                    inPartExt k m n extra hasTail (by omega) nodes i u &&
                    match nodes[u]? with
                    | some nd => exactDAGNodeIsResolve nd | none => false).length ≥
                    st.pNodes.countP exactDAGNodeIsResolve :=
                  Nat.le_trans inv.res_bound (hp_range_filter_succ_ge s)
                cases hpv : sigmaRestrictExt k m n extra hasTail (by omega) i piv with
                | inr b =>
                    have hp_nw : isWExtVar piv = false :=
                      hp_isWVar_false_of_sigmaRestrictExt_inr (by omega) i hpv
                    have hdx_both : exactNodeDependsX isWExtVar nodes iL = true ∧
                        exactNodeDependsX isWExtVar nodes iR = true := by
                      constructor <;> by_contra hno <;>
                      · have hbf := Bool.eq_false_iff.mpr hno
                        have hw := hp_chainCNF_noDepX_isWClause isWExtVar hv _ (by assumption) hbf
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
                        obtain ⟨cR', hcR', hsubR⟩ :=
                          (clauseRestrict_resolve σ hres hntL hntR hcr).1 hL_none
                        obtain ⟨iR', hiR'_lt, hmapR, hdxR', hsubR'⟩ :=
                          (hd_inv.2 iR hRs hiR_lt).2 hdx_both.2 cR' (by rw [hnR_eq]; exact hcR')
                        have hjoinR : st.mapNode[iR]?.join = some iR' := by rw [hmapR]; rfl
                        rw [hjoinR]
                        refine partStepExt_keep_inv_none (Nat.le_of_lt hs) inv hd (some iR')
                          hres_ge fun hu => ?_
                        refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                        have hc0_eq : c0 = c' :=
                          Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq
                        exact ⟨iR', hiR'_lt, rfl, hdxR', fun lt hlt => hsubR lt (hsubR' lt hlt)⟩
                    | false =>
                        have hR_none : clauseRestrictBool σ nR.clause = none :=
                          clauseRestrict_none_iff.mpr (Or.inl ⟨⟨piv, false⟩, hres.2.1, by
                            dsimp only [substLit, σ]; rw [hpv]; rfl⟩)
                        obtain ⟨cL', hcL', hsubL⟩ :=
                          (clauseRestrict_resolve σ hres hntL hntR hcr).2.1 hR_none
                        obtain ⟨iL', hiL'_lt, hmapL, hdxL', hsubL'⟩ :=
                          (hd_inv.2 iL hLs hiL_lt).2 hdx_both.1 cL' (by rw [hnL_eq]; exact hcL')
                        have hjoinL : st.mapNode[iL]?.join = some iL' := by rw [hmapL]; rfl
                        rw [hjoinL]
                        refine partStepExt_keep_inv_none (Nat.le_of_lt hs) inv hd (some iL')
                          hres_ge fun hu => ?_
                        refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                        have hc0_eq : c0 = c' :=
                          Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq
                        exact ⟨iL', hiL'_lt, rfl, hdxL', fun lt hlt => hsubL lt (hsubL' lt hlt)⟩
                | inl piv' =>
                    obtain ⟨⟨cL', hcL'⟩, ⟨cR', hcR'⟩⟩ :=
                      hp_clauseRestrictExt_no_cancel_inj (by omega) i hres hntL hntR hpv hcr
                    have hip : inPartExt k m n extra hasTail (by omega) nodes i s = true := by
                      by_contra hno
                      have hbf := Bool.eq_false_iff.mpr hno
                      rw [inPartExt, hget_s, hnd] at hbf
                      simp only [hdx_t, ↓reduceIte] at hbf
                      have hwp : isWExtVar piv = true := by
                        cases hw : isWExtVar piv with
                        | true => rfl
                        | false => rw [hw] at hbf; simp [hpv] at hbf
                      rw [hwp] at hbf
                      have hwc' := lemma_5_7_ext_rClauseVars hasTail (by omega) i hcr hbf
                      have hw_piv' : isWExtVar piv' = true := by
                        rw [← (sigmaRestrictExt_isWVar_eq (by omega) i hpv).1]; exact hwp
                      have hparents_dx : exactNodeDependsX isWExtVar nodes iL = true ∨
                          exactNodeDependsX isWExtVar nodes iR = true := by
                        rw [exactNodeDependsX_resolve isWExtVar nodes hq_s hLs hRs,
                          Bool.or_eq_true] at hdx_t
                        exact hdx_t
                      have hwc_sub : ∀ {cP : Clause (extNumVars k m n hasTail extra)}
                          {pivL : Lit (extNumVars k m n hasTail extra)},
                          (∀ lt ∈ cP, lt ≠ pivL → lt ∈ cl) →
                          (∃ pivL', substLit σ pivL = .inl pivL' ∧ isWExtVar pivL'.var = true) →
                          ∀ {cP' : Clause (extNumVars k 1 n false extra)},
                            clauseRestrictBool σ cP = some cP' →
                            isWClauseBool isWExtVar cP' = true := by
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
                        rw [hp_clauseSubset_isWClause isWExtVar hsubL' hwcL'] at hbad; cases hbad
                      · have hwcR' := hwc_sub (fun lt h2 hne => (hres.2.2 lt).mpr (Or.inr ⟨h2, hne⟩))
                          ⟨⟨piv', false⟩, by dsimp [substLit, σ]; rw [hpv], hw_piv'⟩ hcR'
                        obtain ⟨iR', hiR'_lt, _, hdxR', hsubR'⟩ :=
                          (hd_inv.2 iR hRs hiR_lt).2 hdxR cR' (by rw [hnR_eq]; exact hcR')
                        have hbad := hd_inv.1 iR' hiR'_lt hdxR'
                        rw [hp_clauseSubset_isWClause isWExtVar hsubR' hwcR'] at hbad; cases hbad
                    simp only [hip, ↓reduceIte]
                    have hparent_info : ∀ (v : Nat) (hvs : v < s) (hv_lt : v < nodes.length)
                        {cV' : Clause (extNumVars k 1 n false extra)}
                        (hcV' : clauseRestrictBool σ (nodes[v]'hv_lt).clause = some cV')
                        (huse : nodes[s]'hs = .resolveNode iL iR piv cl → v = iL ∨ v = iR),
                        ∃ idx, ∃ hidx : idx < st.pNodes.length,
                          st.mapNode[v]? = some (some idx) ∧
                          exactNodeDependsX isWExtVar st.pNodes idx =
                            exactNodeDependsX isWExtVar nodes v ∧
                          ClauseSubset (st.pNodes[idx]'hidx).clause cV' ∧
                          (exactNodeDependsX isWExtVar nodes v = false →
                            ClauseEquiv (st.pNodes[idx]'hidx).clause cV') := by
                      intro v hvs hv_lt cV' hcV' huse
                      cases hdxv : exactNodeDependsX isWExtVar nodes v with
                      | true =>
                          obtain ⟨idx, hidx, hm, hdx_i, hsub⟩ := (hd_inv.2 v hvs hv_lt).2 hdxv cV' hcV'
                          exact ⟨idx, hidx, hm, hdx_i, hsub, fun h => by cases h⟩
                      | false =>
                          have hcond : inPartExt k m n extra hasTail (by omega) nodes i v = true ∨
                              ∃ c, nodes[v]? = some (.axiomNode c) := by
                            cases hnv : nodes[v]'hv_lt with
                            | axiomNode cv =>
                                exact Or.inr ⟨cv, by rw [List.getElem?_eq_getElem hv_lt, hnv]⟩
                            | resolveNode vL vR vp vc =>
                                left
                                have hwv : isWClauseBool isWExtVar (nodes[v]'hv_lt).clause = true :=
                                  hp_chainCNF_noDepX_isWClause isWExtVar hv v hv_lt hdxv
                                have hout := hwout v hv_lt hwv ⟨vL, vR, vp, vc, hnv⟩
                                have hsucc := hp_uniqueSucc_of_outdegree_le_one hv hs hout (by
                                  rw [hnd]
                                  rcases huse hnd with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
                                rw [inPartExt, List.getElem?_eq_getElem hv_lt, hnv, hsucc.1]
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
                    have hgetL : st.pNodes[iL']? = some (st.pNodes[iL']'hiL'_lt) :=
                      List.getElem?_eq_getElem hiL'_lt
                    have hgetR : st.pNodes[iR']? = some (st.pNodes[iR']'hiR'_lt) :=
                      List.getElem?_eq_getElem hiR'_lt
                    rw [hjoinL, hjoinR]; dsimp only
                    rw [hgetL, hgetR]; dsimp only
                    obtain ⟨p'', hp'', hpL_in, hpR_in, hsub_ex⟩ :=
                      (clauseRestrict_resolve σ hres hntL hntR hcr).2.2 cL' cR' hcL' hcR'
                    have hp_eq : p'' = piv' := Sum.inl.inj (hp''.symm.trans hpv)
                    subst p''
                    by_cases hmemL : memBool ⟨piv', true⟩ (st.pNodes[iL']'hiL'_lt).clause = true
                    · have hmLb : (!memBool ⟨piv', true⟩ (st.pNodes[iL']'hiL'_lt).clause) = false := by
                        rw [hmemL]; rfl
                      simp only [hmLb, Bool.false_eq_true, ↓reduceIte]
                      by_cases hmemR : memBool ⟨piv', false⟩ (st.pNodes[iR']'hiR'_lt).clause = true
                      · have hmRb :
                            (!memBool ⟨piv', false⟩ (st.pNodes[iR']'hiR'_lt).clause) = false := by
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
                        have hidx_lt : idx < pNodes'.length := by dsimp [pNodes', idx]; simp
                        have hsub_new : ClauseSubset newC c' := fun lt hlt => by
                          dsimp only [newC] at hlt; rw [mem_exactResolve] at hlt
                          apply hsub_ex; rw [mem_exactResolve]
                          rcases hlt with ⟨hl, hne⟩ | ⟨hr, hne⟩
                          · exact Or.inl ⟨hsubL' lt hl, hne⟩
                          · exact Or.inr ⟨hsubR' lt hr, hne⟩
                        have hnt_new : IsNonTaut newC :=
                          hp_clauseSubset_isNonTaut hsub_new (hp_clauseRestrict_nonTaut hcr)
                        have hv' : exactDAGNodesValid
                            (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false)
                            pNodes' :=
                          hp_exactDAGNodesValid_push_resolve inv.valid hiL'_lt hiR'_lt hgetL hgetR
                            (exactResolve_spec hpL_mem hpR_mem) hnt_new
                        have hres' : pNodes'.countP exactDAGNodeIsResolve ≤
                            ((List.range (s + 1)).filter fun u =>
                              inPartExt k m n extra hasTail (by omega) nodes i u &&
                              match nodes[u]? with
                              | some nd => exactDAGNodeIsResolve nd | none => false).length := by
                          dsimp only [pNodes']; rw [List.countP_append, List.countP_singleton]
                          have hps : (inPartExt k m n extra hasTail (by omega) nodes i s &&
                              match nodes[s]? with
                              | some nd => exactDAGNodeIsResolve nd | none => false) = true := by
                            rw [hget_s, hnd]; simp [hip, exactDAGNodeIsResolve]
                          rw [hp_range_filter_succ_eq_add_one s hps]
                          exact Nat.add_le_add_right inv.res_bound 1
                        have hdx_idx : exactNodeDependsX isWExtVar pNodes' idx = true := by
                          rw [hp_depX_push_resolve isWExtVar st.pNodes piv' newC hiL'_lt hiR'_lt,
                            hdxL'_eq, hdxR'_eq,
                            ← exactNodeDependsX_resolve isWExtVar nodes hq_s hLs hRs]
                          exact hdx_t
                        have hget_idx : pNodes'[idx]'hidx_lt = .resolveNode iL' iR' piv' newC := by
                          dsimp only [pNodes', idx]
                          rw [List.getElem_append_right (Nat.le_refl _)]; simp
                        refine ⟨by simp [inv.map_len], hv', hres', ?_, ?_⟩
                        · intro j hj
                          by_cases hjlt : j < st.pNodes.length
                          · obtain ⟨u, hus, hu, c0, hc0, hsub0⟩ := inv.node_src j hjlt
                            have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt :=
                              List.getElem_append_left hjlt
                            rw [hge]; exact ⟨u, Nat.lt_succ_of_lt hus, hu, c0, hc0, hsub0⟩
                          · have hje : j = idx := by
                              try dsimp only [pNodes'] at hj
                              rw [List.length_append, List.length_singleton] at hj
                              dsimp only [idx]; omega
                            subst hje; rw [hget_idx]
                            exact ⟨s, Nat.lt_succ_self s, hs, c', by rw [hnd]; exact hcr, hsub_new⟩
                        · dsimp only
                          by_cases hwn : isWClauseBool isWExtVar newC = true
                          · have hdn : (if exactNodeDependsX isWExtVar pNodes' idx &&
                                isWClauseBool isWExtVar newC then some idx else none) = some idx := by
                              rw [hdx_idx, hwn]; rfl
                            rw [hdn]; refine ⟨hidx_lt, ?_, hdx_idx⟩; rw [hget_idx]; exact hwn
                          · have hwf : isWClauseBool isWExtVar newC = false :=
                              Bool.eq_false_iff.mpr hwn
                            have hdn : (if exactNodeDependsX isWExtVar pNodes' idx &&
                                isWClauseBool isWExtVar newC then some idx else none) = none := by
                              rw [hdx_idx, hwf]; rfl
                            rw [hdn]
                            refine ⟨fun j hj hdxj => ?_, fun u hus hu => ?_⟩
                            · by_cases hjlt : j < st.pNodes.length
                              · rw [exactNodeDependsX_push isWExtVar st.pNodes _ hjlt] at hdxj
                                have hge : pNodes'[j]'hj = st.pNodes[j]'hjlt :=
                                  List.getElem_append_left hjlt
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
                                  have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt :=
                                    List.getElem_append_left hjlt
                                  refine ⟨j, hj', hmap, ?_, fun c1 hc1 => ?_⟩
                                  · rw [exactNodeDependsX_push isWExtVar st.pNodes _ hjlt]; exact hdxj
                                  · rw [hge]; exact heqv c1 hc1
                                · obtain ⟨j, hjlt, hmap, hdxj, hsub⟩ := hprev.2 hdxu c0 hc0
                                  have hj' : j < pNodes'.length := Nat.lt_trans hjlt (by omega)
                                  have hge : pNodes'[j]'hj' = st.pNodes[j]'hjlt :=
                                    List.getElem_append_left hjlt
                                  refine ⟨j, hj', hmap, ?_, ?_⟩
                                  · rw [exactNodeDependsX_push isWExtVar st.pNodes _ hjlt]; exact hdxj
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
                                refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide),
                                  fun _ c0 hc0 => ?_⟩
                                have hc0_eq : c0 = c' :=
                                  Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                                subst hc0_eq
                                refine ⟨idx, hidx_lt, rfl, hdx_idx, ?_⟩
                                rw [hget_idx]; exact hsub_new
                      · have hmRb : (!memBool ⟨piv', false⟩ (st.pNodes[iR']'hiR'_lt).clause) =
                            true := by
                          have hrf := Bool.eq_false_iff.mpr hmemR; rw [hrf]; rfl
                        simp only [hmRb, ↓reduceIte]
                        have hdx_R : exactNodeDependsX isWExtVar nodes iR = true := by
                          by_contra hno
                          have hbf := Bool.eq_false_iff.mpr hno
                          have hmem' := ((heqvR_fn hbf) ⟨piv', false⟩).mpr hpR_in
                          exact hmemR ((dagMemBool_eq_true _ _).mpr hmem')
                        have hsubR_c' : ClauseSubset (st.pNodes[iR']'hiR'_lt).clause c' :=
                          fun lt hlt => by
                          have hmem_cR := hsubR' lt hlt
                          have hne : lt ≠ ⟨piv', false⟩ := fun heq => by
                            rw [heq] at hlt; exact hmemR ((dagMemBool_eq_true _ _).mpr hlt)
                          exact hsub_ex lt (mem_exactResolve.mpr (Or.inr ⟨hmem_cR, hne⟩))
                        refine partStepExt_keep_inv_none (Nat.le_of_lt hs) inv hd (some iR')
                          hres_ge fun hu => ?_
                        refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                        have hc0_eq : c0 = c' :=
                          Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                        subst hc0_eq
                        exact ⟨iR', hiR'_lt, rfl, by rw [hdxR'_eq, hdx_R], hsubR_c'⟩
                    · have hmLb : (!memBool ⟨piv', true⟩ (st.pNodes[iL']'hiL'_lt).clause) =
                          true := by
                        have hlf := Bool.eq_false_iff.mpr hmemL; rw [hlf]; rfl
                      simp only [hmLb, ↓reduceIte]
                      have hdx_L : exactNodeDependsX isWExtVar nodes iL = true := by
                        by_contra hno
                        have hbf := Bool.eq_false_iff.mpr hno
                        have hmem' := ((heqvL_fn hbf) ⟨piv', true⟩).mpr hpL_in
                        exact hmemL ((dagMemBool_eq_true _ _).mpr hmem')
                      have hsubL_c' : ClauseSubset (st.pNodes[iL']'hiL'_lt).clause c' :=
                        fun lt hlt => by
                        have hmem_cL := hsubL' lt hlt
                        have hne : lt ≠ ⟨piv', true⟩ := fun heq => by
                          rw [heq] at hlt; exact hmemL ((dagMemBool_eq_true _ _).mpr hlt)
                        exact hsub_ex lt (mem_exactResolve.mpr (Or.inl ⟨hmem_cL, hne⟩))
                      refine partStepExt_keep_inv_none (Nat.le_of_lt hs) inv hd (some iL')
                        hres_ge fun hu => ?_
                      refine ⟨fun hdx_f => absurd hdx_t (by rw [hdx_f]; decide), fun _ c0 hc0 => ?_⟩
                      have hc0_eq : c0 = c' :=
                        Option.some.inj (by rw [hnd] at hc0; exact hc0.symm.trans hcr)
                      subst hc0_eq
                      exact ⟨iL', hiL'_lt, rfl, by rw [hdxL'_eq, hdx_L], hsubL_c'⟩

/-- **`[VLFK23, Lemma 5.9]` for `ExtChainCNF`:** Each part `psi_i` (`i : Fin m`) yields a valid
pruned resolution derivation `eta_i` from `ExtChainCNF spec k 1 n false` whose root is extended
`W`-supported, depends on an `X`-axiom, has resolution count bounded by the `inPartExt i`
resolution nodes of `nodes`, and inherits `wBlockCountExt ≤ mu` from `nodes`. -/
theorem lemma_5_9_ext_partETA {extra extraMinQ k m n mu : Nat}
    (spec : ExtSpec extra extraMinQ) {hasTail : Bool} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 2 ≤ n) (hnq : extraMinQ ≤ n) (i : Fin m)
    {nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))}
    (hv : exactDAGNodesValid (ExtChainCNF spec k m n (by omega) hm (by omega) hnq hasTail) nodes)
    (hne : nodes ≠ [])
    (hlastW : isWClauseBool isWExtVar (nodes.getLast hne).clause = true)
    (hlastDepX : exactNodeDependsX isWExtVar nodes (nodes.length - 1) = true)
    (hwout : ∀ u, (hu : u < nodes.length) →
      isWClauseBool isWExtVar (nodes[u]'hu).clause = true →
      (∃ iL iR v c, nodes[u] = .resolveNode iL iR v c) → exactDAGOutdegree nodes u ≤ 1)
    (hmu : ∀ u, (hu : u < nodes.length) →
      wBlockCountExt k m n extra hasTail (by omega) (nodes[u]'hu).clause ≤ mu) :
    ∃ etaNodes : List (ExactDAGNode (extNumVars k 1 n false extra)),
      exactDAGNodesValid
        (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) etaNodes ∧
      ∃ hne_e : etaNodes ≠ [],
        isWClauseBool isWExtVar (etaNodes.getLast hne_e).clause = true ∧
        exactNodeDependsX isWExtVar etaNodes (etaNodes.length - 1) = true ∧
        (∀ u < etaNodes.length, ExactDAGAncestor etaNodes u (etaNodes.length - 1)) ∧
        etaNodes.countP exactDAGNodeIsResolve ≤
          ((List.range nodes.length).filter fun u =>
            inPartExt k m n extra hasTail (by omega) nodes i u &&
            match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length ∧
        wBlockCountExt k 1 n extra false (by omega) (etaNodes.getLast hne_e).clause ≤ mu := by
  have hinv : ∀ s, s ≤ nodes.length →
      PartInvExt spec hk hm hn hnq i nodes s
        (partRunExt k m n extra hasTail (by omega) i nodes s) := by
    intro s
    induction s with
    | zero =>
        intro _
        dsimp only [partRunExt]
        exact {
          map_len := rfl
          valid := fun j hj => by cases hj
          res_bound := Nat.zero_le _
          node_src := fun idx hidx => by cases hidx
          done_spec := ⟨fun idx hidx => (by cases hidx), fun u hu => (by cases hu)⟩
        }
    | succ s ih =>
        intro hs
        exact partStepExt_step_inv spec hk hm hn hnq i hv hwout s hs _ (ih (Nat.le_of_lt hs))
  let st := partRunExt k m n extra hasTail (by omega) i nodes nodes.length
  have inv := hinv nodes.length (Nat.le_refl _)
  have hdone_some : ∃ target, st.done = some target := by
    cases hd : st.done with
    | some target => exact ⟨target, rfl⟩
    | none =>
        exfalso
        have hd_inv := inv.done_spec; rw [hd] at hd_inv
        have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
        have hlast_lt : nodes.length - 1 < nodes.length := Nat.sub_lt hlen_pos Nat.one_pos
        have hlast_eq : (nodes[nodes.length - 1]'hlast_lt).clause = (nodes.getLast hne).clause := by
          rw [List.getLast_eq_getElem]
        have hlastW' : isWClauseBool isWExtVar (nodes[nodes.length - 1]'hlast_lt).clause = true := by
          rw [hlast_eq]; exact hlastW
        have hnt_last : IsNonTaut (nodes[nodes.length - 1]'hlast_lt).clause :=
          exactDAGNodesValid_isNonTaut hv hlast_lt
        obtain ⟨c', hc', hw_c', _⟩ := hp_sigmaRestrictExt_w_clause (by omega) i hlastW' hnt_last
        obtain ⟨idx, hidx, _, hdx_idx, hsub⟩ :=
          (hd_inv.2 (nodes.length - 1) hlast_lt hlast_lt).2 hlastDepX c' hc'
        have hbad := hd_inv.1 idx hidx hdx_idx
        rw [hp_clauseSubset_isWClause isWExtVar hsub hw_c'] at hbad; cases hbad
  obtain ⟨target, hdone⟩ := hdone_some
  have hd_spec := inv.done_spec; rw [hdone] at hd_spec
  obtain ⟨ht_lt, htW, htdx⟩ := hd_spec
  let eta := exactDAGPruneToAncestors st.pNodes target
  have hpr := prunePrefix_spec inv.valid isWExtVar target (target + 1) (Nat.succ_le_of_lt ht_lt)
  have ht_anc : exactNodeIsAncestor st.pNodes target target = true :=
    (exactNodeIsAncestor_iff inv.valid target target).mpr (.refl target ht_lt)
  have heta_len : eta.length = pruneRemap st.pNodes target target + 1 := by
    dsimp only [eta, exactDAGPruneToAncestors]
    rw [prunePrefix_length, pruneRemap_succ, ht_anc]; rfl
  have heta_ne : eta ≠ [] := fun h => by rw [h] at heta_len; cases heta_len
  have hlast_eta : eta.length - 1 = pruneRemap st.pNodes target target := by omega
  have heta_last_get : eta[eta.length - 1]? =
      some (pruneNode st.pNodes target (st.pNodes[target]'ht_lt)) := by
    rw [hlast_eta]; dsimp only [eta, exactDAGPruneToAncestors]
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
  have heta_W : isWClauseBool isWExtVar (eta.getLast heta_ne).clause = true := by
    rw [heta_last_eq, hcl_pr]; exact htW
  have heta_dx : exactNodeDependsX isWExtVar eta (eta.length - 1) = true := by
    rw [hlast_eta]
    exact hpr.2.2.2 target (Nat.lt_succ_self target) ht_anc ▸ htdx
  have heta_anc : ∀ u < eta.length, ExactDAGAncestor eta u (eta.length - 1) := by
    intro u hu
    obtain ⟨a, _, ha_anc, rfl⟩ := prunePrefix_mem_exists st.pNodes target (target + 1) u hu
    rw [hlast_eta]
    exact exactDAGPrune_ancestor_forward inv.valid target ht_lt
      ((exactNodeIsAncestor_iff inv.valid a target).mp ha_anc) ht_anc
  have heta_res : eta.countP exactDAGNodeIsResolve ≤
      ((List.range nodes.length).filter fun u =>
        inPartExt k m n extra hasTail (by omega) nodes i u &&
        match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length :=
    Nat.le_trans hpr.2.1 (Nat.le_trans (dagCountP_mono_list _ st.pNodes (target + 1)) inv.res_bound)
  obtain ⟨u0, _, hu0_lt, c0', hc0', hsub0⟩ := inv.node_src target ht_lt
  have heta_mu : wBlockCountExt k 1 n extra false (by omega) (eta.getLast heta_ne).clause ≤ mu := by
    rw [heta_last_eq, hcl_pr]
    exact Nat.le_trans (hp_wBlockCountExt_mono (by omega) hsub0)
      (Nat.le_trans (hp_wBlockCountExt_sigmaRestrictExt_le (by omega) i hc0') (hmu u0 hu0_lt))
  exact ⟨eta, hpr.1, heta_ne, heta_W, heta_dx, heta_anc, heta_res, heta_mu⟩

end PNP.MergeResolutionHierarchyPart
