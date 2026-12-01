/-
Copyright (c) 2026 P=NP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: P=NP Formalization Team
-/
import PNP.ViHierarchyConnectives

/-!
# Bounded-Quantifier, String-Quantifier, and Induction Witnessing for `V^{lvl+1}`

This module extends `PNP.ViHierarchyConnectives` with bounded numeric quantifier, string
quantifier, and `Σ^B_{lvl+1}` induction extractors to prove Cook–Nguyen witnessing for every
level `V^i` (`1 ≤ i`):

1. **Rank, `IsDeltaB`, and Capped Bounded-Loop Helpers (`LoopAndRankHelpers`):**
   - Structural elimination lemmas (`isStrictPiD_exStr_false`, `isStrictSigmaD_allStr_false`,
     `isDeltaB_exStr_inner`, `isDeltaB_allStr_inner`), `inBM_FP_SigmaP_loop_capped`, and
     `checkWitDVec` helpers.
2. **Quantifier & Induction Witness Extractors (`ViQuantifierAndIndExtractors`):**
   - `extract_bAllL`, `extract_bExR`, shared `revQuantLoop` + `extract_bAllR` / `extract_bExL`,
     shared string-witness slot substitution + `extract_exStrR` / `extract_exStrRename` /
     `extract_allStrL` / `extract_allStrRename`, `extract_exStrL` / `extract_allStrR` via
     `prefixFindStr`, and `extract_ind` via `inBM_FP_SigmaP_loop_capped` + `canonizeOutSlots`.
3. **Arbitrary-Level Witnessing Theorem (`vi_extract_lvl`, `vi_sigmaB_i_witnessing`):**
   - Structural recursion over `ViProof (lvl + 1)` and extraction of `InBM_FP_SigmaP (i - 1)`
     (`FP^{Σᵖ_{i-1}}`) witnessing transducers for `V^i` (`1 ≤ i`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

section LoopAndRankHelpers

/-- No existential string formula is strict `Π^B_{lvl+1}`. -/
theorem isStrictPiD_exStr_false (lvl Y : Nat) (t : NumTerm) (φ : SOFormula) :
    isStrictPiD lvl (.exStr Y t φ) = false := by
  by_cases h : IsPiB (lvl + 1) (.exStr Y t φ) = true
  · have hs : IsSigmaB (lvl + 1) (.exStr Y t φ) = true :=
      isSigmaB_mono (Nat.le_succ lvl) (.exStr Y t φ) (by simpa [isPiB_succ_exStr] using h)
    simp [isStrictPiD, h, hs]
  · simp [isStrictPiD, h]

/-- No universal string formula is strict `Σ^B_{lvl+1}`. -/
theorem isStrictSigmaD_allStr_false (lvl Y : Nat) (t : NumTerm) (φ : SOFormula) :
    isStrictSigmaD lvl (.allStr Y t φ) = false := by
  by_cases h : IsSigmaB (lvl + 1) (.allStr Y t φ) = true
  · have hp : IsPiB (lvl + 1) (.allStr Y t φ) = true :=
      isPiB_mono (Nat.le_succ lvl) (.allStr Y t φ) (by simpa [isSigmaB_succ_allStr] using h)
    simp [isStrictSigmaD, h, hp]
  · simp [isStrictSigmaD, h]

/-- If `.exStr Y t φ` belongs to `Δ^B_{lvl+1}`, then `1 ≤ lvl`, `IsSigmaB lvl (.exStr Y t φ)`,
and `IsDeltaB (lvl + 1) φ = true`. -/
theorem isDeltaB_exStr_inner {lvl Y : Nat} {t : NumTerm} {φ : SOFormula}
    (h : IsDeltaB (lvl + 1) (.exStr Y t φ) = true) :
    1 ≤ lvl ∧ IsSigmaB lvl (.exStr Y t φ) = true ∧ IsDeltaB (lvl + 1) φ = true := by
  simp only [IsDeltaB, isSigmaB_succ_exStr, isPiB_succ_exStr, Bool.and_eq_true] at h
  rcases h with ⟨hS, hP⟩
  cases lvl with
  | zero => simp [hasNoStrQuant] at hP
  | succ k =>
      have hSk : IsSigmaB (k + 1) φ = true := by simpa [isSigmaB_succ_exStr] using hP
      have hPk : IsPiB (k + 1 + 1) φ = true := isSigmaB_to_isPiB_succ hSk
      exact ⟨Nat.succ_pos k, by simpa [isSigmaB_succ_exStr] using hSk, by
        simp [IsDeltaB, hS, hPk]⟩

/-- If `.allStr Y t φ` belongs to `Δ^B_{lvl+1}`, then `1 ≤ lvl`, `IsPiB lvl (.allStr Y t φ)`,
and `IsDeltaB (lvl + 1) φ = true`. -/
theorem isDeltaB_allStr_inner {lvl Y : Nat} {t : NumTerm} {φ : SOFormula}
    (h : IsDeltaB (lvl + 1) (.allStr Y t φ) = true) :
    1 ≤ lvl ∧ IsPiB lvl (.allStr Y t φ) = true ∧ IsDeltaB (lvl + 1) φ = true := by
  simp only [IsDeltaB, isSigmaB_succ_allStr, isPiB_succ_allStr, Bool.and_eq_true] at h
  rcases h with ⟨hS, hP⟩
  cases lvl with
  | zero => simp [hasNoStrQuant] at hS
  | succ k =>
      have hPk : IsPiB (k + 1) φ = true := by simpa [isPiB_succ_allStr] using hS
      have hSk : IsSigmaB (k + 1 + 1) φ = true := isPiB_to_isSigmaB_succ hPk
      exact ⟨Nat.succ_pos k, by simpa [isPiB_succ_allStr] using hPk, by
        simp [IsDeltaB, hSk, hP]⟩

/-- Strict `Σ^B_{lvl+1}` is preserved by `substNum`. -/
@[simp] theorem isStrictSigmaD_substNum (lvl x : Nat) (s : NumTerm) (φ : SOFormula) :
    isStrictSigmaD lvl (φ.substNum x s) = isStrictSigmaD lvl φ := by
  simp [isStrictSigmaD]

/-- Strict `Π^B_{lvl+1}` is preserved by `substNum`. -/
@[simp] theorem isStrictPiD_substNum (lvl x : Nat) (s : NumTerm) (φ : SOFormula) :
    isStrictPiD lvl (φ.substNum x s) = isStrictPiD lvl φ := by
  simp [isStrictPiD]

/-- Strict `Σ^B_{lvl+1}` is preserved by `renameStr`. -/
@[simp] theorem isStrictSigmaD_renameStr (lvl Y Z : Nat) (φ : SOFormula) :
    isStrictSigmaD lvl (φ.renameStr Y Z) = isStrictSigmaD lvl φ := by
  simp [isStrictSigmaD]

/-- Strict `Π^B_{lvl+1}` is preserved by `renameStr`. -/
@[simp] theorem isStrictPiD_renameStr (lvl Y Z : Nat) (φ : SOFormula) :
    isStrictPiD lvl (φ.renameStr Y Z) = isStrictPiD lvl φ := by
  simp [isStrictPiD]

/-- Strict `Σ^B_{lvl+1}` is preserved by `substStr`. -/
@[simp] theorem isStrictSigmaD_substStr (lvl Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    isStrictSigmaD lvl (φ.substStr Y F) = isStrictSigmaD lvl φ := by
  simp [isStrictSigmaD]

/-- Strict `Π^B_{lvl+1}` is preserved by `substStr`. -/
@[simp] theorem isStrictPiD_substStr (lvl Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    isStrictPiD lvl (φ.substStr Y F) = isStrictPiD lvl φ := by
  simp [isStrictPiD]

/-- Strict `Σ^B_{lvl+1}` of `.bAll x b φ` equals strict `Σ^B_{lvl+1}` of `φ`. -/
@[simp] theorem isStrictSigmaD_bAll (lvl x : Nat) (b : NumTerm) (φ : SOFormula) :
    isStrictSigmaD lvl (.bAll x b φ) = isStrictSigmaD lvl φ := by
  simp [isStrictSigmaD]

/-- Strict `Π^B_{lvl+1}` of `.bAll x b φ` equals strict `Π^B_{lvl+1}` of `φ`. -/
@[simp] theorem isStrictPiD_bAll (lvl x : Nat) (b : NumTerm) (φ : SOFormula) :
    isStrictPiD lvl (.bAll x b φ) = isStrictPiD lvl φ := by
  simp [isStrictPiD]

/-- Strict `Σ^B_{lvl+1}` of `.bEx x b φ` equals strict `Σ^B_{lvl+1}` of `φ`. -/
@[simp] theorem isStrictSigmaD_bEx (lvl x : Nat) (b : NumTerm) (φ : SOFormula) :
    isStrictSigmaD lvl (.bEx x b φ) = isStrictSigmaD lvl φ := by
  simp [isStrictSigmaD]

/-- Strict `Π^B_{lvl+1}` of `.bEx x b φ` equals strict `Π^B_{lvl+1}` of `φ`. -/
@[simp] theorem isStrictPiD_bEx (lvl x : Nat) (b : NumTerm) (φ : SOFormula) :
    isStrictPiD lvl (.bEx x b φ) = isStrictPiD lvl φ := by
  simp [isStrictPiD]

private theorem allWitCheckFrom_cons (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (k : Nat) (s : Bool × SOFormula) (rest : List (Bool × SOFormula)) (w : Word) :
    allWitCheckFrom lvl ρ σ k (s :: rest) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot k w) &&
       allWitCheckFrom lvl ρ σ (k + 1) rest w) := rfl

private theorem existsWitCheckFrom_cons (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (k : Nat) (s : Bool × SOFormula) (rest : List (Bool × SOFormula)) (w : Word) :
    existsWitCheckFrom lvl ρ σ k (s :: rest) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot k w) ||
       existsWitCheckFrom lvl ρ σ (k + 1) rest w) := rfl

private theorem updNumEnv_poly_len (z : Nat) :
    ∃ c k : Nat, ∀ (u v : Word),
      (updNumEnv z v u).length ≤ c * ((pairWord v u).length + 1) ^ k := by
  have hc : CorePolyTimeFn (fun p : Word => updNumEnv z (fstWord p) (sndWord p)) :=
    core_updNumEnv z core_fst core_snd
  obtain ⟨c, k, hk⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hc)
  refine ⟨c, k, fun u v => ?_⟩
  simpa [fstWord_pairWord, sndWord_pairWord] using hk (pairWord v u)

private theorem updNumEnv_replicate_poly_len (z : Nat) (b : NumTerm) :
    ∃ c k : Nat, ∀ (u : Word) (m : Nat),
      m ≤ b.eval (numEnvOf u) (strEnvOf u) →
      (updNumEnv z (List.replicate m true) u).length ≤ c * (u.length + 1) ^ k := by
  have hbCore : CorePolyTimeFn (fun u => List.replicate (b.eval (numEnvOf u) (strEnvOf u)) true) :=
    core_numTerm_eval b core_numEnvOf core_strEnvOf
  obtain ⟨cb, kb, hcb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hbCore)
  simp only [List.length_replicate] at hcb
  obtain ⟨cu, ku, hcu⟩ := updNumEnv_poly_len z
  refine ⟨cu * (2 * cb + 3) ^ ku, (kb + 1) * ku, fun u m hm => ?_⟩
  have hml : m ≤ cb * (u.length + 1) ^ kb := Nat.le_trans hm (hcb u)
  have hB : 1 ≤ u.length + 1 := by omega
  have h1 : u.length + 1 ≤ (u.length + 1) ^ (kb + 1) := by
    simpa [Nat.pow_one] using Nat.pow_le_pow_right hB (by omega : 1 ≤ kb + 1)
  have h2 : (u.length + 1) ^ kb ≤ (u.length + 1) ^ (kb + 1) :=
    Nat.pow_le_pow_right hB (Nat.le_succ kb)
  have hpow0 : 1 ≤ (u.length + 1) ^ (kb + 1) := Nat.one_le_pow _ _ (by omega)
  have hp : (pairWord (List.replicate m true) u).length + 1 ≤
      (2 * cb + 3) * (u.length + 1) ^ (kb + 1) := by
    rw [pairWord_length, List.length_replicate]
    have hmul : cb * (u.length + 1) ^ kb ≤ cb * (u.length + 1) ^ (kb + 1) :=
      Nat.mul_le_mul_left cb h2
    calc 2 * m + u.length + 1 + 1
        ≤ 2 * (cb * (u.length + 1) ^ kb) + (u.length + 1) + 1 := by omega
      _ ≤ 2 * (cb * (u.length + 1) ^ (kb + 1)) + (u.length + 1) ^ (kb + 1) +
            2 * (u.length + 1) ^ (kb + 1) := by omega
      _ = (2 * cb + 3) * (u.length + 1) ^ (kb + 1) := by ring
  calc (updNumEnv z (List.replicate m true) u).length
      ≤ cu * ((pairWord (List.replicate m true) u).length + 1) ^ ku := hcu u _
    _ ≤ cu * ((2 * cb + 3) * (u.length + 1) ^ (kb + 1)) ^ ku :=
        Nat.mul_le_mul_left cu (Nat.pow_le_pow_left hp ku)
    _ = cu * (2 * cb + 3) ^ ku * (u.length + 1) ^ ((kb + 1) * ku) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring

/-- Length-capped bounded iteration combinator inside `InBM_FP_SigmaP lvl`: if the true
uncapped loop trajectory stays within `capC * (x.length + 1) ^ capK` at every step, then the
uncapped `foldl` belongs to `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_loop_capped {lvl : Nat} {bound : Word → Nat} {init : Word → Word}
    {step : Word → Nat → Word → Word} (cb kb capC capK : Nat)
    (hb : CorePolyTimeFn (fun x => List.replicate (bound x) true))
    (hbl : ∀ x, bound x ≤ cb * (x.length + 1) ^ kb)
    (hinit : InBM_FP_SigmaP lvl init)
    (hinitLen : ∀ x, (init x).length ≤ capC * (x.length + 1) ^ capK)
    (hstep : InBM_FP_SigmaP lvl (fun p =>
      step (fstWord (fstWord p)) (sndWord (fstWord p)).length (sndWord p)))
    (hsafe : ∀ x n, n ≤ bound x →
      ((List.range n).foldl (fun s t => step x t s) (init x)).length ≤
        capC * (x.length + 1) ^ capK) :
    InBM_FP_SigmaP lvl (fun x =>
      (List.range (bound x)).foldl (fun s t => step x t s) (init x)) := by
  let cappedStep : Word → Nat → Word → Word := fun x t s =>
    let ns := step x t s
    if ns.length ≤ capC * (x.length + 1) ^ capK then ns else s
  have hcappedStep : InBM_FP_SigmaP lvl (fun p =>
      cappedStep (fstWord (fstWord p)) (sndWord (fstWord p)).length (sndWord p)) := by
    have hcap : InBM_FP_SigmaP lvl (fun p =>
        List.replicate (capC * ((fstWord (fstWord p)).length + 1) ^ capK) true) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_polyUnary (core_fst_of core_fst) capC capK)
    have hcond : InBM_FP_SigmaP lvl (fun p =>
        [decide ((step (fstWord (fstWord p)) (sndWord (fstWord p)).length (sndWord p)).length ≤
          capC * ((fstWord (fstWord p)).length + 1) ^ capK)]) :=
      (inBM_FP_SigmaP_lenLe hstep hcap).of_eq fun p => by simp
    have hsnd : InBM_FP_SigmaP lvl (fun p => sndWord p) :=
      inBM_FP_SigmaP_snd (inBM_FP_SigmaP_id (lvl := lvl))
    exact (inBM_FP_SigmaP_ite hcond hstep hsnd).of_eq fun p => by
      dsimp only [cappedStep]
      simp only [List.headD_cons, decide_eq_true_eq]
  have hloop := inBM_FP_SigmaP_loop cb kb capC capK hb hbl hinit hinitLen hcappedStep
    fun x t s _ hs => by
      dsimp only [cappedStep]
      split_ifs with hle
      · exact hle
      · exact hs
  have heq : ∀ x n, n ≤ bound x →
      (List.range n).foldl (fun s t => cappedStep x t s) (init x) =
      (List.range n).foldl (fun s t => step x t s) (init x) := by
    intro x n hn
    induction n with
    | zero => rfl
    | succ m ih =>
        have hstep1 : (List.range (m + 1)).foldl (fun s t => cappedStep x t s) (init x) =
            cappedStep x m ((List.range m).foldl (fun s t => cappedStep x t s) (init x)) := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hstep2 : (List.range (m + 1)).foldl (fun s t => step x t s) (init x) =
            step x m ((List.range m).foldl (fun s t => step x t s) (init x)) := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep1, hstep2, ih (Nat.le_of_succ_le hn)]
        dsimp only [cappedStep]
        have hlen := hsafe x (m + 1) hn
        rw [hstep2] at hlen
        simp only [hlen, ↓reduceIte]
  exact hloop.of_eq fun x => heq x (bound x) le_rfl

private theorem checkWitD_s0_false (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    {φ : SigmaB0Form} (h : ¬ satSO ρ σ (.s0 φ)) :
    checkWitD lvl false ρ σ (.s0 φ) [] = true := by
  rw [checkWitD.eq_def]
  simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, decide_true,
    Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
  by_contra ht
  exact h ((evalSOBool_iff_satSO (.s0 φ) ρ σ).mp (Bool.eq_true_of_not_eq_false ht))

private theorem checkWitD_s0_contra_false (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    {φ : SigmaB0Form} (h : satSO ρ σ (.s0 φ)) (w : Word) :
    checkWitD lvl false ρ σ (.s0 φ) w = false := by
  rw [checkWitD.eq_def]
  simp [IsDeltaB, (evalSOBool_iff_satSO (.s0 φ) ρ σ).mpr h]

private theorem existsWitCheck_insertAtSlot_here (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (v z : Word)
    (hs : checkWitD lvl s.1 ρ σ s.2 v = true) :
    ExistsWitCheck lvl ρ σ (xs ++ s :: ys) (insertAtSlot xs.length v z) = true := by
  rw [existsWitCheck_insertAtSlot, hs, Bool.true_or]

private theorem existsWitCheck_insertAtSlot_there (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (v z : Word)
    (hz : ExistsWitCheck lvl ρ σ (xs ++ ys) z = true) :
    ExistsWitCheck lvl ρ σ (xs ++ s :: ys) (insertAtSlot xs.length v z) = true := by
  rw [existsWitCheck_insertAtSlot, hz, Bool.or_true]

private theorem existsWitCheck_dropIfInvalid (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (w : Word)
    (hs : checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) = false)
    (h : ExistsWitCheck lvl ρ σ (xs ++ s :: ys) w = true) :
    ExistsWitCheck lvl ρ σ (xs ++ ys) (removeAtSlot xs.length w) = true := by
  rw [existsWitCheck_splitAt, hs, Bool.false_or] at h
  exact h

private theorem checkWitDVec_getSlot {x : Nat}
    {chk : (Nat → Nat) → (Nat → Word) → Word → Bool}
    {ρ : Nat → Nat} {σ : Nat → Word} :
    ∀ {idx rem k : Nat} {w : Word},
      checkWitDVec x chk ρ σ idx rem w = true →
      idx ≤ k → k < idx + rem →
      chk (updateEnv ρ x k) σ (nthSlot w (k - idx)) = true
  | idx, 0, k, w, _, hk1, hk2 => by omega
  | idx, rem + 1, k, w, hc, hk1, hk2 => by
      dsimp only [checkWitDVec] at hc
      simp only [Bool.and_eq_true] at hc
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
      · simp only [Nat.sub_self, nthSlot_eq_getSlot]
        simpa [getSlot] using hc.1.2
      · have ih := checkWitDVec_getSlot hc.2 hgt (by omega)
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        rw [hsub, nthSlot_eq_getSlot, getSlot_succ_sndWord, ← nthSlot_eq_getSlot]
        exact ih

private theorem checkWitDVec_empty_true {x : Nat}
    {chk : (Nat → Nat) → (Nat → Word) → Word → Bool}
    {ρ : Nat → Nat} {σ : Nat → Word} {idx : Nat} :
    checkWitDVec x chk ρ σ idx 0 [] = true := by
  simp [checkWitDVec]

private theorem checkWitDVec_cons_true {x : Nat}
    {chk : (Nat → Nat) → (Nat → Word) → Word → Bool}
    {ρ : Nat → Nat} {σ : Nat → Word} {idx rem : Nat} {w tail : Word}
    (hw : chk (updateEnv ρ x idx) σ w = true)
    (ht : checkWitDVec x chk ρ σ (idx + 1) rem tail = true) :
    checkWitDVec x chk ρ σ idx (rem + 1) (pairWord w tail) = true := by
  simp [checkWitDVec, hw, ht]

private theorem checkWitD_substVar_fresh {lvl : Nat} (pol : Bool) {x z : Nat} {φ : SOFormula}
    (hz : φ.maxNumVar < z) (ρ : Nat → Nat) (σ : Nat → Word) (k : Nat) (w : Word) :
    checkWitD lvl pol (updateEnv ρ z k) σ (φ.substNum x (.var z)) w =
      checkWitD lvl pol (updateEnv ρ x k) σ φ w := by
  rw [checkWitD_substNum]
  have hev : (NumTerm.var z).eval (updateEnv ρ z k) σ = k := by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  rw [hev]
  by_cases hzx : z = x
  · subst hzx; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
  · rw [SecondOrderPSpaceExpArith.updateEnv_comm _ _ _ hzx, checkWitD_updateNum_fresh pol z k hz]

private theorem checkWitD_updateStr_rename {lvl : Nat} {pol : Bool} {Y Z : Nat}
    {φ : SOFormula} (hZφ : Z = Y ∨ φ.hasStrVar Z = false)
    (ρ : Nat → Nat) (σ : Nat → Word) (S w : Word) :
    checkWitD lvl pol ρ (updateEnv (updateEnv σ Z S) Y S) φ w =
      checkWitD lvl pol ρ (updateEnv σ Y S) φ w := by
  by_cases hZY : Z = Y
  · subst hZY; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
  · have hno : φ.hasStrVar Z = false := hZφ.elim (fun h => absurd h hZY) id
    rw [SecondOrderPSpaceExpArith.updateEnv_comm σ S S hZY]
    exact checkWitD_updateStr_unused pol Z S
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hno) ρ (updateEnv σ Y S) w

private theorem allSigmaOrPiB_head {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h : AllSigmaOrPiB r (φ :: Γ) = true) : IsSigmaOrPiB r φ = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true] at h; exact h.1

private theorem allSigmaOrPiB_tail {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h : AllSigmaOrPiB r (φ :: Γ) = true) : AllSigmaOrPiB r Γ = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true] at h; exact h.2

private theorem allSigmaOrPiB_cons {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h1 : IsSigmaOrPiB r φ = true) (h2 : AllSigmaOrPiB r Γ = true) :
    AllSigmaOrPiB r (φ :: Γ) = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true]; exact ⟨h1, h2⟩

private theorem allSigmaOrPiB_swap {r : Nat} {Γ₁ Γ₂ : List SOFormula} {φ ψ : SOFormula}
    (h : AllSigmaOrPiB r (Γ₁ ++ ψ :: φ :: Γ₂) = true) :
    AllSigmaOrPiB r (Γ₁ ++ φ :: ψ :: Γ₂) = true := by
  simp only [AllSigmaOrPiB, List.all_append, List.all_cons, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

private theorem allSigmaOrPiB_s0 (r : Nat) (Γ : List SigmaB0Form) :
    AllSigmaOrPiB r (Γ.map .s0) = true := by
  induction Γ with
  | nil => rfl
  | cons φ rest ih =>
      simp only [List.map_cons, AllSigmaOrPiB, List.all_cons, IsSigmaOrPiB, isSigmaB_s0,
        Bool.true_or, Bool.true_and]
      exact ih

end LoopAndRankHelpers

section ViQuantifierAndIndExtractors

/-- Bounded universal left rule (`s0 (.lt s b) :: bAll x b φ :: Γ ⊢ Δ` from `φ[x:=s] :: Γ ⊢ Δ`). -/
def extract_bAllL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (b s : NumTerm) (φ : SOFormula)
    (ext : ViExtractor lvl L (φ.substNum x s :: Γ) Δ) :
    ViExtractor lvl L (.s0 (.lt s b) :: .bAll x b φ :: Γ) Δ := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  have hsCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval s core_fstNumEnv core_fstStrEnv
  have hbCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  have hcond : InBM_FP_SigmaP lvl (fun p =>
      [decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
        b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))]) :=
    corePolyTimeFn_to_inBM_FP_SigmaP ((core_lenLt hsCore hbCore).of_eq fun p => by simp)
  by_cases hS : isStrictSigmaD lvl (.bAll x b φ) = true
  · have hD : IsDeltaB (lvl + 1) (.bAll x b φ) = false := by
      simp [isStrictSigmaD] at hS; simp [IsDeltaB, hS.2]
    have hwit : InBM_FP_SigmaP lvl (fun p =>
        nthSlot (fstWord (sndWord p)) (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_nthSlot (core_fst_of core_snd) hsCore)
    have hbranchT : InBM_FP_SigmaP lvl (fun p =>
        insertAtSlot dlen []
          (ext.fn (pairWord (fstWord p)
            (pairWord (nthSlot (fstWord (sndWord p))
              (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))) (sndWord (sndWord p)))))) :=
      inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const [])
        (inBM_FP_SigmaP_comp ext.poly
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_pair hwit
              (corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_snd)))))
    refine ⟨fun p =>
        if decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
            b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))
        then insertAtSlot dlen []
          (ext.fn (pairWord (fstWord p)
            (pairWord (nthSlot (fstWord (sndWord p))
              (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))) (sndWord (sndWord p)))))
        else insertAtSlot dlen [] [],
      inBM_FP_SigmaP_ite hcond hbranchT (inBM_FP_SigmaP_const _),
      ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hSs0 : isStrictSigmaD lvl (.s0 (.lt s b)) = false := by simp [isStrictSigmaD]
    have hSsub : isStrictSigmaD lvl (φ.substNum x s) = true := by
      simpa [isStrictSigmaD_substNum, isStrictSigmaD_bAll] using hS
    by_cases hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u)
    · simp only [decide_eq_true hlt, ↓reduceIte]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inLeftSlotD, hSs0, hS, Bool.false_eq_true, ↓reduceIte,
        List.cons_append] at hIn
      dsimp only [AllWitCheck] at hIn
      rw [allWitCheckFrom_cons, Bool.and_eq_true, allWitCheckFrom_shift] at hIn
      have hBAll := hIn.1
      rw [checkWitD.eq_def] at hBAll
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hBAll
      have hSubWit := checkWitDVec_getSlot (idx := 0)
        (rem := b.eval (numEnvOf u) (strEnvOf u)) (k := s.eval (numEnvOf u) (strEnvOf u))
        hBAll (Nat.zero_le _) (by omega)
      simp only [Nat.sub_zero] at hSubWit
      have hSubWit' : checkWitD lvl true (numEnvOf u) (strEnvOf u) (φ.substNum x s)
          (nthSlot (getSlot 0 rawIn) (s.eval (numEnvOf u) (strEnvOf u))) = true := by
        rw [checkWitD_substNum]; exact hSubWit
      have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ.substNum x s :: Γ) Δ)
          (pairWord (nthSlot (fstWord rawIn) (s.eval (numEnvOf u) (strEnvOf u))) (sndWord rawIn)) = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_cons, inLeftSlotD, hSsub, ↓reduceIte, List.cons_append]
        dsimp only [AllWitCheck]
        rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
          Bool.and_eq_true]
        refine ⟨?_, hIn.2⟩
        simpa [getSlot] using hSubWit'
      have hout := ext.sound u _ hLen hIn'
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSs0, hS, hSsub, Bool.false_eq_true,
        ↓reduceIte] at hout ⊢
      exact existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .s0 (.lt s b)) [] _ hout
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      dsimp only [outSlotsD]
      simp only [List.filterMap_cons, outLeftSlotD, hSs0, hS, Bool.false_eq_true, ↓reduceIte]
      exact existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .s0 (.lt s b)) [] [] (checkWitD_s0_false lvl _ _ (by simp [satSO, satSigmaB0, hlt]))
  · have hSf : isStrictSigmaD lvl (.bAll x b φ) = false := Bool.eq_false_iff.mpr hS
    have hSs0 : isStrictSigmaD lvl (.s0 (.lt s b)) = false := by simp [isStrictSigmaD]
    have hSsub : isStrictSigmaD lvl (φ.substNum x s) = false := by
      simpa [isStrictSigmaD_substNum, isStrictSigmaD_bAll] using hSf
    have hslotT : InBM_FP_SigmaP lvl (fun p =>
        if IsDeltaB (lvl + 1) (.bAll x b φ) then []
        else pairWord
          (List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)
          (getSlot dlen (ext.fn p))) := by
      by_cases hD : IsDeltaB (lvl + 1) (.bAll x b φ) = true
      · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
      · simp only [hD, Bool.false_eq_true, ↓reduceIte]
        exact inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP hsCore)
          (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) ext.poly)
    have hbranchT : InBM_FP_SigmaP lvl (fun p =>
        insertAtSlot dlen []
          (insertAtSlot dlen
            (if IsDeltaB (lvl + 1) (.bAll x b φ) then []
             else pairWord
               (List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)
               (getSlot dlen (ext.fn p)))
            (removeAtSlot dlen (ext.fn p)))) :=
      inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const [])
        (inBM_FP_SigmaP_insertAtSlot dlen hslotT (inBM_FP_SigmaP_removeAtSlot dlen ext.poly))
    refine ⟨fun p =>
        if decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
            b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))
        then insertAtSlot dlen []
          (insertAtSlot dlen
            (if IsDeltaB (lvl + 1) (.bAll x b φ) then []
             else pairWord
               (List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)
               (getSlot dlen (ext.fn p)))
            (removeAtSlot dlen (ext.fn p)))
        else insertAtSlot dlen [] [],
      inBM_FP_SigmaP_ite hcond hbranchT (inBM_FP_SigmaP_const _),
      ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u)
    · simp only [decide_eq_true hlt, ↓reduceIte]
      have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ.substNum x s :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, hSs0, hSf, hSsub] using hIn
      have hout := ext.sound u rawIn hLen hIn'
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSs0, hSf, hSsub, Bool.false_eq_true,
        ↓reduceIte] at hout ⊢
      rw [existsWitCheck_splitAt, Bool.or_eq_true] at hout
      refine existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) _ (false, .s0 (.lt s b)) [] _ ?_
      rcases hout with hsub | hrest
      · refine existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
          (false, .bAll x b φ) _ _ ?_
        by_cases hD : IsDeltaB (lvl + 1) (.bAll x b φ) = true
        · simp only [hD, ↓reduceIte]
          have hnsat : ¬ satSO (numEnvOf u) (strEnvOf u) (φ.substNum x s) :=
            checkWitD_sound lvl (φ.substNum x s) false (numEnvOf u) (strEnvOf u) _ hsub
          have hnsatAll : ¬ satSO (numEnvOf u) (strEnvOf u) (.bAll x b φ) := fun hall =>
            hnsat ((satSO_substNum x s φ (numEnvOf u) (strEnvOf u)).mpr
              (hall (s.eval (numEnvOf u) (strEnvOf u)) hlt))
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
          by_contra ht
          exact hnsatAll ((evalSOBool_iff_satSO (.bAll x b φ) _ _).mp (Bool.eq_true_of_not_eq_false ht))
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]
          rw [checkWitD.eq_def]
          simp only [hD, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate, decide_true, Bool.true_and, Bool.and_eq_true]
          refine ⟨decide_eq_true hlt, ?_⟩
          rw [← checkWitD_substNum]; exact hsub
      · exact existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
          (false, .bAll x b φ) _ _ hrest
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      dsimp only [outSlotsD]
      simp only [List.filterMap_cons, outLeftSlotD, hSs0, hSf, Bool.false_eq_true, ↓reduceIte]
      exact existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) ((false, .bAll x b φ) :: Γ.filterMap (outLeftSlotD lvl))
        (false, .s0 (.lt s b)) [] [] (checkWitD_s0_false lvl _ _ (by simp [satSO, satSigmaB0, hlt]))

/-- Bounded existential right rule (`s0 (.lt s b) :: Γ ⊢ bEx x b φ :: Δ` from `Γ ⊢ φ[x:=s] :: Δ`). -/
def extract_bExR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (b s : NumTerm) (φ : SOFormula)
    (ext : ViExtractor lvl L Γ (φ.substNum x s :: Δ)) :
    ViExtractor lvl L (.s0 (.lt s b) :: Γ) (.bEx x b φ :: Δ) := by
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  have hsCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval s core_fstNumEnv core_fstStrEnv
  have hbCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  have hcond : InBM_FP_SigmaP lvl (fun p =>
      [decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
        b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))]) :=
    corePolyTimeFn_to_inBM_FP_SigmaP ((core_lenLt hsCore hbCore).of_eq fun p => by simp)
  have hSs0 : isStrictSigmaD lvl (.s0 (.lt s b)) = false := by simp [isStrictSigmaD]
  by_cases hP : isStrictPiD lvl (.bEx x b φ) = true
  · have hD : IsDeltaB (lvl + 1) (.bEx x b φ) = false := by
      simp [isStrictPiD] at hP; simp [IsDeltaB, hP.2]
    have hPsub : isStrictPiD lvl (φ.substNum x s) = true := by
      simpa [isStrictPiD_substNum, isStrictPiD_bEx] using hP
    have hraw : InBM_FP_SigmaP lvl (fun p =>
        insertAtSlot glen
          (nthSlot (getSlot glen (sndWord p)) (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))))
          (removeAtSlot glen (sndWord p))) :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_insertAtSlot glen (core_nthSlot (core_getSlot glen core_snd) hsCore)
          (core_removeAtSlot glen core_snd))
    have hbranchT : InBM_FP_SigmaP lvl (fun p =>
        insertAtSlot dlen []
          (ext.fn (pairWord (fstWord p)
            (insertAtSlot glen
              (nthSlot (getSlot glen (sndWord p)) (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))))
              (removeAtSlot glen (sndWord p)))))) :=
      inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const [])
        (inBM_FP_SigmaP_comp ext.poly
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) hraw))
    refine ⟨fun p =>
        if decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
            b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))
        then insertAtSlot dlen []
          (ext.fn (pairWord (fstWord p)
            (insertAtSlot glen
              (nthSlot (getSlot glen (sndWord p)) (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))))
              (removeAtSlot glen (sndWord p)))))
        else insertAtSlot dlen [] [],
      inBM_FP_SigmaP_ite hcond hbranchT (inBM_FP_SigmaP_const _),
      ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u)
    · simp only [decide_eq_true hlt, ↓reduceIte]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inLeftSlotD, inRightSlotD, hSs0, hP, Bool.false_eq_true,
        ↓reduceIte] at hIn
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hRest := hIn.2
      have hSlot := hIn.1
      rw [checkWitD.eq_def] at hSlot
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hSlot
      have hSubWit := checkWitDVec_getSlot (idx := 0)
        (rem := b.eval (numEnvOf u) (strEnvOf u)) (k := s.eval (numEnvOf u) (strEnvOf u))
        hSlot (Nat.zero_le _) (by omega)
      simp only [Nat.sub_zero] at hSubWit
      have hSubWit' : checkWitD lvl false (numEnvOf u) (strEnvOf u) (φ.substNum x s)
          (nthSlot (getSlot glen rawIn) (s.eval (numEnvOf u) (strEnvOf u))) = true := by
        rw [checkWitD_substNum]; exact hSubWit
      have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl Γ (φ.substNum x s :: Δ))
          (insertAtSlot glen
            (nthSlot (getSlot glen rawIn) (s.eval (numEnvOf u) (strEnvOf u)))
            (removeAtSlot glen rawIn)) = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_cons, inRightSlotD, hPsub, ↓reduceIte]
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hSubWit', hRest⟩
      have hout := ext.sound u _ hLen hIn'
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, outRightSlotD, hSs0, hP, hPsub,
        Bool.false_eq_true, ↓reduceIte] at hout ⊢
      exact existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .s0 (.lt s b)) [] _ hout
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      dsimp only [outSlotsD]
      simp only [List.filterMap_cons, outLeftSlotD, outRightSlotD, hSs0, hP,
        Bool.false_eq_true, ↓reduceIte]
      exact existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .s0 (.lt s b)) [] [] (checkWitD_s0_false lvl _ _ (by simp [satSO, satSigmaB0, hlt]))
  · have hPf : isStrictPiD lvl (.bEx x b φ) = false := Bool.eq_false_iff.mpr hP
    have hPsub : isStrictPiD lvl (φ.substNum x s) = false := by
      simpa [isStrictPiD_substNum, isStrictPiD_bEx] using hPf
    have hslot0 : InBM_FP_SigmaP lvl (fun p =>
        if IsDeltaB (lvl + 1) (.bEx x b φ) then []
        else pairWord
          (List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)
          (fstWord (ext.fn p))) := by
      by_cases hD : IsDeltaB (lvl + 1) (.bEx x b φ) = true
      · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
      · simp only [hD, Bool.false_eq_true, ↓reduceIte]
        exact inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP hsCore)
          (inBM_FP_SigmaP_fst ext.poly)
    have hbranchT : InBM_FP_SigmaP lvl (fun p =>
        pairWord
          (if IsDeltaB (lvl + 1) (.bEx x b φ) then []
           else pairWord
             (List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)
             (fstWord (ext.fn p)))
          (insertAtSlot dlen [] (sndWord (ext.fn p)))) :=
      inBM_FP_SigmaP_pair hslot0
        (inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_snd ext.poly))
    refine ⟨fun p =>
        if decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
            b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))
        then pairWord
          (if IsDeltaB (lvl + 1) (.bEx x b φ) then []
           else pairWord
             (List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)
             (fstWord (ext.fn p)))
          (insertAtSlot dlen [] (sndWord (ext.fn p)))
        else insertAtSlot (dlen + 1) [] [],
      inBM_FP_SigmaP_ite hcond hbranchT (inBM_FP_SigmaP_const _),
      ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u)
    · simp only [decide_eq_true hlt, ↓reduceIte]
      have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl Γ (φ.substNum x s :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, inRightSlotD, hSs0, hPf, hPsub] using hIn
      have hout := ext.sound u rawIn hLen hIn'
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, outRightSlotD, hSs0, hPf, hPsub,
        Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
      dsimp only [ExistsWitCheck] at hout ⊢
      rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift,
        sndWord_pairWord, Bool.or_eq_true]
      rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, Bool.or_eq_true] at hout
      rcases hout with hsub | hrest
      · left
        by_cases hD : IsDeltaB (lvl + 1) (.bEx x b φ) = true
        · simp only [hD, ↓reduceIte]
          have hsat : satSO (numEnvOf u) (strEnvOf u) (φ.substNum x s) :=
            checkWitD_sound lvl (φ.substNum x s) true (numEnvOf u) (strEnvOf u) _ hsub
          have hsatEx : satSO (numEnvOf u) (strEnvOf u) (.bEx x b φ) :=
            ⟨s.eval (numEnvOf u) (strEnvOf u), hlt,
              (satSO_substNum x s φ (numEnvOf u) (strEnvOf u)).mp hsat⟩
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
          exact (evalSOBool_iff_satSO (.bEx x b φ) _ _).mpr hsatEx
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]
          rw [checkWitD.eq_def]
          simp only [hD, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate, decide_true, Bool.true_and, Bool.and_eq_true]
          refine ⟨decide_eq_true hlt, ?_⟩
          rw [← checkWitD_substNum]
          simpa [getSlot] using hsub
      · right
        exact existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
          (false, .s0 (.lt s b)) [] (sndWord (ext.fn (pairWord u rawIn)))
          (by simpa [ExistsWitCheck, dropSlots] using hrest)
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      dsimp only [outSlotsD]
      simp only [List.filterMap_cons, outLeftSlotD, outRightSlotD, hSs0, hPf,
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      have hs0 := existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
        ((true, .bEx x b φ) :: Δ.filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] []
        (checkWitD_s0_false lvl _ _ (by simpa [satSO, satSigmaB0] using hlt))
      simpa [List.length_cons, dlen] using hs0

/-- Reverse bounded-quantifier loop step: given `probe` mapping `(p, mUnary)` to
`(w_m, rawRest_m)`, scans `m = B - 1, ..., 0` and either collects a `checkWitDVec` vector
under `[false]` or captures the first `rawRest_m` side witness under `[true]`. -/
private def revQuantStep (lvl x : Nat) (b : NumTerm) (φ : SOFormula) (pol : Bool)
    (probe : Word → Word) (p : Word) (j : Nat) (st : Word) : Word :=
  if fstWord st = [true] then st
  else
    let u := fstWord p
    let bUnary := List.replicate (b.eval (numEnvOf u) (strEnvOf u)) true
    let mUnary := bUnary.drop (j + 1)
    let pr := probe (pairWord p mUnary)
    let wM := fstWord pr
    let restM := sndWord pr
    let uM := updNumEnv x mUnary u
    if checkWitD lvl pol (numEnvOf uM) (strEnvOf uM) φ wM then
      pairWord [false] (pairWord wM (sndWord st))
    else
      pairWord [true] restM

/-- Shared reverse bounded-quantifier loop (`m = B - 1` down to `0`). -/
private def revQuantLoop (lvl x : Nat) (b : NumTerm) (φ : SOFormula) (pol : Bool)
    (probe : Word → Word) (p : Word) : Word :=
  (List.range (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))).foldl
    (fun st j => revQuantStep lvl x b φ pol probe p j st) (pairWord [false] [])

private theorem revQuantLoop_inBM_FP_SigmaP (lvl x : Nat) (b : NumTerm) (φ : SOFormula) (pol : Bool)
    {probe : Word → Word} (hprobe : InBM_FP_SigmaP lvl probe) :
    InBM_FP_SigmaP lvl (revQuantLoop lvl x b φ pol probe) := by
  let bound : Word → Nat := fun p => b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))
  have hbCore : CorePolyTimeFn (fun p => List.replicate (bound p) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  obtain ⟨cb, kb, hcb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hbCore)
  simp only [List.length_replicate] at hcb
  obtain ⟨cp, kp, hcp⟩ := inBM_FP_SigmaP_poly_len hprobe
  obtain ⟨cu, ku, hcu⟩ := updNumEnv_replicate_poly_len x b
  obtain ⟨cφ, kφ, hcφ⟩ := checkWitD_poly_len lvl φ
  let Cpr := cp * (2 * cb + 3) ^ kp
  let Kpr := (kb + 1) * kp
  let Cw := cφ * (cu + 1) ^ kφ
  let Kw := ku * kφ
  let capC := 3 + cb * (2 * Cw + Cpr + 6)
  let capK := kb + max Kw Kpr
  have hinit : InBM_FP_SigmaP lvl (fun _ : Word => pairWord [false] []) :=
    inBM_FP_SigmaP_const _
  have hinitLen : ∀ p : Word, (pairWord [false] []).length ≤ capC * (p.length + 1) ^ capK := by
    intro p
    have hpow : 1 ≤ (p.length + 1) ^ capK := Nat.one_le_pow _ _ (by omega)
    have hcapC : 3 ≤ capC := by dsimp only [capC]; omega
    have hlen : (pairWord [false] []).length = 3 := by rw [pairWord_length]; rfl
    rw [hlen]
    nlinarith
  have hmUnaryCore : CorePolyTimeFn (fun q : Word =>
      (List.replicate (bound (fstWord (fstWord q))) true).drop
        ((sndWord (fstWord q)) ++ [true]).length) :=
    core_drop (core_comp hbCore (core_fst_of core_fst))
      (core_append (core_snd_of core_fst) (core_const [true]))
  have hstep : InBM_FP_SigmaP lvl (fun q =>
      revQuantStep lvl x b φ pol probe (fstWord (fstWord q)) (sndWord (fstWord q)).length (sndWord q)) := by
    have hqst : InBM_FP_SigmaP lvl (fun q => fstWord (sndWord q)) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of core_snd)
    have hcFlag : InBM_FP_SigmaP lvl (fun q => [decide (fstWord (sndWord q) = [true])]) :=
      inBM_FP_SigmaP_wordEq hqst (inBM_FP_SigmaP_const [true])
    have hp : InBM_FP_SigmaP lvl (fun q => fstWord (fstWord q)) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of core_fst)
    have hmU : InBM_FP_SigmaP lvl (fun q =>
        (List.replicate (bound (fstWord (fstWord q))) true).drop ((sndWord (fstWord q)).length + 1)) :=
      (corePolyTimeFn_to_inBM_FP_SigmaP hmUnaryCore).of_eq fun q => by
        simp [List.length_append]
    have hpr : InBM_FP_SigmaP lvl (fun q =>
        probe (pairWord (fstWord (fstWord q))
          ((List.replicate (bound (fstWord (fstWord q))) true).drop ((sndWord (fstWord q)).length + 1)))) :=
      inBM_FP_SigmaP_comp hprobe (inBM_FP_SigmaP_pair hp hmU)
    have hwM := inBM_FP_SigmaP_fst hpr
    have hrestM := inBM_FP_SigmaP_snd hpr
    have hu : InBM_FP_SigmaP lvl (fun q => fstWord (fstWord (fstWord q))) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_fst_of core_fst))
    have huM : InBM_FP_SigmaP lvl (fun q =>
        updNumEnv x
          ((List.replicate (bound (fstWord (fstWord q))) true).drop ((sndWord (fstWord q)).length + 1))
          (fstWord (fstWord (fstWord q)))) :=
      (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_updNumEnv x core_fst core_snd))
        (inBM_FP_SigmaP_pair hmU hu)).of_eq (fun q => by simp)
    have hchk : InBM_FP_SigmaP lvl (fun q =>
        [checkWitD lvl pol
          (numEnvOf (updNumEnv x
            ((List.replicate (bound (fstWord (fstWord q))) true).drop ((sndWord (fstWord q)).length + 1))
            (fstWord (fstWord (fstWord q)))))
          (strEnvOf (updNumEnv x
            ((List.replicate (bound (fstWord (fstWord q))) true).drop ((sndWord (fstWord q)).length + 1))
            (fstWord (fstWord (fstWord q)))))
          φ (fstWord (probe (pairWord (fstWord (fstWord q))
            ((List.replicate (bound (fstWord (fstWord q))) true).drop ((sndWord (fstWord q)).length + 1)))))]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ pol)
        (inBM_FP_SigmaP_pair huM hwM)).of_eq (fun q => by simp)
    have hsndSt : InBM_FP_SigmaP lvl (fun q => sndWord q) :=
      inBM_FP_SigmaP_snd (inBM_FP_SigmaP_id (lvl := lvl))
    have hT := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [false])
      (inBM_FP_SigmaP_pair hwM (inBM_FP_SigmaP_snd hsndSt))
    have hF := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true]) hrestM
    exact (inBM_FP_SigmaP_ite hcFlag hsndSt (inBM_FP_SigmaP_ite hchk hT hF)).of_eq fun q => by
      dsimp only [revQuantStep, bound]
      simp only [decide_eq_true_eq]
  have hstepGrowth : ∀ p j st, j < bound p →
      (revQuantStep lvl x b φ pol probe p j st).length ≤
        st.length + (2 * Cw + Cpr + 6) * (p.length + 1) ^ (max Kw Kpr) := by
    intro p j st hj
    dsimp only [revQuantStep]
    split_ifs with h1 h2
    · exact Nat.le_add_right _ _
    · have hu_le : (fstWord p).length ≤ p.length := fstWord_length_le p
      have hB : 1 ≤ p.length + 1 := by omega
      have hml : (List.drop (j + 1)
          (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)).length ≤
          b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) := by
        simp only [List.length_drop, List.length_replicate]; omega
      have huM_len : (updNumEnv x
          (List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true))
          (fstWord p)).length ≤ cu * (p.length + 1) ^ ku := by
        have hdrop : List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) =
            List.replicate ((b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) - (j + 1)) true :=
          List.drop_replicate
        rw [hdrop]
        have h1u := hcu (fstWord p) _ (by simpa only [List.length_drop, List.length_replicate] using hml)
        exact Nat.le_trans h1u (Nat.mul_le_mul_left cu (Nat.pow_le_pow_left (by omega) ku))
      have hwM_len : (fstWord (probe (pairWord p
          (List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true))))).length ≤
          Cw * (p.length + 1) ^ Kw := by
        let mU := List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)
        have hfw : (fstWord (probe (pairWord p mU))).length ≤
            cφ * ((updNumEnv x mU (fstWord p)).length + 1) ^ kφ :=
          hcφ _ pol _ h2
        have hpow : (updNumEnv x mU (fstWord p)).length + 1 ≤ (cu + 1) * (p.length + 1) ^ ku := by
          have h1p : 1 ≤ (p.length + 1) ^ ku := Nat.one_le_pow ku (p.length + 1) (by omega)
          dsimp only [mU] at huM_len ⊢
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add huM_len h1p
        calc (fstWord (probe (pairWord p mU))).length
            ≤ cφ * ((updNumEnv x mU (fstWord p)).length + 1) ^ kφ := hfw
          _ ≤ cφ * ((cu + 1) * (p.length + 1) ^ ku) ^ kφ :=
              Nat.mul_le_mul_left cφ (Nat.pow_le_pow_left hpow kφ)
          _ = Cw * (p.length + 1) ^ Kw := by
              rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [Cw, Kw]; ring
      have hsnd : (sndWord st).length ≤ st.length := sndWord_length_le st
      have hKw : (p.length + 1) ^ Kw ≤ (p.length + 1) ^ max Kw Kpr :=
        Nat.pow_le_pow_right hB (Nat.le_max_left _ _)
      have hpos : 1 ≤ (p.length + 1) ^ max Kw Kpr := Nat.one_le_pow _ _ (by omega)
      rw [pairWord_length, pairWord_length, List.length_singleton]
      have hCw : Cw * (p.length + 1) ^ Kw ≤ Cw * (p.length + 1) ^ max Kw Kpr :=
        Nat.mul_le_mul_left Cw hKw
      calc 2 * 1 + (2 * (fstWord _).length + (sndWord st).length + 1) + 1
          ≤ st.length + 2 * (Cw * (p.length + 1) ^ Kw) + 6 := by omega
        _ ≤ st.length + 2 * (Cw * (p.length + 1) ^ max Kw Kpr) + 6 * (p.length + 1) ^ max Kw Kpr := by
            omega
        _ ≤ st.length + (2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr := by nlinarith
    · have hB : 1 ≤ p.length + 1 := by omega
      have hb_le : b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ≤ cb * (p.length + 1) ^ kb := by
        have := hcb p
        dsimp only [bound] at this; exact this
      have hp1 : (p.length + 1) ≤ (p.length + 1) ^ (kb + 1) := by
        simpa [Nat.pow_one] using Nat.pow_le_pow_right hB (by omega : 1 ≤ kb + 1)
      have hpkb : (p.length + 1) ^ kb ≤ (p.length + 1) ^ (kb + 1) :=
        Nat.pow_le_pow_right hB (Nat.le_succ kb)
      have hp0 : 1 ≤ (p.length + 1) ^ (kb + 1) := Nat.one_le_pow _ _ (by omega)
      have hdrop_len : (List.drop (j + 1)
          (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)).length ≤
          cb * (p.length + 1) ^ kb := by
        simp only [List.length_drop, List.length_replicate]; omega
      have harg2 : (pairWord p
          (List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true))).length + 1 ≤
          (2 * cb + 3) * (p.length + 1) ^ (kb + 1) := by
        rw [pairWord_length]
        have hmul : cb * (p.length + 1) ^ kb ≤ cb * (p.length + 1) ^ (kb + 1) :=
          Nat.mul_le_mul_left cb hpkb
        calc 2 * p.length + (List.drop _ _).length + 1 + 1
            ≤ 2 * (p.length + 1) + cb * (p.length + 1) ^ kb := by omega
          _ ≤ 2 * (p.length + 1) ^ (kb + 1) + cb * (p.length + 1) ^ (kb + 1) +
                (p.length + 1) ^ (kb + 1) := by omega
          _ = (2 + cb + 1) * (p.length + 1) ^ (kb + 1) := by ring
          _ ≤ (2 * cb + 3) * (p.length + 1) ^ (kb + 1) := by nlinarith
      have hpr_len : (sndWord (probe (pairWord p
          (List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true))))).length ≤
          Cpr * (p.length + 1) ^ Kpr := by
        have h1 := sndWord_length_le (probe (pairWord p
          (List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true))))
        have h2 := hcp (pairWord p
          (List.drop (j + 1) (List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true)))
        calc (sndWord _).length ≤ cp * (_ + 1) ^ kp := Nat.le_trans h1 h2
          _ ≤ cp * ((2 * cb + 3) * (p.length + 1) ^ (kb + 1)) ^ kp :=
              Nat.mul_le_mul_left cp (Nat.pow_le_pow_left harg2 kp)
          _ = Cpr * (p.length + 1) ^ Kpr := by
              rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [Cpr, Kpr]; ring
      have hKpr : (p.length + 1) ^ Kpr ≤ (p.length + 1) ^ max Kw Kpr :=
        Nat.pow_le_pow_right hB (Nat.le_max_right _ _)
      have hpos : 1 ≤ (p.length + 1) ^ max Kw Kpr := Nat.one_le_pow _ _ (by omega)
      rw [pairWord_length, List.length_singleton]
      have hCpr : Cpr * (p.length + 1) ^ Kpr ≤ Cpr * (p.length + 1) ^ max Kw Kpr :=
        Nat.mul_le_mul_left Cpr hKpr
      calc 2 * 1 + (sndWord _).length + 1
          ≤ Cpr * (p.length + 1) ^ max Kw Kpr + 6 * (p.length + 1) ^ max Kw Kpr := by omega
        _ ≤ st.length + (2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr := by nlinarith
  have hsafe : ∀ p n, n ≤ bound p →
      ((List.range n).foldl (fun st j => revQuantStep lvl x b φ pol probe p j st)
        (pairWord [false] [])).length ≤ capC * (p.length + 1) ^ capK := by
    intro p n hn
    have hind : ∀ k, k ≤ bound p →
        ((List.range k).foldl (fun st j => revQuantStep lvl x b φ pol probe p j st)
          (pairWord [false] [])).length ≤
          3 + k * ((2 * Cw + Cpr + 6) * (p.length + 1) ^ (max Kw Kpr)) := by
      intro k hk
      induction k with
      | zero => simp [pairWord_length]
      | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hm1 := ih (Nat.le_of_succ_le hk)
          let stM := (List.range m).foldl (fun st j => revQuantStep lvl x b φ pol probe p j st)
            (pairWord [false] [])
          change stM.length ≤ 3 + m * ((2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr) at hm1
          have hg := hstepGrowth p m stM hk
          calc (revQuantStep lvl x b φ pol probe p m stM).length
              ≤ stM.length + (2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr := hg
            _ ≤ 3 + m * ((2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr) +
                  (2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr := Nat.add_le_add_right hm1 _
            _ = 3 + (m + 1) * ((2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr) := by ring
    have hpow : 1 ≤ (p.length + 1) ^ capK := Nat.one_le_pow _ _ (by omega)
    have hnb : n ≤ cb * (p.length + 1) ^ kb := Nat.le_trans hn (hcb p)
    calc ((List.range n).foldl (fun st j => revQuantStep lvl x b φ pol probe p j st) (pairWord [false] [])).length
        ≤ 3 + n * ((2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr) := hind n hn
      _ ≤ 3 * (p.length + 1) ^ capK +
            (cb * (p.length + 1) ^ kb) * ((2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr) := by
          have := Nat.mul_le_mul_right ((2 * Cw + Cpr + 6) * (p.length + 1) ^ max Kw Kpr) hnb
          omega
      _ = 3 * (p.length + 1) ^ capK +
            cb * (2 * Cw + Cpr + 6) * ((p.length + 1) ^ kb * (p.length + 1) ^ max Kw Kpr) := by ring
      _ = capC * (p.length + 1) ^ capK := by
          rw [← Nat.pow_add]; dsimp only [capC, capK]; ring
  exact inBM_FP_SigmaP_loop_capped cb kb capC capK hbCore hcb hinit hinitLen hstep hsafe

private theorem revQuantLoop_sound (lvl x : Nat) (b : NumTerm) (φ : SOFormula) (pol : Bool)
    (probe : Word → Word) (u rawIn : Word) (P : Word → Prop)
    (hprobe : ∀ m : Nat, m < b.eval (numEnvOf u) (strEnvOf u) →
      let pr := probe (pairWord (pairWord u rawIn) (List.replicate m true))
      checkWitD lvl pol (updateEnv (numEnvOf u) x m) (strEnvOf u) φ (fstWord pr) = true ∨
      P (sndWord pr)) :
    let out := revQuantLoop lvl x b φ pol probe (pairWord u rawIn)
    (fstWord out = [true] ∧ P (sndWord out)) ∨
    (fstWord out = [false] ∧
      checkWitDVec x (checkWitD lvl pol · · φ) (numEnvOf u) (strEnvOf u) 0
        (b.eval (numEnvOf u) (strEnvOf u)) (sndWord out) = true) := by
  let B := b.eval (numEnvOf u) (strEnvOf u)
  let p := pairWord u rawIn
  have hinv : ∀ j : Nat, j ≤ B →
      let st := (List.range j).foldl (fun st j => revQuantStep lvl x b φ pol probe p j st)
        (pairWord [false] [])
      (fstWord st = [true] ∧ P (sndWord st)) ∨
      (fstWord st = [false] ∧
        checkWitDVec x (checkWitD lvl pol · · φ) (numEnvOf u) (strEnvOf u) (B - j) j (sndWord st) = true) := by
    intro j hj
    induction j with
    | zero =>
        right
        rw [List.range_zero, List.foldl_nil, fstWord_pairWord, sndWord_pairWord, Nat.sub_zero]
        exact ⟨rfl, checkWitDVec_empty_true⟩
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (List.range k).foldl (fun st j => revQuantStep lvl x b φ pol probe p j st)
          (pairWord [false] [])
        rcases ih (Nat.le_of_succ_le hj) with ⟨hf, hp⟩ | ⟨hf, hvec⟩
        · left
          dsimp only [revQuantStep]
          simp only [hf, ↓reduceIte]
          exact ⟨trivial, hp⟩
        · have hnf : ¬ fstWord st = [true] := by simp [hf]
          dsimp only [revQuantStep]
          simp only [hnf, ↓reduceIte]
          dsimp only [p] at *
          rw [fstWord_pairWord]
          have hdrop : (List.replicate (b.eval (numEnvOf u) (strEnvOf u)) true).drop (k + 1) =
              List.replicate (B - (k + 1)) true := List.drop_replicate
          have hklt : B - (k + 1) < B := by omega
          have hpr := hprobe (B - (k + 1)) hklt
          rw [hdrop]
          by_cases hc : checkWitD lvl pol (updateEnv (numEnvOf u) x (B - (k + 1))) (strEnvOf u) φ
              (fstWord (probe (pairWord (pairWord u rawIn) (List.replicate (B - (k + 1)) true)))) = true
          · have hc' : checkWitD lvl pol
                (numEnvOf (updNumEnv x (List.replicate (B - (k + 1)) true) u))
                (strEnvOf (updNumEnv x (List.replicate (B - (k + 1)) true) u)) φ
                (fstWord (probe (pairWord (pairWord u rawIn) (List.replicate (B - (k + 1)) true)))) = true := by
              simpa [numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate] using hc
            simp only [hc', ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
            right
            refine ⟨trivial, ?_⟩
            have hidx : (B - (k + 1)) + 1 = B - k := by omega
            rw [← hidx] at hvec
            exact checkWitDVec_cons_true hc hvec
          · have hcf : checkWitD lvl pol
                (numEnvOf (updNumEnv x (List.replicate (B - (k + 1)) true) u))
                (strEnvOf (updNumEnv x (List.replicate (B - (k + 1)) true) u)) φ
                (fstWord (probe (pairWord (pairWord u rawIn) (List.replicate (B - (k + 1)) true)))) = false := by
              rw [numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate]
              exact Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
            left
            exact ⟨trivial, hpr.elim (fun ht => absurd ht hc) id⟩
  simpa [revQuantLoop, B, p] using hinv B le_rfl

/-- Bounded universal right rule (`Γ ⊢ bAll x b φ :: Δ` from `.s0 (.lt (.var z) b) :: Γ ⊢ φ[x:=z] :: Δ`). -/
def extract_bAllR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x z : Nat) (b : NumTerm) (φ : SOFormula)
    (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b.maxVar < z ∧ φ.maxNumVar < z ∧
      (∀ γ ∈ Γ, γ.maxNumVar < z) ∧ (∀ δ ∈ Δ, δ.maxNumVar < z))
    (ext : ViExtractor lvl L (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ)) :
    ViExtractor lvl L Γ (.bAll x b φ :: Δ) := by
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  have hSs0 : isStrictSigmaD lvl (.s0 (.lt (.var z) b)) = false := by simp [isStrictSigmaD]
  by_cases hP : isStrictPiD lvl (.bAll x b φ) = true
  · have hD : IsDeltaB (lvl + 1) (.bAll x b φ) = false := by
      simp [isStrictPiD] at hP; simp [IsDeltaB, hP.2]
    have hPz : isStrictPiD lvl (φ.substNum x (.var z)) = true := by
      simpa [isStrictPiD_substNum, isStrictPiD_bAll] using hP
    have hadapt := extract_adaptRightNeg (φ.substNum x (.var z)) ext
    have hfn : InBM_FP_SigmaP lvl (fun p =>
        let u := fstWord p
        let rawIn := sndWord p
        let wit := getSlot glen rawIn
        let uZ := updNumEnv z (fstWord wit) u
        let subWit := sndWord wit
        removeAtSlot dlen (hadapt.1 (pairWord uZ (pairWord subWit (removeAtSlot glen rawIn))))) := by
      have huZ : InBM_FP_SigmaP lvl (fun p =>
          updNumEnv z (fstWord (getSlot glen (sndWord p))) (fstWord p)) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_updNumEnv z (core_fst_of (core_getSlot glen core_snd)) core_fst)
      have hrest : InBM_FP_SigmaP lvl (fun p =>
          pairWord (sndWord (getSlot glen (sndWord p))) (removeAtSlot glen (sndWord p))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_snd_of (core_getSlot glen core_snd)) (core_removeAtSlot glen core_snd))
      exact inBM_FP_SigmaP_removeAtSlot dlen
        (inBM_FP_SigmaP_comp hadapt.2.1 (inBM_FP_SigmaP_pair huZ hrest))
    refine ⟨_, hfn, ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
    rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
    have hSlot := hIn.1
    rw [checkWitD.eq_def] at hSlot
    simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSlot
    have hZlen := satSOLenCtx_updNumEnv (fstWord (getSlot glen rawIn)) u hLen hfresh.1
    have hInZ : AllWitCheck lvl (numEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u))
        (strEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u))
        (inSlotsD lvl (.s0 (.lt (.var z) b) :: Γ) Δ) (removeAtSlot glen rawIn) = true := by
      dsimp only [inSlotsD]
      simp only [List.filterMap_cons, inLeftSlotD, hSs0, Bool.false_eq_true, ↓reduceIte,
        numEnvOf_updNumEnv, strEnvOf_updNumEnv]
      change AllWitCheck lvl (updateEnv (numEnvOf u) z (fstWord (getSlot glen rawIn)).length)
        (strEnvOf u) (inSlotsD lvl Γ Δ) (removeAtSlot glen rawIn) = true
      rw [allWitCheck_updateNum_fresh _ z _ _ _ _ _
        (maxNumVar_lt_of_mem_inSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)]
      exact hIn.2
    have hSub : checkWitD lvl false (numEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u))
        (strEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u))
        (φ.substNum x (.var z)) (sndWord (getSlot glen rawIn)) = true := by
      simp only [numEnvOf_updNumEnv, strEnvOf_updNumEnv]
      rw [checkWitD_substVar_fresh false hfresh.2.2.1]
      exact hSlot.2
    have hout := hadapt.2.2 _ (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn) hZlen hInZ hSub
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons, outLeftSlotD, outRightSlotD, hSs0, hP, Bool.false_eq_true,
      ↓reduceIte] at hout ⊢
    have hs0sat : satSO (numEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u))
        (strEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u)) (.s0 (.lt (.var z) b)) := by
      simp only [satSO, satSigmaB0, numEnvOf_updNumEnv, strEnvOf_updNumEnv]
      rw [SecondOrderPSpaceExpArith.eval_update_fresh z _ _ _ b hfresh.2.1]
      simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hSlot.1.2
    have hdrop := existsWitCheck_dropIfInvalid lvl
      (numEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u))
      (strEnvOf (updNumEnv z (fstWord (getSlot glen rawIn)) u))
      (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
      (false, .s0 (.lt (.var z) b)) _
      (checkWitD_s0_contra_false lvl _ _ hs0sat _) hout
    simp only [numEnvOf_updNumEnv, strEnvOf_updNumEnv] at hdrop
    change ExistsWitCheck lvl (updateEnv (numEnvOf u) z (fstWord (getSlot glen rawIn)).length)
      (strEnvOf u) (outSlotsD lvl Γ Δ) _ = true at hdrop
    rw [existsWitCheck_updateNum_fresh _ z _ _ _ _ _
      (maxNumVar_lt_of_mem_outSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)] at hdrop
    exact hdrop
  · have hPf : isStrictPiD lvl (.bAll x b φ) = false := Bool.eq_false_iff.mpr hP
    have hPz : isStrictPiD lvl (φ.substNum x (.var z)) = false := by
      simpa [isStrictPiD_substNum, isStrictPiD_bAll] using hPf
    have hadapt := extract_adaptLeftPos (.s0 (.lt (.var z) b)) ext
    let slots := (true, φ.substNum x (.var z)) :: outSlotsD lvl Γ Δ
    let probe : Word → Word := fun q =>
      let p := fstWord q
      let u := fstWord p
      let rawIn := sndWord p
      let mU := sndWord q
      let uZ := updNumEnv z mU u
      let cOut := canonizeOutSlots lvl uZ slots (hadapt.1 (pairWord uZ (pairWord [] rawIn)))
      pairWord (getSlot 0 cOut) (removeAtSlot 0 cOut)
    have hprobe : InBM_FP_SigmaP lvl probe := by
      have huZ : InBM_FP_SigmaP lvl (fun q => updNumEnv z (sndWord q) (fstWord (fstWord q))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP (core_updNumEnv z core_snd (core_fst_of core_fst))
      have hrawIn : InBM_FP_SigmaP lvl (fun q => sndWord (fstWord q)) :=
        corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_fst)
      have hcall := inBM_FP_SigmaP_comp hadapt.2.1
        (inBM_FP_SigmaP_pair huZ (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) hrawIn))
      have hcOut : InBM_FP_SigmaP lvl (fun q =>
          canonizeOutSlots lvl (updNumEnv z (sndWord q) (fstWord (fstWord q))) slots
            (hadapt.1 (pairWord (updNumEnv z (sndWord q) (fstWord (fstWord q)))
              (pairWord [] (sndWord (fstWord q)))))) :=
        (inBM_FP_SigmaP_comp (canonizeOutSlots_inBM_FP_SigmaP lvl slots)
          (inBM_FP_SigmaP_pair huZ hcall)).of_eq fun q => by simp only [fstWord_pairWord, sndWord_pairWord]
      exact inBM_FP_SigmaP_pair
        (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) hcOut)
        (inBM_FP_SigmaP_removeAtSlot 0 hcOut)
    have hloop := revQuantLoop_inBM_FP_SigmaP lvl x b φ true hprobe
    have hfn : InBM_FP_SigmaP lvl (fun p =>
        let res := revQuantLoop lvl x b φ true probe p
        if fstWord res = [true] then pairWord [] (sndWord res)
        else pairWord (if IsDeltaB (lvl + 1) (.bAll x b φ) then [] else sndWord res) []) := by
      have hcond := inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_fst hloop) (inBM_FP_SigmaP_const [true])
      have hT := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_snd hloop)
      have hFslot : InBM_FP_SigmaP lvl (fun p =>
          if IsDeltaB (lvl + 1) (.bAll x b φ) then [] else sndWord (revQuantLoop lvl x b φ true probe p)) := by
        by_cases hD : IsDeltaB (lvl + 1) (.bAll x b φ) = true
        · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]; exact inBM_FP_SigmaP_snd hloop
      have hF := inBM_FP_SigmaP_pair hFslot (inBM_FP_SigmaP_const [])
      exact (inBM_FP_SigmaP_ite hcond hT hF).of_eq fun p => by simp only [decide_eq_true_eq]
    refine ⟨_, hfn, ?_⟩
    intro u rawIn hLen hIn
    have hpr : ∀ m : Nat, m < b.eval (numEnvOf u) (strEnvOf u) →
        let pr := probe (pairWord (pairWord u rawIn) (List.replicate m true))
        checkWitD lvl true (updateEnv (numEnvOf u) x m) (strEnvOf u) φ (fstWord pr) = true ∨
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) (outSlotsD lvl Γ Δ) (sndWord pr) = true := by
      intro m hm
      dsimp only [probe]
      simp only [fstWord_pairWord, sndWord_pairWord]
      let uZ := updNumEnv z (List.replicate m true) u
      have hZlen := satSOLenCtx_updNumEnv (List.replicate m true) u hLen hfresh.1
      have hInZ : AllWitCheck lvl (numEnvOf uZ) (strEnvOf uZ)
          (inSlotsD lvl Γ (φ.substNum x (.var z) :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hPf, hPz, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        simp only [uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv]
        change AllWitCheck lvl (updateEnv (numEnvOf u) z (List.replicate m true).length)
          (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true
        rw [allWitCheck_updateNum_fresh _ z _ _ _ _ _
          (maxNumVar_lt_of_mem_inSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)]
        exact hIn
      have hs0 : checkWitD lvl true (numEnvOf uZ) (strEnvOf uZ) (.s0 (.lt (.var z) b)) [] = true := by
        rw [checkWitD.eq_def]
        simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, decide_true,
          Bool.true_and]
        refine (evalSOBool_iff_satSO (.s0 (.lt (.var z) b)) _ _).mpr ?_
        simp only [satSO, satSigmaB0, uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate]
        rw [SecondOrderPSpaceExpArith.eval_update_fresh z _ _ _ b hfresh.2.1]
        simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hm
      have hout := hadapt.2.2 uZ [] rawIn hZlen hInZ hs0
      have hout' : ExistsWitCheck lvl (numEnvOf uZ) (strEnvOf uZ) slots
          (hadapt.1 (pairWord uZ (pairWord [] rawIn))) = true := by
        dsimp only [outSlotsD] at hout
        simpa only [slots, List.filterMap_cons, outRightSlotD, hPz, Bool.false_eq_true,
          ↓reduceIte, List.cons_append, outSlotsD] using hout
      have hcan := existsWitCheck_canonizeOutSlots_of_true lvl uZ slots _ hout'
      dsimp only [slots, ExistsWitCheck] at hcan
      rw [existsWitCheckFrom_cons, Bool.or_eq_true] at hcan
      rcases hcan with h0 | hrest
      · left
        have h0' : checkWitD lvl true (numEnvOf uZ) (strEnvOf uZ) (φ.substNum x (.var z))
            (getSlot 0 (canonizeOutSlots lvl uZ slots (hadapt.1 (pairWord uZ (pairWord [] rawIn))))) = true := h0
        simp only [uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate] at h0'
        rw [checkWitD_substVar_fresh true hfresh.2.2.1] at h0'
        exact h0'
      · right
        have hrest' : ExistsWitCheck lvl (numEnvOf uZ) (strEnvOf uZ) (outSlotsD lvl Γ Δ)
            (removeAtSlot 0 (canonizeOutSlots lvl uZ slots (hadapt.1 (pairWord uZ (pairWord [] rawIn))))) = true := by
          dsimp only [ExistsWitCheck]
          simp only [removeAtSlot, packAppend, dropSlots]
          rw [← existsWitCheckFrom_shift]
          exact hrest
        simp only [uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv] at hrest'
        rw [existsWitCheck_updateNum_fresh _ z _ _ _ _ _
          (maxNumVar_lt_of_mem_outSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)] at hrest'
        exact hrest'
    have hres := revQuantLoop_sound lvl x b φ true probe u rawIn
      (fun w => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) (outSlotsD lvl Γ Δ) w = true) hpr
    dsimp only [outSlotsD]
    simp only [List.filterMap_cons, outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
    rcases hres with ⟨hf, hside⟩ | ⟨hf, hvec⟩
    · simp only [hf, ↓reduceIte]
      dsimp only [ExistsWitCheck]
      rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, sndWord_pairWord, Bool.or_eq_true]
      exact Or.inr hside
    · have hnf : ¬ fstWord (revQuantLoop lvl x b φ true probe (pairWord u rawIn)) = [true] := by
        simp [hf]
      simp only [hnf, ↓reduceIte]
      dsimp only [ExistsWitCheck]
      rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, Bool.or_eq_true]
      left
      by_cases hD : IsDeltaB (lvl + 1) (.bAll x b φ) = true
      · simp only [hD, ↓reduceIte]
        have hall : satSO (numEnvOf u) (strEnvOf u) (.bAll x b φ) := by
          intro k hk
          have hwk := checkWitDVec_getSlot (idx := 0)
            (rem := b.eval (numEnvOf u) (strEnvOf u)) hvec (Nat.zero_le k) (by omega)
          exact checkWitD_sound lvl φ true _ _ _ hwk
        rw [checkWitD.eq_def]
        simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
        exact (evalSOBool_iff_satSO (.bAll x b φ) _ _).mpr hall
      · simp only [hD, Bool.false_eq_true, ↓reduceIte]
        rw [checkWitD.eq_def]
        simp only [hD, Bool.false_eq_true, ↓reduceIte]
        exact hvec

/-- Bounded existential left rule (`bEx x b φ :: Γ ⊢ Δ` from `.s0 (.lt (.var z) b) :: φ[x:=z] :: Γ ⊢ Δ`). -/
def extract_bExL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x z : Nat) (b : NumTerm) (φ : SOFormula)
    (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b.maxVar < z ∧ φ.maxNumVar < z ∧
      (∀ γ ∈ Γ, γ.maxNumVar < z) ∧ (∀ δ ∈ Δ, δ.maxNumVar < z))
    (ext : ViExtractor lvl L (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ) :
    ViExtractor lvl L (.bEx x b φ :: Γ) Δ := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  have hSs0 : isStrictSigmaD lvl (.s0 (.lt (.var z) b)) = false := by simp [isStrictSigmaD]
  have hadapt := extract_adaptLeftPos (.s0 (.lt (.var z) b)) ext
  by_cases hS : isStrictSigmaD lvl (.bEx x b φ) = true
  · have hD : IsDeltaB (lvl + 1) (.bEx x b φ) = false := by
      simp [isStrictSigmaD] at hS; simp [IsDeltaB, hS.2]
    have hSz : isStrictSigmaD lvl (φ.substNum x (.var z)) = true := by
      simpa [isStrictSigmaD_substNum, isStrictSigmaD_bEx] using hS
    have hfn : InBM_FP_SigmaP lvl (fun p =>
        let u := fstWord p
        let rawIn := sndWord p
        let wit := fstWord rawIn
        let uZ := updNumEnv z (fstWord wit) u
        let subWit := sndWord wit
        hadapt.1 (pairWord uZ (pairWord [] (pairWord subWit (sndWord rawIn))))) := by
      have huZ : InBM_FP_SigmaP lvl (fun p =>
          updNumEnv z (fstWord (fstWord (sndWord p))) (fstWord p)) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_updNumEnv z (core_fst_of (core_fst_of core_snd)) core_fst)
      have hrest : InBM_FP_SigmaP lvl (fun p =>
          pairWord [] (pairWord (sndWord (fstWord (sndWord p))) (sndWord (sndWord p)))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_const [])
            (core_pair (core_snd_of (core_fst_of core_snd)) (core_snd_of core_snd)))
      exact inBM_FP_SigmaP_comp hadapt.2.1 (inBM_FP_SigmaP_pair huZ hrest)
    refine ⟨_, hfn, ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
    dsimp only [AllWitCheck] at hIn
    rw [allWitCheckFrom_cons, Bool.and_eq_true, allWitCheckFrom_shift] at hIn
    have hSlot := hIn.1
    rw [checkWitD.eq_def] at hSlot
    simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSlot
    have hZlen := satSOLenCtx_updNumEnv (fstWord (getSlot 0 rawIn)) u hLen hfresh.1
    have hInZ : AllWitCheck lvl (numEnvOf (updNumEnv z (fstWord (fstWord rawIn)) u))
        (strEnvOf (updNumEnv z (fstWord (fstWord rawIn)) u))
        (inSlotsD lvl (φ.substNum x (.var z) :: Γ) Δ)
        (pairWord (sndWord (fstWord rawIn)) (sndWord rawIn)) = true := by
      dsimp only [inSlotsD]
      simp only [List.filterMap_cons, inLeftSlotD, hSz, ↓reduceIte, List.cons_append]
      dsimp only [AllWitCheck]
      rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
        Bool.and_eq_true]
      simp only [numEnvOf_updNumEnv, strEnvOf_updNumEnv]
      refine ⟨?_, ?_⟩
      · rw [checkWitD_substVar_fresh true hfresh.2.2.1]
        simpa [getSlot] using hSlot.2
      · change AllWitCheck lvl (updateEnv (numEnvOf u) z (fstWord (fstWord rawIn)).length)
          (strEnvOf u) (inSlotsD lvl Γ Δ) (sndWord rawIn) = true
        rw [allWitCheck_updateNum_fresh _ z _ _ _ _ _
          (maxNumVar_lt_of_mem_inSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)]
        exact hIn.2
    have hs0 : checkWitD lvl true (numEnvOf (updNumEnv z (fstWord (fstWord rawIn)) u))
        (strEnvOf (updNumEnv z (fstWord (fstWord rawIn)) u)) (.s0 (.lt (.var z) b)) [] = true := by
      rw [checkWitD.eq_def]
      simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, decide_true,
        Bool.true_and]
      refine (evalSOBool_iff_satSO (.s0 (.lt (.var z) b)) _ _).mpr ?_
      simp only [satSO, satSigmaB0, numEnvOf_updNumEnv, strEnvOf_updNumEnv]
      rw [SecondOrderPSpaceExpArith.eval_update_fresh z _ _ _ b hfresh.2.1]
      simpa [getSlot, NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hSlot.1.2
    have hout := hadapt.2.2 _ [] _ hZlen hInZ hs0
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons, outLeftSlotD, hS, hSz, Bool.false_eq_true, ↓reduceIte] at hout ⊢
    simp only [numEnvOf_updNumEnv, strEnvOf_updNumEnv] at hout
    change ExistsWitCheck lvl (updateEnv (numEnvOf u) z (fstWord (getSlot 0 rawIn)).length)
      (strEnvOf u) (outSlotsD lvl Γ Δ) _ = true at hout
    rw [existsWitCheck_updateNum_fresh _ z _ _ _ _ _
      (maxNumVar_lt_of_mem_outSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)] at hout
    exact hout
  · have hSf : isStrictSigmaD lvl (.bEx x b φ) = false := Bool.eq_false_iff.mpr hS
    have hSz : isStrictSigmaD lvl (φ.substNum x (.var z)) = false := by
      simpa [isStrictSigmaD_substNum, isStrictSigmaD_bEx] using hSf
    let slots := Δ.filterMap (outRightSlotD lvl) ++
      (false, φ.substNum x (.var z)) :: Γ.filterMap (outLeftSlotD lvl)
    let probe : Word → Word := fun q =>
      let p := fstWord q
      let u := fstWord p
      let rawIn := sndWord p
      let mU := sndWord q
      let uZ := updNumEnv z mU u
      let cOut := canonizeOutSlots lvl uZ slots (hadapt.1 (pairWord uZ (pairWord [] rawIn)))
      pairWord (getSlot dlen cOut) (removeAtSlot dlen cOut)
    have hprobe : InBM_FP_SigmaP lvl probe := by
      have huZ : InBM_FP_SigmaP lvl (fun q => updNumEnv z (sndWord q) (fstWord (fstWord q))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP (core_updNumEnv z core_snd (core_fst_of core_fst))
      have hrawIn : InBM_FP_SigmaP lvl (fun q => sndWord (fstWord q)) :=
        corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_fst)
      have hcall := inBM_FP_SigmaP_comp hadapt.2.1
        (inBM_FP_SigmaP_pair huZ (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) hrawIn))
      have hcOut : InBM_FP_SigmaP lvl (fun q =>
          canonizeOutSlots lvl (updNumEnv z (sndWord q) (fstWord (fstWord q))) slots
            (hadapt.1 (pairWord (updNumEnv z (sndWord q) (fstWord (fstWord q)))
              (pairWord [] (sndWord (fstWord q)))))) :=
        (inBM_FP_SigmaP_comp (canonizeOutSlots_inBM_FP_SigmaP lvl slots)
          (inBM_FP_SigmaP_pair huZ hcall)).of_eq fun q => by simp only [fstWord_pairWord, sndWord_pairWord]
      exact inBM_FP_SigmaP_pair
        (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) hcOut)
        (inBM_FP_SigmaP_removeAtSlot dlen hcOut)
    have hloop := revQuantLoop_inBM_FP_SigmaP lvl x b φ false hprobe
    have hfn : InBM_FP_SigmaP lvl (fun p =>
        let res := revQuantLoop lvl x b φ false probe p
        if fstWord res = [true] then insertAtSlot dlen [] (sndWord res)
        else insertAtSlot dlen (if IsDeltaB (lvl + 1) (.bEx x b φ) then [] else sndWord res) []) := by
      have hcond := inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_fst hloop) (inBM_FP_SigmaP_const [true])
      have hT := inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_snd hloop)
      have hFslot : InBM_FP_SigmaP lvl (fun p =>
          if IsDeltaB (lvl + 1) (.bEx x b φ) then [] else sndWord (revQuantLoop lvl x b φ false probe p)) := by
        by_cases hD : IsDeltaB (lvl + 1) (.bEx x b φ) = true
        · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]; exact inBM_FP_SigmaP_snd hloop
      have hF := inBM_FP_SigmaP_insertAtSlot dlen hFslot (inBM_FP_SigmaP_const [])
      exact (inBM_FP_SigmaP_ite hcond hT hF).of_eq fun p => by simp only [decide_eq_true_eq]
    refine ⟨_, hfn, ?_⟩
    intro u rawIn hLen hIn
    have hpr : ∀ m : Nat, m < b.eval (numEnvOf u) (strEnvOf u) →
        let pr := probe (pairWord (pairWord u rawIn) (List.replicate m true))
        checkWitD lvl false (updateEnv (numEnvOf u) x m) (strEnvOf u) φ (fstWord pr) = true ∨
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) (outSlotsD lvl Γ Δ) (sndWord pr) = true := by
      intro m hm
      dsimp only [probe]
      simp only [fstWord_pairWord, sndWord_pairWord]
      let uZ := updNumEnv z (List.replicate m true) u
      have hZlen := satSOLenCtx_updNumEnv (List.replicate m true) u hLen hfresh.1
      have hInZ : AllWitCheck lvl (numEnvOf uZ) (strEnvOf uZ)
          (inSlotsD lvl (φ.substNum x (.var z) :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSf, hSz, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        simp only [uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv]
        change AllWitCheck lvl (updateEnv (numEnvOf u) z (List.replicate m true).length)
          (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true
        rw [allWitCheck_updateNum_fresh _ z _ _ _ _ _
          (maxNumVar_lt_of_mem_inSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)]
        exact hIn
      have hs0 : checkWitD lvl true (numEnvOf uZ) (strEnvOf uZ) (.s0 (.lt (.var z) b)) [] = true := by
        rw [checkWitD.eq_def]
        simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, decide_true,
          Bool.true_and]
        refine (evalSOBool_iff_satSO (.s0 (.lt (.var z) b)) _ _).mpr ?_
        simp only [satSO, satSigmaB0, uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate]
        rw [SecondOrderPSpaceExpArith.eval_update_fresh z _ _ _ b hfresh.2.1]
        simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hm
      have hout := hadapt.2.2 uZ [] rawIn hZlen hInZ hs0
      have hout' : ExistsWitCheck lvl (numEnvOf uZ) (strEnvOf uZ) slots
          (hadapt.1 (pairWord uZ (pairWord [] rawIn))) = true := by
        dsimp only [outSlotsD] at hout
        simpa only [slots, List.filterMap_cons, outLeftSlotD, hSz, Bool.false_eq_true, ↓reduceIte] using hout
      have hcan := existsWitCheck_canonizeOutSlots_of_true lvl uZ slots _ hout'
      dsimp only [slots] at hcan
      rw [existsWitCheck_splitAt, Bool.or_eq_true] at hcan
      rcases hcan with hd | hrest
      · left
        have hd' : checkWitD lvl false (numEnvOf uZ) (strEnvOf uZ) (φ.substNum x (.var z))
            (getSlot dlen (canonizeOutSlots lvl uZ slots (hadapt.1 (pairWord uZ (pairWord [] rawIn))))) = true := hd
        simp only [uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate] at hd'
        rw [checkWitD_substVar_fresh false hfresh.2.2.1] at hd'
        exact hd'
      · right
        simp only [uZ, numEnvOf_updNumEnv, strEnvOf_updNumEnv] at hrest
        change ExistsWitCheck lvl (updateEnv (numEnvOf u) z (List.replicate m true).length)
          (strEnvOf u) (outSlotsD lvl Γ Δ) _ = true at hrest
        rw [existsWitCheck_updateNum_fresh _ z _ _ _ _ _
          (maxNumVar_lt_of_mem_outSlotsD hfresh.2.2.2.1 hfresh.2.2.2.2)] at hrest
        exact hrest
    have hres := revQuantLoop_sound lvl x b φ false probe u rawIn
      (fun w => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) (outSlotsD lvl Γ Δ) w = true) hpr
    dsimp only [outSlotsD]
    simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte]
    rcases hres with ⟨hf, hside⟩ | ⟨hf, hvec⟩
    · simp only [hf, ↓reduceIte]
      exact existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .bEx x b φ) [] (sndWord (revQuantLoop lvl x b φ false probe (pairWord u rawIn))) hside
    · have hnf : ¬ fstWord (revQuantLoop lvl x b φ false probe (pairWord u rawIn)) = [true] := by
        simp [hf]
      simp only [hnf, ↓reduceIte]
      refine existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .bEx x b φ) _ [] ?_
      by_cases hD : IsDeltaB (lvl + 1) (.bEx x b φ) = true
      · simp only [hD, ↓reduceIte]
        have hnex : ¬ satSO (numEnvOf u) (strEnvOf u) (.bEx x b φ) := by
          intro ⟨k, hk, hsat⟩
          have hwk := checkWitDVec_getSlot (idx := 0)
            (rem := b.eval (numEnvOf u) (strEnvOf u)) hvec (Nat.zero_le k) (by omega)
          exact (checkWitD_sound lvl φ false _ _ _ hwk) hsat
        rw [checkWitD.eq_def]
        simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
        by_contra ht
        exact hnex ((evalSOBool_iff_satSO (.bEx x b φ) _ _).mp (Bool.eq_true_of_not_eq_false ht))
      · simp only [hD, Bool.false_eq_true, ↓reduceIte]
        rw [checkWitD.eq_def]
        simp only [hD, Bool.false_eq_true, ↓reduceIte]
        exact hvec

private def extract_exStrWrap {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (φ φ' : SOFormula)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (hP' : isStrictPiD lvl φ' = isStrictPiD lvl φ)
    (strFn : Word → Word) (hstrFn : CorePolyTimeFn strFn)
    (hLenOk : ∀ u, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      (strFn u).length = t.eval (numEnvOf u) (strEnvOf u))
    (hWitOk : ∀ u w, checkWitD lvl true (numEnvOf u) (strEnvOf u) φ' w = true →
      checkWitD lvl true (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u)) φ w = true)
    (hSatOk : ∀ u, satSO (numEnvOf u) (strEnvOf u) φ' →
      satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u)) φ)
    (ext : ViExtractor lvl L Γ (φ' :: Δ)) :
    ViExtractor lvl L Γ (.exStr Y t φ :: Δ) := by
  have hPm : isStrictPiD lvl (.exStr Y t φ) = false := isStrictPiD_exStr_false lvl Y t φ
  have hPinner : isStrictPiD lvl φ = false := by
    have hSm : IsSigmaB (lvl + 1) (.exStr Y t φ) = true := by
      by_cases hs : IsSigmaB (lvl + 1) (.exStr Y t φ) = true
      · exact hs
      · have hp : IsPiB (lvl + 1) (.exStr Y t φ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hmain
          exact hmain.resolve_left hs
        exact isSigmaB_mono (Nat.le_succ lvl) (.exStr Y t φ) (by simpa [isPiB_succ_exStr] using hp)
    have hsφ : IsSigmaB (lvl + 1) φ = true := by simpa [isSigmaB_succ_exStr] using hSm
    simp [isStrictPiD, hsφ]
  have hPφ' : isStrictPiD lvl φ' = false := hP'.trans hPinner
  have hslot0 : InBM_FP_SigmaP lvl (fun p =>
      if IsDeltaB (lvl + 1) (.exStr Y t φ) then []
      else pairWord (strFn (fstWord p)) (fstWord (ext.fn p))) := by
    by_cases hD : IsDeltaB (lvl + 1) (.exStr Y t φ) = true
    · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
    · simp only [hD, Bool.false_eq_true, ↓reduceIte]
      exact inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP (core_comp hstrFn core_fst))
        (inBM_FP_SigmaP_fst ext.poly)
  refine ⟨fun p =>
      pairWord
        (if IsDeltaB (lvl + 1) (.exStr Y t φ) then []
         else pairWord (strFn (fstWord p)) (fstWord (ext.fn p)))
        (sndWord (ext.fn p)),
    inBM_FP_SigmaP_pair hslot0 (inBM_FP_SigmaP_snd ext.poly),
    ?_⟩
  intro u rawIn hLen hIn
  simp only [fstWord_pairWord]
  have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ' :: Δ)) rawIn = true := by
    dsimp only [inSlotsD] at hIn ⊢
    simpa [List.filterMap_cons, inRightSlotD, hPm, hPφ'] using hIn
  have hout := ext.sound u rawIn hLen hIn'
  dsimp only [outSlotsD] at hout ⊢
  simp only [List.filterMap_cons, outRightSlotD, hPm, hPφ', Bool.false_eq_true, ↓reduceIte,
    List.cons_append] at hout ⊢
  dsimp only [ExistsWitCheck] at hout ⊢
  rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift,
    sndWord_pairWord, Bool.or_eq_true]
  rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, Bool.or_eq_true] at hout
  rcases hout with h0 | hrest
  · left
    by_cases hD : IsDeltaB (lvl + 1) (.exStr Y t φ) = true
    · simp only [hD, ↓reduceIte]
      have hsat' : satSO (numEnvOf u) (strEnvOf u) φ' :=
        checkWitD_sound lvl φ' true (numEnvOf u) (strEnvOf u) _ h0
      have hsatEx : satSO (numEnvOf u) (strEnvOf u) (.exStr Y t φ) :=
        ⟨strFn u, hLenOk u hLen, hSatOk u hsat'⟩
      rw [checkWitD.eq_def]
      simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
      exact (evalSOBool_iff_satSO (.exStr Y t φ) _ _).mpr hsatEx
    · simp only [hD, Bool.false_eq_true, ↓reduceIte]
      rw [checkWitD.eq_def]
      simp only [hD, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨trivial, hLenOk u hLen⟩, hWitOk u _ ?_⟩
      simpa [getSlot] using h0
  · right
    simpa [dropSlots] using hrest

private def extract_allStrWrap {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (φ φ' : SOFormula)
    (hmain : IsSigmaOrPiB (lvl + 1) (.allStr Y t φ) = true)
    (hS' : isStrictSigmaD lvl φ' = isStrictSigmaD lvl φ)
    (strFn : Word → Word) (hstrFn : CorePolyTimeFn strFn)
    (hLenOk : ∀ u, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      (strFn u).length = t.eval (numEnvOf u) (strEnvOf u))
    (hWitOk : ∀ u w, checkWitD lvl false (numEnvOf u) (strEnvOf u) φ' w = true →
      checkWitD lvl false (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u)) φ w = true)
    (hNSatOk : ∀ u, ¬ satSO (numEnvOf u) (strEnvOf u) φ' →
      ¬ satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u)) φ)
    (ext : ViExtractor lvl L (φ' :: Γ) Δ) :
    ViExtractor lvl L (.allStr Y t φ :: Γ) Δ := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  have hSm : isStrictSigmaD lvl (.allStr Y t φ) = false := isStrictSigmaD_allStr_false lvl Y t φ
  have hSinner : isStrictSigmaD lvl φ = false := by
    have hPm : IsPiB (lvl + 1) (.allStr Y t φ) = true := by
      by_cases hp : IsPiB (lvl + 1) (.allStr Y t φ) = true
      · exact hp
      · have hs : IsSigmaB (lvl + 1) (.allStr Y t φ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hmain
          exact hmain.resolve_right hp
        exact isPiB_mono (Nat.le_succ lvl) (.allStr Y t φ) (by simpa [isSigmaB_succ_allStr] using hs)
    have hpφ : IsPiB (lvl + 1) φ = true := by simpa [isPiB_succ_allStr] using hPm
    simp [isStrictSigmaD, hpφ]
  have hSφ' : isStrictSigmaD lvl φ' = false := hS'.trans hSinner
  have hslotD : InBM_FP_SigmaP lvl (fun p =>
      if IsDeltaB (lvl + 1) (.allStr Y t φ) then []
      else pairWord (strFn (fstWord p)) (getSlot dlen (ext.fn p))) := by
    by_cases hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = true
    · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
    · simp only [hD, Bool.false_eq_true, ↓reduceIte]
      exact inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP (core_comp hstrFn core_fst))
        (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) ext.poly)
  refine ⟨fun p =>
      insertAtSlot dlen
        (if IsDeltaB (lvl + 1) (.allStr Y t φ) then []
         else pairWord (strFn (fstWord p)) (getSlot dlen (ext.fn p)))
        (removeAtSlot dlen (ext.fn p)),
    inBM_FP_SigmaP_insertAtSlot dlen hslotD (inBM_FP_SigmaP_removeAtSlot dlen ext.poly),
    ?_⟩
  intro u rawIn hLen hIn
  simp only [fstWord_pairWord]
  have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ' :: Γ) Δ) rawIn = true := by
    dsimp only [inSlotsD] at hIn ⊢
    simpa [List.filterMap_cons, inLeftSlotD, hSm, hSφ'] using hIn
  have hout := ext.sound u rawIn hLen hIn'
  dsimp only [outSlotsD] at hout ⊢
  simp only [List.filterMap_cons, outLeftSlotD, hSm, hSφ', Bool.false_eq_true, ↓reduceIte] at hout ⊢
  rw [existsWitCheck_splitAt, Bool.or_eq_true] at hout
  rcases hout with hsub | hrest
  · refine existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
      (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
      (false, .allStr Y t φ) _ _ ?_
    by_cases hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = true
    · simp only [hD, ↓reduceIte]
      have hnsat' : ¬ satSO (numEnvOf u) (strEnvOf u) φ' :=
        checkWitD_sound lvl φ' false (numEnvOf u) (strEnvOf u) _ hsub
      have hnsatAll : ¬ satSO (numEnvOf u) (strEnvOf u) (.allStr Y t φ) := fun hall =>
        (hNSatOk u hnsat') (hall (strFn u) (hLenOk u hLen))
      rw [checkWitD.eq_def]
      simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
      by_contra ht
      exact hnsatAll ((evalSOBool_iff_satSO (.allStr Y t φ) _ _).mp (Bool.eq_true_of_not_eq_false ht))
    · simp only [hD, Bool.false_eq_true, ↓reduceIte]
      rw [checkWitD.eq_def]
      simp only [hD, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, hLenOk u hLen⟩, hWitOk u _ hsub⟩
  · exact existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
      (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
      (false, .allStr Y t φ) _ _ hrest

/-- Existential string right rule (`Γ ⊢ exStr Y t φ :: Δ` from `Γ ⊢ φ[Y:=F] :: Δ`). -/
def extract_exStrR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (φ : SOFormula) (F : SigmaB0StrDef) (hlen : F.lenTerm = t)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (ext : ViExtractor lvl L Γ (φ.substStr Y F :: Δ)) :
    ViExtractor lvl L Γ (.exStr Y t φ :: Δ) :=
  extract_exStrWrap Y t φ (φ.substStr Y F) hmain (isStrictPiD_substStr lvl Y F φ)
    (fun u => F.eval (numEnvOf u) (strEnvOf u))
    (core_strDef_eval F core_numEnvOf core_strEnvOf)
    (fun u _ => by rw [SigmaB0StrDef.eval_length, hlen])
    (fun u w hw => by rw [checkWitD_substStr] at hw; exact hw)
    (fun u hs => (satSO_substStr Y F φ (numEnvOf u) (strEnvOf u)).mp hs)
    ext

/-- Existential string renaming right rule (`Γ ⊢ exStr Y t φ :: Δ` from `Γ ⊢ φ.renameStr Y Z :: Δ`). -/
def extract_exStrRename {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hL : (Z, t) ∈ L) (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (ext : ViExtractor lvl L Γ (φ.renameStr Y Z :: Δ)) :
    ViExtractor lvl L Γ (.exStr Y t φ :: Δ) :=
  extract_exStrWrap Y t φ (φ.renameStr Y Z) hmain (isStrictPiD_renameStr lvl Y Z φ)
    (fun u => strEnvOf u Z)
    (core_strEnvOf Z)
    (fun u hLen => hLen (Z, t) hL)
    (fun u w hw => by rw [checkWitD_renameStr true Y Z φ hZφ] at hw; exact hw)
    (fun u hs => (satSO_renameStr Y Z φ (numEnvOf u) (strEnvOf u) hZφ).mp hs)
    ext

/-- Universal string left rule (`allStr Y t φ :: Γ ⊢ Δ` from `φ[Y:=F] :: Γ ⊢ Δ`). -/
def extract_allStrL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (φ : SOFormula) (F : SigmaB0StrDef) (hlen : F.lenTerm = t)
    (hmain : IsSigmaOrPiB (lvl + 1) (.allStr Y t φ) = true)
    (ext : ViExtractor lvl L (φ.substStr Y F :: Γ) Δ) :
    ViExtractor lvl L (.allStr Y t φ :: Γ) Δ :=
  extract_allStrWrap Y t φ (φ.substStr Y F) hmain (isStrictSigmaD_substStr lvl Y F φ)
    (fun u => F.eval (numEnvOf u) (strEnvOf u))
    (core_strDef_eval F core_numEnvOf core_strEnvOf)
    (fun u _ => by rw [SigmaB0StrDef.eval_length, hlen])
    (fun u w hw => by rw [checkWitD_substStr] at hw; exact hw)
    (fun u hs h => hs ((satSO_substStr Y F φ (numEnvOf u) (strEnvOf u)).mpr h))
    ext

/-- Universal string renaming left rule (`allStr Y t φ :: Γ ⊢ Δ` from `φ.renameStr Y Z :: Γ ⊢ Δ`). -/
def extract_allStrRename {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hL : (Z, t) ∈ L) (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false)
    (hmain : IsSigmaOrPiB (lvl + 1) (.allStr Y t φ) = true)
    (ext : ViExtractor lvl L (φ.renameStr Y Z :: Γ) Δ) :
    ViExtractor lvl L (.allStr Y t φ :: Γ) Δ :=
  extract_allStrWrap Y t φ (φ.renameStr Y Z) hmain (isStrictSigmaD_renameStr lvl Y Z φ)
    (fun u => strEnvOf u Z)
    (core_strEnvOf Z)
    (fun u hLen => hLen (Z, t) hL)
    (fun u w hw => by rw [checkWitD_renameStr false Y Z φ hZφ] at hw; exact hw)
    (fun u hs h => hs ((satSO_renameStr Y Z φ (numEnvOf u) (strEnvOf u) hZφ).mpr h))
    ext

/-- Existential string left rule (`exStr Y t φ :: Γ ⊢ Δ` from `(Z,t) :: L; φ.renameStr Y Z :: Γ ⊢ Δ`). -/
def extract_exStrL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZt : t.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false)
    (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
    (hZφ : Z = Y ∨ φ.hasStrVar Z = false)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (ext : ViExtractor lvl ((Z, t) :: L) (φ.renameStr Y Z :: Γ) Δ) :
    ViExtractor lvl L (.exStr Y t φ :: Γ) Δ := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  have hZbd : Z = Y ∨ φ.hasBoundStrVar Z = false :=
    hZφ.elim Or.inl (fun h => Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ h))
  have hadapt := extract_adaptLeftPos (φ.renameStr Y Z) ext
  by_cases hS : isStrictSigmaD lvl (.exStr Y t φ) = true
  · have hD : IsDeltaB (lvl + 1) (.exStr Y t φ) = false := by
      simp [isStrictSigmaD] at hS; simp [IsDeltaB, hS.2]
    have hfn : InBM_FP_SigmaP lvl (fun p =>
        let u := fstWord p
        let rawIn := sndWord p
        let w0 := fstWord rawIn
        let uZ := updStrEnv Z (fstWord w0) u
        hadapt.1 (pairWord uZ (pairWord (sndWord w0) (sndWord rawIn)))) := by
      have huZ : InBM_FP_SigmaP lvl (fun p => updStrEnv Z (fstWord (fstWord (sndWord p))) (fstWord p)) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_updStrEnv Z (core_fst_of (core_fst_of core_snd)) core_fst)
      have harg : InBM_FP_SigmaP lvl (fun p => pairWord (sndWord (fstWord (sndWord p))) (sndWord (sndWord p))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_snd_of (core_fst_of core_snd)) (core_snd_of core_snd))
      exact inBM_FP_SigmaP_comp hadapt.2.1 (inBM_FP_SigmaP_pair huZ harg)
    refine ⟨_, hfn, ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
    dsimp only [AllWitCheck] at hIn
    rw [allWitCheckFrom_cons, Bool.and_eq_true, allWitCheckFrom_shift] at hIn
    have hSlot := hIn.1
    rw [checkWitD.eq_def] at hSlot
    simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSlot
    have hZlen : satSOLenCtx (numEnvOf (updStrEnv Z (fstWord (fstWord rawIn)) u))
        (strEnvOf (updStrEnv Z (fstWord (fstWord rawIn)) u)) ((Z, t) :: L) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqL
      · simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
        rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
        simpa [getSlot] using hSlot.1.2
      · exact satSOLenCtx_updStrEnv (fstWord (fstWord rawIn)) u hLen hZL q hqL
    have hInZ : AllWitCheck lvl (numEnvOf (updStrEnv Z (fstWord (fstWord rawIn)) u))
        (strEnvOf (updStrEnv Z (fstWord (fstWord rawIn)) u))
        (inSlotsD lvl Γ Δ) (sndWord rawIn) = true := by
      simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [allWitCheck_updateStr_unused _ Z _ _ _ _ _
        (hasFreeStrVar_false_of_mem_inSlotsD hZΓ hZΔ)]
      exact hIn.2
    have hSub : checkWitD lvl true (numEnvOf (updStrEnv Z (fstWord (fstWord rawIn)) u))
        (strEnvOf (updStrEnv Z (fstWord (fstWord rawIn)) u))
        (φ.renameStr Y Z) (sndWord (fstWord rawIn)) = true := by
      simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [checkWitD_renameStr true Y Z φ hZbd, updateEnv_same, checkWitD_updateStr_rename hZφ]
      simpa [getSlot] using hSlot.2
    have hout := hadapt.2.2 _ (sndWord (fstWord rawIn)) (sndWord rawIn) hZlen hInZ hSub
    simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv] at hout
    rw [existsWitCheck_updateStr_unused _ Z _ _ _ _ _
      (hasFreeStrVar_false_of_mem_outSlotsD hZΓ hZΔ)] at hout
    dsimp only [outSlotsD] at ⊢
    simp only [List.filterMap_cons, outLeftSlotD, hS, Bool.false_eq_true, ↓reduceIte] at ⊢
    exact hout
  · have hSf : isStrictSigmaD lvl (.exStr Y t φ) = false := Bool.eq_false_iff.mpr hS
    have hD : IsDeltaB (lvl + 1) (.exStr Y t φ) = true :=
      isDeltaB_of_not_strict hmain hSf (isStrictPiD_exStr_false lvl Y t φ)
    obtain ⟨hlvl, hSlow, hDφ⟩ := isDeltaB_exStr_inner hD
    have hlowSp : IsSigmaOrPiB lvl (.exStr Y t φ) = true := by
      simp [IsSigmaOrPiB, hSlow]
    have hpref : InBM_FP_SigmaP lvl (prefixFindStr Y t φ) :=
      prefixFindStr_inBM_FP_SigmaP lvl Y t φ hlowSp
    have hev : InBM_FP_SigmaP lvl (fun p =>
        [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) (.exStr Y t φ) []]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl (.exStr Y t φ) true)
        (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
          (inBM_FP_SigmaP_const []))).of_eq (fun p => by simp)
    have huZ : InBM_FP_SigmaP lvl (fun p =>
        updStrEnv Z (prefixFindStr Y t φ (fstWord p)) (fstWord p)) :=
      (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_updStrEnv Z core_fst core_snd))
        (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_comp hpref (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))).of_eq (fun p => by simp)
    have hbranchT : InBM_FP_SigmaP lvl (fun p =>
        insertAtSlot dlen []
          (hadapt.1 (pairWord (updStrEnv Z (prefixFindStr Y t φ (fstWord p)) (fstWord p))
            (pairWord [] (sndWord p))))) :=
      inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const [])
        (inBM_FP_SigmaP_comp hadapt.2.1
          (inBM_FP_SigmaP_pair huZ
            (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
              (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
    refine ⟨fun p =>
        if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) (.exStr Y t φ) [] then
          insertAtSlot dlen []
            (hadapt.1 (pairWord (updStrEnv Z (prefixFindStr Y t φ (fstWord p)) (fstWord p))
              (pairWord [] (sndWord p))))
        else insertAtSlot dlen [] [],
      inBM_FP_SigmaP_ite hev hbranchT (inBM_FP_SigmaP_const _),
      ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inLeftSlotD, hSf] using hIn
    dsimp only [outSlotsD]
    simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte]
    by_cases hsat : checkWitD lvl true (numEnvOf u) (strEnvOf u) (.exStr Y t φ) [] = true
    · simp only [hsat, ↓reduceIte]
      have hEx : satSO (numEnvOf u) (strEnvOf u) (.exStr Y t φ) :=
        checkWitD_sound lvl (.exStr Y t φ) true _ _ [] hsat
      obtain ⟨hSlen, hSsat⟩ := prefixFindStr_sound Y t φ u hEx
      let S := prefixFindStr Y t φ u
      have hZlen : satSOLenCtx (numEnvOf (updStrEnv Z S u)) (strEnvOf (updStrEnv Z S u)) ((Z, t) :: L) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqL
        · simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
          rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
          exact hSlen
        · exact satSOLenCtx_updStrEnv S u hLen hZL q hqL
      have hInZ : AllWitCheck lvl (numEnvOf (updStrEnv Z S u)) (strEnvOf (updStrEnv Z S u))
          (inSlotsD lvl Γ Δ) rawIn = true := by
        simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv]
        rw [allWitCheck_updateStr_unused _ Z _ _ _ _ _
          (hasFreeStrVar_false_of_mem_inSlotsD hZΓ hZΔ)]
        exact hIn'
      have hSub : checkWitD lvl true (numEnvOf (updStrEnv Z S u)) (strEnvOf (updStrEnv Z S u))
          (φ.renameStr Y Z) [] = true := by
        have hDr : IsDeltaB (lvl + 1) (φ.renameStr Y Z) = true := by simpa using hDφ
        have hsatR : satSO (numEnvOf u) (updateEnv (strEnvOf u) Z S) (φ.renameStr Y Z) := by
          rw [satSO_renameStr Y Z φ _ _ hZbd, updateEnv_same]
          by_cases hZY : Z = Y
          · subst hZY; simpa [SecondOrderPSpaceExpArith.updateEnv_idem] using hSsat
          · have hno := hZφ.elim (fun h => absurd h hZY) id
            rw [SecondOrderPSpaceExpArith.updateEnv_comm _ S S hZY,
              satSO_updateStr_unused Z S φ _ _ (SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hno)]
            exact hSsat
        rw [checkWitD.eq_def]
        simp only [hDr, ↓reduceIte, decide_true, Bool.true_and, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
        exact (evalSOBool_iff_satSO (φ.renameStr Y Z) _ _).mpr hsatR
      have hout := hadapt.2.2 _ [] rawIn hZlen hInZ hSub
      simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv] at hout
      rw [existsWitCheck_updateStr_unused _ Z _ _ _ _ _
        (hasFreeStrVar_false_of_mem_outSlotsD hZΓ hZΔ)] at hout
      dsimp only [outSlotsD] at hout
      exact existsWitCheck_insertAtSlot_there lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .exStr Y t φ) [] _ hout
    · have hsf : checkWitD lvl true (numEnvOf u) (strEnvOf u) (.exStr Y t φ) [] = false :=
        Bool.eq_false_iff.mpr hsat
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hnsat : ¬ satSO (numEnvOf u) (strEnvOf u) (.exStr Y t φ) := by
        intro hs
        have hev : evalSOBool (numEnvOf u) (strEnvOf u) (.exStr Y t φ) = true :=
          (evalSOBool_iff_satSO (.exStr Y t φ) _ _).mpr hs
        rw [checkWitD.eq_def] at hsf
        simp [hD, hev] at hsf
      refine existsWitCheck_insertAtSlot_here lvl (numEnvOf u) (strEnvOf u)
        (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
        (false, .exStr Y t φ) [] [] ?_
      rw [checkWitD.eq_def]
      simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
      by_contra ht
      exact hnsat ((evalSOBool_iff_satSO (.exStr Y t φ) _ _).mp (Bool.eq_true_of_not_eq_false ht))

/-- Universal string right rule (`Γ ⊢ allStr Y t φ :: Δ` from `(Z,t) :: L; Γ ⊢ φ.renameStr Y Z :: Δ`). -/
def extract_allStrR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZt : t.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false)
    (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
    (hZφ : Z = Y ∨ φ.hasStrVar Z = false)
    (hmain : IsSigmaOrPiB (lvl + 1) (.allStr Y t φ) = true)
    (ext : ViExtractor lvl ((Z, t) :: L) Γ (φ.renameStr Y Z :: Δ)) :
    ViExtractor lvl L Γ (.allStr Y t φ :: Δ) := by
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  have hZbd : Z = Y ∨ φ.hasBoundStrVar Z = false :=
    hZφ.elim Or.inl (fun h => Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ h))
  have hadapt := extract_adaptRightNeg (φ.renameStr Y Z) ext
  by_cases hP : isStrictPiD lvl (.allStr Y t φ) = true
  · have hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = false := by
      simp [isStrictPiD] at hP; simp [IsDeltaB, hP.2]
    have hfn : InBM_FP_SigmaP lvl (fun p =>
        let u := fstWord p
        let rawIn := sndWord p
        let w0 := getSlot glen rawIn
        let uZ := updStrEnv Z (fstWord w0) u
        hadapt.1 (pairWord uZ (pairWord (sndWord w0) (removeAtSlot glen rawIn)))) := by
      have huZ : InBM_FP_SigmaP lvl (fun p => updStrEnv Z (fstWord (getSlot glen (sndWord p))) (fstWord p)) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_updStrEnv Z (core_fst_of (core_getSlot glen core_snd)) core_fst)
      have harg : InBM_FP_SigmaP lvl (fun p =>
          pairWord (sndWord (getSlot glen (sndWord p))) (removeAtSlot glen (sndWord p))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_snd_of (core_getSlot glen core_snd)) (core_removeAtSlot glen core_snd))
      exact inBM_FP_SigmaP_comp hadapt.2.1 (inBM_FP_SigmaP_pair huZ harg)
    refine ⟨_, hfn, ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
    rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
    have hSlot := hIn.1
    rw [checkWitD.eq_def] at hSlot
    simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSlot
    have hZlen : satSOLenCtx (numEnvOf (updStrEnv Z (fstWord (getSlot glen rawIn)) u))
        (strEnvOf (updStrEnv Z (fstWord (fstWord (pairWord (getSlot glen rawIn) []))) u)) ((Z, t) :: L) := by
      intro q hq
      simp only [fstWord_pairWord]
      rcases List.mem_cons.mp hq with rfl | hqL
      · simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
        rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
        exact hSlot.1.2
      · exact satSOLenCtx_updStrEnv (fstWord (getSlot glen rawIn)) u hLen hZL q hqL
    have hZlen' : satSOLenCtx (numEnvOf (updStrEnv Z (fstWord (getSlot glen rawIn)) u))
        (strEnvOf (updStrEnv Z (fstWord (getSlot glen rawIn)) u)) ((Z, t) :: L) := by
      simpa [fstWord_pairWord] using hZlen
    have hInZ : AllWitCheck lvl (numEnvOf (updStrEnv Z (fstWord (getSlot glen rawIn)) u))
        (strEnvOf (updStrEnv Z (fstWord (getSlot glen rawIn)) u))
        (inSlotsD lvl Γ Δ) (removeAtSlot glen rawIn) = true := by
      simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [allWitCheck_updateStr_unused _ Z _ _ _ _ _
        (hasFreeStrVar_false_of_mem_inSlotsD hZΓ hZΔ)]
      exact hIn.2
    have hSub : checkWitD lvl false (numEnvOf (updStrEnv Z (fstWord (getSlot glen rawIn)) u))
        (strEnvOf (updStrEnv Z (fstWord (getSlot glen rawIn)) u))
        (φ.renameStr Y Z) (sndWord (getSlot glen rawIn)) = true := by
      simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [checkWitD_renameStr false Y Z φ hZbd, updateEnv_same, checkWitD_updateStr_rename hZφ]
      exact hSlot.2
    have hout := hadapt.2.2 _ (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn) hZlen' hInZ hSub
    simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv] at hout
    rw [existsWitCheck_updateStr_unused _ Z _ _ _ _ _
      (hasFreeStrVar_false_of_mem_outSlotsD hZΓ hZΔ)] at hout
    dsimp only [outSlotsD] at ⊢
    simp only [List.filterMap_cons, outRightSlotD, hP, Bool.false_eq_true, ↓reduceIte] at ⊢
    exact hout
  · have hPf : isStrictPiD lvl (.allStr Y t φ) = false := Bool.eq_false_iff.mpr hP
    have hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = true :=
      isDeltaB_of_not_strict hmain (isStrictSigmaD_allStr_false lvl Y t φ) hPf
    obtain ⟨hlvl, hPlow, hDφ⟩ := isDeltaB_allStr_inner hD
    have hlowNeg : IsSigmaOrPiB lvl (.exStr Y t (.neg φ)) = true := by
      cases lvl with
      | zero => omega
      | succ k =>
          have hPφ : IsPiB (k + 1) φ = true := by simpa [isPiB_succ_allStr] using hPlow
          have hSneg : IsSigmaB (k + 1) (.neg φ) = true := by simpa [isSigmaB_neg] using hPφ
          simp [IsSigmaOrPiB, isSigmaB_succ_exStr, hSneg]
    have hpref : InBM_FP_SigmaP lvl (prefixFindStr Y t (.neg φ)) :=
      prefixFindStr_inBM_FP_SigmaP lvl Y t (.neg φ) hlowNeg
    have hev : InBM_FP_SigmaP lvl (fun p =>
        [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) (.allStr Y t φ) []]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl (.allStr Y t φ) true)
        (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
          (inBM_FP_SigmaP_const []))).of_eq (fun p => by simp)
    have huZ : InBM_FP_SigmaP lvl (fun p =>
        updStrEnv Z (prefixFindStr Y t (.neg φ) (fstWord p)) (fstWord p)) :=
      (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_updStrEnv Z core_fst core_snd))
        (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_comp hpref (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))).of_eq (fun p => by simp)
    have hbranchF : InBM_FP_SigmaP lvl (fun p =>
        pairWord []
          (hadapt.1 (pairWord (updStrEnv Z (prefixFindStr Y t (.neg φ) (fstWord p)) (fstWord p))
            (pairWord [] (sndWord p))))) :=
      inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
        (inBM_FP_SigmaP_comp hadapt.2.1
          (inBM_FP_SigmaP_pair huZ
            (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
              (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
    refine ⟨fun p =>
        if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) (.allStr Y t φ) [] then
          pairWord [] []
        else
          pairWord []
            (hadapt.1 (pairWord (updStrEnv Z (prefixFindStr Y t (.neg φ) (fstWord p)) (fstWord p))
              (pairWord [] (sndWord p)))),
      inBM_FP_SigmaP_ite hev (inBM_FP_SigmaP_const _) hbranchF,
      ?_⟩
    intro u rawIn hLen hIn
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inRightSlotD, hPf] using hIn
    dsimp only [outSlotsD]
    simp only [List.filterMap_cons, outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
    dsimp only [ExistsWitCheck]
    by_cases hsat : checkWitD lvl true (numEnvOf u) (strEnvOf u) (.allStr Y t φ) [] = true
    · simp only [hsat, ↓reduceIte]
      rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, Bool.or_eq_true]
      exact Or.inl hsat
    · have hsf : checkWitD lvl true (numEnvOf u) (strEnvOf u) (.allStr Y t φ) [] = false :=
        Bool.eq_false_iff.mpr hsat
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hExNeg : satSO (numEnvOf u) (strEnvOf u) (.exStr Y t (.neg φ)) := by
        by_contra hnex
        have hall : satSO (numEnvOf u) (strEnvOf u) (.allStr Y t φ) := fun S hS => by
          by_contra hnφ; exact hnex ⟨S, hS, hnφ⟩
        have hevT := (evalSOBool_iff_satSO (.allStr Y t φ) (numEnvOf u) (strEnvOf u)).mpr hall
        rw [checkWitD.eq_def] at hsf
        simp [hD, hevT] at hsf
      obtain ⟨hSlen, hSsat⟩ := prefixFindStr_sound Y t (.neg φ) u hExNeg
      let S := prefixFindStr Y t (.neg φ) u
      have hZlen : satSOLenCtx (numEnvOf (updStrEnv Z S u)) (strEnvOf (updStrEnv Z S u)) ((Z, t) :: L) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqL
        · simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
          rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
          exact hSlen
        · exact satSOLenCtx_updStrEnv S u hLen hZL q hqL
      have hInZ : AllWitCheck lvl (numEnvOf (updStrEnv Z S u)) (strEnvOf (updStrEnv Z S u))
          (inSlotsD lvl Γ Δ) rawIn = true := by
        simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv]
        rw [allWitCheck_updateStr_unused _ Z _ _ _ _ _
          (hasFreeStrVar_false_of_mem_inSlotsD hZΓ hZΔ)]
        exact hIn'
      have hSub : checkWitD lvl false (numEnvOf (updStrEnv Z S u)) (strEnvOf (updStrEnv Z S u))
          (φ.renameStr Y Z) [] = true := by
        have hDr : IsDeltaB (lvl + 1) (φ.renameStr Y Z) = true := by simpa using hDφ
        have hnsatR : ¬ satSO (numEnvOf u) (updateEnv (strEnvOf u) Z S) (φ.renameStr Y Z) := by
          have hSsat' : ¬ satSO (numEnvOf u) (updateEnv (strEnvOf u) Y S) φ := hSsat
          rw [satSO_renameStr Y Z φ _ _ hZbd, updateEnv_same]
          by_cases hZY : Z = Y
          · subst hZY; simpa [SecondOrderPSpaceExpArith.updateEnv_idem] using hSsat'
          · have hno := hZφ.elim (fun h => absurd h hZY) id
            rw [SecondOrderPSpaceExpArith.updateEnv_comm _ S S hZY,
              satSO_updateStr_unused Z S φ _ _ (SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hno)]
            exact hSsat'
        rw [checkWitD.eq_def]
        simp only [hDr, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true,
          Bool.not_eq_true', numEnvOf_updStrEnv, strEnvOf_updStrEnv]
        by_contra ht
        exact hnsatR ((evalSOBool_iff_satSO (φ.renameStr Y Z) _ _).mp (Bool.eq_true_of_not_eq_false ht))
      have hout := hadapt.2.2 _ [] rawIn hZlen hInZ hSub
      simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv] at hout
      rw [existsWitCheck_updateStr_unused _ Z _ _ _ _ _
        (hasFreeStrVar_false_of_mem_outSlotsD hZΓ hZΔ)] at hout
      dsimp only [outSlotsD] at hout
      rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, sndWord_pairWord, Bool.or_eq_true]
      exact Or.inr hout

/-- Bounded `Σ^B_{lvl+1}` induction rule (`Γ ⊢ φ[x:=t] :: Δ` from base `Γ ⊢ φ[x:=0] :: Δ`
and step `.s0 (.lt (.var x) t) :: φ :: Γ ⊢ φ[x:=x+1] :: Δ`). -/
def extract_ind {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (t : NumTerm) (φ : SOFormula)
    (hφrank : IsSigmaB (lvl + 1) φ = true)
    (hfresh : (∀ p ∈ L, p.2.maxVar < x) ∧ t.maxVar < x ∧
      (∀ γ ∈ Γ, γ.maxNumVar < x) ∧ (∀ δ ∈ Δ, δ.maxNumVar < x))
    (extBase : ViExtractor lvl L Γ (φ.substNum x .zero :: Δ))
    (extStep : ViExtractor lvl L (.s0 (.lt (.var x) t) :: φ :: Γ)
      (φ.substNum x (.add (.var x) .one) :: Δ)) :
    ViExtractor lvl L Γ (φ.substNum x t :: Δ) := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  let slots := outSlotsD lvl Γ Δ
  have hPφ : isStrictPiD lvl φ = false := by simp [isStrictPiD, hφrank]
  have hP0 : isStrictPiD lvl (φ.substNum x .zero) = false := by simpa using hPφ
  have hP1 : isStrictPiD lvl (φ.substNum x (.add (.var x) .one)) = false := by simpa using hPφ
  have hPt : isStrictPiD lvl (φ.substNum x t) = false := by simpa using hPφ
  have hadaptS0 := extract_adaptLeftPos (.s0 (.lt (.var x) t)) extStep
  let initFn : Word → Word := fun p =>
    let u := fstWord p
    let rawBase := extBase.fn p
    let w0 := fstWord rawBase
    let u0 := updNumEnv x [] u
    if checkWitD lvl true (numEnvOf u0) (strEnvOf u0) φ w0 then pairWord [false] w0
    else pairWord [true] (canonizeOutSlots lvl u slots (dropSlots 1 rawBase))
  let stepFn : Word → Nat → Word → Word := fun p m st =>
    if fstWord st = [true] then st
    else
      let u := fstWord p
      let rawIn := sndWord p
      let uM := updNumEnv x (List.replicate m true) u
      let uS := updNumEnv x (List.replicate (m + 1) true) u
      let inPayload := if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn
      let rawStep := hadaptS0.1 (pairWord uM (pairWord [] inPayload))
      let wNext := fstWord rawStep
      let restRaw :=
        if isStrictSigmaD lvl φ then dropSlots 1 rawStep
        else removeAtSlot dlen (dropSlots 1 rawStep)
      if checkWitD lvl true (numEnvOf uS) (strEnvOf uS) φ wNext then pairWord [false] wNext
      else pairWord [true] (canonizeOutSlots lvl u slots restRaw)
  have hinit : InBM_FP_SigmaP lvl initFn := by
    have hu0 : InBM_FP_SigmaP lvl (fun p => updNumEnv x [] (fstWord p)) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_updNumEnv x (core_const []) core_fst)
    have hw0 : InBM_FP_SigmaP lvl (fun p => fstWord (extBase.fn p)) :=
      inBM_FP_SigmaP_fst extBase.poly
    have hchk : InBM_FP_SigmaP lvl (fun p =>
        [checkWitD lvl true (numEnvOf (updNumEnv x [] (fstWord p)))
          (strEnvOf (updNumEnv x [] (fstWord p))) φ (fstWord (extBase.fn p))]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
        (inBM_FP_SigmaP_pair hu0 hw0)).of_eq (fun p => by simp)
    have hT := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [false]) hw0
    have hF : InBM_FP_SigmaP lvl (fun p =>
        pairWord [true] (canonizeOutSlots lvl (fstWord p) slots (dropSlots 1 (extBase.fn p)))) :=
      inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true])
        ((inBM_FP_SigmaP_comp (canonizeOutSlots_inBM_FP_SigmaP lvl slots)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_dropSlots 1 extBase.poly))).of_eq
          (fun p => by simp only [fstWord_pairWord, sndWord_pairWord]))
    exact inBM_FP_SigmaP_ite hchk hT hF
  have hstep : InBM_FP_SigmaP lvl (fun q =>
      stepFn (fstWord (fstWord q)) (sndWord (fstWord q)).length (sndWord q)) := by
    have hcFlag : InBM_FP_SigmaP lvl (fun q => [decide (fstWord (sndWord q) = [true])]) :=
      inBM_FP_SigmaP_wordEq (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of core_snd))
        (inBM_FP_SigmaP_const [true])
    have hu : InBM_FP_SigmaP lvl (fun q => fstWord (fstWord (fstWord q))) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_fst_of core_fst))
    have hrawIn : InBM_FP_SigmaP lvl (fun q => sndWord (fstWord (fstWord q))) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of (core_fst_of core_fst))
    have hmU : InBM_FP_SigmaP lvl (fun q => sndWord (fstWord q)) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_fst)
    have hmS : InBM_FP_SigmaP lvl (fun q => sndWord (fstWord q) ++ [true]) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_append (core_snd_of core_fst) (core_const [true]))
    have huM : InBM_FP_SigmaP lvl (fun q =>
        updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
          (fstWord (fstWord (fstWord q)))) := by
      have huM0 : InBM_FP_SigmaP lvl (fun q =>
          updNumEnv x (sndWord (fstWord q)) (fstWord (fstWord (fstWord q)))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_updNumEnv x (core_snd_of core_fst) (core_fst_of (core_fst_of core_fst)))
      exact huM0.of_eq fun q => by
        dsimp only [updNumEnv]; simp only [List.length_replicate]
    have huS : InBM_FP_SigmaP lvl (fun q =>
        updNumEnv x (List.replicate ((sndWord (fstWord q)).length + 1) true)
          (fstWord (fstWord (fstWord q)))) := by
      have huS0 : InBM_FP_SigmaP lvl (fun q =>
          updNumEnv x (sndWord (fstWord q) ++ [true]) (fstWord (fstWord (fstWord q)))) :=
        corePolyTimeFn_to_inBM_FP_SigmaP
          (core_updNumEnv x (core_append (core_snd_of core_fst) (core_const [true]))
            (core_fst_of (core_fst_of core_fst)))
      exact huS0.of_eq fun q => by
        dsimp only [updNumEnv]; simp only [List.length_append, List.length_singleton, List.length_replicate]
    have hinPay : InBM_FP_SigmaP lvl (fun q =>
        if isStrictSigmaD lvl φ then pairWord (sndWord (sndWord q)) (sndWord (fstWord (fstWord q)))
        else sndWord (fstWord (fstWord q))) := by
      by_cases hS : isStrictSigmaD lvl φ = true
      · simp only [hS, ↓reduceIte]
        exact corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_snd_of core_snd) (core_snd_of (core_fst_of core_fst)))
      · simp only [hS, Bool.false_eq_true, ↓reduceIte]; exact hrawIn
    have hrawStep := inBM_FP_SigmaP_comp hadaptS0.2.1
      (inBM_FP_SigmaP_pair huM (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) hinPay))
    have hwNext : InBM_FP_SigmaP lvl (fun q =>
        fstWord (hadaptS0.1 (pairWord
          (updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q))))
          (pairWord [] (if isStrictSigmaD lvl φ then pairWord (sndWord (sndWord q)) (sndWord (fstWord (fstWord q)))
            else sndWord (fstWord (fstWord q))))))) :=
      inBM_FP_SigmaP_fst hrawStep
    have hrestRaw : InBM_FP_SigmaP lvl (fun q =>
        if isStrictSigmaD lvl φ then dropSlots 1 (hadaptS0.1 (pairWord
          (updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q))))
          (pairWord [] (if isStrictSigmaD lvl φ then pairWord (sndWord (sndWord q)) (sndWord (fstWord (fstWord q)))
            else sndWord (fstWord (fstWord q))))))
        else removeAtSlot dlen (dropSlots 1 (hadaptS0.1 (pairWord
          (updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q))))
          (pairWord [] (if isStrictSigmaD lvl φ then pairWord (sndWord (sndWord q)) (sndWord (fstWord (fstWord q)))
            else sndWord (fstWord (fstWord q)))))))) := by
      by_cases hS : isStrictSigmaD lvl φ = true
      · simp only [hS, ↓reduceIte]
        exact (inBM_FP_SigmaP_dropSlots 1 hrawStep).of_eq fun q => by simp only [hS, ↓reduceIte]
      · simp only [hS, Bool.false_eq_true, ↓reduceIte]
        exact (inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_dropSlots 1 hrawStep)).of_eq fun q => by
          simp only [hS, Bool.false_eq_true, ↓reduceIte]
    have hchk : InBM_FP_SigmaP lvl (fun q =>
        [checkWitD lvl true
          (numEnvOf (updNumEnv x (List.replicate ((sndWord (fstWord q)).length + 1) true)
            (fstWord (fstWord (fstWord q)))))
          (strEnvOf (updNumEnv x (List.replicate ((sndWord (fstWord q)).length + 1) true)
            (fstWord (fstWord (fstWord q)))))
          φ (fstWord (hadaptS0.1 (pairWord
            (updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q))))
            (pairWord [] (if isStrictSigmaD lvl φ then pairWord (sndWord (sndWord q)) (sndWord (fstWord (fstWord q)))
              else sndWord (fstWord (fstWord q)))))))]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
        (inBM_FP_SigmaP_pair huS hwNext)).of_eq (fun q => by simp)
    have hT := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [false]) hwNext
    have hCan : InBM_FP_SigmaP lvl (fun q =>
        canonizeOutSlots lvl (fstWord (fstWord (fstWord q))) slots
          (if isStrictSigmaD lvl φ then dropSlots 1 (hadaptS0.1 (pairWord
            (updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q))))
            (pairWord [] (if isStrictSigmaD lvl φ then pairWord (sndWord (sndWord q)) (sndWord (fstWord (fstWord q)))
              else sndWord (fstWord (fstWord q))))))
          else removeAtSlot dlen (dropSlots 1 (hadaptS0.1 (pairWord
            (updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q))))
            (pairWord [] (if isStrictSigmaD lvl φ then pairWord (sndWord (sndWord q)) (sndWord (fstWord (fstWord q)))
              else sndWord (fstWord (fstWord q))))))))) :=
      (inBM_FP_SigmaP_comp (canonizeOutSlots_inBM_FP_SigmaP lvl slots)
        (inBM_FP_SigmaP_pair hu hrestRaw)).of_eq fun q => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hF := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true]) hCan
    have hsndQ : InBM_FP_SigmaP lvl (fun q => sndWord q) :=
      inBM_FP_SigmaP_snd (inBM_FP_SigmaP_id (lvl := lvl))
    exact (inBM_FP_SigmaP_ite hcFlag hsndQ (inBM_FP_SigmaP_ite hchk hT hF)).of_eq fun q => by
      dsimp only [stepFn]; simp only [decide_eq_true_eq]
  have htCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval t core_fstNumEnv core_fstStrEnv
  have hloop : InBM_FP_SigmaP lvl (fun p =>
      (List.range (t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))).foldl
        (fun st m => stepFn p m st) (initFn p)) := by
    obtain ⟨cb, kb, hcb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP htCore)
    simp only [List.length_replicate] at hcb
    obtain ⟨cu, ku, hcu⟩ := updNumEnv_replicate_poly_len x t
    obtain ⟨cφ, kφ, hcφ⟩ := checkWitD_poly_len lvl φ
    obtain ⟨cc, kc, hcc⟩ := canonizeOutSlots_poly_len lvl slots
    let Cw := cφ * (cu + 1) ^ kφ
    let Kw := ku * kφ
    let capC := 2 * max Cw cc + 3
    let capK := max Kw kc
    have hcw_bound : ∀ (p : Word) (m : Nat) (w : Word),
        m ≤ t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) →
        checkWitD lvl true
          (numEnvOf (updNumEnv x (List.replicate m true) (fstWord p)))
          (strEnvOf (updNumEnv x (List.replicate m true) (fstWord p))) φ w = true →
        (pairWord [false] w).length ≤ capC * (p.length + 1) ^ capK := by
      intro p m w hm hc
      have hw1 := hcφ _ true _ hc
      have hu1 := hcu (fstWord p) m hm
      have huf : (fstWord p).length ≤ p.length := fstWord_length_le p
      have hB : 1 ≤ p.length + 1 := by omega
      have hu2 : (updNumEnv x (List.replicate m true) (fstWord p)).length + 1 ≤
          (cu + 1) * (p.length + 1) ^ ku := by
        have hp0 : 1 ≤ (p.length + 1) ^ ku := Nat.one_le_pow _ _ (by omega)
        have hp2 := Nat.mul_le_mul_left cu (Nat.pow_le_pow_left (by omega : (fstWord p).length + 1 ≤ p.length + 1) ku)
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hw2 : w.length ≤ Cw * (p.length + 1) ^ Kw := by
        calc w.length ≤ cφ * ((updNumEnv x (List.replicate m true) (fstWord p)).length + 1) ^ kφ := hw1
          _ ≤ cφ * ((cu + 1) * (p.length + 1) ^ ku) ^ kφ :=
              Nat.mul_le_mul_left cφ (Nat.pow_le_pow_left hu2 kφ)
          _ = Cw * (p.length + 1) ^ Kw := by
              rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [Cw, Kw]; ring
      have hKw : (p.length + 1) ^ Kw ≤ (p.length + 1) ^ capK :=
        Nat.pow_le_pow_right hB (Nat.le_max_left _ _)
      have hpos : 1 ≤ (p.length + 1) ^ capK := Nat.one_le_pow _ _ (by omega)
      have hCw_max : Cw * (p.length + 1) ^ Kw ≤ max Cw cc * (p.length + 1) ^ capK :=
        Nat.mul_le_mul (Nat.le_max_left _ _) hKw
      rw [pairWord_length, List.length_singleton]
      dsimp only [capC]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have hcc_bound : ∀ (p r : Word),
        (pairWord [true] (canonizeOutSlots lvl (fstWord p) slots r)).length ≤
          capC * (p.length + 1) ^ capK := by
      intro p r
      have hB : 1 ≤ p.length + 1 := by omega
      have huf : (fstWord p).length ≤ p.length := fstWord_length_le p
      have h1 := hcc (fstWord p) r
      have h2 : (canonizeOutSlots lvl (fstWord p) slots r).length ≤ cc * (p.length + 1) ^ kc :=
        Nat.le_trans h1 (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left (by omega) kc))
      have hKc : (p.length + 1) ^ kc ≤ (p.length + 1) ^ capK :=
        Nat.pow_le_pow_right hB (Nat.le_max_right _ _)
      have hpos : 1 ≤ (p.length + 1) ^ capK := Nat.one_le_pow _ _ (by omega)
      have hcc_max : cc * (p.length + 1) ^ kc ≤ max Cw cc * (p.length + 1) ^ capK :=
        Nat.mul_le_mul (Nat.le_max_right _ _) hKc
      rw [pairWord_length, List.length_singleton]
      dsimp only [capC]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have hinitLen : ∀ p : Word, (initFn p).length ≤ capC * (p.length + 1) ^ capK := by
      intro p
      dsimp only [initFn]
      split_ifs with h0
      · exact hcw_bound p 0 _ (Nat.zero_le _) (by simpa [List.replicate_zero] using h0)
      · exact hcc_bound p _
    have hstepDef : ∀ p m st, stepFn p m st =
        if fstWord st = [true] then st
        else
          let u := fstWord p
          let rawIn := sndWord p
          let uM := updNumEnv x (List.replicate m true) u
          let uS := updNumEnv x (List.replicate (m + 1) true) u
          let inPayload := if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn
          let rawStep := hadaptS0.1 (pairWord uM (pairWord [] inPayload))
          let wNext := fstWord rawStep
          let restRaw :=
            if isStrictSigmaD lvl φ then dropSlots 1 rawStep
            else removeAtSlot dlen (dropSlots 1 rawStep)
          if checkWitD lvl true (numEnvOf uS) (strEnvOf uS) φ wNext then pairWord [false] wNext
          else pairWord [true] (canonizeOutSlots lvl u slots restRaw) := fun _ _ _ => rfl
    have hsafe : ∀ p n, n ≤ t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) →
        ((List.range n).foldl (fun st m => stepFn p m st) (initFn p)).length ≤
          capC * (p.length + 1) ^ capK := by
      intro p n hn
      induction n with
      | zero => simpa using hinitLen p
      | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hstepDef p m]
          by_cases hf : fstWord ((List.range m).foldl (fun st m => stepFn p m st) (initFn p)) = [true]
          · simp only [hf, ↓reduceIte]
            exact ih (Nat.le_of_succ_le hn)
          · simp only [hf, ↓reduceIte]
            by_cases hc : checkWitD lvl true
                (numEnvOf (updNumEnv x (List.replicate (m + 1) true) (fstWord p)))
                (strEnvOf (updNumEnv x (List.replicate (m + 1) true) (fstWord p))) φ
                (fstWord (hadaptS0.1 (pairWord (updNumEnv x (List.replicate m true) (fstWord p))
                  (pairWord [] (if isStrictSigmaD lvl φ then
                    pairWord (sndWord ((List.range m).foldl (fun st m => stepFn p m st) (initFn p))) (sndWord p)
                    else sndWord p))))) = true
            · simp only [hc, ↓reduceIte]
              exact hcw_bound p (m + 1) _ hn hc
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact hcc_bound p _
    exact inBM_FP_SigmaP_loop_capped cb kb capC capK htCore hcb hinit hinitLen hstep hsafe
  have hfn : InBM_FP_SigmaP lvl (fun p =>
      let finalSt := (List.range (t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))).foldl
        (fun st m => stepFn p m st) (initFn p)
      if fstWord finalSt = [true] then pairWord [] (sndWord finalSt)
      else pairWord (sndWord finalSt) []) := by
    have hcond := inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_fst hloop) (inBM_FP_SigmaP_const [true])
    have hT := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_snd hloop)
    have hF := inBM_FP_SigmaP_pair (inBM_FP_SigmaP_snd hloop) (inBM_FP_SigmaP_const [])
    exact (inBM_FP_SigmaP_ite hcond hT hF).of_eq fun p => by simp only [decide_eq_true_eq]
  refine ⟨_, hfn, ?_⟩
  intro u rawIn hLen hIn
  simp only [fstWord_pairWord, sndWord_pairWord]
  let p := pairWord u rawIn
  let T := t.eval (numEnvOf u) (strEnvOf u)
  have hInv : ∀ m : Nat, m ≤ T →
      let st := (List.range m).foldl (fun st m => stepFn p m st) (initFn p)
      (fstWord st = [true] ∧ ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) slots (sndWord st) = true) ∨
      (fstWord st = [false] ∧
        checkWitD lvl true (updateEnv (numEnvOf u) x m) (strEnvOf u) φ (sndWord st) = true) := by
    intro m hm
    induction m with
    | zero =>
        rw [List.range_zero, List.foldl_nil]
        dsimp only [initFn, p]
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hIn0 : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
            (inSlotsD lvl Γ (φ.substNum x .zero :: Δ)) rawIn = true := by
          dsimp only [inSlotsD] at hIn ⊢
          simpa [List.filterMap_cons, inRightSlotD, hP0, hPt, hPφ] using hIn
        have hout0 := extBase.sound u rawIn hLen hIn0
        dsimp only [outSlotsD] at hout0
        simp only [List.filterMap_cons, outRightSlotD, hP0, Bool.false_eq_true, ↓reduceIte,
          List.cons_append] at hout0
        dsimp only [ExistsWitCheck] at hout0
        rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, Bool.or_eq_true] at hout0
        have h0eq : checkWitD lvl true (numEnvOf (updNumEnv x [] u)) (strEnvOf (updNumEnv x [] u)) φ
            (fstWord (extBase.fn (pairWord u rawIn))) =
            checkWitD lvl true (updateEnv (numEnvOf u) x 0) (strEnvOf u) φ
              (fstWord (extBase.fn (pairWord u rawIn))) := by
          simp [numEnvOf_updNumEnv, strEnvOf_updNumEnv]
        rw [h0eq]
        by_cases hc0 : checkWitD lvl true (updateEnv (numEnvOf u) x 0) (strEnvOf u) φ
            (fstWord (extBase.fn (pairWord u rawIn))) = true
        · simp only [hc0, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          exact Or.inr ⟨trivial, trivial⟩
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          left
          refine ⟨trivial, ?_⟩
          have hside0 : ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) slots
              (dropSlots 1 (extBase.fn (pairWord u rawIn))) = true := by
            rcases hout0 with hbad | hgood
            · exfalso
              apply hc0
              have hbad' : checkWitD lvl true (numEnvOf u) (strEnvOf u) (φ.substNum x .zero)
                  (fstWord (extBase.fn (pairWord u rawIn))) = true := by
                simpa [getSlot] using hbad
              rw [checkWitD_substNum] at hbad'
              have hz0 : NumTerm.zero.eval (numEnvOf u) (strEnvOf u) = 0 := rfl
              rw [hz0] at hbad'
              exact hbad'
            · simpa [slots, outSlotsD, ExistsWitCheck, dropSlots] using hgood
          exact existsWitCheck_canonizeOutSlots_of_true lvl u slots _ hside0
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (List.range k).foldl (fun st m => stepFn p m st) (initFn p)
        rcases ih (Nat.le_of_succ_le hm) with ⟨hf, hside⟩ | ⟨hf, hwk⟩
        · left
          dsimp only [stepFn]
          simp only [hf, ↓reduceIte]
          exact ⟨trivial, hside⟩
        · dsimp only [stepFn, p]
          have hnf : ¬ fstWord st = [true] := by simp [hf]
          simp only [hnf, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          let uM := updNumEnv x (List.replicate k true) u
          let uS := updNumEnv x (List.replicate (k + 1) true) u
          have hInBase : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true := by
            dsimp only [inSlotsD] at hIn ⊢
            simpa [List.filterMap_cons, inRightSlotD, hPt, hPφ] using hIn
          have hMlen := satSOLenCtx_updNumEnv (List.replicate k true) u hLen hfresh.1
          have hInM : AllWitCheck lvl (numEnvOf uM) (strEnvOf uM)
              (inSlotsD lvl (φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ))
              (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn) = true := by
            dsimp only [inSlotsD]
            simp only [List.filterMap_cons, inLeftSlotD, inRightSlotD, hP1]
            by_cases hS : isStrictSigmaD lvl φ = true
            · simp only [hS, ↓reduceIte, Bool.false_eq_true, List.cons_append]
              dsimp only [AllWitCheck]
              rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
                sndWord_pairWord, Bool.and_eq_true]
              simp only [uM, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate]
              refine ⟨hwk, ?_⟩
              change AllWitCheck lvl (updateEnv (numEnvOf u) x k) (strEnvOf u)
                (inSlotsD lvl Γ Δ) rawIn = true
              rw [allWitCheck_updateNum_fresh _ x _ _ _ _ _
                (maxNumVar_lt_of_mem_inSlotsD hfresh.2.2.1 hfresh.2.2.2)]
              exact hInBase
            · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
              simp only [hSf, Bool.false_eq_true, ↓reduceIte]
              simp only [uM, numEnvOf_updNumEnv, strEnvOf_updNumEnv]
              change AllWitCheck lvl (updateEnv (numEnvOf u) x (List.replicate k true).length)
                (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true
              rw [allWitCheck_updateNum_fresh _ x _ _ _ _ _
                (maxNumVar_lt_of_mem_inSlotsD hfresh.2.2.1 hfresh.2.2.2)]
              exact hInBase
          have hs0 : checkWitD lvl true (numEnvOf uM) (strEnvOf uM) (.s0 (.lt (.var x) t)) [] = true := by
            rw [checkWitD.eq_def]
            simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, decide_true,
              Bool.true_and]
            refine (evalSOBool_iff_satSO (.s0 (.lt (.var x) t)) _ _).mpr ?_
            simp only [satSO, satSigmaB0, uM, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate]
            rw [SecondOrderPSpaceExpArith.eval_update_fresh x _ _ _ t hfresh.2.1]
            have hkT : k < t.eval (numEnvOf u) (strEnvOf u) := hm
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hkT
          have houtM := hadaptS0.2.2 uM [] _ hMlen hInM hs0
          dsimp only [outSlotsD] at houtM
          simp only [List.filterMap_cons, outRightSlotD, hP1, Bool.false_eq_true, ↓reduceIte,
            List.cons_append] at houtM
          have hS_eq : checkWitD lvl true (numEnvOf uS) (strEnvOf uS) φ
              (fstWord (hadaptS0.1 (pairWord uM (pairWord []
                (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn))))) =
              checkWitD lvl true (updateEnv (numEnvOf u) x (k + 1)) (strEnvOf u) φ
                (fstWord (hadaptS0.1 (pairWord uM (pairWord []
                  (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn))))) := by
            simp [uS, numEnvOf_updNumEnv, strEnvOf_updNumEnv]
          rw [hS_eq]
          by_cases hck : checkWitD lvl true (updateEnv (numEnvOf u) x (k + 1)) (strEnvOf u) φ
              (fstWord (hadaptS0.1 (pairWord uM (pairWord []
                (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn))))) = true
          · simp only [hck, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
            exact Or.inr ⟨trivial, hck⟩
          · simp only [hck, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
            left
            refine ⟨trivial, ?_⟩
            dsimp only [ExistsWitCheck] at houtM
            rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, Bool.or_eq_true] at houtM
            have houtDrop : ExistsWitCheck lvl (numEnvOf uM) (strEnvOf uM) slots
                (if isStrictSigmaD lvl φ then
                  dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord []
                    (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn))))
                 else
                  removeAtSlot dlen (dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord []
                    (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn)))))) = true := by
              rcases houtM with hbad | hgood
              · exfalso
                apply hck
                have hbad' := hbad
                simp only [uM, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate] at hbad'
                rw [checkWitD_substNum] at hbad'
                have hev : (NumTerm.add (.var x) .one).eval (updateEnv (numEnvOf u) x k) (strEnvOf u) = k + 1 := by
                  simp [NumTerm.eval, NumTerm.evalLen]
                rw [hev, SecondOrderPSpaceExpArith.updateEnv_idem] at hbad'
                simpa [getSlot] using hbad'
              · by_cases hS : isStrictSigmaD lvl φ = true
                · simp only [hS, ↓reduceIte]
                  simpa [outLeftSlotD, hS, outSlotsD, ExistsWitCheck, dropSlots, slots] using hgood
                · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
                  simp only [hSf, Bool.false_eq_true, ↓reduceIte]
                  have hgood' : ExistsWitCheck lvl (numEnvOf uM) (strEnvOf uM)
                      (Δ.filterMap (outRightSlotD lvl) ++
                        (false, φ) :: Γ.filterMap (outLeftSlotD lvl))
                      (dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord [] rawIn)))) = true := by
                    simpa [outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte, ExistsWitCheck, dropSlots] using hgood
                  have hbadPhi : checkWitD lvl false (numEnvOf uM) (strEnvOf uM) φ
                      (getSlot dlen (dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord [] rawIn))))) = false :=
                    checkWitD_contra_false (lvl := lvl) (φ := φ)
                      (ρ := numEnvOf uM) (σ := strEnvOf uM) (w₁ := sndWord st)
                      (by simpa [uM, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate] using hwk)
                  exact existsWitCheck_dropIfInvalid lvl (numEnvOf uM) (strEnvOf uM)
                    (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
                    (false, φ) _ hbadPhi hgood'
            have houtU : ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) slots
                (if isStrictSigmaD lvl φ then
                  dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord []
                    (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn))))
                 else
                  removeAtSlot dlen (dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord []
                    (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn)))))) = true := by
              have hupd := existsWitCheck_updateNum_fresh lvl x k (numEnvOf u) (strEnvOf u) slots
                (if isStrictSigmaD lvl φ then
                  dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord []
                    (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn))))
                 else
                  removeAtSlot dlen (dropSlots 1 (hadaptS0.1 (pairWord uM (pairWord []
                    (if isStrictSigmaD lvl φ then pairWord (sndWord st) rawIn else rawIn))))))
                (maxNumVar_lt_of_mem_outSlotsD hfresh.2.2.1 hfresh.2.2.2)
              rw [← hupd]
              simpa only [uM, numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate] using houtDrop
            exact existsWitCheck_canonizeOutSlots_of_true lvl u slots _ houtU
  have hfin := hInv T le_rfl
  dsimp only [outSlotsD]
  simp only [List.filterMap_cons, outRightSlotD, hPt, Bool.false_eq_true, ↓reduceIte,
    List.cons_append]
  dsimp only [ExistsWitCheck]
  rcases hfin with ⟨hf, hside⟩ | ⟨hf, hwt⟩
  · dsimp only [T, p] at hf ⊢
    simp only [hf, ↓reduceIte]
    rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, sndWord_pairWord, Bool.or_eq_true]
    exact Or.inr hside
  · dsimp only [T, p] at hf ⊢
    have hnf : ¬ fstWord ((List.range (t.eval (numEnvOf u) (strEnvOf u))).foldl
        (fun st m => stepFn (pairWord u rawIn) m st) (initFn (pairWord u rawIn))) = [true] := by
      simp [hf]
    simp only [hnf, ↓reduceIte]
    rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, Bool.or_eq_true]
    left
    rw [checkWitD_substNum]
    exact hwt

/-- Recursive `InBM_FP_SigmaP lvl` witness-and-counterexample extractor over `ViProof (lvl + 1)`. -/
def vi_extract_lvl (lvl : Nat) {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hΓ : AllSigmaOrPiB (lvl + 1) Γ = true)
    (hΔ : AllSigmaOrPiB (lvl + 1) Δ = true)
    (pf : ViProof (lvl + 1) L Γ Δ) :
    ViExtractor lvl L Γ Δ :=
  match pf with
  | .ofV0 π₀ => extract_ofV0 lvl π₀
  | .ofV0Ext π₀ => extract_ofV0Ext lvl π₀
  | .ax φ => extract_ax lvl φ (allSigmaOrPiB_head hΓ)
  | .lenAx X t hL => extract_lenAx lvl X t hL
  | .weakLen p pf => extract_weakLen p (vi_extract_lvl lvl hΓ hΔ pf)
  | .weakL φ pf => extract_weakL φ (vi_extract_lvl lvl (allSigmaOrPiB_tail hΓ) hΔ pf)
  | .weakR φ pf => extract_weakR φ (vi_extract_lvl lvl hΓ (allSigmaOrPiB_tail hΔ) pf)
  | .contrL φ pf =>
      extract_contrL φ (vi_extract_lvl lvl (allSigmaOrPiB_cons (allSigmaOrPiB_head hΓ) hΓ) hΔ pf)
  | .contrR φ pf =>
      extract_contrR φ (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons (allSigmaOrPiB_head hΔ) hΔ) pf)
  | .exchL φ ψ pf =>
      extract_exchL φ ψ (vi_extract_lvl lvl (allSigmaOrPiB_swap hΓ) hΔ pf)
  | .exchR φ ψ pf =>
      extract_exchR φ ψ (vi_extract_lvl lvl hΓ (allSigmaOrPiB_swap hΔ) pf)
  | .s0LiftL hl pf =>
      extract_s0L hl true (vi_extract_lvl lvl (allSigmaOrPiB_cons (hl.isSigmaOrPiB _) (allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .s0UnliftL hl pf =>
      extract_s0L hl false
        (vi_extract_lvl lvl (allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .s0LiftR hl pf =>
      extract_s0R hl true
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons (hl.isSigmaOrPiB _) (allSigmaOrPiB_tail hΔ)) pf)
  | .s0UnliftR hl pf =>
      extract_s0R hl false
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_tail hΔ)) pf)
  | .negL φ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_neg, isPiB_neg, Bool.or_comm] using allSigmaOrPiB_head hΓ
      extract_negL φ (vi_extract_lvl lvl (allSigmaOrPiB_tail hΓ) (allSigmaOrPiB_cons hφ hΔ) pf)
  | .negR φ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_neg, isPiB_neg, Bool.or_comm] using allSigmaOrPiB_head hΔ
      extract_negR φ (vi_extract_lvl lvl (allSigmaOrPiB_cons hφ hΓ) (allSigmaOrPiB_tail hΔ) pf)
  | .andL φ ψ pf =>
      let ⟨hφ, hψ⟩ := isSigmaOrPiB_and_elim (allSigmaOrPiB_head hΓ)
      extract_andL φ ψ (allSigmaOrPiB_head hΓ)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hφ (allSigmaOrPiB_cons hψ (allSigmaOrPiB_tail hΓ))) hΔ pf)
  | .andR φ ψ pf₁ pf₂ =>
      let ⟨hφ, hψ⟩ := isSigmaOrPiB_and_elim (allSigmaOrPiB_head hΔ)
      extract_andR φ ψ (allSigmaOrPiB_head hΔ)
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons hφ (allSigmaOrPiB_tail hΔ)) pf₁)
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons hψ (allSigmaOrPiB_tail hΔ)) pf₂)
  | .orL φ ψ pf₁ pf₂ =>
      let ⟨hφ, hψ⟩ := isSigmaOrPiB_or_elim (allSigmaOrPiB_head hΓ)
      extract_orL φ ψ (allSigmaOrPiB_head hΓ)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hφ (allSigmaOrPiB_tail hΓ)) hΔ pf₁)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hψ (allSigmaOrPiB_tail hΓ)) hΔ pf₂)
  | .orR φ ψ pf =>
      let ⟨hφ, hψ⟩ := isSigmaOrPiB_or_elim (allSigmaOrPiB_head hΔ)
      extract_orR φ ψ (allSigmaOrPiB_head hΔ)
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons hφ (allSigmaOrPiB_cons hψ (allSigmaOrPiB_tail hΔ))) pf)
  | .impL φ ψ pf₁ pf₂ =>
      let ⟨hφ, hψ⟩ := isSigmaOrPiB_imp_elim (allSigmaOrPiB_head hΓ)
      extract_impL φ ψ (allSigmaOrPiB_head hΓ)
        (vi_extract_lvl lvl (allSigmaOrPiB_tail hΓ) (allSigmaOrPiB_cons hφ hΔ) pf₁)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hψ (allSigmaOrPiB_tail hΓ)) hΔ pf₂)
  | .impR φ ψ pf =>
      let ⟨hφ, hψ⟩ := isSigmaOrPiB_imp_elim (allSigmaOrPiB_head hΔ)
      extract_impR φ ψ (allSigmaOrPiB_head hΔ)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hφ hΓ) (allSigmaOrPiB_cons hψ (allSigmaOrPiB_tail hΔ)) pf)
  | .bAllL x b s φ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_bAll_elim (allSigmaOrPiB_head (allSigmaOrPiB_tail hΓ))
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substNum x s) = true := by
        simpa [isSigmaOrPiB_substNum] using hφ
      extract_bAllL x b s φ
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hsub (allSigmaOrPiB_tail (allSigmaOrPiB_tail hΓ))) hΔ pf)
  | .bAllR x z b φ hΓlow hΔlow hfresh pf =>
      let hΓlow' : AllSigmaOrPiB (lvl + 1) _ := by simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΓlow
      let hΔlow' : AllSigmaOrPiB (lvl + 1) _ := by simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΔlow
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_bAll_elim (allSigmaOrPiB_head hΔ)
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substNum x (.var z)) = true := by
        simpa [isSigmaOrPiB_substNum] using hφ
      extract_bAllR x z b φ hfresh
        (vi_extract_lvl lvl
          (allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) hΓlow')
          (allSigmaOrPiB_cons hsub hΔlow') pf)
  | .bExL x z b φ hΓlow hΔlow hfresh pf =>
      let hΓlow' : AllSigmaOrPiB (lvl + 1) _ := by simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΓlow
      let hΔlow' : AllSigmaOrPiB (lvl + 1) _ := by simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΔlow
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_bEx_elim (allSigmaOrPiB_head hΓ)
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substNum x (.var z)) = true := by
        simpa [isSigmaOrPiB_substNum] using hφ
      extract_bExL x z b φ hfresh
        (vi_extract_lvl lvl
          (allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_cons hsub hΓlow'))
          hΔlow' pf)
  | .bExR x b s φ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_bEx_elim (allSigmaOrPiB_head hΔ)
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substNum x s) = true := by
        simpa [isSigmaOrPiB_substNum] using hφ
      extract_bExR x b s φ
        (vi_extract_lvl lvl (allSigmaOrPiB_tail hΓ) (allSigmaOrPiB_cons hsub (allSigmaOrPiB_tail hΔ)) pf)
  | .exStrR Y t φ F hlen pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΔ)
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substStr Y F) = true := by
        simpa [isSigmaOrPiB_substStr] using hφ
      extract_exStrR Y t φ F hlen (allSigmaOrPiB_head hΔ)
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons hsub (allSigmaOrPiB_tail hΔ)) pf)
  | .exStrRename Y Z t φ hL hZφ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΔ)
      let hren : IsSigmaOrPiB (lvl + 1) (φ.renameStr Y Z) = true := by
        simpa [isSigmaOrPiB_renameStr] using hφ
      extract_exStrRename Y Z t φ hL hZφ (allSigmaOrPiB_head hΔ)
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons hren (allSigmaOrPiB_tail hΔ)) pf)
  | .exStrL Y Z t φ hZL hZt hZΓ hZΔ hZφ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_exStr_elim (allSigmaOrPiB_head hΓ)
      let hren : IsSigmaOrPiB (lvl + 1) (φ.renameStr Y Z) = true := by
        simpa [isSigmaOrPiB_renameStr] using hφ
      extract_exStrL Y Z t φ hZL hZt hZΓ hZΔ hZφ (allSigmaOrPiB_head hΓ)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hren (allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .allStrL Y t φ F hlen pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΓ)
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substStr Y F) = true := by
        simpa [isSigmaOrPiB_substStr] using hφ
      extract_allStrL Y t φ F hlen (allSigmaOrPiB_head hΓ)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hsub (allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .allStrRename Y Z t φ hL hZφ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΓ)
      let hren : IsSigmaOrPiB (lvl + 1) (φ.renameStr Y Z) = true := by
        simpa [isSigmaOrPiB_renameStr] using hφ
      extract_allStrRename Y Z t φ hL hZφ (allSigmaOrPiB_head hΓ)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hren (allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .allStrR Y Z t φ hZL hZt hZΓ hZΔ hZφ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_allStr_elim (allSigmaOrPiB_head hΔ)
      let hren : IsSigmaOrPiB (lvl + 1) (φ.renameStr Y Z) = true := by
        simpa [isSigmaOrPiB_renameStr] using hφ
      extract_allStrR Y Z t φ hZL hZt hZΓ hZΔ hZφ (allSigmaOrPiB_head hΔ)
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons hren (allSigmaOrPiB_tail hΔ)) pf)
  | .comp Y t ψ x hx hYt hYψ => extract_comp lvl Y t ψ x hx hYt hYψ
  | .cut φ hcut pf₁ pf₂ =>
      let hcut' : IsSigmaOrPiB (lvl + 1) φ = true := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hcut
      extract_cut φ hcut
        (vi_extract_lvl lvl hΓ (allSigmaOrPiB_cons hcut' hΔ) pf₁)
        (vi_extract_lvl lvl (allSigmaOrPiB_cons hcut' hΓ) hΔ pf₂)
  | .ind x t φ hφrank hΓlow hΔlow hfresh pfB pfS =>
      let hΓlow' : AllSigmaOrPiB (lvl + 1) _ := by simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΓlow
      let hΔlow' : AllSigmaOrPiB (lvl + 1) _ := by simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΔlow
      let hφsp : IsSigmaOrPiB (lvl + 1) φ = true := by simp [IsSigmaOrPiB, hφrank]
      let hφ0 : IsSigmaOrPiB (lvl + 1) (φ.substNum x .zero) = true := by
        simpa [isSigmaOrPiB_substNum] using hφsp
      let hφ1 : IsSigmaOrPiB (lvl + 1) (φ.substNum x (.add (.var x) .one)) = true := by
        simpa [isSigmaOrPiB_substNum] using hφsp
      extract_ind x t φ hφrank hfresh
        (vi_extract_lvl lvl hΓlow' (allSigmaOrPiB_cons hφ0 hΔlow') pfB)
        (vi_extract_lvl lvl
          (allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) (allSigmaOrPiB_cons hφsp hΓlow'))
          (allSigmaOrPiB_cons hφ1 hΔlow') pfS)

/-- Arbitrary-level (`1 ≤ i`) Cook–Nguyen witnessing theorem for `V^i`:
from any `ViProof i [] [] [.exStr Y t ψ]` with `IsSigmaB i ψ = true`, extract a clocked
`InBM_FP_SigmaP (i - 1)` (`FP^{Σᵖ_{i-1}}`) transducer computing a string witness `S`
of length `t.eval (numEnvOf u) (strEnvOf u)` satisfying `ψ[Y := S]`. -/
theorem vi_sigmaB_i_witnessing {i : Nat} (hi : 1 ≤ i) (Y : Nat) (t : NumTerm) (ψ : SOFormula)
    (hψ : IsSigmaB i ψ = true) (pf : ViProof i [] [] [.exStr Y t ψ]) :
    ∃ f : Word → Word, InBM_FP_SigmaP (i - 1) f ∧
      ∀ (u : Word),
        (f u).length = t.eval (numEnvOf u) (strEnvOf u) ∧
        satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (f u)) ψ := by
  obtain ⟨lvl, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one]
  have hEx : IsSigmaOrPiB (lvl + 1) (.exStr Y t ψ) = true := by
    simp [IsSigmaOrPiB, isSigmaB_succ_exStr, hψ]
  let ext := vi_extract_lvl lvl (by rfl) (allSigmaOrPiB_cons hEx (by rfl)) pf
  have hPm := isStrictPiD_exStr_false lvl Y t ψ
  have hInEmpty : ∀ u : Word,
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl [] [.exStr Y t ψ]) [] = true := by
    intro u
    simp [inSlotsD, AllWitCheck, allWitCheckFrom, inRightSlotD, hPm]
  by_cases hD : IsDeltaB (lvl + 1) (.exStr Y t ψ) = true
  · obtain ⟨_, hSlow, _⟩ := isDeltaB_exStr_inner hD
    have hlowSp : IsSigmaOrPiB lvl (.exStr Y t ψ) = true := by simp [IsSigmaOrPiB, hSlow]
    refine ⟨prefixFindStr Y t ψ, prefixFindStr_inBM_FP_SigmaP lvl Y t ψ hlowSp, fun u => ?_⟩
    have hout := ext.sound u [] (fun _ hp => by cases hp) (hInEmpty u)
    dsimp only [outSlotsD] at hout
    simp only [List.filterMap_nil, List.filterMap_cons, outRightSlotD, hPm, Bool.false_eq_true,
      ↓reduceIte, List.append_nil] at hout
    dsimp only [ExistsWitCheck] at hout
    rw [existsWitCheckFrom_cons, existsWitCheckFrom, Bool.or_false] at hout
    have hsat := checkWitD_sound lvl (.exStr Y t ψ) true (numEnvOf u) (strEnvOf u) _ hout
    exact prefixFindStr_sound Y t ψ u hsat
  · have hDf : IsDeltaB (lvl + 1) (.exStr Y t ψ) = false := Bool.eq_false_iff.mpr hD
    let f : Word → Word := fun u => fstWord (fstWord (ext.fn (pairWord u [])))
    refine ⟨f, inBM_FP_SigmaP_fst (inBM_FP_SigmaP_fst (inBM_FP_SigmaP_comp ext.poly
      (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_id (lvl := lvl)) (inBM_FP_SigmaP_const [])))),
      fun u => ?_⟩
    have hout := ext.sound u [] (fun _ hp => by cases hp) (hInEmpty u)
    dsimp only [outSlotsD] at hout
    simp only [List.filterMap_nil, List.filterMap_cons, outRightSlotD, hPm, Bool.false_eq_true,
      ↓reduceIte, List.append_nil] at hout
    dsimp only [ExistsWitCheck] at hout
    rw [existsWitCheckFrom_cons, existsWitCheckFrom, Bool.or_false] at hout
    rw [checkWitD.eq_def] at hout
    simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hout
    dsimp only [f]
    refine ⟨?_, ?_⟩
    · simpa [getSlot] using hout.1.2
    · simpa [getSlot] using checkWitD_sound lvl ψ true (numEnvOf u) _ _ hout.2

end ViQuantifierAndIndExtractors

end PNP.SecondOrderPHHierarchy

