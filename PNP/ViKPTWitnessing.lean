/-
Copyright (c) 2026 P=NP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: P=NP Formalization Team
-/
import PNP.ViKPTWitnessingCore

/-!
# KPT Witnessing for `V^i`: Two-Premise Rules, Quantifier Rules, and Main Extraction

This module completes the Krajíček–Pudlák–Takeuti (KPT) witnessing extraction for `V^{lvl+1}`
(`ViProof (lvl + 1)`) targeting `Σ^B_{lvl+2}` formulas `∃Y ≤ t₁, ∀Z ≤ t₂, ψg` (`ψg ∈ Σ^B_lvl ∪ Π^B_lvl`)
on top of `PNP.ViKPTWitnessingCore`:

1. **Propositional Two-Premise Rules & Cut (`KPTPropAndCutRules`):**
   - `kpt_orR`, `kpt_impR`, `kpt_andR`, `kpt_orL`, `kpt_impL`, and `kpt_cut` built over
     `kpt_transform`, `kpt_altBranch`, `kpt_seqSlotCombine`, `kpt_adaptRightNeg`, and
     `kpt_adaptLeftPos`.
2. **Bounded & Second-Order Quantifier Rules (`KPTQuantifierRules`):**
   - `kpt_bAllL`, `kpt_bExR`, low second-order quantifier rules (`kpt_exStrR_low`,
     `kpt_exStrRename_low`, `kpt_allStrL`, `kpt_allStrRename`, `kpt_exStrL`, `kpt_allStrR`), and
     interactive goal-asking rules (`kpt_exStrR_goal`, `kpt_exStrRename_goal`) advancing
     `LinearKPT.ask`.
3. **Full `V^i` KPT Witnessing Theorem (`ViKPTMainTheorem`):**
   - `vi_kpt_extract_lvl` covering all constructors of `ViProof (lvl + 1)`, plus top-level
     `vi_sigmaB_succ_kpt_witnessing` and bare-word `vi_sigmaB_succ_kpt_witnessing_delta`.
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

section KPTPropAndCutRules

private theorem kpt_ne_goal_of_low {lvl : Nat} {G φ : SOFormula}
    (hG : IsSigmaOrPiB (lvl + 1) G = false) (hφ : IsSigmaOrPiB (lvl + 1) φ = true) :
    φ ≠ G := by
  intro heq; subst heq; rw [hG] at hφ; cases hφ

private theorem kpt_allSigmaOrPiB_head {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h : AllSigmaOrPiB r (φ :: Γ) = true) : IsSigmaOrPiB r φ = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true] at h
  exact h.1

private theorem kpt_allSigmaOrPiB_tail {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h : AllSigmaOrPiB r (φ :: Γ) = true) : AllSigmaOrPiB r Γ = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true] at h
  exact h.2

private theorem kpt_allSigmaOrPiB_cons {r : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (h1 : IsSigmaOrPiB r φ = true) (h2 : AllSigmaOrPiB r Γ = true) :
    AllSigmaOrPiB r (φ :: Γ) = true := by
  simp only [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private theorem kpt_allSigmaOrPiB_swap {r : Nat} {Γ₁ Γ₂ : List SOFormula} {φ ψ : SOFormula}
    (h : AllSigmaOrPiB r (Γ₁ ++ ψ :: φ :: Γ₂) = true) :
    AllSigmaOrPiB r (Γ₁ ++ φ :: ψ :: Γ₂) = true := by
  simp only [AllSigmaOrPiB, List.all_append, List.all_cons, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

private theorem kpt_checkWitD_s0_false (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (φ₀ : SigmaB0Form) (hnsat : ¬ satSO ρ σ (.s0 φ₀)) :
    checkWitD lvl false ρ σ (.s0 φ₀) [] = true := by
  rw [checkWitD.eq_def]
  simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, decide_true,
    Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
  by_contra ht
  exact hnsat ((evalSOBool_iff_satSO (.s0 φ₀) ρ σ).mp (Bool.eq_true_of_not_eq_false ht))

private theorem kpt_checkWitD_s0_contra_false (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (φ₀ : SigmaB0Form) (hsat : satSO ρ σ (.s0 φ₀)) (w : Word) :
    checkWitD lvl false ρ σ (.s0 φ₀) w = false := by
  rw [checkWitD.eq_def]
  have hev : evalSOBool ρ σ (.s0 φ₀) = true := (evalSOBool_iff_satSO (.s0 φ₀) ρ σ).mpr hsat
  simp [IsDeltaB, hev]

private theorem kpt_checkWitD_updateStr_rename {lvl Y Z : Nat} {φ : SOFormula}
    (hZφ : Z = Y ∨ φ.hasStrVar Z = false) {pol : Bool} {ρ : Nat → Nat} {σ : Nat → Word}
    {s w : Word} :
    checkWitD lvl pol ρ (updateEnv (updateEnv σ Z s) Y s) φ w =
      checkWitD lvl pol ρ (updateEnv σ Y s) φ w := by
  rcases hZφ with rfl | hnoZ
  · simp [SecondOrderPSpaceExpArith.updateEnv_idem]
  · by_cases hZY : Z = Y
    · subst hZY; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
    · rw [SecondOrderPSpaceExpArith.updateEnv_comm σ s s hZY]
      exact checkWitD_congr_freeStr lvl φ pol ρ _ _ w fun X hX => by
        by_cases hXZ : X = Z
        · subst hXZ
          exfalso
          have hfalse := SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hnoZ
          simp [hfalse] at hX
        · simp [updateEnv, hXZ]

private theorem kpt_existsWitCheck_updateStr_unused_list {lvl Yg : Nat} {t₁ : NumTerm}
    {Zg : Nat} {t₂ : NumTerm} {ψg : SOFormula} {G : SOFormula} {Γ Δ : List SOFormula} {Z : Nat}
    (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false) (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
    (s : Word) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word)
    (hG : G = kptGoal Yg t₁ Zg t₂ ψg := by rfl) :
    ExistsWitCheck lvl ρ (updateEnv σ Z s)
      ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl) ++
        Γ.filterMap (outLeftSlotD lvl)) w =
      ExistsWitCheck lvl ρ σ
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl) ++
          Γ.filterMap (outLeftSlotD lvl)) w := by
  subst hG
  change ExistsWitCheck lvl ρ (updateEnv σ Z s)
      (outSlotsKPT lvl (kptGoal Yg t₁ Zg t₂ ψg) Γ Δ) w =
    ExistsWitCheck lvl ρ σ (outSlotsKPT lvl (kptGoal Yg t₁ Zg t₂ ψg) Γ Δ) w
  exact existsWitCheck_updateStr_unused _ Z _ _ _ _ _
    (hasFreeStrVar_false_of_mem_outSlotsKPT hZΓ hZΔ)

private theorem kpt_allWitCheck_updateStr_unused_list (lvl Z : Nat) {Γ Δ : List SOFormula}
    (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false) (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
    (s : Word) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    AllWitCheck lvl ρ (updateEnv σ Z s)
      (Γ.filterMap (inLeftSlotD lvl) ++ Δ.filterMap (inRightSlotD lvl)) w =
      AllWitCheck lvl ρ σ
        (Γ.filterMap (inLeftSlotD lvl) ++ Δ.filterMap (inRightSlotD lvl)) w := by
  change AllWitCheck lvl ρ (updateEnv σ Z s) (inSlotsD lvl Γ Δ) w =
    AllWitCheck lvl ρ σ (inSlotsD lvl Γ Δ) w
  exact allWitCheck_updateStr_unused _ Z _ _ _ _ _
    (hasFreeStrVar_false_of_mem_inSlotsD hZΓ hZΔ)

private theorem kpt_checkWitDVec_getSlot {x : Nat}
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
      · have ih := kpt_checkWitDVec_getSlot hc.2 hgt (by omega)
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        rw [hsub, nthSlot_eq_getSlot, getSlot_succ_sndWord, ← nthSlot_eq_getSlot]
        exact ih

/-- Helper combining two adapted `LinearKPT` machines via `LinearKPT.altChoose`. -/
private def kpt_combineAltRaw {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (useLeft : Word → Bool) (huse : InBM_FP_SigmaP lvl (fun p => [useLeft p]))
    {r₁ r₂ : Nat} (k₁ : LinearKPT lvl r₁) (k₂ : LinearKPT lvl r₂)
    (in₁ : Word → Word) (hin₁ : InBM_FP_SigmaP lvl in₁)
    (in₂ : Word → Word) (hin₂ : InBM_FP_SigmaP lvl in₂)
    (hRun : ∀ u₀ u rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      (kptGoal Y t₁ Z t₂ ψg ∈ Δ → SameGEnv (kptGoal Y t₁ Z t₂ ψg) u₀ u) →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
      (useLeft (pairWord u rawIn) = true →
        k₁.Runs Y t₁ Z t₂ ψg
          (fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
            (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψg) Γ Δ) rawOut = true)
          u₀ (pairWord (pairWord u₀ (pairWord u (in₁ (pairWord u rawIn)))) [])) ∧
      (useLeft (pairWord u rawIn) = false →
        k₂.Runs Y t₁ Z t₂ ψg
          (fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
            (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψg) Γ Δ) rawOut = true)
          u₀ (pairWord (pairWord u₀ (pairWord u (in₂ (pairWord u rawIn)))) []))) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ Δ := by
  let m₁ := k₁.precompSt (fun st => pairWord (kptU0 st) (pairWord (kptU st) (in₁ (sndWord st))))
    (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU)
        (inBM_FP_SigmaP_comp hin₁ (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
  let m₂ := k₂.precompSt (fun st => pairWord (kptU0 st) (pairWord (kptU st) (in₂ (sndWord st))))
    (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU)
        (inBM_FP_SigmaP_comp hin₂ (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
  refine ⟨r₂ + r₁,
    LinearKPT.altChoose (fun st => useLeft (sndWord st))
      (inBM_FP_SigmaP_comp huse (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))
      (kptDummy t₁) (kptDummy_inBM lvl t₁) m₁ m₂,
    ?_⟩
  intro u₀ u rawIn hLen hG hIn
  refine LinearKPT.altChoose_runs _ _ _ _ m₁ m₂ (pairWord u₀ (pairWord u rawIn)) []
    (kptDummy_len t₁ u₀ (pairWord u rawIn)) ?_ ?_
  · intro hT
    simp only [sndWord_pairWord] at hT
    refine LinearKPT.precompSt_runs _ _ k₁ _ _ ?_
    simpa [kptU0, kptU] using (hRun u₀ u rawIn hLen hG hIn).1 hT
  · intro hF
    simp only [sndWord_pairWord] at hF
    refine LinearKPT.precompSt_runs _ _ k₂ _ _ ?_
    simpa [kptU0, kptU] using (hRun u₀ u rawIn hLen hG hIn).2 hF

/-- Right disjunction (`Γ ⊢ or a b :: Δ` from `Γ ⊢ a :: b :: Δ`). -/
def kpt_orR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hane : a ≠ kptGoal Y t₁ Z t₂ ψg) (hbne : b ≠ kptGoal Y t₁ Z t₂ ψg)
    (hab : IsSigmaOrPiB (lvl + 1) (.or a b) = true)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (a :: b :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (.or a b :: Δ) := by
  let G := kptGoal Y t₁ Z t₂ ψg
  have horNe : SOFormula.or a b ≠ G := fun h => by dsimp only [G, kptGoal] at h; cases h
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  by_cases hP : isStrictPiD lvl (.or a b) = true
  · let inFn : Word → Word := fun p =>
      let w0 := getSlot glen (sndWord p)
      let rem0 := removeAtSlot glen (sndWord p)
      let remB := if isStrictPiD lvl b then insertAtSlot glen (sndWord w0) rem0 else rem0
      if isStrictPiD lvl a then insertAtSlot glen (fstWord w0) remB else remB
    let outFn : Word → Word := fun q =>
      let wp := sndWord q
      let wp1 := if isStrictPiD lvl a then wp else removeAtSlot 0 wp
      if isStrictPiD lvl b then wp1 else removeAtSlot 0 wp1
    have hinFn : InBM_FP_SigmaP lvl inFn := by
      dsimp only [inFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_insertAtSlot glen
          (core_fst_of (core_getSlot glen core_snd))
          (core_insertAtSlot glen (core_snd_of (core_getSlot glen core_snd))
            (core_removeAtSlot glen core_snd)))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_insertAtSlot glen
          (core_fst_of (core_getSlot glen core_snd)) (core_removeAtSlot glen core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_insertAtSlot glen
          (core_snd_of (core_getSlot glen core_snd)) (core_removeAtSlot glen core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot glen core_snd)
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd)
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd)
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 (core_removeAtSlot 0 core_snd))
    refine kpt_transform ext inFn hinFn outFn houtFn
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact absurd rfl hane
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact absurd rfl hbne
          · exact List.mem_cons_of_mem _ hm2) ?_ ?_
    · intro u rawIn _ hIn
      have hDab : IsDeltaB (lvl + 1) (.or a b) = false := by
        simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
        simp [IsDeltaB, hP.2]
      dsimp only [inFn, inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord] at hIn ⊢
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hw0 := hIn.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      by_cases hA : isStrictPiD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true]
      · rw [allWitCheck_insertAtSlot, Bool.and_eq_true, allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hw0.1.2, hw0.2, hIn.2⟩
      · rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hw0.1.2, hIn.2⟩
      · rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hw0.2, hIn.2⟩
      · exact hIn.2
    · intro u rawIn rawOut _ hIn hOut
      have hDab : IsDeltaB (lvl + 1) (.or a b) = false := by
        simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
        simp [IsDeltaB, hP.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hw0 := hIn.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      rw [outSlotsKPT_cons_ne horNe]
      rw [outSlotsKPT_cons_ne hane, outSlotsKPT_cons_ne hbne] at hOut
      dsimp only [outFn, outSlotsKPT, G] at hOut ⊢
      simp only [outRightSlotD, hP, ↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hOut ⊢
      by_cases hA : isStrictPiD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, List.cons_append] at hOut ⊢
      · exact hOut
      · exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, b) rawOut
          (checkWitD_contra_true hw0.2) hOut
      · exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, a) rawOut
          (checkWitD_contra_true hw0.1.2) hOut
      · have h1 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((true, b) :: ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap
            (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl))) (true, a) rawOut
          (checkWitD_contra_true hw0.1.2) hOut
        exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, b) _
          (checkWitD_contra_true hw0.2) h1
  · have hPf : isStrictPiD lvl (.or a b) = false := Bool.eq_false_iff.mpr hP
    obtain ⟨hAf, hBf⟩ := kpt_strictPi_or_false hab hPf
    let outFn : Word → Word := fun q =>
      let u := fstWord (fstWord q)
      let wp := sndWord q
      let wa := getSlot 0 wp
      let wb := getSlot 1 wp
      let wOr :=
        if IsDeltaB (lvl + 1) (.or a b) then []
        else if checkWitD lvl true (numEnvOf u) (strEnvOf u) a wa then pairWord [false] wa
        else pairWord [true] wb
      pairWord wOr (removeAtSlot 0 (removeAtSlot 0 wp))
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]
      by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
      · simp only [hD, ↓reduceIte]
        exact inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 (core_removeAtSlot 0 core_snd)))
      · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
        simp only [hDf, Bool.false_eq_true, ↓reduceIte]
        have hchk : InBM_FP_SigmaP lvl (fun q =>
            [checkWitD lvl true (numEnvOf (fstWord (fstWord q)))
              (strEnvOf (fstWord (fstWord q))) a (getSlot 0 (sndWord q))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
            (corePolyTimeFn_to_inBM_FP_SigmaP
              (core_pair (core_fst_of core_fst) (core_getSlot 0 core_snd)))).of_eq
            fun _ => by simp
        have hwOr := inBM_FP_SigmaP_ite hchk
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_const [false]) (core_getSlot 0 core_snd)))
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_const [true]) (core_getSlot 1 core_snd)))
        exact inBM_FP_SigmaP_pair hwOr
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 (core_removeAtSlot 0 core_snd)))
    refine kpt_transform ext (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      outFn houtFn
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact absurd rfl hane
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact absurd rfl hbne
          · exact List.mem_cons_of_mem _ hm2) ?_ ?_
    · intro u rawIn _ hIn
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inRightSlotD, hPf, hAf, hBf] using hIn
    · intro u _ rawOut _ _ hOut
      rw [outSlotsKPT_cons_ne horNe]
      rw [outSlotsKPT_cons_ne hane, outSlotsKPT_cons_ne hbne] at hOut
      dsimp only [outFn, outSlotsKPT, G] at hOut ⊢
      simp only [outRightSlotD, hPf, hAf, hBf, Bool.false_eq_true, ↓reduceIte,
        fstWord_pairWord, sndWord_pairWord, List.cons_append] at hOut ⊢
      set wa := getSlot 0 rawOut
      set wb := getSlot 1 rawOut
      have hwb : getSlot 0 (removeAtSlot 0 rawOut) = wb := by
        rw [removeAtSlot, getSlot_packAppend_self]
        dsimp only [wb]
        rw [getSlot_dropSlots]
      by_cases ha : checkWitD lvl true (numEnvOf u) (strEnvOf u) a wa = true
      · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, .or a b) _ _ ?_
        by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
        · simp only [hD, ↓reduceIte]
          have hsa : satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a true _ _ wa ha
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
          exact (evalSOBool_iff_satSO (.or a b) _ _).mpr (Or.inl hsa)
        · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
          simp only [hDf, Bool.false_eq_true, ↓reduceIte, ha]
          rw [checkWitD.eq_def]
          simp [hDf, ha]
      · by_cases hb : checkWitD lvl true (numEnvOf u) (strEnvOf u) b wb = true
        · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, .or a b) _ _ ?_
          by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
          · simp only [hD, ↓reduceIte]
            have hsb : satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b true _ _ wb hb
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
            exact (evalSOBool_iff_satSO (.or a b) _ _).mpr (Or.inr hsb)
          · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, ha]
            rw [checkWitD.eq_def]
            simp [hDf, hb]
        · have haf : checkWitD lvl true (numEnvOf u) (strEnvOf u) a wa = false :=
            Bool.eq_false_iff.mpr ha
          have hbf : checkWitD lvl true (numEnvOf u) (strEnvOf u) b wb = false :=
            Bool.eq_false_iff.mpr hb
          have hOut1 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
            ((true, b) :: ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap
              (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl))) (true, a) rawOut haf hOut
          have hOut2 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, b) _
            (by simp only [List.length_nil]; rw [hwb]; exact hbf) hOut1
          exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, .or a b) _ _ hOut2

/-- Right implication (`Γ ⊢ imp a b :: Δ` from `a :: Γ ⊢ b :: Δ`). -/
def kpt_impR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hbne : b ≠ kptGoal Y t₁ Z t₂ ψg)
    (hab : IsSigmaOrPiB (lvl + 1) (.imp a b) = true)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L (a :: Γ) (b :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (.imp a b :: Δ) := by
  let G := kptGoal Y t₁ Z t₂ ψg
  have himpNe : SOFormula.imp a b ≠ G := fun h => by dsimp only [G, kptGoal] at h; cases h
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hP : isStrictPiD lvl (.imp a b) = true
  · let inFn : Word → Word := fun p =>
      let w0 := getSlot glen (sndWord p)
      let rem0 := removeAtSlot glen (sndWord p)
      let rem1 := if isStrictPiD lvl b then insertAtSlot glen (sndWord w0) rem0 else rem0
      if isStrictSigmaD lvl a then pairWord (fstWord w0) rem1 else rem1
    let outFn : Word → Word := fun q =>
      let wp := sndWord q
      let wp1 := if isStrictPiD lvl b then wp else removeAtSlot 0 wp
      if isStrictSigmaD lvl a then wp1 else removeAtSlot dlenK wp1
    have hinFn : InBM_FP_SigmaP lvl inFn := by
      dsimp only [inFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_pair
          (core_fst_of (core_getSlot glen core_snd))
          (core_insertAtSlot glen (core_snd_of (core_getSlot glen core_snd))
            (core_removeAtSlot glen core_snd)))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_pair
          (core_fst_of (core_getSlot glen core_snd)) (core_removeAtSlot glen core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_insertAtSlot glen
          (core_snd_of (core_getSlot glen core_snd)) (core_removeAtSlot glen core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot glen core_snd)
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true]
      · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd)
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK (core_removeAtSlot 0 core_snd))
    refine kpt_transform ext inFn hinFn outFn houtFn
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hbne
        · exact List.mem_cons_of_mem _ hm') ?_ ?_
    · intro u rawIn _ hIn
      have hDab : IsDeltaB (lvl + 1) (.imp a b) = false := by
        simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
        simp [IsDeltaB, hP.2]
      dsimp only [inFn, inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord] at hIn ⊢
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hw0 := hIn.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true <;>
        simp only [inLeftSlotD, hA, hB, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      · dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        refine ⟨hw0.1.2, ?_⟩
        change AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (Γ.filterMap (inLeftSlotD lvl) ++ (false, b) ::
            (Δ.filterMap (inRightSlotD lvl)))
          (insertAtSlot glen (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn)) = true
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hw0.2, hIn.2⟩
      · dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        exact ⟨hw0.1.2, hIn.2⟩
      · change AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (Γ.filterMap (inLeftSlotD lvl) ++ (false, b) ::
            (Δ.filterMap (inRightSlotD lvl)))
          (insertAtSlot glen (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn)) = true
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hw0.2, hIn.2⟩
      · exact hIn.2
    · intro u rawIn rawOut _ hIn hOut
      have hDab : IsDeltaB (lvl + 1) (.imp a b) = false := by
        simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
        simp [IsDeltaB, hP.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hw0 := hIn.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      rw [outSlotsKPT_cons_ne himpNe]
      rw [outSlotsKPT_cons_ne hbne] at hOut
      dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen, G] at hOut ⊢
      simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, hP, ↓reduceIte,
        fstWord_pairWord, sndWord_pairWord] at hOut ⊢
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, List.cons_append] at hOut ⊢
      · exact hOut
      · exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, b) rawOut
          (checkWitD_contra_true hw0.2) hOut
      · exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, a) rawOut
          (checkWitD_contra_false hw0.1.2) hOut
      · have h1 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            (false, a) :: Γ.filterMap (outLeftSlotD lvl)) (true, b) rawOut
          (checkWitD_contra_true hw0.2) hOut
        exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, a) _
          (checkWitD_contra_false hw0.1.2) h1
  · have hPf : isStrictPiD lvl (.imp a b) = false := Bool.eq_false_iff.mpr hP
    obtain ⟨hAf, hBf⟩ := kpt_strictPi_imp_false hab hPf
    let outFn : Word → Word := fun q =>
      let u := fstWord (fstWord q)
      let wp := sndWord q
      let wb := getSlot 0 wp
      let wa := getSlot (dlenK + 1) wp
      let wImp :=
        if IsDeltaB (lvl + 1) (.imp a b) then []
        else if checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa then pairWord [false] wa
        else pairWord [true] wb
      pairWord wImp (removeAtSlot dlenK (removeAtSlot 0 wp))
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]
      by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
      · simp only [hD, ↓reduceIte]
        exact inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_removeAtSlot dlenK (core_removeAtSlot 0 core_snd)))
      · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
        simp only [hDf, Bool.false_eq_true, ↓reduceIte]
        have hchk : InBM_FP_SigmaP lvl (fun q =>
            [checkWitD lvl false (numEnvOf (fstWord (fstWord q)))
              (strEnvOf (fstWord (fstWord q))) a (getSlot (dlenK + 1) (sndWord q))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
            (corePolyTimeFn_to_inBM_FP_SigmaP
              (core_pair (core_fst_of core_fst) (core_getSlot (dlenK + 1) core_snd)))).of_eq
            fun _ => by simp
        have hwImp := inBM_FP_SigmaP_ite hchk
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_const [false]) (core_getSlot (dlenK + 1) core_snd)))
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_const [true]) (core_getSlot 0 core_snd)))
        exact inBM_FP_SigmaP_pair hwImp
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_removeAtSlot dlenK (core_removeAtSlot 0 core_snd)))
    refine kpt_transform ext (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      outFn houtFn
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hbne
        · exact List.mem_cons_of_mem _ hm') ?_ ?_
    · intro u rawIn _ hIn
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inLeftSlotD, inRightSlotD, hPf, hAf, hBf] using hIn
    · intro u _ rawOut _ _ hOut
      rw [outSlotsKPT_cons_ne himpNe]
      rw [outSlotsKPT_cons_ne hbne] at hOut
      dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen, G] at hOut ⊢
      simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, hPf, hAf, hBf,
        Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.cons_append]
        at hOut ⊢
      set wb := getSlot 0 rawOut
      set wa := getSlot (((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap
        (outRightSlotD lvl)).length + 1) rawOut
      have hwa : getSlot ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap
          (outRightSlotD lvl)).length (removeAtSlot 0 rawOut) = wa := by
        dsimp only [removeAtSlot, packAppend]
        rw [getSlot_dropSlots, Nat.add_comm]
      by_cases ha : checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa = true
      · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, .imp a b) _ _ ?_
        by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
        · simp only [hD, ↓reduceIte]
          have hna : ¬ satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a false _ _ wa ha
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
          exact (evalSOBool_iff_satSO (.imp a b) _ _).mpr fun hsa => False.elim (hna hsa)
        · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
          simp only [hDf, Bool.false_eq_true, ↓reduceIte, ha]
          rw [checkWitD.eq_def]
          simp [hDf, ha]
      · by_cases hb : checkWitD lvl true (numEnvOf u) (strEnvOf u) b wb = true
        · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, .imp a b) _ _ ?_
          by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
          · simp only [hD, ↓reduceIte]
            have hsb : satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b true _ _ wb hb
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
            exact (evalSOBool_iff_satSO (.imp a b) _ _).mpr fun _ => hsb
          · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, ha]
            rw [checkWitD.eq_def]
            simp [hDf, hb]
        · have haf : checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa = false :=
            Bool.eq_false_iff.mpr ha
          have hbf : checkWitD lvl true (numEnvOf u) (strEnvOf u) b wb = false :=
            Bool.eq_false_iff.mpr hb
          have hOut1 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              (false, a) :: Γ.filterMap (outLeftSlotD lvl)) (true, b) rawOut hbf hOut
          have hOut2 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, a) _
            (by simp only [List.length_nil]; rw [hwa]; exact haf) hOut1
          exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, .imp a b) _ _ hOut2

/-- Right conjunction (`Γ ⊢ and a b :: Δ` from `Γ ⊢ a :: Δ` and `Γ ⊢ b :: Δ`). -/
def kpt_andR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hane : a ≠ kptGoal Y t₁ Z t₂ ψg) (hbne : b ≠ kptGoal Y t₁ Z t₂ ψg)
    (hab : IsSigmaOrPiB (lvl + 1) (.and a b) = true)
    (ext₁ : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (a :: Δ))
    (ext₂ : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (b :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (.and a b :: Δ) := by
  let G := kptGoal Y t₁ Z t₂ ψg
  have handNe : SOFormula.and a b ≠ G := fun h => by dsimp only [G, kptGoal] at h; cases h
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  by_cases hP : isStrictPiD lvl (.and a b) = true
  · have ha := kpt_adaptRightNeg a hane ext₁
    have hb := kpt_adaptRightNeg b hbne ext₂
    let useLeft : Word → Bool := fun p =>
      let u := fstWord p
      let w0 := getSlot glen (sndWord p)
      (fstWord w0 == [false]) && checkWitD lvl false (numEnvOf u) (strEnvOf u) a (sndWord w0)
    have huse : InBM_FP_SigmaP lvl (fun p => [useLeft p]) := by
      have heqF : InBM_FP_SigmaP lvl (fun p => [fstWord (getSlot glen (sndWord p)) == [false]]) :=
        (inBM_FP_SigmaP_wordEq
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_getSlot glen core_snd)))
          (inBM_FP_SigmaP_const [false])).of_eq fun p => by
          by_cases hw : fstWord (getSlot glen (sndWord p)) = [false] <;> simp [hw]
      have hchkA : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (sndWord (getSlot glen (sndWord p)))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_snd_of (core_getSlot glen core_snd))))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_andBool heqF hchkA
    let inSub : Word → Word := fun p =>
      pairWord (sndWord (getSlot glen (sndWord p))) (removeAtSlot glen (sndWord p))
    have hinSub : InBM_FP_SigmaP lvl inSub :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_snd_of (core_getSlot glen core_snd)) (core_removeAtSlot glen core_snd))
    refine kpt_combineAltRaw (Y := Y) (t₁ := t₁) (Z := Z) (t₂ := t₂) (ψg := ψg) (L := L)
      useLeft huse ha.1 hb.1 inSub hinSub inSub hinSub ?_
    intro u₀ u rawIn hLen hG hIn
    have hDab : IsDeltaB (lvl + 1) (.and a b) = false := by
      simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
      simp [IsDeltaB, hP.2]
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
    rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
    have hcases := kpt_checkWitD_and_false_elim hDab hIn.1
    have hG' : G ∈ Δ → SameGEnv G u₀ u := fun hm => hG (List.mem_cons_of_mem _ hm)
    have hInRest : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ)
        (removeAtSlot glen rawIn) = true := hIn.2
    rw [outSlotsKPT_cons_ne handNe]
    simp only [outRightSlotD, hP, ↓reduceIte]
    constructor
    · intro hT
      dsimp only [useLeft] at hT
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hT
      dsimp only [inSub]
      simp only [sndWord_pairWord]
      exact ha.2 u₀ u (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn)
        hLen hG' hInRest hT.2
    · intro hF
      dsimp only [useLeft] at hF
      simp only [fstWord_pairWord, sndWord_pairWord] at hF
      have hbw : checkWitD lvl false (numEnvOf u) (strEnvOf u) b
          (sndWord (getSlot glen rawIn)) = true := by
        rcases hcases with ⟨hfst, haw⟩ | ⟨_, hbw⟩
        · exfalso
          have htru : ((fstWord (getSlot glen rawIn) == [false]) &&
              checkWitD lvl false (numEnvOf u) (strEnvOf u) a (sndWord (getSlot glen rawIn))) = true := by
            simp [glen, hfst, haw]
          exact Bool.false_ne_true (hF.symm.trans htru)
        · exact hbw
      dsimp only [inSub]
      simp only [sndWord_pairWord]
      exact hb.2 u₀ u (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn)
        hLen hG' hInRest hbw
  · have hPf : isStrictPiD lvl (.and a b) = false := Bool.eq_false_iff.mpr hP
    obtain ⟨hAf, hBf⟩ := kpt_strictPi_and_false hab hPf
    let slotPred : Word → Bool := fun q =>
      let u := fstWord (fstWord q)
      let o1 := sndWord q
      checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 o1)
    have hpred : InBM_FP_SigmaP lvl (fun q => [slotPred q]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_fst_of core_fst) (core_getSlot 0 core_snd)))).of_eq fun _ => by
        dsimp only [slotPred]; simp
    let failOut : Word → Word := fun q => pairWord [] (removeAtSlot 0 (sndWord q))
    have hfail : InBM_FP_SigmaP lvl failOut :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_const []) (core_removeAtSlot 0 core_snd))
    let succOut : Word → Word := fun q =>
      let st := fstWord (fstWord q)
      let u := fstWord st
      let o1 := sndWord (fstWord q)
      let o2 := sndWord q
      let wa := getSlot 0 o1
      let wb := getSlot 0 o2
      if checkWitD lvl true (numEnvOf u) (strEnvOf u) b wb then
        pairWord (if IsDeltaB (lvl + 1) (.and a b) then [] else pairWord wa wb) []
      else pairWord [] (removeAtSlot 0 o2)
    have hsucc : InBM_FP_SigmaP lvl succOut := by
      have hchkB : InBM_FP_SigmaP lvl (fun q =>
          [checkWitD lvl true (numEnvOf (fstWord (fstWord (fstWord q))))
            (strEnvOf (fstWord (fstWord (fstWord q)))) b (getSlot 0 (sndWord q))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl b true)
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_fst_of (core_fst_of core_fst)) (core_getSlot 0 core_snd)))).of_eq
          fun _ => by simp
      have hboth : InBM_FP_SigmaP lvl (fun q =>
          pairWord (if IsDeltaB (lvl + 1) (.and a b) then []
            else pairWord (getSlot 0 (sndWord (fstWord q))) (getSlot 0 (sndWord q))) []) := by
        by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const (pairWord [] [])
        · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_pair
            (core_pair (core_getSlot 0 (core_snd_of core_fst)) (core_getSlot 0 core_snd))
            (core_const []))
      exact inBM_FP_SigmaP_ite hchkB hboth
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_const []) (core_removeAtSlot 0 core_snd)))
    refine kpt_seqSlotCombine ext₁ ext₂
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      slotPred hpred failOut hfail
      (fun q => sndWord (fstWord q)) (corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_fst))
      succOut hsucc
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hane
        · exact List.mem_cons_of_mem _ hm')
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hbne
        · exact List.mem_cons_of_mem _ hm') ?_ ?_ ?_
    · intro u rawIn _ hIn
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inRightSlotD, hPf, hAf] using hIn
    · intro u rawIn o₁ _ hIn ho₁ hsp
      dsimp only [slotPred] at hsp
      simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      rw [outSlotsKPT_cons_ne handNe]
      rw [outSlotsKPT_cons_ne hane] at ho₁
      dsimp only [failOut, outSlotsKPT, G] at ho₁ ⊢
      simp only [outRightSlotD, hPf, hAf, Bool.false_eq_true, ↓reduceIte,
        sndWord_pairWord, List.cons_append] at ho₁ ⊢
      exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u) []
        ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
          Γ.filterMap (outLeftSlotD lvl)) (true, .and a b) [] _
        (kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, a) o₁ hsp ho₁)
    · intro u rawIn o₁ _ hIn ho₁ hsp
      refine ⟨?_, ?_⟩
      · dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inRightSlotD, hPf, hBf] using hIn
      · intro o₂ ho₂
        dsimp only [slotPred] at hsp
        simp only [fstWord_pairWord, sndWord_pairWord] at hsp
        rw [outSlotsKPT_cons_ne handNe]
        rw [outSlotsKPT_cons_ne hbne] at ho₂
        dsimp only [succOut, outSlotsKPT, G] at ho₂ ⊢
        simp only [outRightSlotD, hPf, hBf, Bool.false_eq_true, ↓reduceIte,
          fstWord_pairWord, sndWord_pairWord, List.cons_append] at ho₂ ⊢
        by_cases hc₂ : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 0 o₂) = true
        · simp only [hc₂, ↓reduceIte]
          refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, .and a b) _ _ ?_
          by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
          · simp only [hD, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
            exact (evalSOBool_iff_satSO (.and a b) _ _).mpr
              ⟨checkWitD_sound lvl a true _ _ _ hsp, checkWitD_sound lvl b true _ _ _ hc₂⟩
          · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp [hDf, hsp, hc₂]
        · have hc₂f : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 0 o₂) = false :=
            Bool.eq_false_iff.mpr hc₂
          simp only [hc₂f, Bool.false_eq_true, ↓reduceIte]
          exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, .and a b) [] _
            (kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
              ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
                Γ.filterMap (outLeftSlotD lvl)) (true, b) o₂ hc₂f ho₂)

/-- Left disjunction (`or a b :: Γ ⊢ Δ` from `a :: Γ ⊢ Δ` and `b :: Γ ⊢ Δ`). -/
def kpt_orL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.or a b) = true)
    (ext₁ : KPTExtractor lvl Y t₁ Z t₂ ψg L (a :: Γ) Δ)
    (ext₂ : KPTExtractor lvl Y t₁ Z t₂ ψg L (b :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L (.or a b :: Γ) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hS : isStrictSigmaD lvl (.or a b) = true
  · have ha := kpt_adaptLeftPos a ext₁
    have hb := kpt_adaptLeftPos b ext₂
    let useLeft : Word → Bool := fun p =>
      let u := fstWord p
      let w0 := getSlot 0 (sndWord p)
      (fstWord w0 == [false]) && checkWitD lvl true (numEnvOf u) (strEnvOf u) a (sndWord w0)
    have huse : InBM_FP_SigmaP lvl (fun p => [useLeft p]) := by
      have heqF : InBM_FP_SigmaP lvl (fun p => [fstWord (getSlot 0 (sndWord p)) == [false]]) :=
        (inBM_FP_SigmaP_wordEq
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_getSlot 0 core_snd)))
          (inBM_FP_SigmaP_const [false])).of_eq fun p => by
          by_cases hw : fstWord (getSlot 0 (sndWord p)) = [false] <;> simp [hw]
      have hchkA : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (sndWord (getSlot 0 (sndWord p)))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_snd_of (core_getSlot 0 core_snd))))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_andBool heqF hchkA
    let inSub : Word → Word := fun p =>
      pairWord (sndWord (getSlot 0 (sndWord p))) (sndWord (sndWord p))
    have hinSub : InBM_FP_SigmaP lvl inSub :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd))
    refine kpt_combineAltRaw (Y := Y) (t₁ := t₁) (Z := Z) (t₂ := t₂) (ψg := ψg) (L := L)
      useLeft huse ha.1 hb.1 inSub hinSub inSub hinSub ?_
    intro u₀ u rawIn hLen hG hIn
    have hDab : IsDeltaB (lvl + 1) (.or a b) = false := by
      simp only [isStrictSigmaD, Bool.and_eq_true, Bool.not_eq_true'] at hS
      simp [IsDeltaB, hS.2]
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
    dsimp only [AllWitCheck] at hIn
    rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at hIn
    have hcases := kpt_checkWitD_or_true_elim hDab hIn.1
    have hInRest : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) (sndWord rawIn) = true :=
      hIn.2
    dsimp only [outSlotsKPT]
    simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte]
    constructor
    · intro hT
      dsimp only [useLeft] at hT
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hT
      dsimp only [inSub]
      simp only [sndWord_pairWord]
      exact ha.2 u₀ u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen hG hInRest hT.2
    · intro hF
      dsimp only [useLeft] at hF
      simp only [fstWord_pairWord, sndWord_pairWord] at hF
      have hbw : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (sndWord (getSlot 0 rawIn)) = true := by
        rcases hcases with ⟨hfst, haw⟩ | ⟨_, hbw⟩
        · exfalso
          have htru : ((fstWord (getSlot 0 rawIn) == [false]) &&
              checkWitD lvl true (numEnvOf u) (strEnvOf u) a (sndWord (getSlot 0 rawIn))) = true := by
            simp [hfst, haw]
          exact Bool.false_ne_true (hF.symm.trans htru)
        · exact hbw
      dsimp only [inSub]
      simp only [sndWord_pairWord]
      exact hb.2 u₀ u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen hG hInRest hbw
  · have hSf : isStrictSigmaD lvl (.or a b) = false := Bool.eq_false_iff.mpr hS
    obtain ⟨hAf, hBf⟩ := kpt_strictSigma_or_false hab hSf
    let slotPred : Word → Bool := fun q =>
      let u := fstWord (fstWord q)
      let o1 := sndWord q
      checkWitD lvl false (numEnvOf u) (strEnvOf u) a (getSlot dlenK o1)
    have hpred : InBM_FP_SigmaP lvl (fun q => [slotPred q]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_fst_of core_fst) (core_getSlot dlenK core_snd)))).of_eq fun _ => by
        dsimp only [slotPred]; simp
    let failOut : Word → Word := fun q => insertAtSlot dlenK [] (removeAtSlot dlenK (sndWord q))
    have hfail : InBM_FP_SigmaP lvl failOut :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_insertAtSlot dlenK (core_const []) (core_removeAtSlot dlenK core_snd))
    let succOut : Word → Word := fun q =>
      let st := fstWord (fstWord q)
      let u := fstWord st
      let o1 := sndWord (fstWord q)
      let o2 := sndWord q
      let wa := getSlot dlenK o1
      let wb := getSlot dlenK o2
      if checkWitD lvl false (numEnvOf u) (strEnvOf u) b wb then
        insertAtSlot dlenK
          (if IsDeltaB (lvl + 1) (.or a b) then [] else pairWord wa wb)
          (removeAtSlot dlenK o2)
      else insertAtSlot dlenK [] (removeAtSlot dlenK o2)
    have hsucc : InBM_FP_SigmaP lvl succOut := by
      have hchkB : InBM_FP_SigmaP lvl (fun q =>
          [checkWitD lvl false (numEnvOf (fstWord (fstWord (fstWord q))))
            (strEnvOf (fstWord (fstWord (fstWord q)))) b (getSlot dlenK (sndWord q))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl b false)
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_fst_of (core_fst_of core_fst)) (core_getSlot dlenK core_snd)))).of_eq
          fun _ => by simp
      have hwOr : InBM_FP_SigmaP lvl (fun q =>
          if IsDeltaB (lvl + 1) (.or a b) then []
          else pairWord (getSlot dlenK (sndWord (fstWord q))) (getSlot dlenK (sndWord q))) := by
        by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const []
        · exact corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_getSlot dlenK (core_snd_of core_fst)) (core_getSlot dlenK core_snd))
      exact inBM_FP_SigmaP_ite hchkB
        (inBM_FP_SigmaP_insertAtSlot dlenK hwOr
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)))
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_insertAtSlot dlenK (core_const []) (core_removeAtSlot dlenK core_snd)))
    refine kpt_seqSlotCombine ext₁ ext₂
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      slotPred hpred failOut hfail
      (fun q => sndWord (fstWord q)) (corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_fst))
      succOut hsucc id id ?_ ?_ ?_
    · intro u rawIn _ hIn
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inLeftSlotD, hSf, hAf] using hIn
    · intro u rawIn o₁ _ hIn ho₁ hsp
      dsimp only [slotPred] at hsp
      simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      dsimp only [failOut, outSlotsKPT, dlenK, kptOutPrefixLen] at ho₁ ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSf, hAf, Bool.false_eq_true, ↓reduceIte,
        sndWord_pairWord] at ho₁ ⊢
      exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .or a b) [] _
        (kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, a) o₁ hsp ho₁)
    · intro u rawIn o₁ _ hIn ho₁ hsp
      refine ⟨?_, ?_⟩
      · dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, hSf, hBf] using hIn
      · intro o₂ ho₂
        dsimp only [slotPred] at hsp
        simp only [fstWord_pairWord, sndWord_pairWord] at hsp
        dsimp only [succOut, outSlotsKPT] at ho₂ ⊢
        simp only [List.filterMap_cons, outLeftSlotD, hSf, hBf, Bool.false_eq_true, ↓reduceIte,
          fstWord_pairWord, sndWord_pairWord] at ho₂ ⊢
        by_cases hc₂ : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlenK o₂) = true
        · simp only [hc₂, ↓reduceIte]
          dsimp only [dlenK, kptOutPrefixLen] at hsp hc₂ ⊢
          refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .or a b) _ _ ?_
          by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
          · simp only [hD, ↓reduceIte]
            have hna : ¬ satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a false _ _ _ hsp
            have hnb : ¬ satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b false _ _ _ hc₂
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and,
              Bool.not_eq_true']
            by_contra ht
            exact ((evalSOBool_iff_satSO (.or a b) _ _).mp (Bool.eq_true_of_not_eq_false ht)).elim
              hna hnb
          · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              decide_true, Bool.true_and, Bool.and_eq_true]
            exact ⟨by simpa using hsp, by simpa using hc₂⟩
        · have hc₂f : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlenK o₂) = false :=
            Bool.eq_false_iff.mpr hc₂
          simp only [hc₂f, Bool.false_eq_true, ↓reduceIte]
          dsimp only [dlenK, kptOutPrefixLen]
          exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .or a b) [] _
            (kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
              ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
              (Γ.filterMap (outLeftSlotD lvl)) (false, b) o₂ hc₂f ho₂)

/-- Left implication (`imp a b :: Γ ⊢ Δ` from `Γ ⊢ a :: Δ` and `b :: Γ ⊢ Δ`). -/
def kpt_impL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hane : a ≠ kptGoal Y t₁ Z t₂ ψg)
    (hab : IsSigmaOrPiB (lvl + 1) (.imp a b) = true)
    (extL : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (a :: Δ))
    (extR : KPTExtractor lvl Y t₁ Z t₂ ψg L (b :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L (.imp a b :: Γ) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hS : isStrictSigmaD lvl (.imp a b) = true
  · have ha := kpt_adaptRightNeg a hane extL
    have hb := kpt_adaptLeftPos b extR
    let useLeft : Word → Bool := fun p =>
      let u := fstWord p
      let w0 := getSlot 0 (sndWord p)
      (fstWord w0 == [false]) && checkWitD lvl false (numEnvOf u) (strEnvOf u) a (sndWord w0)
    have huse : InBM_FP_SigmaP lvl (fun p => [useLeft p]) := by
      have heqF : InBM_FP_SigmaP lvl (fun p => [fstWord (getSlot 0 (sndWord p)) == [false]]) :=
        (inBM_FP_SigmaP_wordEq
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_getSlot 0 core_snd)))
          (inBM_FP_SigmaP_const [false])).of_eq fun p => by
          by_cases hw : fstWord (getSlot 0 (sndWord p)) = [false] <;> simp [hw]
      have hchkA : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (sndWord (getSlot 0 (sndWord p)))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_snd_of (core_getSlot 0 core_snd))))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_andBool heqF hchkA
    let inSub : Word → Word := fun p =>
      pairWord (sndWord (getSlot 0 (sndWord p))) (sndWord (sndWord p))
    have hinSub : InBM_FP_SigmaP lvl inSub :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd))
    refine kpt_combineAltRaw (Y := Y) (t₁ := t₁) (Z := Z) (t₂ := t₂) (ψg := ψg) (L := L)
      useLeft huse ha.1 hb.1 inSub hinSub inSub hinSub ?_
    intro u₀ u rawIn hLen hG hIn
    have hDab : IsDeltaB (lvl + 1) (.imp a b) = false := by
      simp only [isStrictSigmaD, Bool.and_eq_true, Bool.not_eq_true'] at hS
      simp [IsDeltaB, hS.2]
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
    dsimp only [AllWitCheck] at hIn
    rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at hIn
    have hcases := kpt_checkWitD_imp_true_elim hDab hIn.1
    have hInRest : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) (sndWord rawIn) = true :=
      hIn.2
    dsimp only [outSlotsKPT]
    simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte]
    constructor
    · intro hT
      dsimp only [useLeft] at hT
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hT
      dsimp only [inSub]
      simp only [sndWord_pairWord]
      exact ha.2 u₀ u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen hG hInRest hT.2
    · intro hF
      dsimp only [useLeft] at hF
      simp only [fstWord_pairWord, sndWord_pairWord] at hF
      have hbw : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (sndWord (getSlot 0 rawIn)) = true := by
        rcases hcases with ⟨hfst, haw⟩ | ⟨_, hbw⟩
        · exfalso
          have htru : ((fstWord (getSlot 0 rawIn) == [false]) &&
              checkWitD lvl false (numEnvOf u) (strEnvOf u) a (sndWord (getSlot 0 rawIn))) = true := by
            simp [hfst, haw]
          exact Bool.false_ne_true (hF.symm.trans htru)
        · exact hbw
      dsimp only [inSub]
      simp only [sndWord_pairWord]
      exact hb.2 u₀ u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen hG hInRest hbw
  · have hSf : isStrictSigmaD lvl (.imp a b) = false := Bool.eq_false_iff.mpr hS
    obtain ⟨hAf, hBf⟩ := kpt_strictSigma_imp_false hab hSf
    let slotPred : Word → Bool := fun q =>
      let u := fstWord (fstWord q)
      let o1 := sndWord q
      checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 o1)
    have hpred : InBM_FP_SigmaP lvl (fun q => [slotPred q]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_fst_of core_fst) (core_getSlot 0 core_snd)))).of_eq fun _ => by
        dsimp only [slotPred]; simp
    let failOut : Word → Word := fun q => insertAtSlot dlenK [] (removeAtSlot 0 (sndWord q))
    have hfail : InBM_FP_SigmaP lvl failOut :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_insertAtSlot dlenK (core_const []) (core_removeAtSlot 0 core_snd))
    let succOut : Word → Word := fun q =>
      let st := fstWord (fstWord q)
      let u := fstWord st
      let o1 := sndWord (fstWord q)
      let o2 := sndWord q
      let wa := getSlot 0 o1
      let wb := getSlot dlenK o2
      if checkWitD lvl false (numEnvOf u) (strEnvOf u) b wb then
        insertAtSlot dlenK
          (if IsDeltaB (lvl + 1) (.imp a b) then [] else pairWord wa wb)
          (removeAtSlot dlenK o2)
      else insertAtSlot dlenK [] (removeAtSlot dlenK o2)
    have hsucc : InBM_FP_SigmaP lvl succOut := by
      have hchkB : InBM_FP_SigmaP lvl (fun q =>
          [checkWitD lvl false (numEnvOf (fstWord (fstWord (fstWord q))))
            (strEnvOf (fstWord (fstWord (fstWord q)))) b (getSlot dlenK (sndWord q))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl b false)
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_fst_of (core_fst_of core_fst)) (core_getSlot dlenK core_snd)))).of_eq
          fun _ => by simp
      have hwImp : InBM_FP_SigmaP lvl (fun q =>
          if IsDeltaB (lvl + 1) (.imp a b) then []
          else pairWord (getSlot 0 (sndWord (fstWord q))) (getSlot dlenK (sndWord q))) := by
        by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const []
        · exact corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_getSlot 0 (core_snd_of core_fst)) (core_getSlot dlenK core_snd))
      exact inBM_FP_SigmaP_ite hchkB
        (inBM_FP_SigmaP_insertAtSlot dlenK hwImp
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)))
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_insertAtSlot dlenK (core_const []) (core_removeAtSlot dlenK core_snd)))
    refine kpt_seqSlotCombine extL extR
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      slotPred hpred failOut hfail
      (fun q => sndWord (fstWord q)) (corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_fst))
      succOut hsucc
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hane
        · exact hm')
      id ?_ ?_ ?_
    · intro u rawIn _ hIn
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inLeftSlotD, inRightSlotD, hSf, hAf] using hIn
    · intro u rawIn o₁ _ hIn ho₁ hsp
      dsimp only [slotPred] at hsp
      simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      rw [outSlotsKPT_cons_ne hane] at ho₁
      dsimp only [failOut, outSlotsKPT, dlenK, kptOutPrefixLen] at ho₁ ⊢
      simp only [List.filterMap_cons, outLeftSlotD, outRightSlotD, hSf, hAf, Bool.false_eq_true,
        ↓reduceIte, sndWord_pairWord, List.cons_append] at ho₁ ⊢
      exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .imp a b) [] _
        (kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, a) o₁ hsp ho₁)
    · intro u rawIn o₁ _ hIn ho₁ hsp
      refine ⟨?_, ?_⟩
      · dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, hSf, hBf] using hIn
      · intro o₂ ho₂
        dsimp only [slotPred] at hsp
        simp only [fstWord_pairWord, sndWord_pairWord] at hsp
        dsimp only [succOut, outSlotsKPT] at ho₂ ⊢
        simp only [List.filterMap_cons, outLeftSlotD, hSf, hBf, Bool.false_eq_true, ↓reduceIte,
          fstWord_pairWord, sndWord_pairWord] at ho₂ ⊢
        by_cases hc₂ : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlenK o₂) = true
        · simp only [hc₂, ↓reduceIte]
          dsimp only [dlenK, kptOutPrefixLen] at hsp hc₂ ⊢
          refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .imp a b) _ _ ?_
          by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
          · simp only [hD, ↓reduceIte]
            have hsa : satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a true _ _ _ hsp
            have hnb : ¬ satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b false _ _ _ hc₂
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and,
              Bool.not_eq_true']
            by_contra ht
            exact hnb (((evalSOBool_iff_satSO (.imp a b) _ _).mp (Bool.eq_true_of_not_eq_false ht)) hsa)
          · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              decide_true, Bool.true_and, Bool.and_eq_true]
            exact ⟨by simpa using hsp, by simpa using hc₂⟩
        · have hc₂f : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlenK o₂) = false :=
            Bool.eq_false_iff.mpr hc₂
          simp only [hc₂f, Bool.false_eq_true, ↓reduceIte]
          dsimp only [dlenK, kptOutPrefixLen]
          exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .imp a b) [] _
            (kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
              ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
              (Γ.filterMap (outLeftSlotD lvl)) (false, b) o₂ hc₂f ho₂)

/-- Cut elimination (`Γ ⊢ Δ` from `Γ ⊢ φ :: Δ` and `φ :: Γ ⊢ Δ` at `Σ^B_{lvl+1} ∪ Π^B_{lvl+1}`). -/
def kpt_cut {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (hφ : IsSigmaOrPiB (lvl + 1) φ = true)
    (hφne : φ ≠ kptGoal Y t₁ Z t₂ ψg)
    (extL : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (φ :: Δ))
    (extR : KPTExtractor lvl Y t₁ Z t₂ ψg L (φ :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ Δ := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hS : isStrictSigmaD lvl φ = true
  · have hP : isStrictPiD lvl φ = false := isStrictSigmaD_not_isStrictPiD hS
    let slotPred : Word → Bool := fun q =>
      let u := fstWord (fstWord q)
      checkWitD lvl true (numEnvOf u) (strEnvOf u) φ (getSlot 0 (sndWord q))
    have hpred : InBM_FP_SigmaP lvl (fun q => [slotPred q]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_fst_of core_fst) (core_getSlot 0 core_snd)))).of_eq fun _ => by
        dsimp only [slotPred]; simp
    refine kpt_seqSlotCombine extL extR
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      slotPred hpred
      (fun q => removeAtSlot 0 (sndWord q))
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd))
      (fun q => pairWord (getSlot 0 (sndWord q)) (sndWord (fstWord q)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_getSlot 0 core_snd) (core_snd_of core_fst)))
      (fun q => sndWord q) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hφne
        · exact hm')
      id ?_ ?_ ?_
    · intro u rawIn _ hIn
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inRightSlotD, hP] using hIn
    · intro u rawIn o₁ _ hIn ho₁ hsp
      dsimp only [slotPred] at hsp
      simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      rw [outSlotsKPT_cons_ne hφne] at ho₁
      dsimp only [outSlotsKPT, G] at ho₁ ⊢
      simp only [outRightSlotD, hP, Bool.false_eq_true, ↓reduceIte,
        sndWord_pairWord, List.cons_append] at ho₁ ⊢
      exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
        ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
          Γ.filterMap (outLeftSlotD lvl)) (true, φ) o₁ hsp ho₁
    · intro u rawIn o₁ _ hIn ho₁ hsp
      dsimp only [slotPred] at hsp
      simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      refine ⟨?_, ?_⟩
      · dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, fstWord_pairWord,
          sndWord_pairWord, List.cons_append]
        dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        exact ⟨hsp, hIn⟩
      · intro o₂ ho₂
        dsimp only [outSlotsKPT] at ho₂ ⊢
        simpa [List.filterMap_cons, outLeftSlotD, hS] using ho₂
  · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
    by_cases hP : isStrictPiD lvl φ = true
    · let slotPred : Word → Bool := fun q =>
        let u := fstWord (fstWord q)
        checkWitD lvl false (numEnvOf u) (strEnvOf u) φ (getSlot dlenK (sndWord q))
      have hpred : InBM_FP_SigmaP lvl (fun q => [slotPred q]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ false)
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_fst_of core_fst) (core_getSlot dlenK core_snd)))).of_eq fun _ => by
        dsimp only [slotPred]; simp
      refine kpt_seqSlotCombine extR extL
        (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
        slotPred hpred
        (fun q => removeAtSlot dlenK (sndWord q))
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd))
        (fun q => insertAtSlot glen (getSlot dlenK (sndWord q)) (sndWord (fstWord q)))
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_insertAtSlot glen (core_getSlot dlenK core_snd) (core_snd_of core_fst)))
        (fun q => sndWord q) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
        id
        (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd rfl hφne
          · exact hm') ?_ ?_ ?_
      · intro u rawIn _ hIn
        dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, hSf] using hIn
      · intro u rawIn o₁ _ hIn ho₁ hsp
        dsimp only [slotPred] at hsp
        simp only [fstWord_pairWord, sndWord_pairWord] at hsp
        dsimp only [outSlotsKPT, dlenK, kptOutPrefixLen] at ho₁ ⊢
        simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte,
          sndWord_pairWord] at ho₁ ⊢
        exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, φ) o₁ hsp ho₁
      · intro u rawIn o₁ _ hIn ho₁ hsp
        dsimp only [slotPred] at hsp
        simp only [fstWord_pairWord, sndWord_pairWord] at hsp
        refine ⟨?_, ?_⟩
        · dsimp only [inSlotsD] at hIn ⊢
          simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte, fstWord_pairWord,
            sndWord_pairWord]
          rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
          exact ⟨hsp, hIn⟩
        · intro o₂ ho₂
          rw [outSlotsKPT_cons_ne hφne] at ho₂
          simpa [outRightSlotD, hP] using ho₂
    · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
      have hD : IsDeltaB (lvl + 1) φ = true := isDeltaB_of_not_strict hφ hSf hPf
      let useRight : Word → Bool := fun p =>
        checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ []
      have huse : InBM_FP_SigmaP lvl (fun p => [useRight p]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_const [])))).of_eq
          fun _ => by dsimp only [useRight]; simp
      refine kpt_altBranch useRight huse extR extL
        (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
        (fun q => removeAtSlot dlenK (sndWord q))
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd))
        (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
        (fun q => removeAtSlot 0 (sndWord q))
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd))
        id
        (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd rfl hφne
          · exact hm') ?_ ?_
      · intro u rawIn _ hIn hc
        dsimp only [useRight] at hc
        simp only [fstWord_pairWord] at hc
        refine ⟨?_, ?_⟩
        · dsimp only [inSlotsD] at hIn ⊢
          simpa [List.filterMap_cons, inLeftSlotD, hSf] using hIn
        · intro oR hoR
          dsimp only [outSlotsKPT, dlenK, kptOutPrefixLen] at hoR ⊢
          simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte,
            sndWord_pairWord] at hoR ⊢
          exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, φ) oR (checkWitD_contra_false hc) hoR
      · intro u rawIn _ hIn hcf
        dsimp only [useRight] at hcf
        simp only [fstWord_pairWord] at hcf
        have hnt : ∀ w, checkWitD lvl true (numEnvOf u) (strEnvOf u) φ w = false := by
          intro w
          rw [checkWitD.eq_def]
          rw [checkWitD.eq_def] at hcf
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and] at hcf ⊢
          simp [hcf]
        refine ⟨?_, ?_⟩
        · dsimp only [inSlotsD] at hIn ⊢
          simpa [List.filterMap_cons, inRightSlotD, hPf] using hIn
        · intro oL hoL
          rw [outSlotsKPT_cons_ne hφne] at hoL
          dsimp only [outSlotsKPT, G] at hoL ⊢
          simp only [outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord,
            List.cons_append] at hoL ⊢
          exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
            ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
              Γ.filterMap (outLeftSlotD lvl)) (true, φ) oL (hnt _) hoL

end KPTPropAndCutRules

section KPTQuantifierRules

/-- Bounded universal left rule (`s0 (.lt s b) :: bAll x b φ :: Γ ⊢ Δ` from `φ[x:=s] :: Γ ⊢ Δ`). -/
def kpt_bAllL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (b s : NumTerm) (φ : SOFormula)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L (φ.substNum x s :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L (.s0 (.lt s b) :: .bAll x b φ :: Γ) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let dlenK := kptOutPrefixLen lvl G Δ
  have hsCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval s core_fstNumEnv core_fstStrEnv
  have hbCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  let condFn : Word → Bool := fun p =>
    !(decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
      b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))))
  have hcond : InBM_FP_SigmaP lvl (fun p => [condFn p]) :=
    inBM_FP_SigmaP_notBool
      (corePolyTimeFn_to_inBM_FP_SigmaP ((core_lenLt hsCore hbCore).of_eq fun p => by simp))
  have hSs0 : isStrictSigmaD lvl (.s0 (.lt s b)) = false := by simp [isStrictSigmaD]
  let fallback : Word → Word := fun _ => insertAtSlot dlenK [] []
  have hfallback : InBM_FP_SigmaP lvl fallback := inBM_FP_SigmaP_const _
  by_cases hS : isStrictSigmaD lvl (.bAll x b φ) = true
  · have hSsub : isStrictSigmaD lvl (φ.substNum x s) = true := by
      simpa [isStrictSigmaD_substNum, isStrictSigmaD_bAll] using hS
    let inFn : Word → Word := fun p =>
      pairWord (nthSlot (getSlot 0 (sndWord p)) (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))))
        (sndWord (sndWord p))
    have hinFn : InBM_FP_SigmaP lvl inFn :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_nthSlot (core_getSlot 0 core_snd) hsCore) (core_snd_of core_snd))
    let outFn : Word → Word := fun q => insertAtSlot dlenK [] (sndWord q)
    have houtFn : InBM_FP_SigmaP lvl outFn :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_insertAtSlot dlenK (core_const []) core_snd)
    refine kpt_guardStepU ext condFn hcond fallback hfallback fstWord
      (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) inFn hinFn outFn houtFn ?_ ?_
    · intro u₀ u rawIn _ _ _ hct
      dsimp only [condFn] at hct
      simp only [fstWord_pairWord] at hct
      have hnlt : ¬ s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa [Bool.not_eq_true'] using hct
      dsimp only [fallback, outSlotsKPT, dlenK, kptOutPrefixLen]
      simp only [List.filterMap_cons, outLeftSlotD, hSs0, hS, Bool.false_eq_true, ↓reduceIte]
      exact kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] []
        (kpt_checkWitD_s0_false lvl _ _ _ (by simp [satSO, satSigmaB0, hnlt]))
    · intro u₀ u rawIn hLen hG hIn hcf
      dsimp only [condFn] at hcf
      simp only [fstWord_pairWord] at hcf
      have hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa using hcf
      have hD : IsDeltaB (lvl + 1) (.bAll x b φ) = false := by
        simp [isStrictSigmaD] at hS; simp [IsDeltaB, hS.2]
      simp only [fstWord_pairWord]
      refine ⟨hLen, hG, ?_, ?_⟩
      · dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSs0, hS, hSsub, Bool.false_eq_true,
          ↓reduceIte, List.cons_append] at hIn ⊢
        dsimp only [AllWitCheck] at hIn ⊢
        rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at hIn
        have hSlot := hIn.1
        rw [checkWitD.eq_def] at hSlot
        simp only [hD, Bool.false_eq_true, ↓reduceIte] at hSlot
        have hSub := kpt_checkWitDVec_getSlot (idx := 0)
          (rem := b.eval (numEnvOf u) (strEnvOf u)) (k := s.eval (numEnvOf u) (strEnvOf u))
          hSlot (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at hSub
        have hSub' : checkWitD lvl true (numEnvOf u) (strEnvOf u) (φ.substNum x s)
            (nthSlot (getSlot 0 rawIn) (s.eval (numEnvOf u) (strEnvOf u))) = true := by
          rw [checkWitD_substNum]; exact hSub
        dsimp only [inFn]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift]
        simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true]
        exact ⟨hSub', hIn.2⟩
      · intro rawOut hOut
        dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
        simp only [List.filterMap_cons, outLeftSlotD, hSs0, hS, hSsub, Bool.false_eq_true,
          ↓reduceIte, sndWord_pairWord] at hOut ⊢
        exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] rawOut hOut
  · have hSf : isStrictSigmaD lvl (.bAll x b φ) = false := Bool.eq_false_iff.mpr hS
    have hSsub : isStrictSigmaD lvl (φ.substNum x s) = false := by
      simpa [isStrictSigmaD_substNum, isStrictSigmaD_bAll] using hSf
    let outFn : Word → Word := fun q =>
      let p := fstWord q
      let u := fstWord p
      let rawOut := sndWord q
      let wAll :=
        if IsDeltaB (lvl + 1) (.bAll x b φ) then []
        else pairWord (List.replicate (s.eval (numEnvOf u) (strEnvOf u)) true)
          (getSlot dlenK rawOut)
      insertAtSlot dlenK [] (insertAtSlot dlenK wAll (removeAtSlot dlenK rawOut))
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]
      have hwAll : InBM_FP_SigmaP lvl (fun q =>
          if IsDeltaB (lvl + 1) (.bAll x b φ) then []
          else pairWord (List.replicate (s.eval (numEnvOf (fstWord (fstWord q)))
            (strEnvOf (fstWord (fstWord q)))) true) (getSlot dlenK (sndWord q))) := by
        by_cases hD : IsDeltaB (lvl + 1) (.bAll x b φ) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const []
        · exact corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_comp hsCore core_fst) (core_getSlot dlenK core_snd))
      exact inBM_FP_SigmaP_insertAtSlot dlenK (inBM_FP_SigmaP_const [])
        (inBM_FP_SigmaP_insertAtSlot dlenK hwAll
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)))
    refine kpt_guardStepU ext condFn hcond fallback hfallback fstWord
      (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) (fun p => sndWord p)
      (corePolyTimeFn_to_inBM_FP_SigmaP core_snd) outFn houtFn ?_ ?_
    · intro u₀ u rawIn _ _ _ hct
      dsimp only [condFn] at hct
      simp only [fstWord_pairWord] at hct
      have hnlt : ¬ s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa [Bool.not_eq_true'] using hct
      dsimp only [fallback, outSlotsKPT, dlenK, kptOutPrefixLen]
      simp only [List.filterMap_cons, outLeftSlotD, hSs0, hSf, Bool.false_eq_true, ↓reduceIte]
      exact kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        ((false, .bAll x b φ) :: Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] []
        (kpt_checkWitD_s0_false lvl _ _ _ (by simp [satSO, satSigmaB0, hnlt]))
    · intro u₀ u rawIn hLen hG hIn hcf
      dsimp only [condFn] at hcf
      simp only [fstWord_pairWord] at hcf
      have hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa using hcf
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine ⟨hLen, hG, ?_, ?_⟩
      · dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, hSs0, hSf, hSsub] using hIn
      · intro rawOut hOut
        dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
        simp only [List.filterMap_cons, outLeftSlotD, hSs0, hSf, hSsub, Bool.false_eq_true,
          ↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hOut ⊢
        rw [existsWitCheck_splitAt, Bool.or_eq_true] at hOut
        refine kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          ((false, .bAll x b φ) :: Γ.filterMap (outLeftSlotD lvl))
          (false, .s0 (.lt s b)) [] _ ?_
        rcases hOut with hsub | hrest
        · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .bAll x b φ) _ _ ?_
          by_cases hD : IsDeltaB (lvl + 1) (.bAll x b φ) = true
          · simp only [hD, ↓reduceIte]
            have hnsat : ¬ satSO (numEnvOf u) (strEnvOf u) (φ.substNum x s) :=
              checkWitD_sound lvl (φ.substNum x s) false (numEnvOf u) (strEnvOf u) _ hsub
            have hnsatAll : ¬ satSO (numEnvOf u) (strEnvOf u) (.bAll x b φ) := fun hall =>
              hnsat ((satSO_substNum x s φ (numEnvOf u) (strEnvOf u)).mpr
                (hall (s.eval (numEnvOf u) (strEnvOf u)) hlt))
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true,
              Bool.not_eq_true']
            by_contra ht
            exact hnsatAll ((evalSOBool_iff_satSO (.bAll x b φ) _ _).mp
              (Bool.eq_true_of_not_eq_false ht))
          · simp only [hD, Bool.false_eq_true, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              List.length_replicate, decide_true, Bool.true_and, Bool.and_eq_true]
            refine ⟨decide_eq_true hlt, ?_⟩
            rw [← checkWitD_substNum]; exact hsub
        · exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .bAll x b φ) _ _ hrest

/-- Bounded existential right rule (`s0 (.lt s b) :: Γ ⊢ bEx x b φ :: Δ` from `Γ ⊢ φ[x:=s] :: Δ`). -/
def kpt_bExR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (x : Nat) (b s : NumTerm) (φ : SOFormula)
    (hne' : φ.substNum x s ≠ kptGoal Y t₁ Z t₂ ψg)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (φ.substNum x s :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L (.s0 (.lt s b) :: Γ) (.bEx x b φ :: Δ) := by
  let G := kptGoal Y t₁ Z t₂ ψg
  have hbExNe : SOFormula.bEx x b φ ≠ G := fun h => by dsimp only [G, kptGoal] at h; cases h
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlenK := kptOutPrefixLen lvl G Δ
  let dlenK' := kptOutPrefixLen lvl G (.bEx x b φ :: Δ)
  have hsCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval s core_fstNumEnv core_fstStrEnv
  have hbCore : CorePolyTimeFn (fun p : Word =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  let condFn : Word → Bool := fun p =>
    !(decide (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) <
      b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))))
  have hcond : InBM_FP_SigmaP lvl (fun p => [condFn p]) :=
    inBM_FP_SigmaP_notBool
      (corePolyTimeFn_to_inBM_FP_SigmaP ((core_lenLt hsCore hbCore).of_eq fun p => by simp))
  have hSs0 : isStrictSigmaD lvl (.s0 (.lt s b)) = false := by simp [isStrictSigmaD]
  let fallback : Word → Word := fun _ => insertAtSlot dlenK' [] []
  have hfallback : InBM_FP_SigmaP lvl fallback := inBM_FP_SigmaP_const _
  by_cases hP : isStrictPiD lvl (.bEx x b φ) = true
  · have hPsub : isStrictPiD lvl (φ.substNum x s) = true := by
      simpa [isStrictPiD_substNum, isStrictPiD_bEx] using hP
    let inFn : Word → Word := fun p =>
      insertAtSlot glen
        (nthSlot (getSlot glen (sndWord p)) (s.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))))
        (removeAtSlot glen (sndWord p))
    have hinFn : InBM_FP_SigmaP lvl inFn :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_insertAtSlot glen (core_nthSlot (core_getSlot glen core_snd) hsCore)
          (core_removeAtSlot glen core_snd))
    let outFn : Word → Word := fun q => insertAtSlot dlenK [] (sndWord q)
    have houtFn : InBM_FP_SigmaP lvl outFn :=
      corePolyTimeFn_to_inBM_FP_SigmaP (core_insertAtSlot dlenK (core_const []) core_snd)
    refine kpt_guardStepU ext condFn hcond fallback hfallback fstWord
      (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) inFn hinFn outFn houtFn ?_ ?_
    · intro u₀ u rawIn _ _ _ hct
      dsimp only [condFn] at hct
      simp only [fstWord_pairWord] at hct
      have hnlt : ¬ s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa [Bool.not_eq_true'] using hct
      dsimp only [fallback, outSlotsKPT, dlenK', kptOutPrefixLen]
      simp only [List.filter_cons, decide_eq_true hbExNe, ↓reduceIte, List.filterMap_cons,
        outRightSlotD, outLeftSlotD, hP, hSs0, Bool.false_eq_true, G]
      exact kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] []
        (kpt_checkWitD_s0_false lvl _ _ _ (by simp [satSO, satSigmaB0, hnlt]))
    · intro u₀ u rawIn hLen hG hIn hcf
      dsimp only [condFn] at hcf
      simp only [fstWord_pairWord] at hcf
      have hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa using hcf
      have hD : IsDeltaB (lvl + 1) (.bEx x b φ) = false := by
        simp [isStrictPiD] at hP; simp [IsDeltaB, hP.2]
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine ⟨hLen, ?_, ?_, ?_⟩
      · intro hm
        rcases List.mem_cons.mp hm with hEq | hm'
        · exact absurd hEq.symm hne'
        · exact hG (List.mem_cons_of_mem _ hm')
      · dsimp only [inFn, inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, inRightSlotD, hSs0, hP, hPsub,
          Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hIn ⊢
        rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
        have hSlot := hIn.1
        rw [checkWitD.eq_def] at hSlot
        simp only [hD, Bool.false_eq_true, ↓reduceIte] at hSlot
        have hSub := kpt_checkWitDVec_getSlot (idx := 0)
          (rem := b.eval (numEnvOf u) (strEnvOf u)) (k := s.eval (numEnvOf u) (strEnvOf u))
          hSlot (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at hSub
        have hSub' : checkWitD lvl false (numEnvOf u) (strEnvOf u) (φ.substNum x s)
            (nthSlot (getSlot glen rawIn) (s.eval (numEnvOf u) (strEnvOf u))) = true := by
          rw [checkWitD_substNum]; exact hSub
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hSub', hIn.2⟩
      · intro rawOut hOut
        rw [outSlotsKPT_cons_ne hbExNe]
        rw [outSlotsKPT_cons_ne hne'] at hOut
        dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen, G] at hOut ⊢
        simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, hP, hPsub, hSs0,
          Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hOut ⊢
        exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] rawOut hOut
  · have hPf : isStrictPiD lvl (.bEx x b φ) = false := Bool.eq_false_iff.mpr hP
    have hPsub : isStrictPiD lvl (φ.substNum x s) = false := by
      simpa [isStrictPiD_substNum, isStrictPiD_bEx] using hPf
    let outFn : Word → Word := fun q =>
      let p := fstWord q
      let u := fstWord p
      let rawOut := sndWord q
      let wEx :=
        if IsDeltaB (lvl + 1) (.bEx x b φ) then []
        else pairWord (List.replicate (s.eval (numEnvOf u) (strEnvOf u)) true)
          (getSlot 0 rawOut)
      insertAtSlot (dlenK + 1) [] (pairWord wEx (dropSlots 1 rawOut))
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]
      have hwEx : InBM_FP_SigmaP lvl (fun q =>
          if IsDeltaB (lvl + 1) (.bEx x b φ) then []
          else pairWord (List.replicate (s.eval (numEnvOf (fstWord (fstWord q)))
            (strEnvOf (fstWord (fstWord q)))) true) (getSlot 0 (sndWord q))) := by
        by_cases hD : IsDeltaB (lvl + 1) (.bEx x b φ) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const []
        · exact corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_comp hsCore core_fst) (core_getSlot 0 core_snd))
      exact inBM_FP_SigmaP_insertAtSlot (dlenK + 1) (inBM_FP_SigmaP_const [])
        (inBM_FP_SigmaP_pair hwEx (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_comp (core_dropSlots 1) core_snd)))
    refine kpt_guardStepU ext condFn hcond fallback hfallback fstWord
      (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) (fun p => sndWord p)
      (corePolyTimeFn_to_inBM_FP_SigmaP core_snd) outFn houtFn ?_ ?_
    · intro u₀ u rawIn _ _ _ hct
      dsimp only [condFn] at hct
      simp only [fstWord_pairWord] at hct
      have hnlt : ¬ s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa [Bool.not_eq_true'] using hct
      dsimp only [fallback, outSlotsKPT, dlenK', kptOutPrefixLen]
      simp only [List.filter_cons, decide_eq_true hbExNe, ↓reduceIte, List.filterMap_cons,
        outRightSlotD, outLeftSlotD, hPf, hSs0, Bool.false_eq_true, List.cons_append, G]
      exact kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
        ((true, .bEx x b φ) ::
          (Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] []
        (kpt_checkWitD_s0_false lvl _ _ _ (by simp [satSO, satSigmaB0, hnlt]))
    · intro u₀ u rawIn hLen hG hIn hcf
      dsimp only [condFn] at hcf
      simp only [fstWord_pairWord] at hcf
      have hlt : s.eval (numEnvOf u) (strEnvOf u) < b.eval (numEnvOf u) (strEnvOf u) := by
        simpa using hcf
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine ⟨hLen, ?_, ?_, ?_⟩
      · intro hm
        rcases List.mem_cons.mp hm with hEq | hm'
        · exact absurd hEq.symm hne'
        · exact hG (List.mem_cons_of_mem _ hm')
      · dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, inRightSlotD, hSs0, hPf, hPsub] using hIn
      · intro rawOut hOut
        rw [outSlotsKPT_cons_ne hbExNe]
        rw [outSlotsKPT_cons_ne hne'] at hOut
        dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen, G] at hOut ⊢
        simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, hPf, hPsub, hSs0,
          Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.cons_append]
          at hOut ⊢
        dsimp only [ExistsWitCheck] at hOut ⊢
        rw [kpt_existsWitCheckFrom_cons, existsWitCheckFrom_shift, Bool.or_eq_true] at hOut
        refine kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
          ((true, .bEx x b φ) ::
            (Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, .s0 (.lt s b)) [] _ ?_
        rw [List.cons_append]
        dsimp only [ExistsWitCheck]
        rw [kpt_existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift,
          sndWord_pairWord, Bool.or_eq_true]
        rcases hOut with hsub | hrest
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
            rw [← checkWitD_substNum]; exact hsub
        · right
          simpa [dropSlots] using hrest

private def kpt_exStrWrap_low {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (φ φ' : SOFormula)
    (hne : SOFormula.exStr Y t φ ≠ kptGoal Yg t₁ Zg t₂ ψg)
    (hne' : φ' ≠ kptGoal Yg t₁ Zg t₂ ψg)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (hP' : isStrictPiD lvl φ' = isStrictPiD lvl φ)
    (strFn : Word → Word) (hstrFn : CorePolyTimeFn strFn)
    (hLenOk : ∀ u, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      (strFn u).length = t.eval (numEnvOf u) (strEnvOf u))
    (hWitOk : ∀ u w, checkWitD lvl true (numEnvOf u) (strEnvOf u) φ' w = true →
      checkWitD lvl true (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u)) φ w = true)
    (hSatOk : ∀ u, satSO (numEnvOf u) (strEnvOf u) φ' →
      satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u)) φ)
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg L Γ (φ' :: Δ)) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L Γ (.exStr Y t φ :: Δ) := by
  let G := kptGoal Yg t₁ Zg t₂ ψg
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
  have hslotD : InBM_FP_SigmaP lvl (fun q =>
      if IsDeltaB (lvl + 1) (.exStr Y t φ) then []
      else pairWord (strFn (fstWord (fstWord q))) (getSlot 0 (sndWord q))) := by
    by_cases hD : IsDeltaB (lvl + 1) (.exStr Y t φ) = true
    · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
    · simp only [hD, Bool.false_eq_true, ↓reduceIte]
      exact corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_comp hstrFn (core_fst_of core_fst)) (core_getSlot 0 core_snd))
  refine kpt_transform ext (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
    (fun q => pairWord
      (if IsDeltaB (lvl + 1) (.exStr Y t φ) then []
       else pairWord (strFn (fstWord (fstWord q))) (getSlot 0 (sndWord q)))
      (dropSlots 1 (sndWord q)))
    (inBM_FP_SigmaP_pair hslotD
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_comp (core_dropSlots 1) core_snd)))
    (fun hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd rfl hne'
      · exact List.mem_cons_of_mem _ hm') ?_ ?_
  · intro u rawIn _ hIn
    dsimp only [inSlotsD] at hIn ⊢
    simpa [List.filterMap_cons, inRightSlotD, hPm, hPφ'] using hIn
  · intro u _ rawOut hLen _ hOut
    rw [outSlotsKPT_cons_ne hne]
    rw [outSlotsKPT_cons_ne hne'] at hOut
    dsimp only [outSlotsKPT, G] at hOut ⊢
    simp only [outRightSlotD, hPm, hPφ', Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
      sndWord_pairWord, List.cons_append] at hOut ⊢
    dsimp only [ExistsWitCheck] at hOut ⊢
    rw [kpt_existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift,
      sndWord_pairWord, Bool.or_eq_true]
    rw [kpt_existsWitCheckFrom_cons, existsWitCheckFrom_shift, Bool.or_eq_true] at hOut
    rcases hOut with h0 | hrest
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

private def kpt_allStrWrap {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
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
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg L (φ' :: Γ) Δ) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L (.allStr Y t φ :: Γ) Δ := by
  let G := kptGoal Yg t₁ Zg t₂ ψg
  let dlenK := kptOutPrefixLen lvl G Δ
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
  have hslotD : InBM_FP_SigmaP lvl (fun q =>
      if IsDeltaB (lvl + 1) (.allStr Y t φ) then []
      else pairWord (strFn (fstWord (fstWord q))) (getSlot dlenK (sndWord q))) := by
    by_cases hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = true
    · simp only [hD, ↓reduceIte]; exact inBM_FP_SigmaP_const []
    · simp only [hD, Bool.false_eq_true, ↓reduceIte]
      exact corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_comp hstrFn (core_fst_of core_fst)) (core_getSlot dlenK core_snd))
  refine kpt_transform ext (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
    (fun q => insertAtSlot dlenK
      (if IsDeltaB (lvl + 1) (.allStr Y t φ) then []
       else pairWord (strFn (fstWord (fstWord q))) (getSlot dlenK (sndWord q)))
      (removeAtSlot dlenK (sndWord q)))
    (inBM_FP_SigmaP_insertAtSlot dlenK hslotD
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)))
    id ?_ ?_
  · intro u rawIn _ hIn
    dsimp only [inSlotsD] at hIn ⊢
    simpa [List.filterMap_cons, inLeftSlotD, hSm, hSφ'] using hIn
  · intro u _ rawOut hLen _ hOut
    dsimp only [outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
    simp only [List.filterMap_cons, outLeftSlotD, hSm, hSφ', Bool.false_eq_true, ↓reduceIte,
      fstWord_pairWord, sndWord_pairWord] at hOut ⊢
    rw [existsWitCheck_splitAt, Bool.or_eq_true] at hOut
    rcases hOut with hsub | hrest
    · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .allStr Y t φ) _ _ ?_
      by_cases hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = true
      · simp only [hD, ↓reduceIte]
        have hnsat' : ¬ satSO (numEnvOf u) (strEnvOf u) φ' :=
          checkWitD_sound lvl φ' false (numEnvOf u) (strEnvOf u) _ hsub
        have hnsatAll : ¬ satSO (numEnvOf u) (strEnvOf u) (.allStr Y t φ) := fun hall =>
          (hNSatOk u hnsat') (hall (strFn u) (hLenOk u hLen))
        rw [checkWitD.eq_def]
        simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
        by_contra ht
        exact hnsatAll ((evalSOBool_iff_satSO (.allStr Y t φ) _ _).mp
          (Bool.eq_true_of_not_eq_false ht))
      · simp only [hD, Bool.false_eq_true, ↓reduceIte]
        rw [checkWitD.eq_def]
        simp only [hD, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨trivial, hLenOk u hLen⟩, hWitOk u _ hsub⟩
    · exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .allStr Y t φ) _ _ hrest

/-- Low existential string right rule (`Γ ⊢ exStr Y t φ :: Δ` from `Γ ⊢ φ[Y:=F] :: Δ`, non-goal). -/
def kpt_exStrR_low {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (φ : SOFormula) (F : SigmaB0StrDef) (hlen : F.lenTerm = t)
    (hne : SOFormula.exStr Y t φ ≠ kptGoal Yg t₁ Zg t₂ ψg)
    (hne' : φ.substStr Y F ≠ kptGoal Yg t₁ Zg t₂ ψg)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg L Γ (φ.substStr Y F :: Δ)) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L Γ (.exStr Y t φ :: Δ) :=
  kpt_exStrWrap_low Y t φ (φ.substStr Y F) hne hne' hmain (isStrictPiD_substStr lvl Y F φ)
    (fun u => F.eval (numEnvOf u) (strEnvOf u))
    (core_strDef_eval F core_numEnvOf core_strEnvOf)
    (fun u _ => by rw [SigmaB0StrDef.eval_length, hlen])
    (fun u w hw => by rw [checkWitD_substStr] at hw; exact hw)
    (fun u hs => (satSO_substStr Y F φ (numEnvOf u) (strEnvOf u)).mp hs)
    ext

/-- Low existential string renaming right rule (`Γ ⊢ exStr Y t φ :: Δ`, non-goal). -/
def kpt_exStrRename_low {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hL : (Z, t) ∈ L) (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false)
    (hne : SOFormula.exStr Y t φ ≠ kptGoal Yg t₁ Zg t₂ ψg)
    (hne' : φ.renameStr Y Z ≠ kptGoal Yg t₁ Zg t₂ ψg)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg L Γ (φ.renameStr Y Z :: Δ)) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L Γ (.exStr Y t φ :: Δ) :=
  kpt_exStrWrap_low Y t φ (φ.renameStr Y Z) hne hne' hmain (isStrictPiD_renameStr lvl Y Z φ)
    (fun u => strEnvOf u Z)
    (core_strEnvOf Z)
    (fun u hLen => hLen (Z, t) hL)
    (fun u w hw => by rw [checkWitD_renameStr true Y Z φ hZφ] at hw; exact hw)
    (fun u hs => (satSO_renameStr Y Z φ (numEnvOf u) (strEnvOf u) hZφ).mp hs)
    ext

/-- Universal string left instantiation (`allStr Y t φ :: Γ ⊢ Δ` from `φ[Y:=F] :: Γ ⊢ Δ`). -/
def kpt_allStrL {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (φ : SOFormula) (F : SigmaB0StrDef) (hlen : F.lenTerm = t)
    (hmain : IsSigmaOrPiB (lvl + 1) (.allStr Y t φ) = true)
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg L (φ.substStr Y F :: Γ) Δ) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L (.allStr Y t φ :: Γ) Δ :=
  kpt_allStrWrap Y t φ (φ.substStr Y F) hmain (isStrictSigmaD_substStr lvl Y F φ)
    (fun u => F.eval (numEnvOf u) (strEnvOf u))
    (core_strDef_eval F core_numEnvOf core_strEnvOf)
    (fun u _ => by rw [SigmaB0StrDef.eval_length, hlen])
    (fun u w hw => by rw [checkWitD_substStr] at hw; exact hw)
    (fun u hs h => hs ((satSO_substStr Y F φ (numEnvOf u) (strEnvOf u)).mpr h))
    ext

/-- Universal string renaming left rule (`allStr Y t φ :: Γ ⊢ Δ` from `φ.renameStr Y Z :: Γ ⊢ Δ`). -/
def kpt_allStrRename {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hL : (Z, t) ∈ L) (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false)
    (hmain : IsSigmaOrPiB (lvl + 1) (.allStr Y t φ) = true)
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg L (φ.renameStr Y Z :: Γ) Δ) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L (.allStr Y t φ :: Γ) Δ :=
  kpt_allStrWrap Y t φ (φ.renameStr Y Z) hmain (isStrictSigmaD_renameStr lvl Y Z φ)
    (fun u => strEnvOf u Z)
    (core_strEnvOf Z)
    (fun u hLen => hLen (Z, t) hL)
    (fun u w hw => by rw [checkWitD_renameStr false Y Z φ hZφ] at hw; exact hw)
    (fun u hs h => hs ((satSO_renameStr Y Z φ (numEnvOf u) (strEnvOf u) hZφ).mpr h))
    ext

/-- Existential string left rule (`exStr Y t φ :: Γ ⊢ Δ` from `(Z,t) :: L; φ.renameStr Y Z :: Γ ⊢ Δ`). -/
def kpt_exStrL {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZt : t.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false)
    (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
    (hZφ : Z = Y ∨ φ.hasStrVar Z = false)
    (hmain : IsSigmaOrPiB (lvl + 1) (.exStr Y t φ) = true)
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg ((Z, t) :: L) (φ.renameStr Y Z :: Γ) Δ) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L (.exStr Y t φ :: Γ) Δ := by
  let G := kptGoal Yg t₁ Zg t₂ ψg
  let dlenK := kptOutPrefixLen lvl G Δ
  have hZbd : Z = Y ∨ φ.hasBoundStrVar Z = false :=
    hZφ.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ)
  by_cases hS : isStrictSigmaD lvl (.exStr Y t φ) = true
  · have hD : IsDeltaB (lvl + 1) (.exStr Y t φ) = false := by
      simp [isStrictSigmaD] at hS; simp [IsDeltaB, hS.2]
    let uFn : Word → Word := fun p => updStrEnv Z (fstWord (getSlot 0 (sndWord p))) (fstWord p)
    have huFn : InBM_FP_SigmaP lvl uFn :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_updStrEnv Z (core_fst_of (core_getSlot 0 core_snd)) core_fst)
    let inFn : Word → Word := fun p =>
      if isStrictSigmaD lvl (φ.renameStr Y Z) then
        pairWord (sndWord (getSlot 0 (sndWord p))) (sndWord (sndWord p))
      else sndWord (sndWord p)
    have hinFn : InBM_FP_SigmaP lvl inFn := by
      dsimp only [inFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_snd)
    let outFn : Word → Word := fun q =>
      if isStrictSigmaD lvl (φ.renameStr Y Z) then sndWord q else removeAtSlot dlenK (sndWord q)
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)
    refine kpt_guardStepU ext (fun _ => false) (inBM_FP_SigmaP_const [false])
      (fun _ => []) (inBM_FP_SigmaP_const []) uFn huFn inFn hinFn outFn houtFn
      (fun _ _ _ _ _ _ hc => by cases hc) ?_
    intro u₀ u rawIn hLen hG hIn _
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
    dsimp only [AllWitCheck] at hIn
    rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at hIn
    have hSlot := hIn.1
    rw [checkWitD.eq_def] at hSlot
    simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSlot
    dsimp only [uFn]
    simp only [fstWord_pairWord, sndWord_pairWord]
    let sW := fstWord (getSlot 0 rawIn)
    let subW := sndWord (getSlot 0 rawIn)
    let uZ := updStrEnv Z sW u
    have hZlen : satSOLenCtx (numEnvOf uZ) (strEnvOf uZ) ((Z, t) :: L) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqL
      · simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
        rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
        exact hSlot.1.2
      · exact satSOLenCtx_updStrEnv sW u hLen hZL q hqL
    have hG' : G ∈ Δ → SameGEnv G u₀ uZ := fun hm =>
      sameGEnv_updStrEnv_unused (hZΔ G hm) sW (hG hm)
    have hInBaseZ : AllWitCheck lvl (numEnvOf uZ) (strEnvOf uZ)
        (inSlotsD lvl Γ Δ) (sndWord rawIn) = true := by
      simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [allWitCheck_updateStr_unused _ Z _ _ _ _ _ (hasFreeStrVar_false_of_mem_inSlotsD hZΓ hZΔ)]
      exact hIn.2
    have hSub : checkWitD lvl true (numEnvOf uZ) (strEnvOf uZ) (φ.renameStr Y Z) subW = true := by
      simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [checkWitD_renameStr true Y Z φ hZbd, updateEnv_same, kpt_checkWitD_updateStr_rename hZφ]
      exact hSlot.2
    refine ⟨hZlen, hG', ?_, ?_⟩
    · dsimp only [inFn, inSlotsD]
      simp only [List.filterMap_cons, inLeftSlotD, fstWord_pairWord, sndWord_pairWord]
      by_cases hSr : isStrictSigmaD lvl (φ.renameStr Y Z) = true
      · simp only [hSr, ↓reduceIte, List.cons_append]
        dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        exact ⟨hSub, hInBaseZ⟩
      · have hSrf : isStrictSigmaD lvl (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hSr
        simp only [hSrf, Bool.false_eq_true, ↓reduceIte]
        exact hInBaseZ
    · intro rawOut hOut
      dsimp only [uFn, outFn, outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte,
        fstWord_pairWord, sndWord_pairWord] at hOut ⊢
      by_cases hSr : isStrictSigmaD lvl (φ.renameStr Y Z) = true
      · simp only [hSr, ↓reduceIte] at hOut ⊢
        simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv] at hOut
        rwa [kpt_existsWitCheck_updateStr_unused_list hZΓ hZΔ (hG := rfl)] at hOut
      · have hSrf : isStrictSigmaD lvl (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hSr
        simp only [hSrf, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
        have hdrop := kpt_existsWitCheck_drop lvl (numEnvOf uZ) (strEnvOf uZ)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, φ.renameStr Y Z) rawOut
          (checkWitD_contra_false hSub) hOut
        simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, List.nil_append,
          List.length_nil] at hdrop
        rwa [kpt_existsWitCheck_updateStr_unused_list hZΓ hZΔ (hG := rfl)] at hdrop
  · have hSf : isStrictSigmaD lvl (.exStr Y t φ) = false := Bool.eq_false_iff.mpr hS
    have hD : IsDeltaB (lvl + 1) (.exStr Y t φ) = true := by
      have hSm : IsSigmaB (lvl + 1) (.exStr Y t φ) = true := by
        by_cases hs : IsSigmaB (lvl + 1) (.exStr Y t φ) = true
        · exact hs
        · have hp : IsPiB (lvl + 1) (.exStr Y t φ) = true := by
            simp only [IsSigmaOrPiB, Bool.or_eq_true] at hmain
            exact hmain.resolve_left hs
          exact isSigmaB_mono (Nat.le_succ lvl) (.exStr Y t φ) (by simpa [isPiB_succ_exStr] using hp)
      have hp : IsPiB (lvl + 1) (.exStr Y t φ) = true := by
        simpa [isStrictSigmaD, hSm] using hSf
      simp [IsDeltaB, hSm, hp]
    obtain ⟨_, hS0, hDφ⟩ := isDeltaB_exStr_inner hD
    have hLowEx : IsSigmaOrPiB lvl (.exStr Y t φ) = true := by simp [IsSigmaOrPiB, hS0]
    have hSr : isStrictSigmaD lvl (φ.renameStr Y Z) = false := by
      have hp : IsPiB (lvl + 1) (φ.renameStr Y Z) = true := by
        simp only [IsDeltaB, Bool.and_eq_true] at hDφ; simpa using hDφ.2
      simp [isStrictSigmaD, hp]
    let condFn : Word → Bool := fun p =>
      !(evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) (.exStr Y t φ))
    have hcond : InBM_FP_SigmaP lvl (fun p => [condFn p]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl (.exStr Y t φ) false)
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_const [])))).of_eq fun p => by
        dsimp only [condFn]
        rw [checkWitD.eq_def]
        simp [hD]
    let fallback : Word → Word := fun _ => insertAtSlot dlenK [] []
    have hfallback : InBM_FP_SigmaP lvl fallback := inBM_FP_SigmaP_const _
    let uFn : Word → Word := fun p => updStrEnv Z (prefixFindStr Y t φ (fstWord p)) (fstWord p)
    have huFn : InBM_FP_SigmaP lvl uFn :=
      (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_updStrEnv Z core_fst core_snd))
        (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_comp (prefixFindStr_inBM_FP_SigmaP lvl Y t φ hLowEx)
          (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))).of_eq fun p => by
        simp [uFn, fstWord_pairWord, sndWord_pairWord]
    let outFn : Word → Word := fun q => insertAtSlot dlenK [] (removeAtSlot dlenK (sndWord q))
    have houtFn : InBM_FP_SigmaP lvl outFn :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_insertAtSlot dlenK (core_const []) (core_removeAtSlot dlenK core_snd))
    refine kpt_guardStepU ext condFn hcond fallback hfallback uFn huFn
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd) outFn houtFn ?_ ?_
    · intro u₀ u rawIn _ _ _ hct
      dsimp only [condFn] at hct
      simp only [fstWord_pairWord] at hct
      have hnsat : ¬ satSO (numEnvOf u) (strEnvOf u) (.exStr Y t φ) := by
        intro hs
        have hev := (evalSOBool_iff_satSO (.exStr Y t φ) (numEnvOf u) (strEnvOf u)).mpr hs
        simp [hev] at hct
      dsimp only [fallback, outSlotsKPT, dlenK, kptOutPrefixLen]
      simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte]
      refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .exStr Y t φ) [] [] ?_
      rw [checkWitD.eq_def]
      simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
      by_contra ht
      exact hnsat ((evalSOBool_iff_satSO (.exStr Y t φ) _ _).mp (Bool.eq_true_of_not_eq_false ht))
    · intro u₀ u rawIn hLen hG hIn hcf
      dsimp only [condFn] at hcf
      simp only [fstWord_pairWord] at hcf
      have hsatEx : satSO (numEnvOf u) (strEnvOf u) (.exStr Y t φ) := by
        refine (evalSOBool_iff_satSO (.exStr Y t φ) (numEnvOf u) (strEnvOf u)).mp ?_
        simpa [Bool.not_eq_false'] using hcf
      obtain ⟨hSlen, hSsat⟩ := prefixFindStr_sound Y t φ u hsatEx
      dsimp only [uFn]
      simp only [fstWord_pairWord, sndWord_pairWord]
      let S := prefixFindStr Y t φ u
      let uZ := updStrEnv Z S u
      have hZlen : satSOLenCtx (numEnvOf uZ) (strEnvOf uZ) ((Z, t) :: L) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqL
        · simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
          rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
          exact hSlen
        · exact satSOLenCtx_updStrEnv S u hLen hZL q hqL
      have hG' : G ∈ Δ → SameGEnv G u₀ uZ := fun hm =>
        sameGEnv_updStrEnv_unused (hZΔ G hm) S (hG hm)
      have hInZ : AllWitCheck lvl (numEnvOf uZ) (strEnvOf uZ)
          (inSlotsD lvl (φ.renameStr Y Z :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSf, hSr, Bool.false_eq_true, ↓reduceIte]
          at hIn ⊢
        simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
        rw [kpt_allWitCheck_updateStr_unused_list lvl Z hZΓ hZΔ]
        exact hIn
      have hSub : checkWitD lvl true (numEnvOf uZ) (strEnvOf uZ) (φ.renameStr Y Z) [] = true := by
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
        simp only [hDr, ↓reduceIte, decide_true, Bool.true_and, uZ, numEnvOf_updStrEnv,
          strEnvOf_updStrEnv]
        exact (evalSOBool_iff_satSO (φ.renameStr Y Z) _ _).mpr hsatR
      refine ⟨hZlen, hG', hInZ, ?_⟩
      intro rawOut hOut
      dsimp only [uFn, outFn, outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSf, hSr, Bool.false_eq_true, ↓reduceIte,
        fstWord_pairWord, sndWord_pairWord] at hOut ⊢
      have hdrop := kpt_existsWitCheck_drop lvl (numEnvOf uZ) (strEnvOf uZ)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, φ.renameStr Y Z) rawOut
        (checkWitD_contra_false hSub) hOut
      simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, List.nil_append,
        List.length_nil] at hdrop
      rw [kpt_existsWitCheck_updateStr_unused_list hZΓ hZΔ (hG := rfl)] at hdrop
      exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
        ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
        (Γ.filterMap (outLeftSlotD lvl)) (false, .exStr Y t φ) [] _ hdrop

/-- Universal string right rule (`Γ ⊢ allStr Y t φ :: Δ` from `(Z,t) :: L; Γ ⊢ φ.renameStr Y Z :: Δ`). -/
def kpt_allStrR {lvl Yg : Nat} {t₁ : NumTerm} {Zg : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
    (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZt : t.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false)
    (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
    (hZφ : Z = Y ∨ φ.hasStrVar Z = false)
    (hne' : φ.renameStr Y Z ≠ kptGoal Yg t₁ Zg t₂ ψg)
    (hmain : IsSigmaOrPiB (lvl + 1) (.allStr Y t φ) = true)
    (ext : KPTExtractor lvl Yg t₁ Zg t₂ ψg ((Z, t) :: L) Γ (φ.renameStr Y Z :: Δ)) :
    KPTExtractor lvl Yg t₁ Zg t₂ ψg L Γ (.allStr Y t φ :: Δ) := by
  let G := kptGoal Yg t₁ Zg t₂ ψg
  have hallNe : SOFormula.allStr Y t φ ≠ G := fun h => by dsimp only [G, kptGoal] at h; cases h
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  have hZbd : Z = Y ∨ φ.hasBoundStrVar Z = false :=
    hZφ.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ)
  by_cases hP : isStrictPiD lvl (.allStr Y t φ) = true
  · have hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = false := by
      simp [isStrictPiD] at hP; simp [IsDeltaB, hP.2]
    let uFn : Word → Word := fun p => updStrEnv Z (fstWord (getSlot glen (sndWord p))) (fstWord p)
    have huFn : InBM_FP_SigmaP lvl uFn :=
      corePolyTimeFn_to_inBM_FP_SigmaP
        (core_updStrEnv Z (core_fst_of (core_getSlot glen core_snd)) core_fst)
    let inFn : Word → Word := fun p =>
      if isStrictPiD lvl (φ.renameStr Y Z) then
        insertAtSlot glen (sndWord (getSlot glen (sndWord p))) (removeAtSlot glen (sndWord p))
      else removeAtSlot glen (sndWord p)
    have hinFn : InBM_FP_SigmaP lvl inFn := by
      dsimp only [inFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP
          (core_insertAtSlot glen (core_snd_of (core_getSlot glen core_snd))
            (core_removeAtSlot glen core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot glen core_snd)
    let outFn : Word → Word := fun q =>
      if isStrictPiD lvl (φ.renameStr Y Z) then sndWord q else removeAtSlot 0 (sndWord q)
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd)
    refine kpt_guardStepU ext (fun _ => false) (inBM_FP_SigmaP_const [false])
      (fun _ => []) (inBM_FP_SigmaP_const []) uFn huFn inFn hinFn outFn houtFn
      (fun _ _ _ _ _ _ hc => by cases hc) ?_
    intro u₀ u rawIn hLen hG hIn _
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
    rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
    have hSlot := hIn.1
    rw [checkWitD.eq_def] at hSlot
    simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSlot
    dsimp only [uFn]
    simp only [fstWord_pairWord, sndWord_pairWord]
    let sW := fstWord (getSlot glen rawIn)
    let subW := sndWord (getSlot glen rawIn)
    let uZ := updStrEnv Z sW u
    have hZlen : satSOLenCtx (numEnvOf uZ) (strEnvOf uZ) ((Z, t) :: L) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqL
      · simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
        rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
        exact hSlot.1.2
      · exact satSOLenCtx_updStrEnv sW u hLen hZL q hqL
    have hG' : G ∈ φ.renameStr Y Z :: Δ → SameGEnv G u₀ uZ := fun hm => by
      rcases List.mem_cons.mp hm with hEq | hm'
      · exact absurd hEq.symm hne'
      · exact sameGEnv_updStrEnv_unused (hZΔ G hm') sW (hG (List.mem_cons_of_mem _ hm'))
    have hInBaseZ : AllWitCheck lvl (numEnvOf uZ) (strEnvOf uZ)
        (inSlotsD lvl Γ Δ) (removeAtSlot glen rawIn) = true := by
      simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [allWitCheck_updateStr_unused _ Z _ _ _ _ _ (hasFreeStrVar_false_of_mem_inSlotsD hZΓ hZΔ)]
      exact hIn.2
    have hSub : checkWitD lvl false (numEnvOf uZ) (strEnvOf uZ) (φ.renameStr Y Z) subW = true := by
      simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
      rw [checkWitD_renameStr false Y Z φ hZbd, updateEnv_same, kpt_checkWitD_updateStr_rename hZφ]
      exact hSlot.2
    refine ⟨hZlen, hG', ?_, ?_⟩
    · dsimp only [uFn, inFn, inSlotsD]
      simp only [List.filterMap_cons, inRightSlotD, fstWord_pairWord, sndWord_pairWord]
      by_cases hPr : isStrictPiD lvl (φ.renameStr Y Z) = true
      · simp only [hPr, ↓reduceIte]
        change AllWitCheck lvl (numEnvOf uZ) (strEnvOf uZ)
          (Γ.filterMap (inLeftSlotD lvl) ++ (false, φ.renameStr Y Z) :: Δ.filterMap (inRightSlotD lvl))
          (insertAtSlot glen subW (removeAtSlot glen rawIn)) = true
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact ⟨hSub, hInBaseZ⟩
      · have hPrf : isStrictPiD lvl (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hPr
        simp only [hPrf, Bool.false_eq_true, ↓reduceIte]
        exact hInBaseZ
    · intro rawOut hOut
      rw [outSlotsKPT_cons_ne hallNe]
      rw [outSlotsKPT_cons_ne hne'] at hOut
      dsimp only [uFn, outFn, outSlotsKPT, G] at hOut ⊢
      simp only [outRightSlotD, hP, ↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hOut ⊢
      by_cases hPr : isStrictPiD lvl (φ.renameStr Y Z) = true
      · simp only [hPr, ↓reduceIte] at hOut ⊢
        simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv] at hOut
        rwa [kpt_existsWitCheck_updateStr_unused_list hZΓ hZΔ (hG := rfl)] at hOut
      · have hPrf : isStrictPiD lvl (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr hPr
        simp only [hPrf, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hOut ⊢
        have hdrop := kpt_existsWitCheck_drop lvl (numEnvOf uZ) (strEnvOf uZ) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Yg t₁ Zg t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, φ.renameStr Y Z) rawOut
          (checkWitD_contra_true hSub) hOut
        simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, List.nil_append,
          List.length_nil] at hdrop
        rwa [kpt_existsWitCheck_updateStr_unused_list hZΓ hZΔ (hG := rfl)] at hdrop
  · have hPf : isStrictPiD lvl (.allStr Y t φ) = false := Bool.eq_false_iff.mpr hP
    have hPm : IsPiB (lvl + 1) (.allStr Y t φ) = true := by
      by_cases hp : IsPiB (lvl + 1) (.allStr Y t φ) = true
      · exact hp
      · have hs : IsSigmaB (lvl + 1) (.allStr Y t φ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hmain
          exact hmain.resolve_right hp
        exact isPiB_mono (Nat.le_succ lvl) (.allStr Y t φ) (by simpa [isSigmaB_succ_allStr] using hs)
    have hSm : IsSigmaB (lvl + 1) (.allStr Y t φ) = true := by
      simpa [isStrictPiD, hPm] using hPf
    have hD : IsDeltaB (lvl + 1) (.allStr Y t φ) = true := by simp [IsDeltaB, hSm, hPm]
    have hLowEx : IsSigmaOrPiB lvl (.exStr Y t (.neg φ)) = true := by
      have hPi0 : IsPiB lvl (.allStr Y t φ) = true := by simpa [isSigmaB_succ_allStr] using hSm
      cases lvl with
      | zero => simp [hasNoStrQuant] at hPi0
      | succ m =>
          have hPiφ : IsPiB (m + 1) φ = true := by simpa [isPiB_succ_allStr] using hPi0
          simp [IsSigmaOrPiB, isSigmaB_succ_exStr, isSigmaB_neg, hPiφ]
    have hDφ : IsDeltaB (lvl + 1) φ = true := by
      have hPi0 : IsPiB lvl (.allStr Y t φ) = true := by simpa [isSigmaB_succ_allStr] using hSm
      cases lvl with
      | zero => simp [hasNoStrQuant] at hPi0
      | succ m =>
          have hPiφ : IsPiB (m + 1) φ = true := by simpa [isPiB_succ_allStr] using hPi0
          have hSigφ : IsSigmaB (m + 2) φ = true := isPiB_to_isSigmaB_succ hPiφ
          have hPiφ' : IsPiB (m + 2) φ = true := isPiB_mono (Nat.le_succ (m + 1)) φ hPiφ
          simp [IsDeltaB, hSigφ, hPiφ']
    have hPr : isStrictPiD lvl (φ.renameStr Y Z) = false := by
      have hs : IsSigmaB (lvl + 1) (φ.renameStr Y Z) = true := by
        simp only [IsDeltaB, Bool.and_eq_true] at hDφ; simpa using hDφ.1
      simp [isStrictPiD, hs]
    let condFn : Word → Bool := fun p =>
      evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) (.allStr Y t φ)
    have hcond : InBM_FP_SigmaP lvl (fun p => [condFn p]) :=
      (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl (.allStr Y t φ) true)
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_const [])))).of_eq fun p => by
        dsimp only [condFn]
        rw [checkWitD.eq_def]
        simp [hD]
    let fallback : Word → Word := fun _ => pairWord [] []
    have hfallback : InBM_FP_SigmaP lvl fallback := inBM_FP_SigmaP_const _
    let uFn : Word → Word := fun p =>
      updStrEnv Z (prefixFindStr Y t (.neg φ) (fstWord p)) (fstWord p)
    have huFn : InBM_FP_SigmaP lvl uFn :=
      (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_updStrEnv Z core_fst core_snd))
        (inBM_FP_SigmaP_pair
          (inBM_FP_SigmaP_comp (prefixFindStr_inBM_FP_SigmaP lvl Y t (.neg φ) hLowEx)
            (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))).of_eq fun p => by
        simp [uFn, fstWord_pairWord, sndWord_pairWord]
    let outFn : Word → Word := fun q => pairWord [] (removeAtSlot 0 (sndWord q))
    have houtFn : InBM_FP_SigmaP lvl outFn :=
      inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd))
    refine kpt_guardStepU ext condFn hcond fallback hfallback uFn huFn
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd) outFn houtFn ?_ ?_
    · intro u₀ u rawIn _ _ _ hct
      dsimp only [condFn] at hct
      simp only [fstWord_pairWord] at hct
      have hsatAll : satSO (numEnvOf u) (strEnvOf u) (.allStr Y t φ) :=
        (evalSOBool_iff_satSO (.allStr Y t φ) (numEnvOf u) (strEnvOf u)).mp hct
      rw [outSlotsKPT_cons_ne hallNe]
      dsimp only [fallback, outSlotsKPT, G]
      simp only [outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u) []
        ((Δ.filter (fun δ => decide (δ ≠ kptGoal Yg t₁ Zg t₂ ψg))).filterMap (outRightSlotD lvl) ++
          Γ.filterMap (outLeftSlotD lvl)) (true, .allStr Y t φ) [] [] ?_
      rw [checkWitD.eq_def]
      simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
      exact hct
    · intro u₀ u rawIn hLen hG hIn hcf
      dsimp only [condFn] at hcf
      simp only [fstWord_pairWord] at hcf
      have hnsatAll : ¬ satSO (numEnvOf u) (strEnvOf u) (.allStr Y t φ) := fun hs => by
        have hev := (evalSOBool_iff_satSO (.allStr Y t φ) (numEnvOf u) (strEnvOf u)).mpr hs
        rw [hev] at hcf; cases hcf
      have hsatNeg : satSO (numEnvOf u) (strEnvOf u) (.exStr Y t (.neg φ)) := by
        by_contra hnone
        apply hnsatAll
        intro w hw
        by_contra hnφ
        exact hnone ⟨w, hw, hnφ⟩
      obtain ⟨hSlen, hSsat⟩ := prefixFindStr_sound Y t (.neg φ) u hsatNeg
      dsimp only [uFn]
      simp only [fstWord_pairWord, sndWord_pairWord]
      let S := prefixFindStr Y t (.neg φ) u
      let uZ := updStrEnv Z S u
      have hZlen : satSOLenCtx (numEnvOf uZ) (strEnvOf uZ) ((Z, t) :: L) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqL
        · simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, updateEnv_same]
          rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z _ _ _ t hZt]
          exact hSlen
        · exact satSOLenCtx_updStrEnv S u hLen hZL q hqL
      have hG' : G ∈ φ.renameStr Y Z :: Δ → SameGEnv G u₀ uZ := fun hm => by
        rcases List.mem_cons.mp hm with hEq | hm'
        · exact absurd hEq.symm hne'
        · exact sameGEnv_updStrEnv_unused (hZΔ G hm') S (hG (List.mem_cons_of_mem _ hm'))
      have hInZ : AllWitCheck lvl (numEnvOf uZ) (strEnvOf uZ)
          (inSlotsD lvl Γ (φ.renameStr Y Z :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hPf, hPr, Bool.false_eq_true, ↓reduceIte]
          at hIn ⊢
        simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
        rw [kpt_allWitCheck_updateStr_unused_list lvl Z hZΓ hZΔ]
        exact hIn
      have hnsatR : ¬ satSO (numEnvOf u) (updateEnv (strEnvOf u) Z S) (φ.renameStr Y Z) := by
        rw [satSO_renameStr Y Z φ _ _ hZbd, updateEnv_same]
        have hSsat' : ¬ satSO (numEnvOf u) (updateEnv (strEnvOf u) Y S) φ := by
          simpa [S, satSO] using hSsat
        by_cases hZY : Z = Y
        · subst hZY; simpa [SecondOrderPSpaceExpArith.updateEnv_idem] using hSsat'
        · have hno := hZφ.elim (fun h => absurd h hZY) id
          rw [SecondOrderPSpaceExpArith.updateEnv_comm _ S S hZY,
            satSO_updateStr_unused Z S φ _ _ (SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hno)]
          exact hSsat'
      have hbadR : ∀ w, checkWitD lvl true (numEnvOf uZ) (strEnvOf uZ) (φ.renameStr Y Z) w = false := by
        intro w
        have hDr : IsDeltaB (lvl + 1) (φ.renameStr Y Z) = true := by simpa using hDφ
        rw [checkWitD.eq_def]
        simp only [hDr, ↓reduceIte, uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv]
        by_cases hw : w = []
        · subst hw
          simp only [decide_true, Bool.true_and, Bool.not_eq_true']
          by_contra ht
          exact hnsatR ((evalSOBool_iff_satSO (φ.renameStr Y Z) _ _).mp
            (Bool.eq_true_of_not_eq_false ht))
        · simp [hw]
      refine ⟨hZlen, hG', hInZ, ?_⟩
      intro rawOut hOut
      rw [outSlotsKPT_cons_ne hallNe]
      rw [outSlotsKPT_cons_ne hne'] at hOut
      dsimp only [uFn, outFn, outSlotsKPT, G] at hOut ⊢
      simp only [outRightSlotD, hPf, hPr, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord, List.cons_append] at hOut ⊢
      have hdrop := kpt_existsWitCheck_drop lvl (numEnvOf uZ) (strEnvOf uZ) []
        ((Δ.filter (fun δ => decide (δ ≠ kptGoal Yg t₁ Zg t₂ ψg))).filterMap (outRightSlotD lvl) ++
          Γ.filterMap (outLeftSlotD lvl)) (true, φ.renameStr Y Z) rawOut (hbadR _) hOut
      simp only [uZ, numEnvOf_updStrEnv, strEnvOf_updStrEnv, List.nil_append,
        List.length_nil] at hdrop
      rw [kpt_existsWitCheck_updateStr_unused_list hZΓ hZΔ (hG := rfl)] at hdrop
      exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u) []
        ((Δ.filter (fun δ => decide (δ ≠ kptGoal Yg t₁ Zg t₂ ψg))).filterMap (outRightSlotD lvl) ++
          Γ.filterMap (outLeftSlotD lvl)) (true, .allStr Y t φ) [] _ hdrop

/-- Shared goal-step wrapper for `exStrR` / `exStrRename` when the principal formula equals
`kptGoal Y t₁ Z t₂ ψg`, advancing `LinearKPT.ask` by one round. -/
private def kpt_exStrGoalWrap {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ' : SOFormula) (hφ'ne : φ' ≠ kptGoal Y t₁ Z t₂ ψg)
    (strFn : Word → Word) (hstrFn : CorePolyTimeFn strFn)
    (hLenOk : ∀ u, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      (strFn u).length = t₁.eval (numEnvOf u) (strEnvOf u))
    (hWitOk : ∀ u W,
      checkWitD lvl false (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u)) (.allStr Z t₂ ψg) W = true →
      checkWitD lvl false (numEnvOf u) (strEnvOf u) φ' W = true)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (φ' :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (kptGoal Y t₁ Z t₂ ψg :: Δ) := by
  let ksub := kpt_adaptRightNeg φ' hφ'ne ext
  let propFn : Word → Word := fun p => strFn (kptU (fstWord p))
  have hprop : InBM_FP_SigmaP lvl propFn :=
    corePolyTimeFn_to_inBM_FP_SigmaP (core_comp hstrFn (core_comp core_kptU core_fst))
  let tr : Word → Word := fun q =>
    let st := fstWord q
    let hist := sndWord q
    let u₀ := kptU0 st
    let u := kptU st
    let rawIn := kptRaw st
    let W := fstWord hist
    let rest := sndWord hist
    pairWord (pairWord u₀ (pairWord u (pairWord W rawIn))) rest
  have htr : InBM_FP_SigmaP lvl tr :=
    corePolyTimeFn_to_inBM_FP_SigmaP
      (core_pair
        (core_pair (core_comp core_kptU0 core_fst)
          (core_pair (core_comp core_kptU core_fst)
            (core_pair (core_fst_of core_snd) (core_comp core_kptRaw core_fst))))
        (core_snd_of core_snd))
  refine ⟨ext.rounds + 1, LinearKPT.ask propFn hprop (ksub.1.precomp tr htr), ?_⟩
  intro u₀ u rawIn hLen hG hIn
  have hGu : SameGEnv (kptGoal Y t₁ Z t₂ ψg) u₀ u := hG List.mem_cons_self
  rw [LinearKPT.Runs]
  refine ⟨?_, fun W_full hW => ?_⟩
  · dsimp only [propFn]
    simp only [fstWord_pairWord, kptU, sndWord_pairWord]
    rw [hLenOk u hLen, sameGEnv_len1_eq hGu]
  · simp only [fstWord_pairWord, sndWord_pairWord]
    refine LinearKPT.precomp_runs ksub.1 tr htr (pairWord u₀ (pairWord u rawIn))
      (pairWord W_full []) ?_
    dsimp only [tr]
    simp only [fstWord_pairWord, sndWord_pairWord, kptU0, kptU, kptRaw, outSlotsKPT_cons_goal]
    have hW' : checkWitD lvl false (numEnvOf u) (updateEnv (strEnvOf u) Y (strFn u))
        (.allStr Z t₂ ψg) W_full = true := by
      rw [sameGEnv_checkWitD_allStr_eq lvl _ W_full hGu]
      simpa [propFn, fstWord_pairWord, sndWord_pairWord, kptU] using hW
    have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true := by
      dsimp only [inSlotsD, kptGoal] at hIn ⊢
      simpa [inRightSlotD, isStrictPiD_exStr_false] using hIn
    exact ksub.2 u₀ u W_full rawIn hLen (fun hm => hG (List.mem_cons_of_mem _ hm)) hIn'
      (hWitOk u W_full hW')

/-- Goal-targeting existential string right rule (`Γ ⊢ G :: Δ` from `Γ ⊢ (.allStr Z t₂ ψg)[Y:=F] :: Δ`). -/
def kpt_exStrR_goal {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (F : SigmaB0StrDef) (hlen : F.lenTerm = t₁)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (((SOFormula.allStr Z t₂ ψg).substStr Y F) :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (kptGoal Y t₁ Z t₂ ψg :: Δ) :=
  kpt_exStrGoalWrap ((SOFormula.allStr Z t₂ ψg).substStr Y F)
    (fun h => by dsimp only [kptGoal, SOFormula.substStr] at h; cases h)
    (fun u => F.eval (numEnvOf u) (strEnvOf u))
    (core_strDef_eval F core_numEnvOf core_strEnvOf)
    (fun u _ => by rw [SigmaB0StrDef.eval_length, hlen])
    (fun u W hw => by rw [checkWitD_substStr]; exact hw)
    ext

/-- Goal-targeting existential string renaming right rule
(`Γ ⊢ G :: Δ` from `Γ ⊢ (.allStr Z t₂ ψg).renameStr Y Z' :: Δ`). -/
def kpt_exStrRename_goal {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Z' : Nat) (hL : (Z', t₁) ∈ L)
    (hZφ : Z' = Y ∨ (SOFormula.allStr Z t₂ ψg).hasBoundStrVar Z' = false)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (((SOFormula.allStr Z t₂ ψg).renameStr Y Z') :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (kptGoal Y t₁ Z t₂ ψg :: Δ) :=
  kpt_exStrGoalWrap ((SOFormula.allStr Z t₂ ψg).renameStr Y Z')
    (fun h => by dsimp only [kptGoal, SOFormula.renameStr] at h; cases h)
    (fun u => strEnvOf u Z')
    (core_strEnvOf Z')
    (fun u hLen => hLen (Z', t₁) hL)
    (fun u W hw => by rw [checkWitD_renameStr false Y Z' _ hZφ]; exact hw)
    ext

end KPTQuantifierRules

section ViKPTMainTheorem

private theorem vi_kpt_goal_neg_cast {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {Y' : Nat} {t' : NumTerm} {φ' : SOFormula}
    (hGnotLow : IsSigmaOrPiB (lvl + 1) (kptGoal Y t₁ Z t₂ ψg) = false)
    (hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg) :
    IsSigmaOrPiB (lvl + 1) (kptGoal Y' t' Z t₂ ψg) = false := by
  dsimp only [kptGoal] at hEq
  injection hEq with hY ht _
  simpa [kptGoal, hY, ht] using hGnotLow

private theorem vi_kpt_goal_tail_cons {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {Y' : Nat} {t' : NumTerm} {φ' χ : SOFormula} {Δ : List SOFormula}
    (hΔ : AllGoalOrLow (kptGoal Y t₁ Z t₂ ψg) (lvl + 1) (SOFormula.exStr Y' t' φ' :: Δ))
    (hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg)
    (hχ : IsSigmaOrPiB (lvl + 1) χ = true) :
    AllGoalOrLow (kptGoal Y' t' Z t₂ ψg) (lvl + 1) (χ :: Δ) :=
  allGoalOrLow_cons (Or.inr hχ) fun δ hδ => by
    dsimp only [kptGoal] at hEq
    injection hEq with hY ht _
    simpa [kptGoal, hY, ht] using allGoalOrLow_tail hΔ δ hδ

private theorem vi_kpt_exStrR_sub {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} (hψg : IsPiB (lvl + 1) ψg = true)
    {Y' : Nat} {t' : NumTerm} {φ' : SOFormula} (F : SigmaB0StrDef)
    (hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg) :
    IsSigmaOrPiB (lvl + 1) (φ'.substStr Y' F) = true := by
  dsimp only [kptGoal] at hEq
  injection hEq with _ _ hbody
  rw [hbody]
  simpa [isSigmaOrPiB_substStr, IsSigmaOrPiB, isPiB_succ_allStr] using Or.inr hψg

private def vi_kpt_exStrR_wrap {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {Y' : Nat} {t' : NumTerm} {φ' : SOFormula} (F : SigmaB0StrDef)
    (hlen : F.lenTerm = t')
    (hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg)
    (extSub : KPTExtractor lvl Y' t' Z t₂ ψg L Γ (φ'.substStr Y' F :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (SOFormula.exStr Y' t' φ' :: Δ) := by
  dsimp only [kptGoal] at hEq
  injection hEq with hY ht hbody
  subst hY; subst ht; subst hbody
  exact kpt_exStrR_goal F hlen extSub

private theorem vi_kpt_exStrRename_sub {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} (hψg : IsPiB (lvl + 1) ψg = true)
    {Y' Z' : Nat} {t' : NumTerm} {φ' : SOFormula}
    (hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg) :
    IsSigmaOrPiB (lvl + 1) (φ'.renameStr Y' Z') = true := by
  dsimp only [kptGoal] at hEq
  injection hEq with _ _ hbody
  rw [hbody]
  simpa [isSigmaOrPiB_renameStr, IsSigmaOrPiB, isPiB_succ_allStr] using Or.inr hψg

private def vi_kpt_exStrRename_wrap {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψg : SOFormula} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {Y' Z' : Nat} {t' : NumTerm} {φ' : SOFormula}
    (hL : (Z', t') ∈ L) (hZφ : Z' = Y' ∨ φ'.hasBoundStrVar Z' = false)
    (hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg)
    (extSub : KPTExtractor lvl Y' t' Z t₂ ψg L Γ (φ'.renameStr Y' Z' :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (SOFormula.exStr Y' t' φ' :: Δ) := by
  dsimp only [kptGoal] at hEq
  injection hEq with hY ht hbody
  subst hY; subst ht; subst hbody
  exact kpt_exStrRename_goal Z' hL hZφ extSub

/-- **KPT Sequent Extraction Compiler (`vi_kpt_extract_lvl`):**
Extracts a `KPTExtractor lvl Y t₁ Z t₂ ψg L Γ Δ` from any `ViProof (lvl + 1) L Γ Δ` whose
antecedent `Γ` lies in `Σ^B_{lvl+1} ∪ Π^B_{lvl+1}` and every succedent formula in `Δ` either
equals `G = .exStr Y t₁ (.allStr Z t₂ ψg)` (with `ψg ∈ Π^B_{lvl+1}`) or lies in
`Σ^B_{lvl+1} ∪ Π^B_{lvl+1}`. -/
def vi_kpt_extract_lvl (lvl Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψg : SOFormula)
    (hψg : IsPiB (lvl + 1) ψg = true)
    (hGnotLow : IsSigmaOrPiB (lvl + 1) (kptGoal Y t₁ Z t₂ ψg) = false)
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hΓ : AllSigmaOrPiB (lvl + 1) Γ = true)
    (hΔ : AllGoalOrLow (kptGoal Y t₁ Z t₂ ψg) (lvl + 1) Δ)
    (pfRoot : ViProof (lvl + 1) L Γ Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ Δ :=
  match pfRoot with
  | .ofV0 (Δ := Δ₀) π₀ =>
      let hΔ0 : AllSigmaOrPiB (lvl + 1) (Δ₀.map .s0) = true := by
        simp [AllSigmaOrPiB, IsSigmaOrPiB]
      kpt_ofViExtractor (not_mem_of_allSigmaOrPiB hGnotLow hΔ0) (extract_ofV0 lvl π₀)
  | .ofV0Ext (Δ := Δ₀) π₀ =>
      let hΔ0 : AllSigmaOrPiB (lvl + 1) (Δ₀.map .s0) = true := by
        simp [AllSigmaOrPiB, IsSigmaOrPiB]
      kpt_ofViExtractor (not_mem_of_allSigmaOrPiB hGnotLow hΔ0) (extract_ofV0Ext lvl π₀)
  | .ax φ =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true := kpt_allSigmaOrPiB_head hΓ
      let hΔ0 : AllSigmaOrPiB (lvl + 1) [φ] = true :=
        kpt_allSigmaOrPiB_cons hφ (by simp [AllSigmaOrPiB])
      kpt_ofViExtractor (not_mem_of_allSigmaOrPiB hGnotLow hΔ0) (extract_ax lvl φ hφ)
  | .lenAx X t hL => kpt_lenAx X t hL
  | .weakLen p pf =>
      kpt_weakLen p (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ hΔ pf)
  | .weakL φ pf =>
      kpt_weakL φ (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow (kpt_allSigmaOrPiB_tail hΓ) hΔ pf)
  | .weakR φ pf =>
      kpt_weakR (isStrictPiD_exStr_false lvl Y t₁ (.allStr Z t₂ ψg)) φ
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ (allGoalOrLow_tail hΔ) pf)
  | .contrL φ pf =>
      kpt_contrL φ (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        (kpt_allSigmaOrPiB_cons (kpt_allSigmaOrPiB_head hΓ) hΓ) hΔ pf)
  | .contrR φ pf =>
      kpt_contrR (isStrictPiD_exStr_false lvl Y t₁ (.allStr Z t₂ ψg)) φ
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
          (allGoalOrLow_cons (hΔ φ List.mem_cons_self) hΔ) pf)
  | .exchL φ ψ pf =>
      kpt_exchL φ ψ (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        (kpt_allSigmaOrPiB_swap hΓ) hΔ pf)
  | .exchR φ ψ pf =>
      kpt_exchR φ ψ (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        hΓ (allGoalOrLow_swap hΔ) pf)
  | .s0LiftL hl pf =>
      kpt_s0L hl true (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        (kpt_allSigmaOrPiB_cons (hl.isSigmaOrPiB (lvl + 1)) (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .s0UnliftL hl pf =>
      kpt_s0L hl false (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        (kpt_allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .s0LiftR hl pf =>
      kpt_s0R hl true (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        hΓ (allGoalOrLow_cons (Or.inr (hl.isSigmaOrPiB (lvl + 1))) (allGoalOrLow_tail hΔ)) pf)
  | .s0UnliftR hl pf =>
      kpt_s0R hl false (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        hΓ (allGoalOrLow_cons (Or.inr (by simp [IsSigmaOrPiB])) (allGoalOrLow_tail hΔ)) pf)
  | .negL φ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true := by
        simpa [isSigmaOrPiB_neg] using kpt_allSigmaOrPiB_head hΓ
      kpt_negL φ (kpt_ne_goal_of_low hGnotLow hφ)
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow (kpt_allSigmaOrPiB_tail hΓ)
          (allGoalOrLow_cons (Or.inr hφ) hΔ) pf)
  | .negR φ pf =>
      let hneg : IsSigmaOrPiB (lvl + 1) (.neg φ) = true :=
        isSigmaOrPiB_of_head_ne (fun h => by dsimp only [kptGoal] at h; cases h) hΔ
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true := by simpa [isSigmaOrPiB_neg] using hneg
      kpt_negR φ (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        (kpt_allSigmaOrPiB_cons hφ hΓ) (allGoalOrLow_tail hΔ) pf)
  | .andL a b pf =>
      let hab := kpt_allSigmaOrPiB_head hΓ
      let hp := isSigmaOrPiB_and_elim hab
      kpt_andL a b hab (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
        (kpt_allSigmaOrPiB_cons hp.1 (kpt_allSigmaOrPiB_cons hp.2 (kpt_allSigmaOrPiB_tail hΓ))) hΔ pf)
  | .andR a b pf1 pf2 =>
      let hab : IsSigmaOrPiB (lvl + 1) (.and a b) = true :=
        isSigmaOrPiB_of_head_ne (fun h => by dsimp only [kptGoal] at h; cases h) hΔ
      let hp := isSigmaOrPiB_and_elim hab
      kpt_andR a b (kpt_ne_goal_of_low hGnotLow hp.1) (kpt_ne_goal_of_low hGnotLow hp.2) hab
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
          (allGoalOrLow_cons (Or.inr hp.1) (allGoalOrLow_tail hΔ)) pf1)
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
          (allGoalOrLow_cons (Or.inr hp.2) (allGoalOrLow_tail hΔ)) pf2)
  | .orL a b pf1 pf2 =>
      let hab := kpt_allSigmaOrPiB_head hΓ
      let hp := isSigmaOrPiB_or_elim hab
      kpt_orL a b hab
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_cons hp.1 (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf1)
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_cons hp.2 (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf2)
  | .orR a b pf =>
      let hab : IsSigmaOrPiB (lvl + 1) (.or a b) = true :=
        isSigmaOrPiB_of_head_ne (fun h => by dsimp only [kptGoal] at h; cases h) hΔ
      let hp := isSigmaOrPiB_or_elim hab
      kpt_orR a b (kpt_ne_goal_of_low hGnotLow hp.1) (kpt_ne_goal_of_low hGnotLow hp.2) hab
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
          (allGoalOrLow_cons (Or.inr hp.1) (allGoalOrLow_cons (Or.inr hp.2) (allGoalOrLow_tail hΔ))) pf)
  | .impL a b pf1 pf2 =>
      let hab := kpt_allSigmaOrPiB_head hΓ
      let hp := isSigmaOrPiB_imp_elim hab
      kpt_impL a b (kpt_ne_goal_of_low hGnotLow hp.1) hab
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow (kpt_allSigmaOrPiB_tail hΓ)
          (allGoalOrLow_cons (Or.inr hp.1) hΔ) pf1)
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_cons hp.2 (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf2)
  | .impR a b pf =>
      let hab : IsSigmaOrPiB (lvl + 1) (.imp a b) = true :=
        isSigmaOrPiB_of_head_ne (fun h => by dsimp only [kptGoal] at h; cases h) hΔ
      let hp := isSigmaOrPiB_imp_elim hab
      kpt_impR a b (kpt_ne_goal_of_low hGnotLow hp.2) hab
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow (kpt_allSigmaOrPiB_cons hp.1 hΓ)
          (allGoalOrLow_cons (Or.inr hp.2) (allGoalOrLow_tail hΔ)) pf)
  | .bAllL x b s φ pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true :=
        isSigmaOrPiB_bAll_elim (kpt_allSigmaOrPiB_head (kpt_allSigmaOrPiB_tail hΓ))
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substNum x s) = true := by
        simpa [isSigmaOrPiB_substNum] using hφ
      kpt_bAllL x b s φ
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_cons hsub (kpt_allSigmaOrPiB_tail (kpt_allSigmaOrPiB_tail hΓ))) hΔ pf)
  | .bAllR x z b φ hΓlow hΔlow hfresh pf =>
      let hm : IsSigmaOrPiB (lvl + 1) (.bAll x b φ) = true :=
        isSigmaOrPiB_of_head_ne (fun h => by dsimp only [kptGoal] at h; cases h) hΔ
      let hΓlow' : AllSigmaOrPiB (lvl + 1) _ := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΓlow
      let hΔlow' : AllSigmaOrPiB (lvl + 1) _ := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΔlow
      let hΔouter : AllSigmaOrPiB (lvl + 1) (.bAll x b φ :: _) := kpt_allSigmaOrPiB_cons hm hΔlow'
      kpt_ofViExtractor (not_mem_of_allSigmaOrPiB hGnotLow hΔouter)
        (vi_extract_lvl lvl hΓlow' hΔouter (.bAllR (L := L) x z b φ hΓlow hΔlow hfresh pf))
  | .bExL x z b φ hΓlow hΔlow hfresh pf =>
      let hφ : IsSigmaOrPiB (lvl + 1) (.bEx x b φ) = true :=
        kpt_allSigmaOrPiB_head hΓ
      let hΓlow' : AllSigmaOrPiB (lvl + 1) _ := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΓlow
      let hΔlow' : AllSigmaOrPiB (lvl + 1) _ := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΔlow
      kpt_ofViExtractor (not_mem_of_allSigmaOrPiB hGnotLow hΔlow')
        (vi_extract_lvl lvl (kpt_allSigmaOrPiB_cons hφ hΓlow') hΔlow'
          (.bExL (L := L) x z b φ hΓlow hΔlow hfresh pf))
  | .bExR x b s φ pf =>
      let hm : IsSigmaOrPiB (lvl + 1) (.bEx x b φ) = true :=
        isSigmaOrPiB_of_head_ne (fun h => by dsimp only [kptGoal] at h; cases h) hΔ
      let hφ : IsSigmaOrPiB (lvl + 1) φ = true := isSigmaOrPiB_bEx_elim hm
      let hsub : IsSigmaOrPiB (lvl + 1) (φ.substNum x s) = true := by
        simpa [isSigmaOrPiB_substNum] using hφ
      kpt_bExR x b s φ (kpt_ne_goal_of_low hGnotLow hsub)
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_tail hΓ) (allGoalOrLow_cons (Or.inr hsub) (allGoalOrLow_tail hΔ)) pf)
  | .exStrR Y' t' φ' F hlen pf =>
      if hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg then
        vi_kpt_exStrR_wrap F hlen hEq
          (vi_kpt_extract_lvl lvl Y' t' Z t₂ ψg hψg
            (vi_kpt_goal_neg_cast hGnotLow hEq) hΓ
            (vi_kpt_goal_tail_cons hΔ hEq (vi_kpt_exStrR_sub hψg F hEq)) pf)
      else
        let hm : IsSigmaOrPiB (lvl + 1) (.exStr Y' t' φ') = true :=
          isSigmaOrPiB_of_head_ne hEq hΔ
        let hφ : IsSigmaOrPiB (lvl + 1) φ' = true := isSigmaOrPiB_exStr_elim hm
        let hsub : IsSigmaOrPiB (lvl + 1) (φ'.substStr Y' F) = true := by
          simpa [isSigmaOrPiB_substStr] using hφ
        kpt_exStrR_low Y' t' φ' F hlen hEq (kpt_ne_goal_of_low hGnotLow hsub) hm
          (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
            (allGoalOrLow_cons (Or.inr hsub) (allGoalOrLow_tail hΔ)) pf)
  | .exStrRename Y' Z' t' φ' hL hZφ pf =>
      if hEq : SOFormula.exStr Y' t' φ' = kptGoal Y t₁ Z t₂ ψg then
        vi_kpt_exStrRename_wrap hL hZφ hEq
          (vi_kpt_extract_lvl lvl Y' t' Z t₂ ψg hψg
            (vi_kpt_goal_neg_cast hGnotLow hEq) hΓ
            (vi_kpt_goal_tail_cons hΔ hEq (vi_kpt_exStrRename_sub hψg hEq)) pf)
      else
        let hm : IsSigmaOrPiB (lvl + 1) (.exStr Y' t' φ') = true :=
          isSigmaOrPiB_of_head_ne hEq hΔ
        let hφ : IsSigmaOrPiB (lvl + 1) φ' = true := isSigmaOrPiB_exStr_elim hm
        let hren : IsSigmaOrPiB (lvl + 1) (φ'.renameStr Y' Z') = true := by
          simpa [isSigmaOrPiB_renameStr] using hφ
        kpt_exStrRename_low Y' Z' t' φ' hL hZφ hEq (kpt_ne_goal_of_low hGnotLow hren) hm
          (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
            (allGoalOrLow_cons (Or.inr hren) (allGoalOrLow_tail hΔ)) pf)
  | .exStrL Y' Z' t' φ' hZL hZt hZΓ hZΔ hZφ pf =>
      let hm := kpt_allSigmaOrPiB_head hΓ
      let hφ : IsSigmaOrPiB (lvl + 1) φ' = true := isSigmaOrPiB_exStr_elim hm
      let hren : IsSigmaOrPiB (lvl + 1) (φ'.renameStr Y' Z') = true := by
        simpa [isSigmaOrPiB_renameStr] using hφ
      kpt_exStrL Y' Z' t' φ' hZL hZt hZΓ hZΔ hZφ hm
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_cons hren (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .allStrL Y' t' φ' F hlen pf =>
      let hm := kpt_allSigmaOrPiB_head hΓ
      let hφ : IsSigmaOrPiB (lvl + 1) φ' = true := isSigmaOrPiB_allStr_elim hm
      let hsub : IsSigmaOrPiB (lvl + 1) (φ'.substStr Y' F) = true := by
        simpa [isSigmaOrPiB_substStr] using hφ
      kpt_allStrL Y' t' φ' F hlen hm
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_cons hsub (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .allStrRename Y' Z' t' φ' hL hZφ pf =>
      let hm := kpt_allSigmaOrPiB_head hΓ
      let hφ : IsSigmaOrPiB (lvl + 1) φ' = true := isSigmaOrPiB_allStr_elim hm
      let hren : IsSigmaOrPiB (lvl + 1) (φ'.renameStr Y' Z') = true := by
        simpa [isSigmaOrPiB_renameStr] using hφ
      kpt_allStrRename Y' Z' t' φ' hL hZφ hm
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow
          (kpt_allSigmaOrPiB_cons hren (kpt_allSigmaOrPiB_tail hΓ)) hΔ pf)
  | .allStrR Y' Z' t' φ' hZL hZt hZΓ hZΔ hZφ pf =>
      let hm : IsSigmaOrPiB (lvl + 1) (.allStr Y' t' φ') = true :=
        isSigmaOrPiB_of_head_ne (fun h => by dsimp only [kptGoal] at h; cases h) hΔ
      let hφ : IsSigmaOrPiB (lvl + 1) φ' = true := isSigmaOrPiB_allStr_elim hm
      let hren : IsSigmaOrPiB (lvl + 1) (φ'.renameStr Y' Z') = true := by
        simpa [isSigmaOrPiB_renameStr] using hφ
      kpt_allStrR Y' Z' t' φ' hZL hZt hZΓ hZΔ hZφ (kpt_ne_goal_of_low hGnotLow hren) hm
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
          (allGoalOrLow_cons (Or.inr hren) (allGoalOrLow_tail hΔ)) pf)
  | .comp Y' t' ψ' x hx hYt hYψ => kpt_comp Y' t' ψ' x hx hYt hYψ
  | .cut φ hcut pf1 pf2 =>
      let hcut' : IsSigmaOrPiB (lvl + 1) φ = true := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hcut
      kpt_cut φ hcut' (kpt_ne_goal_of_low hGnotLow hcut')
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow hΓ
          (allGoalOrLow_cons (Or.inr hcut') hΔ) pf1)
        (vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψg hψg hGnotLow (kpt_allSigmaOrPiB_cons hcut' hΓ) hΔ pf2)
  | .ind x t φ hφrank hΓlow hΔlow hfresh pfB pfS =>
      let hΓlow' : AllSigmaOrPiB (lvl + 1) _ := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΓlow
      let hΔlow' : AllSigmaOrPiB (lvl + 1) _ := by
        simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hΔlow
      let hφsub : IsSigmaOrPiB (lvl + 1) (φ.substNum x t) = true := by
        have hsp : IsSigmaOrPiB (lvl + 1) φ = true := by simp [IsSigmaOrPiB, hφrank]
        simpa [isSigmaOrPiB_substNum] using hsp
      let hΔouter := kpt_allSigmaOrPiB_cons hφsub hΔlow'
      kpt_ofViExtractor (not_mem_of_allSigmaOrPiB hGnotLow hΔouter)
        (vi_extract_lvl lvl hΓlow' hΔouter
          (.ind (L := L) x t φ hφrank hΓlow hΔlow hfresh pfB pfS))
termination_by sizeOf pfRoot

/-- **Arbitrary-Level KPT Witnessing Theorem (`vi_sigmaB_succ_kpt_witnessing`, `i ≥ 1`):**
For every `i ≥ 1`, from any `ViProof i [] [] [.exStr Y t₁ (.allStr Z t₂ ψ)]` with
`IsPiB i ψ = true` (i.e., `∀∃`- / `Σ^B_{i+1}`-shape over `Π^B_i`), extract a constant-round
`r ≥ 1` interactive Student–Teacher protocol `P : SOKPTProtocol (i - 1) r` in `FP^{Σᵖ_{i-1}}`
that wins against every `checkWitD` Teacher on `u₀ : Word`. -/
theorem vi_sigmaB_succ_kpt_witnessing {i : Nat} (hi : 1 ≤ i) (Y : Nat) (t₁ : NumTerm)
    (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula) (hψ : IsPiB i ψ = true)
    (pf : ViProof i [] [] [.exStr Y t₁ (.allStr Z t₂ ψ)]) :
    ∃ r : Nat, 1 ≤ r ∧ ∃ P : SOKPTProtocol (i - 1) r,
      ∀ u₀ : Word, P.Wins (i - 1) Y t₁ Z t₂ ψ u₀ := by
  obtain ⟨lvl, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one]
  by_cases hGlow : IsSigmaOrPiB (lvl + 1) (kptGoal Y t₁ Z t₂ ψ) = true
  · have hSigGoal : IsSigmaB (lvl + 1) (.allStr Z t₂ ψ) = true := by
      dsimp only [kptGoal] at hGlow
      simp only [IsSigmaOrPiB, isPiB_succ_exStr, isSigmaB_succ_exStr, Bool.or_eq_true] at hGlow
      rcases hGlow with hs | hp
      · exact hs
      · have hs' : IsSigmaB (lvl + 1) (.exStr Y t₁ (.allStr Z t₂ ψ)) = true :=
          isSigmaB_mono (Nat.le_succ lvl) (.exStr Y t₁ (.allStr Z t₂ ψ)) hp
        simpa [isSigmaB_succ_exStr] using hs'
    obtain ⟨f, hf, hsat⟩ :=
      vi_sigmaB_i_witnessing (Nat.succ_pos lvl) Y t₁ (.allStr Z t₂ ψ) hSigGoal pf
    refine ⟨1, le_rfl, .single f hf, fun u₀ => ?_⟩
    dsimp only [SOKPTProtocol.Wins, SOKPTProtocol.WinsAux]
    exact hsat u₀
  · have hGnotLow : IsSigmaOrPiB (lvl + 1) (kptGoal Y t₁ Z t₂ ψ) = false :=
      Bool.eq_false_iff.mpr hGlow
    let ext := vi_kpt_extract_lvl lvl Y t₁ Z t₂ ψ hψ hGnotLow (by rfl)
      (allGoalOrLow_cons (Or.inl rfl) (by intro _ h; cases h)) pf
    refine ⟨kptRounds ext.rounds, ?_, LinearKPT.compileAux 0 (kptDummy t₁) (kptDummy_inBM lvl t₁)
      ext.machine, fun u₀ => ?_⟩
    · cases ext.rounds <;> simp [kptRounds]
    · have hInEmpty : AllWitCheck lvl (numEnvOf u₀) (strEnvOf u₀)
          (inSlotsD lvl [] [kptGoal Y t₁ Z t₂ ψ]) [] = true := by
        dsimp only [kptGoal]
        simp [inSlotsD, AllWitCheck, allWitCheckFrom, inRightSlotD,
          isStrictPiD_exStr_false]
      have hrun := ext.sound u₀ u₀ [] (fun _ hp => by cases hp)
        (fun _ => sameGEnv_refl _ u₀) hInEmpty
      have hFalse : (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) [] [kptGoal Y t₁ Z t₂ ψ]) = [] := by
        simp [outSlotsKPT]
      have hrunF : ext.machine.Runs Y t₁ Z t₂ ψ (fun _ => False) u₀
          (pairWord (pairWord u₀ (pairWord u₀ [])) []) := by
        refine LinearKPT.runs_mono (fun rawOut hOut => ?_) hrun
        rw [hFalse] at hOut
        simp [ExistsWitCheck, existsWitCheckFrom] at hOut
      exact LinearKPT.compileAux_winsAux hψ (kptDummy t₁) (kptDummy_inBM lvl t₁) 0 ext.machine
        u₀ [] u₀ rfl rfl hrunF

/-- **Bare-Word `Δ^B_i` KPT Witnessing Theorem (`vi_sigmaB_succ_kpt_witnessing_delta`, `i ≥ 1`):**
When the inner matrix `ψ` lies in `Δ^B_i` (`IsDeltaB i ψ = true`) and `G ∉ Σ^B_i ∪ Π^B_i`,
collapses the Teacher to bare witness words `W` (`SOKPTProtocol.WinsDelta`) without inner
witness tags. -/
theorem vi_sigmaB_succ_kpt_witnessing_delta {i : Nat} (hi : 1 ≤ i) (Y : Nat) (t₁ : NumTerm)
    (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula) (hDψ : IsDeltaB i ψ = true)
    (pf : ViProof i [] [] [.exStr Y t₁ (.allStr Z t₂ ψ)]) :
    ∃ r : Nat, 1 ≤ r ∧ ∃ P : SOKPTProtocol (i - 1) r,
      ∀ u₀ : Word, P.WinsDelta (i - 1) Y t₁ Z t₂ ψ u₀ := by
  have hψPi : IsPiB i ψ = true := by
    simp only [IsDeltaB, Bool.and_eq_true] at hDψ; exact hDψ.2
  obtain ⟨r, hr, P, hP⟩ := vi_sigmaB_succ_kpt_witnessing hi Y t₁ Z t₂ ψ hψPi pf
  obtain ⟨lvl, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one] at hP ⊢
  by_cases hDall : IsDeltaB (lvl + 1) (.allStr Z t₂ ψ) = true
  · have hSigGoal : IsSigmaB (lvl + 1) (.allStr Z t₂ ψ) = true := by
      simp only [IsDeltaB, Bool.and_eq_true] at hDall; exact hDall.1
    obtain ⟨f, hf, hsat⟩ :=
      vi_sigmaB_i_witnessing (Nat.succ_pos lvl) Y t₁ (.allStr Z t₂ ψ) hSigGoal pf
    exact ⟨1, le_rfl, .single f hf, fun u₀ => hsat u₀⟩
  · have hDallF : IsDeltaB (lvl + 1) (.allStr Z t₂ ψ) = false := Bool.eq_false_iff.mpr hDall
    refine ⟨r, hr, P.adaptHistAux id inBM_FP_SigmaP_id, fun u₀ => ?_⟩
    exact SOKPTProtocol.adaptHistAux_to_delta hDψ hDallF u₀ P id inBM_FP_SigmaP_id u₀ (hP u₀)

end ViKPTMainTheorem

end PNP.SecondOrderPHHierarchy
