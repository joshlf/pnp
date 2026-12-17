/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ShengEllen21SyncMPCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Binary Consensus Extension-Based Lower Bound (Sheng & Ellen 2021, Section 4)

This module formalizes Section 4 of Yilun Sheng and Faith Ellen, *"Extension-Based Proofs for
Synchronous Message Passing"*, *35th DISC 2021*, LIPIcs Vol. 209, Art. 36, pp. 36:1–36:17,
`doi:10.4230/LIPIcs.DISC.2021.36`:

1. **Schedule Normalization & Coupling (`Section 1`):** Decidable structural predicates for
   `Phase0Witness` / `PhaseRWitness`, `mkOneCrash`, `normalizeSched`, and round-`(r + 1)`
   coupling identities across `mkOneCrash` chains and symmetric bridges.
2. **Binary Consensus Extension-Based Prover (`Section 2`, Section 4):**
   - `twoRound_nonCrashing_divergence`: Explicit 2-round non-crashing divergence lemma.
   - `phaseTProver`, `phaseRProver`, and `binaryConsensusProver` with full `Valid 1`, winning
     (`binaryConsensusProver_wins`), and `no_tRound_binaryConsensusAlgo` (`t ≥ 1`, `n ≥ t + 2`).
-/

set_option autoImplicit false

namespace PNP.ShengEllen21BinaryExtTheorem

open PNP.ShengEllen21SyncMPCore

/-! ## Section 1: Decidable Predicates, Normalization, and Round Coupling -/

/-- Decidability of `OneRoundSched.Applicable` on finite process sets. -/
instance instDecidableApplicable {n : ℕ} {Val : Type}
    (σ : OneRoundSched n) (C : SyncConfig n Val) : Decidable (σ.Applicable C) :=
  Fintype.decidableForallFintype

/-- Decidability of `OneRoundSched.QOnly` on finite process sets. -/
instance instDecidableQOnly {n : ℕ}
    (σ : OneRoundSched n) (Q : Finset (Fin n)) : Decidable (σ.QOnly Q) :=
  Fintype.decidableForallFintype

/-- Decidability of `ValidSched` for finite schedules. -/
instance instDecidableValidSched {n : ℕ} {Val : Type} :
    (C : SyncConfig n Val) → (u : ℕ) → (σs : List (OneRoundSched n)) →
    Decidable (ValidSched C u σs)
  | _, _, [] => isTrue trivial
  | C, u, σ :: rest =>
    let _ := instDecidableValidSched (stepConfig C σ) u rest
    inferInstanceAs (Decidable (σ.Applicable C ∧ (σ.crashesIn C).card ≤ u ∧
      ValidSched (stepConfig C σ) u rest))

/-- Decidability of `QOnlySched` for finite schedules. -/
instance instDecidableQOnlySched {n : ℕ} (Q : Finset (Fin n)) :
    (σs : List (OneRoundSched n)) → Decidable (QOnlySched Q σs)
  | [] => isTrue fun _ h => by simp at h
  | σ :: rest =>
    let _ := instDecidableQOnlySched Q rest
    if h1 : σ.QOnly Q then
      if h2 : QOnlySched Q rest then
        isTrue fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs
          · exact h1
          · exact h2 s hs
      else isFalse fun h => h2 fun s hs => h s (by simp [hs])
    else isFalse fun h => h1 (h σ (by simp))

/-- Structural decidable precondition of `Phase0Witness` (independent of `Alg`). -/
def Phase0Struct {n : ℕ} {Val : Type} (t : ℕ)
    (x : InitCfg n Val) (Q : Finset (Fin n)) (u : ℕ)
    (σs : List (OneRoundSched n)) (p : Fin n) : Prop :=
  σs.length = t ∧ ValidSched (initSyncCfg x) u σs ∧ QOnlySched Q σs ∧ p ∈ Q ∧
    (runSched (initSyncCfg x) σs p).isSome

/-- Decidability of `Phase0Struct`. -/
instance instDecidablePhase0Struct {n : ℕ} {Val : Type} (t : ℕ)
    (x : InitCfg n Val) (Q : Finset (Fin n)) (u : ℕ)
    (σs : List (OneRoundSched n)) (p : Fin n) :
    Decidable (Phase0Struct t x Q u σs p) :=
  inferInstanceAs (Decidable (σs.length = t ∧ ValidSched (initSyncCfg x) u σs ∧
    QOnlySched Q σs ∧ p ∈ Q ∧ (runSched (initSyncCfg x) σs p).isSome))

/-- Structural decidable precondition of `PhaseRWitness` (independent of `Alg`). -/
def PhaseRStruct {n : ℕ} {Val : Type} (rem : ℕ)
    (C : SyncConfig n Val) (σr : OneRoundSched n) (u : ℕ)
    (σs : List (OneRoundSched n)) (p : Fin n) : Prop :=
  σs.length = rem ∧ ValidSched (stepConfig C σr) u σs ∧
    (runSched (stepConfig C σr) σs p).isSome

/-- Decidability of `PhaseRStruct`. -/
instance instDecidablePhaseRStruct {n : ℕ} {Val : Type} (rem : ℕ)
    (C : SyncConfig n Val) (σr : OneRoundSched n) (u : ℕ)
    (σs : List (OneRoundSched n)) (p : Fin n) :
    Decidable (PhaseRStruct rem C σr u σs p) :=
  inferInstanceAs (Decidable (σs.length = rem ∧ ValidSched (stepConfig C σr) u σs ∧
    (runSched (stepConfig C σr) σs p).isSome))

/-- `Q`-only schedules preserve `ValidSched` across configurations agreeing on `Q` and agreeing on
active status outside `Q`. -/
theorem validSched_eq_of_QOnly_same {n : ℕ} {Val : Type}
    {Q : Finset (Fin n)} {C C' : SyncConfig n Val}
    (hCQ : ∀ q ∈ Q, C q = C' q)
    (hOut : ∀ j, j ∉ Q → ((C j).isSome ↔ (C' j).isSome))
    {u : ℕ} {σs : List (OneRoundSched n)} (hQ : QOnlySched Q σs) :
    ValidSched C u σs ↔ ValidSched C' u σs := by
  induction σs generalizing C C' with
  | nil => simp [ValidSched]
  | cons σ rest ih =>
    have hσQ : σ.QOnly Q := hQ σ (by simp)
    have hRestQ : QOnlySched Q rest := fun s hs => hQ s (by simp [hs])
    have hSameAct : ∀ i : Fin n, (C i).isSome ↔ (C' i).isSome := fun i => by
      by_cases hi : i ∈ Q
      · rw [hCQ i hi]
      · exact hOut i hi
    have hApp : σ.Applicable C ↔ σ.Applicable C' := by
      simp only [OneRoundSched.Applicable]
      constructor <;> intro h i
      · refine ⟨fun hi => (h i).1 ((hSameAct i).mpr hi), fun hi => (h i).2 ?_⟩
        simp only [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none] at hi ⊢
        exact fun hs => hi ((hSameAct i).mp hs)
      · refine ⟨fun hi => (h i).1 ((hSameAct i).mp hi), fun hi => (h i).2 ?_⟩
        simp only [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none] at hi ⊢
        exact fun hs => hi ((hSameAct i).mpr hs)
    have hCrash : σ.crashesIn C = σ.crashesIn C' := by
      ext i
      simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and,
        hSameAct i]
    have hStepQ : ∀ q ∈ Q, stepConfig C σ q = stepConfig C' σ q := fun q hq => by
      apply stepConfig_eq_of_indist (hCQ q hq) Iff.rfl
      intro j hji
      by_cases hjQ : j ∈ Q
      · rw [hCQ j hjQ]
      · have hnot : q ∉ σ j := fun h => hji (Finset.mem_singleton.mp (hσQ j hjQ h)).symm
        simp [hnot]
    have hStepOut : ∀ j, j ∉ Q →
        ((stepConfig C σ j).isSome ↔ (stepConfig C' σ j).isSome) := fun j hj => by
      simp only [stepConfig_isSome_iff, hOut j hj]
    have hIH := ih hStepQ hStepOut hRestQ
    simp only [ValidSched, hApp, hCrash, hIH]

/-- `Q`-only schedule starting from an active subset preserves `Q`-only indistinguishability of
initial configurations. -/
theorem initSyncCfg_agree_on_erase {n : ℕ} (j : Fin n) (x y : InitCfg n (Fin 2))
    (hxy : ∀ q ∈ Finset.univ.erase j, x q = y q) :
    (∀ q ∈ Finset.univ.erase j, initSyncCfg x q = initSyncCfg y q) ∧
    (∀ i, i ∉ Finset.univ.erase j →
      ((initSyncCfg x i).isSome ↔ (initSyncCfg y i).isSome)) := by
  refine ⟨fun q hq => by simp [initSyncCfg, hxy q hq], fun i _ => by simp [initSyncCfg]⟩

/-- One-round schedule in which active process `a` sends to `T` and all other active processes in
`C` broadcast to `Finset.univ`. -/
def mkOneCrash {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (a : Fin n) (T : Finset (Fin n)) : OneRoundSched n :=
  fun i => if i = a then T else if (C i).isSome then Finset.univ else ∅

/-- `mkOneCrash C a T` is applicable to `C` when `a ∈ activeSet C` and `a ∈ T`. -/
theorem mkOneCrash_applicable {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {a : Fin n} {T : Finset (Fin n)}
    (ha : a ∈ activeSet C) (haT : a ∈ T) :
    (mkOneCrash C a T).Applicable C := by
  intro i
  by_cases hia : i = a
  · subst hia
    have haSome : (C i).isSome := mem_activeSet_iff.mp ha
    refine ⟨fun _ => by simp [mkOneCrash, haT],
      fun hNone => by simp [Option.isNone_iff_eq_none] at hNone; simp [hNone] at haSome⟩
  · refine ⟨fun hi => by simp [mkOneCrash, hia, hi],
      fun hi => by
        simp only [Option.isNone_iff_eq_none] at hi
        simp [mkOneCrash, hia, hi]⟩

/-- When `a ∈ activeSet C` and `T ≠ Finset.univ`, `mkOneCrash C a T` crashes exactly `{a}`. -/
theorem mkOneCrash_crashesIn {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {a : Fin n} {T : Finset (Fin n)}
    (ha : a ∈ activeSet C) (hT : T ≠ Finset.univ) :
    (mkOneCrash C a T).crashesIn C = {a} := by
  ext i
  simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases hia : i = a
  · subst hia
    simp [mkOneCrash, hT, mem_activeSet_iff.mp ha]
  · cases hCi : C i <;> simp [mkOneCrash, hia, hCi]

/-- If `c ∈ σ.crashesIn C`, then `stepConfig C σ c = none`. -/
theorem stepConfig_eq_none_of_crashesIn {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {σ : OneRoundSched n} {c : Fin n} (hc : c ∈ σ.crashesIn C) :
    stepConfig C σ c = none := by
  cases h : stepConfig C σ c with
  | none => rfl
  | some _ =>
    have hMem : c ∈ activeSet (stepConfig C σ) := mem_activeSet_iff.mpr (by simp [h])
    rw [activeSet_stepConfig] at hMem
    exact absurd hc (Finset.mem_sdiff.mp hMem).2

/-- Normalize any `1`-crash applicable schedule `γ` on `C` by restricting crashed senders' targets
to `activeSet C`. -/
def normalizeSched {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (γ : OneRoundSched n) : OneRoundSched n :=
  fun i =>
    if (C i).isSome then
      if γ i = Finset.univ then Finset.univ else γ i ∩ activeSet C
    else ∅

/-- `normalizeSched C γ` induces the exact same next configuration as `γ`. -/
theorem stepConfig_normalizeSched {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (γ : OneRoundSched n) :
    stepConfig C (normalizeSched C γ) = stepConfig C γ := by
  funext i
  by_cases hiAct : (C i).isSome
  · apply stepConfig_eq_of_indist rfl
    · by_cases hγ : γ i = Finset.univ
      · simp [normalizeSched, hiAct, hγ]
      · have hNe : γ i ∩ activeSet C ≠ Finset.univ := by
          intro hEq
          have hSub : Finset.univ ⊆ γ i := by
            rw [← hEq]; exact Finset.inter_subset_left
          exact hγ (Finset.eq_univ_iff_forall.mpr fun x => hSub (Finset.mem_univ x))
        simp [normalizeSched, hiAct, hγ, hNe]
    · intro j hji
      by_cases hjSome : (C j).isSome
      · by_cases hγj : γ j = Finset.univ
        · simp [normalizeSched, hjSome, hγj]
        · have hiMem : i ∈ activeSet C := mem_activeSet_iff.mpr hiAct
          simp [normalizeSched, hjSome, hγj, hiMem]
      · have hjNone : C j = none := by cases h : C j <;> simp_all
        simp [hjNone]
  · have hiNone : C i = none := by cases h : C i <;> simp_all
    simp [stepConfig, hiNone]

/-- `normalizeSched C γ` preserves applicability and exact crash set. -/
theorem normalizeSched_props {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {γ : OneRoundSched n} (hApp : γ.Applicable C) :
    (normalizeSched C γ).Applicable C ∧
    (normalizeSched C γ).crashesIn C = γ.crashesIn C := by
  refine ⟨fun i => ?_, ?_⟩
  · constructor
    · intro hi
      by_cases hγ : γ i = Finset.univ
      · simp [normalizeSched, hi, hγ]
      · simp [normalizeSched, hi, hγ, (hApp i).1 hi, mem_activeSet_iff.mpr hi]
    · intro hi
      simp only [Option.isNone_iff_eq_none] at hi
      have : ¬ (C i).isSome := by simp [hi]
      simp [normalizeSched, this]
  · ext i
    simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : (C i).isSome
    · by_cases hγ : γ i = Finset.univ
      · simp [normalizeSched, hi, hγ]
      · have hNe : γ i ∩ activeSet C ≠ Finset.univ := fun hEq =>
          hγ (Finset.eq_univ_iff_forall.mpr fun x =>
            Finset.inter_subset_left (hEq ▸ Finset.mem_univ x))
        simp [normalizeSched, hi, hγ, hNe]
    · rw [Bool.not_eq_true] at hi; simp [hi]

/-- If `(γ.crashesIn C).card = 0` and `γ.Applicable C`, then `normalizeSched C γ = schedFailFree C`. -/
theorem normalizeSched_eq_failFree {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {γ : OneRoundSched n} (_hApp : γ.Applicable C)
    (hCard : (γ.crashesIn C).card = 0) :
    normalizeSched C γ = schedFailFree C := by
  have hEmpty : γ.crashesIn C = ∅ := Finset.card_eq_zero.mp hCard
  funext i
  by_cases hi : (C i).isSome
  · have hUniv : γ i = Finset.univ := by
      by_contra hNe
      have hMem : i ∈ γ.crashesIn C := by simp [OneRoundSched.crashesIn, hi, hNe]
      rw [hEmpty] at hMem; exact Finset.notMem_empty i hMem
    simp [normalizeSched, schedFailFree, schedAlpha, hi, hUniv, mem_activeSet_iff.mpr hi]
  · simp [normalizeSched, schedFailFree, schedAlpha, hi]

/-- If `(γ.crashesIn C).card = 1`, then `normalizeSched C γ` equals `mkOneCrash C a T` for a unique
`a ∈ activeSet C` and `T ⊆ activeSet C` with `a ∈ T` and `T ≠ Finset.univ`. -/
theorem normalizeSched_eq_mkOneCrash {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {γ : OneRoundSched n} (hApp : γ.Applicable C)
    (hCard : (γ.crashesIn C).card = 1) :
    ∃ a ∈ activeSet C, ∃ T ⊆ activeSet C,
      a ∈ T ∧ T ≠ Finset.univ ∧ normalizeSched C γ = mkOneCrash C a T := by
  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hCard
  have haMem : a ∈ γ.crashesIn C := haEq ▸ Finset.mem_singleton_self a
  have haProps : (C a).isSome ∧ γ a ≠ Finset.univ := by
    simpa [OneRoundSched.crashesIn] using haMem
  refine ⟨a, mem_activeSet_iff.mpr haProps.1, γ a ∩ activeSet C, Finset.inter_subset_right,
    Finset.mem_inter.mpr ⟨(hApp a).1 haProps.1, mem_activeSet_iff.mpr haProps.1⟩, ?_, ?_⟩
  · intro hEq
    exact haProps.2 (Finset.eq_univ_iff_forall.mpr fun x =>
      Finset.inter_subset_left (hEq ▸ Finset.mem_univ x))
  · funext i
    by_cases hia : i = a
    · subst hia; simp [normalizeSched, mkOneCrash, haProps.1, haProps.2]
    · by_cases hi : (C i).isSome
      · have hUniv : γ i = Finset.univ := by
          by_contra hNe
          have hiMem : i ∈ γ.crashesIn C := by simp [OneRoundSched.crashesIn, hi, hNe]
          rw [haEq, Finset.mem_singleton] at hiMem
          exact hia hiMem
        simp [normalizeSched, mkOneCrash, hia, hi, hUniv]
      · simp [normalizeSched, mkOneCrash, hia, hi]

/-- Pointwise agreement of adjacent `mkOneCrash` schedules `(T, insert ℓ T)` on
`(activeSet C \ {a}) \ {ℓ}`. -/
theorem stepConfig_mkOneCrash_insert_agree {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) {a ℓ : Fin n} {T : Finset (Fin n)} :
    let Q := (activeSet C \ {a}) \ {ℓ}
    ∀ q ∈ Q, stepConfig C (mkOneCrash C a T) q = stepConfig C (mkOneCrash C a (insert ℓ T)) q := by
  intro Q q hq
  simp only [Q, Finset.mem_sdiff, Finset.mem_singleton] at hq
  apply stepConfig_eq_of_indist rfl
  · simp [mkOneCrash, hq.1.2]
  · intro j _
    by_cases hja : j = a
    · subst hja; simp [mkOneCrash, hq.2]
    · simp [mkOneCrash, hja]

/-- Pointwise agreement of `μ_{a, b}` and `μ_{b, a}` on `(activeSet C \ {a}) \ {b}`. -/
theorem stepConfig_symm_bridge_agree {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) {a b : Fin n}
    (ha : a ∈ activeSet C) (hb : b ∈ activeSet C) (hab : a ≠ b) :
    let μab := mkOneCrash C a ((activeSet C).erase b)
    let μba := mkOneCrash C b ((activeSet C).erase a)
    let Q := (activeSet C \ {a}) \ {b}
    ∀ q ∈ Q, stepConfig C μab q = stepConfig C μba q := by
  intro μab μba Q q hq
  simp only [Q, Finset.mem_sdiff, Finset.mem_singleton] at hq
  apply stepConfig_eq_of_indist rfl
  · simp [μab, μba, mkOneCrash, hq.1.2, hq.2]
  · intro j _
    by_cases hja : j = a
    · subst hja
      simp [μab, μba, mkOneCrash, hab, hq.2, hq.1.1, mem_activeSet_iff.mp ha]
    · by_cases hjb : j = b
      · subst hjb
        simp [μab, μba, mkOneCrash, hab.symm, hq.1.2, hq.1.1, mem_activeSet_iff.mp hb]
      · simp [μab, μba, mkOneCrash, hja, hjb]

/-- Pointwise agreement of `schedFailFree C` and `mkOneCrash C a (activeSet C)` on `activeSet C \ {a}`. -/
theorem stepConfig_failFree_fullCrash_agree {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) {a : Fin n} (ha : a ∈ activeSet C) :
    let α := schedFailFree C
    let βfull := mkOneCrash C a (activeSet C)
    let Q := activeSet C \ {a}
    ∀ q ∈ Q, stepConfig C α q = stepConfig C βfull q := by
  intro α βfull Q q hq
  simp only [Q, Finset.mem_sdiff, Finset.mem_singleton] at hq
  apply stepConfig_eq_of_indist rfl
  · simp [α, βfull, schedFailFree, schedAlpha, mkOneCrash, hq.2, hq.1, mem_activeSet_iff.mp hq.1]
  · intro j _
    by_cases hja : j = a
    · subst hja
      simp [α, βfull, schedFailFree, schedAlpha, mkOneCrash, ha, hq.1, mem_activeSet_iff.mp ha]
    · by_cases hj : (C j).isSome
      · simp [α, βfull, schedFailFree, schedAlpha, mkOneCrash, hja, hj, mem_activeSet_iff.mpr hj]
      · have hjNone : C j = none := by cases h : C j <;> simp_all
        simp [α, βfull, schedFailFree, schedAlpha, mkOneCrash, hja, hjNone]

/-- General round-`r + 1` crash coupling between `σ₁` and `σ₂` when both agree on `Q ⊆ activeSet`. -/
theorem stepConfig_alpha_eq_of_agree {n : ℕ} {Val : Type} (hn : 2 ≤ n)
    {C : SyncConfig n Val} {σ₁ σ₂ : OneRoundSched n} {Q : Finset (Fin n)}
    (hQ1 : Q ⊆ activeSet (stepConfig C σ₁)) (hQ2 : Q ⊆ activeSet (stepConfig C σ₂))
    (hAgree : ∀ q ∈ Q, stepConfig C σ₁ q = stepConfig C σ₂ q) :
    stepConfig (stepConfig C σ₁) (schedAlpha (stepConfig C σ₁) Q) =
    stepConfig (stepConfig C σ₂) (schedAlpha (stepConfig C σ₂) Q) := by
  funext i
  by_cases hiQ : i ∈ Q
  · exact stepConfig_eq_of_indist (hAgree i hiQ)
      (by
        have _h1 : (stepConfig C σ₁ i).isSome := mem_activeSet_iff.mp (hQ1 hiQ)
        have h2 : (stepConfig C σ₂ i).isSome := mem_activeSet_iff.mp (hQ2 hiQ)
        simp only [schedAlpha, _h1, h2, hiQ, ↓reduceIte])
      fun j hji => by
        by_cases hjQ : j ∈ Q
        · have _hj1 : (stepConfig C σ₁ j).isSome := mem_activeSet_iff.mp (hQ1 hjQ)
          have hj2 : (stepConfig C σ₂ j).isSome := mem_activeSet_iff.mp (hQ2 hjQ)
          simp only [schedAlpha, hj2, hjQ, ↓reduceIte, hAgree j hjQ]
        · have h1 : i ∉ schedAlpha (stepConfig C σ₁) Q j := fun h =>
            hji (Finset.mem_singleton.mp (schedAlpha_qOnly (stepConfig C σ₁) Q j hjQ h)).symm
          have h2 : i ∉ schedAlpha (stepConfig C σ₂) Q j := fun h =>
            hji (Finset.mem_singleton.mp (schedAlpha_qOnly (stepConfig C σ₂) Q j hjQ h)).symm
          simp [h1, h2]
  · have hN1 : stepConfig (stepConfig C σ₁) (schedAlpha (stepConfig C σ₁) Q) i = none := by
      cases h : stepConfig (stepConfig C σ₁) (schedAlpha (stepConfig C σ₁) Q) i with
      | none => rfl
      | some _ =>
        have hMem : i ∈ activeSet (stepConfig (stepConfig C σ₁) (schedAlpha (stepConfig C σ₁) Q)) :=
          mem_activeSet_iff.mpr (by simp [h])
        rw [activeSet_stepConfig_alpha hn (stepConfig C σ₁) hQ1] at hMem
        exact absurd hMem hiQ
    have hN2 : stepConfig (stepConfig C σ₂) (schedAlpha (stepConfig C σ₂) Q) i = none := by
      cases h : stepConfig (stepConfig C σ₂) (schedAlpha (stepConfig C σ₂) Q) i with
      | none => rfl
      | some _ =>
        have hMem : i ∈ activeSet (stepConfig (stepConfig C σ₂) (schedAlpha (stepConfig C σ₂) Q)) :=
          mem_activeSet_iff.mpr (by simp [h])
        rw [activeSet_stepConfig_alpha hn (stepConfig C σ₂) hQ2] at hMem
        exact absurd hMem hiQ
    rw [hN1, hN2]

/-- Round-`r + 1` crash coupling for adjacent `mkOneCrash` schedules `(T, insert ℓ T)`: crashing `ℓ`
immediately in round `r + 1` yields identical configurations everywhere. -/
theorem stepConfig_alpha_after_mkOneCrash_insert {n : ℕ} {Val : Type} (hn : 2 ≤ n)
    (C : SyncConfig n Val) {a ℓ : Fin n} {T : Finset (Fin n)}
    (ha : a ∈ activeSet C) (_hℓ : ℓ ∈ activeSet C) (_hNeq : a ≠ ℓ)
    (_hTsub : T ⊆ activeSet C) (_haT : a ∈ T) (hTne : T ≠ Finset.univ)
    (hInsNe : insert ℓ T ≠ Finset.univ) :
    let β := mkOneCrash C a T
    let β' := mkOneCrash C a (insert ℓ T)
    let Q := (activeSet C \ {a}) \ {ℓ}
    stepConfig (stepConfig C β) (schedAlpha (stepConfig C β) Q) =
    stepConfig (stepConfig C β') (schedAlpha (stepConfig C β') Q) := by
  dsimp only
  refine stepConfig_alpha_eq_of_agree hn ?_ ?_ (stepConfig_mkOneCrash_insert_agree C)
  · intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hTne]
    exact (Finset.mem_sdiff.mp hq).1
  · intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hInsNe]
    exact (Finset.mem_sdiff.mp hq).1

/-- Symmetric round-`r + 1` crash coupling between `μ_{a, b}` and `μ_{b, a}` after crashing `b` vs
`a` on `Q = activeSet C \ {a, b}`. -/
theorem stepConfig_alpha_after_symm_bridge {n : ℕ} {Val : Type} (hn : 2 ≤ n)
    (C : SyncConfig n Val) {a b : Fin n}
    (ha : a ∈ activeSet C) (hb : b ∈ activeSet C) (hab : a ≠ b) :
    let μab := mkOneCrash C a ((activeSet C).erase b)
    let μba := mkOneCrash C b ((activeSet C).erase a)
    let Q := (activeSet C \ {a}) \ {b}
    stepConfig (stepConfig C μab) (schedAlpha (stepConfig C μab) Q) =
    stepConfig (stepConfig C μba) (schedAlpha (stepConfig C μba) Q) := by
  dsimp only
  have hNeAb : (activeSet C).erase b ≠ Finset.univ := fun hEq =>
    (Finset.mem_erase.mp (hEq ▸ Finset.mem_univ b)).1 rfl
  have hNeBa : (activeSet C).erase a ≠ Finset.univ := fun hEq =>
    (Finset.mem_erase.mp (hEq ▸ Finset.mem_univ a)).1 rfl
  refine stepConfig_alpha_eq_of_agree hn ?_ ?_ (stepConfig_symm_bridge_agree C ha hb hab)
  · intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hNeAb]
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hq
    exact Finset.mem_sdiff.mpr ⟨hq.1.1, by simp [hq.1.2]⟩
  · intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn hb hNeBa]
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hq
    exact Finset.mem_sdiff.mpr ⟨hq.1.1, by simp [hq.2]⟩

/-- Coupling between failure-free `α` (crashing `a` in round `r + 1`) and `β_full(a)` (crashed
`a` in round `r`, failure-free in round `r + 1`) when `activeSet C ≠ Finset.univ`. -/
theorem stepConfig_alpha_after_failFree_vs_fullCrash {n : ℕ} {Val : Type} (hn : 2 ≤ n)
    (C : SyncConfig n Val) {a : Fin n} (ha : a ∈ activeSet C)
    (hNotUniv : activeSet C ≠ Finset.univ) :
    let α := schedFailFree C
    let βfull := mkOneCrash C a (activeSet C)
    let Q := activeSet C \ {a}
    stepConfig (stepConfig C α) (schedAlpha (stepConfig C α) Q) =
    stepConfig (stepConfig C βfull) (schedFailFree (stepConfig C βfull)) := by
  dsimp only
  set α := schedFailFree C
  set βfull := mkOneCrash C a (activeSet C)
  set Q := activeSet C \ {a}
  have hActα : activeSet (stepConfig C α) = activeSet C := activeSet_stepConfig_failFree C
  have hActβ : activeSet (stepConfig C βfull) = Q := by
    rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hNotUniv]
  have hQsub : Q ⊆ activeSet (stepConfig C α) := by rw [hActα]; exact Finset.sdiff_subset
  have hAgree : ∀ q ∈ Q, stepConfig C α q = stepConfig C βfull q :=
    stepConfig_failFree_fullCrash_agree C ha
  funext i
  by_cases hiQ : i ∈ Q
  · have h1 : (stepConfig C α i).isSome := mem_activeSet_iff.mp (hQsub hiQ)
    have h2 : (stepConfig C βfull i).isSome := mem_activeSet_iff.mp (hActβ ▸ hiQ)
    apply stepConfig_eq_of_indist (hAgree i hiQ)
    · simp only [schedAlpha, schedFailFree, h1, h2, hiQ, hActβ, ↓reduceIte]
    · intro j hji
      by_cases hjQ : j ∈ Q
      · have hj2 : (stepConfig C βfull j).isSome := mem_activeSet_iff.mp (hActβ ▸ hjQ)
        simp only [schedAlpha, schedFailFree, hj2, hjQ, hActβ, ↓reduceIte, hAgree j hjQ]
      · have hjNot2 : ¬ (stepConfig C βfull j).isSome := fun h =>
          hjQ (hActβ ▸ mem_activeSet_iff.mpr h)
        have hNo1 : i ∉ schedAlpha (stepConfig C α) Q j := fun h =>
          hji (Finset.mem_singleton.mp (schedAlpha_qOnly (stepConfig C α) Q j hjQ h)).symm
        have hNo2 : stepConfig C βfull j = none := by
          cases h : stepConfig C βfull j <;> simp_all
        simp [hNo1, hNo2]
  · have hN : ∀ {C' : SyncConfig n Val}, i ∉ activeSet C' → C' i = none := fun {C'} h => by
      cases hc : C' i with | none => rfl | some _ => exact absurd (mem_activeSet_iff.mpr (by simp [hc])) h
    exact (hN (by rw [activeSet_stepConfig_alpha hn (stepConfig C α) hQsub]; exact hiQ)).trans
      (hN (by rw [activeSet_stepConfig_failFree, hActβ]; exact hiQ)).symm

/-! ## Section 2: Positive `k = 1` Binary Consensus Prover (Section 4) -/

/-- **Two-Round Divergence Without Round-`(r + 1)` Crash (`Section 4`):** If `p_ℓ` is not crashed
in round `r + 1`, a failure-free round `r + 1` leaks `p_ℓ`'s distinguishing round-`r` view to every
other active process `q ∉ {a, ℓ}`, breaking coupling in two rounds. -/
theorem twoRound_nonCrashing_divergence {n : ℕ} (hn : 4 ≤ n) (x : InitCfg n (Fin 2))
    {a ℓ q : Fin n} (haℓ : a ≠ ℓ) (haq : a ≠ q) (hℓq : ℓ ≠ q) :
    ∃ z : Fin n, z ≠ a ∧ z ≠ ℓ ∧ z ≠ q ∧
      let C := initSyncCfg x
      let T := (Finset.univ.erase ℓ).erase z
      let β := mkOneCrash C a T
      let β' := mkOneCrash C a (insert ℓ T)
      stepConfig C β q = stepConfig C β' q ∧
      stepConfig (stepConfig C β) (schedFailFree (stepConfig C β)) q ≠
      stepConfig (stepConfig C β') (schedFailFree (stepConfig C β')) q := by
  have hSub : ({a, ℓ, q} : Finset (Fin n)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
  have hNe : (Finset.univ \ {a, ℓ, q} : Finset (Fin n)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hEmpty
    have hc := congrArg Finset.card (Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp hEmpty) (Finset.subset_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  obtain ⟨z, hz⟩ := hNe
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hz
  refine ⟨z, hz.1, hz.2.1, hz.2.2, ?_⟩
  let C := initSyncCfg x; let T := (Finset.univ.erase ℓ).erase z
  let β := mkOneCrash C a T; let β' := mkOneCrash C a (insert ℓ T)
  change stepConfig C β q = stepConfig C β' q ∧
    stepConfig (stepConfig C β) (schedFailFree (stepConfig C β)) q ≠
    stepConfig (stepConfig C β') (schedFailFree (stepConfig C β')) q
  have hSurv : β q = Finset.univ ↔ β' q = Finset.univ := by simp [β, β', mkOneCrash, haq.symm]
  refine ⟨stepConfig_eq_of_indist rfl hSurv fun j _ => ?_, ?_⟩
  · by_cases hja : j = a
    · subst hja
      have hqT : q ∈ T := by simp [T, Finset.mem_erase, hℓq.symm, Ne.symm hz.2.2]
      have hb1 : q ∈ β j := by simp [β, mkOneCrash, C, hqT]
      have hb2 : q ∈ β' j := by simp [β', mkOneCrash, C, hqT]
      simp [hb1, hb2]
    · simp [β, β', mkOneCrash, hja]
  · have hβℓ : stepConfig C β ℓ = some (.step (.init (x ℓ)) (buildRecv C β ℓ)) := by
      simp [stepConfig, C, initSyncCfg, β, mkOneCrash, haℓ.symm]
    have hβ'ℓ : stepConfig C β' ℓ = some (.step (.init (x ℓ)) (buildRecv C β' ℓ)) := by
      simp [stepConfig, C, initSyncCfg, β', mkOneCrash, haℓ.symm]
    have hDiffℓ : stepConfig C β ℓ ≠ stepConfig C β' ℓ := by
      intro hEq; rw [hβℓ, hβ'ℓ, Option.some.injEq, FullView.step.injEq] at hEq
      have hGet := congrArg (fun r => getRecv r a) hEq.2
      rw [getRecv_buildRecv, getRecv_buildRecv] at hGet
      have h1 : ¬ (ℓ ∈ β a) := by simp [β, mkOneCrash, T, Finset.mem_erase]
      have h2 : ℓ ∈ β' a := by simp [β', mkOneCrash]
      simp [haℓ, h1, h2, C, initSyncCfg] at hGet
    intro hRound2
    have hAct1 : q ∈ activeSet (stepConfig C β) := by
      simp [activeSet, stepConfig, C, initSyncCfg, β, mkOneCrash, haq.symm]
    have hAct2 : q ∈ activeSet (stepConfig C β') := by
      simp [activeSet, stepConfig, C, initSyncCfg, β', mkOneCrash, haq.symm]
    have hℓAct1 : ℓ ∈ activeSet (stepConfig C β) := by simp [activeSet, hβℓ]
    have hℓAct2 : ℓ ∈ activeSet (stepConfig C β') := by simp [activeSet, hβ'ℓ]
    have hS1 : stepConfig (stepConfig C β) (schedFailFree (stepConfig C β)) q =
        some (.step (.step (.init (x q)) (buildRecv C β q))
          (buildRecv (stepConfig C β) (schedFailFree (stepConfig C β)) q)) := by
      simp [stepConfig, C, initSyncCfg, β, mkOneCrash, haq.symm, schedFailFree, schedAlpha, hAct1]
    have hS2 : stepConfig (stepConfig C β') (schedFailFree (stepConfig C β')) q =
        some (.step (.step (.init (x q)) (buildRecv C β' q))
          (buildRecv (stepConfig C β') (schedFailFree (stepConfig C β')) q)) := by
      simp [stepConfig, C, initSyncCfg, β', mkOneCrash, haq.symm, schedFailFree, schedAlpha, hAct2]
    rw [hS1, hS2, Option.some.injEq, FullView.step.injEq] at hRound2
    have hGet := congrArg (fun r => getRecv r ℓ) hRound2.2
    rw [getRecv_buildRecv, getRecv_buildRecv] at hGet
    have hSend1 : q ∈ schedFailFree (stepConfig C β) ℓ := by
      simp [schedFailFree, schedAlpha, hℓAct1, mem_activeSet_iff.mp hℓAct1]
    have hSend2 : q ∈ schedFailFree (stepConfig C β') ℓ := by
      simp [schedFailFree, schedAlpha, hℓAct2, mem_activeSet_iff.mp hℓAct2]
    simp only [hℓq, ne_eq, not_false_eq_true, hSend1, hSend2, and_self, ↓reduceIte] at hGet
    exact hDiffℓ hGet

/-- Canonical initial configurations `D_j` (`0 ≤ j ≤ n`) with first `j` processes having input `0`
and remaining processes having input `1`. -/
def initD (n j : ℕ) : InitCfg n (Fin 2) :=
  fun i => if i.val < j then 0 else 1

/-- Immediate abort suffix of length `rem + 1` using failure-free schedules. -/
def abortMid {n : ℕ} : (rem : ℕ) → (C : SyncConfig n (Fin 2)) → MidProver n (Fin 2) rem C
  | 0, C => .phaseTDone (schedFailFree C)
  | rem' + 1, C => .phaseRDone (schedFailFree C) (abortMid rem' (stepConfig C (schedFailFree C)))

/-- `abortMid rem C` is always valid for `f = 1`. -/
theorem abortMid_valid {n : ℕ} (rem : ℕ) (C : SyncConfig n (Fin 2)) :
    (abortMid rem C).Valid 1 := by
  induction rem generalizing C with
  | zero =>
    exact ⟨schedFailFree_applicable C, by rw [schedFailFree_crashesIn, Finset.card_empty]; omega⟩
  | succ rem' ih =>
    exact ⟨schedFailFree_applicable C, by rw [schedFailFree_crashesIn, Finset.card_empty]; omega,
      ih _⟩

/-- Commit to a concrete schedule `sched` in `MidProver` without issuing further queries. -/
def commitMid {n : ℕ} : (rem : ℕ) → (C : SyncConfig n (Fin 2)) →
    List (OneRoundSched n) → MidProver n (Fin 2) rem C
  | 0, _, σ :: _ => .phaseTDone σ
  | 0, C, [] => .phaseTDone (schedFailFree C)
  | rem' + 1, _, σ :: rest => .phaseRDone σ (commitMid rem' (stepConfig _ σ) rest)
  | rem' + 1, C, [] => abortMid (rem' + 1) C

/-- `commitMid rem C sched` is valid whenever `sched.length = rem + 1` and `ValidSched C 1 sched`. -/
theorem commitMid_valid {n : ℕ} (rem : ℕ) (C : SyncConfig n (Fin 2))
    (sched : List (OneRoundSched n)) (hlen : sched.length = rem + 1)
    (hv : ValidSched C 1 sched) :
    (commitMid rem C sched).Valid 1 := by
  induction rem generalizing C sched with
  | zero =>
    rcases sched with _ | ⟨σ, _⟩
    · simp at hlen
    · exact ⟨hv.1, hv.2.1⟩
  | succ rem' ih =>
    rcases sched with _ | ⟨σ, rest⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact ⟨hv.1, hv.2.1, ih (stepConfig C σ) rest hlen hv.2.2⟩

/-- Execution invariants of `commitMid rem C sched`. -/
theorem commitMid_run {n t : ℕ} (R : ExtResponder n t 1 (Fin 2))
    (rem : ℕ) (C : SyncConfig n (Fin 2)) (r : ℕ) (hRem : r + rem = t) (hr : 1 ≤ r)
    (sched : List (OneRoundSched n)) (hlen : sched.length = rem + 1) :
    ((commitMid rem C sched).run R r hRem hr).sched = sched ∧
    ((commitMid rem C sched).run R r hRem hr).finalCfg = runSched C sched ∧
    ((commitMid rem C sched).run R r hRem hr).phaseRLog = [] ∧
    ((commitMid rem C sched).run R r hRem hr).phaseTLog = [] := by
  induction rem generalizing C r sched with
  | zero =>
    rcases sched with _ | ⟨σ, rest⟩
    · simp at hlen
    · simp only [List.length_cons] at hlen
      have hRestNil : rest = [] := List.length_eq_zero_iff.mp (by omega)
      subst hRestNil
      simp [commitMid, MidProver.run, runSched]
  | succ rem' ih =>
    rcases sched with _ | ⟨σ, rest⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hSub := ih (stepConfig C σ) (r + 1) (by omega) (by omega) rest hlen
      simp [commitMid, MidProver.run, hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2, runSched]

/-- Two-step coupled suffix `β :: schedAlpha ... Q :: replicate rem' ...` of length `rem' + 2`. -/
def coupledSuffix {n : ℕ} (C : SyncConfig n (Fin 2)) (β : OneRoundSched n)
    (Q : Finset (Fin n)) (rem' : ℕ) : List (OneRoundSched n) :=
  β :: extendFailFree (stepConfig C β) (schedAlpha (stepConfig C β) Q) (rem' + 1)

/-- Length of `coupledSuffix C β Q rem'` is `rem' + 2`. -/
theorem coupledSuffix_length {n : ℕ} (C : SyncConfig n (Fin 2)) (β : OneRoundSched n)
    (Q : Finset (Fin n)) (rem' : ℕ) :
    (coupledSuffix C β Q rem').length = rem' + 2 := by
  simp [coupledSuffix, extendFailFree_length]

/-- Validity of `coupledSuffix C β Q rem'` when `2 ≤ n`, `β` has `≤ 1` crash, and
`activeSet (stepConfig C β) \ Q` has size `≤ 1`. -/
theorem coupledSuffix_valid {n : ℕ} (hn : 2 ≤ n) (C : SyncConfig n (Fin 2)) (β : OneRoundSched n)
    (Q : Finset (Fin n)) (rem' : ℕ)
    (hβ : β.Applicable C ∧ (β.crashesIn C).card ≤ 1)
    (hQcrash : (activeSet (stepConfig C β) \ Q).card ≤ 1) :
    ValidSched C 1 (coupledSuffix C β Q rem') := by
  refine ⟨hβ.1, hβ.2, extendFailFree_valid (schedAlpha_applicable _ _) ?_⟩
  have hEq : (schedAlpha (stepConfig C β) Q).crashesIn (stepConfig C β) =
      activeSet (stepConfig C β) \ Q := by
    ext i
    simp only [OneRoundSched.crashesIn, activeSet, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hi : (stepConfig C β i).isSome
    · by_cases hiQ : i ∈ Q
      · simp [schedAlpha, hi, hiQ]
      · have hNe : ({i} : Finset (Fin n)) ≠ Finset.univ := fun hEq => by
          have hc := congrArg Finset.card hEq
          rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega
        simp [schedAlpha, hi, hiQ, hNe]
    · simp [hi]
  rw [hEq]; exact hQcrash

/-- Binary consensus winner condition parameterized by accumulated transcript hypotheses `H`. -/
def MidWins {n t : ℕ} (H : FullInfoAlgo n t (Fin 2) → Prop) (_ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) (r : ℕ) {rem : ℕ} {C : SyncConfig n (Fin 2)}
    (hRem : r + rem = t) (hr : 1 ≤ r) (mid : MidProver n (Fin 2) rem C) : Prop :=
  C = runSched (initSyncCfg x) pref →
  ValidSched (initSyncCfg x) 1 pref →
  ∀ Alg : FullInfoAlgo n t (Fin 2),
    H Alg →
    (∀ entry ∈ (mid.run R r hRem hr).phaseRLog,
      ConsistentR Alg entry.1 entry.2.1 entry.2.2.1 entry.2.2.2) →
    (∀ entry ∈ (mid.run R r hRem hr).phaseTLog,
      ConsistentT Alg entry.1 entry.2.1 entry.2.2) →
    KSetTaskSpec 1 Alg x (mid.run R r hRem hr).finalCfg → False

/-- `commitMid` wins whenever `H Alg` and `KSetTaskSpec 1 Alg x (runSched C sched)` are
contradictory. -/
theorem commitMid_wins {n t : ℕ} {H : FullInfoAlgo n t (Fin 2) → Prop} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) (r : ℕ) {rem : ℕ} {C : SyncConfig n (Fin 2)}
    (hRem : r + rem = t) (hr : 1 ≤ r) (sched : List (OneRoundSched n))
    (hlen : sched.length = rem + 1)
    (hContra : ∀ Alg : FullInfoAlgo n t (Fin 2),
      H Alg → KSetTaskSpec 1 Alg x (runSched C sched) → False) :
    MidWins H ht R x pref r hRem hr (commitMid rem C sched) := by
  intro _ _ Alg hH _ _ hSpec
  have hRun := commitMid_run R rem C r hRem hr sched hlen
  rw [hRun.2.1] at hSpec
  exact hContra Alg hH hSpec

/-- Helper querying `(C, σ, 1, 0)` and `(C, σ, 1, 1)` in Phase `r` (`rem = rem' + 1`), routing
invalid answers to `abortMid`, `(none, none)` to fail-free violation, `(some, some)` to `onBiv`,
and unique `(m, w)` answers to `onUnique`. -/
def probeR {n : ℕ} {rem' : ℕ} {C : SyncConfig n (Fin 2)}
    (σ : OneRoundSched n)
    (onBiv : (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C)
    (onUnique : (m : Fin 2) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C) :
    MidProver n (Fin 2) (rem' + 1) C :=
  .phaseRAsk ⟨σ, 1, 0⟩ fun a0 =>
  .phaseRAsk ⟨σ, 1, 1⟩ fun a1 =>
    match a0, a1 with
    | some (τ0, p0), some (τ1, p1) =>
      if _ : PhaseRStruct (rem' + 1) C σ 1 τ0 p0 ∧ PhaseRStruct (rem' + 1) C σ 1 τ1 p1 then
        onBiv (τ0, p0) (τ1, p1)
      else abortMid (rem' + 1) C
    | some (τ0, p0), none =>
      if _ : PhaseRStruct (rem' + 1) C σ 1 τ0 p0 then onUnique 0 (τ0, p0)
      else abortMid (rem' + 1) C
    | none, some (τ1, p1) =>
      if _ : PhaseRStruct (rem' + 1) C σ 1 τ1 p1 then onUnique 1 (τ1, p1)
      else abortMid (rem' + 1) C
    | none, none =>
      if _ : (activeSet (stepConfig C σ)).Nonempty then
        commitMid (rem' + 1) C (extendFailFree C σ (rem' + 2))
      else abortMid (rem' + 1) C

/-- Validity of `probeR`. -/
theorem probeR_valid {n : ℕ} {rem' : ℕ} {C : SyncConfig n (Fin 2)}
    {σ : OneRoundSched n}
    (hσ : σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1)
    {onBiv : (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C}
    {onUnique : (m : Fin 2) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C}
    (hBiv : ∀ w0 w1, PhaseRStruct (rem' + 1) C σ 1 w0.1 w0.2 →
      PhaseRStruct (rem' + 1) C σ 1 w1.1 w1.2 → (onBiv w0 w1).Valid 1)
    (hUniq : ∀ m w, PhaseRStruct (rem' + 1) C σ 1 w.1 w.2 → (onUnique m w).Valid 1) :
    (probeR σ onBiv onUnique).Valid 1 := by
  refine ⟨⟨hσ.1, hσ.2, le_rfl⟩, fun a0 => ⟨⟨hσ.1, hσ.2, le_rfl⟩, fun a1 => ?_⟩⟩
  cases a0 with
  | none =>
    cases a1 with
    | none =>
      dsimp only [probeR]
      split_ifs with hNe
      · exact commitMid_valid (rem' + 1) C _ (extendFailFree_length C σ (rem' + 2))
          (extendFailFree_valid hσ.1 hσ.2)
      · exact abortMid_valid (rem' + 1) C
    | some w1 =>
      rcases w1 with ⟨τ1, p1⟩
      dsimp only [probeR]
      split_ifs with hOk
      · exact hUniq 1 (τ1, p1) hOk
      · exact abortMid_valid (rem' + 1) C
  | some w0 =>
    rcases w0 with ⟨τ0, p0⟩
    cases a1 with
    | none =>
      dsimp only [probeR]
      split_ifs with hOk
      · exact hUniq 0 (τ0, p0) hOk
      · exact abortMid_valid (rem' + 1) C
    | some w1 =>
      rcases w1 with ⟨τ1, p1⟩
      dsimp only [probeR]
      split_ifs with hOk
      · exact hBiv (τ0, p0) (τ1, p1) hOk.1 hOk.2
      · exact abortMid_valid (rem' + 1) C

/-- Winning preservation for `probeR`, strengthening `H` with the witnessed responses. -/
theorem probeR_wins {n t : ℕ} {H : FullInfoAlgo n t (Fin 2) → Prop} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) (r : ℕ) {rem' : ℕ} {C : SyncConfig n (Fin 2)}
    (hRem : r + (rem' + 1) = t) (hr : 1 ≤ r)
    (σ : OneRoundSched n) (_hσ : σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1)
    (hAct : (activeSet (stepConfig C σ)).Nonempty)
    {onBiv : (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C}
    {onUnique : (m : Fin 2) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C}
    (hBiv : ∀ w0 w1, PhaseRStruct (rem' + 1) C σ 1 w0.1 w0.2 →
      PhaseRStruct (rem' + 1) C σ 1 w1.1 w1.2 →
      MidWins (fun Alg => H Alg ∧
        PhaseRWitness Alg r C ⟨σ, 1, 0⟩ w0.1 w0.2 ∧
        PhaseRWitness Alg r C ⟨σ, 1, 1⟩ w1.1 w1.2) ht R x pref r hRem hr (onBiv w0 w1))
    (hUniq : ∀ (m : Fin 2) w, PhaseRStruct (rem' + 1) C σ 1 w.1 w.2 →
      MidWins (fun Alg => H Alg ∧
        PhaseRWitness Alg r C ⟨σ, 1, m⟩ w.1 w.2 ∧
        ¬ ∃ τ p, PhaseRWitness Alg r C ⟨σ, 1, 1 - m⟩ τ p) ht R x pref r hRem hr (onUnique m w)) :
    MidWins H ht R x pref r hRem hr (probeR σ onBiv onUnique) := by
  intro hCeq hPrefVal Alg hH hRlog hTlog hSpec
  let q0 : PhaseRQuery n (Fin 2) := ⟨σ, 1, 0⟩
  let q1 : PhaseRQuery n (Fin 2) := ⟨σ, 1, 1⟩
  let hrt : r ≤ t - 1 := by omega
  let a0 := R.respR r hr hrt C q0
  let a1 := R.respR r hr hrt C q1
  have hMem0 : (r, C, q0, a0) ∈ (probeR σ onBiv onUnique |>.run R r hRem hr).phaseRLog := by
    simp [probeR, MidProver.run, q0, a0]
  have hMem1 : (r, C, q1, a1) ∈ (probeR σ onBiv onUnique |>.run R r hRem hr).phaseRLog := by
    simp [probeR, MidProver.run, q1, a1]
  have hCons0 : ConsistentR Alg r C q0 a0 := hRlog _ hMem0
  have hCons1 : ConsistentR Alg r C q1 a1 := hRlog _ hMem1
  have hSt : ∀ {m : Fin 2} {w : List (OneRoundSched n) × Fin n},
      PhaseRWitness Alg r C ⟨σ, 1, m⟩ w.1 w.2 → PhaseRStruct (rem' + 1) C σ 1 w.1 w.2 := fun hw =>
    ⟨by rw [hw.1]; omega, hw.2.1, Option.isSome_iff_exists.mpr ⟨hw.2.2.choose, hw.2.2.choose_spec.1⟩⟩
  cases ha0 : a0 with
  | none =>
    rw [ha0] at hCons0
    cases ha1 : a1 with
    | none =>
      rw [ha1] at hCons1; obtain ⟨q, hq⟩ := hAct
      have hRep := runSched_replicate_failFree_valid (stepConfig C σ) 1 (rem' + 1)
      obtain ⟨vq, hvq⟩ := Option.isSome_iff_exists.mp (mem_activeSet_iff.mp (hRep.2 ▸ hq))
      have hLenRep : (List.replicate (rem' + 1) (schedFailFree (stepConfig C σ))).length = t - r := by simp; omega
      rcases hDec : Alg.decide q vq with ⟨mOut, hmOut⟩
      have hmCases : mOut = 0 ∨ mOut = 1 := by omega
      rcases hmCases with rfl | rfl
      · exact hCons0 ⟨_, q, hLenRep, hRep.1, vq, hvq, by simp [hDec, q0]⟩
      · exact hCons1 ⟨_, q, hLenRep, hRep.1, vq, hvq, by simp [hDec, q1]⟩
    | some w1 =>
      rcases w1 with ⟨τ1, p1⟩; rw [ha1] at hCons1
      by_cases hOk : PhaseRStruct (rem' + 1) C σ 1 τ1 p1
      · have hRunEq : (probeR σ onBiv onUnique).run R r hRem hr =
            let sub := (onUnique 1 (τ1, p1)).run R r hRem hr
            { sub with phaseRLog := (r, C, q0, a0) :: (r, C, q1, a1) :: sub.phaseRLog } := by
          simp [probeR, MidProver.run, q0, q1, a0, a1, ha0, ha1, hOk]
        exact hUniq 1 (τ1, p1) hOk hCeq hPrefVal Alg ⟨hH, hCons1, hCons0⟩
          (fun e he => hRlog e (by simp only [hRunEq]; right; right; exact he))
          (fun e he => hTlog e (by simp only [hRunEq]; exact he)) (by simpa [hRunEq] using hSpec)
      · exact hOk (hSt (m := 1) (w := (τ1, p1)) hCons1)
  | some w0 =>
    rcases w0 with ⟨τ0, p0⟩; rw [ha0] at hCons0
    cases ha1 : a1 with
    | none =>
      rw [ha1] at hCons1
      by_cases hOk : PhaseRStruct (rem' + 1) C σ 1 τ0 p0
      · have hRunEq : (probeR σ onBiv onUnique).run R r hRem hr =
            let sub := (onUnique 0 (τ0, p0)).run R r hRem hr
            { sub with phaseRLog := (r, C, q0, a0) :: (r, C, q1, a1) :: sub.phaseRLog } := by
          simp [probeR, MidProver.run, q0, q1, a0, a1, ha0, ha1, hOk]
        exact hUniq 0 (τ0, p0) hOk hCeq hPrefVal Alg ⟨hH, hCons0, hCons1⟩
          (fun e he => hRlog e (by simp only [hRunEq]; right; right; exact he))
          (fun e he => hTlog e (by simp only [hRunEq]; exact he)) (by simpa [hRunEq] using hSpec)
      · exact hOk (hSt (m := 0) (w := (τ0, p0)) hCons0)
    | some w1 =>
      rcases w1 with ⟨τ1, p1⟩; rw [ha1] at hCons1
      by_cases hOk : PhaseRStruct (rem' + 1) C σ 1 τ0 p0 ∧ PhaseRStruct (rem' + 1) C σ 1 τ1 p1
      · have hRunEq : (probeR σ onBiv onUnique).run R r hRem hr =
            let sub := (onBiv (τ0, p0) (τ1, p1)).run R r hRem hr
            { sub with phaseRLog := (r, C, q0, a0) :: (r, C, q1, a1) :: sub.phaseRLog } := by
          simp [probeR, MidProver.run, q0, q1, a0, a1, ha0, ha1, hOk]
        exact hBiv (τ0, p0) (τ1, p1) hOk.1 hOk.2 hCeq hPrefVal Alg ⟨hH, hCons0, hCons1⟩
          (fun e he => hRlog e (by simp only [hRunEq]; right; right; exact he))
          (fun e he => hTlog e (by simp only [hRunEq]; exact he)) (by simpa [hRunEq] using hSpec)
      · exact hOk ⟨hSt (m := 0) (w := (τ0, p0)) hCons0, hSt (m := 1) (w := (τ1, p1)) hCons1⟩

/-- Pure endpoint computation for `walkChainR` and `walkChainT`. -/
def walkEndFinset {n : ℕ} (C : SyncConfig n (Fin 2)) (a : Fin n) (addMode : Bool) :
    Finset (Fin n) → List (Fin n) → Finset (Fin n)
  | T, [] => T
  | T, x :: xs =>
    if _ : (if addMode then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
            else x ∈ T ∧ x ≠ a) then
      walkEndFinset C a addMode (if addMode then insert x T else T.erase x) xs
    else walkEndFinset C a addMode T xs

/-- Down-walk (`addMode = false`) over `List.finRange n` reaches `{a}`. -/
theorem walkEndFinset_erase_eq_singleton {n : ℕ} (C : SyncConfig n (Fin 2)) (a : Fin n) :
    ∀ (l : List (Fin n)) (T : Finset (Fin n)), a ∈ T →
    ∀ y : Fin n, y ∈ walkEndFinset C a false T l ↔ y ∈ T ∧ (y ∈ l → y = a) := by
  intro l
  induction l with
  | nil => intro T _ y; simp [walkEndFinset]
  | cons x xs ih =>
    intro T haT y
    dsimp only [walkEndFinset]
    by_cases hx : x ∈ T ∧ x ≠ a
    · have hCond : (if false = true then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
          else x ∈ T ∧ x ≠ a) := by simpa using hx
      rw [dite_eq_left_of_eq_true (eq_true hCond)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have haT' : a ∈ T.erase x := Finset.mem_erase.mpr ⟨hx.2.symm, haT⟩
      rw [ih (T.erase x) haT' y, Finset.mem_erase, List.mem_cons]
      constructor
      · rintro ⟨⟨hne, hyT⟩, hxs⟩
        refine ⟨hyT, fun hmem => ?_⟩
        rcases hmem with rfl | hyxs
        · exact absurd rfl hne
        · exact hxs hyxs
      · rintro ⟨hyT, hmem⟩
        refine ⟨⟨fun heq => hx.2 (heq ▸ hmem (Or.inl heq)), hyT⟩, fun hyxs => hmem (Or.inr hyxs)⟩
    · have hCond : ¬ (if false = true then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
          else x ∈ T ∧ x ≠ a) := by simpa using hx
      rw [dite_eq_right_of_eq_false (eq_false hCond)]
      rw [ih T haT y, List.mem_cons]
      constructor
      · rintro ⟨hyT, hxs⟩
        refine ⟨hyT, fun hmem => ?_⟩
        rcases hmem with rfl | hyxs
        · by_contra hya; exact hx ⟨hyT, hya⟩
        · exact hxs hyxs
      · rintro ⟨hyT, hmem⟩
        exact ⟨hyT, fun hyxs => hmem (Or.inr hyxs)⟩

/-- Down-walk over `List.finRange n` collapses any `T` containing `a` to `{a}`. -/
theorem walkEndFinset_erase_finRange {n : ℕ} (C : SyncConfig n (Fin 2))
    {a : Fin n} {T : Finset (Fin n)} (haT : a ∈ T) :
    walkEndFinset C a false T (List.finRange n) = {a} := by
  ext y
  rw [walkEndFinset_erase_eq_singleton C a (List.finRange n) T haT y, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h (List.mem_finRange y), fun hy => by subst hy; exact ⟨haT, fun _ => rfl⟩⟩

/-- Up-walk (`addMode = true`) over a list `l` contained in `S ⊆ activeSet C` (`S ≠ Finset.univ`)
reaches `T ∪ l.toFinset`. -/
theorem walkEndFinset_insert_eq {n : ℕ} (C : SyncConfig n (Fin 2)) (a : Fin n)
    {S : Finset (Fin n)} (hSsub : S ⊆ activeSet C) (hSne : S ≠ Finset.univ) :
    ∀ (l : List (Fin n)) (T : Finset (Fin n)), T ⊆ S → (∀ x ∈ l, x ∈ S) →
    ∀ y : Fin n, y ∈ walkEndFinset C a true T l ↔ y ∈ T ∨ y ∈ l := by
  intro l
  induction l with
  | nil => intro T _ _ y; simp [walkEndFinset]
  | cons x xs ih =>
    intro T hTS hlS y
    have hxS : x ∈ S := hlS x (by simp)
    have hxsS : ∀ z ∈ xs, z ∈ S := fun z hz => hlS z (by simp [hz])
    have hInsNe : insert x T ≠ Finset.univ := fun hEq => hSne (Finset.eq_univ_iff_forall.mpr
      fun w => (Finset.insert_subset_iff.mpr ⟨hxS, hTS⟩) (hEq ▸ Finset.mem_univ w))
    dsimp only [walkEndFinset]
    by_cases hxT : x ∈ T
    · have hCond : ¬ (if true = true then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
          else x ∈ T ∧ x ≠ a) := fun h => by simp at h; exact h.2.1 hxT
      rw [dite_eq_right_of_eq_false (eq_false hCond)]
      rw [ih T hTS hxsS y, List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2)),
        fun h => h.elim Or.inl (fun h2 => h2.elim (fun hyx => Or.inl (hyx ▸ hxT)) Or.inr)⟩
    · have hCond : (if true = true then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
          else x ∈ T ∧ x ≠ a) := by simp [hSsub hxS, hxT, hInsNe]
      rw [dite_eq_left_of_eq_true (eq_true hCond)]
      simp only [↓reduceIte]
      rw [ih (insert x T) (Finset.insert_subset_iff.mpr ⟨hxS, hTS⟩) hxsS y,
        Finset.mem_insert, List.mem_cons]
      tauto

/-- Up-walk over `(List.finRange n).filter (· ∈ S)` reaches `S` when `T ⊆ S ⊆ activeSet C` and
`S ≠ Finset.univ`. -/
theorem walkEndFinset_insert_filter {n : ℕ} (C : SyncConfig n (Fin 2)) (a : Fin n)
    {S T : Finset (Fin n)} (hSsub : S ⊆ activeSet C) (hSne : S ≠ Finset.univ)
    (hTS : T ⊆ S) :
    walkEndFinset C a true T ((List.finRange n).filter fun x => decide (x ∈ S)) = S := by
  ext y
  rw [walkEndFinset_insert_eq C a hSsub hSne _ T hTS (fun x hx => by
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
    exact hx) y]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h => h.elim (fun hy => hTS hy) id, Or.inr⟩

/-- Computable lookup for a process crashing in `γ` under configuration `C`. -/
def findCrashedProc {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) (γ : OneRoundSched n) : Option (Fin n) :=
  (List.finRange n).find? fun i => (C i).isSome && decide (γ i ≠ Finset.univ)

/-- When `(γ.crashesIn C).card = 1`, `findCrashedProc C γ` returns the unique crashed process. -/
theorem findCrashedProc_card_one {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {γ : OneRoundSched n} (hCard : (γ.crashesIn C).card = 1) :
    ∃ a, findCrashedProc C γ = some a ∧ γ.crashesIn C = {a} ∧ a ∈ activeSet C := by
  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hCard
  have haMem : a ∈ γ.crashesIn C := haEq ▸ Finset.mem_singleton_self a
  have haProps : (C a).isSome ∧ γ a ≠ Finset.univ := by
    simpa [OneRoundSched.crashesIn] using haMem
  have hSome : (findCrashedProc C γ).isSome := by
    rw [findCrashedProc, List.find?_isSome]
    exact ⟨a, List.mem_finRange a, by simp [haProps.1, haProps.2]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hSome
  have hxPred := List.find?_some hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hxPred
  have hxMem : x ∈ γ.crashesIn C := by simp [OneRoundSched.crashesIn, hxPred.1, hxPred.2]
  rw [haEq, Finset.mem_singleton] at hxMem
  subst hxMem
  exact ⟨x, hx, haEq, mem_activeSet_iff.mpr hxPred.1⟩

/-- Walk a chain of `mkOneCrash C a T` schedules in Phase `r` (`rem = rem' + 1`), routing to
`onBiv`, `onFlip`, or `onDone`. -/
def walkChainR {n : ℕ} {rem' : ℕ} {C : SyncConfig n (Fin 2)}
    (a : Fin n) (addMode : Bool) (m0 : Fin 2)
    (onBiv : (T : Finset (Fin n)) → a ∈ T → T ⊆ activeSet C → T ≠ Finset.univ →
      (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C)
    (onFlip : (Tbef Tcur : Finset (Fin n)) → (ℓ : Fin n) →
      a ∈ Tbef → Tbef ⊆ activeSet C → Tbef ≠ Finset.univ →
      ℓ ∈ activeSet C → ℓ ≠ a →
      Tcur = (if addMode then insert ℓ Tbef else Tbef.erase ℓ) →
      Tcur ≠ Finset.univ → MidProver n (Fin 2) (rem' + 1) C)
    (onDone : (Tend : Finset (Fin n)) → a ∈ Tend → Tend ⊆ activeSet C → Tend ≠ Finset.univ →
      (List (OneRoundSched n) × Fin n) → MidProver n (Fin 2) (rem' + 1) C) :
    (T : Finset (Fin n)) → a ∈ T → T ⊆ activeSet C → T ≠ Finset.univ →
    (List (OneRoundSched n) × Fin n) → List (Fin n) →
    MidProver n (Fin 2) (rem' + 1) C
  | T, haT, hTsub, hTne, wCur, [] => onDone T haT hTsub hTne wCur
  | T, haT, hTsub, hTne, wCur, x :: xs =>
    if hx : (if addMode then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
              else x ∈ T ∧ x ≠ a) then
      let T' := if addMode then insert x T else T.erase x
      have hxAct : x ∈ activeSet C := by
        cases addMode <;> simp at hx
        · exact hTsub hx.1
        · exact hx.1
      have hxNe : x ≠ a := by
        cases addMode <;> simp at hx
        · exact hx.2
        · rintro rfl; exact hx.2.1 haT
      have haT' : a ∈ T' := by
        cases addMode <;> simp [T']
        · exact ⟨hxNe.symm, haT⟩
        · exact Or.inr haT
      have hTsub' : T' ⊆ activeSet C := by
        cases addMode <;> simp [T']
        · exact Finset.Subset.trans (Finset.erase_subset x T) hTsub
        · exact Finset.insert_subset_iff.mpr ⟨hxAct, hTsub⟩
      have hTne' : T' ≠ Finset.univ := by
        cases addMode <;> simp at hx <;> simp [T']
        · intro hU
          have hxIn : x ∈ T.erase x := hU ▸ Finset.mem_univ x
          exact Finset.notMem_erase x T hxIn
        · exact hx.2.2
      probeR (mkOneCrash C a T')
        (fun w0 w1 => onBiv T' haT' hTsub' hTne' w0 w1)
        (fun m' w' =>
          if _ : m' = m0 then
            walkChainR a addMode m0 onBiv onFlip onDone T' haT' hTsub' hTne' w' xs
          else
            onFlip T T' x haT hTsub hTne hxAct hxNe rfl hTne')
    else walkChainR a addMode m0 onBiv onFlip onDone T haT hTsub hTne wCur xs

/-- Validity of `walkChainR`. -/
theorem walkChainR_valid {n : ℕ} {rem' : ℕ} {C : SyncConfig n (Fin 2)}
    (a : Fin n) (ha : a ∈ activeSet C) (addMode : Bool) (m0 : Fin 2)
    {onBiv : (T : Finset (Fin n)) → a ∈ T → T ⊆ activeSet C → T ≠ Finset.univ →
      (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C}
    {onFlip : (Tbef Tcur : Finset (Fin n)) → (ℓ : Fin n) →
      a ∈ Tbef → Tbef ⊆ activeSet C → Tbef ≠ Finset.univ →
      ℓ ∈ activeSet C → ℓ ≠ a →
      Tcur = (if addMode then insert ℓ Tbef else Tbef.erase ℓ) →
      Tcur ≠ Finset.univ → MidProver n (Fin 2) (rem' + 1) C}
    {onDone : (Tend : Finset (Fin n)) → a ∈ Tend → Tend ⊆ activeSet C → Tend ≠ Finset.univ →
      (List (OneRoundSched n) × Fin n) → MidProver n (Fin 2) (rem' + 1) C}
    (hBiv : ∀ T haT hTsub hTne w0 w1,
      PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w0.1 w0.2 →
      PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w1.1 w1.2 →
      (onBiv T haT hTsub hTne w0 w1).Valid 1)
    (hFlip : ∀ Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe,
      (onFlip Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe).Valid 1)
    (hDone : ∀ Tend haT hTsub hTne w, (onDone Tend haT hTsub hTne w).Valid 1) :
    ∀ (steps : List (Fin n)) (T : Finset (Fin n)) (haT : a ∈ T) (hTsub : T ⊆ activeSet C)
      (hTne : T ≠ Finset.univ) (wCur : List (OneRoundSched n) × Fin n),
      (walkChainR a addMode m0 onBiv onFlip onDone T haT hTsub hTne wCur steps).Valid 1 := by
  intro steps
  induction steps with
  | nil => intro T haT hTsub hTne wCur; exact hDone T haT hTsub hTne wCur
  | cons x xs ih =>
    intro T haT hTsub hTne wCur
    dsimp only [walkChainR]
    by_cases hx : (if addMode then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
        else x ∈ T ∧ x ≠ a)
    · simp only [hx, ↓reduceDIte]
      have haT' : a ∈ if addMode = true then insert x T else T.erase x := by
        cases addMode <;> simp at hx ⊢
        · exact ⟨Ne.symm hx.2, haT⟩
        · exact Or.inr haT
      have hTne' : (if addMode = true then insert x T else T.erase x) ≠ Finset.univ := by
        cases addMode <;> simp at hx ⊢
        · intro hU
          have hxIn : x ∈ T.erase x := hU ▸ Finset.mem_univ x
          exact Finset.notMem_erase x T hxIn
        · exact hx.2.2
      apply probeR_valid
      · exact ⟨mkOneCrash_applicable ha haT', by rw [mkOneCrash_crashesIn ha hTne']; simp⟩
      · intro w0 w1 hw0 hw1; exact hBiv _ _ _ _ w0 w1 hw0 hw1
      · intro m' w' _
        by_cases hm' : m' = m0
        · simp only [hm', ↓reduceDIte]; exact ih _ _ _ _ w'
        · simp only [hm', ↓reduceDIte]; exact hFlip _ _ _ _ _ _ _ _ rfl _
    · simp only [hx, ↓reduceDIte]
      exact ih T haT hTsub hTne wCur

/-- Winning preservation for `walkChainR`. -/
theorem walkChainR_wins {n t : ℕ} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) (r : ℕ) {rem' : ℕ} {C : SyncConfig n (Fin 2)}
    (hRem : r + (rem' + 1) = t) (hr : 1 ≤ r)
    (a : Fin n) (ha : a ∈ activeSet C) (hCard : 2 ≤ (activeSet C).card)
    (addMode : Bool) (m0 : Fin 2)
    {onBiv : (T : Finset (Fin n)) → a ∈ T → T ⊆ activeSet C → T ≠ Finset.univ →
      (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) (rem' + 1) C}
    {onFlip : (Tbef Tcur : Finset (Fin n)) → (ℓ : Fin n) →
      a ∈ Tbef → Tbef ⊆ activeSet C → Tbef ≠ Finset.univ →
      ℓ ∈ activeSet C → ℓ ≠ a →
      Tcur = (if addMode then insert ℓ Tbef else Tbef.erase ℓ) →
      Tcur ≠ Finset.univ → MidProver n (Fin 2) (rem' + 1) C}
    {onDone : (Tend : Finset (Fin n)) → a ∈ Tend → Tend ⊆ activeSet C → Tend ≠ Finset.univ →
      (List (OneRoundSched n) × Fin n) → MidProver n (Fin 2) (rem' + 1) C}
    (Hbase : FullInfoAlgo n t (Fin 2) → Prop)
    (hBiv : ∀ T haT hTsub hTne w0 w1,
      PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w0.1 w0.2 →
      PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w1.1 w1.2 →
      MidWins (fun Alg => Hbase Alg ∧
        PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, 0⟩ w0.1 w0.2 ∧
        PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, 1⟩ w1.1 w1.2)
        ht R x pref r hRem hr (onBiv T haT hTsub hTne w0 w1))
    (hFlip : ∀ Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe,
      MidWins (fun Alg => Hbase Alg ∧
        (¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tbef, 1, 1 - m0⟩ τ p) ∧
        (¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tcur, 1, m0⟩ τ p))
        ht R x pref r hRem hr (onFlip Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe)) :
    ∀ (steps : List (Fin n)) (T : Finset (Fin n)) (haT : a ∈ T) (hTsub : T ⊆ activeSet C)
      (hTne : T ≠ Finset.univ) (wCur : List (OneRoundSched n) × Fin n),
      (∀ Tend haT hTsub hTne w, Tend = walkEndFinset C a addMode T steps →
        MidWins (fun Alg => Hbase Alg ∧
          PhaseRWitness Alg r C ⟨mkOneCrash C a Tend, 1, m0⟩ w.1 w.2 ∧
          (¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tend, 1, 1 - m0⟩ τ p))
          ht R x pref r hRem hr (onDone Tend haT hTsub hTne w)) →
      MidWins (fun Alg => Hbase Alg ∧
        PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, m0⟩ wCur.1 wCur.2 ∧
        (¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, 1 - m0⟩ τ p))
        ht R x pref r hRem hr (walkChainR a addMode m0 onBiv onFlip onDone T haT hTsub hTne wCur steps) := by
  intro steps
  induction steps with
  | nil =>
    intro T haT hTsub hTne wCur hDone
    exact hDone T haT hTsub hTne wCur rfl
  | cons y ys ih =>
    intro T haT hTsub hTne wCur hDone
    dsimp only [walkChainR]
    by_cases hy : (if addMode then y ∈ activeSet C ∧ y ∉ T ∧ insert y T ≠ Finset.univ
        else y ∈ T ∧ y ≠ a)
    · simp only [hy, ↓reduceDIte]
      set T' := if addMode then insert y T else T.erase y
      have hTne' : T' ≠ Finset.univ := by
        cases addMode <;> simp only [Bool.false_eq_true, ↓reduceIte, T'] at hy ⊢
        · intro hU
          have hyIn : y ∈ T.erase y := hU ▸ Finset.mem_univ y
          exact Finset.notMem_erase y T hyIn
        · exact hy.2.2
      have haT' : a ∈ T' := by
        cases addMode <;> simp only [Bool.false_eq_true, ↓reduceIte, T'] at hy ⊢
        · exact Finset.mem_erase.mpr ⟨hy.2.symm, haT⟩
        · exact Finset.mem_insert.mpr (Or.inr haT)
      have hAct' : (activeSet (stepConfig C (mkOneCrash C a T'))).Nonempty := by
        rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hTne']
        have hPos : 1 ≤ (activeSet C \ {a}).card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr ha)
          simp only [Finset.card_singleton] at this; omega
        exact Finset.card_pos.mp hPos
      apply probeR_wins (H := fun Alg => Hbase Alg ∧
        PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, m0⟩ wCur.1 wCur.2 ∧
        (¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, 1 - m0⟩ τ p)) ht R x pref r hRem hr
        (mkOneCrash C a T')
        ⟨mkOneCrash_applicable ha haT', by rw [mkOneCrash_crashesIn ha hTne']; simp⟩
        hAct'
      · intro w0 w1 hw0 hw1 hCeq hPrefVal Alg ⟨⟨hHb, _⟩, hW0, hW1⟩
        exact hBiv _ _ _ _ w0 w1 hw0 hw1 hCeq hPrefVal Alg ⟨hHb, hW0, hW1⟩
      · intro m' w' _
        by_cases hEqm : m' = m0
        · cases hEqm
          simp only [↓reduceDIte]
          intro hCeq hPrefVal Alg ⟨⟨hHb, _⟩, hw', hno'⟩
          refine ih _ _ _ _ w' (fun Tend haTe hTeSub hTeNe w hEnd => hDone Tend haTe hTeSub hTeNe w ?_)
            hCeq hPrefVal Alg ⟨hHb, hw', hno'⟩
          dsimp only [walkEndFinset]
          rw [dite_eq_left_of_eq_true (eq_true hy)]; exact hEnd
        · simp only [hEqm, ↓reduceDIte]
          have hNegEq : 1 - m' = m0 := (by decide : ∀ u v : Fin 2, u ≠ v → 1 - u = v) m' m0 hEqm
          intro hCeq hPrefVal Alg ⟨⟨hHb, _, hno⟩, _, hno'⟩
          rw [hNegEq] at hno'
          exact hFlip T T' y _ _ _ _ _ rfl _ hCeq hPrefVal Alg ⟨hHb, hno, hno'⟩
    · simp only [hy, ↓reduceDIte]
      refine ih T haT hTsub hTne wCur (fun Tend haTe hTeSub hTeNe w hEnd => hDone Tend haTe hTeSub hTeNe w ?_)
      dsimp only [walkEndFinset]
      rw [dite_eq_right_of_eq_false (eq_false hy)]; exact hEnd

/-- Helper checking that all remaining active processes in `procs` output `m0` under `σ` in
Phase `t`, committing to `σ` immediately if any process disagrees. -/
def checkUniformT {n : ℕ} {C : SyncConfig n (Fin 2)} (σ : OneRoundSched n)
    (m0 : Fin 2) (onUniform : MidProver n (Fin 2) 0 C) :
    List (Fin n) → MidProver n (Fin 2) 0 C
  | [] => onUniform
  | q :: qs =>
    .phaseTAsk ⟨σ, q⟩ fun v =>
      if _ : v = m0 then checkUniformT σ m0 onUniform qs else .phaseTDone σ

/-- Probe all surviving processes of `stepConfig C σ` in Phase `t`, winning immediately on any
disagreement or passing the uniform output `m` to `onUniform`. -/
def probeT {n : ℕ} {C : SyncConfig n (Fin 2)} (σ : OneRoundSched n)
    (onUniform : Fin 2 → MidProver n (Fin 2) 0 C) : MidProver n (Fin 2) 0 C :=
  match (List.finRange n).filter fun i => (stepConfig C σ i).isSome with
  | [] => .phaseTDone σ
  | q0 :: qs => .phaseTAsk ⟨σ, q0⟩ fun m0 => checkUniformT σ m0 (onUniform m0) qs

/-- Validity of `checkUniformT`. -/
theorem checkUniformT_valid {n : ℕ} {C : SyncConfig n (Fin 2)} {σ : OneRoundSched n}
    (hσ : σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1) (m0 : Fin 2)
    {onUniform : MidProver n (Fin 2) 0 C} (hOn : onUniform.Valid 1) :
    ∀ procs : List (Fin n), (∀ q ∈ procs, (stepConfig C σ q).isSome) →
      (checkUniformT σ m0 onUniform procs).Valid 1 := by
  intro procs hProcs
  induction procs with
  | nil => exact hOn
  | cons q qs ih =>
    refine ⟨⟨hσ.1, hσ.2, hProcs q (by simp)⟩, fun v => ?_⟩
    dsimp only [checkUniformT]
    split_ifs
    · exact ih fun z hz => hProcs z (by simp [hz])
    · exact hσ

/-- Validity of `probeT`. -/
theorem probeT_valid {n : ℕ} {C : SyncConfig n (Fin 2)} {σ : OneRoundSched n}
    (hσ : σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1)
    {onUniform : Fin 2 → MidProver n (Fin 2) 0 C} (hOn : ∀ m, (onUniform m).Valid 1) :
    (probeT σ onUniform).Valid 1 := by
  dsimp only [probeT]
  split
  · exact hσ
  · next q0 qs hEq =>
    have hMem : ∀ q ∈ q0 :: qs, (stepConfig C σ q).isSome := fun q hq => by
      have : q ∈ (List.finRange n).filter fun i => (stepConfig C σ i).isSome := hEq ▸ hq
      simpa using this
    refine ⟨⟨hσ.1, hσ.2, hMem q0 (by simp)⟩, fun m0 => ?_⟩
    exact checkUniformT_valid hσ m0 (hOn m0) qs fun q hq => hMem q (by simp [hq])

/-- Winning preservation for `checkUniformT`. -/
theorem checkUniformT_wins {n t : ℕ} (H : FullInfoAlgo n t (Fin 2) → Prop) (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) {C : SyncConfig n (Fin 2)}
    (hRem : t + 0 = t) (hr : 1 ≤ t) (σ : OneRoundSched n)
    (q0 : Fin n) (_hq0 : (stepConfig C σ q0).isSome) (m0 : Fin 2)
    {onUniform : MidProver n (Fin 2) 0 C}
    (hOn : MidWins (fun Alg => H Alg ∧
      ∀ q ∈ activeSet (stepConfig C σ),
        ConsistentT Alg C ⟨σ, q⟩ m0) ht R x pref t hRem hr onUniform) :
    ∀ (procs seen : List (Fin n)),
      (∀ q ∈ procs, (stepConfig C σ q).isSome) →
      (∀ q ∈ activeSet (stepConfig C σ), q ∈ procs ∨ q ∈ seen) →
      MidWins (fun Alg => H Alg ∧
        ConsistentT Alg C ⟨σ, q0⟩ m0 ∧
        ∀ q ∈ seen, ConsistentT Alg C ⟨σ, q⟩ m0)
        ht R x pref t hRem hr (checkUniformT σ m0 onUniform procs) := by
  intro procs; induction procs with
  | nil =>
    intro seen _ hCov hCeq hPrefVal Alg ⟨hH, _, hSeen⟩ hRlog hTlog hSpec
    exact hOn hCeq hPrefVal Alg
      ⟨hH, fun q hq => (hCov q hq).elim (fun h => by simp at h) (hSeen q)⟩ hRlog hTlog hSpec
  | cons q qs ih =>
    intro seen hProcs hCov hCeq hPrefVal Alg ⟨hH, hq0C, hSeen⟩ hRlog hTlog hSpec
    let v := R.respT C ⟨σ, q⟩
    have hCons : ConsistentT Alg C ⟨σ, q⟩ v :=
      hTlog (C, ⟨σ, q⟩, v) (by dsimp only [v]; simp [checkUniformT, MidProver.run])
    by_cases hv : v = m0
    · have hRunEq : (checkUniformT σ m0 onUniform (q :: qs)).run R t hRem hr =
          let sub := (checkUniformT σ m0 onUniform qs).run R t hRem hr
          { sub with phaseTLog := (C, ⟨σ, q⟩, v) :: sub.phaseTLog } := by simp [checkUniformT, MidProver.run, v, hv]
      exact ih (q :: seen) (fun z hz => hProcs z (by simp [hz]))
        (fun z hz => (hCov z hz).elim
          (fun hm => (List.mem_cons.mp hm).elim (fun h => .inr (by simp [h])) .inl)
          (fun hin => .inr (by simp [hin])))
        hCeq hPrefVal Alg ⟨hH, hq0C, fun z hz =>
          (List.mem_cons.mp hz).elim (fun h => h ▸ hv ▸ hCons) (hSeen z)⟩
        (fun e he => hRlog e (by simp only [hRunEq]; exact he))
        (fun e he => hTlog e (by simp only [hRunEq]; right; exact he)) (by simpa [hRunEq] using hSpec)
    · have hRunEq : (checkUniformT σ m0 onUniform (q :: qs)).run R t hRem hr =
          let sub := (MidProver.phaseTDone σ : MidProver n (Fin 2) 0 C).run R t hRem hr
          { sub with phaseTLog := (C, ⟨σ, q⟩, v) :: sub.phaseTLog } := by simp [checkUniformT, MidProver.run, v, hv]
      have hFinal : (checkUniformT σ m0 onUniform (q :: qs) |>.run R t hRem hr).finalCfg = stepConfig C σ := by
        simp [hRunEq, MidProver.run]
      rw [hFinal] at hSpec
      rcases hq0C with ⟨vq0, hvq0, hdq0⟩; rcases hCons with ⟨vq, hvq, hdq⟩
      have hSub : ({m0, v} : Finset (Fin 2)) ⊆ outputSet Alg (stepConfig C σ) := fun z hz => by
        simp only [outputSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ⟨q0, by simp [hvq0, hdq0]⟩
        · rw [Finset.mem_singleton] at hz'; subst hz'; exact ⟨q, by simp [hvq, hdq]⟩
      have hCard2 : 2 ≤ (outputSet Alg (stepConfig C σ)).card := by
        calc 2 = ({m0, v} : Finset (Fin 2)).card := (Finset.card_pair (Ne.symm hv)).symm
          _ ≤ (outputSet Alg (stepConfig C σ)).card := Finset.card_le_card hSub
      have hAgree1 := hSpec.2; rw [SatisfiesKAgreement] at hAgree1; omega

/-- Winning preservation for `probeT`. -/
theorem probeT_wins {n t : ℕ} {H : FullInfoAlgo n t (Fin 2) → Prop} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) {C : SyncConfig n (Fin 2)}
    (hRem : t + 0 = t) (hr : 1 ≤ t) (σ : OneRoundSched n)
    (hAct : (activeSet (stepConfig C σ)).Nonempty)
    {onUniform : Fin 2 → MidProver n (Fin 2) 0 C}
    (hOn : ∀ m : Fin 2, MidWins (fun Alg => H Alg ∧
      ∀ q ∈ activeSet (stepConfig C σ), ConsistentT Alg C ⟨σ, q⟩ m)
      ht R x pref t hRem hr (onUniform m)) :
    MidWins H ht R x pref t hRem hr (probeT σ onUniform) := by
  intro hCeq hPrefVal Alg hH hRlog hTlog hSpec
  have hFilterNe : (List.finRange n).filter (fun i => (stepConfig C σ i).isSome) ≠ [] := by
    obtain ⟨q, hq⟩ := hAct
    intro hEmpty
    have : q ∈ (List.finRange n).filter (fun i => (stepConfig C σ i).isSome) := by
      simp [mem_activeSet_iff.mp hq]
    rw [hEmpty] at this; exact List.not_mem_nil this
  cases hFilt : (List.finRange n).filter (fun i => (stepConfig C σ i).isSome) with
  | nil => exact absurd hFilt hFilterNe
  | cons q0 qs =>
    have hq0 : (stepConfig C σ q0).isSome := by
      have : q0 ∈ (List.finRange n).filter (fun i => (stepConfig C σ i).isSome) := by
        rw [hFilt]; exact List.mem_cons_self
      simpa using this
    let m0 := R.respT C ⟨σ, q0⟩
    have hMem0 : (C, ⟨σ, q0⟩, m0) ∈ (probeT σ onUniform |>.run R t hRem hr).phaseTLog := by
      simp [probeT, hFilt, MidProver.run, m0]
    have hCons0 : ConsistentT Alg C ⟨σ, q0⟩ m0 := hTlog _ hMem0
    have hRunEq : (probeT σ onUniform).run R t hRem hr =
        let sub := (checkUniformT σ m0 (onUniform m0) qs).run R t hRem hr
        { sub with phaseTLog := (C, ⟨σ, q0⟩, m0) :: sub.phaseTLog } := by
      simp [probeT, hFilt, MidProver.run, m0]
    exact checkUniformT_wins H ht R x pref hRem hr σ q0 hq0 m0 (hOn m0) qs [q0]
      (fun z hz => by
        have : z ∈ (List.finRange n).filter (fun i => (stepConfig C σ i).isSome) := by
          rw [hFilt]; exact List.mem_cons_of_mem _ hz
        simpa using this)
      (fun z hz => by
        have : z ∈ (List.finRange n).filter (fun i => (stepConfig C σ i).isSome) := by
          simp [mem_activeSet_iff.mp hz]
        rw [hFilt, List.mem_cons] at this
        rcases this with rfl | hzs
        · exact Or.inr (by simp)
        · exact Or.inl hzs)
      hCeq hPrefVal Alg ⟨hH, hCons0, fun z hz => by simp at hz; subst hz; exact hCons0⟩
      (fun e he => hRlog e (by simp only [hRunEq]; exact he))
      (fun e he => hTlog e (by simp only [hRunEq]; right; exact he))
      (by simpa [hRunEq] using hSpec)

/-- Exact identity `normalizeSched C γ = mkOneCrash C a (γ a ∩ activeSet C)` when `findCrashedProc`
returns `some a` on a `1`-crash schedule. -/
theorem normalizeSched_eq_mkOneCrash_at {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {γ : OneRoundSched n} {a : Fin n}
    (hApp : γ.Applicable C) (hCard : (γ.crashesIn C).card = 1)
    (hFind : findCrashedProc C γ = some a) :
    a ∈ activeSet C ∧ (γ a ∩ activeSet C) ⊆ activeSet C ∧
    a ∈ γ a ∩ activeSet C ∧ (γ a ∩ activeSet C) ≠ Finset.univ ∧
    normalizeSched C γ = mkOneCrash C a (γ a ∩ activeSet C) := by
  obtain ⟨a', hF', hEq, ha'⟩ := findCrashedProc_card_one hCard
  rw [hFind] at hF'
  injection hF' with hEqA
  subst hEqA
  have haMem : a ∈ γ.crashesIn C := hEq ▸ Finset.mem_singleton_self a
  have haProps : (C a).isSome ∧ γ a ≠ Finset.univ := by
    simpa [OneRoundSched.crashesIn] using haMem
  refine ⟨ha', Finset.inter_subset_right,
    Finset.mem_inter.mpr ⟨(hApp a).1 haProps.1, ha'⟩, ?_, ?_⟩
  · intro hU
    exact haProps.2 (Finset.eq_univ_iff_forall.mpr fun x =>
      Finset.inter_subset_left (hU ▸ Finset.mem_univ x))
  · funext i
    by_cases hia : i = a
    · subst hia; simp [normalizeSched, mkOneCrash, haProps.1, haProps.2]
    · by_cases hi : (C i).isSome
      · have hUniv : γ i = Finset.univ := by
          by_contra hNe
          have hiMem : i ∈ γ.crashesIn C := by simp [OneRoundSched.crashesIn, hi, hNe]
          rw [hEq, Finset.mem_singleton] at hiMem
          exact hia hiMem
        simp [normalizeSched, mkOneCrash, hia, hi, hUniv]
      · simp [normalizeSched, mkOneCrash, hia, hi]

/-- Walk a chain of `mkOneCrash C a T` schedules in Phase `t` (`rem = 0`). -/
def walkChainT {n : ℕ} {C : SyncConfig n (Fin 2)}
    (a : Fin n) (addMode : Bool) (m0 : Fin 2)
    (onFlip : (Tbef Tcur : Finset (Fin n)) → (ℓ : Fin n) →
      a ∈ Tbef → Tbef ⊆ activeSet C → Tbef ≠ Finset.univ →
      ℓ ∈ activeSet C → ℓ ≠ a →
      Tcur = (if addMode then insert ℓ Tbef else Tbef.erase ℓ) →
      Tcur ≠ Finset.univ → Fin 2 → MidProver n (Fin 2) 0 C)
    (onDone : (Tend : Finset (Fin n)) → a ∈ Tend → Tend ⊆ activeSet C → Tend ≠ Finset.univ →
      MidProver n (Fin 2) 0 C) :
    (T : Finset (Fin n)) → a ∈ T → T ⊆ activeSet C → T ≠ Finset.univ →
    List (Fin n) → MidProver n (Fin 2) 0 C
  | T, haT, hTsub, hTne, [] => onDone T haT hTsub hTne
  | T, haT, hTsub, hTne, x :: xs =>
    if hx : (if addMode then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
              else x ∈ T ∧ x ≠ a) then
      let T' := if addMode then insert x T else T.erase x
      have hxAct : x ∈ activeSet C := by
        cases addMode <;> simp at hx
        · exact hTsub hx.1
        · exact hx.1
      have hxNe : x ≠ a := by
        cases addMode <;> simp at hx
        · exact hx.2
        · rintro rfl; exact hx.2.1 haT
      have haT' : a ∈ T' := by
        cases addMode <;> simp [T']
        · exact ⟨Ne.symm hxNe, haT⟩
        · exact Or.inr haT
      have hTsub' : T' ⊆ activeSet C := by
        cases addMode <;> simp [T']
        · exact Finset.Subset.trans (Finset.erase_subset x T) hTsub
        · exact Finset.insert_subset_iff.mpr ⟨hxAct, hTsub⟩
      have hTne' : T' ≠ Finset.univ := by
        cases addMode <;> simp at hx <;> simp [T']
        · intro hU
          have hxIn : x ∈ T.erase x := hU ▸ Finset.mem_univ x
          exact Finset.notMem_erase x T hxIn
        · exact hx.2.2
      probeT (mkOneCrash C a T') fun m' =>
        if _ : m' = m0 then
          walkChainT a addMode m0 onFlip onDone T' haT' hTsub' hTne' xs
        else
          onFlip T T' x haT hTsub hTne hxAct hxNe rfl hTne' m'
    else walkChainT a addMode m0 onFlip onDone T haT hTsub hTne xs

/-- Validity of `walkChainT`. -/
theorem walkChainT_valid {n : ℕ} {C : SyncConfig n (Fin 2)}
    (a : Fin n) (ha : a ∈ activeSet C) (addMode : Bool) (m0 : Fin 2)
    {onFlip : (Tbef Tcur : Finset (Fin n)) → (ℓ : Fin n) →
      a ∈ Tbef → Tbef ⊆ activeSet C → Tbef ≠ Finset.univ →
      ℓ ∈ activeSet C → ℓ ≠ a →
      Tcur = (if addMode then insert ℓ Tbef else Tbef.erase ℓ) →
      Tcur ≠ Finset.univ → Fin 2 → MidProver n (Fin 2) 0 C}
    {onDone : (Tend : Finset (Fin n)) → a ∈ Tend → Tend ⊆ activeSet C → Tend ≠ Finset.univ →
      MidProver n (Fin 2) 0 C}
    (hFlip : ∀ Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe m',
      (onFlip Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe m').Valid 1)
    (hDone : ∀ Tend haT hTsub hTne, (onDone Tend haT hTsub hTne).Valid 1) :
    ∀ (steps : List (Fin n)) (T : Finset (Fin n)) (haT : a ∈ T) (hTsub : T ⊆ activeSet C)
      (hTne : T ≠ Finset.univ),
      (walkChainT a addMode m0 onFlip onDone T haT hTsub hTne steps).Valid 1 := by
  intro steps
  induction steps with
  | nil => intro T haT hTsub hTne; exact hDone T haT hTsub hTne
  | cons x xs ih =>
    intro T haT hTsub hTne
    dsimp only [walkChainT]
    by_cases hx : (if addMode then x ∈ activeSet C ∧ x ∉ T ∧ insert x T ≠ Finset.univ
        else x ∈ T ∧ x ≠ a)
    · simp only [hx, ↓reduceDIte]
      have haT' : a ∈ if addMode = true then insert x T else T.erase x := by
        cases addMode <;> simp at hx ⊢
        · exact ⟨Ne.symm hx.2, haT⟩
        · exact Or.inr haT
      have hTne' : (if addMode = true then insert x T else T.erase x) ≠ Finset.univ := by
        cases addMode <;> simp at hx ⊢
        · intro hU
          have hxIn : x ∈ T.erase x := hU ▸ Finset.mem_univ x
          exact Finset.notMem_erase x T hxIn
        · exact hx.2.2
      apply probeT_valid ⟨mkOneCrash_applicable ha haT',
        by rw [mkOneCrash_crashesIn ha hTne']; simp⟩
      intro m'
      by_cases hm' : m' = m0
      · simp only [hm', ↓reduceDIte]; exact ih _ _ _ _
      · simp only [hm', ↓reduceDIte]; exact hFlip _ _ _ _ _ _ _ _ rfl _ m'
    · simp only [hx, ↓reduceDIte]
      exact ih T haT hTsub hTne

/-- Winning preservation for `walkChainT`. -/
theorem walkChainT_wins {n t : ℕ} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) {C : SyncConfig n (Fin 2)}
    (hRem : t + 0 = t) (hr : 1 ≤ t) (a : Fin n) (ha : a ∈ activeSet C)
    (hCard : 2 ≤ (activeSet C).card) (addMode : Bool) (m0 : Fin 2)
    {onFlip : (Tbef Tcur : Finset (Fin n)) → (ℓ : Fin n) →
      a ∈ Tbef → Tbef ⊆ activeSet C → Tbef ≠ Finset.univ →
      ℓ ∈ activeSet C → ℓ ≠ a →
      Tcur = (if addMode then insert ℓ Tbef else Tbef.erase ℓ) →
      Tcur ≠ Finset.univ → Fin 2 → MidProver n (Fin 2) 0 C}
    {onDone : (Tend : Finset (Fin n)) → a ∈ Tend → Tend ⊆ activeSet C → Tend ≠ Finset.univ →
      MidProver n (Fin 2) 0 C}
    (Hbase : FullInfoAlgo n t (Fin 2) → Prop)
    (hFlip : ∀ Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe m', m' ≠ m0 →
      MidWins (fun Alg => Hbase Alg ∧
        (∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tbef)),
          ConsistentT Alg C ⟨mkOneCrash C a Tbef, q⟩ m0) ∧
        (∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tcur)),
          ConsistentT Alg C ⟨mkOneCrash C a Tcur, q⟩ m'))
        ht R x pref t hRem hr (onFlip Tbef Tcur ℓ haT hTsub hTne hℓ hℓa hEq hNe m')) :
    ∀ (steps : List (Fin n)) (T : Finset (Fin n)) (haT : a ∈ T) (hTsub : T ⊆ activeSet C)
      (hTne : T ≠ Finset.univ),
      (∀ Tend haT hTsub hTne, Tend = walkEndFinset C a addMode T steps →
        MidWins (fun Alg => Hbase Alg ∧
          ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tend)),
            ConsistentT Alg C ⟨mkOneCrash C a Tend, q⟩ m0)
          ht R x pref t hRem hr (onDone Tend haT hTsub hTne)) →
      MidWins (fun Alg => Hbase Alg ∧
        ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a T)),
          ConsistentT Alg C ⟨mkOneCrash C a T, q⟩ m0)
        ht R x pref t hRem hr (walkChainT a addMode m0 onFlip onDone T haT hTsub hTne steps) := by
  intro steps
  induction steps with
  | nil => intro T haT hTsub hTne hDone; exact hDone T haT hTsub hTne rfl
  | cons y ys ih =>
    intro T haT hTsub hTne hDone
    dsimp only [walkChainT]
    by_cases hy : (if addMode then y ∈ activeSet C ∧ y ∉ T ∧ insert y T ≠ Finset.univ
        else y ∈ T ∧ y ≠ a)
    · simp only [hy, ↓reduceDIte]
      set T' := if addMode then insert y T else T.erase y
      have hTne' : T' ≠ Finset.univ := by
        cases addMode <;> simp only [Bool.false_eq_true, ↓reduceIte, T'] at hy ⊢
        · intro hU
          have hyIn : y ∈ T.erase y := hU ▸ Finset.mem_univ y
          exact Finset.notMem_erase y T hyIn
        · exact hy.2.2
      have hAct' : (activeSet (stepConfig C (mkOneCrash C a T'))).Nonempty := by
        rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hTne']
        have hPos : 1 ≤ (activeSet C \ {a}).card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr ha)
          simp only [Finset.card_singleton] at this; omega
        exact Finset.card_pos.mp hPos
      apply probeT_wins (H := fun Alg => Hbase Alg ∧
        ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a T)),
          ConsistentT Alg C ⟨mkOneCrash C a T, q⟩ m0) ht R x pref hRem hr (mkOneCrash C a T') hAct'
      intro m'
      by_cases hEqm : m' = m0
      · cases hEqm
        simp only [↓reduceDIte]
        intro hCeq hPrefVal Alg ⟨⟨hHb, _⟩, hT'⟩
        refine ih _ _ _ _ (fun Tend haTe hTeSub hTeNe hEnd => hDone Tend haTe hTeSub hTeNe ?_)
          hCeq hPrefVal Alg ⟨hHb, hT'⟩
        dsimp only [walkEndFinset]
        rw [dite_eq_left_of_eq_true (eq_true hy)]; exact hEnd
      · simp only [hEqm, ↓reduceDIte]
        intro hCeq hPrefVal Alg ⟨⟨hHb, hT⟩, hT'⟩
        exact hFlip T T' y _ _ _ _ _ rfl _ m' hEqm hCeq hPrefVal Alg ⟨hHb, hT, hT'⟩
    · simp only [hy, ↓reduceDIte]
      refine ih T haT hTsub hTne (fun Tend haTe hTeSub hTeNe hEnd => hDone Tend haTe hTeSub hTeNe ?_)
      dsimp only [walkEndFinset]
      rw [dite_eq_right_of_eq_false (eq_false hy)]; exact hEnd

/-- Direct Phase-`t` contradiction when two schedules agree on `q` yet produce distinct outputs. -/
theorem contra_stepAgree_T {n t : ℕ} {C : SyncConfig n (Fin 2)}
    {σ₁ σ₂ : OneRoundSched n} {m₁ m₂ : Fin 2} (hm : m₁ ≠ m₂)
    {q : Fin n} (hAgree : stepConfig C σ₁ q = stepConfig C σ₂ q)
    (Alg : FullInfoAlgo n t (Fin 2))
    (h1 : ConsistentT Alg C ⟨σ₁, q⟩ m₁) (h2 : ConsistentT Alg C ⟨σ₂, q⟩ m₂) : False := by
  rcases h1 with ⟨v1, hv1, hd1⟩
  rcases h2 with ⟨v2, hv2, hd2⟩
  rw [hAgree, hv2, Option.some.injEq] at hv1
  subst hv1
  exact hm (hd1.symm.trans hd2)

/-- Nonemptiness of `(activeSet C \ {a}) \ {x}` when `3 ≤ (activeSet C).card`. -/
theorem activeSet_sdiff_two_nonempty {n : ℕ} {Val : Type} {C : SyncConfig n Val}
    (hCard : 3 ≤ (activeSet C).card) (a x : Fin n) :
    ((activeSet C \ {a}) \ {x}).Nonempty := by
  have h1 : (activeSet C).card - 1 ≤ (activeSet C \ {a}).card := by
    rw [Finset.sdiff_singleton_eq_erase]
    by_cases ha : a ∈ activeSet C
    · rw [Finset.card_erase_of_mem ha]
    · rw [Finset.erase_eq_of_notMem ha]; omega
  have h2 : (activeSet C \ {a}).card - 1 ≤ ((activeSet C \ {a}) \ {x}).card := by
    simp only [Finset.sdiff_singleton_eq_erase]
    by_cases hx : x ∈ (activeSet C).erase a
    · rw [Finset.card_erase_of_mem hx]
    · rw [Finset.erase_eq_of_notMem hx]; omega
  exact Finset.card_pos.mp (by omega)

/-- Pointwise agreement on `(activeSet C \ {a}) \ {ℓ}` between `mkOneCrash C a Tbef` and
`mkOneCrash C a Tcur` whenever `Tcur = insert ℓ Tbef` or `Tcur = Tbef.erase ℓ`. -/
theorem stepConfig_mkOneCrash_diff_agree {n : ℕ} {Val : Type}
    (C : SyncConfig n Val) {a ℓ : Fin n} {Tbef Tcur : Finset (Fin n)} (addMode : Bool)
    (hEq : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ) :
    ∀ q ∈ (activeSet C \ {a}) \ {ℓ},
      stepConfig C (mkOneCrash C a Tbef) q = stepConfig C (mkOneCrash C a Tcur) q := by
  intro q hq
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hq
  apply stepConfig_eq_of_indist rfl
  · simp [mkOneCrash, hq.1.2]
  · intro j _
    by_cases hja : j = a
    · subst hja
      have hMemEq : (q ∈ Tbef) ↔ (q ∈ Tcur) := by
        cases addMode <;> simp [hEq, Finset.mem_erase, Finset.mem_insert, hq.2]
      simp [mkOneCrash, hMemEq]
    · simp [mkOneCrash, hja]

/-- Unified Phase-`t` flip contradiction lemma across both insertion and erasure chains. -/
theorem contra_flip_T {n t : ℕ} {C : SyncConfig n (Fin 2)}
    (hCard : 3 ≤ (activeSet C).card) {a ℓ : Fin n} (haAct : a ∈ activeSet C)
    {Tbef Tcur : Finset (Fin n)} (hTbNe : Tbef ≠ Finset.univ) (hNe : Tcur ≠ Finset.univ)
    (addMode : Bool) (hEq : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ)
    {m m' : Fin 2} (hm' : m' ≠ m) (Alg : FullInfoAlgo n t (Fin 2))
    (hTb : ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tbef)),
      ConsistentT Alg C ⟨mkOneCrash C a Tbef, q⟩ m)
    (hTc : ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tcur)),
      ConsistentT Alg C ⟨mkOneCrash C a Tcur, q⟩ m') : False := by
  obtain ⟨q, hq⟩ := activeSet_sdiff_two_nonempty hCard a ℓ
  have hAgree := stepConfig_mkOneCrash_diff_agree C addMode hEq q hq
  have hqS := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1
  have hq1 : q ∈ activeSet (stepConfig C (mkOneCrash C a Tbef)) := by
    rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hTbNe]; exact Finset.mem_sdiff.mpr hqS
  have hq2 : q ∈ activeSet (stepConfig C (mkOneCrash C a Tcur)) := by
    rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hNe]; exact Finset.mem_sdiff.mpr hqS
  exact contra_stepAgree_T (Ne.symm hm') hAgree Alg (hTb q hq1) (hTc q hq2)

/-- Phase-`t` prover (`rem = 0`) given `1`-round witnesses `w0, w1` from `C`. -/
def phaseTProver {n : ℕ} (C : SyncConfig n (Fin 2))
    (w0 w1 : List (OneRoundSched n) × Fin n) : MidProver n (Fin 2) 0 C :=
  match w0.1, w1.1 with
  | [γ0], [γ1] =>
    probeT (normalizeSched C γ0) fun m0 =>
      if _ : m0 ≠ 0 then .phaseTDone (normalizeSched C γ0)
      else probeT (normalizeSched C γ1) fun m1 =>
        if _ : m1 ≠ 1 then .phaseTDone (normalizeSched C γ1)
        else if _ : ∃ c : Fin n, C c = none then
          probeT (schedFailFree C) fun mα =>
            let γPick := if mα = 0 then γ1 else γ0
            if _ : (γPick.crashesIn C).card = 0 then .phaseTDone (schedFailFree C)
            else match findCrashedProc C γPick with
            | none => abortMid 0 C
            | some a =>
              if _ha : a ∈ activeSet C then
                let T0 := γPick a ∩ activeSet C
                if hT0 : a ∈ T0 ∧ T0 ≠ Finset.univ then
                  walkChainT a true (1 - mα)
                    (fun Tbef _ _ _ _ _ _ _ _ _ _ => .phaseTDone (mkOneCrash C a Tbef))
                    (fun _ _ _ _ => .phaseTDone (schedFailFree C))
                    T0 hT0.1 Finset.inter_subset_right hT0.2
                    ((List.finRange n).filter fun i => decide (i ∈ activeSet C))
                else abortMid 0 C
              else abortMid 0 C
        else
          match findCrashedProc C γ0, findCrashedProc C γ1 with
          | some a, some b =>
            if _hAb : a ∈ activeSet C ∧ b ∈ activeSet C then
              let T0 := γ0 a ∩ activeSet C
              let T1 := γ1 b ∩ activeSet C
              if hT : a ∈ T0 ∧ T0 ≠ Finset.univ ∧ b ∈ T1 ∧ T1 ≠ Finset.univ then
                walkChainT a false 0
                  (fun Tbef _ _ _ _ _ _ _ _ _ _ => .phaseTDone (mkOneCrash C a Tbef))
                  (fun Ta haTa hTaSub hTaNe =>
                    if _ : a = b then
                      walkChainT b false 1
                        (fun Tbef _ _ _ _ _ _ _ _ _ _ => .phaseTDone (mkOneCrash C b Tbef))
                        (fun _ _ _ _ => .phaseTDone (mkOneCrash C a Ta))
                        T1 hT.2.2.1 Finset.inter_subset_right hT.2.2.2 (List.finRange n)
                    else
                      let Sab := (activeSet C).erase b
                      let Sba := (activeSet C).erase a
                      walkChainT a true 0
                        (fun Tbef _ _ _ _ _ _ _ _ _ _ => .phaseTDone (mkOneCrash C a Tbef))
                        (fun _ _ _ _ =>
                          walkChainT b false 1
                            (fun Tbef _ _ _ _ _ _ _ _ _ _ => .phaseTDone (mkOneCrash C b Tbef))
                            (fun Tb hbTb hTbSub hTbNe =>
                              walkChainT b true 1
                                (fun Tbef _ _ _ _ _ _ _ _ _ _ =>
                                  .phaseTDone (mkOneCrash C b Tbef))
                                (fun _ _ _ _ => .phaseTDone (mkOneCrash C a Sab))
                                Tb hbTb hTbSub hTbNe
                                ((List.finRange n).filter fun i => decide (i ∈ Sba)))
                            T1 hT.2.2.1 Finset.inter_subset_right hT.2.2.2 (List.finRange n))
                        Ta haTa hTaSub hTaNe
                        ((List.finRange n).filter fun i => decide (i ∈ Sab)))
                  T0 hT.1 Finset.inter_subset_right hT.2.1 (List.finRange n)
              else abortMid 0 C
            else abortMid 0 C
          | _, _ => abortMid 0 C
  | _, _ => abortMid 0 C

/-- Validity of `phaseTProver`. -/
theorem phaseTProver_valid {n : ℕ} {C : SyncConfig n (Fin 2)}
    {w0 w1 : List (OneRoundSched n) × Fin n}
    (h0 : ∀ γ0, w0.1 = [γ0] → γ0.Applicable C ∧ (γ0.crashesIn C).card ≤ 1)
    (h1 : ∀ γ1, w1.1 = [γ1] → γ1.Applicable C ∧ (γ1.crashesIn C).card ≤ 1) :
    (phaseTProver C w0 w1).Valid 1 := by
  dsimp only [phaseTProver]
  rcases hW0 : w0.1 with _ | ⟨γ0, r0⟩
  · exact abortMid_valid 0 C
  · rcases r0 with _ | ⟨_, _⟩
    swap; exact abortMid_valid 0 C
    rcases hW1 : w1.1 with _ | ⟨γ1, r1⟩
    · exact abortMid_valid 0 C
    · rcases r1 with _ | ⟨_, _⟩
      swap; exact abortMid_valid 0 C
      have hG0 := h0 γ0 hW0
      have hG1 := h1 γ1 hW1
      have hN0 := normalizeSched_props hG0.1
      have hN1 := normalizeSched_props hG1.1
      have hN0v : (normalizeSched C γ0).Applicable C ∧ ((normalizeSched C γ0).crashesIn C).card ≤ 1 :=
        ⟨hN0.1, by rw [hN0.2]; exact hG0.2⟩
      have hN1v : (normalizeSched C γ1).Applicable C ∧ ((normalizeSched C γ1).crashesIn C).card ≤ 1 :=
        ⟨hN1.1, by rw [hN1.2]; exact hG1.2⟩
      apply probeT_valid hN0v; intro m0
      by_cases hm0 : m0 ≠ 0
      · rw [dite_eq_left_of_eq_true (eq_true hm0)]; exact hN0v
      · rw [dite_eq_right_of_eq_false (eq_false hm0)]
        apply probeT_valid hN1v; intro m1
        by_cases hm1 : m1 ≠ 1
        · rw [dite_eq_left_of_eq_true (eq_true hm1)]; exact hN1v
        · rw [dite_eq_right_of_eq_false (eq_false hm1)]
          by_cases hCrash : ∃ c : Fin n, C c = none
          · rw [dite_eq_left_of_eq_true (eq_true hCrash)]
            apply probeT_valid ⟨schedFailFree_applicable C,
              by rw [schedFailFree_crashesIn, Finset.card_empty]; omega⟩
            intro mα
            set γPick := if mα = 0 then γ1 else γ0
            by_cases hZero : (γPick.crashesIn C).card = 0
            · rw [dite_eq_left_of_eq_true (eq_true hZero)]
              exact ⟨schedFailFree_applicable C,
                by rw [schedFailFree_crashesIn, Finset.card_empty]; omega⟩
            · rw [dite_eq_right_of_eq_false (eq_false hZero)]
              cases findCrashedProc C γPick with
              | none => exact abortMid_valid 0 C
              | some a =>
                dsimp only
                by_cases ha : a ∈ activeSet C
                · rw [dite_eq_left_of_eq_true (eq_true ha)]
                  by_cases hT0 : a ∈ γPick a ∩ activeSet C ∧ γPick a ∩ activeSet C ≠ Finset.univ
                  · rw [dite_eq_left_of_eq_true (eq_true hT0)]
                    apply walkChainT_valid a ha true (1 - mα)
                    · intro Tbef _ _ haT _ hTne _ _ _ _ _
                      exact ⟨mkOneCrash_applicable ha haT,
                        by rw [mkOneCrash_crashesIn ha hTne]; simp⟩
                    · intro _ _ _ _
                      exact ⟨schedFailFree_applicable C,
                        by rw [schedFailFree_crashesIn, Finset.card_empty]; omega⟩
                  · rw [dite_eq_right_of_eq_false (eq_false hT0)]; exact abortMid_valid 0 C
                · rw [dite_eq_right_of_eq_false (eq_false ha)]; exact abortMid_valid 0 C
          · rw [dite_eq_right_of_eq_false (eq_false hCrash)]
            cases findCrashedProc C γ0 with
            | none => exact abortMid_valid 0 C
            | some a =>
              cases findCrashedProc C γ1 with
              | none => exact abortMid_valid 0 C
              | some b =>
                dsimp only
                by_cases hAb : a ∈ activeSet C ∧ b ∈ activeSet C
                · rw [dite_eq_left_of_eq_true (eq_true hAb)]
                  by_cases hT : a ∈ γ0 a ∩ activeSet C ∧ γ0 a ∩ activeSet C ≠ Finset.univ ∧
                      b ∈ γ1 b ∩ activeSet C ∧ γ1 b ∩ activeSet C ≠ Finset.univ
                  · rw [dite_eq_left_of_eq_true (eq_true hT)]
                    apply walkChainT_valid a hAb.1 false 0
                    · intro Tbef _ _ haT _ hTne _ _ _ _ _
                      exact ⟨mkOneCrash_applicable hAb.1 haT,
                        by rw [mkOneCrash_crashesIn hAb.1 hTne]; simp⟩
                    · intro Ta haTa _ hTaNe
                      by_cases hab : a = b
                      · rw [dite_eq_left_of_eq_true (eq_true hab)]
                        apply walkChainT_valid b hAb.2 false 1
                        · intro Tbef _ _ hbT _ hTne _ _ _ _ _
                          exact ⟨mkOneCrash_applicable hAb.2 hbT,
                            by rw [mkOneCrash_crashesIn hAb.2 hTne]; simp⟩
                        · intro _ _ _ _
                          exact ⟨mkOneCrash_applicable hAb.1 haTa,
                            by rw [mkOneCrash_crashesIn hAb.1 hTaNe]; simp⟩
                      · rw [dite_eq_right_of_eq_false (eq_false hab)]
                        apply walkChainT_valid a hAb.1 true 0
                        · intro Tbef _ _ haT _ hTne _ _ _ _ _
                          exact ⟨mkOneCrash_applicable hAb.1 haT,
                            by rw [mkOneCrash_crashesIn hAb.1 hTne]; simp⟩
                        · intro _ _ _ _
                          apply walkChainT_valid b hAb.2 false 1
                          · intro Tbef _ _ hbT _ hTne _ _ _ _ _
                            exact ⟨mkOneCrash_applicable hAb.2 hbT,
                              by rw [mkOneCrash_crashesIn hAb.2 hTne]; simp⟩
                          · intro Tb hbTb _ hTbNe
                            apply walkChainT_valid b hAb.2 true 1
                            · intro Tbef _ _ hbT _ hTne _ _ _ _ _
                              exact ⟨mkOneCrash_applicable hAb.2 hbT,
                                by rw [mkOneCrash_crashesIn hAb.2 hTne]; simp⟩
                            · intro _ _ _ _
                              have haSab : a ∈ (activeSet C).erase b :=
                                Finset.mem_erase.mpr ⟨hab, hAb.1⟩
                              have hSabNe : (activeSet C).erase b ≠ Finset.univ := fun hU =>
                                (Finset.mem_erase.mp (hU ▸ Finset.mem_univ b)).1 rfl
                              exact ⟨mkOneCrash_applicable hAb.1 haSab,
                                by rw [mkOneCrash_crashesIn hAb.1 hSabNe]; simp⟩
                  · rw [dite_eq_right_of_eq_false (eq_false hT)]; exact abortMid_valid 0 C
                · rw [dite_eq_right_of_eq_false (eq_false hAb)]; exact abortMid_valid 0 C

/-- Helper proving Phase-`t` impossibility when `C` already has a crashed process. -/
theorem phaseTProver_wins_crash {n t : ℕ} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) {C : SyncConfig n (Fin 2)}
    (hRem : t + 0 = t) (hr : 1 ≤ t) (hCard : 3 ≤ (activeSet C).card)
    (c : Fin n) (hc : C c = none) (γ0 γ1 : OneRoundSched n)
    (hG0 : γ0.Applicable C ∧ (γ0.crashesIn C).card ≤ 1)
    (hG1 : γ1.Applicable C ∧ (γ1.crashesIn C).card ≤ 1)
    (mα : Fin 2) (Hbase : FullInfoAlgo n t (Fin 2) → Prop) :
    let γPick := if mα = 0 then γ1 else γ0
    let target := 1 - mα
    MidWins (fun Alg => Hbase Alg ∧
      (∀ q ∈ activeSet (stepConfig C (schedFailFree C)), ConsistentT Alg C ⟨schedFailFree C, q⟩ mα) ∧
      (∀ q ∈ activeSet (stepConfig C (normalizeSched C γPick)),
        ConsistentT Alg C ⟨normalizeSched C γPick, q⟩ target))
      ht R x pref t hRem hr
      (if _ : (γPick.crashesIn C).card = 0 then .phaseTDone (schedFailFree C)
       else match findCrashedProc C γPick with
       | none => abortMid 0 C
       | some a =>
         if _ha : a ∈ activeSet C then
           let T0 := γPick a ∩ activeSet C
           if hT0 : a ∈ T0 ∧ T0 ≠ Finset.univ then
             walkChainT a true (1 - mα)
               (fun Tbef _ _ _ _ _ _ _ _ _ _ => .phaseTDone (mkOneCrash C a Tbef))
               (fun _ _ _ _ => .phaseTDone (schedFailFree C))
               T0 hT0.1 Finset.inter_subset_right hT0.2
               ((List.finRange n).filter fun i => decide (i ∈ activeSet C))
           else abortMid 0 C
         else abortMid 0 C) := by
  dsimp only
  set γPick := if mα = 0 then γ1 else γ0
  have hGPick : γPick.Applicable C ∧ (γPick.crashesIn C).card ≤ 1 := by
    by_cases hm : mα = 0 <;> simp [γPick, hm, hG0, hG1]
  have hmNe : mα ≠ 1 - mα := by
    rcases mα with ⟨mv, hmv⟩
    intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
  by_cases hZero : (γPick.crashesIn C).card = 0
  · rw [dite_eq_left_of_eq_true (eq_true hZero)]
    intro _ _ Alg ⟨_, hα, hPick⟩ _ _ _
    have hEqFF := normalizeSched_eq_failFree hGPick.1 hZero
    rw [hEqFF] at hPick
    have hActFF : (activeSet (stepConfig C (schedFailFree C))).Nonempty := by
      rw [activeSet_stepConfig_failFree]; exact Finset.card_pos.mp (by omega)
    obtain ⟨q, hq⟩ := hActFF
    exact contra_stepAgree_T hmNe rfl Alg (hα q hq) (hPick q hq)
  · rw [dite_eq_right_of_eq_false (eq_false hZero)]
    have hOne : (γPick.crashesIn C).card = 1 := by omega
    obtain ⟨a, haFind, _, haAct⟩ := findCrashedProc_card_one hOne
    obtain ⟨_, _, haT0, hT0ne, hNorm⟩ := normalizeSched_eq_mkOneCrash_at hGPick.1 hOne haFind
    have hT0 : a ∈ γPick a ∩ activeSet C ∧ γPick a ∩ activeSet C ≠ Finset.univ := ⟨haT0, hT0ne⟩
    rw [haFind]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true haAct), dite_eq_left_of_eq_true (eq_true hT0)]
    have hNotUniv : activeSet C ≠ Finset.univ := fun hU => by
      have : c ∈ activeSet C := hU ▸ Finset.mem_univ c
      simp [activeSet, hc] at this
    have hEnd : walkEndFinset C a true (γPick a ∩ activeSet C)
        ((List.finRange n).filter fun i => decide (i ∈ activeSet C)) = activeSet C :=
      walkEndFinset_insert_filter C a (Finset.Subset.refl _) hNotUniv Finset.inter_subset_right
    intro hCeq hPrefVal Alg ⟨hHb, hα, hPick⟩ hRlog hTlog hSpec
    rw [hNorm] at hPick
    refine walkChainT_wins ht R x pref hRem hr a haAct (by omega) true (1 - mα)
      (fun Alg => Hbase Alg ∧
        ∀ q ∈ activeSet (stepConfig C (schedFailFree C)), ConsistentT Alg C ⟨schedFailFree C, q⟩ mα)
      (fun _ _ _ _ _ hTbNe _ _ hEq hNe m' hm' _ _ Alg ⟨_, hTb, hTc⟩ _ _ _ =>
        contra_flip_T hCard haAct hTbNe hNe true hEq hm' Alg hTb hTc)
      ((List.finRange n).filter fun i => decide (i ∈ activeSet C))
      (γPick a ∩ activeSet C) haT0 Finset.inter_subset_right hT0ne
      (fun Tend _ _ hTeNe hEndEq hCeq' hPrefVal' Alg' ⟨⟨_, hα'⟩, hTe⟩ _ _ _ => by
        rw [hEnd] at hEndEq
        subst hEndEq
        have hQne : (activeSet C \ {a}).Nonempty := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haAct)
          simp only [Finset.card_singleton] at this; exact Finset.card_pos.mp (by omega)
        obtain ⟨q, hq⟩ := hQne
        have hAgree := stepConfig_failFree_fullCrash_agree C haAct q hq
        have hq1 : q ∈ activeSet (stepConfig C (schedFailFree C)) := by
          rw [activeSet_stepConfig_failFree]; exact (Finset.mem_sdiff.mp hq).1
        have hq2 : q ∈ activeSet (stepConfig C (mkOneCrash C a (activeSet C))) := by
          rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hTeNe]; exact hq
        exact contra_stepAgree_T hmNe hAgree Alg' (hα' q hq1) (hTe q hq2))
      hCeq hPrefVal Alg ⟨⟨hHb, hα⟩, hPick⟩ hRlog hTlog hSpec

/-- Winning preservation for `phaseTProver`. -/
theorem phaseTProver_wins {n t : ℕ} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) {C : SyncConfig n (Fin 2)}
    (hRem : t + 0 = t) (hr : 1 ≤ t) (hCard : 3 ≤ (activeSet C).card)
    (w0 w1 : List (OneRoundSched n) × Fin n)
    (γ0 γ1 : OneRoundSched n) (hw0 : w0.1 = [γ0]) (hw1 : w1.1 = [γ1])
    (hG0 : γ0.Applicable C ∧ (γ0.crashesIn C).card ≤ 1)
    (hG1 : γ1.Applicable C ∧ (γ1.crashesIn C).card ≤ 1)
    (hC : (∃ c, C c = none) ∨ ((γ0.crashesIn C).card = 1 ∧ (γ1.crashesIn C).card = 1)) :
    MidWins (fun Alg =>
      (∃ v0, stepConfig C γ0 w0.2 = some v0 ∧ Alg.decide w0.2 v0 = 0) ∧
      (∃ v1, stepConfig C γ1 w1.2 = some v1 ∧ Alg.decide w1.2 v1 = 1))
      ht R x pref t hRem hr (phaseTProver C w0 w1) := by
  dsimp only [phaseTProver]
  rw [hw0, hw1]; dsimp only
  have hActNon : ∀ {γ : OneRoundSched n}, (γ.crashesIn C).card ≤ 1 →
      (activeSet (stepConfig C (normalizeSched C γ))).Nonempty := fun {γ} hc => by
    rw [stepConfig_normalizeSched, activeSet_stepConfig]
    have hP := Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset : activeSet C \ γ.crashesIn C ⊆ activeSet C)
    have hI : activeSet C \ (activeSet C \ γ.crashesIn C) ⊆ γ.crashesIn C := fun z hz => by simp_all
    exact Finset.card_pos.mp (by have := Finset.card_le_card hI; omega)
  let HBaseT : FullInfoAlgo n t (Fin 2) → Prop := fun Alg =>
    (∃ v0, stepConfig C γ0 w0.2 = some v0 ∧ Alg.decide w0.2 v0 = 0) ∧
    (∃ v1, stepConfig C γ1 w1.2 = some v1 ∧ Alg.decide w1.2 v1 = 1)
  have hFlipT : ∀ {Hextra : FullInfoAlgo n t (Fin 2) → Prop} (a : Fin n) (ha : a ∈ activeSet C)
      (addMode : Bool) (m0 : Fin 2) Tbef Tcur ℓ
      (_ : a ∈ Tbef) (_ : Tbef ⊆ activeSet C) (hTbNe : Tbef ≠ Finset.univ)
      (_ : ℓ ∈ activeSet C) (_ : ℓ ≠ a)
      (hEq : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ) (hNe : Tcur ≠ Finset.univ)
      m' (hm' : m' ≠ m0),
      MidWins (fun Alg => Hextra Alg ∧
        (∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tbef)), ConsistentT Alg C ⟨mkOneCrash C a Tbef, q⟩ m0) ∧
        (∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tcur)), ConsistentT Alg C ⟨mkOneCrash C a Tcur, q⟩ m'))
        ht R x pref t hRem hr (.phaseTDone (mkOneCrash C a Tbef) : MidProver n (Fin 2) 0 C) :=
    fun a ha addMode _ _ _ _ _ _ hTbNe _ _ hEq hNe _ hm' _ _ Alg ⟨_, hTb, hTc⟩ _ _ _ =>
      contra_flip_T hCard ha hTbNe hNe addMode hEq hm' Alg hTb hTc
  have hContraM : ∀ {γ : OneRoundSched n} {p : Fin n} {mExp mGot : Fin 2}
      (Alg : FullInfoAlgo n t (Fin 2)), mGot ≠ mExp →
      (∃ v, stepConfig C γ p = some v ∧ Alg.decide p v = mExp) →
      (∀ q ∈ activeSet (stepConfig C (normalizeSched C γ)), ConsistentT Alg C ⟨normalizeSched C γ, q⟩ mGot) →
      False := by
    intro γ p mExp mGot Alg hNe ⟨v, hv, hd⟩ hT
    have hp : p ∈ activeSet (stepConfig C (normalizeSched C γ)) := by
      rw [stepConfig_normalizeSched]; simp [activeSet, hv]
    rcases hT p hp with ⟨v', hv', hd'⟩
    rw [stepConfig_normalizeSched, hv, Option.some.injEq] at hv'; subst hv'; exact hNe (hd'.symm.trans hd)
  apply probeT_wins ht R x pref hRem hr (normalizeSched C γ0) (hActNon hG0.2)
  intro m0
  by_cases hm0 : m0 ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hm0)]
    exact fun _ _ Alg ⟨⟨hB0, _⟩, hT⟩ _ _ _ => hContraM Alg hm0 hB0 hT
  · rw [dite_eq_right_of_eq_false (eq_false hm0)]
    have hm0' : m0 = 0 := not_ne_iff.mp hm0; subst hm0'
    apply probeT_wins ht R x pref hRem hr (normalizeSched C γ1) (hActNon hG1.2)
    intro m1
    by_cases hm1 : m1 ≠ 1
    · rw [dite_eq_left_of_eq_true (eq_true hm1)]
      exact fun _ _ Alg ⟨⟨⟨_, hB1⟩, _⟩, hT⟩ _ _ _ => hContraM Alg hm1 hB1 hT
    · rw [dite_eq_right_of_eq_false (eq_false hm1)]
      have hm1' : m1 = 1 := not_ne_iff.mp hm1; subst hm1'
      by_cases hCrash : ∃ c : Fin n, C c = none
      · rw [dite_eq_left_of_eq_true (eq_true hCrash)]
        obtain ⟨c, hc⟩ := hCrash
        have hActFF : (activeSet (stepConfig C (schedFailFree C))).Nonempty := by
          rw [activeSet_stepConfig_failFree]; exact Finset.card_pos.mp (by omega)
        apply probeT_wins ht R x pref hRem hr (schedFailFree C) hActFF
        intro mα
        have hW := phaseTProver_wins_crash ht R x pref hRem hr hCard c hc γ0 γ1 hG0 hG1 mα
          (fun Alg => HBaseT Alg ∧
            (∀ q ∈ activeSet (stepConfig C (normalizeSched C γ0)), ConsistentT Alg C ⟨normalizeSched C γ0, q⟩ 0) ∧
            ∀ q ∈ activeSet (stepConfig C (normalizeSched C γ1)), ConsistentT Alg C ⟨normalizeSched C γ1, q⟩ 1)
        intro hCeq hPrefVal Alg ⟨⟨⟨hBase, hT0⟩, hT1⟩, hα⟩ hRlog hTlog hSpec
        refine hW hCeq hPrefVal Alg ⟨⟨hBase, hT0, hT1⟩, hα, ?_⟩ hRlog hTlog hSpec
        by_cases hmα : mα = 0
        · simp only [hmα, ↓reduceIte]; exact hT1
        · have hmα1 : 1 - mα = 0 := (by decide : ∀ u : Fin 2, u ≠ 0 → 1 - u = 0) mα hmα
          simp only [hmα, ↓reduceIte, hmα1]; exact hT0
      · rw [dite_eq_right_of_eq_false (eq_false hCrash)]
        have hBoth : (γ0.crashesIn C).card = 1 ∧ (γ1.crashesIn C).card = 1 := hC.resolve_left hCrash
        obtain ⟨a, haFind, _, haAct⟩ := findCrashedProc_card_one hBoth.1
        obtain ⟨b, hbFind, _, hbAct⟩ := findCrashedProc_card_one hBoth.2
        obtain ⟨_, _, haT0, hT0ne, hNorm0⟩ := normalizeSched_eq_mkOneCrash_at hG0.1 hBoth.1 haFind
        obtain ⟨_, _, hbT1, hT1ne, hNorm1⟩ := normalizeSched_eq_mkOneCrash_at hG1.1 hBoth.2 hbFind
        rw [haFind, hbFind]; dsimp only
        have hAb : a ∈ activeSet C ∧ b ∈ activeSet C := ⟨haAct, hbAct⟩
        have hT : a ∈ γ0 a ∩ activeSet C ∧ γ0 a ∩ activeSet C ≠ Finset.univ ∧
            b ∈ γ1 b ∩ activeSet C ∧ γ1 b ∩ activeSet C ≠ Finset.univ := ⟨haT0, hT0ne, hbT1, hT1ne⟩
        rw [dite_eq_left_of_eq_true (eq_true hAb), dite_eq_left_of_eq_true (eq_true hT)]
        have hEndA0 := walkEndFinset_erase_finRange C haT0
        have hEndB1 := walkEndFinset_erase_finRange C hbT1
        intro hCeq hPrefVal Alg ⟨⟨hB, hT0⟩, hT1⟩ hRlog hTlog hSpec
        rw [hNorm0] at hT0
        refine walkChainT_wins ht R x pref hRem hr a haAct (by omega) false 0
          (fun Alg => HBaseT Alg ∧
            ∀ q ∈ activeSet (stepConfig C (normalizeSched C γ1)), ConsistentT Alg C ⟨normalizeSched C γ1, q⟩ 1)
          (hFlipT a haAct false 0) (List.finRange n) (γ0 a ∩ activeSet C) haT0 Finset.inter_subset_right hT0ne
          (fun Ta haTa hTaSub hTaNe hEqTa => by
            by_cases hab : a = b
            · rw [dite_eq_left_of_eq_true (eq_true hab)]
              intro hCeq' hPrefVal' Alg' ⟨⟨hB', hT1'⟩, hTa⟩ hRlog' hTlog' hSpec'
              rw [hNorm1] at hT1'
              refine walkChainT_wins ht R x pref hRem hr b hbAct (by omega) false 1
                (fun Alg => HBaseT Alg ∧ ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Ta)),
                  ConsistentT Alg C ⟨mkOneCrash C a Ta, q⟩ 0)
                (hFlipT b hbAct false 1) (List.finRange n) (γ1 b ∩ activeSet C) hbT1
                Finset.inter_subset_right hT1ne
                (fun Tb _ _ hTbNe hEqTb _ _ Alg'' ⟨⟨_, hTa'⟩, hTb⟩ _ _ _ => by
                  rw [hEqTa.trans hEndA0] at hTa' hTaNe; rw [hEqTb.trans hEndB1, ← hab] at hTb
                  have hQne : (activeSet C \ {a}).Nonempty := Finset.card_pos.mp (by
                    have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haAct)
                    simp only [Finset.card_singleton] at this; omega)
                  obtain ⟨q, hq⟩ := hQne
                  have hq1 : q ∈ activeSet (stepConfig C (mkOneCrash C a {a})) := by
                    rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hTaNe]; exact hq
                  exact contra_stepAgree_T (by decide : (0 : Fin 2) ≠ 1) rfl Alg'' (hTa' q hq1) (hTb q hq1))
                hCeq' hPrefVal' Alg' ⟨⟨hB', hTa⟩, hT1'⟩ hRlog' hTlog' hSpec'
            · rw [dite_eq_right_of_eq_false (eq_false hab)]
              set Sab := (activeSet C).erase b; set Sba := (activeSet C).erase a
              have hSabNe : Sab ≠ Finset.univ := fun hU => (Finset.mem_erase.mp (hU ▸ Finset.mem_univ b)).1 rfl
              have hSbaNe : Sba ≠ Finset.univ := fun hU => (Finset.mem_erase.mp (hU ▸ Finset.mem_univ a)).1 rfl
              have hEndSab := walkEndFinset_insert_filter C a (Finset.erase_subset b _) hSabNe
                ((by rw [hEqTa, hEndA0, Finset.singleton_subset_iff]
                     exact Finset.mem_erase.mpr ⟨hab, haAct⟩) : Ta ⊆ Sab)
              refine walkChainT_wins ht R x pref hRem hr a haAct (by omega) true 0
                (fun Alg => HBaseT Alg ∧
                  ∀ q ∈ activeSet (stepConfig C (normalizeSched C γ1)), ConsistentT Alg C ⟨normalizeSched C γ1, q⟩ 1)
                (hFlipT a haAct true 0) ((List.finRange n).filter fun i => decide (i ∈ Sab))
                Ta haTa hTaSub hTaNe
                (fun Tab _ _ _ hEqTab => by
                  have hTabEq : Tab = Sab := hEqTab.trans hEndSab
                  intro hCeq' hPrefVal' Alg' ⟨⟨hB', hT1'⟩, hTab⟩ hRlog' hTlog' hSpec'
                  rw [hNorm1] at hT1'
                  refine walkChainT_wins ht R x pref hRem hr b hbAct (by omega) false 1
                    (fun Alg => HBaseT Alg ∧ ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tab)),
                      ConsistentT Alg C ⟨mkOneCrash C a Tab, q⟩ 0)
                    (hFlipT b hbAct false 1) (List.finRange n) (γ1 b ∩ activeSet C)
                    hbT1 Finset.inter_subset_right hT1ne
                    (fun Tb hbTb hTbSub hTbNe hEqTb => by
                      have hEndSba := walkEndFinset_insert_filter C b (Finset.erase_subset a _) hSbaNe
                        ((by rw [hEqTb, hEndB1, Finset.singleton_subset_iff]
                             exact Finset.mem_erase.mpr ⟨Ne.symm hab, hbAct⟩) : Tb ⊆ Sba)
                      exact walkChainT_wins ht R x pref hRem hr b hbAct (by omega) true 1
                        (fun Alg => HBaseT Alg ∧ ∀ q ∈ activeSet (stepConfig C (mkOneCrash C a Tab)),
                          ConsistentT Alg C ⟨mkOneCrash C a Tab, q⟩ 0)
                        (hFlipT b hbAct true 1) ((List.finRange n).filter fun i => decide (i ∈ Sba))
                        Tb hbTb hTbSub hTbNe
                        (fun Tba _ _ hTbaNe hEqTba _ _ Alg'' ⟨⟨_, hTab'⟩, hTba⟩ _ _ _ => by
                          rw [hEqTba, hEndSba] at hTba hTbaNe; rw [hTabEq] at hTab'
                          obtain ⟨q, hq⟩ := activeSet_sdiff_two_nonempty hCard a b
                          have hqS := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1
                          have hq1 : q ∈ activeSet (stepConfig C (mkOneCrash C a Sab)) := by
                            rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hSabNe]; exact Finset.mem_sdiff.mpr hqS
                          have hq2 : q ∈ activeSet (stepConfig C (mkOneCrash C b Sba)) := by
                            rw [activeSet_stepConfig, mkOneCrash_crashesIn hbAct hSbaNe]
                            exact Finset.mem_sdiff.mpr ⟨hqS.1, (Finset.mem_sdiff.mp hq).2⟩
                          exact contra_stepAgree_T (by decide : (0 : Fin 2) ≠ 1)
                            (stepConfig_symm_bridge_agree C haAct hbAct hab q hq) Alg''
                            (hTab' q hq1) (hTba q hq2)))
                    hCeq' hPrefVal' Alg' ⟨⟨hB', hTab⟩, hT1'⟩ hRlog' hTlog' hSpec'))
          hCeq hPrefVal Alg ⟨⟨hB, hT1⟩, hT0⟩ hRlog hTlog hSpec

/-- Lower bound on `(activeSet (stepConfig C σ)).card` from `1`-crash bound on `σ`. -/
theorem card_activeSet_stepConfig_ge {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {σ : OneRoundSched n} (hc : (σ.crashesIn C).card ≤ 1) :
    (activeSet C).card ≤ (activeSet (stepConfig C σ)).card + 1 := by
  rw [activeSet_stepConfig]
  have hPart := Finset.card_sdiff_add_card_eq_card
    (Finset.sdiff_subset : activeSet C \ σ.crashesIn C ⊆ activeSet C)
  have hEq : activeSet C \ (activeSet C \ σ.crashesIn C) = activeSet C ∩ σ.crashesIn C := by
    ext z; simp [Finset.mem_inter]
  rw [hEq] at hPart
  have hCap : (activeSet C ∩ σ.crashesIn C).card ≤ 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) hc
  omega

/-- Lower bound on `(activeSet (runSched C sched)).card` along a `1`-crash schedule. -/
theorem card_activeSet_runSched_ge {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {sched : List (OneRoundSched n)} (hV : ValidSched C 1 sched) :
    (activeSet C).card ≤ (activeSet (runSched C sched)).card + sched.length := by
  induction sched generalizing C with
  | nil => simp [runSched]
  | cons σ rest ih =>
    have h1 := card_activeSet_stepConfig_ge hV.2.1
    have h2 := ih hV.2.2
    simp only [runSched, List.length_cons]
    omega

/-- Appending one valid `1`-crash step preserves `ValidSched`. -/
theorem validSched_snoc {n : ℕ} {Val : Type} {C : SyncConfig n Val}
    {pref : List (OneRoundSched n)} {σ : OneRoundSched n}
    (hPref : ValidSched C 1 pref)
    (hσ : σ.Applicable (runSched C pref) ∧ (σ.crashesIn (runSched C pref)).card ≤ 1) :
    ValidSched C 1 (pref ++ [σ]) := by
  induction pref generalizing C with
  | nil => exact ⟨hσ.1, hσ.2, trivial⟩
  | cons s rest ih => exact ⟨hPref.1, hPref.2.1, ih hPref.2.2 hσ⟩

/-- `crashesIn` of `schedAlpha C' Q` when `2 ≤ n` equals `activeSet C' \ Q`. -/
theorem crashesIn_schedAlpha {n : ℕ} {Val : Type} (hn : 2 ≤ n)
    (C' : SyncConfig n Val) (Q : Finset (Fin n)) :
    (schedAlpha C' Q).crashesIn C' = activeSet C' \ Q := by
  ext i
  simp only [OneRoundSched.crashesIn, activeSet, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hi : (C' i).isSome
  · by_cases hiQ : i ∈ Q
    · simp [schedAlpha, hi, hiQ]
    · have hNe : ({i} : Finset (Fin n)) ≠ Finset.univ := fun hEq => by
        have hc := congrArg Finset.card hEq
        rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega
      simp [schedAlpha, hi, hiQ, hNe]
  · simp [hi]

/-- Unified round-`r + 1` crash coupling across insertion and erasure chain steps on
`Q = (activeSet C \ {a}) \ {ℓ}`. -/
theorem stepConfig_alpha_after_mkOneCrash_diff {n : ℕ} {Val : Type} (hn : 2 ≤ n)
    (C : SyncConfig n Val) {a ℓ : Fin n} {Tbef Tcur : Finset (Fin n)}
    (ha : a ∈ activeSet C) (hTne : Tbef ≠ Finset.univ) (hNe : Tcur ≠ Finset.univ)
    (addMode : Bool) (hEq : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ) :
    let Q := (activeSet C \ {a}) \ {ℓ}
    stepConfig (stepConfig C (mkOneCrash C a Tbef))
      (schedAlpha (stepConfig C (mkOneCrash C a Tbef)) Q) =
    stepConfig (stepConfig C (mkOneCrash C a Tcur))
      (schedAlpha (stepConfig C (mkOneCrash C a Tcur)) Q) := by
  dsimp only
  refine stepConfig_alpha_eq_of_agree hn ?_ ?_ (stepConfig_mkOneCrash_diff_agree C addMode hEq)
  · intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hTne]
    exact (Finset.mem_sdiff.mp hq).1
  · intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hNe]
    exact (Finset.mem_sdiff.mp hq).1

/-- Phase-`r` contradiction from round-`r + 1` coupling between two schedules lacking
`1 - m₁` and `1 - m₂` extensions. -/
theorem contra_coupled_R {n t : ℕ} (hn : 2 ≤ n) {r rem' : ℕ} (hRem : r + (rem' + 1) = t)
    {C : SyncConfig n (Fin 2)} {σ₁ σ₂ : OneRoundSched n} {Q : Finset (Fin n)}
    {m₁ m₂ : Fin 2} (hm : m₁ ≠ m₂)
    (hQ1 : Q ⊆ activeSet (stepConfig C σ₁))
    (hQ1c : (activeSet (stepConfig C σ₁) \ Q).card ≤ 1)
    (hQ2c : (activeSet (stepConfig C σ₂) \ Q).card ≤ 1)
    (hQne : Q.Nonempty)
    (hCouple : stepConfig (stepConfig C σ₁) (schedAlpha (stepConfig C σ₁) Q) =
      stepConfig (stepConfig C σ₂) (schedAlpha (stepConfig C σ₂) Q))
    (Alg : FullInfoAlgo n t (Fin 2))
    (hNo1 : ¬ ∃ τ p, PhaseRWitness Alg r C ⟨σ₁, 1, 1 - m₁⟩ τ p)
    (hNo2 : ¬ ∃ τ p, PhaseRWitness Alg r C ⟨σ₂, 1, 1 - m₂⟩ τ p) : False := by
  obtain ⟨q, hqQ⟩ := hQne
  let s1 := schedAlpha (stepConfig C σ₁) Q
  let s2 := schedAlpha (stepConfig C σ₂) Q
  let tail1 := extendFailFree (stepConfig C σ₁) s1 (rem' + 1)
  let tail2 := extendFailFree (stepConfig C σ₂) s2 (rem' + 1)
  have hAct1 : activeSet (stepConfig (stepConfig C σ₁) s1) = Q :=
    activeSet_stepConfig_alpha hn (stepConfig C σ₁) hQ1
  have hRep := runSched_replicate_failFree_valid (stepConfig (stepConfig C σ₁) s1) 1 rem'
  have hqAct : q ∈ activeSet (runSched (stepConfig C σ₁) tail1) := by
    change q ∈ activeSet (runSched (stepConfig (stepConfig C σ₁) s1) (List.replicate rem' _))
    rw [hRep.2, hAct1]; exact hqQ
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mem_activeSet_iff.mp hqAct)
  have hRunEq : runSched (stepConfig C σ₁) tail1 = runSched (stepConfig C σ₂) tail2 := by
    change runSched (stepConfig (stepConfig C σ₁) s1) (List.replicate rem' _) =
      runSched (stepConfig (stepConfig C σ₂) s2) (List.replicate rem' _)
    rw [hCouple]
  have hv2 : runSched (stepConfig C σ₂) tail2 q = some v := hRunEq ▸ hv
  have hLen1 : tail1.length = t - r := by rw [extendFailFree_length]; omega
  have hLen2 : tail2.length = t - r := by rw [extendFailFree_length]; omega
  have hVal1 : ValidSched (stepConfig C σ₁) 1 tail1 :=
    extendFailFree_valid (schedAlpha_applicable _ _) (by rw [crashesIn_schedAlpha hn]; exact hQ1c)
  have hVal2 : ValidSched (stepConfig C σ₂) 1 tail2 :=
    extendFailFree_valid (schedAlpha_applicable _ _) (by rw [crashesIn_schedAlpha hn]; exact hQ2c)
  rcases hDec : Alg.decide q v with ⟨mv, hmv⟩
  have hCases : Alg.decide q v = 1 - m₁ ∨ Alg.decide q v = 1 - m₂ := by
    rcases m₁ with ⟨v1, hv1⟩; rcases m₂ with ⟨v2, hv2'⟩
    have : v1 ≠ v2 := fun h => hm (Fin.ext h)
    omega
  rcases hCases with h1 | h2
  · exact hNo1 ⟨tail1, q, hLen1, hVal1, v, hv, h1⟩
  · exact hNo2 ⟨tail2, q, hLen2, hVal2, v, hv2, h2⟩

/-- Lifting `MidWins` across `.phaseRDone σ next`. -/
theorem phaseRDone_wins {n t : ℕ} (ht : 1 ≤ t) (R : ExtResponder n t 1 (Fin 2))
    (x : InitCfg n (Fin 2)) (pref : List (OneRoundSched n)) (r : ℕ) {rem' : ℕ}
    {C : SyncConfig n (Fin 2)} (hRem : r + (rem' + 1) = t) (hr : 1 ≤ r)
    (σ : OneRoundSched n) (hσ : σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1)
    {next : MidProver n (Fin 2) rem' (stepConfig C σ)}
    {H Hnext : FullInfoAlgo n t (Fin 2) → Prop}
    (hImplies : ∀ Alg, H Alg → Hnext Alg)
    (hNext : MidWins Hnext ht R x (pref ++ [σ]) (r + 1) (by omega) (by omega) next) :
    MidWins H ht R x pref r hRem hr (.phaseRDone σ next) := by
  intro hCeq hPrefVal Alg hH hRlog hTlog hSpec
  have hRunC : stepConfig C σ = runSched (initSyncCfg x) (pref ++ [σ]) := by
    rw [runSched_append, hCeq]; rfl
  have hPrefVal' : ValidSched (initSyncCfg x) 1 (pref ++ [σ]) :=
    validSched_snoc hPrefVal (by rw [← hCeq]; exact hσ)
  exact hNext hRunC hPrefVal' Alg (hImplies Alg hH) hRlog hTlog hSpec

/-- Single-phase non-recursive Phase-`r` step prover parameterized by its continuation `descend`. -/
def phaseRProverStep {n : ℕ} (rem' : ℕ)
    (descend : (C' : SyncConfig n (Fin 2)) →
      (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) rem' C')
    (C : SyncConfig n (Fin 2)) (w0 w1 : List (OneRoundSched n) × Fin n) :
    MidProver n (Fin 2) (rem' + 1) C :=
  let walkBiv (a : Fin n) := fun (T : Finset (Fin n)) (_ : a ∈ T) (_ : T ⊆ activeSet C)
      (_ : T ≠ Finset.univ) (w0' w1' : List (OneRoundSched n) × Fin n) =>
    MidProver.phaseRDone (mkOneCrash C a T) (descend (stepConfig C (mkOneCrash C a T)) w0' w1')
  let walkFlip (a : Fin n) (addMode : Bool) := fun (Tbef Tcur : Finset (Fin n)) (ℓ : Fin n)
      (_ : a ∈ Tbef) (_ : Tbef ⊆ activeSet C) (_ : Tbef ≠ Finset.univ)
      (_ : ℓ ∈ activeSet C) (_ : ℓ ≠ a)
      (_ : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ) (_ : Tcur ≠ Finset.univ) =>
    commitMid (rem' + 1) C (coupledSuffix C (mkOneCrash C a Tbef) ((activeSet C \ {a}) \ {ℓ}) rem')
  match w0.1, w1.1 with
  | γ0 :: τ0, γ1 :: τ1 =>
    let σ0 := normalizeSched C γ0
    let σ1 := normalizeSched C γ1
    probeR σ0
      (fun w0' w1' => .phaseRDone σ0 (descend (stepConfig C σ0) w0' w1'))
      (fun m0 _ =>
        if _ : m0 ≠ 0 then commitMid (rem' + 1) C (σ0 :: τ0)
        else probeR σ1
          (fun w0' w1' => .phaseRDone σ1 (descend (stepConfig C σ1) w0' w1'))
          (fun m1 _ =>
            if _ : m1 ≠ 1 then commitMid (rem' + 1) C (σ1 :: τ1)
            else if _ : ∃ c : Fin n, C c = none then
              probeR (schedFailFree C)
                (fun w0' w1' => .phaseRDone (schedFailFree C)
                  (descend (stepConfig C (schedFailFree C)) w0' w1'))
                (fun mα _ =>
                  let γPick := if mα = 0 then γ1 else γ0
                  let τPick := if mα = 0 then τ1 else τ0
                  let pPick := if mα = 0 then w1.2 else w0.2
                  if _ : (γPick.crashesIn C).card = 0 then
                    commitMid (rem' + 1) C (normalizeSched C γPick :: τPick)
                  else match findCrashedProc C γPick with
                  | none => abortMid (rem' + 1) C
                  | some a =>
                    if _ha : a ∈ activeSet C then
                      let T0 := γPick a ∩ activeSet C
                      if hT0 : a ∈ T0 ∧ T0 ≠ Finset.univ then
                        walkChainR a true (1 - mα) (walkBiv a) (walkFlip a true)
                          (fun _ _ _ _ _ => commitMid (rem' + 1) C
                            (coupledSuffix C (schedFailFree C) (activeSet C \ {a}) rem'))
                          T0 hT0.1 Finset.inter_subset_right hT0.2 (τPick, pPick)
                          ((List.finRange n).filter fun i => decide (i ∈ activeSet C))
                      else abortMid (rem' + 1) C
                    else abortMid (rem' + 1) C)
            else
              match findCrashedProc C γ0, findCrashedProc C γ1 with
              | some a, some b =>
                if _hAb : a ∈ activeSet C ∧ b ∈ activeSet C then
                  let T0 := γ0 a ∩ activeSet C
                  let T1 := γ1 b ∩ activeSet C
                  if hT : a ∈ T0 ∧ T0 ≠ Finset.univ ∧ b ∈ T1 ∧ T1 ≠ Finset.univ then
                    walkChainR a false 0 (walkBiv a) (walkFlip a false)
                      (fun Ta haTa hTaSub hTaNe wTa =>
                        if _ : a = b then
                          walkChainR b false 1 (walkBiv b) (walkFlip b false)
                            (fun _ _ _ _ _ => commitMid (rem' + 1) C
                              (coupledSuffix C (mkOneCrash C a {a}) (activeSet C \ {a}) rem'))
                            T1 hT.2.2.1 Finset.inter_subset_right hT.2.2.2 (τ1, w1.2)
                            (List.finRange n)
                        else
                          let Sab := (activeSet C).erase b
                          let Sba := (activeSet C).erase a
                          walkChainR a true 0 (walkBiv a) (walkFlip a true)
                            (fun _ _ _ _ _ =>
                              walkChainR b false 1 (walkBiv b) (walkFlip b false)
                                (fun Tb hbTb hTbSub hTbNe wTb =>
                                  walkChainR b true 1 (walkBiv b) (walkFlip b true)
                                    (fun _ _ _ _ _ => commitMid (rem' + 1) C (coupledSuffix C
                                      (mkOneCrash C a Sab) ((activeSet C \ {a}) \ {b}) rem'))
                                    Tb hbTb hTbSub hTbNe wTb
                                    ((List.finRange n).filter fun i => decide (i ∈ Sba)))
                                T1 hT.2.2.1 Finset.inter_subset_right hT.2.2.2 (τ1, w1.2)
                                (List.finRange n))
                            Ta haTa hTaSub hTaNe wTa
                            ((List.finRange n).filter fun i => decide (i ∈ Sab)))
                      T0 hT.1 Finset.inter_subset_right hT.2.1 (τ0, w0.2) (List.finRange n)
                  else abortMid (rem' + 1) C
                else abortMid (rem' + 1) C
              | _, _ => abortMid (rem' + 1) C))
  | _, _ => abortMid (rem' + 1) C

/-- Bound `(S \ ((S' \ {a}) \ {ℓ})).card ≤ 1` when `S ⊆ S' \ {a}` (e.g. `activeSet (mkOneCrash C a T)`). -/
private theorem card_sdiff_erase2_le {n : ℕ} (A B : Finset (Fin n)) (ℓ : Fin n)
    (hSub : A ⊆ B) : (A \ (B \ {ℓ})).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_singleton ℓ).le
  intro z hz; simp only [Finset.mem_sdiff, Finset.mem_singleton] at hz ⊢
  by_contra hzℓ; exact hz.2 ⟨hSub hz.1, hzℓ⟩

private theorem norm_crash_exists {n : ℕ} {Val : Type} {C : SyncConfig n Val} {γ : OneRoundSched n}
    (hγ : γ.Applicable C) (h1c : (∃ c, C c = none) ∨ (γ.crashesIn C).card = 1) :
    ∃ c, stepConfig C (normalizeSched C γ) c = none := by
  rcases h1c with ⟨c, hc⟩ | hCard1
  · exact ⟨c, by simp [stepConfig, hc]⟩
  · have hPos : 0 < ((normalizeSched C γ).crashesIn C).card := by
      rw [(normalizeSched_props hγ).2]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hPos
    exact ⟨c, stepConfig_eq_none_of_crashesIn hc⟩

private theorem activeSet_erase_nonempty {n : ℕ} {Val : Type} {C : SyncConfig n Val}
    (hCard : 2 ≤ (activeSet C).card) {a : Fin n} (ha : a ∈ activeSet C) :
    (activeSet C \ {a}).Nonempty := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr ha)
  simp only [Finset.card_singleton] at this; exact Finset.card_pos.mp (by omega)

/-- Phase-`r` contradiction across any single-step flip in `walkChainR`. -/
theorem contra_flip_R {n t : ℕ} {r rem' : ℕ} (hRem : r + (rem' + 1) = t)
    {C : SyncConfig n (Fin 2)} (hCard : 3 ≤ (activeSet C).card)
    {a ℓ : Fin n} (haAct : a ∈ activeSet C) (_hℓ : ℓ ∈ activeSet C) (_hℓa : ℓ ≠ a)
    {Tbef Tcur : Finset (Fin n)} (hTbNe : Tbef ≠ Finset.univ) (hNe : Tcur ≠ Finset.univ)
    (addMode : Bool) (hEq : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ)
    (m0 : Fin 2) (Alg : FullInfoAlgo n t (Fin 2))
    (hNo1 : ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tbef, 1, 1 - m0⟩ τ p)
    (hNo2 : ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tcur, 1, m0⟩ τ p) : False := by
  have hn : 2 ≤ n := by
    have := (activeSet C).card_le_univ; rw [Fintype.card_fin] at this; omega
  have hSdiffCard : ∀ T : Finset (Fin n), T ≠ Finset.univ →
      (activeSet (stepConfig C (mkOneCrash C a T)) \ ((activeSet C \ {a}) \ {ℓ})).card ≤ 1 := fun T hTne => by
    rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hTne]
    exact card_sdiff_erase2_le _ _ ℓ Finset.Subset.rfl
  have hQ1 : (activeSet C \ {a}) \ {ℓ} ⊆ activeSet (stepConfig C (mkOneCrash C a Tbef)) := by
    intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hTbNe]
    exact (Finset.mem_sdiff.mp hq).1
  have hmNe : m0 ≠ 1 - m0 := by
    rcases m0 with ⟨mv, hmv⟩; intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hNo2' : ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tcur, 1, 1 - (1 - m0)⟩ τ p := by
    have hId := (by decide : ∀ u : Fin 2, 1 - (1 - u) = u) m0
    simpa only [hId] using hNo2
  exact contra_coupled_R hn hRem hmNe hQ1 (hSdiffCard Tbef hTbNe) (hSdiffCard Tcur hNe)
    (activeSet_sdiff_two_nonempty hCard a ℓ)
    (stepConfig_alpha_after_mkOneCrash_diff hn C haAct hTbNe hNe addMode hEq) Alg hNo1 hNo2'

private theorem witness_of_head_norm {n t r rem' : ℕ} (hRem : r + (rem' + 1) = t)
    {C : SyncConfig n (Fin 2)} (γ : OneRoundSched n) (τ : List (OneRoundSched n)) (p : Fin n)
    (m : Fin 2) (Alg : FullInfoAlgo n t (Fin 2))
    (hV : ValidSched C 1 (γ :: τ)) (hLen : (γ :: τ).length = rem' + 2)
    (hRun : ∃ v, runSched C (γ :: τ) p = some v ∧ Alg.decide p v = m) :
    PhaseRWitness Alg r C ⟨normalizeSched C γ, 1, m⟩ τ p := by
  refine ⟨by simp at hLen; omega, by rw [stepConfig_normalizeSched]; exact hV.2.2, ?_⟩
  simpa [runSched, stepConfig_normalizeSched] using hRun

/-- Validity of `phaseRProverStep`. -/
theorem phaseRProverStep_valid {n : ℕ} (rem' : ℕ)
    {descend : (C' : SyncConfig n (Fin 2)) →
      (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) rem' C'}
    (hDesc : ∀ C' w0' w1',
      ValidSched C' 1 w0'.1 → w0'.1.length = rem' + 1 →
      ValidSched C' 1 w1'.1 → w1'.1.length = rem' + 1 →
      (∃ c, C' c = none) → rem' + 3 ≤ (activeSet C').card →
      (descend C' w0' w1').Valid 1)
    {C : SyncConfig n (Fin 2)} (hCard : rem' + 4 ≤ (activeSet C).card)
    {w0 w1 : List (OneRoundSched n) × Fin n}
    (h0 : ValidSched C 1 w0.1 ∧ w0.1.length = rem' + 2)
    (h1 : ValidSched C 1 w1.1 ∧ w1.1.length = rem' + 2)
    (hC : (∃ c, C c = none) ∨ ∀ γ0 τ0 γ1 τ1, w0.1 = γ0 :: τ0 → w1.1 = γ1 :: τ1 →
      (γ0.crashesIn C).card = 1 ∧ (γ1.crashesIn C).card = 1) :
    (phaseRProverStep rem' descend C w0 w1).Valid 1 := by
  have hn : 2 ≤ n := by
    have := (activeSet C).card_le_univ; rw [Fintype.card_fin] at this; omega
  dsimp only [phaseRProverStep]
  rcases hW0 : w0.1 with _ | ⟨γ0, τ0⟩; · exact abortMid_valid (rem' + 1) C
  rcases hW1 : w1.1 with _ | ⟨γ1, τ1⟩; · exact abortMid_valid (rem' + 1) C
  rw [hW0] at h0; rw [hW1] at h1
  have hG0 : γ0.Applicable C ∧ (γ0.crashesIn C).card ≤ 1 := ⟨h0.1.1, h0.1.2.1⟩
  have hG1 : γ1.Applicable C ∧ (γ1.crashesIn C).card ≤ 1 := ⟨h1.1.1, h1.1.2.1⟩
  have hN0 := normalizeSched_props hG0.1
  have hN1 := normalizeSched_props hG1.1
  have hN0v : (normalizeSched C γ0).Applicable C ∧ ((normalizeSched C γ0).crashesIn C).card ≤ 1 :=
    ⟨hN0.1, by rw [hN0.2]; exact hG0.2⟩
  have hN1v : (normalizeSched C γ1).Applicable C ∧ ((normalizeSched C γ1).crashesIn C).card ≤ 1 :=
    ⟨hN1.1, by rw [hN1.2]; exact hG1.2⟩
  have hDescStep : ∀ {σ : OneRoundSched n} (hσ : σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1)
      (hC' : ∃ c, stepConfig C σ c = none) {w0' w1' : List (OneRoundSched n) × Fin n}
      (hw0' : PhaseRStruct (rem' + 1) C σ 1 w0'.1 w0'.2)
      (hw1' : PhaseRStruct (rem' + 1) C σ 1 w1'.1 w1'.2),
      (MidProver.phaseRDone σ (descend (stepConfig C σ) w0' w1') :
        MidProver n (Fin 2) (rem' + 1) C).Valid 1 := fun {σ} hσ hC' {w0' w1'} hw0' hw1' =>
    ⟨hσ.1, hσ.2, hDesc _ _ _ hw0'.2.1 hw0'.1 hw1'.2.1 hw1'.1 hC'
      (by have := card_activeSet_stepConfig_ge hσ.2; omega)⟩
  have hNormVal : ∀ {γ τ} (hγ : γ.Applicable C ∧ (γ.crashesIn C).card ≤ 1)
      (hV : ValidSched C 1 (γ :: τ)) (hLen : (γ :: τ).length = rem' + 2),
      (commitMid (rem' + 1) C (normalizeSched C γ :: τ)).Valid 1 := fun {γ τ} hγ hV hLen =>
    commitMid_valid (rem' + 1) C _ hLen
      ⟨(normalizeSched_props hγ.1).1, by rw [(normalizeSched_props hγ.1).2]; exact hγ.2,
        by rw [stepConfig_normalizeSched]; exact hV.2.2⟩
  have hC0 : (∃ c, C c = none) ∨ (γ0.crashesIn C).card = 1 := hC.imp id fun h => (h _ _ _ _ hW0 hW1).1
  have hC1 : (∃ c, C c = none) ∨ (γ1.crashesIn C).card = 1 := hC.imp id fun h => (h _ _ _ _ hW0 hW1).2
  have hCoupVal : ∀ {σ : OneRoundSched n} {Q : Finset (Fin n)},
      σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1 →
      (activeSet (stepConfig C σ) \ Q).card ≤ 1 →
      (commitMid (rem' + 1) C (coupledSuffix C σ Q rem')).Valid 1 := fun hσ hQc =>
    commitMid_valid (rem' + 1) C _ (coupledSuffix_length _ _ _ _) (coupledSuffix_valid hn C _ _ rem' hσ hQc)
  have hSdiffCard : ∀ (a ℓ : Fin n) {T : Finset (Fin n)}, a ∈ activeSet C → T ≠ Finset.univ →
      (activeSet (stepConfig C (mkOneCrash C a T)) \ ((activeSet C \ {a}) \ {ℓ})).card ≤ 1 := fun a ℓ T ha hTne => by
    rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hTne]; exact card_sdiff_erase2_le _ _ ℓ Finset.Subset.rfl
  have hWalkFlipVal : ∀ (a : Fin n) (ha : a ∈ activeSet C) (addMode : Bool)
      Tbef (Tcur : Finset (Fin n)) ℓ (_ : a ∈ Tbef) (_ : Tbef ⊆ activeSet C)
      (hTbNe : Tbef ≠ Finset.univ) (_ : ℓ ∈ activeSet C) (_ : ℓ ≠ a)
      (_ : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ) (_ : Tcur ≠ Finset.univ),
      (commitMid (rem' + 1) C (coupledSuffix C (mkOneCrash C a Tbef)
        ((activeSet C \ {a}) \ {ℓ}) rem')).Valid 1 := fun a ha _ Tbef _ ℓ haTb _ hTbNe _ _ _ _ =>
    hCoupVal ⟨mkOneCrash_applicable ha haTb, by rw [mkOneCrash_crashesIn ha hTbNe]; simp⟩
      (hSdiffCard a ℓ ha hTbNe)
  have hWalkBivVal : ∀ (a : Fin n) (ha : a ∈ activeSet C) (T : Finset (Fin n))
      (haT : a ∈ T) (_ : T ⊆ activeSet C) (hTne : T ≠ Finset.univ) w0' w1',
      PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w0'.1 w0'.2 →
      PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w1'.1 w1'.2 →
      (MidProver.phaseRDone (mkOneCrash C a T)
        (descend (stepConfig C (mkOneCrash C a T)) w0' w1') :
        MidProver n (Fin 2) (rem' + 1) C).Valid 1 := fun a ha T haT _ hTne _ _ hw0' hw1' =>
    hDescStep ⟨mkOneCrash_applicable ha haT, by rw [mkOneCrash_crashesIn ha hTne]; simp⟩
      ⟨a, stepConfig_eq_none_of_crashesIn (by rw [mkOneCrash_crashesIn ha hTne]; simp)⟩ hw0' hw1'
  apply probeR_valid hN0v
  · intro w0' w1' hw0' hw1'; exact hDescStep hN0v (norm_crash_exists hG0.1 hC0) hw0' hw1'
  · intro m0 _ _
    by_cases hm0 : m0 ≠ 0
    · rw [dite_eq_left_of_eq_true (eq_true hm0)]; exact hNormVal hG0 h0.1 h0.2
    · rw [dite_eq_right_of_eq_false (eq_false hm0)]
      apply probeR_valid hN1v
      · intro w0' w1' hw0' hw1'; exact hDescStep hN1v (norm_crash_exists hG1.1 hC1) hw0' hw1'
      · intro m1 _ _
        by_cases hm1 : m1 ≠ 1
        · rw [dite_eq_left_of_eq_true (eq_true hm1)]; exact hNormVal hG1 h1.1 h1.2
        · rw [dite_eq_right_of_eq_false (eq_false hm1)]
          by_cases hCrash : ∃ c : Fin n, C c = none
          · rw [dite_eq_left_of_eq_true (eq_true hCrash)]
            obtain ⟨c, hc⟩ := hCrash
            have hFFv : (schedFailFree C).Applicable C ∧ ((schedFailFree C).crashesIn C).card ≤ 1 :=
              ⟨schedFailFree_applicable C, by rw [schedFailFree_crashesIn, Finset.card_empty]; omega⟩
            apply probeR_valid hFFv
            · intro w0' w1' hw0' hw1'
              exact hDescStep hFFv ⟨c, by simp [stepConfig, hc]⟩ hw0' hw1'
            · intro mα _ _
              set γPick := if mα = 0 then γ1 else γ0
              by_cases hZero : (γPick.crashesIn C).card = 0
              · rw [dite_eq_left_of_eq_true (eq_true hZero)]
                by_cases hmα : mα = 0
                · simp only [hmα, ↓reduceIte]; exact hNormVal hG1 h1.1 h1.2
                · simp only [hmα, ↓reduceIte]; exact hNormVal hG0 h0.1 h0.2
              · rw [dite_eq_right_of_eq_false (eq_false hZero)]
                cases findCrashedProc C γPick with
                | none => exact abortMid_valid (rem' + 1) C
                | some a =>
                  dsimp only
                  by_cases ha : a ∈ activeSet C
                  · rw [dite_eq_left_of_eq_true (eq_true ha)]
                    by_cases hT0 : a ∈ γPick a ∩ activeSet C ∧ γPick a ∩ activeSet C ≠ Finset.univ
                    · rw [dite_eq_left_of_eq_true (eq_true hT0)]
                      refine walkChainR_valid a ha true (1 - mα) (hWalkBivVal a ha)
                        (hWalkFlipVal a ha true) (fun _ _ _ _ _ => ?_) _ _ _ _ _ _
                      exact hCoupVal hFFv (by
                        rw [activeSet_stepConfig_failFree]; refine le_trans (Finset.card_le_card ?_)
                          (Finset.card_singleton a).le
                        intro z hz; simp only [Finset.mem_sdiff, Finset.mem_singleton] at hz ⊢
                        by_contra hza; exact hz.2 ⟨hz.1, hza⟩)
                    · rw [dite_eq_right_of_eq_false (eq_false hT0)]; exact abortMid_valid (rem' + 1) C
                  · rw [dite_eq_right_of_eq_false (eq_false ha)]; exact abortMid_valid (rem' + 1) C
          · rw [dite_eq_right_of_eq_false (eq_false hCrash)]
            cases findCrashedProc C γ0 with | none => exact abortMid_valid (rem' + 1) C | some a =>
            cases findCrashedProc C γ1 with | none => exact abortMid_valid (rem' + 1) C | some b =>
              dsimp only
              by_cases hAb : a ∈ activeSet C ∧ b ∈ activeSet C
              · rw [dite_eq_left_of_eq_true (eq_true hAb)]
                by_cases hT : a ∈ γ0 a ∩ activeSet C ∧ γ0 a ∩ activeSet C ≠ Finset.univ ∧
                    b ∈ γ1 b ∩ activeSet C ∧ γ1 b ∩ activeSet C ≠ Finset.univ
                · rw [dite_eq_left_of_eq_true (eq_true hT)]
                  refine walkChainR_valid a hAb.1 false 0 (hWalkBivVal a hAb.1)
                    (hWalkFlipVal a hAb.1 false) (fun Ta haTa _ hTaNe _ => ?_) _ _ _ _ _ _
                  by_cases hab : a = b
                  · rw [dite_eq_left_of_eq_true (eq_true hab)]
                    refine walkChainR_valid b hAb.2 false 1 (hWalkBivVal b hAb.2)
                      (hWalkFlipVal b hAb.2 false) (fun _ _ _ _ _ => ?_) _ _ _ _ _ _
                    have hSne : ({a} : Finset (Fin n)) ≠ Finset.univ := fun hU => by
                      have := congrArg Finset.card hU
                      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this; omega
                    exact hCoupVal ⟨mkOneCrash_applicable hAb.1 (Finset.mem_singleton_self a),
                      by rw [mkOneCrash_crashesIn hAb.1 hSne]; simp⟩ (by
                        rw [activeSet_stepConfig, mkOneCrash_crashesIn hAb.1 hSne,
                          Finset.sdiff_self, Finset.card_empty]; omega)
                  · rw [dite_eq_right_of_eq_false (eq_false hab)]
                    refine walkChainR_valid a hAb.1 true 0 (hWalkBivVal a hAb.1)
                      (hWalkFlipVal a hAb.1 true) (fun _ _ _ _ _ => ?_) _ _ _ _ _ _
                    refine walkChainR_valid b hAb.2 false 1 (hWalkBivVal b hAb.2)
                      (hWalkFlipVal b hAb.2 false) (fun Tb hbTb _ hTbNe _ => ?_) _ _ _ _ _ _
                    refine walkChainR_valid b hAb.2 true 1 (hWalkBivVal b hAb.2)
                      (hWalkFlipVal b hAb.2 true) (fun _ _ _ _ _ => ?_) _ _ _ _ _ _
                    have hSabNe : (activeSet C).erase b ≠ Finset.univ := fun hU =>
                      (Finset.mem_erase.mp (hU ▸ Finset.mem_univ b)).1 rfl
                    exact hCoupVal ⟨mkOneCrash_applicable hAb.1 (Finset.mem_erase.mpr ⟨hab, hAb.1⟩),
                      by rw [mkOneCrash_crashesIn hAb.1 hSabNe]; simp⟩ (hSdiffCard a b hAb.1 hSabNe)
                · rw [dite_eq_right_of_eq_false (eq_false hT)]; exact abortMid_valid (rem' + 1) C
              · rw [dite_eq_right_of_eq_false (eq_false hAb)]; exact abortMid_valid (rem' + 1) C

/-- Winning preservation for `phaseRProverStep`. -/
theorem phaseRProverStep_wins {n t : ℕ} (ht : 1 ≤ t)
    (R : ExtResponder n t 1 (Fin 2)) (x : InitCfg n (Fin 2))
    (pref : List (OneRoundSched n)) (r rem' : ℕ) {C : SyncConfig n (Fin 2)}
    (hRem : r + (rem' + 1) = t) (hr : 1 ≤ r) (hCard : rem' + 4 ≤ (activeSet C).card)
    {descend : (C' : SyncConfig n (Fin 2)) →
      (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      MidProver n (Fin 2) rem' C'}
    (hDesc : ∀ (σ : OneRoundSched n) (w0' w1' : List (OneRoundSched n) × Fin n),
      σ.Applicable C → (σ.crashesIn C).card ≤ 1 → (∃ c, stepConfig C σ c = none) →
      ValidSched (stepConfig C σ) 1 w0'.1 → w0'.1.length = rem' + 1 →
      ValidSched (stepConfig C σ) 1 w1'.1 → w1'.1.length = rem' + 1 →
      rem' + 3 ≤ (activeSet (stepConfig C σ)).card →
      MidWins (fun Alg =>
        (∃ v0, runSched (stepConfig C σ) w0'.1 w0'.2 = some v0 ∧ Alg.decide w0'.2 v0 = 0) ∧
        (∃ v1, runSched (stepConfig C σ) w1'.1 w1'.2 = some v1 ∧ Alg.decide w1'.2 v1 = 1))
        ht R x (pref ++ [σ]) (r + 1) (by omega) (by omega) (descend (stepConfig C σ) w0' w1'))
    (w0 w1 : List (OneRoundSched n) × Fin n)
    (h0 : ValidSched C 1 w0.1 ∧ w0.1.length = rem' + 2)
    (h1 : ValidSched C 1 w1.1 ∧ w1.1.length = rem' + 2)
    (hC : (∃ c, C c = none) ∨ ∀ γ0 τ0 γ1 τ1, w0.1 = γ0 :: τ0 → w1.1 = γ1 :: τ1 →
      (γ0.crashesIn C).card = 1 ∧ (γ1.crashesIn C).card = 1) :
    MidWins (fun Alg =>
      (∃ v0, runSched C w0.1 w0.2 = some v0 ∧ Alg.decide w0.2 v0 = 0) ∧
      (∃ v1, runSched C w1.1 w1.2 = some v1 ∧ Alg.decide w1.2 v1 = 1))
      ht R x pref r hRem hr (phaseRProverStep rem' descend C w0 w1) := by
  have hn : 2 ≤ n := by
    have := (activeSet C).card_le_univ; rw [Fintype.card_fin] at this; omega
  dsimp only [phaseRProverStep]
  rcases hW0 : w0.1 with _ | ⟨γ0, τ0⟩; · simp [hW0] at h0
  rcases hW1 : w1.1 with _ | ⟨γ1, τ1⟩; · simp [hW1] at h1
  rw [hW0] at h0; rw [hW1] at h1
  have hG0 : γ0.Applicable C ∧ (γ0.crashesIn C).card ≤ 1 := ⟨h0.1.1, h0.1.2.1⟩
  have hG1 : γ1.Applicable C ∧ (γ1.crashesIn C).card ≤ 1 := ⟨h1.1.1, h1.1.2.1⟩
  have hN0 := normalizeSched_props hG0.1
  have hN1 := normalizeSched_props hG1.1
  have hN0v : (normalizeSched C γ0).Applicable C ∧ ((normalizeSched C γ0).crashesIn C).card ≤ 1 :=
    ⟨hN0.1, by rw [hN0.2]; exact hG0.2⟩
  have hN1v : (normalizeSched C γ1).Applicable C ∧ ((normalizeSched C γ1).crashesIn C).card ≤ 1 :=
    ⟨hN1.1, by rw [hN1.2]; exact hG1.2⟩
  have hDescWins : ∀ {σ : OneRoundSched n} (hσ : σ.Applicable C ∧ (σ.crashesIn C).card ≤ 1)
      (hC' : ∃ c, stepConfig C σ c = none) {w0' w1' : List (OneRoundSched n) × Fin n}
      (hw0' : PhaseRStruct (rem' + 1) C σ 1 w0'.1 w0'.2)
      (hw1' : PhaseRStruct (rem' + 1) C σ 1 w1'.1 w1'.2)
      {Hbase : FullInfoAlgo n t (Fin 2) → Prop},
      MidWins (fun Alg => Hbase Alg ∧
        PhaseRWitness Alg r C ⟨σ, 1, 0⟩ w0'.1 w0'.2 ∧
        PhaseRWitness Alg r C ⟨σ, 1, 1⟩ w1'.1 w1'.2)
        ht R x pref r hRem hr (.phaseRDone σ (descend (stepConfig C σ) w0' w1')) :=
    fun {σ} hσ hC' {w0' w1'} hw0' hw1' {Hbase} =>
      phaseRDone_wins ht R x pref r hRem hr σ hσ (fun _ h => ⟨h.2.1.2.2, h.2.2.2.2⟩)
        (hDesc σ w0' w1' hσ.1 hσ.2 hC' hw0'.2.1 hw0'.1 hw1'.2.1 hw1'.1
          (by have := card_activeSet_stepConfig_ge hσ.2; omega))
  have hActNon : ∀ {σ : OneRoundSched n}, (σ.crashesIn C).card ≤ 1 →
      (activeSet (stepConfig C σ)).Nonempty := fun {σ} hc => by
    have := card_activeSet_stepConfig_ge hc; exact Finset.card_pos.mp (by omega)
  have hC0 : (∃ c, C c = none) ∨ (γ0.crashesIn C).card = 1 := hC.imp id fun h => (h _ _ _ _ hW0 hW1).1
  have hC1 : (∃ c, C c = none) ∨ (γ1.crashesIn C).card = 1 := hC.imp id fun h => (h _ _ _ _ hW0 hW1).2
  have hSdiffCard : ∀ (a ℓ : Fin n) {T : Finset (Fin n)}, a ∈ activeSet C → T ≠ Finset.univ →
      (activeSet (stepConfig C (mkOneCrash C a T)) \ ((activeSet C \ {a}) \ {ℓ})).card ≤ 1 := fun a ℓ T ha hTne => by
    rw [activeSet_stepConfig, mkOneCrash_crashesIn ha hTne]; exact card_sdiff_erase2_le _ _ ℓ Finset.Subset.rfl
  let HBase : FullInfoAlgo n t (Fin 2) → Prop := fun Alg =>
    (∃ v0, runSched C (γ0 :: τ0) w0.2 = some v0 ∧ Alg.decide w0.2 v0 = 0) ∧
    (∃ v1, runSched C (γ1 :: τ1) w1.2 = some v1 ∧ Alg.decide w1.2 v1 = 1)
  have hFlipR : ∀ {Hextra : FullInfoAlgo n t (Fin 2) → Prop} (a : Fin n) (ha : a ∈ activeSet C)
      (addMode : Bool) (m0 : Fin 2) Tbef Tcur ℓ
      (_ : a ∈ Tbef) (_ : Tbef ⊆ activeSet C) (hTbNe : Tbef ≠ Finset.univ)
      (hℓ : ℓ ∈ activeSet C) (hℓa : ℓ ≠ a)
      (hEq : Tcur = if addMode then insert ℓ Tbef else Tbef.erase ℓ) (hNe : Tcur ≠ Finset.univ),
      MidWins (fun Alg => Hextra Alg ∧
        (¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tbef, 1, 1 - m0⟩ τ p) ∧
        (¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tcur, 1, m0⟩ τ p))
        ht R x pref r hRem hr (commitMid (rem' + 1) C (coupledSuffix C
          (mkOneCrash C a Tbef) ((activeSet C \ {a}) \ {ℓ}) rem')) :=
    fun a ha addMode m0 _ _ _ _ _ hTbNe hℓ hℓa hEq hNe =>
      commitMid_wins ht R x pref r hRem hr _ (coupledSuffix_length _ _ _ _)
        fun Alg' ⟨_, hNo1, hNo2⟩ _ =>
          contra_flip_R hRem (by omega) ha hℓ hℓa hTbNe hNe addMode hEq m0 Alg' hNo1 hNo2
  have hWalkBivWins : ∀ (a : Fin n) (ha : a ∈ activeSet C) {Hbase : FullInfoAlgo n t (Fin 2) → Prop}
      (T : Finset (Fin n)) (haT : a ∈ T) (_ : T ⊆ activeSet C) (hTne : T ≠ Finset.univ)
      w0' w1' (hw0' : PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w0'.1 w0'.2)
      (hw1' : PhaseRStruct (rem' + 1) C (mkOneCrash C a T) 1 w1'.1 w1'.2),
      MidWins (fun Alg => Hbase Alg ∧
        PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, 0⟩ w0'.1 w0'.2 ∧
        PhaseRWitness Alg r C ⟨mkOneCrash C a T, 1, 1⟩ w1'.1 w1'.2)
        ht R x pref r hRem hr (.phaseRDone (mkOneCrash C a T)
          (descend (stepConfig C (mkOneCrash C a T)) w0' w1')) :=
    fun a ha {_} T haT _ hTne _ _ hw0' hw1' =>
      hDescWins ⟨mkOneCrash_applicable ha haT, by rw [mkOneCrash_crashesIn ha hTne]; simp⟩
        ⟨a, stepConfig_eq_none_of_crashesIn (by rw [mkOneCrash_crashesIn ha hTne]; simp)⟩ hw0' hw1'
  have hNormWit : ∀ (γ : OneRoundSched n) (τ : List (OneRoundSched n)) (p : Fin n) (m : Fin 2)
      (Alg : FullInfoAlgo n t (Fin 2)), ValidSched C 1 (γ :: τ) → (γ :: τ).length = rem' + 2 →
      (∃ v, runSched C (γ :: τ) p = some v ∧ Alg.decide p v = m) →
      PhaseRWitness Alg r C ⟨normalizeSched C γ, 1, m⟩ τ p := fun γ τ p m Alg hv hl hr' =>
    witness_of_head_norm hRem γ τ p m Alg hv hl hr'
  have hPickWit : ∀ Alg (hBase : HBase Alg) (mα : Fin 2),
      PhaseRWitness Alg r C ⟨normalizeSched C (if mα = 0 then γ1 else γ0), 1, 1 - mα⟩
        (if mα = 0 then τ1 else τ0) (if mα = 0 then w1.2 else w0.2) := fun Alg hBase mα => by
    by_cases hm : mα = 0
    · simp only [hm, ↓reduceIte]; exact hNormWit γ1 τ1 w1.2 (1 - (0 : Fin 2)) Alg h1.1 h1.2 hBase.2
    · have h1m : 1 - mα = 0 := (by decide : ∀ u : Fin 2, u ≠ 0 → 1 - u = 0) mα hm
      simp only [hm, ↓reduceIte, h1m]; exact hNormWit γ0 τ0 w0.2 0 Alg h0.1 h0.2 hBase.1
  apply probeR_wins ht R x pref r hRem hr (normalizeSched C γ0) hN0v (hActNon hN0v.2)
  · intro w0' w1' hw0' hw1'; exact hDescWins hN0v (norm_crash_exists hG0.1 hC0) hw0' hw1'
  · intro m0 _ _
    by_cases hm0 : m0 ≠ 0
    · rw [dite_eq_left_of_eq_true (eq_true hm0)]
      refine commitMid_wins ht R x pref r hRem hr _ h0.2 fun Alg ⟨⟨hR0, _⟩, _, hNo⟩ _ => ?_
      have h0e : 1 - m0 = 0 := (by decide : ∀ u : Fin 2, u ≠ 0 → 1 - u = 0) m0 hm0
      rw [h0e] at hNo; exact hNo ⟨τ0, w0.2, hNormWit γ0 τ0 w0.2 0 Alg h0.1 h0.2 hR0⟩
    · rw [dite_eq_right_of_eq_false (eq_false hm0)]
      have hm0' : m0 = 0 := not_ne_iff.mp hm0; subst hm0'
      apply probeR_wins ht R x pref r hRem hr (normalizeSched C γ1) hN1v (hActNon hN1v.2)
      · intro w0' w1' hw0' hw1'; exact hDescWins hN1v (norm_crash_exists hG1.1 hC1) hw0' hw1'
      · intro m1 _ _
        by_cases hm1 : m1 ≠ 1
        · rw [dite_eq_left_of_eq_true (eq_true hm1)]
          refine commitMid_wins ht R x pref r hRem hr _ h1.2 fun Alg ⟨⟨⟨_, hR1⟩, _⟩, _, hNo⟩ _ => ?_
          have h1e : 1 - m1 = 1 := (by decide : ∀ u : Fin 2, u ≠ 1 → 1 - u = 1) m1 hm1
          rw [h1e] at hNo; exact hNo ⟨τ1, w1.2, hNormWit γ1 τ1 w1.2 1 Alg h1.1 h1.2 hR1⟩
        · rw [dite_eq_right_of_eq_false (eq_false hm1)]
          have hm1' : m1 = 1 := not_ne_iff.mp hm1; subst hm1'
          by_cases hCrash : ∃ c : Fin n, C c = none
          · rw [dite_eq_left_of_eq_true (eq_true hCrash)]; obtain ⟨c, hc⟩ := hCrash
            have hFFv : (schedFailFree C).Applicable C ∧ ((schedFailFree C).crashesIn C).card ≤ 1 :=
              ⟨schedFailFree_applicable C, by rw [schedFailFree_crashesIn, Finset.card_empty]; omega⟩
            apply probeR_wins ht R x pref r hRem hr (schedFailFree C) hFFv (hActNon hFFv.2)
            · intro w0' w1' hw0' hw1'; exact hDescWins hFFv ⟨c, by simp [stepConfig, hc]⟩ hw0' hw1'
            · intro mα _ _
              set γPick := if mα = 0 then γ1 else γ0
              set τPick := if mα = 0 then τ1 else τ0; set pPick := if mα = 0 then w1.2 else w0.2
              have hGPick : γPick.Applicable C ∧ (γPick.crashesIn C).card ≤ 1 := by
                by_cases hm : mα = 0 <;> simp [γPick, hm, hG0, hG1]
              by_cases hZero : (γPick.crashesIn C).card = 0
              · rw [dite_eq_left_of_eq_true (eq_true hZero)]
                have hLenP : (normalizeSched C γPick :: τPick).length = rem' + 2 := by
                  have hT0l : τ0.length = rem' + 1 := by simpa using h0.2
                  have hT1l : τ1.length = rem' + 1 := by simpa using h1.2
                  by_cases hm : mα = 0 <;> simp [τPick, hm, hT0l, hT1l]
                refine commitMid_wins ht R x pref r hRem hr _ hLenP fun Alg ⟨⟨⟨hBase, _⟩, _⟩, _, hNoα⟩ _ => ?_
                have hW := hPickWit Alg hBase mα
                rw [normalizeSched_eq_failFree hGPick.1 hZero] at hW; exact hNoα ⟨τPick, pPick, hW⟩
              · rw [dite_eq_right_of_eq_false (eq_false hZero)]
                have hOne : (γPick.crashesIn C).card = 1 := by omega
                obtain ⟨a, haFind, _, haAct⟩ := findCrashedProc_card_one hOne
                obtain ⟨_, _, haT0, hT0ne, hNorm⟩ := normalizeSched_eq_mkOneCrash_at hGPick.1 hOne haFind
                have hT0 : a ∈ γPick a ∩ activeSet C ∧ γPick a ∩ activeSet C ≠ Finset.univ := ⟨haT0, hT0ne⟩
                rw [haFind]; dsimp only
                rw [dite_eq_left_of_eq_true (eq_true haAct), dite_eq_left_of_eq_true (eq_true hT0)]
                have hNotUniv : activeSet C ≠ Finset.univ := fun hU => by
                  have : c ∈ activeSet C := hU ▸ Finset.mem_univ c; simp [activeSet, hc] at this
                have hEnd := walkEndFinset_insert_filter C a (Finset.Subset.refl _) hNotUniv
                  (Finset.inter_subset_right : γPick a ∩ activeSet C ⊆ activeSet C)
                have hmNe : mα ≠ 1 - mα := by
                  rcases mα with ⟨mv, hmv⟩; intro h; have := congrArg Fin.val h; dsimp at this; omega
                intro hCeq hPrefVal Alg ⟨⟨⟨hBase, hw0⟩, hw1⟩, _, hNoα⟩ hRlog hTlog hSpec
                have hW := hPickWit Alg hBase mα; rw [hNorm] at hW
                have hId : 1 - (1 - mα) = mα := (by decide : ∀ u : Fin 2, 1 - (1 - u) = u) mα
                have hNoPick' : ¬ ∃ τ p, PhaseRWitness Alg r C
                    ⟨mkOneCrash C a (γPick a ∩ activeSet C), 1, 1 - (1 - mα)⟩ τ p := by
                  rw [hId, ← hNorm]
                  by_cases hm : mα = 0
                  · simp only [γPick, hm, ↓reduceIte]; simpa [hm] using hw1.2
                  · have hm1 : mα = 1 := (by decide : ∀ u : Fin 2, u ≠ 0 → u = 1) mα hm
                    subst hm1; simp only [γPick]; simpa using hw0.2
                refine walkChainR_wins ht R x pref r hRem hr a haAct (by omega) true (1 - mα)
                  (fun Alg => HBase Alg ∧ ¬ ∃ τ p, PhaseRWitness Alg r C ⟨schedFailFree C, 1, 1 - mα⟩ τ p)
                  (hWalkBivWins a haAct) (hFlipR a haAct true (1 - mα))
                  ((List.finRange n).filter fun i => decide (i ∈ activeSet C))
                  (γPick a ∩ activeSet C) haT0 Finset.inter_subset_right hT0ne (τPick, pPick)
                  (fun Tend _ _ hTeNe _ hEndEq => commitMid_wins ht R x pref r hRem hr _
                    (coupledSuffix_length _ _ _ _) fun Alg' ⟨⟨_, hNoα'⟩, _, hNoTe⟩ _ => by
                      rw [hEnd] at hEndEq; subst hEndEq
                      have hCoup := stepConfig_alpha_after_failFree_vs_fullCrash hn C haAct hNotUniv
                      have hActFull : activeSet (stepConfig C (mkOneCrash C a (activeSet C))) = activeSet C \ {a} := by
                        rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hTeNe]
                      have hCoup' : stepConfig (stepConfig C (schedFailFree C))
                          (schedAlpha (stepConfig C (schedFailFree C)) (activeSet C \ {a})) =
                          stepConfig (stepConfig C (mkOneCrash C a (activeSet C)))
                          (schedAlpha (stepConfig C (mkOneCrash C a (activeSet C))) (activeSet C \ {a})) := by
                        rw [hCoup]; congr 1; unfold schedFailFree; rw [hActFull]
                      exact contra_coupled_R hn hRem hmNe
                        (by rw [activeSet_stepConfig_failFree]; exact Finset.sdiff_subset)
                        (by rw [activeSet_stepConfig_failFree]; exact card_sdiff_erase2_le _ _ a Finset.Subset.rfl)
                        (by rw [hActFull, Finset.sdiff_self, Finset.card_empty]; omega)
                        (activeSet_erase_nonempty (by omega) haAct) hCoup' Alg' hNoα' hNoTe)
                  hCeq hPrefVal Alg ⟨⟨hBase, hNoα⟩, hW, hNoPick'⟩ hRlog hTlog hSpec
          · rw [dite_eq_right_of_eq_false (eq_false hCrash)]
            have hBoth := hC.resolve_left hCrash γ0 τ0 γ1 τ1 hW0 hW1
            obtain ⟨a, haFind, _, haAct⟩ := findCrashedProc_card_one hBoth.1
            obtain ⟨b, hbFind, _, hbAct⟩ := findCrashedProc_card_one hBoth.2
            obtain ⟨_, _, haT0, hT0ne, hNorm0⟩ := normalizeSched_eq_mkOneCrash_at hG0.1 hBoth.1 haFind
            obtain ⟨_, _, hbT1, hT1ne, hNorm1⟩ := normalizeSched_eq_mkOneCrash_at hG1.1 hBoth.2 hbFind
            rw [haFind, hbFind]; dsimp only
            have hAb : a ∈ activeSet C ∧ b ∈ activeSet C := ⟨haAct, hbAct⟩
            have hT : a ∈ γ0 a ∩ activeSet C ∧ γ0 a ∩ activeSet C ≠ Finset.univ ∧
                b ∈ γ1 b ∩ activeSet C ∧ γ1 b ∩ activeSet C ≠ Finset.univ := ⟨haT0, hT0ne, hbT1, hT1ne⟩
            rw [dite_eq_left_of_eq_true (eq_true hAb), dite_eq_left_of_eq_true (eq_true hT)]
            have hEndA0 := walkEndFinset_erase_finRange C haT0
            have hEndB1 := walkEndFinset_erase_finRange C hbT1
            intro hCeq hPrefVal Alg ⟨⟨hBase, hw0⟩, hw1⟩ hRlog hTlog hSpec
            have hW0w : PhaseRWitness Alg r C ⟨mkOneCrash C a (γ0 a ∩ activeSet C), 1, 0⟩ τ0 w0.2 := by
              rw [← hNorm0]; exact hNormWit γ0 τ0 w0.2 0 Alg h0.1 h0.2 hBase.1
            have hNo0w : ¬ ∃ τ p, PhaseRWitness Alg r C
                ⟨mkOneCrash C a (γ0 a ∩ activeSet C), 1, 1 - (0 : Fin 2)⟩ τ p := by rw [← hNorm0]; exact hw0.2
            have hW1w : PhaseRWitness Alg r C ⟨mkOneCrash C b (γ1 b ∩ activeSet C), 1, 1⟩ τ1 w1.2 := by
              rw [← hNorm1]; exact hNormWit γ1 τ1 w1.2 1 Alg h1.1 h1.2 hBase.2
            have hNo1w : ¬ ∃ τ p, PhaseRWitness Alg r C
                ⟨mkOneCrash C b (γ1 b ∩ activeSet C), 1, 1 - (1 : Fin 2)⟩ τ p := by rw [← hNorm1]; exact hw1.2
            refine walkChainR_wins ht R x pref r hRem hr a haAct (by omega) false 0
              (fun Alg => HBase Alg ∧
                PhaseRWitness Alg r C ⟨mkOneCrash C b (γ1 b ∩ activeSet C), 1, 1⟩ τ1 w1.2 ∧
                ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C b (γ1 b ∩ activeSet C), 1, 1 - (1 : Fin 2)⟩ τ p)
              (hWalkBivWins a haAct) (hFlipR a haAct false 0)
              (List.finRange n) (γ0 a ∩ activeSet C) haT0 Finset.inter_subset_right hT0ne (τ0, w0.2)
              (fun Ta haTa hTaSub hTaNe wTa hEqTa => by
                by_cases hab : a = b
                · rw [dite_eq_left_of_eq_true (eq_true hab)]
                  intro hCeq' hPrefVal' Alg' ⟨⟨hB', hW1', hNo1'⟩, hWTa, hNoTa⟩ hRlog' hTlog' hSpec'
                  refine walkChainR_wins ht R x pref r hRem hr b hbAct (by omega) false 1
                    (fun Alg => HBase Alg ∧ PhaseRWitness Alg r C ⟨mkOneCrash C a Ta, 1, 0⟩ wTa.1 wTa.2 ∧
                      ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Ta, 1, 1 - (0 : Fin 2)⟩ τ p)
                    (hWalkBivWins b hbAct) (hFlipR b hbAct false 1)
                    (List.finRange n) (γ1 b ∩ activeSet C) hbT1 Finset.inter_subset_right hT1ne (τ1, w1.2)
                    (fun Tb _ _ hTbNe _ hEqTb => commitMid_wins ht R x pref r hRem hr _
                      (coupledSuffix_length _ _ _ _) fun Alg'' ⟨⟨_, _, hNoTa''⟩, _, hNoTb''⟩ _ => by
                        have hSne : ({a} : Finset (Fin n)) ≠ Finset.univ := fun hU => by
                          have := congrArg Finset.card hU
                          rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this; omega
                        rw [hEqTa.trans hEndA0] at hNoTa''; rw [hEqTb.trans hEndB1, ← hab] at hNoTb''
                        have hQeq : activeSet (stepConfig C (mkOneCrash C a {a})) = activeSet C \ {a} := by
                          rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hSne]
                        exact contra_coupled_R hn hRem (by decide : (0 : Fin 2) ≠ 1) (by rw [hQeq])
                          (by rw [hQeq, Finset.sdiff_self, Finset.card_empty]; omega)
                          (by rw [hQeq, Finset.sdiff_self, Finset.card_empty]; omega)
                          (activeSet_erase_nonempty (by omega) haAct) rfl Alg'' hNoTa'' hNoTb'')
                    hCeq' hPrefVal' Alg' ⟨⟨hB', hWTa, hNoTa⟩, hW1', hNo1'⟩ hRlog' hTlog' hSpec'
                · rw [dite_eq_right_of_eq_false (eq_false hab)]
                  set Sab := (activeSet C).erase b; set Sba := (activeSet C).erase a
                  have hSabNe : Sab ≠ Finset.univ := fun hU => (Finset.mem_erase.mp (hU ▸ Finset.mem_univ b)).1 rfl
                  have hSbaNe : Sba ≠ Finset.univ := fun hU => (Finset.mem_erase.mp (hU ▸ Finset.mem_univ a)).1 rfl
                  have hEndSab := walkEndFinset_insert_filter C a (Finset.erase_subset b _) hSabNe
                    ((by rw [hEqTa, hEndA0, Finset.singleton_subset_iff]
                         exact Finset.mem_erase.mpr ⟨hab, haAct⟩) : Ta ⊆ Sab)
                  refine walkChainR_wins ht R x pref r hRem hr a haAct (by omega) true 0
                    (fun Alg => HBase Alg ∧
                      PhaseRWitness Alg r C ⟨mkOneCrash C b (γ1 b ∩ activeSet C), 1, 1⟩ τ1 w1.2 ∧
                      ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C b (γ1 b ∩ activeSet C), 1, 1 - (1 : Fin 2)⟩ τ p)
                    (hWalkBivWins a haAct) (hFlipR a haAct true 0)
                    ((List.finRange n).filter fun i => decide (i ∈ Sab)) Ta haTa hTaSub hTaNe wTa
                    (fun Tab _ _ _ wTab hEqTab => by
                      have hTabEq : Tab = Sab := hEqTab.trans hEndSab
                      intro hCeq' hPrefVal' Alg' ⟨⟨hB', hW1', hNo1'⟩, hWTab, hNoTab⟩ hRlog' hTlog' hSpec'
                      refine walkChainR_wins ht R x pref r hRem hr b hbAct (by omega) false 1
                        (fun Alg => HBase Alg ∧ PhaseRWitness Alg r C ⟨mkOneCrash C a Tab, 1, 0⟩ wTab.1 wTab.2 ∧
                          ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tab, 1, 1 - (0 : Fin 2)⟩ τ p)
                        (hWalkBivWins b hbAct) (hFlipR b hbAct false 1)
                        (List.finRange n) (γ1 b ∩ activeSet C) hbT1 Finset.inter_subset_right hT1ne (τ1, w1.2)
                        (fun Tb hbTb hTbSub hTbNe wTb hEqTb => by
                          have hEndSba := walkEndFinset_insert_filter C b (Finset.erase_subset a _) hSbaNe
                            ((by rw [hEqTb, hEndB1, Finset.singleton_subset_iff]
                                 exact Finset.mem_erase.mpr ⟨Ne.symm hab, hbAct⟩) : Tb ⊆ Sba)
                          refine walkChainR_wins ht R x pref r hRem hr b hbAct (by omega) true 1
                            (fun Alg => HBase Alg ∧ PhaseRWitness Alg r C ⟨mkOneCrash C a Tab, 1, 0⟩ wTab.1 wTab.2 ∧
                              ¬ ∃ τ p, PhaseRWitness Alg r C ⟨mkOneCrash C a Tab, 1, 1 - (0 : Fin 2)⟩ τ p)
                            (hWalkBivWins b hbAct) (hFlipR b hbAct true 1)
                            ((List.finRange n).filter fun i => decide (i ∈ Sba)) Tb hbTb hTbSub hTbNe wTb
                            (fun Tba _ _ _ _ hEqTba => commitMid_wins ht R x pref r hRem hr
                              (coupledSuffix C (mkOneCrash C a Sab) ((activeSet C \ {a}) \ {b}) rem')
                              (coupledSuffix_length C _ _ rem') fun Alg'' ⟨⟨_, _, hNoTab''⟩, _, hNoTba''⟩ _ => by
                                rw [hTabEq] at hNoTab''; rw [hEqTba, hEndSba] at hNoTba''
                                have hQ1 : (activeSet C \ {a}) \ {b} ⊆
                                    activeSet (stepConfig C (mkOneCrash C a Sab)) := by
                                  intro q hq; rw [activeSet_stepConfig, mkOneCrash_crashesIn haAct hSabNe]
                                  exact (Finset.mem_sdiff.mp hq).1
                                exact contra_coupled_R hn hRem (by decide : (0 : Fin 2) ≠ 1) hQ1
                                  (hSdiffCard a b haAct hSabNe) (by
                                    rw [activeSet_stepConfig, mkOneCrash_crashesIn hbAct hSbaNe]
                                    refine le_trans (Finset.card_le_card ?_) (Finset.card_singleton a).le
                                    intro z hz; simp only [Finset.mem_sdiff, Finset.mem_singleton] at hz ⊢
                                    by_contra hza; exact hz.2 ⟨⟨hz.1.1, hza⟩, hz.1.2⟩)
                                  (activeSet_sdiff_two_nonempty (by omega) a b)
                                  (stepConfig_alpha_after_symm_bridge hn C haAct hbAct hab)
                                  Alg'' hNoTab'' hNoTba''))
                        hCeq' hPrefVal' Alg' ⟨⟨hB', hWTab, hNoTab⟩, hW1', hNo1'⟩ hRlog' hTlog' hSpec'))
              hCeq hPrefVal Alg ⟨⟨hBase, hW1w, hNo1w⟩, hW0w, hNo0w⟩ hRlog hTlog hSpec

/-- Recursive Phase-`r` prover (`rem = rem' + 1`), descending to `phaseTProver` at `rem' = 0`. -/
def phaseRProver {n : ℕ} : (rem' : ℕ) → (C : SyncConfig n (Fin 2)) →
    (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
    MidProver n (Fin 2) (rem' + 1) C
  | 0 => phaseRProverStep 0 phaseTProver
  | rem'' + 1 => phaseRProverStep (rem'' + 1) (phaseRProver rem'')

/-- Validity of `phaseRProver`. -/
theorem phaseRProver_valid {n : ℕ} : ∀ (rem' : ℕ) (C : SyncConfig n (Fin 2)),
    rem' + 4 ≤ (activeSet C).card → ∀ (w0 w1 : List (OneRoundSched n) × Fin n),
    ValidSched C 1 w0.1 → w0.1.length = rem' + 2 →
    ValidSched C 1 w1.1 → w1.1.length = rem' + 2 →
    ((∃ c, C c = none) ∨ ∀ γ0 τ0 γ1 τ1, w0.1 = γ0 :: τ0 → w1.1 = γ1 :: τ1 →
      (γ0.crashesIn C).card = 1 ∧ (γ1.crashesIn C).card = 1) →
    (phaseRProver rem' C w0 w1).Valid 1 := by
  intro rem'
  induction rem' with
  | zero =>
    intro C hCard w0 w1 h0v h0l h1v h1l hC
    refine phaseRProverStep_valid 0 (fun C' w0' w1' h0'v h0'l h1'v h1'l _ _ => ?_) hCard
      ⟨h0v, h0l⟩ ⟨h1v, h1l⟩ hC
    exact phaseTProver_valid
      (fun γ0' h => ⟨(h ▸ h0'v).1, (h ▸ h0'v).2.1⟩)
      (fun γ1' h => ⟨(h ▸ h1'v).1, (h ▸ h1'v).2.1⟩)
  | succ rem'' ih =>
    intro C hCard w0 w1 h0v h0l h1v h1l hC
    refine phaseRProverStep_valid (rem'' + 1) (fun C' w0' w1' h0'v h0'l h1'v h1'l hC' hCard' =>
      ih C' hCard' w0' w1' h0'v h0'l h1'v h1'l (Or.inl hC')) hCard ⟨h0v, h0l⟩ ⟨h1v, h1l⟩ hC

/-- Winning preservation for `phaseRProver`. -/
theorem phaseRProver_wins {n t : ℕ} (ht : 1 ≤ t) (R : ExtResponder n t 1 (Fin 2))
    (x : InitCfg n (Fin 2)) :
    ∀ (rem' : ℕ) (pref : List (OneRoundSched n)) (r : ℕ) (C : SyncConfig n (Fin 2))
      (hRem : r + (rem' + 1) = t) (hr : 1 ≤ r) (_ : rem' + 4 ≤ (activeSet C).card)
      (w0 w1 : List (OneRoundSched n) × Fin n),
      ValidSched C 1 w0.1 → w0.1.length = rem' + 2 →
      ValidSched C 1 w1.1 → w1.1.length = rem' + 2 →
      ((∃ c, C c = none) ∨ ∀ γ0 τ0 γ1 τ1, w0.1 = γ0 :: τ0 → w1.1 = γ1 :: τ1 →
        (γ0.crashesIn C).card = 1 ∧ (γ1.crashesIn C).card = 1) →
      MidWins (fun Alg =>
        (∃ v0, runSched C w0.1 w0.2 = some v0 ∧ Alg.decide w0.2 v0 = 0) ∧
        (∃ v1, runSched C w1.1 w1.2 = some v1 ∧ Alg.decide w1.2 v1 = 1))
        ht R x pref r hRem hr (phaseRProver rem' C w0 w1) := by
  intro rem'
  induction rem' with
  | zero =>
    intro pref r C hRem hr hCard w0 w1 h0v h0l h1v h1l hC
    refine phaseRProverStep_wins ht R x pref r 0 hRem hr hCard (fun σ w0' w1' _ _ hC' h0'v h0'l h1'v h1'l hCard' => ?_)
      w0 w1 ⟨h0v, h0l⟩ ⟨h1v, h1l⟩ hC
    rcases hW0' : w0'.1 with _ | ⟨γ0', r0'⟩; · simp [hW0'] at h0'l
    rcases r0' with _ | ⟨_, _⟩; swap; simp [hW0'] at h0'l
    rcases hW1' : w1'.1 with _ | ⟨γ1', r1'⟩; · simp [hW1'] at h1'l
    rcases r1' with _ | ⟨_, _⟩; swap; simp [hW1'] at h1'l
    rw [hW0'] at h0'v; rw [hW1'] at h1'v
    have hr1 : r + 1 = t := by omega
    subst hr1
    have hPT := phaseTProver_wins ht R x (pref ++ [σ]) (by omega) ht hCard'
      w0' w1' γ0' γ1' hW0' hW1' ⟨h0'v.1, h0'v.2.1⟩ ⟨h1'v.1, h1'v.2.1⟩ (Or.inl hC')
    intro hCeq hPV Alg hH hRL hTL hS
    refine hPT hCeq hPV Alg ⟨?_, ?_⟩ hRL hTL hS
    · simpa [runSched, hW0'] using hH.1
    · simpa [runSched, hW1'] using hH.2
  | succ rem'' ih =>
    intro pref r C hRem hr hCard w0 w1 h0v h0l h1v h1l hC
    exact phaseRProverStep_wins ht R x pref r (rem'' + 1) hRem hr hCard
      (fun σ w0' w1' _ _ hC' h0'v h0'l h1'v h1'l hCard' =>
        ih (pref ++ [σ]) (r + 1) (stepConfig C σ) (by omega) (by omega) hCard' w0' w1'
          h0'v h0'l h1'v h1'l (Or.inl hC'))
      w0 w1 ⟨h0v, h0l⟩ ⟨h1v, h1l⟩ hC

private theorem qOnly_erase_head_crash {n : ℕ} (hn : 2 ≤ n) (x : InitCfg n (Fin 2)) (p : Fin n)
    {γ : OneRoundSched n} {τ : List (OneRoundSched n)}
    (hQ : QOnlySched (Finset.univ.erase p) (γ :: τ))
    (hV : ValidSched (initSyncCfg x) 1 (γ :: τ)) : (γ.crashesIn (initSyncCfg x)).card = 1 := by
  have hγQ : γ.QOnly (Finset.univ.erase p) := hQ γ (by simp)
  have hpMem : p ∈ γ p := (hV.1 p).1 (by simp [initSyncCfg])
  have hpSub : γ p ⊆ {p} := hγQ p (by simp)
  have hpEq : γ p = {p} := Finset.Subset.antisymm hpSub (Finset.singleton_subset_iff.mpr hpMem)
  have hNe : ({p} : Finset (Fin n)) ≠ Finset.univ := fun hU => by
    have := congrArg Finset.card hU
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this; omega
  have hpCrash : p ∈ γ.crashesIn (initSyncCfg x) := by
    simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and, hpEq]
    exact ⟨by simp [initSyncCfg], hNe⟩
  have hPos : 1 ≤ (γ.crashesIn (initSyncCfg x)).card :=
    Finset.card_pos.mpr ⟨p, hpCrash⟩
  have := hV.2.1; omega

private def mid0 {n : ℕ} : (t' : ℕ) → (C : SyncConfig n (Fin 2)) →
    (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
    MidProver n (Fin 2) t' C
  | 0, C, w0, w1 => phaseTProver C w0 w1
  | rem' + 1, C, w0, w1 => phaseRProver rem' C w0 w1

private theorem mid0_valid {n : ℕ} (t' : ℕ) (x : InitCfg n (Fin 2)) (htn : t' + 3 ≤ n)
    {p0 p1 : Fin n} {w0 w1 : List (OneRoundSched n) × Fin n}
    (h0v : ValidSched (initSyncCfg x) 1 w0.1) (h0l : w0.1.length = t' + 1)
    (h0q : QOnlySched (Finset.univ.erase p0) w0.1)
    (h1v : ValidSched (initSyncCfg x) 1 w1.1) (h1l : w1.1.length = t' + 1)
    (h1q : QOnlySched (Finset.univ.erase p1) w1.1) :
    (mid0 t' (initSyncCfg x) w0 w1).Valid 1 := by
  have hAct : (activeSet (initSyncCfg x)).card = n := by
    simp [activeSet, initSyncCfg, Finset.card_univ, Fintype.card_fin]
  cases t' with
  | zero =>
    rcases hW0 : w0.1 with _ | ⟨γ0, r0⟩; · simp [hW0] at h0l
    rcases r0 with _ | ⟨_, _⟩; swap; simp [hW0] at h0l
    rcases hW1 : w1.1 with _ | ⟨γ1, r1⟩; · simp [hW1] at h1l
    rcases r1 with _ | ⟨_, _⟩; swap; simp [hW1] at h1l
    rw [hW0] at h0v; rw [hW1] at h1v
    exact phaseTProver_valid
      (fun γ h => by rw [hW0] at h; cases h; exact ⟨h0v.1, h0v.2.1⟩)
      (fun γ h => by rw [hW1] at h; cases h; exact ⟨h1v.1, h1v.2.1⟩)
  | succ rem' =>
    refine phaseRProver_valid rem' (initSyncCfg x) (by omega) w0 w1 h0v h0l h1v h1l ?_
    refine Or.inr fun γ0 τ0 γ1 τ1 hW0 hW1 => ⟨?_, ?_⟩
    · exact qOnly_erase_head_crash (by omega) x p0 (hW0 ▸ h0q) (hW0 ▸ h0v)
    · exact qOnly_erase_head_crash (by omega) x p1 (hW1 ▸ h1q) (hW1 ▸ h1v)

private theorem mid0_wins {n : ℕ} (t' : ℕ) (R : ExtResponder n (t' + 1) 1 (Fin 2))
    (x : InitCfg n (Fin 2)) (htn : t' + 3 ≤ n) {p0 p1 : Fin n}
    {w0 w1 : List (OneRoundSched n) × Fin n}
    (h0v : ValidSched (initSyncCfg x) 1 w0.1) (h0l : w0.1.length = t' + 1)
    (h0q : QOnlySched (Finset.univ.erase p0) w0.1)
    (h1v : ValidSched (initSyncCfg x) 1 w1.1) (h1l : w1.1.length = t' + 1)
    (h1q : QOnlySched (Finset.univ.erase p1) w1.1) :
    MidWins (fun Alg =>
      (∃ v0, runSched (initSyncCfg x) w0.1 w0.2 = some v0 ∧ Alg.decide w0.2 v0 = 0) ∧
      (∃ v1, runSched (initSyncCfg x) w1.1 w1.2 = some v1 ∧ Alg.decide w1.2 v1 = 1))
      (Nat.succ_pos t') R x [] 1 (by omega) (le_refl 1) (mid0 t' (initSyncCfg x) w0 w1) := by
  have hAct : (activeSet (initSyncCfg x)).card = n := by
    simp [activeSet, initSyncCfg, Finset.card_univ, Fintype.card_fin]
  cases t' with
  | zero =>
    rcases hW0 : w0.1 with _ | ⟨γ0, r0⟩; · simp [hW0] at h0l
    rcases r0 with _ | ⟨_, _⟩; swap; simp [hW0] at h0l
    rcases hW1 : w1.1 with _ | ⟨γ1, r1⟩; · simp [hW1] at h1l
    rcases r1 with _ | ⟨_, _⟩; swap; simp [hW1] at h1l
    rw [hW0] at h0v h0q; rw [hW1] at h1v h1q
    have hCrash0 := qOnly_erase_head_crash (by omega) x p0 h0q h0v
    have hCrash1 := qOnly_erase_head_crash (by omega) x p1 h1q h1v
    have hPT := phaseTProver_wins (Nat.succ_pos 0) R x [] (by omega) (le_refl 1) (by omega)
      w0 w1 γ0 γ1 hW0 hW1 ⟨h0v.1, h0v.2.1⟩ ⟨h1v.1, h1v.2.1⟩ (Or.inr ⟨hCrash0, hCrash1⟩)
    intro hCeq hPV Alg hH hRL hTL hS
    refine hPT hCeq hPV Alg ⟨?_, ?_⟩ hRL hTL hS
    · simpa [runSched, hW0] using hH.1
    · simpa [runSched, hW1] using hH.2
  | succ rem' =>
    refine phaseRProver_wins (Nat.succ_pos (rem' + 1)) R x rem' [] 1 (initSyncCfg x)
      (by omega) (le_refl 1) (by omega) w0 w1 h0v h0l h1v h1l ?_
    refine Or.inr fun γ0 τ0 γ1 τ1 hW0 hW1 => ⟨?_, ?_⟩
    · exact qOnly_erase_head_crash (by omega) x p0 (hW0 ▸ h0q) (hW0 ▸ h0v)
    · exact qOnly_erase_head_crash (by omega) x p1 (hW1 ▸ h1q) (hW1 ▸ h1v)

private def ExtWins {n t' : ℕ} (H : FullInfoAlgo n (t' + 1) (Fin 2) → Prop)
    (R : ExtResponder n (t' + 1) 1 (Fin 2)) (P : ExtProver n (t' + 1) (Fin 2)) : Prop :=
  ∀ Alg : FullInfoAlgo n (t' + 1) (Fin 2),
    H Alg → ConsistentTranscript Alg (playGame (Nat.succ_pos t') R P) →
    KSetTaskSpec 1 Alg (playGame (Nat.succ_pos t') R P).initCfg
      (playGame (Nat.succ_pos t') R P).finalCfg → False

private theorem phase0Done_wins {n t' : ℕ} (R : ExtResponder n (t' + 1) 1 (Fin 2))
    (x : InitCfg n (Fin 2)) {next : MidProver n (Fin 2) t' (initSyncCfg x)}
    {H : FullInfoAlgo n (t' + 1) (Fin 2) → Prop}
    (hMid : MidWins H (Nat.succ_pos t') R x [] 1 (by omega) (le_refl 1) next) :
    ExtWins H R (.phase0Done x next) := fun Alg hH hCons hSpec =>
  hMid rfl trivial Alg hH (fun _ h => hCons.2.1 _ h) (fun _ h => hCons.2.2 _ h) hSpec

private def commit0FF {n : ℕ} (t' : ℕ) (x : InitCfg n (Fin 2)) : ExtProver n (t' + 1) (Fin 2) :=
  .phase0Done x (commitMid t' (initSyncCfg x) (List.replicate (t' + 1) (schedFailFree (initSyncCfg x))))

private theorem commit0FF_valid {n : ℕ} (t' : ℕ) (x : InitCfg n (Fin 2)) : (commit0FF t' x).Valid 1 :=
  commitMid_valid t' (initSyncCfg x) _ (by simp)
    (runSched_replicate_failFree_valid (initSyncCfg x) 1 (t' + 1)).1

private theorem commit0FF_wins {n t' : ℕ} (R : ExtResponder n (t' + 1) 1 (Fin 2))
    (x : InitCfg n (Fin 2)) (H : FullInfoAlgo n (t' + 1) (Fin 2) → Prop)
    (hContra : ∀ Alg : FullInfoAlgo n (t' + 1) (Fin 2), H Alg →
      KSetTaskSpec 1 Alg x (runSched (initSyncCfg x)
        (List.replicate (t' + 1) (schedFailFree (initSyncCfg x)))) → False) :
    ExtWins H R (commit0FF t' x) :=
  phase0Done_wins R x (commitMid_wins (Nat.succ_pos t') R x [] 1 (by omega) (le_refl 1) _ (by simp)
    fun Alg hH hSpec => hContra Alg hH hSpec)

private def probe0 {n : ℕ} (t' : ℕ) (x : InitCfg n (Fin 2)) (Q : Finset (Fin n))
    (onBiv : (List (OneRoundSched n) × Fin n) → (List (OneRoundSched n) × Fin n) →
      ExtProver n (t' + 1) (Fin 2))
    (onUniq : Fin 2 → (List (OneRoundSched n) × Fin n) → ExtProver n (t' + 1) (Fin 2)) :
    ExtProver n (t' + 1) (Fin 2) :=
  .phase0Ask ⟨x, Q, 1, 0⟩ fun a0 =>
  .phase0Ask ⟨x, Q, 1, 1⟩ fun a1 =>
    match a0, a1 with
    | some w0, some w1 =>
      if _ : Phase0Struct (t' + 1) x Q 1 w0.1 w0.2 ∧ Phase0Struct (t' + 1) x Q 1 w1.1 w1.2 then
        onBiv w0 w1
      else commit0FF t' x
    | some w0, none =>
      if _ : Phase0Struct (t' + 1) x Q 1 w0.1 w0.2 then onUniq 0 w0 else commit0FF t' x
    | none, some w1 =>
      if _ : Phase0Struct (t' + 1) x Q 1 w1.1 w1.2 then onUniq 1 w1 else commit0FF t' x
    | none, none =>
      .phase0Done x (commitMid t' (initSyncCfg x)
        (extendFailFree (initSyncCfg x) (schedAlpha (initSyncCfg x) Q) (t' + 1)))

private theorem probe0_valid {n : ℕ} (t' : ℕ) (x : InitCfg n (Fin 2)) (Q : Finset (Fin n))
    (hn : 2 ≤ n) (hQcard : n - 1 ≤ Q.card) (hCrash : (activeSet (initSyncCfg x) \ Q).card ≤ 1)
    {onBiv : _} {onUniq : _}
    (hBiv : ∀ w0 w1, Phase0Struct (t' + 1) x Q 1 w0.1 w0.2 →
      Phase0Struct (t' + 1) x Q 1 w1.1 w1.2 → (onBiv w0 w1).Valid 1)
    (hUniq : ∀ m w, Phase0Struct (t' + 1) x Q 1 w.1 w.2 → (onUniq m w).Valid 1) :
    (probe0 t' x Q onBiv onUniq).Valid 1 := by
  refine ⟨⟨le_rfl, hQcard⟩, fun a0 => ⟨⟨le_rfl, hQcard⟩, fun a1 => ?_⟩⟩
  cases a0 with
  | none =>
    cases a1 with
    | none =>
      dsimp only [probe0]
      exact commitMid_valid t' (initSyncCfg x) _ (extendFailFree_length _ _ _)
        (extendFailFree_valid (schedAlpha_applicable _ _) (by rw [crashesIn_schedAlpha hn]; exact hCrash))
    | some w1 =>
      dsimp only [probe0]; split_ifs with hOk
      · exact hUniq 1 w1 hOk
      · exact commit0FF_valid t' x
  | some w0 =>
    cases a1 with
    | none =>
      dsimp only [probe0]; split_ifs with hOk
      · exact hUniq 0 w0 hOk
      · exact commit0FF_valid t' x
    | some w1 =>
      dsimp only [probe0]; split_ifs with hOk
      · exact hBiv w0 w1 hOk.1 hOk.2
      · exact commit0FF_valid t' x

private theorem probe0_wins {n t' : ℕ} (R : ExtResponder n (t' + 1) 1 (Fin 2))
    (x : InitCfg n (Fin 2)) (Q : Finset (Fin n)) (hn : 2 ≤ n)
    (hQsub : Q ⊆ activeSet (initSyncCfg x)) (hQne : Q.Nonempty)
    (hCrash : (activeSet (initSyncCfg x) \ Q).card ≤ 1)
    {onBiv : _} {onUniq : _} (H : FullInfoAlgo n (t' + 1) (Fin 2) → Prop)
    (hBiv : ∀ w0 w1, Phase0Struct (t' + 1) x Q 1 w0.1 w0.2 →
      Phase0Struct (t' + 1) x Q 1 w1.1 w1.2 →
      ExtWins (fun Alg => H Alg ∧
        Phase0Witness Alg ⟨x, Q, 1, 0⟩ w0.1 w0.2 ∧ Phase0Witness Alg ⟨x, Q, 1, 1⟩ w1.1 w1.2)
        R (onBiv w0 w1))
    (hUniq : ∀ (m : Fin 2) w, Phase0Struct (t' + 1) x Q 1 w.1 w.2 →
      ExtWins (fun Alg => H Alg ∧
        Phase0Witness Alg ⟨x, Q, 1, m⟩ w.1 w.2 ∧ ¬ ∃ σ p, Phase0Witness Alg ⟨x, Q, 1, 1 - m⟩ σ p)
        R (onUniq m w)) :
    ExtWins H R (probe0 t' x Q onBiv onUniq) := by
  intro Alg hH hCons hSpec
  let q0 : Phase0Query n (Fin 2) := ⟨x, Q, 1, 0⟩
  let q1 : Phase0Query n (Fin 2) := ⟨x, Q, 1, 1⟩
  let a0 := R.resp0 q0
  let a1 := R.resp0 q1
  have hC0 : Consistent0 Alg q0 a0 := hCons.1 (q0, a0) (by simp [probe0, playGame, q0, a0])
  have hC1 : Consistent0 Alg q1 a1 := hCons.1 (q1, a1) (by simp [probe0, playGame, q1, a1])
  have hLogSub : ∀ P' : ExtProver n (t' + 1) (Fin 2),
      playGame (Nat.succ_pos t') R (probe0 t' x Q onBiv onUniq) =
        { playGame (Nat.succ_pos t') R P' with
          phase0Log := (q0, a0) :: (q1, a1) :: (playGame (Nat.succ_pos t') R P').phase0Log } →
      ConsistentTranscript Alg (playGame (Nat.succ_pos t') R P') := fun P' hEq =>
    ⟨fun e he => hCons.1 e (by rw [hEq]; right; right; exact he),
     fun e he => hCons.2.1 e (by rw [hEq]; exact he),
     fun e he => hCons.2.2 e (by rw [hEq]; exact he)⟩
  cases ha0 : a0 with
  | none =>
    rw [ha0] at hC0
    cases ha1 : a1 with
    | none =>
      rw [ha1] at hC1
      let σff := extendFailFree (initSyncCfg x) (schedAlpha (initSyncCfg x) Q) (t' + 1)
      have hLen : σff.length = t' + 1 := extendFailFree_length _ _ _
      have hVal : ValidSched (initSyncCfg x) 1 σff :=
        extendFailFree_valid (schedAlpha_applicable _ _) (by rw [crashesIn_schedAlpha hn]; exact hCrash)
      have hQOnly : QOnlySched Q σff := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact schedAlpha_qOnly _ Q
        · rw [List.mem_replicate.mp hs |>.2]
          exact schedFailFree_qOnly_of_sub (by rw [activeSet_stepConfig_alpha hn _ hQsub])
      obtain ⟨q, hqQ⟩ := hQne
      have hActEnd : q ∈ activeSet (runSched (initSyncCfg x) σff) := by
        change q ∈ activeSet (runSched (stepConfig (initSyncCfg x) (schedAlpha (initSyncCfg x) Q))
          (List.replicate t' _))
        rw [(runSched_replicate_failFree_valid _ 1 t').2, activeSet_stepConfig_alpha hn _ hQsub]; exact hqQ
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mem_activeSet_iff.mp hActEnd)
      rcases hDec : Alg.decide q v with ⟨mv, hmv⟩
      have hmCases : Alg.decide q v = 0 ∨ Alg.decide q v = 1 := by
        have : mv = 0 ∨ mv = 1 := by omega
        rcases this with rfl | rfl <;> simp [hDec]
      rcases hmCases with h0 | h1
      · exact hC0 ⟨σff, q, hLen, hVal, hQOnly, hqQ, v, hv, h0⟩
      · exact hC1 ⟨σff, q, hLen, hVal, hQOnly, hqQ, v, hv, h1⟩
    | some w1 =>
      by_cases hOk : Phase0Struct (t' + 1) x Q 1 w1.1 w1.2
      · have hEq : playGame (Nat.succ_pos t') R (probe0 t' x Q onBiv onUniq) =
            let out := playGame (Nat.succ_pos t') R (onUniq 1 w1)
            { out with phase0Log := (q0, a0) :: (q1, a1) :: out.phase0Log } := by
          simp [probe0, playGame, q0, q1, a0, a1, ha0, ha1, hOk]
        rw [ha1] at hC1
        exact hUniq 1 w1 hOk Alg ⟨hH, hC1, hC0⟩ (hLogSub _ hEq) (by simpa [hEq] using hSpec)
      · rw [ha1] at hC1; exact hOk ⟨hC1.1, hC1.2.1, hC1.2.2.1, hC1.2.2.2.1,
          Option.isSome_iff_exists.mpr ⟨hC1.2.2.2.2.choose, hC1.2.2.2.2.choose_spec.1⟩⟩
  | some w0 =>
    cases ha1 : a1 with
    | none =>
      rw [ha1] at hC1
      by_cases hOk : Phase0Struct (t' + 1) x Q 1 w0.1 w0.2
      · have hEq : playGame (Nat.succ_pos t') R (probe0 t' x Q onBiv onUniq) =
            let out := playGame (Nat.succ_pos t') R (onUniq 0 w0)
            { out with phase0Log := (q0, a0) :: (q1, a1) :: out.phase0Log } := by
          simp [probe0, playGame, q0, q1, a0, a1, ha0, ha1, hOk]
        rw [ha0] at hC0
        exact hUniq 0 w0 hOk Alg ⟨hH, hC0, hC1⟩ (hLogSub _ hEq) (by simpa [hEq] using hSpec)
      · rw [ha0] at hC0; exact hOk ⟨hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2.1,
          Option.isSome_iff_exists.mpr ⟨hC0.2.2.2.2.choose, hC0.2.2.2.2.choose_spec.1⟩⟩
    | some w1 =>
      by_cases hOk : Phase0Struct (t' + 1) x Q 1 w0.1 w0.2 ∧ Phase0Struct (t' + 1) x Q 1 w1.1 w1.2
      · have hEq : playGame (Nat.succ_pos t') R (probe0 t' x Q onBiv onUniq) =
            let out := playGame (Nat.succ_pos t') R (onBiv w0 w1)
            { out with phase0Log := (q0, a0) :: (q1, a1) :: out.phase0Log } := by
          simp [probe0, playGame, q0, q1, a0, a1, ha0, ha1, hOk]
        rw [ha0] at hC0; rw [ha1] at hC1
        exact hBiv w0 w1 hOk.1 hOk.2 Alg ⟨hH, hC0, hC1⟩ (hLogSub _ hEq) (by simpa [hEq] using hSpec)
      · rw [ha0] at hC0; rw [ha1] at hC1
        refine hOk ⟨⟨hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2.1,
          Option.isSome_iff_exists.mpr ⟨hC0.2.2.2.2.choose, hC0.2.2.2.2.choose_spec.1⟩⟩,
          ⟨hC1.1, hC1.2.1, hC1.2.2.1, hC1.2.2.2.1,
            Option.isSome_iff_exists.mpr ⟨hC1.2.2.2.2.choose, hC1.2.2.2.2.choose_spec.1⟩⟩⟩

private def scanProcsAux {n : ℕ} (t' j : ℕ) (m0 : Fin 2) (p0 : Fin n)
    (w0 : List (OneRoundSched n) × Fin n) (onAll : ExtProver n (t' + 1) (Fin 2)) :
    List (Fin n) → ExtProver n (t' + 1) (Fin 2)
  | [] => onAll
  | p :: ps =>
    probe0 t' (initD n j) (Finset.univ.erase p)
      (fun u0 u1 => .phase0Done (initD n j) (mid0 t' (initSyncCfg (initD n j)) u0 u1))
      (fun m w =>
        if _ : m ≠ m0 then
          .phase0Done (initD n j) (if m = 0 then mid0 t' (initSyncCfg (initD n j)) w w0
            else mid0 t' (initSyncCfg (initD n j)) w0 w)
        else scanProcsAux t' j m0 p0 w0 onAll ps)

private def scanProcs {n : ℕ} (hn : 1 ≤ n) (t' j : ℕ)
    (onAll : Fin 2 → (List (OneRoundSched n) × Fin n) → ExtProver n (t' + 1) (Fin 2)) :
    ExtProver n (t' + 1) (Fin 2) :=
  let p0 : Fin n := ⟨0, hn⟩
  probe0 t' (initD n j) (Finset.univ.erase p0)
    (fun w0 w1 => .phase0Done (initD n j) (mid0 t' (initSyncCfg (initD n j)) w0 w1))
    (fun m0 w0 => scanProcsAux t' j m0 p0 w0 (onAll m0 w0) (List.finRange n))

private theorem scanProcs_valid {n t' : ℕ} (htn : t' + 3 ≤ n) (j : ℕ)
    {onAll : Fin 2 → (List (OneRoundSched n) × Fin n) → ExtProver n (t' + 1) (Fin 2)}
    (hAll : ∀ m w, Phase0Struct (t' + 1) (initD n j) (Finset.univ.erase ⟨0, by omega⟩) 1 w.1 w.2 →
      (onAll m w).Valid 1) :
    (scanProcs (by omega) t' j onAll).Valid 1 := by
  have hQprops : ∀ p : Fin n, n - 1 ≤ (Finset.univ.erase p).card ∧
      (activeSet (initSyncCfg (initD n j)) \ Finset.univ.erase p).card ≤ 1 := fun p => by
    have hEq : activeSet (initSyncCfg (initD n j)) \ Finset.univ.erase p = {p} := by
      ext z; simp [activeSet, initSyncCfg]
    exact ⟨by simp, by rw [hEq, Finset.card_singleton]⟩
  dsimp only [scanProcs]
  refine probe0_valid t' _ _ (by omega) (hQprops ⟨0, by omega⟩).1 (hQprops ⟨0, by omega⟩).2
    (fun w0 w1 hw0 hw1 => mid0_valid t' (initD n j) htn hw0.2.1 hw0.1 hw0.2.2.1 hw1.2.1 hw1.1 hw1.2.2.1)
    (fun m0 w0 hw0 => ?_)
  induction List.finRange n with
  | nil => exact hAll m0 w0 hw0
  | cons p ps ih =>
    dsimp only [scanProcsAux]
    refine probe0_valid t' _ _ (by omega) (hQprops p).1 (hQprops p).2
      (fun u0 u1 hu0 hu1 => mid0_valid t' (initD n j) htn hu0.2.1 hu0.1 hu0.2.2.1 hu1.2.1 hu1.1 hu1.2.2.1)
      (fun m w hw => ?_)
    by_cases hm : m ≠ m0
    · rw [dite_eq_left_of_eq_true (eq_true hm)]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        exact mid0_valid t' (initD n j) htn hw.2.1 hw.1 hw.2.2.1 hw0.2.1 hw0.1 hw0.2.2.1
      · simp only [hm0, ↓reduceIte]
        exact mid0_valid t' (initD n j) htn hw0.2.1 hw0.1 hw0.2.2.1 hw.2.1 hw.1 hw.2.2.1
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      exact ih

private theorem scanProcs_wins {n t' : ℕ} (R : ExtResponder n (t' + 1) 1 (Fin 2))
    (htn : t' + 3 ≤ n) (j : ℕ) (H : FullInfoAlgo n (t' + 1) (Fin 2) → Prop)
    {onAll : Fin 2 → (List (OneRoundSched n) × Fin n) → ExtProver n (t' + 1) (Fin 2)}
    (hAll : ∀ m0 w0, Phase0Struct (t' + 1) (initD n j) (Finset.univ.erase ⟨0, by omega⟩) 1 w0.1 w0.2 →
      ExtWins (fun Alg => H Alg ∧
        Phase0Witness Alg ⟨initD n j, Finset.univ.erase ⟨0, by omega⟩, 1, m0⟩ w0.1 w0.2 ∧
        ∀ p : Fin n, ¬ ∃ σ q, Phase0Witness Alg ⟨initD n j, Finset.univ.erase p, 1, 1 - m0⟩ σ q)
        R (onAll m0 w0)) :
    ExtWins H R (scanProcs (by omega) t' j onAll) := by
  have hQp : ∀ p : Fin n, Finset.univ.erase p ⊆ activeSet (initSyncCfg (initD n j)) ∧
      (Finset.univ.erase p).Nonempty ∧
      (activeSet (initSyncCfg (initD n j)) \ Finset.univ.erase p).card ≤ 1 := fun p => by
    have hActInit : activeSet (initSyncCfg (initD n j)) = Finset.univ := by simp [activeSet, initSyncCfg]
    have hNe : (Finset.univ.erase p).Nonempty := Finset.card_pos.mp (by simp; omega)
    have hEq : activeSet (initSyncCfg (initD n j)) \ Finset.univ.erase p = {p} := by
      ext z; simp [activeSet, initSyncCfg]
    exact ⟨by rw [hActInit]; exact Finset.subset_univ _, hNe, by rw [hEq, Finset.card_singleton]⟩
  let p0 : Fin n := ⟨0, by omega⟩
  dsimp only [scanProcs]
  refine probe0_wins R (initD n j) _ (by omega) (hQp p0).1 (hQp p0).2.1 (hQp p0).2.2 H
    (fun w0 w1 hw0 hw1 => phase0Done_wins R _ fun hCeq hPV Alg ⟨_, h0w, h1w⟩ hRL hTL hS =>
      mid0_wins t' R _ htn hw0.2.1 hw0.1 hw0.2.2.1 hw1.2.1 hw1.1 hw1.2.2.1
        hCeq hPV Alg ⟨h0w.2.2.2.2, h1w.2.2.2.2⟩ hRL hTL hS)
    (fun m0 w0 hw0 => ?_)
  suffices hAux : ∀ (ps : List (Fin n)),
      ExtWins (fun Alg => H Alg ∧ Phase0Witness Alg ⟨initD n j, Finset.univ.erase p0, 1, m0⟩ w0.1 w0.2 ∧
        (¬ ∃ σ q, Phase0Witness Alg ⟨initD n j, Finset.univ.erase p0, 1, 1 - m0⟩ σ q) ∧
        ∀ p : Fin n, p ∉ ps → ¬ ∃ σ q, Phase0Witness Alg ⟨initD n j, Finset.univ.erase p, 1, 1 - m0⟩ σ q)
        R (scanProcsAux t' j m0 p0 w0 (onAll m0 w0) ps) by
    exact fun Alg ⟨hH, hW0, hNo0⟩ hCons hSpec =>
      hAux (List.finRange n) Alg ⟨hH, hW0, hNo0, fun p hp => absurd (List.mem_finRange p) hp⟩ hCons hSpec
  intro ps
  induction ps with
  | nil => exact fun Alg ⟨hH, hW0, _, hAllP⟩ => hAll m0 w0 hw0 Alg ⟨hH, hW0, fun p => hAllP p (by simp)⟩
  | cons p ps ih =>
    dsimp only [scanProcsAux]
    refine probe0_wins R (initD n j) _ (by omega) (hQp p).1 (hQp p).2.1 (hQp p).2.2 _
      (fun u0 u1 hu0 hu1 => phase0Done_wins R _ fun hCeq hPV Alg ⟨_, h0u, h1u⟩ hRL hTL hS =>
        mid0_wins t' R _ htn hu0.2.1 hu0.1 hu0.2.2.1 hu1.2.1 hu1.1 hu1.2.2.1
          hCeq hPV Alg ⟨h0u.2.2.2.2, h1u.2.2.2.2⟩ hRL hTL hS)
      (fun m w hw => ?_)
    by_cases hm : m ≠ m0
    · rw [dite_eq_left_of_eq_true (eq_true hm)]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        have hm01 : m0 = 1 := by
          rcases m0 with ⟨v0, hv0⟩; rcases m with ⟨v1, hv1⟩
          have : v1 ≠ v0 := fun h => hm (Fin.ext h)
          have : v1 = 0 := congrArg Fin.val hm0
          ext; dsimp; omega
        exact phase0Done_wins R _ fun hCeq hPV Alg ⟨⟨_, hW0, _⟩, hW, _⟩ hRL hTL hS =>
          mid0_wins t' R _ htn hw.2.1 hw.1 hw.2.2.1 hw0.2.1 hw0.1 hw0.2.2.1
            hCeq hPV Alg ⟨hm0 ▸ hW.2.2.2.2, hm01 ▸ hW0.2.2.2.2⟩ hRL hTL hS
      · simp only [hm0, ↓reduceIte]
        have hm1 : m = 1 := (by decide : ∀ u : Fin 2, u ≠ 0 → u = 1) m hm0
        have hm00 : m0 = 0 := by
          have : m0 ≠ 1 := hm1 ▸ hm.symm
          exact (by decide : ∀ u : Fin 2, u ≠ 1 → u = 0) m0 this
        exact phase0Done_wins R _ fun hCeq hPV Alg ⟨⟨_, hW0, _⟩, hW, _⟩ hRL hTL hS =>
          mid0_wins t' R _ htn hw0.2.1 hw0.1 hw0.2.2.1 hw.2.1 hw.1 hw.2.2.1
            hCeq hPV Alg ⟨hm00 ▸ hW0.2.2.2.2, hm1 ▸ hW.2.2.2.2⟩ hRL hTL hS
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      have hmeq : m = m0 := not_ne_iff.mp hm
      subst hmeq
      exact fun Alg ⟨⟨hH, hW0, hNo0, hPrev⟩, _, hNop⟩ =>
        ih Alg ⟨hH, hW0, hNo0, fun q hq => by
          rcases eq_or_ne q p with rfl | hqp
          · exact hNop
          · exact hPrev q (fun hmem => hq (List.mem_cons.mp hmem |>.resolve_left hqp))⟩

private def scanD {n : ℕ} (hn : 1 ≤ n) (t' : ℕ) : (j rem : ℕ) → j + rem = n →
    ExtProver n (t' + 1) (Fin 2)
  | j, 0, _ =>
    .phase0Done (initD n j) (commitMid t' (initSyncCfg (initD n j))
      (extendFailFree (initSyncCfg (initD n j))
        (schedAlpha (initSyncCfg (initD n j)) (Finset.univ.erase ⟨0, hn⟩)) (t' + 1)))
  | j, rem' + 1, hSum =>
    scanProcs hn t' (j + 1) fun m _ =>
      if _ : m = 1 then scanD hn t' (j + 1) rem' (by omega)
      else probe0 t' (initD n j) (Finset.univ.erase ⟨j, by omega⟩)
        (fun _ _ => commit0FF t' (initD n j))
        (fun _ _ => commit0FF t' (initD n j))

/-- Canonical `(t + 1)`-phase extension-based binary consensus prover (`k = 1`, `n ≥ t + 2`). -/
def binaryConsensusProver (n t : ℕ) : ExtProver n t (Fin 2) :=
  match t with
  | 0 => .phase0Done (initD n 0) (.phaseTDone (schedFailFree (initSyncCfg (initD n 0))))
  | t' + 1 =>
    if hn : t' + 3 ≤ n then
      scanProcs (by omega) t' 0 fun m w =>
        if _ : m = 1 then scanD (by omega) t' 0 n (by omega)
        else .phase0Done (initD n 0) (commitMid t' (initSyncCfg (initD n 0)) w.1)
    else .phase0Done (initD n 0)
      (commitMid t' (initSyncCfg (initD n 0)) (List.replicate (t' + 1) (schedFailFree (initSyncCfg (initD n 0)))))

/-- Validity of `binaryConsensusProver` against crash budget `1` whenever `1 ≤ t` and `t + 2 ≤ n`. -/
theorem binaryConsensusProver_valid {n t : ℕ} (ht : 1 ≤ t) (hnt : t + 2 ≤ n) :
    (binaryConsensusProver n t).Valid 1 := by
  cases t with
  | zero => omega
  | succ t' =>
    have hn : t' + 3 ≤ n := by omega
    dsimp only [binaryConsensusProver]
    rw [dite_eq_left_of_eq_true (eq_true hn)]
    refine scanProcs_valid hn 0 fun m w hw => ?_
    split_ifs with hm
    · suffices hD : ∀ (rem j : ℕ) (hSum : j + rem = n), (scanD (by omega) t' j rem hSum).Valid 1 from
        hD n 0 (by omega)
      intro rem
      induction rem with
      | zero =>
        intro j _
        dsimp only [scanD]
        have hEq : activeSet (initSyncCfg (initD n j)) \ Finset.univ.erase (⟨0, by omega⟩ : Fin n) =
            {⟨0, by omega⟩} := by ext z; simp [activeSet, initSyncCfg]
        exact commitMid_valid t' (initSyncCfg (initD n j)) _ (extendFailFree_length _ _ _)
          (extendFailFree_valid (schedAlpha_applicable _ _)
            (by rw [crashesIn_schedAlpha (by omega), hEq, Finset.card_singleton]))
      | succ rem' ih =>
        intro j hSum
        dsimp only [scanD]
        refine scanProcs_valid hn (j + 1) fun m' _ _ => ?_
        split_ifs with hm'
        · exact ih (j + 1) (by omega)
        · have hQ1 : n - 1 ≤ (Finset.univ.erase (⟨j, by omega⟩ : Fin n)).card := by simp
          have hQ2 : (activeSet (initSyncCfg (initD n j)) \
              Finset.univ.erase (⟨j, by omega⟩ : Fin n)).card ≤ 1 := by
            have hEq : activeSet (initSyncCfg (initD n j)) \
                Finset.univ.erase (⟨j, by omega⟩ : Fin n) = {⟨j, by omega⟩} := by
              ext z; simp [activeSet, initSyncCfg]
            rw [hEq, Finset.card_singleton]
          exact probe0_valid t' _ _ (by omega) hQ1 hQ2
            (fun _ _ _ _ => commit0FF_valid t' _) (fun _ _ _ => commit0FF_valid t' _)
    · exact commitMid_valid t' (initSyncCfg (initD n 0)) w.1 hw.1 hw.2.1

/-- **Section 4 Positive Prover Win:** `binaryConsensusProver n t` defeats every `1`-crash
responder (`1 ≤ t`, `t + 2 ≤ n`). -/
theorem binaryConsensusProver_wins {n t : ℕ} (ht : 1 ≤ t) (hnt : t + 2 ≤ n)
    (R : ExtResponder n t 1 (Fin 2)) :
    ¬ ProverLoses ht 1 R (binaryConsensusProver n t) := by
  cases t with
  | zero => omega
  | succ t' =>
    have hn : t' + 3 ≤ n := by omega
    have hMain : ∀ R : ExtResponder n (t' + 1) 1 (Fin 2),
        ExtWins (fun _ => True) R (binaryConsensusProver n (t' + 1)) := by
      intro R'
      dsimp only [binaryConsensusProver]
      rw [dite_eq_left_of_eq_true (eq_true hn)]
      refine scanProcs_wins R' hn 0 (fun _ => True) fun m0 w0 hw0 => ?_
      by_cases hm0 : m0 = 1
      · rw [dite_eq_left_of_eq_true (eq_true hm0)]
        have hNo0 : ∀ Alg' : FullInfoAlgo n (t' + 1) (Fin 2),
            (∀ p : Fin n, ¬ ∃ σ q, Phase0Witness Alg' ⟨initD n 0, Finset.univ.erase p, 1, 1 - m0⟩ σ q) →
            ∀ p : Fin n, ¬ ∃ σ q, Phase0Witness Alg' ⟨initD n 0, Finset.univ.erase p, 1, 0⟩ σ q := by
          intro Alg' hP p; have h1m : 1 - m0 = 0 := by rw [hm0]; decide
          simpa only [h1m] using hP p
        suffices hD : ∀ (rem j : ℕ) (hSum : j + rem = n),
            ExtWins (fun Alg => ∀ p : Fin n,
              ¬ ∃ σ q, Phase0Witness Alg ⟨initD n j, Finset.univ.erase p, 1, 0⟩ σ q)
              R' (scanD (by omega) t' j rem hSum) by
          exact fun Alg ⟨_, _, hAllP⟩ => hD n 0 (by omega) Alg (hNo0 Alg hAllP)
        intro rem
        induction rem with
        | zero =>
          intro j hSum
          have hJn : j = n := by omega
          subst j
          dsimp only [scanD]
          let p0 : Fin n := ⟨0, by omega⟩
          let q1 : Fin n := ⟨1, by omega⟩
          let σ1 := extendFailFree (initSyncCfg (initD n n))
            (schedAlpha (initSyncCfg (initD n n)) (Finset.univ.erase p0)) (t' + 1)
          refine phase0Done_wins R' (initD n n)
            (commitMid_wins (Nat.succ_pos t') R' (initD n n) [] 1 (by omega) (le_refl 1)
              σ1 (extendFailFree_length _ _ _) fun Alg hNo0 hSpec => ?_)
          have hAllZ : ∀ q : Fin n, initD n n q = 0 := fun q => by simp [initD, q.isLt]
          have hP1 : q1 ∈ Finset.univ.erase p0 := by
            simp [Finset.mem_erase, q1, p0]
          have hActSub : Finset.univ.erase p0 ⊆ activeSet (initSyncCfg (initD n n)) := by
            simp [activeSet, initSyncCfg]
          have hQff : QOnlySched (Finset.univ.erase p0) σ1 := by
            intro s hs; rcases List.mem_cons.mp hs with rfl | hs
            · exact schedAlpha_qOnly _ _
            · rw [List.mem_replicate.mp hs |>.2]
              exact schedFailFree_qOnly_of_sub (by rw [activeSet_stepConfig_alpha (by omega) _ hActSub])
          have hEq : activeSet (initSyncCfg (initD n n)) \ Finset.univ.erase p0 = {p0} := by
            ext z; simp [activeSet, initSyncCfg]
          have hVal1 : ValidSched (initSyncCfg (initD n n)) 1 σ1 :=
            extendFailFree_valid (schedAlpha_applicable _ _)
              (by rw [crashesIn_schedAlpha (by omega), hEq, Finset.card_singleton])
          have hAct1 : q1 ∈ activeSet (runSched (initSyncCfg (initD n n)) σ1) := by
            change q1 ∈ activeSet (runSched (stepConfig _ _) (List.replicate t' _))
            rw [(runSched_replicate_failFree_valid _ 1 t').2,
              activeSet_stepConfig_alpha (by omega) _ hActSub]
            exact hP1
          obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (mem_activeSet_iff.mp hAct1)
          have hOut : Alg.decide q1 v1 ∈ outputSet Alg (runSched (initSyncCfg (initD n n)) σ1) :=
            Finset.mem_biUnion.mpr ⟨q1, Finset.mem_univ _, by simp [hv1]⟩
          rcases Finset.mem_image.mp (hSpec.1 hOut) with ⟨q'', _, hq''⟩
          have hV1Eq : Alg.decide q1 v1 = 0 := by rw [← hq'', hAllZ q'']
          exact hNo0 p0 ⟨σ1, q1, extendFailFree_length _ _ _, hVal1, hQff, hP1, v1, hv1, hV1Eq⟩
        | succ rem' ih =>
          intro j hSum
          dsimp only [scanD]
          refine scanProcs_wins R' hn (j + 1) _ fun m1 _ _ => ?_
          by_cases hm1 : m1 = 1
          · rw [dite_eq_left_of_eq_true (eq_true hm1)]
            exact fun Alg ⟨_, _, hAllP⟩ => ih (j + 1) (by omega) Alg fun p => by
              have h1m : 1 - m1 = 0 := by rw [hm1]; decide
              simpa only [h1m] using hAllP p
          · rw [dite_eq_right_of_eq_false (eq_false hm1)]
            have h1m : 1 - m1 = 1 := (by decide : ∀ u : Fin 2, u ≠ 1 → 1 - u = 1) m1 hm1
            let pj : Fin n := ⟨j, by omega⟩
            have hQp : Finset.univ.erase pj ⊆ activeSet (initSyncCfg (initD n j)) ∧
                (Finset.univ.erase pj).Nonempty ∧
                (activeSet (initSyncCfg (initD n j)) \ Finset.univ.erase pj).card ≤ 1 := by
              have hActInit : activeSet (initSyncCfg (initD n j)) = Finset.univ := by
                simp [activeSet, initSyncCfg]
              have hEq : activeSet (initSyncCfg (initD n j)) \ Finset.univ.erase pj = {pj} := by
                ext z; simp [activeSet, initSyncCfg]
              exact ⟨by rw [hActInit]; exact Finset.subset_univ _, Finset.card_pos.mp (by simp; omega),
                by rw [hEq, Finset.card_singleton]⟩
            refine probe0_wins R' (initD n j) (Finset.univ.erase pj) (by omega) hQp.1 hQp.2.1 hQp.2.2 _
              (fun _ _ _ _ => commit0FF_wins R' (initD n j) _ fun Alg ⟨⟨hNo0, _⟩, hW0, _⟩ _ =>
                hNo0 pj ⟨_, _, hW0⟩)
              (fun m w _ => commit0FF_wins R' (initD n j) _ fun Alg ⟨⟨hNo0, _, hNo1⟩, hWm, _⟩ _ => ?_)
            by_cases hm0j : m = 0
            · subst hm0j; exact hNo0 pj ⟨w.1, w.2, hWm⟩
            · have hm1j : m = 1 := (by decide : ∀ u : Fin 2, u ≠ 0 → u = 1) m hm0j
              subst hm1j
              have hAgree : ∀ q ∈ Finset.univ.erase pj, initD n j q = initD n (j + 1) q := by
                intro q hq
                have hne : q.val ≠ j := fun h => (Finset.mem_erase.mp hq).1 (Fin.ext h)
                simp [initD, show q.val < j ↔ q.val < j + 1 by omega]
              have hCfgAgree := initSyncCfg_agree_on_erase pj (initD n j) (initD n (j + 1)) hAgree
              have hVal' : ValidSched (initSyncCfg (initD n (j + 1))) 1 w.1 :=
                (validSched_eq_of_QOnly_same hCfgAgree.1 hCfgAgree.2 hWm.2.2.1).mp hWm.2.1
              have hRunEq : runSched (initSyncCfg (initD n j)) w.1 w.2 =
                  runSched (initSyncCfg (initD n (j + 1))) w.1 w.2 :=
                runSched_eq_of_QOnly_same hCfgAgree.1 hWm.2.2.1 w.2 hWm.2.2.2.1
              have hWit1 : Phase0Witness Alg ⟨initD n (j + 1), Finset.univ.erase pj, 1, 1⟩ w.1 w.2 :=
                ⟨hWm.1, hVal', hWm.2.2.1, hWm.2.2.2.1, by
                  rcases hWm.2.2.2.2 with ⟨v, hv, hd⟩; exact ⟨v, hRunEq ▸ hv, hd⟩⟩
              exact hNo1 pj (by simpa only [h1m] using ⟨w.1, w.2, hWit1⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hm0)]
        have hm0z : m0 = 0 := (by decide : ∀ u : Fin 2, u ≠ 1 → u = 0) m0 hm0
        refine phase0Done_wins R' (initD n 0)
          (commitMid_wins (Nat.succ_pos t') R' (initD n 0) [] 1 (by omega) (le_refl 1)
            w0.1 hw0.1 fun Alg ⟨_, hW0, _⟩ hSpec => ?_)
        have hW0' : Phase0Witness Alg ⟨initD n 0, Finset.univ.erase ⟨0, by omega⟩, 1, 0⟩
            w0.1 w0.2 := by simpa [hm0z] using hW0
        rcases hW0'.2.2.2.2 with ⟨v, hv, hd⟩
        have hOut : Alg.decide w0.2 v ∈ outputSet Alg (runSched (initSyncCfg (initD n 0)) w0.1) :=
          Finset.mem_biUnion.mpr ⟨w0.2, Finset.mem_univ _, by simp [hv]⟩
        rcases Finset.mem_image.mp (hSpec.1 hOut) with ⟨q, _, hq⟩
        have hAll1 : initD n 0 q = 1 := by simp [initD]
        rw [hd, hAll1] at hq
        have hVal := congrArg Fin.val hq; simp at hVal
    exact fun ⟨Alg', hC', hS'⟩ => hMain R Alg' trivial hC' hS'

/-- **Section 4 Positive Theorem:** No `t`-round algorithm (`t ≥ 1`, `n ≥ t + 2`) solves `1`-crash
binary consensus. -/
theorem no_tRound_binaryConsensusAlgo {n t : ℕ} (ht : 1 ≤ t) (hnt : t + 2 ≤ n)
    (Alg : FullInfoAlgo n t (Fin 2))
    (hSolves : ∀ (x : InitCfg n (Fin 2)) (σ : List (OneRoundSched n)),
      σ.length = t → ValidSched (initSyncCfg x) 1 σ →
      KSetTaskSpec 1 Alg x (runSched (initSyncCfg x) σ)) : False := by
  have hInv := playGame_invariants ht (algOracle Alg) (binaryConsensusProver n t)
    (binaryConsensusProver_valid ht hnt)
  have hCons := algOracle_consistent ht Alg (binaryConsensusProver n t)
    (binaryConsensusProver_valid ht hnt)
  exact binaryConsensusProver_wins ht hnt (algOracle Alg)
    ⟨Alg, hCons, hInv.2.2.1 ▸ hSolves _ _ hInv.1 hInv.2.1⟩

end PNP.ShengEllen21BinaryExtTheorem



