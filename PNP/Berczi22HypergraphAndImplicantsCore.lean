/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Berczi22UniqueKeyHornCore

/-!
# Sperner Hypergraphs, Unique-Key Implicants, Matroid Cuts, & Key Enumeration (`Bérczi et al. 2022`)

Zero-Mathlib (`Init`-only) formalization of Section 2 (`Lemma 1`, `Lemmas 2–4`, `Theorem 5`,
`Corollary 6`, non-matroid strictness witness) and Section 4 (`Lemma 15`, `Theorem 16`) of
Kristóf Bérczi, Endre Boros, Ondřej Čepek, Petr Kučera, and Kazuhisa Makino, *"Unique key Horn
functions"* (*Theoretical Computer Science* **922**:170–178, 2022,
`doi:10.1016/j.tcs.2022.04.022`; `arXiv:2002.06964v1`).

## Main Components

1. **Sperner Hypergraph Duality & Seymour's Lemma 1 (`Section 1`):**
   - `minTrans` (`ℬ^d`), `indepSets` (`ℬ*`), `restrict` (`ℬ_S`), `project` (`ℬ^S`), `unionFam`
     (`⋃ ℬ`), involution `(ℬ^d)^d = ℬ`, union equality `⋃ ℬ^d = ⋃ ℬ`, and **Lemma 1**
     (`(ℬ_S)^d = (ℬ^d)^S` and `(ℬ^S)^d = (ℬ^d)_S`).
2. **Unique-Key Hypergraphs & Matroid Cuts (`Section 2`):**
   - **Lemmas 2–4** and **Theorem 5** (with the required `ℬ ≠ ∅` precondition and without
     unit-swap assumptions), **Corollary 6** (cuts of any finite loopless matroid on `n ≥ 1`
     elements form a unique-key hypergraph via dual basis exchange), and the 4-vertex
     non-matroid unique-key witness `ℬ = {12, 13, 14, 234}`.
3. **Transition Digraph Strong Connectivity & Polynomial-Delay Key Enumeration (`Section 3`):**
   - Greedy minimization `minimizeKey`, minimal-key transition digraph `D_Φ` parameterized by any
     valid key reducer, repaired disjoint forward-chaining layers `layer`, base-`(n + 1)`
     reverse-lexicographic potential `revLexPot`, **Lemma 15** (strong connectivity of `D_Φ`),
     explicit refutation of the literal `V \ L_i` layer typo, and **Theorem 16** (LIFO
     polynomial-delay enumeration with soundness, completeness, uniqueness, and exact
     `≤ n · |Φ|` forward-chaining check delay per output).
-/

set_option autoImplicit false

namespace PNP.Berczi22HypergraphAndImplicantsCore

open PNP.Berczi22UniqueKeyHornCore

/-! ## Section 1: Sperner Hypergraph Duality & Seymour's Lemma 1 -/

/-- Decidable equality on `Family n := Mask n → Bool`. -/
instance instDecidableEqFamily {n : Nat} : DecidableEq (Family n) := fun F₁ F₂ =>
  if h : maskForallB (fun m => F₁ m == F₂ m) = true then
    isTrue (funext fun m => beq_iff_eq.mp ((maskForallB_eq_true_iff _).mp h m))
  else
    isFalse (fun heq => h ((maskForallB_eq_true_iff _).mpr fun m => beq_iff_eq.mpr (congrFun heq m)))

/-- Negation of `maskDisj`: two masks intersect iff they share a coordinate. -/
theorem not_maskDisj_iff {n : Nat} (A B : Mask n) :
    ¬ maskDisj A B ↔ ∃ u : Fin n, A u = true ∧ B u = true := by
  constructor
  · intro h
    have hnot : ¬ maskSub A (maskCompl B) := fun hs => h ((maskDisj_iff_sub_compl A B).mpr hs)
    rcases exists_mem_not_mem_of_not_maskSub hnot with ⟨u, hAu, hBu⟩
    simp only [maskCompl, Bool.not_eq_false'] at hBu
    exact ⟨u, hAu, hBu⟩
  · rintro ⟨u, hAu, hBu⟩ hdisj
    have := hdisj u hAu; rw [hBu] at this; cases this

/-- `T` is a transversal (hitting set) of `ℬ` if `T ∩ E ≠ ∅` for every `E ∈ ℬ`. -/
def IsTransversal {n : Nat} (B : Family n) (T : Mask n) : Prop :=
  ∀ E : Mask n, B E = true → ¬ maskDisj T E

/-- Decidability of `IsTransversal`. -/
instance instDecidableIsTransversal {n : Nat} (B : Family n) (T : Mask n) :
    Decidable (IsTransversal B T) := by unfold IsTransversal; infer_instance

/-- `T` is a minimal transversal of `ℬ` (`T ∈ ℬ^d`). -/
def IsMinTransversal {n : Nat} (B : Family n) (T : Mask n) : Prop :=
  IsTransversal B T ∧ ∀ T' : Mask n, IsTransversal B T' → maskSub T' T → T' = T

/-- Decidability of `IsMinTransversal`. -/
instance instDecidableIsMinTransversal {n : Nat} (B : Family n) (T : Mask n) :
    Decidable (IsMinTransversal B T) := by unfold IsMinTransversal; infer_instance

/-- The dual hypergraph `ℬ^d` of inclusion-minimal transversals of `ℬ`. -/
def minTrans {n : Nat} (B : Family n) : Family n := fun T => decide (IsMinTransversal B T)

/-- Membership characterization of `minTrans`. -/
theorem mem_minTrans_iff {n : Nat} (B : Family n) (T : Mask n) :
    minTrans B T = true ↔ IsMinTransversal B T := by simp [minTrans]

/-- The family `ℬ*` of independent sets (`S` such that `V \ S` is a transversal of `ℬ`). -/
def indepSets {n : Nat} (B : Family n) : Family n := fun S => decide (IsTransversal B (maskCompl S))

/-- `S ∈ ℬ*` iff no hyperedge `E ∈ ℬ` satisfies `E ⊆ S`. -/
theorem mem_indepSets_iff {n : Nat} (B : Family n) (S : Mask n) :
    indepSets B S = true ↔ ∀ E : Mask n, B E = true → ¬ maskSub E S := by
  rw [indepSets, decide_eq_true_eq]; unfold IsTransversal; constructor
  · intro h E hE hsub
    exact h E hE (maskDisj_symm ((maskDisj_iff_sub_compl E (maskCompl S)).mpr (by simpa using hsub)))
  · intro h E hE hdisj; apply h E hE
    simpa using (maskDisj_iff_sub_compl E (maskCompl S)).mp (maskDisj_symm hdisj)

/-- The subhypergraph `ℬ_S = {E ∈ ℬ | E ⊆ S}` induced by `S`. -/
def restrict {n : Nat} (B : Family n) (S : Mask n) : Family n :=
  fun E => B E && decide (maskSub E S)

/-- Membership characterization of `restrict`. -/
theorem mem_restrict_iff {n : Nat} (B : Family n) (S E : Mask n) :
    restrict B S E = true ↔ B E = true ∧ maskSub E S := by simp [restrict]

/-- Raw projection `{S ∩ E | E ∈ ℬ}` prior to taking inclusion-minimal members. -/
def InProjRaw {n : Nat} (B : Family n) (S X : Mask n) : Prop :=
  ∃ E : Mask n, B E = true ∧ X = maskInter S E

/-- Decidability of `InProjRaw`. -/
instance instDecidableInProjRaw {n : Nat} (B : Family n) (S X : Mask n) :
    Decidable (InProjRaw B S X) := by unfold InProjRaw; infer_instance

/-- `X` belongs to the projection `ℬ^S = min'l {S ∩ E | E ∈ ℬ}`. -/
def IsMinProj {n : Nat} (B : Family n) (S X : Mask n) : Prop :=
  InProjRaw B S X ∧ ∀ Y : Mask n, InProjRaw B S Y → maskSub Y X → Y = X

/-- Decidability of `IsMinProj`. -/
instance instDecidableIsMinProj {n : Nat} (B : Family n) (S X : Mask n) :
    Decidable (IsMinProj B S X) := by unfold IsMinProj; infer_instance

/-- The projection hypergraph `ℬ^S = min'l {S ∩ E | E ∈ ℬ}`. -/
def project {n : Nat} (B : Family n) (S : Mask n) : Family n := fun X => decide (IsMinProj B S X)

/-- Membership characterization of `project`. -/
theorem mem_project_iff {n : Nat} (B : Family n) (S X : Mask n) :
    project B S X = true ↔ IsMinProj B S X := by simp [project]

/-- The union `⋃ ℬ` of all hyperedges in `ℬ`. -/
def unionFam {n : Nat} (B : Family n) : Mask n := fun v => maskExistsB fun E => B E && E v

/-- Membership characterization of `unionFam`. -/
theorem mem_unionFam_iff {n : Nat} (B : Family n) (v : Fin n) :
    unionFam B v = true ↔ ∃ E : Mask n, B E = true ∧ E v = true := by
  simp [unionFam, maskExistsB_eq_true_iff]

/-- Every dual `ℬ^d` is Sperner. -/
theorem isSperner_minTrans {n : Nat} (B : Family n) : IsSperner (minTrans B) := by
  intro A C hA hC hsub; rw [mem_minTrans_iff] at hA hC; exact hC.2 A hA.1 hsub

/-- Every projection `ℬ^S` is Sperner. -/
theorem isSperner_project {n : Nat} (B : Family n) (S : Mask n) : IsSperner (project B S) := by
  intro A C hA hC hsub; rw [mem_project_iff] at hA hC; exact hC.2 A hA.1 hsub

/-- Every transversal of `ℬ` contains a minimal transversal in `ℬ^d`. -/
theorem exists_minTrans_sub {n : Nat} {B : Family n} {T : Mask n} (hT : IsTransversal B T) :
    ∃ T₀ : Mask n, minTrans B T₀ = true ∧ maskSub T₀ T := by
  rcases exists_minimal_sub (IsTransversal B) hT with ⟨T₀, htr, hsub, hmin⟩
  exact ⟨T₀, (mem_minTrans_iff B T₀).mpr ⟨htr, hmin⟩, hsub⟩

/-- A subset `A` hits every minimal transversal of `ℬ` iff some `E ∈ ℬ` satisfies `E ⊆ A`. -/
theorem isTransversal_minTrans_iff {n : Nat} (B : Family n) (A : Mask n) :
    IsTransversal (minTrans B) A ↔ ∃ E : Mask n, B E = true ∧ maskSub E A := by
  constructor
  · intro hA
    apply Decidable.byContradiction
    intro hno
    have htr : IsTransversal B (maskCompl A) := fun E hE hdisj => by
      apply hno
      have h1 := (maskDisj_iff_sub_compl E (maskCompl A)).mp (maskDisj_symm hdisj)
      exact ⟨E, hE, by simpa using h1⟩
    rcases exists_minTrans_sub htr with ⟨T₀, hT₀, hsub⟩
    exact hA T₀ hT₀ (maskDisj_symm ((maskDisj_iff_sub_compl T₀ A).mpr hsub))
  · rintro ⟨E, hE, hsub⟩ T hT hdisj
    rw [mem_minTrans_iff] at hT
    apply hT.1 E hE
    intro u hTu
    cases hEu : E u with
    | false => rfl
    | true => have hf := maskDisj_symm hdisj u hTu; rw [hsub u hEu] at hf; cases hf

/-- Involution of transversal duality on Sperner hypergraphs: `(ℬ^d)^d = ℬ`. -/
theorem minTrans_minTrans_eq {n : Nat} {B : Family n} (hB : IsSperner B) :
    minTrans (minTrans B) = B := by
  funext A; apply Bool.eq_iff_iff.mpr; rw [mem_minTrans_iff]
  constructor
  · rintro ⟨hAtr, hAmin⟩
    rcases (isTransversal_minTrans_iff B A).mp hAtr with ⟨E, hE, hEA⟩
    have hEtr := (isTransversal_minTrans_iff B E).mpr ⟨E, hE, maskSub_refl E⟩
    exact (hAmin E hEtr hEA) ▸ hE
  · intro hBA
    refine ⟨(isTransversal_minTrans_iff B A).mpr ⟨A, hBA, maskSub_refl A⟩, fun A' hA' hsub => ?_⟩
    rcases (isTransversal_minTrans_iff B A').mp hA' with ⟨E, hE, hEA'⟩
    exact maskSub_antisymm hsub ((hB E A hE hBA (maskSub_trans hEA' hsub)) ▸ hEA')

/-- For every Sperner hypergraph `ℬ`, `⋃ (ℬ^d) = ⋃ ℬ`. -/
theorem unionFam_minTrans_eq {n : Nat} {B : Family n} (hB : IsSperner B) :
    unionFam (minTrans B) = unionFam B := by
  funext v; apply Bool.eq_iff_iff.mpr; rw [mem_unionFam_iff, mem_unionFam_iff]
  constructor
  · rintro ⟨T, hT, hvT⟩
    rw [mem_minTrans_iff] at hT
    have hnot : ¬ IsTransversal B (maskErase T v) := fun htr => by
      have hv := congrFun (hT.2 (maskErase T v) htr (maskErase_sub T v)) v
      simp [maskErase, hvT] at hv
    have hex : ∃ E : Mask n, B E = true ∧ maskDisj (maskErase T v) E := by
      apply Decidable.byContradiction; intro hno; exact hnot (fun E hE hd => hno ⟨E, hE, hd⟩)
    rcases hex with ⟨E, hE, hdisj⟩
    refine ⟨E, hE, ?_⟩
    cases hEv : E v with
    | true => rfl
    | false =>
        exfalso; apply hT.1 E hE; intro u hTu
        by_cases huv : u = v
        · subst huv; exact hEv
        · exact hdisj u (by simp [maskErase, hTu, huv])
  · rintro ⟨E, hE, hvE⟩
    let cand : Mask n := maskInsert v (maskCompl E)
    have htr : IsTransversal B cand := fun E' hE' hdisj => by
      have hsub : maskSub E' (maskErase E v) := fun u hEu => by
        have hcf := maskDisj_symm hdisj u hEu
        simp only [cand, maskInsert, maskCompl, Bool.or_eq_false_iff, Bool.not_eq_false',
          decide_eq_false_iff_not] at hcf
        simp [maskErase, hcf.1, hcf.2]
      have hv' := hsub v ((hB E' E hE' hE (maskSub_trans hsub (maskErase_sub E v))) ▸ hvE)
      simp [maskErase] at hv'
    rcases exists_minTrans_sub htr with ⟨T, hT, hTsub⟩
    refine ⟨T, hT, ?_⟩
    rw [mem_minTrans_iff] at hT
    cases hTv : T v with
    | true => rfl
    | false =>
        exfalso; apply hT.1 E hE; intro u hTu
        have hc := hTsub u hTu
        simp only [cand, maskInsert, maskCompl, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hc
        cases hc with
        | inl hEf => exact hEf
        | inr huv => subst huv; rw [hTu] at hTv; cases hTv

/-- **Lemma 1 (Seymour 1973, Part 1):** `(ℬ_S)^d = (ℬ^d)^S`. -/
theorem lemma1_seymour_restrict {n : Nat} (B : Family n) (S : Mask n) :
    minTrans (restrict B S) = project (minTrans B) S := by
  have hchar : ∀ T : Mask n,
      IsTransversal (restrict B S) T ↔
        ∃ T₀ : Mask n, minTrans B T₀ = true ∧ maskSub (maskInter S T₀) T := by
    intro T; constructor
    · intro hT
      have htr : IsTransversal B (maskUnion T (maskCompl S)) := fun E hE hdisj => by
        by_cases hES : maskSub E S
        · exact hT E ((mem_restrict_iff B S E).mpr ⟨hE, hES⟩) (fun u hTu => hdisj u (by simp [maskUnion, hTu]))
        · rcases exists_mem_not_mem_of_not_maskSub hES with ⟨u, hEu, hSu⟩
          have hf := hdisj u (by simp [maskUnion, maskCompl, hSu]); rw [hEu] at hf; cases hf
      rcases exists_minTrans_sub htr with ⟨T₀, hT₀, hsub⟩
      refine ⟨T₀, hT₀, fun u hu => ?_⟩
      simp only [maskInter, Bool.and_eq_true] at hu
      have hU := hsub u hu.2; simp [maskUnion, maskCompl, hu.1] at hU; exact hU
    · rintro ⟨T₀, hT₀, hsub⟩ E hE hdisj
      rw [mem_restrict_iff] at hE; rw [mem_minTrans_iff] at hT₀
      apply hT₀.1 E hE.1; intro u hTu
      cases hEu : E u with
      | false => rfl
      | true => have hf := hdisj u (hsub u (by simp [maskInter, hE.2 u hEu, hTu])); rw [hEu] at hf; cases hf
  funext X; apply Bool.eq_iff_iff.mpr; rw [mem_minTrans_iff, mem_project_iff]
  constructor
  · rintro ⟨hXtr, hXmin⟩
    rcases (hchar X).mp hXtr with ⟨T₀, hT₀, hsub⟩
    have hEq := hXmin (maskInter S T₀) ((hchar _).mpr ⟨T₀, hT₀, maskSub_refl _⟩) hsub
    refine ⟨⟨T₀, hT₀, hEq.symm⟩, fun Y hY hYX => ?_⟩
    rcases hY with ⟨T₁, hT₁, rfl⟩
    exact hXmin (maskInter S T₁) ((hchar _).mpr ⟨T₁, hT₁, maskSub_refl _⟩) hYX
  · rintro ⟨⟨T₀, hT₀, rfl⟩, hmin⟩
    refine ⟨(hchar _).mpr ⟨T₀, hT₀, maskSub_refl _⟩, fun T' hT' hsub => ?_⟩
    rcases (hchar T').mp hT' with ⟨T₁, hT₁, hsub1⟩
    exact maskSub_antisymm hsub ((hmin (maskInter S T₁) ⟨T₁, hT₁, rfl⟩ (maskSub_trans hsub1 hsub)) ▸ hsub1)

/-- **Lemma 1 (Seymour 1973, Part 2):** `(ℬ^S)^d = (ℬ^d)_S`. -/
theorem lemma1_seymour_project {n : Nat} (B : Family n) (S : Mask n) :
    minTrans (project B S) = restrict (minTrans B) S := by
  have hchar : ∀ T : Mask n, IsTransversal (project B S) T ↔ IsTransversal B (maskInter S T) := by
    intro T; constructor
    · intro hT E hE hdisj
      rcases exists_minimal_sub (InProjRaw B S) ⟨E, hE, rfl⟩ with ⟨M, hMraw, hMsub, hMmin⟩
      apply hT M ((mem_project_iff B S M).mpr ⟨hMraw, hMmin⟩)
      intro u hTu
      cases hMu : M u with
      | false => rfl
      | true =>
          have hSE := hMsub u hMu; simp only [maskInter, Bool.and_eq_true] at hSE
          have hf := hdisj u (by simp [maskInter, hSE.1, hTu]); rw [hSE.2] at hf; cases hf
    · intro hT M hM hdisj
      rw [mem_project_iff] at hM; rcases hM.1 with ⟨E, hE, rfl⟩
      apply hT E hE; intro u hu
      simp only [maskInter, Bool.and_eq_true] at hu
      cases hEu : E u with
      | false => rfl
      | true => have hf := hdisj u hu.2; simp [maskInter, hu.1, hEu] at hf
  funext T; apply Bool.eq_iff_iff.mpr; rw [mem_minTrans_iff, mem_restrict_iff, mem_minTrans_iff]
  constructor
  · rintro ⟨hTtr, hTmin⟩
    have hST := (hchar T).mp hTtr
    have hidem : maskInter S (maskInter S T) = maskInter S T := by
      funext u; simp only [maskInter]; cases S u <;> cases T u <;> rfl
    have hIntTr : IsTransversal (project B S) (maskInter S T) := by
      rw [hchar, hidem]; exact hST
    have hEq := hTmin (maskInter S T) hIntTr (maskInter_sub_right S T)
    have hTS : maskSub T S := fun u hTu => by
      have := hEq ▸ hTu; simp only [maskInter, Bool.and_eq_true] at this; exact this.1
    refine ⟨⟨hEq ▸ hST, fun T' hT' hsub => ?_⟩, hTS⟩
    have hT'S : maskInter S T' = T' := by
      funext u; cases hT'u : T' u with
      | false => simp [maskInter, hT'u]
      | true => simp [maskInter, hT'u, hTS u (hsub u hT'u)]
    have hT'p : IsTransversal (project B S) T' := by rw [hchar, hT'S]; exact hT'
    exact hTmin T' hT'p hsub
  · rintro ⟨⟨hTtr, hTmin⟩, hTS⟩
    have hST : maskInter S T = T := by
      funext u; cases hTu : T u with
      | false => simp [maskInter, hTu]
      | true => simp [maskInter, hTu, hTS u hTu]
    have hTp : IsTransversal (project B S) T := by rw [hchar, hST]; exact hTtr
    refine ⟨hTp, fun T' hT' hsub => ?_⟩
    have hEq := hTmin (maskInter S T') ((hchar T').mp hT')
      (maskSub_trans (maskInter_sub_right S T') hsub)
    exact maskSub_antisymm hsub (hEq ▸ maskInter_sub_right S T')

/-! ## Section 2: Unique-Key Hypergraphs (`Lemmas 2–4`, `Theorem 5`) & Matroid Cuts (`Corollary 6`) -/

/-- **Lemma 2 (Bérczi et al. 2022, with `ℬ ≠ ∅` guard):**
For a nonempty Sperner hypergraph `ℬ` and `h ≤ Φ_ℬ`, `K(h) ≠ ℬ` iff `h` has an implicate
`A → v` and `ℬ^d` has a minimal transversal `T` disjoint from `A` with `v ∈ T`. -/
theorem lemma2_key_ne_iff {n : Nat} {B : Family n} (hB : IsSperner B) (hBne : FamNonempty B)
    {h : BoolFn n} (hle : fnLe h (evalPureHornCNF (keyHornCNF B))) :
    minKeys h ≠ B ↔
      ∃ (A : Mask n) (v : Fin n) (T : Mask n),
        IsImplicate h A v ∧ minTrans B T = true ∧ maskDisj T A ∧ T v = true := by
  have hBkeys : ∀ E : Mask n, B E = true → IsKey h E := fun E hE =>
    isKey_of_fnLe hle ((isKey_keyHornCNF_iff hBne E).mpr ⟨E, hE, maskSub_refl E⟩)
  constructor
  · intro hne
    have hexK : ∃ K : Mask n, minKeys h K = true ∧ B K = false := by
      apply Decidable.byContradiction; intro hno; apply hne
      funext E; apply Bool.eq_iff_iff.mpr; constructor
      · intro hKE; cases hBE : B E with
        | true => rfl
        | false => exact absurd ⟨E, hKE, hBE⟩ hno
      · intro hBE
        rcases exists_minimal_sub (IsKey h) (hBkeys E hBE) with ⟨K, hK, hKE, hKmin⟩
        have hKm := (mem_minKeys_iff h K).mpr ⟨hK, hKmin⟩
        have hBK : B K = true := by
          cases h1 : B K with
          | true => rfl
          | false => exact absurd ⟨K, hKm, h1⟩ hno
        exact (hB K E hBK hBE hKE) ▸ hKm
    rcases hexK with ⟨K, hKm, hBKf⟩
    rw [mem_minKeys_iff] at hKm
    have htr : IsTransversal B (maskCompl K) := fun E hE hdisj => by
      have hEK : maskSub E K := by
        simpa using (maskDisj_iff_sub_compl E (maskCompl K)).mp (maskDisj_symm hdisj)
      have hEq := hKm.2 E (hBkeys E hE) hEK
      rw [hEq] at hE; rw [hE] at hBKf; cases hBKf
    rcases exists_minTrans_sub htr with ⟨T, hT, hTsub⟩
    rcases hBne with ⟨E₀, hE₀⟩
    rcases (not_maskDisj_iff T E₀).mp (((mem_minTrans_iff B T).mp hT).1 E₀ hE₀) with ⟨v, hvT, _⟩
    exact ⟨K, v, T, hKm.1 v, hT, (maskDisj_iff_sub_compl T K).mpr hTsub, hvT⟩
  · rintro ⟨A, v, T, himp, hT, hdisj, hvT⟩
    have hTm := (mem_minTrans_iff B T).mp hT
    have hnot : ¬ IsTransversal B (maskErase T v) := fun htr => by
      have hv := congrFun (hTm.2 (maskErase T v) htr (maskErase_sub T v)) v
      simp [maskErase, hvT] at hv
    have hexE : ∃ E : Mask n, B E = true ∧ maskDisj (maskErase T v) E := by
      apply Decidable.byContradiction; intro hno; exact hnot (fun E hE hd => hno ⟨E, hE, hd⟩)
    rcases hexE with ⟨E, hE, hEd⟩
    have hkey : IsKey h (maskCompl T) := fun u x hx hsub => by
      have hAx := maskSub_trans ((maskDisj_iff_sub_compl A T).mp (maskDisj_symm hdisj)) hsub
      have hxv := himp x hx hAx
      have hEx : maskSub E x := fun w hEw => by
        by_cases hwv : w = v
        · exact hwv ▸ hxv
        · cases hTw : T w with
          | false => exact hsub w (by simp [maskCompl, hTw])
          | true => have hf := hEd w (by simp [maskErase, hTw, hwv]); rw [hEw] at hf; cases hf
      have hPhi := (evalPureHornCNF_keyHornCNF_iff B x).mp (hle x hx)
      rw [hPhi E hE hEx]; rfl
    rcases exists_minimal_sub (IsKey h) hkey with ⟨K, hK, hKsub, hKmin⟩
    intro heq
    have hBK : B K = true := by
      have hKm := (mem_minKeys_iff h K).mpr ⟨hK, hKmin⟩; rw [heq] at hKm; exact hKm
    exact hTm.1 K hBK (maskDisj_symm ((maskDisj_iff_sub_compl K T).mpr hKsub))

/-- **Lemma 3 (Bérczi et al. 2022, general form with `ℬ ≠ ∅` guard):**
`K(h) = ℬ` iff every implicate `A → v` of `h` with `A ∈ ℬ*` satisfies `v ∉ ⋃ (ℬ^{V \ A})`. -/
theorem lemma3_key_eq_iff {n : Nat} {B : Family n} (hB : IsSperner B) (hBne : FamNonempty B)
    {h : BoolFn n} (hle : fnLe h (evalPureHornCNF (keyHornCNF B))) :
    minKeys h = B ↔
      ∀ (A : Mask n) (v : Fin n),
        IsImplicate h A v → indepSets B A = true →
          unionFam (project B (maskCompl A)) v = false := by
  have hunion : ∀ A : Mask n,
      unionFam (project B (maskCompl A)) = unionFam (restrict (minTrans B) (maskCompl A)) := fun A => by
    rw [← unionFam_minTrans_eq (isSperner_project B (maskCompl A)), lemma1_seymour_project]
  constructor
  · intro heq A v himp _
    cases hu : unionFam (project B (maskCompl A)) v with
    | false => rfl
    | true =>
        exfalso
        rw [hunion A, mem_unionFam_iff] at hu
        rcases hu with ⟨T, hTr, hvT⟩; rw [mem_restrict_iff] at hTr
        exact (lemma2_key_ne_iff hB hBne hle).mpr
          ⟨A, v, T, himp, hTr.1, (maskDisj_iff_sub_compl T A).mpr hTr.2, hvT⟩ heq
  · intro hall
    apply Decidable.byContradiction; intro hne
    rcases (lemma2_key_ne_iff hB hBne hle).mp hne with ⟨A, v, T, himp, hT, hdisj, hvT⟩
    have hAind : indepSets B A = true := (mem_indepSets_iff B A).mpr fun E hE hEA =>
      ((mem_minTrans_iff B T).mp hT).1 E hE fun u hTu => by
        cases hEu : E u with
        | false => rfl
        | true => have hf := hdisj u hTu; rw [hEA u hEu] at hf; cases hf
    have hvf := hall A v himp hAind
    rw [hunion A] at hvf
    have hvt := (mem_unionFam_iff (restrict (minTrans B) (maskCompl A)) v).mpr
      ⟨T, (mem_restrict_iff _ _ _).mpr ⟨hT, (maskDisj_iff_sub_compl T A).mp hdisj⟩, hvT⟩
    rw [hvt] at hvf; cases hvf

/-- **Lemma 3 (non-trivial implicate form):**
Under the same hypotheses, `K(h) = ℬ` iff every non-trivial implicate `A → v` (`v ∉ A`) with
`A ∈ ℬ*` satisfies `v ∈ (V \ A) \ ⋃ (ℬ^{V \ A})`. -/
theorem lemma3_key_eq_nontrivial_iff {n : Nat} {B : Family n} (hB : IsSperner B)
    (hBne : FamNonempty B) {h : BoolFn n} (hle : fnLe h (evalPureHornCNF (keyHornCNF B))) :
    minKeys h = B ↔
      ∀ (A : Mask n) (v : Fin n),
        IsImplicate h A v → indepSets B A = true → A v = false →
          maskDiff (maskCompl A) (unionFam (project B (maskCompl A))) v = true := by
  rw [lemma3_key_eq_iff hB hBne hle]
  constructor
  · intro h A v himp hA hAv; simp [maskDiff, maskCompl, hAv, h A v himp hA]
  · intro h A v himp hA
    cases hAv : A v with
    | false =>
        have hd := h A v himp hA hAv
        simpa [maskDiff, maskCompl, hAv] using hd
    | true =>
        cases hu : unionFam (project B (maskCompl A)) v with
        | false => rfl
        | true =>
            exfalso; rw [mem_unionFam_iff] at hu
            rcases hu with ⟨X, hX, hvX⟩; rw [mem_project_iff] at hX
            rcases hX.1 with ⟨E, _, rfl⟩; simp [maskInter, maskCompl, hAv] at hvX

/-- Safe additional pure Horn clauses `Ψ(ℬ) = {A → v | A ∈ ℬ*, v ∉ ⋃ (ℬ^{V \ A})}`. -/
def inSafeImplicates {n : Nat} (B : Family n) (c : PureHornClause n) : Prop :=
  indepSets B c.body = true ∧ unionFam (project B (maskCompl c.body)) c.head = false

/-- **Lemma 4 (Bérczi et al. 2022, with `ℬ ≠ ∅` guard):**
For nonempty Sperner `ℬ` and clauses `φ` none of which is an implicate of `Φ_ℬ`,
`K(φ ∧ Φ_ℬ) = ℬ` iff every clause in `φ` lies in `Ψ(ℬ)`. -/
theorem lemma4_safe_clauses_iff {n : Nat} {B : Family n} (hB : IsSperner B) (hBne : FamNonempty B)
    (φ : PureHornCNF n)
    (hnonimp : ∀ c ∈ φ, ¬ IsImplicate (evalPureHornCNF (keyHornCNF B)) c.body c.head) :
    minKeys (evalPureHornCNF (φ ++ keyHornCNF B)) = B ↔ ∀ c ∈ φ, inSafeImplicates B c := by
  have hle : fnLe (evalPureHornCNF (φ ++ keyHornCNF B)) (evalPureHornCNF (keyHornCNF B)) := by
    intro x hx; rw [evalPureHornCNF_append, Bool.and_eq_true] at hx; exact hx.2
  constructor
  · intro hK c hc
    have hbodyInd : indepSets B c.body = true := (mem_indepSets_iff B c.body).mpr fun E hE hEc =>
      hnonimp c hc (((isKey_keyHornCNF_iff hBne c.body).mpr ⟨E, hE, hEc⟩) c.head)
    have himp : IsImplicate (evalPureHornCNF (φ ++ keyHornCNF B)) c.body c.head := fun x hx hsub =>
      (evalPureHornCNF_eq_true_iff _ x).mp hx c (List.mem_append_left _ hc) hsub
    exact ⟨hbodyInd, (lemma3_key_eq_iff hB hBne hle).mp hK c.body c.head himp hbodyInd⟩
  · intro hall
    apply Decidable.byContradiction; intro hne
    rcases (lemma2_key_ne_iff hB hBne hle).mp hne with ⟨A, v, T, himp, hT, hdisj, hvT⟩
    have hTm := (mem_minTrans_iff B T).mp hT
    have hsat : evalPureHornCNF (φ ++ keyHornCNF B) (maskCompl T) = true := by
      rw [evalPureHornCNF_append, Bool.and_eq_true]
      refine ⟨(evalPureHornCNF_eq_true_iff φ _).mpr fun c hc hcsub => ?_,
        (evalPureHornCNF_keyHornCNF_iff B _).mpr fun E hE hET =>
          absurd (maskDisj_symm ((maskDisj_iff_sub_compl E T).mpr hET)) (hTm.1 E hE)⟩
      have hTsub : maskSub T (maskCompl c.body) :=
        (maskDisj_iff_sub_compl T c.body).mp (maskDisj_symm ((maskDisj_iff_sub_compl c.body T).mpr hcsub))
      have hvf := (hall c hc).2
      rw [← unionFam_minTrans_eq (isSperner_project B (maskCompl c.body)),
        lemma1_seymour_project] at hvf
      cases hTc : T c.head with
      | false => simp [maskCompl, hTc]
      | true =>
          exfalso
          have hvt := (mem_unionFam_iff (restrict (minTrans B) (maskCompl c.body)) c.head).mpr
            ⟨T, (mem_restrict_iff _ _ _).mpr ⟨hT, hTsub⟩, hTc⟩
          rw [hvt] at hvf; cases hvf
    have hcv := himp (maskCompl T) hsat ((maskDisj_iff_sub_compl A T).mp (maskDisj_symm hdisj))
    simp [maskCompl, hvT] at hcv

/-- A Sperner hypergraph `ℬ` is a unique-key hypergraph if `Φ_ℬ` is the unique pure Horn
function with minimal-key family `ℬ`. -/
def IsUniqueKeyHypergraph {n : Nat} (B : Family n) : Prop :=
  ∀ h : BoolFn n, IsPureHorn h → minKeys h = B → h = evalPureHornCNF (keyHornCNF B)

/-- **Theorem 5 (Bérczi et al. 2022, Master Structural Characterization with `ℬ ≠ ∅` guard):**
A nonempty Sperner hypergraph `ℬ` is unique-key iff for every `T ∈ ℬ^d` and `v ∉ T`, there
exists `T' ∈ ℬ^d` with `T' ≠ T` and `T' ⊆ T ∪ {v}`. -/
theorem theorem5_unique_key_hypergraph_iff {n : Nat} {B : Family n}
    (hB : IsSperner B) (hBne : FamNonempty B) :
    IsUniqueKeyHypergraph B ↔
      ∀ T : Mask n, minTrans B T = true → ∀ v : Fin n, T v = false →
        ∃ T' : Mask n, minTrans B T' = true ∧ T' ≠ T ∧ maskSub T' (maskInsert v T) := by
  constructor
  · intro huk T hT v hvT
    let A : Mask n := maskCompl (maskInsert v T)
    have hAv : A v = false := by simp [A, maskCompl, maskInsert]
    have hAind : indepSets B A = true := (mem_indepSets_iff B A).mpr fun E hE hEA =>
      ((mem_minTrans_iff B T).mp hT).1 E hE fun u hTu => by
        cases hEu : E u with
        | false => rfl
        | true => have hAu := hEA u hEu; simp [A, maskCompl, maskInsert, hTu] at hAu
    have hsatA : evalPureHornCNF (keyHornCNF B) A = true :=
      (evalPureHornCNF_keyHornCNF_iff B A).mpr fun E hE hEA =>
        absurd hEA ((mem_indepSets_iff B A).mp hAind E hE)
    have hnotimp : ¬ IsImplicate (evalPureHornCNF (keyHornCNF B)) A v := fun himp => by
      have := himp A hsatA (maskSub_refl A); rw [hAv] at this; cases this
    have hvU : unionFam (project B (maskCompl A)) v = true := by
      cases hu : unionFam (project B (maskCompl A)) v with
      | true => rfl
      | false =>
          exfalso
          let φ : PureHornCNF n := [⟨A, v⟩]
          have hK := (lemma4_safe_clauses_iff hB hBne φ (by simp [φ, hnotimp])).mpr
            (by intro c hc; simp [φ] at hc; subst hc; exact ⟨hAind, hu⟩)
          have hval := congrFun (huk _ ⟨φ ++ keyHornCNF B, fun _ => rfl⟩ hK) A
          rw [hsatA, evalPureHornCNF_append, Bool.and_eq_true] at hval
          have hc := (evalPureHornCNF_eq_true_iff φ A).mp hval.1 ⟨A, v⟩ (by simp [φ]) (maskSub_refl A)
          rw [hAv] at hc; cases hc
    rw [← unionFam_minTrans_eq (isSperner_project B (maskCompl A)), lemma1_seymour_project,
      maskCompl_compl, mem_unionFam_iff] at hvU
    rcases hvU with ⟨T', hTr, hvT'⟩; rw [mem_restrict_iff] at hTr
    refine ⟨T', hTr.1, fun heq => ?_, hTr.2⟩
    subst heq; rw [hvT] at hvT'; cases hvT'
  · intro hswap h hph hKh
    have hle : fnLe h (evalPureHornCNF (keyHornCNF B)) :=
      fnLe_keyHornCNF_of_keys fun E hE => ((mem_minKeys_iff h E).mp (hKh.symm ▸ hE)).1
    rcases hph with ⟨Φ, hΦ⟩
    funext x; apply Bool.eq_iff_iff.mpr
    refine ⟨fun hx => hle x hx, fun hPhi => ?_⟩
    rw [← hΦ x, evalPureHornCNF_eq_true_iff]
    intro c hc hcx
    by_cases himpPhi : IsImplicate (evalPureHornCNF (keyHornCNF B)) c.body c.head
    · exact himpPhi x hPhi hcx
    · exfalso
      have himph : IsImplicate h c.body c.head := fun y hy hcy =>
        (evalPureHornCNF_eq_true_iff Φ y).mp (hΦ y ▸ hy) c hc hcy
      have hAind : indepSets B c.body = true := (mem_indepSets_iff B c.body).mpr fun E hE hEc =>
        himpPhi (((isKey_keyHornCNF_iff hBne c.body).mpr ⟨E, hE, hEc⟩) c.head)
      have hAv : c.body c.head = false := by
        cases h1 : c.body c.head with
        | false => rfl
        | true => exfalso; exact himpPhi (fun _ _ hsub => hsub c.head h1)
      have hvf := (lemma3_key_eq_iff hB hBne hle).mp hKh c.body c.head himph hAind
      have hAinsInd : indepSets B (maskInsert c.head c.body) = true :=
        (mem_indepSets_iff B _).mpr fun E hE hEsub => by
          have hnotEA := (mem_indepSets_iff B c.body).mp hAind E hE
          have hinter : maskInter (maskCompl c.body) E = maskSingle c.head := by
            funext u; by_cases hu : u = c.head
            · subst hu
              rcases exists_mem_not_mem_of_not_maskSub hnotEA with ⟨w, hEw, hAw⟩
              have hwi := hEsub w hEw
              simp only [maskInsert, hAw, Bool.false_or, decide_eq_true_eq] at hwi
              simp [maskInter, maskCompl, hAv, hwi ▸ hEw, maskSingle]
            · cases hEu : E u with
              | false => simp [maskInter, hEu, maskSingle, hu]
              | true =>
                  have hui := hEsub u hEu
                  simp only [maskInsert, hu, decide_false, Bool.or_false] at hui
                  simp [maskInter, maskCompl, hui, maskSingle, hu]
          have hminProj : project B (maskCompl c.body) (maskSingle c.head) = true := by
            rw [mem_project_iff]
            refine ⟨⟨E, hE, hinter.symm⟩, ?_⟩
            rintro Y ⟨E', hE', rfl⟩ hYsub
            apply maskSub_antisymm hYsub
            intro u hu; simp only [maskSingle, decide_eq_true_eq] at hu; subst hu
            rcases exists_mem_not_mem_of_not_maskSub
              ((mem_indepSets_iff B c.body).mp hAind E' hE') with ⟨w, hE'w, hAw⟩
            have hwY : maskInter (maskCompl c.body) E' w = true := by
              simp [maskInter, maskCompl, hAw, hE'w]
            have hws := hYsub w hwY; simp only [maskSingle, decide_eq_true_eq] at hws
            exact hws ▸ hwY
          have hvt := (mem_unionFam_iff _ c.head).mpr
            ⟨maskSingle c.head, hminProj, by simp [maskSingle]⟩
          rw [hvt] at hvf; cases hvf
      have htr : IsTransversal B (maskCompl (maskInsert c.head c.body)) := by
        simpa [indepSets] using hAinsInd
      rcases exists_minTrans_sub htr with ⟨T, hT, hTsub⟩
      have hTv : T c.head = false := by
        cases h1 : T c.head with
        | false => rfl
        | true => have := hTsub c.head h1; simp [maskCompl, maskInsert] at this
      rcases hswap T hT c.head hTv with ⟨T', hT', hne, hT'sub⟩
      have hT'v : T' c.head = true := by
        cases h1 : T' c.head with
        | true => rfl
        | false =>
            exfalso
            have hT'T : maskSub T' T := fun u hu => by
              have hi := hT'sub u hu
              simp only [maskInsert, Bool.or_eq_true, decide_eq_true_eq] at hi
              cases hi with
              | inl ht => exact ht
              | inr heq => subst heq; rw [hu] at h1; cases h1
            exact hne (isSperner_minTrans B T' T hT' hT hT'T)
      have hT'A : maskSub T' (maskCompl c.body) := fun u hu => by
        have hi := hT'sub u hu
        simp only [maskInsert, Bool.or_eq_true, decide_eq_true_eq] at hi
        cases hi with
        | inl hTu =>
            have h1 := hTsub u hTu
            simp only [maskCompl, maskInsert, Bool.or_eq_false_iff, Bool.not_eq_true'] at h1
            simp [maskCompl, h1.1]
        | inr heq => subst heq; simp [maskCompl, hAv]
      rw [← unionFam_minTrans_eq (isSperner_project B (maskCompl c.body)),
        lemma1_seymour_project] at hvf
      have hvt := (mem_unionFam_iff (restrict (minTrans B) (maskCompl c.body)) c.head).mpr
        ⟨T', (mem_restrict_iff _ _ _).mpr ⟨hT', hT'A⟩, hT'v⟩
      rw [hvt] at hvf; cases hvf

/-- A finite matroid on `Fin n` specified by its family of bases. -/
structure FiniteMatroid (n : Nat) where
  -- Basis family of the matroid.
  bases : Family n
  -- Nonemptiness of the basis family.
  nonempty : FamNonempty bases
  -- Standard basis-exchange axiom.
  exchange : ∀ B₁ B₂ : Mask n, bases B₁ = true → bases B₂ = true →
    ∀ x : Fin n, B₁ x = true → B₂ x = false →
      ∃ y : Fin n, B₂ y = true ∧ B₁ y = false ∧ bases (maskInsert y (maskErase B₁ x)) = true

/-- A matroid is loopless if every element lies in at least one basis. -/
def IsLoopless {n : Nat} (M : FiniteMatroid n) : Prop :=
  ∀ v : Fin n, ∃ B : Mask n, M.bases B = true ∧ B v = true

/-- The cut (cocircuit) hypergraph of a matroid: minimal transversals of its bases. -/
def matroidCuts {n : Nat} (M : FiniteMatroid n) : Family n := minTrans M.bases

/-- The bases of a finite matroid form a Sperner hypergraph. -/
theorem matroid_bases_isSperner {n : Nat} (M : FiniteMatroid n) : IsSperner M.bases := by
  intro B₁ B₂ hB₁ hB₂ hsub
  apply Decidable.byContradiction; intro hne
  rcases exists_mem_not_mem_of_not_maskSub (fun h => hne (maskSub_antisymm hsub h)) with ⟨x, hx₂, hx₁⟩
  rcases M.exchange B₂ B₁ hB₂ hB₁ x hx₂ hx₁ with ⟨y, hy₁, hy₂, _⟩
  have := hsub y hy₁; rw [hy₂] at this; cases this

private theorem maskCard_split_diff {n : Nat} (A B : Mask n) :
    maskCard A = maskCard (maskInter A B) + maskCard (maskDiff A B) := by
  have h := maskCard_union_add_inter (maskInter A B) (maskDiff A B)
  have hu : maskUnion (maskInter A B) (maskDiff A B) = A := by
    funext w; simp only [maskUnion, maskInter, maskDiff]; cases A w <;> cases B w <;> rfl
  have hi : maskInter (maskInter A B) (maskDiff A B) = maskEmpty := by
    funext w; simp only [maskInter, maskDiff, maskEmpty]; cases A w <;> cases B w <;> rfl
  rw [hu, hi, maskCard_empty] at h; omega

private theorem mask_eq_single_of_card_one {n : Nat} {A : Mask n} {v : Fin n}
    (hc : maskCard A = 1) (hv : A v = true) : A = maskSingle v := by
  apply maskSub_antisymm
  · intro w hw
    by_cases hwv : w = v
    · simp [maskSingle, hwv]
    · exfalso
      have hsub : maskSub (maskInsert v (maskSingle w)) A := fun z hz => by
        simp only [maskInsert, maskSingle, Bool.or_eq_true, decide_eq_true_eq] at hz
        cases hz with | inl h1 => exact h1 ▸ hw | inr h2 => exact h2 ▸ hv
      have hle := maskCard_le_of_sub hsub
      have h1 := maskCard_insert_of_false (A := maskSingle w) (v := v)
        (by simp [maskSingle, Ne.symm hwv])
      have h2 := maskCard_single w
      omega
  · intro w hw; simp only [maskSingle, decide_eq_true_eq] at hw; exact hw ▸ hv

/-- All bases of a finite matroid have the same cardinality. -/
theorem matroid_bases_equicard {n : Nat} (M : FiniteMatroid n) {B₁ B₂ : Mask n}
    (hB₁ : M.bases B₁ = true) (hB₂ : M.bases B₂ = true) : maskCard B₁ = maskCard B₂ := by
  suffices hle : ∀ d : Nat, ∀ A C : Mask n, M.bases A = true → M.bases C = true →
      maskCard (maskDiff A C) = d → maskCard A ≤ maskCard C by
    exact Nat.le_antisymm (hle _ B₁ B₂ hB₁ hB₂ rfl) (hle _ B₂ B₁ hB₂ hB₁ rfl)
  intro d; induction d with
  | zero =>
      intro A C _ _ hd
      have he := (maskCard_eq_zero_iff _).mp hd
      exact maskCard_le_of_sub fun u hu => by
        have h0 := congrFun he u; simpa [maskDiff, maskEmpty, hu] using h0
  | succ d ih =>
      intro A C hA hC hd
      rcases (maskCard_pos_iff _).mp (by omega : 0 < maskCard (maskDiff A C)) with ⟨x, hx⟩
      simp only [maskDiff, Bool.and_eq_true, Bool.not_eq_true'] at hx
      rcases M.exchange A C hA hC x hx.1 hx.2 with ⟨y, hyC, hyA, hA'⟩
      let A' := maskInsert y (maskErase A x)
      have hcardA' : maskCard A' = maskCard A := by
        have h1 := maskCard_insert_of_false (A := maskErase A x) (v := y) (by simp [maskErase, hyA])
        have h2 := maskCard_erase_of_true hx.1
        dsimp only [A']; omega
      have hdiff : maskDiff A' C = maskErase (maskDiff A C) x := by
        funext u; by_cases hux : u = x
        · subst hux
          have hxy : u ≠ y := fun h => by subst h; rw [hx.2] at hyC; cases hyC
          simp [A', maskDiff, maskInsert, maskErase, hxy, hx.2]
        · by_cases huy : u = y
          · subst huy; simp [A', maskDiff, maskInsert, maskErase, hyC]
          · simp [A', maskDiff, maskInsert, maskErase, hux, huy]
      have hd' : maskCard (maskDiff A' C) = d := by
        rw [hdiff]; have := maskCard_erase_of_true (A := maskDiff A C) (v := x)
          (by simp [maskDiff, hx.1, hx.2]); omega
      rw [← hcardA']; exact ih A' C hA' hC hd'

/-- Dual basis exchange derived from standard basis exchange. -/
theorem matroid_dual_exchange {n : Nat} (M : FiniteMatroid n) {B₁ B₂ : Mask n}
    (hB₁ : M.bases B₁ = true) (hB₂ : M.bases B₂ = true) {v : Fin n}
    (hv₂ : B₂ v = true) (hv₁ : B₁ v = false) :
    ∃ u : Fin n, B₁ u = true ∧ B₂ u = false ∧ M.bases (maskInsert v (maskErase B₁ u)) = true := by
  suffices h : ∀ d : Nat, ∀ C : Mask n, M.bases C = true → C v = true →
      maskCard (maskDiff C B₁) = d + 1 →
      ∃ u : Fin n, B₁ u = true ∧ C u = false ∧ M.bases (maskInsert v (maskErase B₁ u)) = true by
    have hvD : maskDiff B₂ B₁ v = true := by simp [maskDiff, hv₂, hv₁]
    have hpos : 0 < maskCard (maskDiff B₂ B₁) := (maskCard_pos_iff _).mpr ⟨v, hvD⟩
    exact h (maskCard (maskDiff B₂ B₁) - 1) B₂ hB₂ hv₂ (by omega)
  intro d; induction d with
  | zero =>
      intro C hC hvC hd
      have hnot : ¬ maskSub B₁ C := fun hsub => by
        have := matroid_bases_isSperner M B₁ C hB₁ hC hsub; rw [this, hvC] at hv₁; cases hv₁
      rcases exists_mem_not_mem_of_not_maskSub hnot with ⟨u, hu₁, huC⟩
      have hDC : maskDiff C B₁ = maskSingle v :=
        mask_eq_single_of_card_one hd (by simp [maskDiff, hvC, hv₁])
      have hcardEq := matroid_bases_equicard M hC hB₁
      have hsC := maskCard_split_diff C B₁
      have hsB := maskCard_split_diff B₁ C
      have hint : maskInter C B₁ = maskInter B₁ C := by funext w; simp [maskInter, Bool.and_comm]
      rw [hint] at hsC
      have hDB : maskDiff B₁ C = maskSingle u :=
        mask_eq_single_of_card_one (by omega) (by simp [maskDiff, hu₁, huC])
      have heq : maskInsert v (maskErase B₁ u) = C := by
        funext w
        cases hB1w : B₁ w with
        | true =>
            by_cases hwu : w = u
            · subst hwu; have hne : w ≠ v := fun h => by subst h; rw [hv₁] at hu₁; cases hu₁
              simp [maskInsert, maskErase, hne, huC]
            · have hCw : C w = true := by
                cases h1 : C w with
                | true => rfl
                | false =>
                    have hD : maskDiff B₁ C w = true := by simp [maskDiff, hB1w, h1]
                    rw [hDB] at hD; simp [maskSingle, hwu] at hD
              simp [maskInsert, maskErase, hB1w, hwu, hCw]
        | false =>
            by_cases hwv : w = v
            · subst hwv; simp [maskInsert, hvC]
            · have hCw : C w = false := by
                cases h1 : C w with
                | false => rfl
                | true =>
                    have hD : maskDiff C B₁ w = true := by simp [maskDiff, h1, hB1w]
                    rw [hDC] at hD; simp [maskSingle, hwv] at hD
              simp [maskInsert, maskErase, hB1w, hwv, hCw]
      exact ⟨u, hu₁, huC, heq ▸ hC⟩
  | succ d ih =>
      intro C hC hvC hd
      have hvD : maskDiff C B₁ v = true := by simp [maskDiff, hvC, hv₁]
      have hpos : 0 < maskCard (maskErase (maskDiff C B₁) v) := by
        have := maskCard_erase_of_true hvD; omega
      rcases (maskCard_pos_iff _).mp hpos with ⟨w, hw⟩
      simp only [maskErase, maskDiff, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hw
      rcases M.exchange C B₁ hC hB₁ w hw.1.1 hw.1.2 with ⟨z, hz₁, hzC, hC'⟩
      let C' := maskInsert z (maskErase C w)
      have hvC' : C' v = true := by simp [C', maskInsert, maskErase, hvC, Ne.symm hw.2]
      have hdiff' : maskDiff C' B₁ = maskErase (maskDiff C B₁) w := by
        funext x; by_cases hxw : x = w
        · subst hxw
          have hxz : x ≠ z := fun h => by subst h; rw [hz₁] at hw; cases hw.1.2
          simp [C', maskDiff, maskInsert, maskErase, hxz]
        · by_cases hxz : x = z
          · subst hxz; simp [C', maskDiff, maskInsert, maskErase, hz₁]
          · simp [C', maskDiff, maskInsert, maskErase, hxw, hxz]
      have hd' : maskCard (maskDiff C' B₁) = d + 1 := by
        rw [hdiff']; have := maskCard_erase_of_true (A := maskDiff C B₁) (v := w)
          (by simp [maskDiff, hw.1.1, hw.1.2]); omega
      rcases ih C' hC' hvC' hd' with ⟨u, hu₁, huC', hbase⟩
      have huC : C u = false := by
        cases h1 : C u with
        | false => rfl
        | true =>
            by_cases huw : u = w
            · subst huw; rw [hu₁] at hw; cases hw.1.2
            · have : C' u = true := by simp [C', maskInsert, maskErase, h1, huw]
              rw [this] at huC'; cases huC'
      exact ⟨u, hu₁, huC, hbase⟩

/-- **Corollary 6 (Bérczi et al. 2022):**
The cuts of a finite loopless matroid on `n ≥ 1` elements form a nonempty Sperner unique-key
hypergraph. -/
theorem corollary6_matroid_cuts_unique_key {n : Nat} (hn : 0 < n) (M : FiniteMatroid n)
    (hloop : IsLoopless M) :
    IsSperner (matroidCuts M) ∧ FamNonempty (matroidCuts M) ∧
      IsUniqueKeyHypergraph (matroidCuts M) := by
  have hsp : IsSperner (matroidCuts M) := isSperner_minTrans M.bases
  have htrFull : IsTransversal M.bases maskFull := fun B hB hdisj => by
    rcases hloop ⟨0, hn⟩ with ⟨B₀, hB₀, h0⟩
    have hBe : B = maskEmpty := funext fun u => by
      cases hBu : B u with | false => rfl | true => have := hdisj u rfl; rw [hBu] at this; cases this
    have hc := matroid_bases_equicard M hB hB₀
    have hpos := (maskCard_pos_iff B₀).mpr ⟨⟨0, hn⟩, h0⟩
    rw [hBe, maskCard_empty] at hc; omega
  rcases exists_minTrans_sub htrFull with ⟨C₀, hC₀, _⟩
  have hne : FamNonempty (matroidCuts M) := ⟨C₀, hC₀⟩
  refine ⟨hsp, hne, ?_⟩
  rw [theorem5_unique_key_hypergraph_iff hsp hne, matroidCuts,
    minTrans_minTrans_eq (matroid_bases_isSperner M)]
  intro T hT v hvT
  rcases hloop v with ⟨B₂, hB₂, hv₂⟩
  rcases matroid_dual_exchange M hT hB₂ hv₂ hvT with ⟨u, _, _, hT'⟩
  refine ⟨maskInsert v (maskErase T u), hT', fun heq => by
    have hv := congrFun heq v; simp [maskInsert, hvT] at hv, fun w hw => ?_⟩
  simp only [maskInsert, maskErase, Bool.or_eq_true, Bool.and_eq_true] at hw ⊢
  cases hw with | inl h1 => exact Or.inl h1.1 | inr h2 => exact Or.inr h2

/-- The 4-vertex hypergraph `ℬ = {12, 13, 14, 234}` on `Fin 4` (`0`-indexed). -/
def nonMatroidFam : Family 4 := fun S =>
  decide (S = (fun i : Fin 4 => i.val == 0 || i.val == 1) ∨
          S = (fun i : Fin 4 => i.val == 0 || i.val == 2) ∨
          S = (fun i : Fin 4 => i.val == 0 || i.val == 3) ∨
          S = (fun i : Fin 4 => i.val != 0))

/-- **Corollary 6 Strictness Witness:**
`ℬ = {12, 13, 14, 234}` is a nonempty self-dual Sperner unique-key hypergraph whose dual
`ℬ^d = ℬ` is not the basis family of any matroid. -/
theorem nonMatroidFam_strictness_witness :
    IsSperner nonMatroidFam ∧ FamNonempty nonMatroidFam ∧
      minTrans nonMatroidFam = nonMatroidFam ∧
      IsUniqueKeyHypergraph nonMatroidFam ∧
      ¬ ∃ M : FiniteMatroid 4, M.bases = minTrans nonMatroidFam := by
  have hsp : IsSperner nonMatroidFam := by unfold IsSperner; decide
  have hne : FamNonempty nonMatroidFam := ⟨fun i : Fin 4 => i.val != 0, by decide⟩
  have hsd : minTrans nonMatroidFam = nonMatroidFam := by decide
  have huk : IsUniqueKeyHypergraph nonMatroidFam :=
    (theorem5_unique_key_hypergraph_iff hsp hne).mpr (by decide)
  refine ⟨hsp, hne, hsd, huk, ?_⟩
  rintro ⟨M, hM⟩
  have h1 : M.bases (fun i : Fin 4 => i.val == 0 || i.val == 1) = true := by rw [hM, hsd]; decide
  have h4 : M.bases (fun i : Fin 4 => i.val != 0) = true := by rw [hM, hsd]; decide
  have hcard := matroid_bases_equicard M h1 h4
  have hc1 : maskCard (fun i : Fin 4 => i.val == 0 || i.val == 1) = 2 := by decide
  have hc4 : maskCard (fun i : Fin 4 => i.val != 0) = 3 := by decide
  omega

/-! ## Section 3: Minimal-Key Digraph Strong Connectivity (`Lemma 15`) & Enumeration (`Theorem 16`) -/

/-- Greedy key minimization loop dropping redundant variables from `S` one by one (`≤ n` checks). -/
def minimizeKeyAux {n : Nat} (Φ : PureHornCNF n) : List (Fin n) → Mask n → Mask n
  | [], S => S
  | v :: vs, S =>
      if S v && decide (isKeyCNF Φ (maskErase S v)) then
        minimizeKeyAux Φ vs (maskErase S v)
      else
        minimizeKeyAux Φ vs S

/-- Canonical greedy key reducer `minimizeKey Φ S` (`n` forward-chaining checks). -/
def minimizeKey {n : Nat} (Φ : PureHornCNF n) (S : Mask n) : Mask n :=
  minimizeKeyAux Φ (List.finRange n) S

/-- Canonical initial minimal key obtained by greedily minimizing `V`. -/
def firstMinKey {n : Nat} (Φ : PureHornCNF n) : Mask n :=
  minimizeKey Φ maskFull

private theorem minimizeKeyAux_sub {n : Nat} (Φ : PureHornCNF n) (vs : List (Fin n)) (S : Mask n) :
    maskSub (minimizeKeyAux Φ vs S) S := by
  induction vs generalizing S with
  | nil => exact maskSub_refl S
  | cons v vs ih =>
      simp only [minimizeKeyAux]
      split
      · exact maskSub_trans (ih _) (maskErase_sub S v)
      · exact ih S

private theorem minimizeKeyAux_isKey {n : Nat} (Φ : PureHornCNF n) (vs : List (Fin n))
    {S : Mask n} (hS : isKeyCNF Φ S) : isKeyCNF Φ (minimizeKeyAux Φ vs S) := by
  induction vs generalizing S with
  | nil => exact hS
  | cons v vs ih =>
      simp only [minimizeKeyAux]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ih hcond.2
      · exact ih hS

private theorem minimizeKeyAux_no_erase {n : Nat} (Φ : PureHornCNF n) (vs : List (Fin n))
    {S : Mask n} (hS : isKeyCNF Φ S) :
    ∀ v ∈ vs, (minimizeKeyAux Φ vs S) v = true →
      ¬ isKeyCNF Φ (maskErase (minimizeKeyAux Φ vs S) v) := by
  induction vs generalizing S with
  | nil => intro v hv; cases hv
  | cons a vs ih =>
      intro v hv
      rw [List.mem_cons] at hv
      simp only [minimizeKeyAux]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases hv with
        | inl hva =>
            subst hva
            intro hmem
            have hsub := minimizeKeyAux_sub Φ vs (maskErase S v) v hmem
            simp [maskErase] at hsub
        | inr hvs => exact ih hcond.2 v hvs
      · rename_i hcond
        cases hv with
        | inl hva =>
            subst hva
            intro hmem hkey
            have hSv : S v = true := minimizeKeyAux_sub Φ vs S v hmem
            have hnotKey : ¬ isKeyCNF Φ (maskErase S v) := fun hk => hcond (by simp [hSv, hk])
            have hsubE : maskSub (maskErase (minimizeKeyAux Φ vs S) v) (maskErase S v) :=
              fun u hu => by
                simp only [maskErase, Bool.and_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not] at hu ⊢
                exact ⟨minimizeKeyAux_sub Φ vs S u hu.1, hu.2⟩
            exact hnotKey ((isKeyCNF_iff_isKey Φ _).mpr
              (isKey_of_sub ((isKeyCNF_iff_isKey Φ _).mp hkey) hsubE))
        | inr hvs => exact ih hS v hvs

/-- A valid key reducer maps every key `S` of `Φ` to a minimal key `K' ⊆ S`. -/
def IsValidKeyReducer {n : Nat} (Φ : PureHornCNF n) (reduce : Mask n → Mask n) : Prop :=
  ∀ S : Mask n, isKeyCNF Φ S → isMinKeyCNF Φ (reduce S) ∧ maskSub (reduce S) S

/-- `minimizeKey Φ` is a valid key reducer. -/
theorem minimizeKey_isValid {n : Nat} (Φ : PureHornCNF n) :
    IsValidKeyReducer Φ (minimizeKey Φ) := by
  intro S hS
  refine ⟨(isMinKeyCNF_iff_erase Φ _).mpr ⟨minimizeKeyAux_isKey Φ _ hS, fun v hv =>
    minimizeKeyAux_no_erase Φ _ hS v (List.mem_finRange v) hv⟩, minimizeKeyAux_sub Φ _ S⟩

/-- `firstMinKey Φ` is always a minimal key of `Φ`. -/
theorem firstMinKey_isMinKey {n : Nat} (Φ : PureHornCNF n) :
    isMinKeyCNF Φ (firstMinKey Φ) :=
  (minimizeKey_isValid Φ maskFull ((isKeyCNF_iff_isKey Φ maskFull).mpr (isKey_maskFull _))).1

/-- Replacing `c.head ∈ K` by `c.body` for `c ∈ Φ` always yields a key of `Φ`. -/
theorem keyReplace_isKey {n : Nat} (Φ : PureHornCNF n) {K : Mask n} (hK : isKeyCNF Φ K)
    {c : PureHornClause n} (hc : c ∈ Φ) :
    isKeyCNF Φ (maskUnion (maskErase K c.head) c.body) := by
  rw [isKeyCNF_iff_isKey] at hK ⊢
  intro v x hx hsub
  have hcx : maskSub c.body x := maskSub_trans (maskSub_union_right _ _) hsub
  have hhead : x c.head = true := (evalPureHornCNF_eq_true_iff Φ x).mp hx c hc hcx
  have hKx : maskSub K x := fun u hu => by
    by_cases huc : u = c.head
    · exact huc ▸ hhead
    · exact hsub u (by simp [maskUnion, maskErase, hu, huc])
  exact hK v x hx hKx

/-- Directed edge `K → K'` in the minimal-key transition digraph `D_Φ`. -/
def keyGraphEdge {n : Nat} (Φ : PureHornCNF n) (reduce : Mask n → Mask n) (K K' : Mask n) : Prop :=
  isMinKeyCNF Φ K ∧ ∃ c ∈ Φ, K c.head = true ∧ K' = reduce (maskUnion (maskErase K c.head) c.body)

/-- Reachability (existence of a directed path) in `D_Φ`. -/
inductive keyGraphReach {n : Nat} (Φ : PureHornCNF n) (reduce : Mask n → Mask n) :
    Mask n → Mask n → Prop where
  -- Zero-step path.
  | refl (K : Mask n) : keyGraphReach Φ reduce K K
  -- Prepend one directed edge `K₁ → K₂`.
  | step {K₁ K₂ K₃ : Mask n} :
      keyGraphEdge Φ reduce K₁ K₂ → keyGraphReach Φ reduce K₂ K₃ → keyGraphReach Φ reduce K₁ K₃

/-- Computable out-neighbor list of `K` in `D_Φ` (at most `|Φ|` neighbors). -/
def outNeighbors {n : Nat} (Φ : PureHornCNF n) (reduce : Mask n → Mask n) (K : Mask n) :
    List (Mask n) :=
  (Φ.filter fun c => K c.head).map fun c => reduce (maskUnion (maskErase K c.head) c.body)

/-- Every vertex in `D_Φ` has out-degree at most `|Φ|`. -/
theorem length_outNeighbors_le {n : Nat} (Φ : PureHornCNF n) (reduce : Mask n → Mask n)
    (K : Mask n) : (outNeighbors Φ reduce K).length ≤ Φ.length := by
  simp only [outNeighbors, List.length_map]
  exact List.length_filter_le _ _

/-- Membership in `outNeighbors` coincides with `keyGraphEdge` on minimal keys. -/
theorem mem_outNeighbors_iff {n : Nat} (Φ : PureHornCNF n) (reduce : Mask n → Mask n)
    {K : Mask n} (hK : isMinKeyCNF Φ K) (K' : Mask n) :
    K' ∈ outNeighbors Φ reduce K ↔ keyGraphEdge Φ reduce K K' := by
  simp only [outNeighbors, List.mem_map, List.mem_filter, keyGraphEdge]
  constructor
  · rintro ⟨c, ⟨hc, hKh⟩, rfl⟩; exact ⟨hK, c, hc, hKh, rfl⟩
  · rintro ⟨_, c, hc, hKh, rfl⟩; exact ⟨c, ⟨hc, hKh⟩, rfl⟩

/-- Repaired disjoint forward-chaining layer `L_k` from `K₂`:
`L_0 = K₂`, `L_{k+1} = F^{k+1}(K₂) \ F^k(K₂)`. -/
def layer {n : Nat} (Φ : PureHornCNF n) (K₂ : Mask n) : Nat → Mask n
  | 0 => K₂
  | k + 1 => maskDiff (fcIter Φ (k + 1) K₂) (fcIter Φ k K₂)

private theorem exists_clause_of_layer_succ {n : Nat} (Φ : PureHornCNF n) (K₂ : Mask n)
    (k : Nat) {v : Fin n} (hv : layer Φ K₂ (k + 1) v = true) :
    ∃ c ∈ Φ, c.head = v ∧ maskSub c.body (fcIter Φ k K₂) := by
  simp only [layer, maskDiff, Bool.and_eq_true, Bool.not_eq_true', fcIter, fcStep,
    Bool.or_eq_true, List.any_eq_true, maskSubB_eq_true_iff, decide_eq_true_eq] at hv
  rcases hv with ⟨hstep, hprev⟩
  cases hstep with
  | inl hp => rw [hp] at hprev; cases hprev
  | inr hex => rcases hex with ⟨c, hc, hsub, hhead⟩; exact ⟨c, hc, hhead, hsub⟩

/-- Base-`(n + 1)` reverse-lexicographic potential prefix `∑_{j < k} |L_j ∩ K₁| · (n + 1)^j`. -/
def revLexPotAux {n : Nat} (Φ : PureHornCNF n) (K₂ K₁ : Mask n) : Nat → Nat
  | 0 => 0
  | k + 1 => revLexPotAux Φ K₂ K₁ k + maskCard (maskInter (layer Φ K₂ k) K₁) * (n + 1) ^ k

/-- Full reverse-lexicographic potential `∑_{j=0}^n |L_j ∩ K₁| · (n + 1)^j`. -/
def revLexPot {n : Nat} (Φ : PureHornCNF n) (K₂ K₁ : Mask n) : Nat :=
  revLexPotAux Φ K₂ K₁ (n + 1)

private theorem revLexPotAux_lt_pow {n : Nat} (Φ : PureHornCNF n) (K₂ K₁ : Mask n) (k : Nat) :
    revLexPotAux Φ K₂ K₁ k < (n + 1) ^ k := by
  induction k with
  | zero => simp [revLexPotAux]
  | succ k ih =>
      simp only [revLexPotAux]
      have hcard : maskCard (maskInter (layer Φ K₂ k) K₁) ≤ n := maskCard_le_n _
      have hmul : maskCard (maskInter (layer Φ K₂ k) K₁) * (n + 1) ^ k ≤ n * (n + 1) ^ k :=
        Nat.mul_le_mul_right _ hcard
      have hpow : (n + 1) ^ (k + 1) = (n + 1) ^ k + n * (n + 1) ^ k := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((n + 1) ^ k) n]; omega
      omega

private theorem revLexPotAux_lt_of_drop {n : Nat} (Φ : PureHornCNF n) (K₂ K₃ K₁ : Mask n)
    {i : Nat} (hdrop : maskCard (maskInter (layer Φ K₂ i) K₃) < maskCard (maskInter (layer Φ K₂ i) K₁))
    (k : Nat) (hik : i < k)
    (hzero : ∀ j : Nat, i < j → j < k →
      maskCard (maskInter (layer Φ K₂ j) K₃) = 0 ∧ maskCard (maskInter (layer Φ K₂ j) K₁) = 0) :
    revLexPotAux Φ K₂ K₃ k < revLexPotAux Φ K₂ K₁ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [revLexPotAux]
      by_cases hki : k = i
      · subst hki
        have hlt := revLexPotAux_lt_pow Φ K₂ K₃ k
        have h1 : (maskCard (maskInter (layer Φ K₂ k) K₃) + 1) * (n + 1) ^ k ≤
            maskCard (maskInter (layer Φ K₂ k) K₁) * (n + 1) ^ k :=
          Nat.mul_le_mul_right _ hdrop
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      · have hik' : i < k := by omega
        have hz := hzero k hik' (Nat.lt_succ_self k)
        have hprev := ih hik' (fun j hj1 hj2 => hzero j hj1 (Nat.lt_succ_of_lt hj2))
        rw [hz.1, hz.2]; omega

private theorem exists_layer_of_fcIter {n : Nat} (Φ : PureHornCNF n) (K₂ : Mask n)
    {v : Fin n} : ∀ m : Nat, fcIter Φ m K₂ v = true → ∃ j ≤ m, layer Φ K₂ j v = true
  | 0, h0 => ⟨0, Nat.le_refl 0, h0⟩
  | m + 1, hm =>
      match hp : fcIter Φ m K₂ v with
      | true =>
          let ⟨j, hjm, hj⟩ := exists_layer_of_fcIter Φ K₂ m hp
          ⟨j, Nat.le_succ_of_le hjm, hj⟩
      | false => ⟨m + 1, Nat.le_refl _, by simp [layer, maskDiff, hm, hp]⟩

/-- **Lemma 15 (Bérczi et al. 2022, Strong Connectivity of `D_Φ`):**
For every pure Horn CNF `Φ` and every valid key reducer `reduce`, the minimal-key transition
digraph `D_Φ` is strongly connected. -/
theorem lemma15_key_digraph_strongly_connected {n : Nat} (Φ : PureHornCNF n)
    {reduce : Mask n → Mask n} (hred : IsValidKeyReducer Φ reduce)
    {K₁ K₂ : Mask n} (hK₁ : isMinKeyCNF Φ K₁) (hK₂ : isMinKeyCNF Φ K₂) :
    keyGraphReach Φ reduce K₁ K₂ := by
  suffices h : ∀ p : Nat, ∀ K : Mask n, isMinKeyCNF Φ K → revLexPot Φ K₂ K ≤ p →
      keyGraphReach Φ reduce K K₂ by
    exact h (revLexPot Φ K₂ K₁) K₁ hK₁ (Nat.le_refl _)
  intro p; induction p with
  | zero =>
      intro K hK hp0
      have hKsub : maskSub K K₂ := fun v hvK => by
        have hzero : ∀ j : Nat, j ≤ n → maskCard (maskInter (layer Φ K₂ j) K) = 0 := by
          intro j hj
          have hle : maskCard (maskInter (layer Φ K₂ j) K) * (n + 1) ^ j ≤ revLexPot Φ K₂ K := by
            suffices hs : ∀ m : Nat, j < m →
                maskCard (maskInter (layer Φ K₂ j) K) * (n + 1) ^ j ≤ revLexPotAux Φ K₂ K m from
              hs (n + 1) (by omega)
            intro m; induction m with
            | zero => omega
            | succ m ihm =>
                intro hjm; simp only [revLexPotAux]
                by_cases hmj : m = j
                · subst hmj; omega
                · have := ihm (by omega); omega
          have hpowpos : 0 < (n + 1) ^ j := Nat.pow_pos (Nat.succ_pos n)
          rcases Nat.mul_eq_zero.mp (by omega : maskCard (maskInter (layer Φ K₂ j) K) * (n + 1) ^ j = 0) with h0 | h0
          · exact h0
          · omega
        have hfull : fcIter Φ n K₂ v = true := by rw [← fcClosure, hK₂.1]; rfl
        rcases exists_layer_of_fcIter Φ K₂ n hfull with ⟨j, hjn, hjv⟩
        have hpos : 0 < maskCard (maskInter (layer Φ K₂ j) K) :=
          (maskCard_pos_iff _).mpr ⟨v, by simp [maskInter, hjv, hvK]⟩
        have := hzero j hjn; omega
      have heq := hK₂.2 K hK.1 hKsub
      rw [heq]; exact keyGraphReach.refl K₂
  | succ p ih =>
      intro K hK hple
      by_cases heq : K = K₂
      · rw [heq]; exact keyGraphReach.refl K₂
      · have hnotSub : ¬ maskSub K K₂ := fun hsub => heq (hK₂.2 K hK.1 hsub)
        have hexPos : ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧ 0 < maskCard (maskInter (layer Φ K₂ j) K) := by
          rcases exists_mem_not_mem_of_not_maskSub hnotSub with ⟨v, hvK, hvK2⟩
          have hfull : fcIter Φ n K₂ v = true := by rw [← fcClosure, hK₂.1]; rfl
          rcases exists_layer_of_fcIter Φ K₂ n hfull with ⟨j, hjn, hjv⟩
          have hj1 : 1 ≤ j := by
            cases j with
            | zero => simp [layer] at hjv; rw [hjv] at hvK2; cases hvK2
            | succ _ => omega
          exact ⟨j, hj1, hjn, (maskCard_pos_iff _).mpr ⟨v, by simp [maskInter, hjv, hvK]⟩⟩
        -- Choose the largest index `i ∈ [1, n]` with `|L_i ∩ K| > 0`.
        have hmax : ∀ m : Nat, (∃ j ≤ m, 1 ≤ j ∧ 0 < maskCard (maskInter (layer Φ K₂ j) K)) →
            ∃ i ≤ m, 1 ≤ i ∧ 0 < maskCard (maskInter (layer Φ K₂ i) K) ∧
              ∀ j, i < j → j ≤ m → maskCard (maskInter (layer Φ K₂ j) K) = 0 := by
          intro m; induction m with
          | zero => rintro ⟨j, hj0, hj1, _⟩; omega
          | succ m ihm =>
              intro hex
              by_cases hmpos : 0 < maskCard (maskInter (layer Φ K₂ (m + 1)) K)
              · exact ⟨m + 1, Nat.le_refl _, Nat.succ_pos m, hmpos, fun j hj1 hj2 => by omega⟩
              · have hm0 : maskCard (maskInter (layer Φ K₂ (m + 1)) K) = 0 := by omega
                have hex' : ∃ j ≤ m, 1 ≤ j ∧ 0 < maskCard (maskInter (layer Φ K₂ j) K) := by
                  rcases hex with ⟨j, hjm, hj1, hjpos⟩
                  by_cases hjeq : j = m + 1
                  · subst hjeq; omega
                  · exact ⟨j, by omega, hj1, hjpos⟩
                rcases ihm hex' with ⟨i, him, hi1, hipos, hhi⟩
                refine ⟨i, Nat.le_succ_of_le him, hi1, hipos, fun j hj1 hj2 => ?_⟩
                by_cases hjeq : j = m + 1
                · exact hjeq ▸ hm0
                · exact hhi j hj1 (by omega)
        rcases hexPos with ⟨j₀, hj₀1, hj₀n, hj₀p⟩
        rcases hmax n ⟨j₀, hj₀n, hj₀1, hj₀p⟩ with ⟨i, hin, hi1, hipos, hhi⟩
        rcases (maskCard_pos_iff _).mp hipos with ⟨v, hv⟩
        simp only [maskInter, Bool.and_eq_true] at hv
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rcases exists_clause_of_layer_succ Φ K₂ i' hv.1 with ⟨c, hc, rfl, hcsub⟩
        let S : Mask n := maskUnion (maskErase K c.head) c.body
        have hSkey : isKeyCNF Φ S := keyReplace_isKey Φ hK.1 hc
        have hK3red := hred S hSkey
        let K₃ : Mask n := reduce S
        have hdisjBody : ∀ j : Nat, i' + 1 ≤ j → maskDisj (layer Φ K₂ j) c.body := by
          intro j hj u huj
          cases hcu : c.body u with
          | false => rfl
          | true =>
              exfalso
              cases j with
              | zero => omega
              | succ j' =>
                  have h1 := fcIter_mono_steps Φ (j := i') (k := j') (by omega) K₂ u (hcsub u hcu)
                  simp only [layer, maskDiff, Bool.and_eq_true, Bool.not_eq_true'] at huj
                  rw [h1] at huj; cases huj.2
        have hdrop : maskCard (maskInter (layer Φ K₂ (i' + 1)) K₃) <
            maskCard (maskInter (layer Φ K₂ (i' + 1)) K) := by
          have hsubE : maskSub (maskInter (layer Φ K₂ (i' + 1)) K₃)
              (maskErase (maskInter (layer Φ K₂ (i' + 1)) K) c.head) := fun u hu => by
            simp only [maskInter, Bool.and_eq_true] at hu
            have huS := hK3red.2 u hu.2
            simp only [S, maskUnion, maskErase, Bool.or_eq_true, Bool.and_eq_true,
              Bool.not_eq_true', decide_eq_false_iff_not] at huS
            cases huS with
            | inl hKe => simp [maskErase, maskInter, hu.1, hKe.1, hKe.2]
            | inr hcb =>
                have hf := hdisjBody (i' + 1) (Nat.le_refl _) u hu.1
                rw [hcb] at hf; cases hf
          have h1 := maskCard_le_of_sub hsubE
          have h2 := maskCard_erase_of_true (A := maskInter (layer Φ K₂ (i' + 1)) K) (v := c.head)
            (by simp [maskInter, hv.1, hv.2])
          omega
        have hzeroBoth : ∀ j : Nat, i' + 1 < j → j < n + 1 →
            maskCard (maskInter (layer Φ K₂ j) K₃) = 0 ∧
              maskCard (maskInter (layer Φ K₂ j) K) = 0 := by
          intro j hj1 hj2
          have hK0 := hhi j hj1 (by omega)
          have hKempty := (maskCard_eq_zero_iff _).mp hK0
          refine ⟨(maskCard_eq_zero_iff _).mpr ?_, hK0⟩
          funext u
          cases hjv : layer Φ K₂ j u with
          | false => simp [maskInter, maskEmpty, hjv]
          | true =>
              cases hK3u : K₃ u with
              | false => simp [maskInter, maskEmpty, hK3u]
              | true =>
                  exfalso
                  have huS := hK3red.2 u hK3u
                  simp only [S, maskUnion, maskErase, Bool.or_eq_true, Bool.and_eq_true] at huS
                  cases huS with
                  | inl hKe =>
                      have h0 := congrFun hKempty u
                      simp [maskInter, maskEmpty, hjv, hKe.1] at h0
                  | inr hcb =>
                      have hf := hdisjBody j (by omega) u hjv; rw [hcb] at hf; cases hf
        have hpotlt : revLexPot Φ K₂ K₃ < revLexPot Φ K₂ K :=
          revLexPotAux_lt_of_drop Φ K₂ K₃ K hdrop (n + 1) (by omega) hzeroBoth
        have hedge : keyGraphEdge Φ reduce K K₃ := ⟨hK, c, hc, hv.2, rfl⟩
        exact keyGraphReach.step hedge (ih K₃ hK3red.1 (by omega))

/-- **Lemma 15 Disjoint-Layer Typo Refutation:**
On the 2-variable cyclic CNF `0 → 1, 1 → 0` starting from `K₂ = {0}`, the literal typo
`L'_{i+1} = {v ∈ V \ L'_i | ∃ (A → v) ∈ Φ, A ⊆ ⋃_{j ≤ i} L'_j}` cycles (`L'_2 = L'_0 = {0}`,
violating disjointness), whereas the repaired `layer` satisfies `layer 2 = ∅`. -/
theorem lemma15_layer_typo_refutation :
    let Φ : PureHornCNF 2 := [⟨maskSingle ⟨0, by omega⟩, ⟨1, by omega⟩⟩,
                              ⟨maskSingle ⟨1, by omega⟩, ⟨0, by omega⟩⟩]
    let K₂ : Mask 2 := maskSingle ⟨0, by omega⟩
    let L0 := K₂
    let L1 : Mask 2 := fun v => !L0 v && (fcStep Φ L0 v)
    let L2typo : Mask 2 := fun v => !L1 v && (fcStep Φ (maskUnion L0 L1) v)
    L2typo ⟨0, by omega⟩ = true ∧ L0 ⟨0, by omega⟩ = true ∧
      layer Φ K₂ 2 = maskEmpty := by
  decide

/-- State of the LIFO polynomial-delay minimal-key enumeration algorithm. -/
structure KeyEnumState (n : Nat) where
  -- LIFO stack of discovered but not yet expanded/output minimal keys.
  stack : List (Mask n)
  -- All minimal keys discovered so far (visited set).
  visited : List (Mask n)
  -- Minimal keys emitted so far.
  output : List (Mask n)

/-- Deduplicates `xs` against an existing `seen` list without duplicates. -/
def dedupNew {n : Nat} : List (Mask n) → List (Mask n) → List (Mask n)
  | _, [] => []
  | seen, x :: xs =>
      if x ∈ seen then dedupNew seen xs else x :: dedupNew (x :: seen) xs

private theorem mem_dedupNew_iff {n : Nat} (seen xs : List (Mask n)) (y : Mask n) :
    y ∈ dedupNew seen xs ↔ y ∈ xs ∧ y ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupNew]
  | cons x xs ih =>
      simp only [dedupNew]
      by_cases hx : x ∈ seen
      · simp only [hx, ite_true, ih, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd hx h2
          · exact ⟨h1, h2⟩
      · simp only [hx, ite_false, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, hx⟩
          · exact ⟨Or.inr h1, fun hs => h2 (Or.inr hs)⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨h1, fun h => by cases h with | inl h0 => exact hyx h0 | inr h0 => exact h2 h0⟩

private theorem nodup_dedupNew {n : Nat} (seen xs : List (Mask n)) : (dedupNew seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupNew]
  | cons x xs ih =>
      simp only [dedupNew]
      by_cases hx : x ∈ seen
      · simp [hx, ih]
      · simp only [hx, ite_false, List.nodup_cons]
        refine ⟨fun hm => ((mem_dedupNew_iff (x :: seen) xs x).mp hm).2 (List.mem_cons_self ..), ih _⟩

/-- One step of the LIFO enumeration algorithm: pops `K`, expands its `≤ |Φ|` out-neighbors
(at most `n · |Φ|` forward-chaining checks), pushes newly discovered keys, and outputs `K`. -/
def enumStep {n : Nat} (Φ : PureHornCNF n) (st : KeyEnumState n) : KeyEnumState n :=
  match st.stack with
  | [] => st
  | K :: rest =>
      let newN := dedupNew st.visited (outNeighbors Φ (minimizeKey Φ) K)
      ⟨newN ++ rest, newN ++ st.visited, K :: st.output⟩

/-- Initial state seeded with `firstMinKey Φ`. -/
def enumInit {n : Nat} (Φ : PureHornCNF n) : KeyEnumState n :=
  ⟨[firstMinKey Φ], [firstMinKey Φ], []⟩

/-- Runs `steps` iterations of `enumStep`. -/
def enumRun {n : Nat} (Φ : PureHornCNF n) : Nat → KeyEnumState n → KeyEnumState n
  | 0, st => st
  | steps + 1, st => enumRun Φ steps (enumStep Φ st)

/-- Executable minimal-key enumerator `enumerateMinKeys Φ`. -/
def enumerateMinKeys {n : Nat} (Φ : PureHornCNF n) : List (Mask n) :=
  (enumRun Φ (2 ^ n) (enumInit Φ)).output

/-- Exact per-output forward-chaining check budget (`|Φ| * n` checks per emitted key). -/
def enumStepCheckBudget {n : Nat} (Φ : PureHornCNF n) : Nat :=
  Φ.length * n

private structure EnumInv {n : Nat} (Φ : PureHornCNF n) (st : KeyEnumState n) : Prop where
  visNodup : st.visited.Nodup
  stackNodup : st.stack.Nodup
  outNodup : st.output.Nodup
  visValid : ∀ K ∈ st.visited, isMinKeyCNF Φ K
  visSplit : ∀ K, K ∈ st.visited ↔ K ∈ st.stack ∨ K ∈ st.output
  disj : ∀ K, K ∈ st.stack → K ∉ st.output
  closed : ∀ K ∈ st.output, ∀ K', keyGraphEdge Φ (minimizeKey Φ) K K' → K' ∈ st.visited
  hasInit : firstMinKey Φ ∈ st.visited

private theorem enumInit_inv {n : Nat} (Φ : PureHornCNF n) : EnumInv Φ (enumInit Φ) where
  visNodup := by simp [enumInit]
  stackNodup := by simp [enumInit]
  outNodup := by simp [enumInit]
  visValid := by intro K hK; simp [enumInit] at hK; exact hK ▸ firstMinKey_isMinKey Φ
  visSplit := by intro K; simp [enumInit]
  disj := by intro K _; simp [enumInit]
  closed := by intro K hK; simp [enumInit] at hK
  hasInit := by simp [enumInit]

private theorem enumStep_inv {n : Nat} (Φ : PureHornCNF n) {st : KeyEnumState n}
    (hinv : EnumInv Φ st) : EnumInv Φ (enumStep Φ st) := by
  cases hst : st.stack with
  | nil => simp [enumStep, hst]; exact hinv
  | cons K rest =>
      simp only [enumStep, hst]
      let newN := dedupNew st.visited (outNeighbors Φ (minimizeKey Φ) K)
      have hKvis : K ∈ st.visited := (hinv.visSplit K).mpr (Or.inl (hst ▸ List.mem_cons_self ..))
      have hKmin : isMinKeyCNF Φ K := hinv.visValid K hKvis
      have hstNd : K ∉ rest ∧ rest.Nodup := List.nodup_cons.mp (hst ▸ hinv.stackNodup)
      have hnewDisj : ∀ x ∈ newN, x ∉ st.visited := fun x hx => ((mem_dedupNew_iff _ _ x).mp hx).2
      refine
        { visNodup := List.nodup_append.mpr ⟨nodup_dedupNew _ _, hinv.visNodup,
            fun x hx y hy hxy => hnewDisj x hx (hxy ▸ hy)⟩
          stackNodup := List.nodup_append.mpr ⟨nodup_dedupNew _ _, hstNd.2, fun x hx y hy hxy =>
            hnewDisj x hx ((hinv.visSplit x).mpr (Or.inl (hst ▸ List.mem_cons_of_mem K (hxy ▸ hy))))⟩
          outNodup := List.nodup_cons.mpr ⟨hinv.disj K (hst ▸ List.mem_cons_self ..), hinv.outNodup⟩
          visValid := fun x hx => by
            rw [List.mem_append] at hx
            cases hx with
            | inl hxn =>
                have hnbr := ((mem_dedupNew_iff _ _ x).mp hxn).1
                rcases (mem_outNeighbors_iff Φ _ hKmin x).mp hnbr with ⟨_, c, hc, _, rfl⟩
                exact (minimizeKey_isValid Φ _ (keyReplace_isKey Φ hKmin.1 hc)).1
            | inr hxv => exact hinv.visValid x hxv
          visSplit := fun x => by
            simp only [List.mem_append, List.mem_cons]
            constructor
            · rintro (hxn | hxv)
              · exact Or.inl (Or.inl hxn)
              · rcases (hinv.visSplit x).mp hxv with hxs | hxo
                · rw [hst, List.mem_cons] at hxs
                  cases hxs with | inl h1 => exact Or.inr (Or.inl h1) | inr h2 => exact Or.inl (Or.inr h2)
                · exact Or.inr (Or.inr hxo)
            · rintro ((hxn | hxr) | (rfl | hxo))
              · exact Or.inl hxn
              · exact Or.inr ((hinv.visSplit x).mpr (Or.inl (hst ▸ List.mem_cons_of_mem K hxr)))
              · exact Or.inr hKvis
              · exact Or.inr ((hinv.visSplit x).mpr (Or.inr hxo))
          disj := fun x hxs hxo => by
            rw [List.mem_append] at hxs; rw [List.mem_cons] at hxo
            cases hxs with
            | inl hxn =>
                cases hxo with
                | inl h1 => exact hnewDisj x hxn (h1 ▸ hKvis)
                | inr h2 => exact hnewDisj x hxn ((hinv.visSplit x).mpr (Or.inr h2))
            | inr hxr =>
                cases hxo with
                | inl h1 => exact hstNd.1 (h1 ▸ hxr)
                | inr h2 => exact hinv.disj x (hst ▸ List.mem_cons_of_mem K hxr) h2
          closed := fun x hx K' hedge => by
            rw [List.mem_cons] at hx; rw [List.mem_append]
            cases hx with
            | inl hxeq =>
                subst hxeq
                by_cases hv : K' ∈ st.visited
                · exact Or.inr hv
                · exact Or.inl ((mem_dedupNew_iff _ _ K').mpr
                    ⟨(mem_outNeighbors_iff Φ _ hKmin K').mpr hedge, hv⟩)
            | inr hxo => exact Or.inr (hinv.closed x hxo K' hedge)
          hasInit := List.mem_append_right _ hinv.hasInit }

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
      let l₂' := l₂.erase a
      have hlen : l₂'.length + 1 = l₂.length := by
        have h1 := List.length_erase_of_mem ha; have h2 := List.length_pos_of_mem ha
        dsimp only [l₂']; omega
      have hsub' : ∀ x ∈ t, x ∈ l₂' := fun x hx => by
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have hrec := ih hnd.2 hsub'
      simp only [List.length_cons]; omega

private theorem enumRun_inv {n : Nat} (Φ : PureHornCNF n) (k : Nat) {st : KeyEnumState n}
    (hinv : EnumInv Φ st) : EnumInv Φ (enumRun Φ k st) := by
  induction k generalizing st with
  | zero => exact hinv
  | succ k ih => exact ih (enumStep_inv Φ hinv)

private theorem enumRun_terminates {n : Nat} (Φ : PureHornCNF n) :
    (enumRun Φ (2 ^ n) (enumInit Φ)).stack = [] := by
  have hstepLen : ∀ k : Nat, ∀ st : KeyEnumState n,
      (enumRun Φ k st).stack ≠ [] →
        (enumRun Φ k st).output.length = st.output.length + k := by
    intro k; induction k with
    | zero => intro st _; simp [enumRun]
    | succ k ih =>
        intro st hne
        cases hst : st.stack with
        | nil =>
            have heq : ∀ m : Nat, enumRun Φ m st = st := fun m => by
              induction m with
              | zero => rfl
              | succ m ihm =>
                  have : enumStep Φ st = st := by simp [enumStep, hst]
                  simpa [enumRun, this] using ihm
            rw [heq] at hne; exact absurd hst hne
        | cons K rest =>
            have hstep : (enumStep Φ st).output.length = st.output.length + 1 := by
              simp [enumStep, hst]
            have hrec := ih (enumStep Φ st) hne
            change (enumRun Φ k (enumStep Φ st)).output.length = st.output.length + (k + 1)
            rw [hstep] at hrec; omega
  cases hfin : (enumRun Φ (2 ^ n) (enumInit Φ)).stack with
  | nil => rfl
  | cons K rest =>
      exfalso
      have hne : (enumRun Φ (2 ^ n) (enumInit Φ)).stack ≠ [] := by rw [hfin]; intro h; cases h
      have hout := hstepLen (2 ^ n) (enumInit Φ) hne
      have hinit0 : (enumInit Φ).output.length = 0 := rfl
      rw [hinit0, Nat.zero_add] at hout
      have hinv := enumRun_inv Φ (2 ^ n) (enumInit_inv Φ)
      have hsub : ∀ x ∈ (enumRun Φ (2 ^ n) (enumInit Φ)).visited, x ∈ allMasks n :=
        fun x _ => mem_allMasks x
      have hvisLe : (enumRun Φ (2 ^ n) (enumInit Φ)).visited.length ≤ 2 ^ n := by
        have h1 := nodup_length_le_of_subset hinv.visNodup hsub
        rw [length_allMasks n] at h1; exact h1
      have hcombNd : ((enumRun Φ (2 ^ n) (enumInit Φ)).stack ++
          (enumRun Φ (2 ^ n) (enumInit Φ)).output).Nodup :=
        List.nodup_append.mpr ⟨hinv.stackNodup, hinv.outNodup, fun x hx y hy hxy =>
          hinv.disj x hx (hxy ▸ hy)⟩
      have hcombSub : ∀ x ∈ (enumRun Φ (2 ^ n) (enumInit Φ)).stack ++
          (enumRun Φ (2 ^ n) (enumInit Φ)).output,
          x ∈ (enumRun Φ (2 ^ n) (enumInit Φ)).visited := fun x hx => by
        rw [List.mem_append] at hx; exact (hinv.visSplit x).mpr hx
      have hcombLe := nodup_length_le_of_subset hcombNd hcombSub
      rw [List.length_append, hfin, List.length_cons, hout] at hcombLe
      omega

/-- **Theorem 16 (Bérczi et al. 2022, Polynomial-Delay Minimal-Key Enumeration):**
The LIFO traversal `enumerateMinKeys Φ` generates every minimal key of `Φ` exactly once
(sound, complete, duplicate-free), emitting one new minimal key on every active step after
expanding at most `|Φ|` out-neighbors (`≤ |Φ| · n` forward-chaining checks per output). -/
theorem theorem16_poly_delay_key_enumeration {n : Nat} (Φ : PureHornCNF n) :
    (enumerateMinKeys Φ).Nodup ∧
    (∀ K : Mask n, K ∈ enumerateMinKeys Φ ↔ isMinKeyCNF Φ K) ∧
    (∀ st : KeyEnumState n, st.stack ≠ [] →
      (enumStep Φ st).output.length = st.output.length + 1 ∧
        ∀ K rest, st.stack = K :: rest →
          (outNeighbors Φ (minimizeKey Φ) K).length * n ≤ enumStepCheckBudget Φ) := by
  have hinv := enumRun_inv Φ (2 ^ n) (enumInit_inv Φ)
  have hterm := enumRun_terminates Φ
  have hvisEqOut : ∀ K : Mask n, K ∈ (enumRun Φ (2 ^ n) (enumInit Φ)).visited ↔
      K ∈ enumerateMinKeys Φ := fun K => by
    unfold enumerateMinKeys; rw [hinv.visSplit K, hterm]; simp
  refine ⟨hinv.outNodup, fun K => ?_, fun st hne => ?_⟩
  · constructor
    · intro hmem; exact hinv.visValid K ((hvisEqOut K).mpr hmem)
    · intro hK
      have hreach := lemma15_key_digraph_strongly_connected Φ (minimizeKey_isValid Φ)
        (firstMinKey_isMinKey Φ) hK
      suffices hprop : ∀ A B : Mask n, keyGraphReach Φ (minimizeKey Φ) A B →
          A ∈ (enumRun Φ (2 ^ n) (enumInit Φ)).visited →
          B ∈ (enumRun Φ (2 ^ n) (enumInit Φ)).visited by
        exact (hvisEqOut K).mp (hprop _ _ hreach hinv.hasInit)
      intro A B hr
      induction hr with
      | refl _ => exact id
      | step hedge _ ih =>
          intro hA
          exact ih (hinv.closed _ ((hvisEqOut _).mp hA) _ hedge)
  · cases hst : st.stack with
    | nil => exact absurd hst hne
    | cons K rest =>
        refine ⟨by simp [enumStep, hst], fun K' rest' hEq => ?_⟩
        have hKK' : K = K' := (List.cons.inj hEq).1
        subst hKK'
        exact Nat.mul_le_mul_right n (length_outNeighbors_le Φ (minimizeKey Φ) K)

end PNP.Berczi22HypergraphAndImplicantsCore
