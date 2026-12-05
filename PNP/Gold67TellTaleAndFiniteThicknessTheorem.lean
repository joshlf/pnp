/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gold67SuperfiniteAndInformantCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Angluin's Tell-Tale Condition, Finite Thickness, Mind-Change Bounds, and Kernel Witnesses

Building on Gold's inductive-inference core (`PNP.Gold67InductiveInferenceCore`) and superfinite
impossibility (`PNP.Gold67SuperfiniteAndInformantCore`), this module formalizes the structural
characterizations of positive-text learnability and finite-identification separations:

1. **Tell-Tale Necessity (`gold67_txtex_implies_telltale`, `gold67_telltale_necessary`):**
   Every language `L` in a `TxtEx`-identifiable family (admitting a text) possesses a finite
   *tell-tale* subset `T ⊆ L` such that no `L' ∈ F` satisfies `T ⊆ L' ⊂ L` (derived directly from
   the content of a Blum–Blum locking sequence, following Angluin 1980).
2. **Finite-Thickness Sufficiency (`gold67_finite_thickness_implies_txtex`,
   `gold67_finite_thickness_txtex`):**
   Every family `F` with *finite thickness* (`∀ x, {L ∈ F | x ∈ L}.Finite`) is `TxtEx`-learnable
   via the inclusion-minimal consistent learner `minConsistentLearner F`, including families
   containing `∅` and infinite families of infinite languages (witnessed concretely by the
   upper-ray family `rayFamily k = {x | k ≤ x}`).
3. **Finite Identification & Unbounded Mind Changes (`gold67_finIdent_strictly_below_txtex`,
   `gold67_fin_unbounded_mind_changes`):**
   Finite identification (`FinIdent`, committing permanently on the first hypothesis with zero
   subsequent mind changes) forbids any strict inclusion `F i ⊂ F j`, yielding the strict
   separation `FinIdent ⊊ TxtEx` witnessed by `FIN` (`finFamilyNat`). Moreover, no fixed finite
   mind-change bound `k` suffices to `TxtEx`-identify `FIN`.
4. **Concrete Kernel-Verified Witnesses (pure `by decide`):**
   Kernel-checked (`by decide`) evaluations of Gold's computable `enumInfLearner` on an explicit
   4-language indexed family (`∅`, `{0}`, `Even`, `Univ`) converging to the exact minimal index,
   plus the sharp `FIN` vs. `FIN ∪ {ℕ}` boundary theorem.

## Historical & Scope Note
Gold (1967, `doi:10.1016/s0019-9958(67)91165-5`) established superfinite non-identifiability and
informant identification-by-enumeration. The tell-tale characterization and finite-thickness
criterion are due to Dana Angluin (1980, *"Inductive inference of formal languages from positive
data"*); here we formalize the set-theoretic necessity (`TxtEx → HasTellTale`) and finite-thickness
sufficiency unconditionally for arbitrary learners, while effective tell-tale enumeration governs
the computable restriction of `TxtEx`.
-/

namespace PNP.Gold67TellTaleAndFiniteThicknessTheorem

open PNP.Gold67InductiveInferenceCore
open PNP.Gold67SuperfiniteAndInformantCore

/-! ## Section 1: Angluin's Tell-Tale Condition and Necessity -/

/-- A subset `T` is a *tell-tale* for language `L` within family `F` if `T` is finite, `T ⊆ L`,
and no language `F i` strictly between `T` and `L` exists (`T ⊆ F i → ¬ (F i ⊂ L)`). -/
def IsTellTale {α : Type} (F : LangFamily α) (L T : Set α) : Prop :=
  T.Finite ∧ T ⊆ L ∧ ∀ i : ℕ, T ⊆ F i → ¬ (F i ⊂ L)

/-- Language `L` satisfies Angluin's tell-tale condition in family `F`. -/
def HasTellTale {α : Type} (F : LangFamily α) (L : Set α) : Prop :=
  ∃ T : Set α, IsTellTale F L T

/-- A family `F` has a limit point iff some language in `F` (admitting a text) lacks a finite
tell-tale. -/
theorem hasLimitPoint_iff_exists_no_telltale {α : Type} (F : LangFamily α) :
    HasLimitPoint F ↔ ∃ L : Set α, F.Contains L ∧ (∃ T : TextData α, IsTextFor L T) ∧
      ¬ HasTellTale F L := by
  constructor
  · rintro ⟨L, hLmem, hLtext, hlim⟩
    refine ⟨L, hLmem, hLtext, ?_⟩
    rintro ⟨S, hSfin, hSsub, hno⟩
    rcases hlim S hSfin hSsub with ⟨L', ⟨j, hj⟩, hSL', hss⟩
    exact hno j (hj.symm ▸ hSL') (hj.symm ▸ hss)
  · rintro ⟨L, hLmem, hLtext, hnoTT⟩
    refine ⟨L, hLmem, hLtext, fun S hSfin hSsub => ?_⟩
    by_contra hnone
    apply hnoTT
    refine ⟨S, hSfin, hSsub, fun j hSj hss => ?_⟩
    exact hnone ⟨F j, ⟨j, rfl⟩, hSj, hss⟩

/-- **Flagship Theorem 4a — Tell-Tale Necessity (`gold67_txtex_implies_telltale`):**
If `F` is `TxtEx`-identifiable (even non-computably), then every language `F i` admitting a text
possesses a finite tell-tale `T ⊆ F i`, witnessed directly by the content of a locking sequence. -/
theorem gold67_txtex_implies_telltale {α : Type} {F : LangFamily α}
    (hTxt : TxtEx F) (i : ℕ) (hText : ∃ T₀ : TextData α, IsTextFor (F i) T₀) :
    HasTellTale F (F i) := by
  by_contra hno
  apply gold67_limit_point_not_txtex _ hTxt
  rw [hasLimitPoint_iff_exists_no_telltale]
  exact ⟨F i, ⟨i, rfl⟩, hText, hno⟩

/-- **Tell-Tale Necessity on Countable Domains (`gold67_telltale_necessary`):**
Over any countable alphabet `α`, every `TxtEx`-identifiable family satisfies the tell-tale
condition for every language `F i`. -/
theorem gold67_telltale_necessary {α : Type} [Countable α] {F : LangFamily α}
    (hTxt : TxtEx F) : ∀ i : ℕ, HasTellTale F (F i) :=
  fun i => gold67_txtex_implies_telltale hTxt i (exists_text_for_countable (F i))

/-! ## Section 2: Finite Thickness and Sufficiency -/

/-- A family `F` has *finite thickness* if every element `x : α` belongs to only finitely many
distinct languages in `F`. -/
def HasFiniteThickness {α : Type} (F : LangFamily α) : Prop :=
  ∀ x : α, ({L : Set α | F.Contains L ∧ x ∈ L}).Finite

/-- Inclusion-minimal consistent learner for positive text:
- On an empty observation prefix (`listContent σ = ∅`), guesses the least index of `∅` if `∅ ∈ F`.
- On a nonempty observation prefix, guesses the least index `j` consistent with `σ` such that no
  consistent language in `F` is a proper subset of `F j`. -/
noncomputable def minConsistentLearner {α : Type} (F : LangFamily α) : Learner (Option α) :=
  fun σ => by
    classical
    exact if listContent σ = ∅ then
      if h : ∃ j : ℕ, F j = ∅ then Nat.find h else 0
    else
      if h : ∃ j : ℕ, listContent σ ⊆ F j ∧ ∀ k : ℕ, listContent σ ⊆ F k → ¬ (F k ⊂ F j) then
        Nat.find h
      else
        0

/-- **Flagship Theorem 4b — Finite-Thickness Sufficiency (`gold67_finite_thickness_implies_txtex`):**
Every family `F` of finite thickness is `TxtEx`-identifiable from positive text alone via
`minConsistentLearner F`. -/
theorem gold67_finite_thickness_implies_txtex {α : Type} {F : LangFamily α}
    (hFT : HasFiniteThickness F) : TxtEx F := by
  classical
  refine ⟨minConsistentLearner F, fun i T hT => ?_⟩
  by_cases hemp : F i = ∅
  · have hex0 : ∃ j : ℕ, F j = ∅ := ⟨i, hemp⟩
    let e : ℕ := Nat.find hex0
    refine ⟨e, (Nat.find_spec hex0).trans hemp.symm, 0, fun n _ => ?_⟩
    have hcont : listContent (prefixList T n) = ∅ := by
      have hsub := listContent_prefixList_subset hT n
      rw [hemp] at hsub
      exact Set.subset_empty_iff.mp hsub
    unfold minConsistentLearner
    simp only [hcont, ↓reduceIte, hex0, ↓reduceDIte, e]
  · have hne : (F i).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    rcases hne with ⟨x₀, hx₀⟩
    have hx₀_text : x₀ ∈ textContent T := by rwa [hT]
    rcases hx₀_text with ⟨n₀, hn₀⟩
    have hSfin : ({L : Set α | F.Contains L ∧ x₀ ∈ L}).Finite := hFT x₀
    let S₀ : Finset (Set α) := hSfin.toFinset
    let bad : Finset (Set α) := S₀.filter fun L => ¬ (F i ⊆ L)
    have hbad_wit : ∀ L ∈ bad, ∃ n : ℕ, ∃ x : α, T n = some x ∧ x ∉ L := by
      intro L hL
      have hnot : ¬ (F i ⊆ L) := (Finset.mem_filter.mp hL).2
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨x, hxFi, hxL⟩
      rw [← hT] at hxFi
      rcases hxFi with ⟨n, hn⟩
      exact ⟨n, x, hn, hxL⟩
    let witTime : Set α → ℕ := fun L =>
      if hL : L ∈ bad then Classical.choose (hbad_wit L hL) else 0
    let N : ℕ := max (n₀ + 1) ((bad.sup witTime) + 1)
    have hex_i : ∃ j : ℕ, F j = F i := ⟨i, rfl⟩
    let e : ℕ := Nat.find hex_i
    have he_eq : F e = F i := Nat.find_spec hex_i
    refine ⟨e, he_eq, N, fun n hn => ?_⟩
    have hx₀_in : x₀ ∈ listContent (prefixList T n) := by
      rw [mem_listContent, mem_prefixList]
      exact ⟨n₀, by omega, hn₀⟩
    have hcont_ne : listContent (prefixList T n) ≠ ∅ := by
      intro h0
      rw [h0] at hx₀_in
      exact hx₀_in
    have hcons_iff : ∀ k : ℕ, listContent (prefixList T n) ⊆ F k ↔ F i ⊆ F k := by
      intro k
      constructor
      · intro hsub
        by_contra hnot
        have hx₀Fk : x₀ ∈ F k := hsub hx₀_in
        have hFkS₀ : F k ∈ S₀ := hSfin.mem_toFinset.mpr ⟨⟨k, rfl⟩, hx₀Fk⟩
        have hFkbad : F k ∈ bad := Finset.mem_filter.mpr ⟨hFkS₀, hnot⟩
        rcases Classical.choose_spec (hbad_wit (F k) hFkbad) with ⟨x, hTx, hxFk⟩
        have hlt_n : witTime (F k) < n := by
          have hle_sup : witTime (F k) ≤ bad.sup witTime := Finset.le_sup hFkbad
          omega
        have hx_in : x ∈ listContent (prefixList T n) := by
          rw [mem_listContent, mem_prefixList]
          refine ⟨witTime (F k), hlt_n, ?_⟩
          simpa [witTime, hFkbad] using hTx
        exact hxFk (hsub hx_in)
      · intro hsub
        exact (listContent_prefixList_subset hT n).trans hsub
    have hP_iff : ∀ j : ℕ,
        (listContent (prefixList T n) ⊆ F j ∧
          ∀ k : ℕ, listContent (prefixList T n) ⊆ F k → ¬ (F k ⊂ F j)) ↔ F j = F i := by
      intro j
      constructor
      · rintro ⟨hjcons, hjmin⟩
        have hsub : F i ⊆ F j := (hcons_iff j).mp hjcons
        apply Set.Subset.antisymm _ hsub
        by_contra hne_sub
        have hss : F i ⊂ F j := ⟨hsub, hne_sub⟩
        exact hjmin e ((hcons_iff e).mpr (by rw [he_eq])) (by rwa [he_eq])
      · intro hjeq
        refine ⟨(hcons_iff j).mpr (by rw [hjeq]), fun k hkcons hss => ?_⟩
        have hsub : F i ⊆ F k := (hcons_iff k).mp hkcons
        rw [hjeq] at hss
        exact hss.2 hsub
    have hexP : ∃ j : ℕ, listContent (prefixList T n) ⊆ F j ∧
        ∀ k : ℕ, listContent (prefixList T n) ⊆ F k → ¬ (F k ⊂ F j) :=
      ⟨e, (hP_iff e).mpr he_eq⟩
    unfold minConsistentLearner
    simp only [hcont_ne, ↓reduceIte, hexP, ↓reduceDIte]
    apply le_antisymm
    · exact Nat.find_min' hexP ((hP_iff e).mpr he_eq)
    · exact Nat.find_min' hex_i ((hP_iff (Nat.find hexP)).mp (Nat.find_spec hexP))

/-- Alias exposing `gold67_finite_thickness_implies_txtex` under the concise name
`gold67_finite_thickness_txtex`. -/
theorem gold67_finite_thickness_txtex {α : Type} {F : LangFamily α}
    (hFT : HasFiniteThickness F) : TxtEx F :=
  gold67_finite_thickness_implies_txtex hFT

/-- Concrete infinite family of infinite languages with finite thickness: the upper rays
`rayFamily k = {x : ℕ | k ≤ x}` (a strictly decreasing chain `L₀ ⊃ L₁ ⊃ ...`). -/
def rayFamily : DecFamily ℕ :=
  fun k x => decide (k ≤ x)

/-- Every ray `rayFamily.toLangFamily k` is `{x : ℕ | k ≤ x}`. -/
theorem rayFamily_eq_Ici (k : ℕ) : rayFamily.toLangFamily k = {x : ℕ | k ≤ x} := by
  ext x
  simp [rayFamily]

/-- Every language in `rayFamily` is infinite. -/
theorem rayFamily_infinite (k : ℕ) : (rayFamily.toLangFamily k).Infinite := by
  rw [rayFamily_eq_Ici]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => k + n) ?_ ?_
  · intro m n h
    dsimp only at h
    omega
  · intro n
    show k ≤ k + n
    omega

/-- `rayFamily` has finite thickness: any `x : ℕ` belongs only to `rayFamily k` for `k ≤ x`. -/
theorem rayFamily_hasFiniteThickness : HasFiniteThickness rayFamily.toLangFamily := by
  intro x
  have hsub : {L : Set ℕ | rayFamily.toLangFamily.Contains L ∧ x ∈ L} ⊆
      (fun k => rayFamily.toLangFamily k) '' {k : ℕ | k < x + 1} := by
    intro L hL
    rcases hL with ⟨⟨k, rfl⟩, hx⟩
    rw [rayFamily_eq_Ici] at hx
    change k ≤ x at hx
    refine ⟨k, ?_, rfl⟩
    show k < x + 1
    omega
  exact ((Set.finite_lt_nat (x + 1)).image _).subset hsub

/-- `{k}` is an explicit singleton tell-tale for `rayFamily.toLangFamily k`. -/
theorem rayFamily_telltale (k : ℕ) :
    IsTellTale rayFamily.toLangFamily (rayFamily.toLangFamily k) {k} := by
  refine ⟨Set.finite_singleton k, ?_, fun j hj hss => ?_⟩
  · rw [rayFamily_eq_Ici]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact le_refl k
  · have hkj : k ∈ rayFamily.toLangFamily j := hj (Set.mem_singleton k)
    rw [rayFamily_eq_Ici] at hkj
    change j ≤ k at hkj
    have hrev : rayFamily.toLangFamily k ⊆ rayFamily.toLangFamily j := by
      intro y hy
      rw [rayFamily_eq_Ici] at hy ⊢
      change k ≤ y at hy
      change j ≤ y
      exact le_trans hkj hy
    exact hss.2 hrev

/-- `rayFamily` is an infinite family of infinite languages that IS `TxtEx`-learnable. -/
theorem rayFamily_txtex : TxtEx rayFamily.toLangFamily :=
  gold67_finite_thickness_implies_txtex rayFamily_hasFiniteThickness

/-! ## Section 3: Finite Identification (`FinIdent`) and Mind-Change Bounds -/

/-- A finite-identification learner outputs `none` while waiting for more data and `some e` when
committing permanently to hypothesis `e`. -/
abbrev FinLearner (σ : Type) := List σ → Option ℕ

/-- A learner `M` finitely identifies `L` on text `T` if it outputs `none` until some stage `N`
and then outputs `some e` with `F e = L` forever (zero mind changes after first conjecture). -/
def IdentifiesFinOn {α : Type} (M : FinLearner (Option α)) (F : LangFamily α)
    (L : Set α) (T : TextData α) : Prop :=
  ∃ N e : ℕ, F e = L ∧
    (∀ n < N, M (prefixList T n) = none) ∧
    (∀ n ≥ N, M (prefixList T n) = some e)

/-- The class `FinIdent` of finitely identifiable language families from positive text. -/
def FinIdent {α : Type} (F : LangFamily α) : Prop :=
  ∃ M : FinLearner (Option α), ∀ i : ℕ, ∀ T : TextData α,
    IsTextFor (F i) T → IdentifiesFinOn M F (F i) T

/-- Every finitely identifiable family is `TxtEx`-identifiable (`FinIdent ⊆ TxtEx`). -/
theorem gold67_finIdent_implies_txtex {α : Type} {F : LangFamily α}
    (h : FinIdent F) : TxtEx F := by
  rcases h with ⟨M, hM⟩
  refine ⟨fun σ => (M σ).getD 0, fun i T hT => ?_⟩
  rcases hM i T hT with ⟨N, e, he, _, hge⟩
  refine ⟨e, he, N, fun n hn => ?_⟩
  simp [hge n hn]

/-- **Strict-Inclusion Obstruction for `FinIdent` (`gold67_finIdent_forbids_strict_inclusion`):**
No finitely identifiable family can contain two languages `F i ⊂ F j` (both admitting texts). -/
theorem gold67_finIdent_forbids_strict_inclusion {α : Type} {F : LangFamily α}
    (hFin : FinIdent F) {i j : ℕ} (hss : F i ⊂ F j)
    (hTi : ∃ T : TextData α, IsTextFor (F i) T)
    (hTj : ∃ T : TextData α, IsTextFor (F j) T) : False := by
  rcases hFin with ⟨M, hM⟩
  rcases hTi with ⟨Ti, hTi_valid⟩
  rcases hTj with ⟨Tj, hTj_valid⟩
  rcases hM i Ti hTi_valid with ⟨N, e, he, _, hge⟩
  let σ : List (Option α) := prefixList Ti N
  have hσ_sub : listContent σ ⊆ F j := (listContent_prefixList_subset hTi_valid N).trans hss.1
  let T' : TextData α := prependSeq σ Tj
  have hT'_valid : IsTextFor (F j) T' := isTextFor_prependSeq hTj_valid hσ_sub
  rcases hM j T' hT'_valid with ⟨N', e', he', hlt', hge'⟩
  have hMN : M (prefixList T' N) = some e := by
    have hpref : prefixList T' N = σ := by
      simpa [σ] using prefixList_prependSeq_eq σ Tj
    rw [hpref]
    exact hge N (le_refl N)
  have hN'_le_N : N' ≤ N := by
    by_contra hgt
    have hlt : N < N' := by omega
    have hnone := hlt' N hlt
    rw [hMN] at hnone
    cases hnone
  have hMN' : M (prefixList T' N) = some e' := hge' N hN'_le_N
  have he_eq : e = e' := Option.some.inj (hMN.symm.trans hMN')
  have hEq : F i = F j := by
    rw [← he, he_eq, he']
  exact hss.2 (by rw [hEq])

/-- **`FIN ∉ FinIdent` (`gold67_fin_not_finIdent`):** `finFamilyNat` is not finitely identifiable,
witnessed by `∅ ⊂ {0}`. -/
theorem gold67_fin_not_finIdent : ¬ FinIdent finFamilyNat.toLangFamily := by
  intro hFin
  have hss : finFamilyNat.toLangFamily 0 ⊂ finFamilyNat.toLangFamily 1 := by
    refine ⟨fun x hx => ?_, fun hrev => ?_⟩
    · simp [finFamilyNat] at hx
    · have h0 : 0 ∈ finFamilyNat.toLangFamily 1 := by simp [finFamilyNat]
      have h0' := hrev h0
      simp [finFamilyNat] at h0'
  exact gold67_finIdent_forbids_strict_inclusion hFin hss
    (exists_text_for_countable _) (exists_text_for_countable _)

/-- **Strict Separation `FinIdent ⊊ TxtEx` (`gold67_finIdent_strictly_below_txtex`):**
Finite identification is strictly weaker than identification in the limit, witnessed by `FIN`. -/
theorem gold67_finIdent_strictly_below_txtex :
    (∀ (α : Type) (F : LangFamily α), FinIdent F → TxtEx F) ∧
    (TxtEx finFamilyNat.toLangFamily ∧ ¬ FinIdent finFamilyNat.toLangFamily) :=
  ⟨fun _ _ h => gold67_finIdent_implies_txtex h, ⟨gold67_fin_in_txtex, gold67_fin_not_finIdent⟩⟩

/-- Counts the number of hypothesis changes of learner `M` along the first `N` transitions of
stream `S`. -/
def mindChanges {σ : Type} (M : Learner σ) (S : ℕ → σ) (N : ℕ) : ℕ :=
  ((List.range N).filter fun n => decide (M (prefixList S (n + 1)) ≠ M (prefixList S n))).length

/-- Counts the number of hypothesis changes of learner `M` along all transitions within a finite
prefix `l`. -/
def prefixMindChanges {σ : Type} (M : Learner σ) (l : List σ) : ℕ :=
  ((List.range l.length).filter fun n => decide (M (l.take (n + 1)) ≠ M (l.take n))).length

/-- A family `F` is `k`-mind-change learnable if some `TxtEx` learner for `F` makes at most `k`
mind changes on every valid text for every language in `F`. -/
def MindChangeBounded {α : Type} (k : ℕ) (F : LangFamily α) : Prop :=
  ∃ M : Learner (Option α),
    (∀ i : ℕ, IdentifiesText M F (F i)) ∧
    (∀ i : ℕ, ∀ T : TextData α, IsTextFor (F i) T → ∀ N : ℕ, mindChanges M T N ≤ k)

private theorem exists_step_change {σ : Type} (M : Learner σ) (l : List σ) {a b : ℕ}
    (hab : a ≤ b) (hne : M (l.take a) ≠ M (l.take b)) :
    ∃ n : ℕ, a ≤ n ∧ n < b ∧ M (l.take (n + 1)) ≠ M (l.take n) := by
  by_contra hall
  push Not at hall
  have hconst : ∀ d : ℕ, a + d ≤ b → M (l.take (a + d)) = M (l.take a) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
        intro hle
        have hstep := hall (a + d) (by omega) (by omega)
        rw [← Nat.add_assoc, hstep, ih (by omega)]
  have hEq := hconst (b - a) (by omega)
  rw [Nat.add_sub_cancel' hab] at hEq
  exact hne hEq.symm

private theorem list_filter_length_append {α : Type} (p : α → Bool) (l₁ l₂ : List α) :
    ((l₁ ++ l₂).filter p).length = (l₁.filter p).length + (l₂.filter p).length := by
  rw [List.filter_append, List.length_append]

private theorem prefixMindChanges_append_ge_succ {σ : Type} (M : Learner σ)
    (l₁ l₂ : List σ) (hne : M l₁ ≠ M (l₁ ++ l₂)) :
    prefixMindChanges M l₁ + 1 ≤ prefixMindChanges M (l₁ ++ l₂) := by
  unfold prefixMindChanges
  have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  rw [hlen, List.range_add, list_filter_length_append]
  have hleft :
      ((List.range l₁.length).filter fun n =>
        decide (M ((l₁ ++ l₂).take (n + 1)) ≠ M ((l₁ ++ l₂).take n))) =
      ((List.range l₁.length).filter fun n =>
        decide (M (l₁.take (n + 1)) ≠ M (l₁.take n))) := by
    apply List.filter_congr
    intro n hn
    rw [List.mem_range] at hn
    have h1 : (l₁ ++ l₂).take (n + 1) = l₁.take (n + 1) := List.take_append_of_le_length (by omega)
    have h2 : (l₁ ++ l₂).take n = l₁.take n := List.take_append_of_le_length (by omega)
    rw [h1, h2]
  rw [hleft]
  have hta : (l₁ ++ l₂).take l₁.length = l₁ := by
    rw [List.take_append_of_le_length (le_refl _), List.take_length]
  have htb : (l₁ ++ l₂).take (l₁.length + l₂.length) = l₁ ++ l₂ := by
    rw [← List.length_append, List.take_length]
  have hne' : M ((l₁ ++ l₂).take l₁.length) ≠ M ((l₁ ++ l₂).take (l₁.length + l₂.length)) := by
    rw [hta, htb]
    exact hne
  obtain ⟨n, hge, hlt, hchg⟩ :=
    exists_step_change M (l₁ ++ l₂) (Nat.le_add_right l₁.length l₂.length) hne'
  have hmem : n ∈ ((List.range l₂.length).map (l₁.length + ·)).filter fun m =>
      decide (M ((l₁ ++ l₂).take (m + 1)) ≠ M ((l₁ ++ l₂).take m)) := by
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true hchg⟩
    rw [List.mem_map]
    refine ⟨n - l₁.length, List.mem_range.mpr (by omega), by omega⟩
  have hpos : 0 < (((List.range l₂.length).map (l₁.length + ·)).filter fun m =>
      decide (M ((l₁ ++ l₂).take (m + 1)) ≠ M ((l₁ ++ l₂).take m))).length :=
    List.length_pos_of_mem hmem
  omega

private theorem finFamilyNat_prefix_set (k : ℕ) :
    finFamilyNat.toLangFamily (2 ^ k - 1) = {x : ℕ | x < k} := by
  ext x
  change (2 ^ k - 1).testBit x = true ↔ x < k
  rw [Nat.testBit_two_pow_sub_one]
  simp

private theorem exists_chain_mind_changes (M : Learner (Option ℕ))
    (hM : ∀ i : ℕ, IdentifiesText M finFamilyNat.toLangFamily (finFamilyNat.toLangFamily i)) :
    ∀ k : ℕ, ∃ l : List (Option ℕ),
      listContent l = {x : ℕ | x < k} ∧
      finFamilyNat.toLangFamily (M l) = {x : ℕ | x < k} ∧
      k ≤ prefixMindChanges M l := by
  intro k
  induction k with
  | zero =>
      let T0 : TextData ℕ := fun _ => none
      have hT0 : IsTextFor (finFamilyNat.toLangFamily 0) T0 := by
        ext x
        simp [textContent, T0, finFamilyNat]
      rcases hM 0 T0 hT0 with ⟨e, he, N, hN⟩
      refine ⟨prefixList T0 N, ?_, ?_, Nat.zero_le _⟩
      · ext x
        simp [mem_listContent, mem_prefixList, T0]
      · rw [hN N (le_refl N), he]
        ext x
        simp [finFamilyNat]
  | succ k ih =>
      rcases ih with ⟨l, hl_cont, hl_id, hl_mc⟩
      let lbase : List (Option ℕ) := l ++ [some k]
      let T : TextData ℕ := prependSeq lbase (fun _ => none)
      have hT_valid : IsTextFor (finFamilyNat.toLangFamily (2 ^ (k + 1) - 1)) T := by
        rw [finFamilyNat_prefix_set]
        ext x
        constructor
        · rintro ⟨n, hn⟩
          unfold T prependSeq at hn
          by_cases hlt : n < lbase.length
          · simp only [hlt, ↓reduceDIte] at hn
            have hxmem : some x ∈ lbase := by
              rw [← hn]
              exact List.get_mem lbase ⟨n, hlt⟩
            simp only [lbase, List.mem_append, List.mem_singleton, Option.some.injEq] at hxmem
            rcases hxmem with hx | rfl
            · have hxk : x < k := by
                have : x ∈ listContent l := hx
                rw [hl_cont] at this
                exact this
              change x < k + 1
              omega
            · exact Nat.lt_succ_self x
          · simp only [hlt, ↓reduceDIte] at hn
            cases hn
        · intro hxk
          change x < k + 1 at hxk
          show ∃ n : ℕ, T n = some x
          by_cases hxlt : x < k
          · have hx_in : some x ∈ l := by
              have : x ∈ listContent l := by rw [hl_cont]; exact hxlt
              exact this
            rcases List.mem_iff_get.mp hx_in with ⟨idx, hidx⟩
            refine ⟨idx.val, ?_⟩
            have hlt_base : idx.val < lbase.length := by
              simp [lbase]
              omega
            unfold T prependSeq
            simp only [hlt_base, ↓reduceDIte]
            simpa [lbase, List.get_eq_getElem, List.getElem_append_left idx.isLt] using hidx
          · have hxeq : x = k := by omega
            subst hxeq
            refine ⟨l.length, ?_⟩
            have hlt_base : l.length < lbase.length := by simp [lbase]
            unfold T prependSeq
            simp only [hlt_base, ↓reduceDIte]
            simp [lbase]
      rcases hM (2 ^ (k + 1) - 1) T hT_valid with ⟨e, he, N, hN⟩
      let Mlen : ℕ := max N lbase.length
      let l' : List (Option ℕ) := prefixList T Mlen
      have hpref : l' = l ++ ([some k] ++ prefixList (fun _ => none) (Mlen - lbase.length)) := by
        have h1 := prefixList_prependSeq_ge lbase (fun _ => none) (le_max_right N lbase.length)
        simpa [l', T, Mlen, lbase, List.append_assoc] using h1
      have hMl'_eq : finFamilyNat.toLangFamily (M l') = {x : ℕ | x < k + 1} := by
        rw [hN Mlen (le_max_left N lbase.length), he, finFamilyNat_prefix_set]
      have hne : M l ≠ M l' := by
        intro heq
        have hset : ({x : ℕ | x < k} : Set ℕ) = {x : ℕ | x < k + 1} := by
          rw [← hl_id, heq, hMl'_eq]
        have hk_in : k ∈ ({x : ℕ | x < k} : Set ℕ) := by
          rw [hset]
          exact Nat.lt_succ_self k
        exact Nat.lt_irrefl k hk_in
      have hmc_step : prefixMindChanges M l + 1 ≤ prefixMindChanges M l' := by
        rw [hpref] at hne ⊢
        exact prefixMindChanges_append_ge_succ M l _ hne
      refine ⟨l', ?_, hMl'_eq, by omega⟩
      apply Set.Subset.antisymm
      · have hsub := listContent_prefixList_subset hT_valid Mlen
        rwa [finFamilyNat_prefix_set] at hsub
      · intro x hx
        change x < k + 1 at hx
        rw [hpref, listContent_append, listContent_append]
        by_cases hxlt : x < k
        · left
          rw [hl_cont]
          exact hxlt
        · right
          left
          have hxeq : x = k := by omega
          subst hxeq
          simp [mem_listContent]

/-- **Unbounded Mind Changes for `FIN` (`gold67_fin_unbounded_mind_changes`):**
For every finite bound `k : ℕ`, no `TxtEx` learner can identify `finFamilyNat` with at most `k`
mind changes per text. -/
theorem gold67_fin_unbounded_mind_changes (k : ℕ) :
    ¬ MindChangeBounded k finFamilyNat.toLangFamily := by
  rintro ⟨M, hM, hbd⟩
  obtain ⟨l, hl_cont, _, hl_mc⟩ := exists_chain_mind_changes M hM (k + 1)
  let T : TextData ℕ := prependSeq l (fun _ => none)
  have hT_valid : IsTextFor (finFamilyNat.toLangFamily (2 ^ (k + 1) - 1)) T := by
    rw [finFamilyNat_prefix_set]
    ext x
    constructor
    · rintro ⟨n, hn⟩
      unfold T prependSeq at hn
      by_cases hlt : n < l.length
      · simp only [hlt, ↓reduceDIte] at hn
        have hx : x ∈ listContent l := by
          rw [mem_listContent, ← hn]
          exact List.get_mem l ⟨n, hlt⟩
        rwa [hl_cont] at hx
      · simp only [hlt, ↓reduceDIte] at hn
        cases hn
    · intro hx
      have hx_in : some x ∈ l := by
        have : x ∈ listContent l := by rw [hl_cont]; exact hx
        exact this
      rcases List.mem_iff_get.mp hx_in with ⟨idx, hidx⟩
      refine ⟨idx.val, ?_⟩
      unfold T prependSeq
      simp only [idx.isLt, ↓reduceDIte]
      exact hidx
  have hpref_take : ∀ m ≤ l.length, prefixList T m = l.take m := by
    intro m hm
    apply List.ext_getElem
    · simp [hm]
    · intro i hi1 hi2
      have hilt : i < l.length := by simp at hi1; omega
      simp [prefixList, T, prependSeq, hilt]
  have hmc_eq : mindChanges M T l.length = prefixMindChanges M l := by
    unfold mindChanges prefixMindChanges
    congr 1
    apply List.filter_congr
    intro n hn
    rw [List.mem_range] at hn
    rw [hpref_take (n + 1) (by omega), hpref_take n (by omega)]
  have hle := hbd (2 ^ (k + 1) - 1) T hT_valid l.length
  rw [hmc_eq] at hle
  omega

/-! ## Section 4: Concrete Kernel-Verified Witnesses (Pure `by decide`) -/

/-- A concrete 4-language indexed decidable family over `ℕ`:
- index `0`: `∅`
- index `1`: `{0}`
- index `2`: `{x | x % 2 = 0}` (`Even`)
- index `≥ 3`: `Set.univ` (`Univ`) -/
def fourLangFamily : DecFamily ℕ
  | 0, _ => false
  | 1, x => decide (x = 0)
  | 2, x => decide (x % 2 = 0)
  | _ + 3, _ => true

/-- Kernel-verified witness: `enumInfLearner fourLangFamily` converges to index `0` (`∅`) on
`[(0, false), (1, false)]`. -/
theorem witness_enumInf_empty :
    enumInfLearner fourLangFamily [(0, false), (1, false)] = 0 := by
  decide

/-- Kernel-verified witness: `enumInfLearner fourLangFamily` converges to index `1` (`{0}`) on
`[(0, true), (1, false), (2, false)]`. -/
theorem witness_enumInf_singleton_zero :
    enumInfLearner fourLangFamily [(0, true), (1, false), (2, false)] = 1 := by
  decide

/-- Kernel-verified witness: `enumInfLearner fourLangFamily` converges to index `2` (`Even`) on
`[(0, true), (1, false), (2, true)]`. -/
theorem witness_enumInf_even :
    enumInfLearner fourLangFamily [(0, true), (1, false), (2, true)] = 2 := by
  decide

/-- Kernel-verified witness: `enumInfLearner fourLangFamily` converges to index `3` (`Univ`) on
`[(0, true), (1, true), (2, true)]`. -/
theorem witness_enumInf_univ :
    enumInfLearner fourLangFamily [(0, true), (1, true), (2, true)] = 3 := by
  decide

/-- Kernel-verified witness: `memorizeNatLearner` outputs exact bitmask `5` (`{0, 2}`) on
`[some 2, none, some 0, some 2]`. -/
theorem witness_memorizeNat_bitmask :
    memorizeNatLearner [some 2, none, some 0, some 2] = 5 := by
  decide

/-- **Sharp `FIN` vs. `FIN ∪ {ℕ}` Boundary (`gold67_fin_vs_fin_union_univ_boundary`):**
Adding the single universal language `ℕ` to `FIN` crosses the exact positive-text boundary:
1. `FIN` is `TxtEx`-learnable (with unbounded mind changes, hence outside `FinIdent`),
2. `FIN ∪ {ℕ}` remains `InfEx`-learnable via `enumInfLearner`,
3. `FIN ∪ {ℕ}` fails `TxtEx` unconditionally. -/
theorem gold67_fin_vs_fin_union_univ_boundary :
    TxtEx finFamilyNat.toLangFamily ∧
    ¬ FinIdent finFamilyNat.toLangFamily ∧
    (∀ k : ℕ, ¬ MindChangeBounded k finFamilyNat.toLangFamily) ∧
    InfEx finUnionUnivNat.toLangFamily ∧
    ¬ TxtEx finUnionUnivNat.toLangFamily :=
  ⟨gold67_fin_in_txtex,
   gold67_fin_not_finIdent,
   gold67_fin_unbounded_mind_changes,
   gold67_indexed_decidable_infex finUnionUnivNat,
   gold67_fin_union_univ_not_txtex⟩

end PNP.Gold67TellTaleAndFiniteThicknessTheorem
