/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SavickySielingRestrictedBPModelCore
import Mathlib.Data.Nat.Log

/-!
# Full-Degree & Full-Sensitive Lower Bounds for Restricted-Parity/Or BPs (Savický–Sieling '01)

This module proves the general exponential lower bounds for `(⊕, k)`-, `(∨, k)`-, and
`(∧, k)`-branching programs from Sections 2–3 of Petr Savický and Detlef Sieling, *A Hierarchy
Result for Read-Once Branching Programs with Restricted Parity Nondeterminism*, *ECCC* TR01-017
(`https://eccc.weizmann.ac.il/report/2001/017/`), *MFCS 2000*
(`https://doi.org/10.1007/3-540-44612-5_60`), and *Theoretical Computer Science*
(`https://doi.org/10.1016/j.tcs.2005.03.016`):

1. **Venn-Diagram Cell Selection & `Lemma 5` (`Section 1`):**
   - `ss01_lem5_covering_projection_of_large_bucket`: partitions `A = ⋃_{i=1}^k X_i` by
     Venn-diagram membership signatures, selects a large cell of size `≥ t / 2^{k-1}` per `X_i`,
     and drives `rect_density_induction` + `rectTuple_to_projection` (`[SS-E2]`) to construct a
     covering projection `φ : Projection A d` (`1 ≤ d ≤ k`) inside any dense bucket `T`.
2. **`Lemmas 6 & 10` and Measure-Normalized `Theorems 3 & 9` (`Section 2`):**
   - `ss01_lem6_xor_k_deg_lt`: any covering projection inside `T` collapses `XorKBP` to an
     `𝔽_2`-polynomial of degree `≤ d - 1` (`¬ IsFullDegreeBoolFn`).
   - `ss01_lem10_or_k_not_full_sensitive`: any covering projection inside `T` kills full
     sensitivity for `OrKBP`.
   - `ss01_thm3_xor_k_bp_lb`, `ss01_thm9_or_k_bp_lb`, and `ss01_thm9_and_k_bp_lb`: exact
     tuple-dependent reach-probability normalization (`[SS-E1]`: `∑_v |T_v| / 2^{|A_v|} = 1`)
     giving `2^{⌊m/k⌋ / 4^k} < 2 * ((2n + 1) * P.size)^k`.
3. **Explicit Multipointer Functions `fnk` / `gnk`, `Lemma 11`, & `Theorems 12 & 13` (`Section 3`):**
   - Explicit majority-pointer functions `fnk n k` and `gnk n k`, `ss01_lem11_majority_force`
     (`|A| ≤ s / 2 - 2`), and exponential lower bounds `ss01_thm12_fnk_xor_k_lb`,
     `ss01_thm13_gnk_or_k_lb`, and `ss01_thm13_not_gnk_and_k_lb`.
-/

set_option autoImplicit false

namespace PNP.SavickySielingFullDegSensitiveLBTheorem

open scoped BigOperators
open PNP.SavickySielingRestrictedBPModelCore

/-! ## Section 1: Venn-Diagram Cell Selection & `Lemma 5` -/

section Lemma5CoveringProjection

open Classical

private def vennSig {n k : Nat} (X : Fin k → Finset (Fin n)) (a : Fin n) : Fin k → Bool :=
  fun i => decide (a ∈ X i)

private noncomputable def vennCell {n k : Nat} (X : Fin k → Finset (Fin n)) (A : Finset (Fin n))
    (σ : Fin k → Bool) : Finset (Fin n) :=
  A.filter fun a => vennSig X a = σ

private theorem vennCell_disjoint {n k : Nat} {X : Fin k → Finset (Fin n)} {A : Finset (Fin n)}
    {σ₁ σ₂ : Fin k → Bool} (hne : σ₁ ≠ σ₂) :
    Disjoint (vennCell X A σ₁) (vennCell X A σ₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  simp only [vennCell, Finset.mem_filter] at ha₁ ha₂
  exact hne (ha₁.2.symm.trans ha₂.2)

private theorem card_sigs_at_true (k : Nat) (i : Fin k) :
    (Finset.univ.filter fun σ : Fin k → Bool => σ i = true).card = 2 ^ (k - 1) := by
  let e : {σ : Fin k → Bool // σ i = true} ≃ ({j : Fin k // j ≠ i} → Bool) :=
    { toFun := fun σ j => σ.1 j.1
      invFun := fun f => ⟨fun j => if h : j = i then true else f ⟨j, h⟩, by simp⟩
      left_inv := fun σ => by
        ext j
        by_cases h : j = i
        · subst h; simp [σ.2]
        · simp [h]
      right_inv := fun f => by
        ext ⟨j, hj⟩
        simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_fin]
  simp [Fintype.card_unique]

private theorem exists_large_vennCell {n k t : Nat} (X : Fin k → Finset (Fin n))
    (hsub : ∀ i, X i ⊆ Finset.univ.biUnion X) (ht : ∀ i, t ≤ (X i).card) (i : Fin k) :
    ∃ σ : Fin k → Bool, σ i = true ∧
      t ≤ 2 ^ (k - 1) * (vennCell X (Finset.univ.biUnion X) σ).card := by
  let A := Finset.univ.biUnion X
  let Sigs := Finset.univ.filter fun σ : Fin k → Bool => σ i = true
  have hSigs_card : Sigs.card = 2 ^ (k - 1) := card_sigs_at_true k i
  have hcov : X i ⊆ Sigs.biUnion (fun σ => vennCell X A σ) := by
    intro a ha
    simp only [Finset.mem_biUnion, Sigs, vennCell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨vennSig X a, by simp [vennSig, ha], hsub i ha, rfl⟩
  have hle_sum : t ≤ ∑ σ ∈ Sigs, (vennCell X A σ).card := by
    calc t ≤ (X i).card := ht i
      _ ≤ (Sigs.biUnion (fun σ => vennCell X A σ)).card := Finset.card_le_card hcov
      _ = ∑ σ ∈ Sigs, (vennCell X A σ).card := by
          rw [Finset.card_biUnion]
          intro σ₁ _ σ₂ _ hne
          exact vennCell_disjoint hne
  have hne : Sigs.Nonempty := by
    rw [← Finset.card_pos, hSigs_card]
    exact Nat.pow_pos (by decide)
  obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ := Finset.exists_max_image Sigs (fun σ => (vennCell X A σ).card) hne
  have hsum_le : ∑ σ ∈ Sigs, (vennCell X A σ).card ≤ Sigs.card * (vennCell X A σ₀).card := by
    calc ∑ σ ∈ Sigs, (vennCell X A σ).card
        ≤ ∑ _σ ∈ Sigs, (vennCell X A σ₀).card := Finset.sum_le_sum fun σ hσ => hσ₀_max σ hσ
      _ = Sigs.card * (vennCell X A σ₀).card := by simp [Finset.sum_const]
  refine ⟨σ₀, (Finset.mem_filter.mp hσ₀_mem).2, ?_⟩
  rw [hSigs_card] at hsum_le
  exact le_trans hle_sum hsum_le

private noncomputable def extractAssignTuple {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))), (∀ S ∈ L, S ⊆ A) → (A → Bool) → AssignTuple L
  | [], _, _ => PUnit.unit
  | S :: rest, hsub, f =>
      (fun x => f ⟨x.1, hsub S List.mem_cons_self x.2⟩,
       extractAssignTuple rest (fun T hT => hsub T (List.mem_cons_of_mem _ hT)) f)

private noncomputable def rect0ToAssign {n : Nat} {A : Finset (Fin n)}
    (post : List (Finset (Fin n))) (rem : Finset (Fin n))
    (r : RectTuple [] post rem) : A → Bool :=
  assignListEval post r.2.1 (overrideOn rem r.2.2 (fun _ => false))

private theorem assignListEval_override_at_not_mem {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))) (a : AssignTuple L) (base : A → Bool)
      (x : {u : Fin n // u ∈ A}), (∀ S ∈ L, x.1 ∉ S) →
      assignListEval L a base x = base x
  | [], _, base, _, _ => rfl
  | S :: rest, (_, a'), base, x, hnot => by
      have hxS : x.1 ∉ S := hnot S List.mem_cons_self
      dsimp only [assignListEval, overrideOn]
      simp only [hxS, ↓reduceDIte]
      exact assignListEval_override_at_not_mem rest a' base x
        fun T hT => hnot T (List.mem_cons_of_mem _ hT)

private theorem assignListEval_extract_eq {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))) (hsub : ∀ S ∈ L, S ⊆ A) (f : A → Bool)
      (base : A → Bool) (x : {u : Fin n // u ∈ A}),
      assignListEval L (extractAssignTuple L hsub f) base x =
        if ∃ S ∈ L, x.1 ∈ S then f x else base x
  | [], _, _, base, x => by simp [assignListEval]
  | S :: rest, hsub, f, base, x => by
      dsimp only [extractAssignTuple, assignListEval, overrideOn]
      by_cases hxS : x.1 ∈ S
      · have hex : ∃ T ∈ S :: rest, x.1 ∈ T := ⟨S, List.mem_cons_self, hxS⟩
        simp only [hxS, ↓reduceDIte, hex, ↓reduceIte]
      · simp only [hxS, ↓reduceDIte]
        rw [assignListEval_extract_eq rest (fun T hT => hsub T (List.mem_cons_of_mem _ hT)) f base x]
        by_cases hex_rest : ∃ T ∈ rest, x.1 ∈ T
        · have hex : ∃ T ∈ S :: rest, x.1 ∈ T := by
            rcases hex_rest with ⟨T, hT, hxT⟩
            exact ⟨T, List.mem_cons_of_mem _ hT, hxT⟩
          simp only [hex_rest, ↓reduceIte, hex]
        · have hnot : ¬ ∃ T ∈ S :: rest, x.1 ∈ T := by
            rintro ⟨T, hT, hxT⟩
            rcases List.mem_cons.mp hT with rfl | hT'
            · exact hxS hxT
            · exact hex_rest ⟨T, hT', hxT⟩
          simp only [hex_rest, ↓reduceIte, hnot]

private theorem extractAssignTuple_assignListEval {n : Nat} {A : Finset (Fin n)} :
    ∀ (L : List (Finset (Fin n))) (_hpw : L.Pairwise Disjoint)
      (hsub : ∀ S ∈ L, S ⊆ A) (a : AssignTuple L) (base : A → Bool),
      extractAssignTuple L hsub (assignListEval L a base) = a
  | [], _, _, _, _ => rfl
  | S :: rest, hpw, hsub, (u, a'), base => by
      have hpc := List.pairwise_cons.mp hpw
      have hrest_sub : ∀ T ∈ rest, T ⊆ A := fun T hT => hsub T (List.mem_cons_of_mem _ hT)
      have h1 : (fun x : S =>
          assignListEval (S :: rest) (u, a') base ⟨x.1, hsub S List.mem_cons_self x.2⟩) = u := by
        funext x
        dsimp only [assignListEval, overrideOn]
        simp only [x.2, ↓reduceDIte]
      have h2 : extractAssignTuple rest hrest_sub (assignListEval (S :: rest) (u, a') base) = a' := by
        have hcongr : ∀ (L' : List (Finset (Fin n))) (hsub' : ∀ T ∈ L', T ⊆ A)
            (f₁ f₂ : A → Bool)
            (_heq : ∀ T ∈ L', ∀ x ∈ T, ∀ hxA : x ∈ A, f₁ ⟨x, hxA⟩ = f₂ ⟨x, hxA⟩),
            extractAssignTuple L' hsub' f₁ = extractAssignTuple L' hsub' f₂ := by
          intro L'
          induction L' with
          | nil => intro _ _ _ _; rfl
          | cons T ts iht =>
              intro hsub'' f₁ f₂ heq
              dsimp only [extractAssignTuple]
              congr 1
              · funext y
                exact heq T List.mem_cons_self y.1 y.2 _
              · exact iht (fun U hU => hsub'' U (List.mem_cons_of_mem _ hU)) f₁ f₂
                  fun U hU => heq U (List.mem_cons_of_mem _ hU)
        rw [hcongr rest hrest_sub (assignListEval (S :: rest) (u, a') base) (assignListEval rest a' base)]
        · exact extractAssignTuple_assignListEval rest hpc.2 hrest_sub a' base
        · intro T hT x hxT hxA
          have hx_notS : x ∉ S := Finset.disjoint_right.mp (hpc.1 T hT) hxT
          dsimp only [assignListEval, overrideOn]
          simp only [hx_notS, ↓reduceDIte]
      exact Prod.ext h1 h2

private noncomputable def rectZeroEquiv {n : Nat} {A : Finset (Fin n)}
    (post : List (Finset (Fin n))) (rem : Finset (Fin n))
    (hpw : post.Pairwise Disjoint) (hsub : ∀ S ∈ post, S ⊆ A)
    (hdisj_rem : ∀ S ∈ post, Disjoint rem S)
    (hcov : ∀ a ∈ A, a ∈ rem ∨ ∃ S ∈ post, a ∈ S)
    (hrem_sub : rem ⊆ A) :
    RectTuple [] post rem ≃ (A → Bool) where
  toFun := rect0ToAssign post rem
  invFun f := (PUnit.unit, extractAssignTuple post hsub f, fun x => f ⟨x.1, hrem_sub x.2⟩)
  left_inv r := by
    rcases r with ⟨⟨⟩, a, rm⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact extractAssignTuple_assignListEval post hpw hsub a _
    · funext x
      dsimp only [rect0ToAssign]
      have hnot : ∀ S ∈ post, x.1 ∉ S := fun S hS =>
        Finset.disjoint_left.mp (hdisj_rem S hS) x.2
      rw [assignListEval_override_at_not_mem post a _ ⟨x.1, hrem_sub x.2⟩ hnot]
      dsimp only [overrideOn]
      simp only [x.2, ↓reduceDIte]
  right_inv f := by
    funext x
    dsimp only [rect0ToAssign]
    rw [assignListEval_extract_eq post hsub f]
    by_cases hex : ∃ S ∈ post, x.1 ∈ S
    · simp only [hex, ↓reduceIte]
    · simp only [hex, ↓reduceIte]
      have hxr : x.1 ∈ rem := (hcov x.1 x.2).resolve_right hex
      dsimp only [overrideOn]
      simp only [hxr, ↓reduceDIte]

private theorem rectTuple_toFinset_nil {n : Nat} {A : Finset (Fin n)}
    (post : List (Finset (Fin n))) (rem : Finset (Fin n))
    (r : RectTuple [] post rem) :
    RectTuple.toFinset (A := A) [] post rem r = {rect0ToAssign post rem r} := rfl

/-- **Lemma 5 (`ss01_lem5_covering_projection_of_large_bucket`):**
Given `1 ≤ k`, variable subsets `X : Fin k → Finset (Fin n)` of cardinality `≥ t`,
`A = ⋃ i, X i`, and `T : Finset (A → Bool)` satisfying `2 ^ (A.card + 1) ≤ T.card * 2 ^ (t / 4 ^ k)`
(equivalently `|T| ≥ 2^{|A| + 1} / 2^{t / 4^k}`), there exists a covering projection
`φ : Projection A d` of degree `1 ≤ d ≤ k` for `X` whose entire image `φ({0, 1}^d)` lies in `T`. -/
theorem ss01_lem5_covering_projection_of_large_bucket {n k t : Nat} (hk : 1 ≤ k)
    (X : Fin k → Finset (Fin n)) (ht : ∀ i : Fin k, t ≤ (X i).card)
    (T : Finset ((↥(Finset.univ.biUnion X) : Type _) → Bool))
    (hT : 2 ^ ((Finset.univ.biUnion X).card + 1) ≤ T.card * 2 ^ (t / 4 ^ k)) :
    ∃ (d : Nat), 1 ≤ d ∧ d ≤ k ∧
      ∃ φ : Projection (Finset.univ.biUnion X) d,
        φ.IsCovering X ∧ ∀ y : Fin d → Bool, φ.eval y ∈ T := by
  let A := Finset.univ.biUnion X
  have hsubX : ∀ i : Fin k, X i ⊆ A := fun i a ha => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
  have hr_pos : 1 ≤ t / 4 ^ k := by
    have hle_univ : T.card ≤ 2 ^ A.card := by
      have h1 := Finset.card_le_univ T
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
      exact h1
    let r0 := t / 4 ^ k
    by_contra h0
    have hz : r0 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
    change 2 ^ (A.card + 1) ≤ T.card * 2 ^ r0 at hT
    rw [hz, Nat.pow_zero, Nat.mul_one] at hT
    have hpow_pos : 0 < 2 ^ A.card := Nat.pow_pos (by decide)
    have hpow_lt : 2 ^ A.card < 2 ^ (A.card + 1) := by rw [Nat.pow_succ]; omega
    linarith
  have ht_pos : 1 ≤ t := le_trans hr_pos (Nat.div_le_self t (4 ^ k))
  let choiceFn (i : Fin k) :
      {σ : Fin k → Bool // σ i = true ∧ t ≤ 2 ^ (k - 1) * (vennCell X A σ).card} :=
    let h := exists_large_vennCell X hsubX ht i
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let sigsList : List (Fin k → Bool) := ((List.finRange k).map fun i => (choiceFn i).1).dedup
  have hsigs_nd : sigsList.Nodup := List.nodup_dedup _
  have hsigs_len1 : 1 ≤ sigsList.length := by
    have h0 : (⟨0, hk⟩ : Fin k) ∈ List.finRange k := List.mem_finRange _
    have hm : (choiceFn ⟨0, hk⟩).1 ∈ sigsList :=
      List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨0, hk⟩, h0, rfl⟩)
    exact List.length_pos_of_mem hm
  have hsigs_lenk : sigsList.length ≤ k := by
    have h1 : sigsList.length ≤ ((List.finRange k).map fun i => (choiceFn i).1).length :=
      List.Sublist.length_le (List.dedup_sublist _)
    simpa [List.length_map, List.length_finRange] using h1
  let post : List (Finset (Fin n)) := sigsList.map (vennCell X A)
  have hpost_len : post.length = sigsList.length := List.length_map _
  have hpost_pw : post.Pairwise Disjoint := by
    rw [List.pairwise_map]
    exact hsigs_nd.imp fun {σ₁ σ₂} hne => vennCell_disjoint hne
  have hpost_sub : ∀ S ∈ post, S ⊆ A := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨σ, _, rfl⟩
    exact Finset.filter_subset _ _
  let rem : Finset (Fin n) := A \ sigsList.toFinset.biUnion (vennCell X A)
  have hrem_sub : rem ⊆ A := Finset.sdiff_subset
  have hdisj_rem : ∀ S ∈ post, Disjoint rem S := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨σ, hσ, rfl⟩
    rw [Finset.disjoint_left]
    intro a ha_rem ha_cell
    have ha_bi : a ∈ sigsList.toFinset.biUnion (vennCell X A) :=
      Finset.mem_biUnion.mpr ⟨σ, List.mem_toFinset.mpr hσ, ha_cell⟩
    exact (Finset.mem_sdiff.mp ha_rem).2 ha_bi
  have hcov_A : ∀ a ∈ A, a ∈ rem ∨ ∃ S ∈ post, a ∈ S := by
    intro a ha
    by_cases hbi : a ∈ sigsList.toFinset.biUnion (vennCell X A)
    · rcases Finset.mem_biUnion.mp hbi with ⟨σ, hσ, haσ⟩
      exact Or.inr ⟨vennCell X A σ, List.mem_map.mpr ⟨σ, List.mem_toFinset.mp hσ, rfl⟩, haσ⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha, hbi⟩)
  have hcell_sz : ∀ S ∈ post, 1 ≤ S.card ∧ (t / 4 ^ k) * 2 ^ (post.length - 1) ≤ S.card := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨σ, hσ, rfl⟩
    have hmem : σ ∈ (List.finRange k).map (fun i => (choiceFn i).1) := List.mem_dedup.mp hσ
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    have hbig : t ≤ 2 ^ (k - 1) * (vennCell X A σ).card := by
      rw [← hi]; exact (choiceFn i).2.2
    have hpow_pos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
    have hpos_card : 1 ≤ (vennCell X A σ).card := by
      by_contra h0
      have hz : (vennCell X A σ).card = 0 := by omega
      rw [hz, Nat.mul_zero] at hbig
      omega
    have hdiv_le : (t / 4 ^ k) * 2 ^ (post.length - 1) ≤ (vennCell X A σ).card := by
      have hexp_le : (post.length - 1) + (k - 1) ≤ 2 * k := by
        rw [hpost_len]
        omega
      have hpow_prod : 2 ^ (post.length - 1) * 2 ^ (k - 1) ≤ 4 ^ k := by
        rw [← Nat.pow_add, show 4 = 2 ^ 2 by decide, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) hexp_le
      have hmul : (t / 4 ^ k) * 2 ^ (post.length - 1) * 2 ^ (k - 1) ≤
          2 ^ (k - 1) * (vennCell X A σ).card := by
        calc (t / 4 ^ k) * 2 ^ (post.length - 1) * 2 ^ (k - 1)
            = (t / 4 ^ k) * (2 ^ (post.length - 1) * 2 ^ (k - 1)) := by ring
          _ ≤ (t / 4 ^ k) * 4 ^ k := Nat.mul_le_mul_left _ hpow_prod
          _ ≤ t := Nat.div_mul_le_self t (4 ^ k)
          _ ≤ 2 ^ (k - 1) * (vennCell X A σ).card := hbig
      rw [Nat.mul_comm (2 ^ (k - 1)) (vennCell X A σ).card] at hmul
      exact Nat.le_of_mul_le_mul_right hmul hpow_pos
    exact ⟨hpos_card, hdiv_le⟩
  let e0 := rectZeroEquiv post rem hpost_pw hpost_sub hdisj_rem hcov_A hrem_sub
  let T' : Finset (RectTuple [] post rem) := T.map e0.symm.toEmbedding
  have hdens : (2 : ℚ) / (2 : ℚ) ^ ((t / 4 ^ k) * 2 ^ ([] : List (Finset (Fin n))).length) ≤
      finsetDensity T' := by
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one]
    unfold finsetDensity
    rw [Finset.card_map, Fintype.card_congr e0, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hq : (2 : ℚ) ^ (A.card + 1) ≤ (T.card : ℚ) * (2 : ℚ) ^ (t / 4 ^ k) := by
      exact_mod_cast hT
    have hpowA_pos : (0 : ℚ) < (2 : ℚ) ^ A.card := pow_pos (by decide) _
    have hpowr_pos : (0 : ℚ) < (2 : ℚ) ^ (t / 4 ^ k) := pow_pos (by decide) _
    push_cast
    rw [div_le_div_iff₀ hpowr_pos hpowA_pos]
    rw [pow_succ] at hq
    linarith
  have hpost_sz' : ∀ S ∈ post,
      1 ≤ S.card ∧ (t / 4 ^ k) * 2 ^ (([] : List (Finset (Fin n))).length + post.length - 1) ≤ S.card := by
    simpa only [List.length_nil, Nat.zero_add] using hcell_sz
  obtain ⟨R0, hR0⟩ := rect_density_induction (A := A) (t / 4 ^ k) rem post [] T'
    hpost_pw (fun _ h => by cases h) hpost_sz' hdens
  let R : RectTuple post.reverse [] rem := (List.append_nil post.reverse) ▸ R0
  have hR : ∀ g ∈ RectTuple.toFinset (A := A) post.reverse [] rem R,
      ∃ t' ∈ T', g ∈ RectTuple.toFinset (A := A) [] post rem t' := by
    have hcast : ∀ (L₁ L₂ : List (Finset (Fin n))) (h : L₁ = L₂) (R' : RectTuple L₁ [] rem),
        RectTuple.toFinset (A := A) L₂ [] rem (h ▸ R') = RectTuple.toFinset (A := A) L₁ [] rem R' := by
      rintro L₁ L₂ rfl R'; rfl
    intro g hg
    rw [hcast (post.reverse ++ []) post.reverse (List.append_nil post.reverse) R0] at hg
    exact hR0 g hg
  have hrev_pw : post.reverse.Pairwise Disjoint := by
    rw [List.pairwise_reverse]
    exact hpost_pw.imp fun h => h.symm
  have hrev_sub : ∀ j : Fin post.reverse.length, post.reverse[j] ⊆ A := fun j =>
    hpost_sub _ (List.mem_reverse.mp (List.getElem_mem j.isLt))
  obtain ⟨φ, hφ_mem, hφ_cov⟩ := rectTuple_to_projection (A := A) post.reverse rem hrev_pw hrev_sub R
  have hφ_in_T : ∀ y : Fin post.reverse.length → Bool, φ.eval y ∈ T := by
    intro y
    have hg := hφ_mem y
    obtain ⟨t', ht', hgt'⟩ := hR (φ.eval y) hg
    rw [rectTuple_toFinset_nil, Finset.mem_singleton] at hgt'
    have ht_orig : e0 t' ∈ T := by
      simp only [T', Finset.mem_map] at ht'
      rcases ht' with ⟨w, hw, hweq⟩
      rw [← hweq, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
      exact hw
    have hassign : φ.eval y = e0 t' := hgt'
    rwa [hassign]
  have hφ_isCov : φ.IsCovering X := by
    intro i
    have hmem_post : vennCell X A (choiceFn i).1 ∈ post :=
      List.mem_map.mpr ⟨(choiceFn i).1, List.mem_dedup.mpr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), rfl⟩
    have hmem_rev : vennCell X A (choiceFn i).1 ∈ post.reverse := List.mem_reverse.mpr hmem_post
    rcases List.mem_iff_getElem.mp hmem_rev with ⟨j, hj_lt, hj_eq⟩
    refine ⟨⟨j, hj_lt⟩, fun a ha => ?_⟩
    have ha_in := hφ_cov ⟨j, hj_lt⟩ a ha
    change a.1 ∈ post.reverse[j] at ha_in
    rw [hj_eq] at ha_in
    have hsig : vennSig X a.1 = (choiceFn i).1 := (Finset.mem_filter.mp ha_in).2
    have htrue : vennSig X a.1 i = true := by rw [hsig]; exact (choiceFn i).2.1
    simpa [vennSig] using htrue
  refine ⟨post.reverse.length, ?_, ?_, φ, hφ_isCov, hφ_in_T⟩
  · simpa [List.length_reverse, hpost_len] using hsigs_len1
  · simpa [List.length_reverse, hpost_len] using hsigs_lenk

end Lemma5CoveringProjection

/-! ## Section 2: `Lemmas 6 & 10` and Measure-Normalized `Theorems 3 & 9` (`[SS-E1]`) -/

section LowerBoundTheorems

open Classical

/-- Consistency of a walk `p` against a partial assignment `a : A → Bool`. -/
def ConsistentOnA {n : Nat} {A : Finset (Fin n)} (p : List (Nat × Fin n × Bool))
    (a : A → Bool) : Prop :=
  ∀ s ∈ p, ∃ hs : s.2.1 ∈ A, a ⟨s.2.1, hs⟩ = s.2.2

private theorem walkConsistent_substAssign {n : Nat} {A : Finset (Fin n)}
    {p : List (Nat × Fin n × Bool)} {a : A → Bool} (hc : ConsistentOnA p a)
    (b : {i : Fin n // i ∉ A} → Bool) :
    DetBP.WalkConsistent (substAssign a b) p := by
  intro s hs
  obtain ⟨hsA, ha⟩ := hc s hs
  dsimp only [substAssign]
  simp only [hsA, ↓reduceDIte, ha]

private theorem consistentOnA_of_walkConsistent {n : Nat} {A : Finset (Fin n)}
    {p : List (Nat × Fin n × Bool)} {a : A → Bool} {b : {i : Fin n // i ∉ A} → Bool}
    (hsub : DetBP.walkVars p ⊆ A) (hc : DetBP.WalkConsistent (substAssign a b) p) :
    ConsistentOnA p a := by
  intro s hs
  have hsA : s.2.1 ∈ A := hsub (DetBP.mem_walkVars_iff.mpr ⟨s, hs, rfl⟩)
  refine ⟨hsA, ?_⟩
  have hcs := hc s hs
  dsimp only [substAssign] at hcs
  simpa only [hsA, ↓reduceDIte] using hcs

/-- The set of `A`-assignments driving every branch `P_list i` from `start` to `v i`. -/
noncomputable def bucketSet {n k : Nat} (P_list : Fin k → SyntacticROBP n)
    (v : Fin k → Nat) (A : Finset (Fin n)) : Finset (A → Bool) :=
  Finset.univ.filter fun a =>
    ∀ i : Fin k, ∃ p, (P_list i).toDetBP.Walk (P_list i).toDetBP.start (v i) p ∧ ConsistentOnA p a

private theorem covering_branch_indep {n k d : Nat} {P_list : Fin k → SyntacticROBP n}
    {v : Fin k → Nat} (hv : ∀ i, v i < (P_list i).toDetBP.nodes.length)
    {X : Fin k → Finset (Fin n)}
    (hX : ∀ i p, (P_list i).toDetBP.Walk (P_list i).toDetBP.start (v i) p → DetBP.walkVars p = X i)
    {φ : Projection (Finset.univ.biUnion X) d} (hcov : φ.IsCovering X)
    (hT : ∀ y : Fin d → Bool, φ.eval y ∈ bucketSet P_list v (Finset.univ.biUnion X))
    (b : {i : Fin n // i ∉ Finset.univ.biUnion X} → Bool) (i : Fin k) :
    ∃ j₀ : Fin d, ∀ y : Fin d → Bool,
      (P_list i).eval (substAssign (φ.eval (Function.update y j₀ (!(y j₀)))) b) =
        (P_list i).eval (substAssign (φ.eval y) b) := by
  let A := Finset.univ.biUnion X
  obtain ⟨j₀, hj₀⟩ := hcov i
  refine ⟨j₀, fun y => ?_⟩
  let y' := Function.update y j₀ (!(y j₀))
  let x := substAssign (φ.eval y) b
  let x' := substAssign (φ.eval y') b
  have hy_mem := (Finset.mem_filter.mp (hT y)).2 i
  have hy'_mem := (Finset.mem_filter.mp (hT y')).2 i
  rcases hy_mem with ⟨p, hwp, hcp⟩
  rcases hy'_mem with ⟨p', hwp', hcp'⟩
  have hag_out : ∀ u : Fin n, u ∉ X i → x u = x' u := by
    intro u hu
    dsimp only [x, x', substAssign]
    split_ifs with huA
    · dsimp only [Projection.eval]
      cases hcd : φ.coord ⟨u, huA⟩ with
      | const c => rfl
      | pos j =>
          have hne : j ≠ j₀ := by
            intro heq
            subst heq
            exact hu (hj₀ ⟨u, huA⟩ (Or.inl hcd))
          simp [ProjCoord.eval, y', hne]
      | neg j =>
          have hne : j ≠ j₀ := by
            intro heq
            subst heq
            exact hu (hj₀ ⟨u, huA⟩ (Or.inr hcd))
          simp [ProjCoord.eval, y', hne]
    · rfl
  let q := (P_list i).toDetBP.compWalk x (v i) (hv i)
  have hq := (P_list i).toDetBP.compWalk_spec x (v i) (hv i)
  have hro_pq := (P_list i).readOnce _ (p ++ q) (hwp.append hq.1)
  rw [DetBP.walk_readOnce_append_iff, hX i p hwp] at hro_pq
  have hcq' : DetBP.WalkConsistent x' q := by
    refine DetBP.walk_agree_prefix hq.1 hq.2.1 fun u hu => ?_
    exact hag_out u (Finset.disjoint_right.mp hro_pq.2.2 hu)
  have hev_x : (P_list i).eval x = (P_list i).toDetBP.evalFrom x (v i) (hv i) := by
    unfold SyntacticROBP.eval DetBP.eval
    exact DetBP.evalFrom_eq_of_walk hwp (walkConsistent_substAssign hcp b)
  have hev_x' : (P_list i).eval x' = (P_list i).toDetBP.evalFrom x' (v i) (hv i) := by
    unfold SyntacticROBP.eval DetBP.eval
    exact DetBP.evalFrom_eq_of_walk hwp' (walkConsistent_substAssign hcp' b)
  have hv_x : (P_list i).toDetBP.evalFrom x (v i) (hv i) =
      (P_list i).toDetBP.evalFrom x ((P_list i).toDetBP.compSink x (v i) (hv i)) hq.1.dst_lt :=
    DetBP.evalFrom_eq_of_walk hq.1 hq.2.1
  have hv_x' : (P_list i).toDetBP.evalFrom x' (v i) (hv i) =
      (P_list i).toDetBP.evalFrom x' ((P_list i).toDetBP.compSink x (v i) (hv i)) hq.1.dst_lt :=
    DetBP.evalFrom_eq_of_walk hq.1 hcq'
  rcases hq.2.2.2 with ⟨bout, hs_eq, _⟩
  have hs_x : (P_list i).toDetBP.evalFrom x ((P_list i).toDetBP.compSink x (v i) (hv i)) hq.1.dst_lt = bout :=
    (P_list i).toDetBP.evalFrom_sink? x hq.1.dst_lt hs_eq
  have hs_x' : (P_list i).toDetBP.evalFrom x' ((P_list i).toDetBP.compSink x (v i) (hv i)) hq.1.dst_lt = bout :=
    (P_list i).toDetBP.evalFrom_sink? x' hq.1.dst_lt hs_eq
  rw [hev_x', hv_x', hs_x', ← hs_x, ← hv_x, ← hev_x]

private noncomputable def mobiusPoly {d : Nat} (g : (Fin d → Bool) → Bool) : MultilinearF2Poly d :=
  fun S => ∑ y : Fin d → Bool,
    if ∀ j : Fin d, y j = true → j ∈ S then (if g y then (1 : ZMod 2) else 0) else 0

private theorem mobiusPoly_eval {d : Nat} (g : (Fin d → Bool) → Bool) (z : Fin d → Bool) :
    (mobiusPoly g).eval z = if g z then (1 : ZMod 2) else 0 := by
  let zBit : (Fin d → Bool) → Fin d → ZMod 2 := fun w j => if w j then 1 else 0
  let gVal : (Fin d → Bool) → ZMod 2 := fun w => if g w then 1 else 0
  have hsum : (mobiusPoly g).eval z =
      ∑ y : Fin d → Bool, gVal y *
        ∑ S : Finset (Fin d),
          if ∀ j : Fin d, y j = true → j ∈ S then ∏ j ∈ S, zBit z j else 0 := by
    unfold MultilinearF2Poly.eval mobiusPoly
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hyS : ∀ j : Fin d, y j = true → j ∈ S
    · dsimp only [gVal, zBit]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyS), ite_eq_left_of_eq_true _ _ (eq_true hyS)]
    · dsimp only [gVal, zBit]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyS), ite_eq_right_of_eq_false _ _ (eq_false hyS),
        zero_mul, mul_zero]
  have hinner : ∀ y : Fin d → Bool,
      (∑ S : Finset (Fin d), if ∀ j : Fin d, y j = true → j ∈ S then ∏ j ∈ S, zBit z j else 0) =
        if y = z then 1 else 0 := by
    intro y
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte]
      let Pz : Finset (Fin d) := Finset.univ.filter fun j => y j = true
      rw [Finset.sum_eq_single Pz]
      · have hP : ∀ j : Fin d, y j = true → j ∈ Pz := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
        refine Finset.prod_eq_one fun j hj => ?_
        have hyj : y j = true := (Finset.mem_filter.mp hj).2
        simp [zBit, hyj]
      · intro S _ hSne
        by_cases hPS : ∀ j : Fin d, y j = true → j ∈ S
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hPS)]
          have hex : ∃ j₀ ∈ S, j₀ ∉ Pz := by
            by_contra hnone
            push Not at hnone
            apply hSne
            ext j
            exact ⟨fun hj => hnone j hj, fun hj => hPS j (Finset.mem_filter.mp hj).2⟩
          rcases hex with ⟨j₀, hj₀S, hj₀P⟩
          have hyf : y j₀ = false := by
            have hnt : ¬ (y j₀ = true) := fun ht => hj₀P (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ht⟩)
            exact Bool.eq_false_iff.mpr hnt
          exact Finset.prod_eq_zero hj₀S (by simp [zBit, hyf])
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hPS)]
      · intro hnu; exact False.elim (hnu (Finset.mem_univ Pz))
    · simp only [hyz, ↓reduceIte]
      have hne : ∃ j₀ : Fin d, y j₀ ≠ z j₀ := by
        by_contra hnone
        push Not at hnone
        exact hyz (funext hnone)
      rcases hne with ⟨j₀, hj₀⟩
      by_cases hyj : y j₀ = true
      · have hzj : z j₀ = false := by
          cases hz : z j₀ <;> simp_all
        refine Finset.sum_eq_zero fun S _ => ?_
        by_cases hPS : ∀ j : Fin d, y j = true → j ∈ S
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hPS)]
          exact Finset.prod_eq_zero (hPS j₀ hyj) (by simp [zBit, hzj])
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hPS)]
      · have hyf : y j₀ = false := Bool.eq_false_iff.mpr hyj
        have hzt : z j₀ = true := by
          cases hz : z j₀ <;> simp_all
        let f : Finset (Fin d) → ZMod 2 := fun S =>
          if ∀ j : Fin d, y j = true → j ∈ S then ∏ j ∈ S, zBit z j else 0
        have hpart : (∑ S : Finset (Fin d), f S) =
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j₀ ∉ S), f S) +
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j₀ ∈ S), f S) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) => j₀ ∉ S)]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext S; simp
        have hmatch : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j₀ ∈ S), f S) =
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j₀ ∉ S), f S) := by
          refine Finset.sum_bij (fun S _ => S.erase j₀) ?_ ?_ ?_ ?_
          · intro S _; simp
          · intro S₁ hS₁ S₂ hS₂ heq
            have hm1 : j₀ ∈ S₁ := (Finset.mem_filter.mp hS₁).2
            have hm2 : j₀ ∈ S₂ := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq]
          · intro S hS
            have hnm : j₀ ∉ S := (Finset.mem_filter.mp hS).2
            refine ⟨insert j₀ S, by simp, Finset.erase_insert hnm⟩
          · intro S hS
            have hm : j₀ ∈ S := (Finset.mem_filter.mp hS).2
            dsimp only [f]
            have hiff : (∀ j : Fin d, y j = true → j ∈ S) ↔ (∀ j : Fin d, y j = true → j ∈ S.erase j₀) := by
              constructor
              · intro h j hj
                refine Finset.mem_erase.mpr ⟨fun he => ?_, h j hj⟩
                rw [he, hyf] at hj
                cases hj
              · intro h j hj
                exact Finset.mem_of_mem_erase (h j hj)
            by_cases hcond : ∀ j : Fin d, y j = true → j ∈ S.erase j₀
            · have hcond' : ∀ j : Fin d, y j = true → j ∈ S := hiff.mpr hcond
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true hcond')]
              rw [← Finset.insert_erase hm, Finset.prod_insert (Finset.notMem_erase j₀ S)]
              simp [zBit, hzt]
            · have hcond' : ¬ (∀ j : Fin d, y j = true → j ∈ S) := fun h => hcond (hiff.mp h)
              rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
                ite_eq_right_of_eq_false _ _ (eq_false hcond')]
        rw [hpart, hmatch]
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        calc (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j₀ ∉ S), f S) +
              (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j₀ ∉ S), f S)
            = (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j₀ ∉ S), f S) * (1 + 1) := by ring
          _ = 0 := by rw [h2, mul_zero]
  rw [hsum]
  simp_rw [hinner]
  rw [Finset.sum_eq_single z]
  · simp [gVal]
  · intro y _ hyz; simp [hyz]
  · intro hnz; exact False.elim (hnz (Finset.mem_univ z))

private theorem mobiusPoly_coeff_zero_of_indep {d : Nat} {g : (Fin d → Bool) → Bool}
    (j₀ : Fin d) (hindep : ∀ y : Fin d → Bool, g (Function.update y j₀ (!(y j₀))) = g y)
    {S : Finset (Fin d)} (hj₀ : j₀ ∈ S) : mobiusPoly g S = 0 := by
  let f : (Fin d → Bool) → ZMod 2 := fun y =>
    if ∀ j : Fin d, y j = true → j ∈ S then (if g y then (1 : ZMod 2) else 0) else 0
  have hpart : (∑ y : Fin d → Bool, f y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = true), f y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin d → Bool => y j₀ = false)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp [Bool.not_eq_false]
  have hflip_inv : ∀ y : Fin d → Bool,
      Function.update (Function.update y j₀ (!(y j₀))) j₀ (!(Function.update y j₀ (!(y j₀)) j₀)) = y := by
    intro y; funext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [Function.update, hj]
  have hmatch : (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = true), f y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) := by
    refine Finset.sum_bij (fun y _ => Function.update y j₀ (!(y j₀))) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [hy]
    · intro y₁ _ y₂ _ heq
      rw [← hflip_inv y₁, ← hflip_inv y₂, heq]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨Function.update y j₀ (!(y j₀)), by simp [hy], hflip_inv y⟩
    · intro y _
      dsimp only [f]
      have hiff : (∀ j : Fin d, Function.update y j₀ (!(y j₀)) j = true → j ∈ S) ↔
          (∀ j : Fin d, y j = true → j ∈ S) := by
        constructor
        · intro h j hj
          by_cases heq : j = j₀
          · exact heq ▸ hj₀
          · exact h j (by simp [Function.update, heq, hj])
        · intro h j hj
          by_cases heq : j = j₀
          · exact heq ▸ hj₀
          · exact h j (by simpa [Function.update, heq] using hj)
      rw [hindep y]
      by_cases hc : ∀ j : Fin d, y j = true → j ∈ S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hc))]
      · have hc' : ¬ (∀ j : Fin d, Function.update y j₀ (!(y j₀)) j = true → j ∈ S) :=
          fun h => hc (hiff.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
          ite_eq_right_of_eq_false _ _ (eq_false hc')]
  change (∑ y : Fin d → Bool, f y) = 0
  rw [hpart, hmatch]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  calc (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) +
        (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y)
      = (∑ y ∈ Finset.univ.filter (fun y : Fin d → Bool => y j₀ = false), f y) * (1 + 1) := by ring
    _ = 0 := by rw [h2, mul_zero]

/-- **Lemma 6 (`ss01_lem6_xor_k_deg_lt`):**
If `φ` is a covering projection of degree `1 ≤ d` whose image lies in `bucketSet P.branches v A`,
then for every complementary assignment `b`, `y ↦ P.eval (substAssign (φ.eval y) b)` is
represented by an `𝔽_2`-polynomial of degree `≤ d - 1` and fails `IsFullDegreeBoolFn`. -/
theorem ss01_lem6_xor_k_deg_lt {n k d : Nat} (hd : 1 ≤ d) (P : XorKBP n k)
    {v : Fin k → Nat} (hv : ∀ i, v i < (P.branches i).toDetBP.nodes.length)
    {X : Fin k → Finset (Fin n)}
    (hX : ∀ i p, (P.branches i).toDetBP.Walk (P.branches i).toDetBP.start (v i) p →
      DetBP.walkVars p = X i)
    {φ : Projection (Finset.univ.biUnion X) d} (hcov : φ.IsCovering X)
    (hT : ∀ y : Fin d → Bool, φ.eval y ∈ bucketSet P.branches v (Finset.univ.biUnion X))
    (b : {i : Fin n // i ∉ Finset.univ.biUnion X} → Bool) :
    (∃ poly : MultilinearF2Poly d, poly.HasDegreeAtMost (d - 1) ∧
      ∀ y : Fin d → Bool, (if P.eval (substAssign (φ.eval y) b) then (1 : ZMod 2) else 0) = poly.eval y) ∧
    ¬ IsFullDegreeBoolFn (fun y => P.eval (substAssign (φ.eval y) b)) := by
  let g : Fin k → (Fin d → Bool) → Bool := fun i y => (P.branches i).eval (substAssign (φ.eval y) b)
  let poly : MultilinearF2Poly d := fun S => ∑ i : Fin k, mobiusPoly (g i) S
  have hdeg : poly.HasDegreeAtMost (d - 1) := by
    intro S hS
    have hSu : S = Finset.univ := by
      have hcard : S.card = d := by
        have hle := Finset.card_le_univ S
        simp only [Fintype.card_fin] at hle
        omega
      exact Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hcard)
    subst hSu
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨j₀, hj₀⟩ := covering_branch_indep hv hX hcov hT b i
    exact mobiusPoly_coeff_zero_of_indep j₀ hj₀ (Finset.mem_univ j₀)
  have hrep : ∀ y : Fin d → Bool,
      (if P.eval (substAssign (φ.eval y) b) then (1 : ZMod 2) else 0) = poly.eval y := by
    intro y
    have hxor : (if P.eval (substAssign (φ.eval y) b) then (1 : ZMod 2) else 0) =
        ∑ i : Fin k, (if g i y then (1 : ZMod 2) else 0) := by
      unfold XorKBP.eval
      dsimp only [g]
      generalize (∑ i : Fin k, if (P.branches i).eval (substAssign (φ.eval y) b) then (1 : ZMod 2) else 0) = s
      have hs : s = 0 ∨ s = 1 := by
        fin_cases s
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hs with rfl | rfl <;> decide
    have hpe : poly.eval y = ∑ i : Fin k, (mobiusPoly (g i)).eval y := by
      unfold MultilinearF2Poly.eval
      dsimp only [poly]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hxor, hpe]
    exact Finset.sum_congr rfl fun i _ => (mobiusPoly_eval (g i) y).symm
  exact ⟨⟨poly, hdeg, hrep⟩, not_isFullDegreeBoolFn_of_deg_lt hd poly hdeg hrep⟩

/-- **Lemma 10 (`ss01_lem10_or_k_not_full_sensitive`):**
If `φ` is a covering projection whose image lies in `bucketSet P.branches v A`, then for every
complementary assignment `b`, `y ↦ P.eval (substAssign (φ.eval y) b)` fails `IsFullSensitiveBoolFn`. -/
theorem ss01_lem10_or_k_not_full_sensitive {n k d : Nat} (P : OrKBP n k)
    {v : Fin k → Nat} (hv : ∀ i, v i < (P.branches i).toDetBP.nodes.length)
    {X : Fin k → Finset (Fin n)}
    (hX : ∀ i p, (P.branches i).toDetBP.Walk (P.branches i).toDetBP.start (v i) p →
      DetBP.walkVars p = X i)
    {φ : Projection (Finset.univ.biUnion X) d} (hcov : φ.IsCovering X)
    (hT : ∀ y : Fin d → Bool, φ.eval y ∈ bucketSet P.branches v (Finset.univ.biUnion X))
    (b : {i : Fin n // i ∉ Finset.univ.biUnion X} → Bool) :
    ¬ IsFullSensitiveBoolFn (fun y => P.eval (substAssign (φ.eval y) b)) := by
  rw [isFullSensitiveBoolFn_iff_flip]
  rintro ⟨c, hc, hflip⟩
  unfold OrKBP.eval at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨i, hi⟩
  obtain ⟨j₀, hj₀⟩ := covering_branch_indep hv hX hcov hT b i
  have htrue : (P.branches i).eval (substAssign (φ.eval (Function.update c j₀ (!(c j₀)))) b) = true := by
    rw [hj₀ c]; exact hi
  have hpor : P.eval (substAssign (φ.eval (Function.update c j₀ (!(c j₀)))) b) = true := by
    unfold OrKBP.eval
    simp only [decide_eq_true_eq]
    exact ⟨i, htrue⟩
  have hf := hflip j₀
  rw [hpor] at hf
  cases hf

/-- **Measure-Normalized Bucket Lower Bound (`ss01_reach_measure_lb`, `[SS-E1]`):**
For any family `P_orig : Fin k → SyntacticROBP n` and level `t = m / k ≤ n`, constructs complete
equivalents `P'` with `(P' i).size ≤ (2 * n + 1) * (P_orig i).size` and level-`t` node sets `V i`
whose tuple reach-probabilities satisfy `∑ v, |T_v| / 2^{|A_v|} = 1` (`[SS-E1]`), implying
`2 ^ (t / 4 ^ k) < 2 * ((2 * n + 1) * ∑ i, (P_orig i).size) ^ k` whenever every bucket `T_v` is small. -/
theorem ss01_reach_measure_lb {n k m : Nat} (_hk : 1 ≤ k) (hm : m ≤ k * n)
    (P_orig : Fin k → SyntacticROBP n)
    (hbucket_bound : ∀ (P' : Fin k → SyntacticROBP n),
      (∀ i, (P' i).size ≤ (2 * n + 1) * (P_orig i).size) →
      (∀ i, (P' i).toDetBP.IsComplete) →
      (∀ i, ∀ x, (P' i).eval x = (P_orig i).eval x) →
      (∀ i v p q, (P' i).toDetBP.Walk (P' i).toDetBP.start v p →
        (P' i).toDetBP.Walk (P' i).toDetBP.start v q →
        DetBP.walkVars p = DetBP.walkVars q ∧ p.length = q.length) →
      ∀ (v : Fin k → Nat) (X : Fin k → Finset (Fin n)),
        (∀ i, v i < (P' i).toDetBP.nodes.length) →
        (∀ i, (X i).card = m / k) →
        (∀ i p, (P' i).toDetBP.Walk (P' i).toDetBP.start (v i) p → DetBP.walkVars p = X i) →
        (bucketSet P' v (Finset.univ.biUnion X)).card * 2 ^ ((m / k) / 4 ^ k) <
          2 ^ ((Finset.univ.biUnion X).card + 1)) :
    ∃ (P' : Fin k → SyntacticROBP n) (V : ∀ i : Fin k, Finset (Fin (P' i).size))
      (X_of : (∀ i : Fin k, V i) → Fin k → Finset (Fin n)),
      (∀ i, (V i).card ≤ (2 * n + 1) * (P_orig i).size) ∧
      (∑ v : (∀ i : Fin k, V i),
        ((bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card : ℚ) /
          (2 : ℚ) ^ (Finset.univ.biUnion (X_of v)).card = 1) ∧
      2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * n + 1) * ∑ i : Fin k, (P_orig i).size) ^ k := by
  let t := m / k
  have ht_le_n : t ≤ n := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hm)
  let compFn (i : Fin k) := completeROBP_exists (P_orig i)
  let P' : Fin k → SyntacticROBP n := fun i => Classical.choose (compFn i)
  have hP'_spec : ∀ i, (P' i).size ≤ (2 * n + 1) * (P_orig i).size ∧
      (P' i).toDetBP.IsComplete ∧ (∀ x, (P' i).eval x = (P_orig i).eval x) ∧
      (∀ v p q, (P' i).toDetBP.Walk (P' i).toDetBP.start v p →
        (P' i).toDetBP.Walk (P' i).toDetBP.start v q →
        DetBP.walkVars p = DetBP.walkVars q ∧ p.length = q.length) :=
    fun i => Classical.choose_spec (compFn i)
  let V : ∀ i : Fin k, Finset (Fin (P' i).size) := fun i =>
    Finset.univ.filter fun u => ∃ p, (P' i).toDetBP.Walk (P' i).toDetBP.start u.1 p ∧ p.length = t
  have hV_le : ∀ i, (V i).card ≤ (2 * n + 1) * (P_orig i).size := fun i =>
    le_trans (by simpa [Fintype.card_fin] using Finset.card_le_univ (V i)) (hP'_spec i).1
  let walkWit (i : Fin k) (u : V i) :
      {p : List (Nat × Fin n × Bool) // (P' i).toDetBP.Walk (P' i).toDetBP.start u.1.1 p ∧ p.length = t} :=
    let h := (Finset.mem_filter.mp u.2).2
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let X_of (v : ∀ i : Fin k, V i) (i : Fin k) : Finset (Fin n) :=
    DetBP.walkVars (walkWit i (v i)).1
  have hX_vars : ∀ v i p,
      (P' i).toDetBP.Walk (P' i).toDetBP.start (v i).1.1 p → DetBP.walkVars p = X_of v i := by
    intro v i p hp
    exact ((hP'_spec i).2.2.2 (v i).1.1 p (walkWit i (v i)).1 hp (walkWit i (v i)).2.1).1
  have hX_card : ∀ v i, (X_of v i).card = t := by
    intro v i
    have hnd := (P' i).readOnce (v i).1.1 (walkWit i (v i)).1 (walkWit i (v i)).2.1
    unfold X_of DetBP.walkVars
    rw [List.toFinset_card_of_nodup hnd, List.length_map, (walkWit i (v i)).2.2]
  have hX_len : ∀ (v : ∀ i : Fin k, V i) (i : Fin k) (p : List (Nat × Fin n × Bool)),
      (P' i).toDetBP.Walk (P' i).toDetBP.start (v i).1.1 p → p.length = t := by
    intro v i p hp
    have hlen := ((hP'_spec i).2.2.2 (v i).1.1 p (walkWit i (v i)).1 hp (walkWit i (v i)).2.1).2
    rw [hlen, (walkWit i (v i)).2.2]
  let reachNode (i : Fin k) (x : Fin n → Bool) : V i :=
    let full := (P' i).toDetBP.compWalk x (P' i).toDetBP.start (P' i).toDetBP.start_lt
    let hsp := (P' i).toDetBP.compWalk_spec x (P' i).toDetBP.start (P' i).toDetBP.start_lt
    let hlen : full.length = n := (hP'_spec i).2.1 _ full hsp.1 hsp.2.2.1
    let hex := hsp.1.split_at (by omega : t ≤ full.length)
    let u := Classical.choose hex
    let hu := Classical.choose_spec hex
    ⟨⟨u, hu.1.dst_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨full.take t, hu.1, by simp [List.length_take, hlen, ht_le_n]⟩⟩⟩
  have hreach_spec : ∀ i x, ∃ q,
      (P' i).toDetBP.Walk (P' i).toDetBP.start (reachNode i x).1.1 q ∧
      DetBP.WalkConsistent x q ∧ q.length = t := by
    intro i x
    let full := (P' i).toDetBP.compWalk x (P' i).toDetBP.start (P' i).toDetBP.start_lt
    let hsp := (P' i).toDetBP.compWalk_spec x (P' i).toDetBP.start (P' i).toDetBP.start_lt
    let hlen : full.length = n := (hP'_spec i).2.1 _ full hsp.1 hsp.2.2.1
    let hex := hsp.1.split_at (by omega : t ≤ full.length)
    let hu := Classical.choose_spec hex
    refine ⟨full.take t, hu.1, fun s hs => hsp.2.1 s (List.mem_of_mem_take hs), ?_⟩
    simp [List.length_take, hlen, ht_le_n]
  let reachTuple (x : Fin n → Bool) : ∀ i : Fin k, V i := fun i => reachNode i x
  let fiberEquiv (v : ∀ i : Fin k, V i) :
      {x : Fin n → Bool // reachTuple x = v} ≃
        (bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v)) ×
          ({j : Fin n // j ∉ Finset.univ.biUnion (X_of v)} → Bool)) :=
    let A := Finset.univ.biUnion (X_of v)
    { toFun := fun ⟨x, hx⟩ =>
        (⟨fun a => x a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          obtain ⟨q, hq_w, hq_c, _⟩ := hreach_spec i x
          have hvi : reachNode i x = v i := congrFun hx i
          rw [hvi] at hq_w
          refine ⟨q, hq_w, fun s hs => ?_⟩
          have hsA : s.2.1 ∈ A := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
            rw [← hX_vars v i q hq_w]
            exact DetBP.mem_walkVars_iff.mpr ⟨s, hs, rfl⟩⟩
          exact ⟨hsA, hq_c s hs⟩⟩⟩, fun b => x b.1)
      invFun := fun ⟨⟨a, ha⟩, b⟩ => ⟨substAssign a b, by
        funext i
        have ha_i := (Finset.mem_filter.mp ha).2 i
        rcases ha_i with ⟨p, hwp, hcp⟩
        obtain ⟨q, hwq, hcq, hq_len⟩ := hreach_spec i (substAssign a b)
        have hp_len : p.length = t := hX_len v i p hwp
        have hwc_p : DetBP.WalkConsistent (substAssign a b) p := walkConsistent_substAssign hcp b
        have hu := (P' i).toDetBP.walk_unique_of_consistent hwq hcq hwp hwc_p (hq_len.trans hp_len.symm)
        exact Subtype.ext (Fin.ext hu.2)⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun j => by
        dsimp only [substAssign]
        split_ifs <;> rfl)
      right_inv := fun ⟨⟨a, _⟩, b⟩ => Prod.ext (Subtype.ext (funext fun j => by
        dsimp only [substAssign]
        simp [j.2])) (funext fun j => by
        dsimp only [substAssign]
        simp [j.2]) }
  have hpart_int :
      ∑ v : (∀ i : Fin k, V i),
        (bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card *
          2 ^ (n - (Finset.univ.biUnion (X_of v)).card) = 2 ^ n := by
    have hcard_all : Fintype.card (Fin n → Bool) =
        ∑ v : (∀ i : Fin k, V i), Fintype.card {x : Fin n → Bool // reachTuple x = v} := by
      have he : (Fin n → Bool) ≃ Σ v : (∀ i : Fin k, V i), {x : Fin n → Bool // reachTuple x = v} :=
        { toFun := fun x => ⟨reachTuple x, ⟨x, rfl⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨v, ⟨x, hx⟩⟩ => by subst hx; rfl }
      rw [Fintype.card_congr he, Fintype.card_sigma]
    have hterm : ∀ v : (∀ i : Fin k, V i),
        Fintype.card {x : Fin n → Bool // reachTuple x = v} =
          (bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card *
            2 ^ (n - (Finset.univ.biUnion (X_of v)).card) := by
      intro v
      rw [Fintype.card_congr (fiberEquiv v), Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_fin]
    simp_rw [hterm] at hcard_all
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard_all.symm
  have hnorm_q : ∑ v : (∀ i : Fin k, V i),
      ((bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card : ℚ) /
        (2 : ℚ) ^ (Finset.univ.biUnion (X_of v)).card = 1 := by
    have hpow_n_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by decide)
    have hsum_q : (∑ v : (∀ i : Fin k, V i),
        ((bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card : ℚ) *
          (2 : ℚ) ^ (n - (Finset.univ.biUnion (X_of v)).card)) = (2 : ℚ) ^ n := by
      exact_mod_cast hpart_int
    have hterm_q : ∀ v : (∀ i : Fin k, V i),
        ((bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card : ℚ) /
            (2 : ℚ) ^ (Finset.univ.biUnion (X_of v)).card =
          ((bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card : ℚ) *
            (2 : ℚ) ^ (n - (Finset.univ.biUnion (X_of v)).card) / (2 : ℚ) ^ n := by
      intro v
      have hle_n : (Finset.univ.biUnion (X_of v)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion (X_of v))
      have hpowA_ne : (2 : ℚ) ^ (Finset.univ.biUnion (X_of v)).card ≠ 0 := pow_ne_zero _ (by decide)
      rw [eq_div_iff hpow_n_ne, div_mul_eq_mul_div, div_eq_iff hpowA_ne, mul_assoc, ← pow_add,
        Nat.sub_add_cancel hle_n]
    simp_rw [hterm_q, div_eq_mul_inv, ← Finset.sum_mul, hsum_q, mul_inv_cancel₀ hpow_n_ne]
  have hlt_each : ∀ v : (∀ i : Fin k, V i),
      (bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card * 2 ^ (t / 4 ^ k) <
        2 ^ ((Finset.univ.biUnion (X_of v)).card + 1) := by
    intro v
    exact hbucket_bound P' (fun i => (hP'_spec i).1) (fun i => (hP'_spec i).2.1)
      (fun i => (hP'_spec i).2.2.1) (fun i => (hP'_spec i).2.2.2)
      (fun i => (v i).1.1) (X_of v) (fun i => (v i).1.isLt) (hX_card v) (hX_vars v)
  have hlt_scaled : ∀ v : (∀ i : Fin k, V i),
      ((bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card *
          2 ^ (n - (Finset.univ.biUnion (X_of v)).card)) * 2 ^ (t / 4 ^ k) <
        2 ^ (n + 1) := by
    intro v
    have hle_n : (Finset.univ.biUnion (X_of v)).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion (X_of v))
    have h1 := Nat.mul_lt_mul_of_pos_right (hlt_each v)
      (Nat.pow_pos (by decide) : 0 < 2 ^ (n - (Finset.univ.biUnion (X_of v)).card))
    have hpow_eq : 2 ^ ((Finset.univ.biUnion (X_of v)).card + 1) *
        2 ^ (n - (Finset.univ.biUnion (X_of v)).card) = 2 ^ (n + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow_eq] at h1
    simpa [Nat.mul_assoc, Nat.mul_comm (2 ^ (t / 4 ^ k)) (2 ^ (n - (Finset.univ.biUnion (X_of v)).card))]
      using h1
  let x0 : Fin n → Bool := fun _ => false
  have hne_V : (Finset.univ : Finset (∀ i : Fin k, V i)).Nonempty :=
    ⟨reachTuple x0, Finset.mem_univ _⟩
  have hsum_lt : 2 ^ n * 2 ^ (t / 4 ^ k) <
      Fintype.card (∀ i : Fin k, V i) * 2 ^ (n + 1) := by
    calc 2 ^ n * 2 ^ (t / 4 ^ k)
        = (∑ v : (∀ i : Fin k, V i),
            (bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card *
              2 ^ (n - (Finset.univ.biUnion (X_of v)).card)) * 2 ^ (t / 4 ^ k) := by rw [hpart_int]
      _ = ∑ v : (∀ i : Fin k, V i),
            ((bucketSet P' (fun i => (v i).1.1) (Finset.univ.biUnion (X_of v))).card *
              2 ^ (n - (Finset.univ.biUnion (X_of v)).card)) * 2 ^ (t / 4 ^ k) := Finset.sum_mul _ _ _
      _ < ∑ _v : (∀ i : Fin k, V i), 2 ^ (n + 1) :=
          Finset.sum_lt_sum_of_nonempty hne_V fun v _ => hlt_scaled v
      _ = Fintype.card (∀ i : Fin k, V i) * 2 ^ (n + 1) := by simp [Finset.sum_const]
  have hcancel : 2 ^ (t / 4 ^ k) < 2 * Fintype.card (∀ i : Fin k, V i) := by
    have hmul : 2 ^ n * 2 ^ (t / 4 ^ k) < 2 ^ n * (2 * Fintype.card (∀ i : Fin k, V i)) := by
      calc 2 ^ n * 2 ^ (t / 4 ^ k)
          < Fintype.card (∀ i : Fin k, V i) * 2 ^ (n + 1) := hsum_lt
        _ = 2 ^ n * (2 * Fintype.card (∀ i : Fin k, V i)) := by rw [Nat.pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hprod_le : Fintype.card (∀ i : Fin k, V i) ≤
      ((2 * n + 1) * ∑ i : Fin k, (P_orig i).size) ^ k := by
    rw [Fintype.card_pi]
    calc ∏ i : Fin k, Fintype.card (V i)
        = ∏ i : Fin k, (V i).card := Finset.prod_congr rfl fun i _ => Fintype.card_coe (V i)
      _ ≤ ∏ _i : Fin k, ((2 * n + 1) * ∑ j : Fin k, (P_orig j).size) := by
          refine Finset.prod_le_prod fun i _ => ?_
          exact le_trans (hV_le i) (Nat.mul_le_mul_left _
            (Finset.single_le_sum (fun j _ => Nat.zero_le ((P_orig j).size)) (Finset.mem_univ i)))
      _ = ((2 * n + 1) * ∑ i : Fin k, (P_orig i).size) ^ k := by
          simp [Finset.prod_const]
  refine ⟨P', V, X_of, hV_le, hnorm_q, lt_of_lt_of_le hcancel (Nat.mul_le_mul_left 2 hprod_le)⟩

/-- **Theorem 3 (`ss01_thm3_xor_k_bp_lb`, `[SS-E1]`):**
If `f : (Fin n → Bool) → Bool` is `(m, k)`-full-degree (`1 ≤ k`, `m ≤ k * n`), then every
`(⊕, k)`-branching program `P : XorKBP n k` computing `f` satisfies
`2 ^ (⌊m / k⌋ / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k` (i.e., `size = 2^{Ω(m / (k^2 4^k)) - log n}`).
Also returns the normalized complete-ROBP reach-probability measure summing to `1`. -/
theorem ss01_thm3_xor_k_bp_lb {n k m : Nat} (hk : 1 ≤ k) (hm : m ≤ k * n)
    {f : (Fin n → Bool) → Bool} (hfull : IsFullDegreeFun m k f)
    (P : XorKBP n k) (hcomp : ∀ x : Fin n → Bool, P.eval x = f x) :
    2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k := by
  rcases ss01_reach_measure_lb hk hm P.branches fun P' _ _ hev _ v X hv hXc hXv => by
    by_contra hnot
    have hge : 2 ^ ((Finset.univ.biUnion X).card + 1) ≤
        (bucketSet P' v (Finset.univ.biUnion X)).card * 2 ^ ((m / k) / 4 ^ k) := by omega
    obtain ⟨d, hd1, hdk, φ, hcov, hmem⟩ :=
      ss01_lem5_covering_projection_of_large_bucket hk X (fun i => (hXc i).symm.le) _ hge
    have hA_card : (Finset.univ.biUnion X).card ≤ m := by
      calc (Finset.univ.biUnion X).card
          ≤ ∑ i : Fin k, (X i).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin k, (m / k) := Finset.sum_congr rfl fun i _ => hXc i
        _ = k * (m / k) := by simp [Finset.sum_const]
        _ ≤ m := Nat.mul_div_le m k
    obtain ⟨b, hb⟩ := hfull (Finset.univ.biUnion X) hA_card d hd1 hdk φ
    let P'_xor : XorKBP n k := ⟨P'⟩
    have hP'_eval : ∀ x, P'_xor.eval x = f x := by
      intro x
      rw [← hcomp x]
      unfold XorKBP.eval
      congr 1
      refine congrArg (· = (1 : ZMod 2)) ?_
      refine Finset.sum_congr rfl fun i _ => by rw [hev i x]
    have hnot_deg := (ss01_lem6_xor_k_deg_lt hd1 P'_xor hv hXv hcov hmem b).2
    have hfeq : (fun y => f (substAssign (φ.eval y) b)) =
        (fun y => P'_xor.eval (substAssign (φ.eval y) b)) := funext fun y => (hP'_eval _).symm
    rw [hfeq] at hb
    exact hnot_deg hb with ⟨_, _, _, _, _, hlb⟩
  have hsz_le : ∑ i : Fin k, (P.branches i).size ≤ P.size := by
    unfold XorKBP.size; omega
  have hpow_le : ((2 * n + 1) * ∑ i : Fin k, (P.branches i).size) ^ k ≤
      ((2 * n + 1) * P.size) ^ k :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsz_le) k
  exact lt_of_lt_of_le hlb (Nat.mul_le_mul_left 2 hpow_le)

/-- **Theorem 9 (`ss01_thm9_or_k_bp_lb`, `[SS-E1]`):**
If `f : (Fin n → Bool) → Bool` is `(m, k)`-full-sensitive (`1 ≤ k`, `m ≤ k * n`), then every
`(∨, k)`-branching program `P : OrKBP n k` computing `f` satisfies
`2 ^ (⌊m / k⌋ / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k`. -/
theorem ss01_thm9_or_k_bp_lb {n k m : Nat} (hk : 1 ≤ k) (hm : m ≤ k * n)
    {f : (Fin n → Bool) → Bool} (hfull : IsFullSensitiveFun m k f)
    (P : OrKBP n k) (hcomp : ∀ x : Fin n → Bool, P.eval x = f x) :
    2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k := by
  rcases ss01_reach_measure_lb hk hm P.branches fun P' _ _ hev _ v X hv hXc hXv => by
    by_contra hnot
    have hge : 2 ^ ((Finset.univ.biUnion X).card + 1) ≤
        (bucketSet P' v (Finset.univ.biUnion X)).card * 2 ^ ((m / k) / 4 ^ k) := by omega
    obtain ⟨d, hd1, hdk, φ, hcov, hmem⟩ :=
      ss01_lem5_covering_projection_of_large_bucket hk X (fun i => (hXc i).symm.le) _ hge
    have hA_card : (Finset.univ.biUnion X).card ≤ m := by
      calc (Finset.univ.biUnion X).card
          ≤ ∑ i : Fin k, (X i).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin k, (m / k) := Finset.sum_congr rfl fun i _ => hXc i
        _ = k * (m / k) := by simp [Finset.sum_const]
        _ ≤ m := Nat.mul_div_le m k
    obtain ⟨b, hb⟩ := hfull (Finset.univ.biUnion X) hA_card d hd1 hdk φ
    let P'_or : OrKBP n k := ⟨P'⟩
    have hP'_eval : ∀ x, P'_or.eval x = f x := by
      intro x
      rw [← hcomp x]
      unfold OrKBP.eval
      congr 1
      exact propext (exists_congr fun i => by rw [hev i x])
    have hnot_sens := ss01_lem10_or_k_not_full_sensitive P'_or hv hXv hcov hmem b
    have hfeq : (fun y => f (substAssign (φ.eval y) b)) =
        (fun y => P'_or.eval (substAssign (φ.eval y) b)) := funext fun y => (hP'_eval _).symm
    rw [hfeq] at hb
    exact hnot_sens hb with ⟨_, _, _, _, _, hlb⟩
  have hsz_le : ∑ i : Fin k, (P.branches i).size ≤ P.size := by
    unfold OrKBP.size; omega
  have hpow_le : ((2 * n + 1) * ∑ i : Fin k, (P.branches i).size) ^ k ≤
      ((2 * n + 1) * P.size) ^ k :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsz_le) k
  exact lt_of_lt_of_le hlb (Nat.mul_le_mul_left 2 hpow_le)

/-- **De Morgan Corollary of Theorem 9 (`ss01_thm9_and_k_bp_lb`):**
If `!f` is `(m, k)`-full-sensitive (`1 ≤ k`, `m ≤ k * n`), then every `(∧, k)`-branching program
`P : AndKBP n k` computing `f` satisfies `2 ^ (⌊m / k⌋ / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k`. -/
theorem ss01_thm9_and_k_bp_lb {n k m : Nat} (hk : 1 ≤ k) (hm : m ≤ k * n)
    {f : (Fin n → Bool) → Bool} (hfull : IsFullSensitiveFun m k (fun x => !f x))
    (P : AndKBP n k) (hcomp : ∀ x : Fin n → Bool, P.eval x = f x) :
    2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k := by
  have hdual := P.toOrDual_spec
  rw [← hdual.1]
  exact ss01_thm9_or_k_bp_lb hk hm hfull P.toOrDual fun x => by rw [hdual.2 x, hcomp x]

end LowerBoundTheorems

/-! ## Section 3: Explicit Multipointer Functions `fnk` / `gnk`, `Lemma 11`, & `Theorems 12 & 13` -/

section MultipointerLowerBounds

/-- Subblock size `s = ⌊n / (k (k + 1) log₂ n)⌋` for multipointer functions `fnk` and `gnk`. -/
def ptrBlockSize (n k : Nat) : Nat :=
  n / (k * (k + 1) * Nat.log 2 n)

/-- Raw bit index in `{0, ..., n - 1}` of the `r`-th variable of the `b`-th subblock of block
`B_{i, j}` (`i : Fin (k + 1)`, `j : Fin k`, `b : Fin ℓ`, `r : Fin s`). -/
def subblockIdx (k ℓ s : Nat) (i : Fin (k + 1)) (j : Fin k) (b : Fin ℓ) (r : Fin s) : Nat :=
  ((i.1 * k + j.1) * ℓ + b.1) * s + r.1

/-- Strict bound `subblockIdx k ℓ s i j b r < (k + 1) * k * ℓ * s`. -/
theorem subblockIdx_lt_prod {k ℓ s : Nat} (i : Fin (k + 1)) (j : Fin k) (b : Fin ℓ) (r : Fin s) :
    subblockIdx k ℓ s i j b r < (k + 1) * k * ℓ * s := by
  unfold subblockIdx
  have h1 : i.1 * k + j.1 < (k + 1) * k := by
    have hij : i.1 * k + j.1 < i.1 * k + k := Nat.add_lt_add_left j.isLt _
    have hik : i.1 * k + k = (i.1 + 1) * k := by ring
    have hle : (i.1 + 1) * k ≤ (k + 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  have h2 : (i.1 * k + j.1) * ℓ + b.1 < (k + 1) * k * ℓ := by
    have hlt : (i.1 * k + j.1) * ℓ + b.1 < (i.1 * k + j.1) * ℓ + ℓ := Nat.add_lt_add_left b.isLt _
    have hmul : (i.1 * k + j.1) * ℓ + ℓ = (i.1 * k + j.1 + 1) * ℓ := by ring
    have hle : (i.1 * k + j.1 + 1) * ℓ ≤ (k + 1) * k * ℓ := Nat.mul_le_mul_right ℓ h1
    omega
  have hlt : ((i.1 * k + j.1) * ℓ + b.1) * s + r.1 < ((i.1 * k + j.1) * ℓ + b.1) * s + s :=
    Nat.add_lt_add_left r.isLt _
  have hmul : ((i.1 * k + j.1) * ℓ + b.1) * s + s = ((i.1 * k + j.1) * ℓ + b.1 + 1) * s := by ring
  have hle : ((i.1 * k + j.1) * ℓ + b.1 + 1) * s ≤ (k + 1) * k * ℓ * s :=
    Nat.mul_le_mul_right s h2
  omega

/-- Variable index in `Fin n` of the `r`-th bit in subblock `(i, j, b)` of `fnk` / `gnk`. -/
def subblockFin (n k : Nat) (i : Fin (k + 1)) (j : Fin k) (b : Fin (Nat.log 2 n))
    (r : Fin (ptrBlockSize n k)) : Fin n :=
  ⟨subblockIdx k (Nat.log 2 n) (ptrBlockSize n k) i j b r, by
    have hlt := subblockIdx_lt_prod i j b r
    have hmul : (k + 1) * k * Nat.log 2 n * ptrBlockSize n k ≤ n := by
      unfold ptrBlockSize
      rw [show (k + 1) * k * Nat.log 2 n = k * (k + 1) * Nat.log 2 n by ring]
      exact Nat.mul_div_le n (k * (k + 1) * Nat.log 2 n)
    omega⟩

/-- Mixed-radix injectivity of `subblockIdx` in `(i, j, b, r)`. -/
theorem subblockIdx_inj {k ℓ s : Nat} {i₁ i₂ : Fin (k + 1)} {j₁ j₂ : Fin k}
    {b₁ b₂ : Fin ℓ} {r₁ r₂ : Fin s}
    (heq : subblockIdx k ℓ s i₁ j₁ b₁ r₁ = subblockIdx k ℓ s i₂ j₂ b₂ r₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  unfold subblockIdx at heq
  have hr1 : r₁.1 = (((i₁.1 * k + j₁.1) * ℓ + b₁.1) * s + r₁.1) % s := by
    rw [Nat.mul_comm _ s, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt]
  have hr2 : r₂.1 = (((i₂.1 * k + j₂.1) * ℓ + b₂.1) * s + r₂.1) % s := by
    rw [Nat.mul_comm _ s, Nat.mul_add_mod, Nat.mod_eq_of_lt r₂.isLt]
  have hr : r₁ = r₂ := Fin.ext (by rw [hr1, heq, ← hr2])
  subst hr
  have hs_pos : 0 < s := Nat.zero_lt_of_lt r₁.isLt
  have hq1 : ((i₁.1 * k + j₁.1) * ℓ + b₁.1) = ((i₂.1 * k + j₂.1) * ℓ + b₂.1) := by
    have hsub : ((i₁.1 * k + j₁.1) * ℓ + b₁.1) * s = ((i₂.1 * k + j₂.1) * ℓ + b₂.1) * s := by omega
    exact Nat.eq_of_mul_eq_mul_right hs_pos hsub
  have hb1 : b₁.1 = ((i₁.1 * k + j₁.1) * ℓ + b₁.1) % ℓ := by
    rw [Nat.mul_comm _ ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt b₁.isLt]
  have hb2 : b₂.1 = ((i₂.1 * k + j₂.1) * ℓ + b₂.1) % ℓ := by
    rw [Nat.mul_comm _ ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt b₂.isLt]
  have hb : b₁ = b₂ := Fin.ext (by rw [hb1, hq1, ← hb2])
  subst hb
  have hℓ_pos : 0 < ℓ := Nat.zero_lt_of_lt b₁.isLt
  have hq2 : i₁.1 * k + j₁.1 = i₂.1 * k + j₂.1 := by
    have hsub : (i₁.1 * k + j₁.1) * ℓ = (i₂.1 * k + j₂.1) * ℓ := by omega
    exact Nat.eq_of_mul_eq_mul_right hℓ_pos hsub
  have hj1 : j₁.1 = (i₁.1 * k + j₁.1) % k := by
    rw [Nat.mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt]
  have hj2 : j₂.1 = (i₂.1 * k + j₂.1) % k := by
    rw [Nat.mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt]
  have hj : j₁ = j₂ := Fin.ext (by rw [hj1, hq2, ← hj2])
  subst hj
  have hk_pos : 0 < k := Nat.zero_lt_of_lt j₁.isLt
  have hi : i₁ = i₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hk_pos (by omega))
  exact ⟨hi, rfl, rfl, rfl⟩

/-- Injectivity of `subblockFin`. -/
theorem subblockFin_inj {n k : Nat} {i₁ i₂ : Fin (k + 1)} {j₁ j₂ : Fin k}
    {b₁ b₂ : Fin (Nat.log 2 n)} {r₁ r₂ : Fin (ptrBlockSize n k)}
    (heq : subblockFin n k i₁ j₁ b₁ r₁ = subblockFin n k i₂ j₂ b₂ r₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ ∧ r₁ = r₂ :=
  subblockIdx_inj (congrArg Fin.val heq)

/-- Majority bit of the `b`-th subblock of block `B_{i, j}` (`true` iff `> s / 2` inputs are `true`). -/
def subblockMaj (n k : Nat) (x : Fin n → Bool) (i : Fin (k + 1)) (j : Fin k)
    (b : Fin (Nat.log 2 n)) : Bool :=
  decide (ptrBlockSize n k / 2 <
    (Finset.univ.filter fun r : Fin (ptrBlockSize n k) => x (subblockFin n k i j b r) = true).card)

/-- Raw natural-number pointer `p_{i, j}(x)` decoded from the `log₂ n` subblock majorities of `B_{i, j}`. -/
def pointerNat (n k : Nat) (x : Fin n → Bool) (i : Fin (k + 1)) (j : Fin k) : Nat :=
  ∑ b : Fin (Nat.log 2 n), if subblockMaj n k x i j b then 2 ^ b.1 else 0

private theorem sum_fin_succ {ℓ : Nat} (f : Fin (ℓ + 1) → Nat) :
    (∑ b : Fin (ℓ + 1), f b) = f 0 + ∑ b : Fin ℓ, f b.succ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)]
  congr 1
  refine Finset.sum_bij (fun x _ => ⟨x.1 - 1, by
    have hx := x.isLt
    have hne : x ≠ 0 := by intro h; subst h; exact (Finset.mem_erase.mp ‹_›).1 rfl
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
    omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
    have h2 : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
    have h1p : 0 < x₁.1 := Nat.pos_of_ne_zero fun hz => h1 (Fin.ext hz)
    have h2p : 0 < x₂.1 := Nat.pos_of_ne_zero fun hz => h2 (Fin.ext hz)
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro y _
    refine ⟨y.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero y, Finset.mem_univ _⟩, Fin.ext (by simp)⟩
  · intro x hx
    have h1 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have h1p : 0 < x.1 := Nat.pos_of_ne_zero fun hz => h1 (Fin.ext hz)
    exact congrArg f (Fin.ext (by simp; omega))

private theorem sum_pow2_lt (ℓ : Nat) : (∑ b : Fin ℓ, 2 ^ b.1) < 2 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [sum_fin_succ]
      simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ, Nat.pow_succ]
      have hmul : ∑ x : Fin ℓ, 2 ^ x.1 * 2 = (∑ x : Fin ℓ, 2 ^ x.1) * 2 :=
        (Finset.sum_mul Finset.univ (fun x : Fin ℓ => 2 ^ x.1) 2).symm
      rw [hmul]
      omega

/-- Every decoded pointer `pointerNat n k x i j` lies strictly below `2 ^ Nat.log 2 n ≤ n` (`0 < n`). -/
theorem pointerNat_lt (n k : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin (k + 1)) (j : Fin k) :
    pointerNat n k x i j < n := by
  have h1 : pointerNat n k x i j ≤ ∑ b : Fin (Nat.log 2 n), 2 ^ b.1 := by
    unfold pointerNat
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs <;> simp
  have h2 := sum_pow2_lt (Nat.log 2 n)
  have h3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

/-- Decoded pointer `p_{i, j}(x) : Fin n` from block `B_{i, j}`. -/
def pointer (n k : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin (k + 1)) (j : Fin k) : Fin n :=
  ⟨pointerNat n k x i j, pointerNat_lt n k hn x i j⟩

/-- Agreement predicate `∀ j, p_{0, j} = p_{1, j} = ... = p_{k, j}` across all `k + 1` sectors. -/
def allPointersAgree (n k : Nat) (x : Fin n → Bool) : Bool :=
  decide (∀ (i : Fin (k + 1)) (j : Fin k), pointerNat n k x i j = pointerNat n k x ⟨0, Nat.succ_pos k⟩ j)

/-- Explicit multipointer function `f_n^k` (`Section 3` of Savický–Sieling '01): `allPointersAgree`
and `⋀_{j=0}^{k-1} x_{p_{0, j}} = true`. -/
def fnk (n k : Nat) (x : Fin n → Bool) : Bool :=
  if hn : 0 < n then
    allPointersAgree n k x && decide (∀ j : Fin k, x (pointer n k hn x ⟨0, Nat.succ_pos k⟩ j) = true)
  else false

/-- Explicit multipointer function `g_n^k` (`Section 3` of Savický–Sieling '01): `allPointersAgree`
and `⨁_{j=0}^{k-1} x_{p_{0, j}} = 1`. -/
def gnk (n k : Nat) (x : Fin n → Bool) : Bool :=
  if hn : 0 < n then
    allPointersAgree n k x &&
      decide ((∑ j : Fin k, if x (pointer n k hn x ⟨0, Nat.succ_pos k⟩ j) = true then (1 : ZMod 2) else 0) = 1)
  else false

private theorem sum_testBit_eq (ℓ p : Nat) (hp : p < 2 ^ ℓ) :
    (∑ b : Fin ℓ, if Nat.testBit p b.1 then 2 ^ b.1 else 0) = p := by
  induction ℓ generalizing p with
  | zero =>
      rw [Fintype.sum_empty]
      simp only [Nat.pow_zero] at hp
      omega
  | succ ℓ ih =>
      rw [sum_fin_succ]
      simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ, Nat.pow_succ]
      have hdiv : p / 2 < 2 ^ ℓ := by rw [Nat.pow_succ] at hp; omega
      have hbit : ∀ x : Fin ℓ, Nat.testBit p (x.1 + 1) = Nat.testBit (p / 2) x.1 := fun x => by
        rw [Nat.testBit_add_one]
      have hmul : (∑ x : Fin ℓ, if Nat.testBit p (x.1 + 1) then 2 ^ x.1 * 2 else 0) =
          (∑ x : Fin ℓ, if Nat.testBit (p / 2) x.1 then 2 ^ x.1 else 0) * 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hbit x]
        split_ifs <;> ring
      rw [hmul, ih (p / 2) hdiv]
      change (if Nat.testBit p 0 then 1 else 0) + p / 2 * 2 = p
      rw [Nat.testBit_zero]
      have hmod : p % 2 = 0 ∨ p % 2 = 1 := by omega
      rcases hmod with hm | hm
      · simp [hm]; omega
      · simp [hm]; omega

/-- **Lemma 11 (`ss01_lem11_majority_force`):**
Let `n = 2 ^ ℓ` (`1 ≤ ℓ`), `1 ≤ k`, `s := ptrBlockSize n k ≥ 4`, and `A ⊆ Fin n` with
`|A| ≤ s / 2 - 2`. For any constant `c : Bool`, `d ≤ k`, and target pointers `pbar : Fin d → Fin n`,
there exist a variable `q ∉ A` and complementary assignment `b` on `X \ A` fixing `x_q = c` and
forcing every sector's pointers `p_{i, j}` independently of `A` to `pbar j` (`j < d`) and `q` (`j ≥ d`). -/
theorem ss01_lem11_majority_force {ℓ k d : Nat} (_hℓ : 1 ≤ ℓ) (_hk : 1 ≤ k) (_hdk : d ≤ k)
    (hs4 : 4 ≤ ptrBlockSize (2 ^ ℓ) k)
    (A : Finset (Fin (2 ^ ℓ))) (hA : A.card ≤ ptrBlockSize (2 ^ ℓ) k / 2 - 2)
    (c : Bool) (pbar : Fin d → Fin (2 ^ ℓ)) :
    ∃ (q : Fin (2 ^ ℓ)) (hq : q ∉ A) (b : {v : Fin (2 ^ ℓ) // v ∉ A} → Bool),
      b ⟨q, hq⟩ = c ∧
      ∀ (a : A → Bool) (i : Fin (k + 1)) (j : Fin k),
        let x := substAssign a b
        let hn : 0 < 2 ^ ℓ := Nat.pow_pos (by decide)
        pointer (2 ^ ℓ) k hn x i j = if hjd : j.1 < d then pbar ⟨j.1, hjd⟩ else q := by
  classical
  let n := 2 ^ ℓ
  let s := ptrBlockSize n k
  change 4 ≤ s at hs4
  change A.card ≤ s / 2 - 2 at hA
  have hn_pos : 0 < n := Nat.pow_pos (by decide)
  have hlog : Nat.log 2 n = ℓ := Nat.log_pow (by decide : 1 < 2) ℓ
  have hA_lt_n : A.card < n := by
    have hs_le_n : s ≤ n := by
      unfold s ptrBlockSize
      exact Nat.div_le_self n _
    omega
  have hex_q : ∃ q : Fin n, q ∉ A := by
    by_contra hnone
    push Not at hnone
    have huniv : A = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
    have hc : A.card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  rcases hex_q with ⟨q, hq⟩
  let target (j : Fin k) : Fin n := if hjd : j.1 < d then pbar ⟨j.1, hjd⟩ else q
  let b : {v : Fin n // v ∉ A} → Bool := fun v =>
    if v.1 = q then c
    else if h : ∃ (i : Fin (k + 1)) (j : Fin k) (bb : Fin (Nat.log 2 n)) (r : Fin s),
        subblockFin n k i j bb r = v.1 then
      let j := Classical.choose (Classical.choose_spec h)
      let bb := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      Nat.testBit (target j).1 bb.1
    else false
  refine ⟨q, hq, b, by simp [b], fun a i j => ?_⟩
  let x := substAssign a b
  have hbit_eq : ∀ (bb : Fin (Nat.log 2 n)),
      subblockMaj n k x i j bb = Nat.testBit (target j).1 bb.1 := by
    intro bb
    let badR : Finset (Fin s) := Finset.univ.filter fun r : Fin s =>
      subblockFin n k i j bb r ∈ A ∨ subblockFin n k i j bb r = q
    have hbad_le : badR.card ≤ A.card + 1 := by
      have hinj : Function.Injective (subblockFin n k i j bb) := fun r₁ r₂ he =>
        (subblockFin_inj he).2.2.2
      have hcard_img : (badR.image (subblockFin n k i j bb)).card = badR.card :=
        Finset.card_image_of_injective badR hinj
      have hsub_img : badR.image (subblockFin n k i j bb) ⊆ insert q A := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
        rcases (Finset.mem_filter.mp hr).2 with hrA | hrq
        · exact Finset.mem_insert_of_mem hrA
        · exact Finset.mem_insert.mpr (Or.inl hrq)
      rw [← hcard_img]
      exact le_trans (Finset.card_le_card hsub_img) (Finset.card_insert_le q A)
    have hgood_val : ∀ r : Fin s, r ∉ badR →
        x (subblockFin n k i j bb r) = Nat.testBit (target j).1 bb.1 := by
      intro r hr
      simp only [badR, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hr
      have hrA : subblockFin n k i j bb r ∉ A := hr.1
      have hrq : subblockFin n k i j bb r ≠ q := hr.2
      have hx_eq : x (subblockFin n k i j bb r) = b ⟨subblockFin n k i j bb r, hrA⟩ := by
        dsimp only [x, substAssign]
        simp [hrA]
      rw [hx_eq]
      dsimp only [b]
      have hex : ∃ (i' : Fin (k + 1)) (j' : Fin k) (bb' : Fin (Nat.log 2 n)) (r' : Fin s),
          subblockFin n k i' j' bb' r' = subblockFin n k i j bb r := ⟨i, j, bb, r, rfl⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hrq), dite_eq_left_of_eq_true (eq_true hex)]
      have heq_wit :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
      have hinj := subblockFin_inj heq_wit
      exact congrArg₂ (fun j' bb' => Nat.testBit (target j').1 bb'.1) hinj.2.1 hinj.2.2.1
    have hbad_bnd : badR.card ≤ s / 2 - 1 := by omega
    unfold subblockMaj
    change decide (s / 2 < (Finset.univ.filter fun r : Fin s => x (subblockFin n k i j bb r) = true).card) =
      Nat.testBit (target j).1 bb.1
    cases htb : Nat.testBit (target j).1 bb.1
    · have hsub_filt : (Finset.univ.filter fun r : Fin s => x (subblockFin n k i j bb r) = true) ⊆ badR := by
        intro r hr
        by_contra hnb
        have hxr := hgood_val r hnb
        rw [htb] at hxr
        have hrt := (Finset.mem_filter.mp hr).2
        rw [hxr] at hrt
        cases hrt
      have hcard_le : (Finset.univ.filter fun r : Fin s => x (subblockFin n k i j bb r) = true).card ≤
          s / 2 := le_trans (Finset.card_le_card hsub_filt) (by omega)
      simp [hcard_le]
    · have hsub_good : Finset.univ \ badR ⊆
          Finset.univ.filter fun r : Fin s => x (subblockFin n k i j bb r) = true := by
        intro r hr
        have hnb : r ∉ badR := (Finset.mem_sdiff.mp hr).2
        have hxr := hgood_val r hnb
        rw [htb] at hxr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxr⟩
      have hgood_card : s / 2 < (Finset.univ \ badR).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hlt : s / 2 < (Finset.univ.filter fun r : Fin s => x (subblockFin n k i j bb r) = true).card :=
        lt_of_lt_of_le hgood_card (Finset.card_le_card hsub_good)
      simp [hlt]
  apply Fin.ext
  dsimp only [pointer, pointerNat]
  have hsum_eq : (∑ bb : Fin (Nat.log 2 n), if subblockMaj n k x i j bb then 2 ^ bb.1 else 0) =
      ∑ bb : Fin (Nat.log 2 n), if Nat.testBit (target j).1 bb.1 then 2 ^ bb.1 else 0 :=
    Finset.sum_congr rfl fun bb _ => by rw [hbit_eq bb]
  rw [hsum_eq, sum_testBit_eq (Nat.log 2 n) (target j).1 (by rw [hlog]; exact (target j).isLt)]

/-- Explicit `(s / 2 - 2, k)`-full-degree proof for `fnk (2 ^ ℓ) k` (`1 ≤ ℓ`, `1 ≤ k`). -/
theorem fnk_isFullDegree {ℓ k : Nat} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    IsFullDegreeFun (ptrBlockSize (2 ^ ℓ) k / 2 - 2) k (fnk (2 ^ ℓ) k) := by
  intro A hA d hd1 hdk φ
  let n := 2 ^ ℓ
  let s := ptrBlockSize n k
  have hn_pos : 0 < n := Nat.pow_pos (by decide)
  by_cases hs4 : 4 ≤ s
  · have huses : ∀ j : Fin d, ∃ a : A, φ.coord a = .pos j ∨ φ.coord a = .neg j := φ.uses_all
    let pbar : Fin d → Fin n := fun j => (Classical.choose (huses j)).1
    obtain ⟨q, hq, b, hbc, hptr⟩ :=
      ss01_lem11_majority_force hℓ hk hdk hs4 A hA true pbar
    refine ⟨b, ?_⟩
    let x : (Fin d → Bool) → Fin n → Bool := fun y => substAssign (φ.eval y) b
    have hagree : ∀ y, allPointersAgree n k (x y) = true := by
      intro y
      unfold allPointersAgree
      rw [decide_eq_true_iff]
      intro i j
      have h1 := congrArg Fin.val (hptr (φ.eval y) i j)
      have h2 := congrArg Fin.val (hptr (φ.eval y) ⟨0, Nat.succ_pos k⟩ j)
      exact h1.trans h2.symm
    have hfnk_eq : ∀ y : Fin d → Bool,
        fnk n k (x y) = decide (∀ j : Fin d, (φ.coord (Classical.choose (huses j))).eval y = true) := by
      intro y
      unfold fnk
      rw [dite_eq_left_of_eq_true (eq_true hn_pos), hagree y, Bool.true_and, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · intro hall j
        have hj := hall ⟨j.1, lt_of_lt_of_le j.isLt hdk⟩
        have hp := hptr (φ.eval y) ⟨0, Nat.succ_pos k⟩ ⟨j.1, lt_of_lt_of_le j.isLt hdk⟩
        dsimp only [x] at hp hj
        rw [hp] at hj
        simp only [j.isLt, ↓reduceDIte] at hj
        have hmem : pbar j ∈ A := (Classical.choose (huses j)).2
        dsimp only [substAssign, pbar] at hj
        rw [dite_eq_left_of_eq_true (eq_true hmem)] at hj
        exact hj
      · intro hall j
        have hp := hptr (φ.eval y) ⟨0, Nat.succ_pos k⟩ j
        dsimp only [x] at hp ⊢
        rw [hp]
        by_cases hjd : j.1 < d
        · simp only [hjd, ↓reduceDIte]
          have hmem : pbar ⟨j.1, hjd⟩ ∈ A := (Classical.choose (huses ⟨j.1, hjd⟩)).2
          dsimp only [substAssign, pbar]
          rw [dite_eq_left_of_eq_true (eq_true hmem)]
          exact hall ⟨j.1, hjd⟩
        · simp only [hjd, ↓reduceDIte]
          dsimp only [substAssign]
          rw [dite_eq_right_of_eq_false (eq_false hq)]
          exact hbc
    let y0 : Fin d → Bool := fun j =>
      match φ.coord (Classical.choose (huses j)) with
      | .const _ => true
      | .pos _ => true
      | .neg _ => false
    have hy0_uniq : ∀ y : Fin d → Bool, fnk n k (x y) = true ↔ y = y0 := by
      intro y
      rw [hfnk_eq y]
      simp only [decide_eq_true_eq]
      constructor
      · intro hall
        funext j
        have hj := hall j
        rcases Classical.choose_spec (huses j) with hp | hn
        · simp only [y0, hp, ProjCoord.eval] at hj ⊢; exact hj
        · simp only [y0, hn, ProjCoord.eval] at hj ⊢
          cases hyj : y j <;> simp_all
      · rintro rfl j
        rcases Classical.choose_spec (huses j) with hp | hn
        · simp [y0, hp, ProjCoord.eval]
        · simp [y0, hn, ProjCoord.eval]
    unfold IsFullDegreeBoolFn
    rw [Finset.sum_eq_single y0]
    · change (if fnk n k (x y0) = true then (1 : ZMod 2) else 0) = 1
      rw [(hy0_uniq y0).mpr rfl]
      rfl
    · intro y _ hy
      have hf : fnk n k (x y) = false := Bool.eq_false_iff.mpr fun h => hy ((hy0_uniq y).mp h)
      change (if fnk n k (x y) = true then (1 : ZMod 2) else 0) = 0
      rw [hf]
      rfl
    · intro hnu; exact False.elim (hnu (Finset.mem_univ y0))
  · change A.card ≤ s / 2 - 2 at hA
    have hm0 : s / 2 - 2 = 0 := by omega
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    rcases φ.uses_all ⟨0, hd1⟩ with ⟨⟨_, hi⟩, _⟩
    exact False.elim (Finset.notMem_empty _ hi)

/-- Explicit `(s / 2 - 2, k)`-full-sensitive proof for `gnk (2 ^ ℓ) k` (`1 ≤ ℓ`, `1 ≤ k`). -/
theorem gnk_isFullSensitive {ℓ k : Nat} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    IsFullSensitiveFun (ptrBlockSize (2 ^ ℓ) k / 2 - 2) k (gnk (2 ^ ℓ) k) := by
  intro A hA d hd1 hdk φ
  let n := 2 ^ ℓ
  let s := ptrBlockSize n k
  have hn_pos : 0 < n := Nat.pow_pos (by decide)
  by_cases hs4 : 4 ≤ s
  · have huses : ∀ j : Fin d, ∃ a : A, φ.coord a = .pos j ∨ φ.coord a = .neg j := φ.uses_all
    let pbar : Fin d → Fin n := fun j => (Classical.choose (huses j)).1
    obtain ⟨q, hq, b, hbc, hptr⟩ :=
      ss01_lem11_majority_force hℓ hk hdk hs4 A hA false pbar
    refine ⟨b, ?_⟩
    let x : (Fin d → Bool) → Fin n → Bool := fun y => substAssign (φ.eval y) b
    have hagree : ∀ y, allPointersAgree n k (x y) = true := by
      intro y
      unfold allPointersAgree
      rw [decide_eq_true_iff]
      intro i j
      exact (congrArg Fin.val (hptr (φ.eval y) i j)).trans
        (congrArg Fin.val (hptr (φ.eval y) ⟨0, Nat.succ_pos k⟩ j)).symm
    have hterm_eq : ∀ y : Fin d → Bool, ∀ j : Fin k,
        (if x y (pointer n k hn_pos (x y) ⟨0, Nat.succ_pos k⟩ j) = true then (1 : ZMod 2) else 0) =
          if hjd : j.1 < d then
            if (φ.coord (Classical.choose (huses ⟨j.1, hjd⟩))).eval y = true then (1 : ZMod 2) else 0
          else 0 := by
      intro y j
      have hp := hptr (φ.eval y) ⟨0, Nat.succ_pos k⟩ j
      dsimp only [x] at hp ⊢
      rw [hp]
      by_cases hjd : j.1 < d
      · simp only [hjd, ↓reduceDIte]
        have hmem : pbar ⟨j.1, hjd⟩ ∈ A := (Classical.choose (huses ⟨j.1, hjd⟩)).2
        have hval : substAssign (φ.eval y) b (pbar ⟨j.1, hjd⟩) =
            (φ.coord (Classical.choose (huses ⟨j.1, hjd⟩))).eval y := by
          dsimp only [substAssign, pbar]
          rw [dite_eq_left_of_eq_true (eq_true hmem)]
          rfl
        rw [hval]
      · simp only [hjd, ↓reduceDIte]
        have hval : substAssign (φ.eval y) b q = false := by
          dsimp only [substAssign]
          rw [dite_eq_right_of_eq_false (eq_false hq)]
          exact hbc
        rw [hval]
        rfl
    have hsum_split : ∀ y : Fin d → Bool,
        (∑ j : Fin k, if x y (pointer n k hn_pos (x y) ⟨0, Nat.succ_pos k⟩ j) = true then (1 : ZMod 2) else 0) =
          ∑ j : Fin d, if (φ.coord (Classical.choose (huses j))).eval y = true then (1 : ZMod 2) else 0 := by
      intro y
      simp_rw [hterm_eq y]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < d)]
      have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < d),
          if hjd : j.1 < d then
            if (φ.coord (Classical.choose (huses ⟨j.1, hjd⟩))).eval y = true then (1 : ZMod 2) else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnj : ¬ j.1 < d := (Finset.mem_filter.mp hj).2
        simp only [hnj, ↓reduceDIte]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro j _
        exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hdk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro j hj
        have hjd : j.1 < d := (Finset.mem_filter.mp hj).2
        simp only [hjd, ↓reduceDIte]
    have hgnk_eq : ∀ y : Fin d → Bool,
        gnk n k (x y) = decide
          ((∑ j : Fin d, if (φ.coord (Classical.choose (huses j))).eval y = true then (1 : ZMod 2) else 0) = 1) := by
      intro y
      unfold gnk
      rw [dite_eq_left_of_eq_true (eq_true hn_pos), hagree y, Bool.true_and, hsum_split y]
    have hlit_flip : ∀ (j : Fin d) (y : Fin d → Bool),
        (if (φ.coord (Classical.choose (huses j))).eval (Function.update y j (!(y j))) = true
          then (1 : ZMod 2) else 0) =
          (if (φ.coord (Classical.choose (huses j))).eval y = true then (1 : ZMod 2) else 0) + 1 := by
      intro j y
      rcases Classical.choose_spec (huses j) with hp | hn
      · simp only [hp, ProjCoord.eval, Function.update_self]
        cases y j <;> decide
      · simp only [hn, ProjCoord.eval, Function.update_self]
        cases y j <;> decide
    have hlit_other : ∀ (j i : Fin d) (hne : i ≠ j) (y : Fin d → Bool),
        (φ.coord (Classical.choose (huses i))).eval (Function.update y j (!(y j))) =
          (φ.coord (Classical.choose (huses i))).eval y := by
      intro j i hne y
      rcases Classical.choose_spec (huses i) with hp | hn
      · simp only [hp, ProjCoord.eval, Function.update_of_ne hne]
      · simp only [hn, ProjCoord.eval, Function.update_of_ne hne]
    let yBase : Fin d → Bool := fun j =>
      match φ.coord (Classical.choose (huses j)) with
      | .const _ => false
      | .pos _ => false
      | .neg _ => true
    have hyBase_zero : ∀ j : Fin d,
        (if (φ.coord (Classical.choose (huses j))).eval yBase = true then (1 : ZMod 2) else 0) = 0 := by
      intro j
      rcases Classical.choose_spec (huses j) with hp | hn
      · simp [yBase, hp, ProjCoord.eval]
      · simp [yBase, hn, ProjCoord.eval]
    let c₀ : Fin d → Bool := Function.update yBase ⟨0, hd1⟩ (!(yBase ⟨0, hd1⟩))
    have hc₀_sum : (∑ j : Fin d,
        if (φ.coord (Classical.choose (huses j))).eval c₀ = true then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd1⟩]
      · rw [hlit_flip ⟨0, hd1⟩ yBase, hyBase_zero ⟨0, hd1⟩, zero_add]
      · intro i _ hne
        rw [hlit_other ⟨0, hd1⟩ i hne yBase, hyBase_zero i]
      · intro hnu; exact False.elim (hnu (Finset.mem_univ _))
    rw [isFullSensitiveBoolFn_iff_flip]
    refine ⟨c₀, ?_, fun j => ?_⟩
    · rw [hgnk_eq c₀, hc₀_sum]; rfl
    · have hsum_flip : (∑ i : Fin d,
          if (φ.coord (Classical.choose (huses i))).eval (Function.update c₀ j (!(c₀ j))) = true
          then (1 : ZMod 2) else 0) =
          (∑ i : Fin d,
            if (φ.coord (Classical.choose (huses i))).eval c₀ = true then (1 : ZMod 2) else 0) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : (∑ i ∈ Finset.univ.erase j,
            if (φ.coord (Classical.choose (huses i))).eval (Function.update c₀ j (!(c₀ j))) = true
            then (1 : ZMod 2) else 0) =
            ∑ i ∈ Finset.univ.erase j,
              if (φ.coord (Classical.choose (huses i))).eval c₀ = true then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hlit_other j i (Finset.mem_erase.mp hi).1 c₀]
        rw [hrest, hlit_flip j c₀]
        ring
      rw [hgnk_eq, hsum_flip, hc₀_sum]
      decide
  · change A.card ≤ s / 2 - 2 at hA
    have hm0 : s / 2 - 2 = 0 := by omega
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    rcases φ.uses_all ⟨0, hd1⟩ with ⟨⟨_, hi⟩, _⟩
    exact False.elim (Finset.notMem_empty _ hi)

/-- **Theorem 12 (`ss01_thm12_fnk_xor_k_lb`):**
For every `ℓ ≥ 1`, `k ≥ 1`, `n = 2 ^ ℓ`, and `m := ptrBlockSize n k / 2 - 2`, any `(⊕, k)`-branching
program `P : XorKBP n k` computing `fnk n k` has size satisfying
`2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k`. -/
theorem ss01_thm12_fnk_xor_k_lb {ℓ k : Nat} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (P : XorKBP (2 ^ ℓ) k) (hcomp : ∀ x : Fin (2 ^ ℓ) → Bool, P.eval x = fnk (2 ^ ℓ) k x) :
    let m := ptrBlockSize (2 ^ ℓ) k / 2 - 2
    2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * (2 ^ ℓ) + 1) * P.size) ^ k := by
  have hs_le : ptrBlockSize (2 ^ ℓ) k ≤ 2 ^ ℓ := Nat.div_le_self _ _
  have hm : ptrBlockSize (2 ^ ℓ) k / 2 - 2 ≤ k * (2 ^ ℓ) :=
    le_trans (Nat.sub_le _ _) (le_trans (Nat.div_le_self _ 2) (le_trans hs_le (Nat.le_mul_of_pos_left _ hk)))
  exact ss01_thm3_xor_k_bp_lb hk hm (fnk_isFullDegree hℓ hk) P hcomp

/-- **Theorem 13 (`ss01_thm13_gnk_or_k_lb`):**
For every `ℓ ≥ 1`, `k ≥ 1`, `n = 2 ^ ℓ`, and `m := ptrBlockSize n k / 2 - 2`, any `(∨, k)`-branching
program `P : OrKBP n k` computing `gnk n k` has size satisfying
`2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k`. -/
theorem ss01_thm13_gnk_or_k_lb {ℓ k : Nat} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (P : OrKBP (2 ^ ℓ) k) (hcomp : ∀ x : Fin (2 ^ ℓ) → Bool, P.eval x = gnk (2 ^ ℓ) k x) :
    let m := ptrBlockSize (2 ^ ℓ) k / 2 - 2
    2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * (2 ^ ℓ) + 1) * P.size) ^ k := by
  have hs_le : ptrBlockSize (2 ^ ℓ) k ≤ 2 ^ ℓ := Nat.div_le_self _ _
  have hm : ptrBlockSize (2 ^ ℓ) k / 2 - 2 ≤ k * (2 ^ ℓ) :=
    le_trans (Nat.sub_le _ _) (le_trans (Nat.div_le_self _ 2) (le_trans hs_le (Nat.le_mul_of_pos_left _ hk)))
  exact ss01_thm9_or_k_bp_lb hk hm (gnk_isFullSensitive hℓ hk) P hcomp

/-- **De Morgan Corollary of Theorem 13 (`ss01_thm13_not_gnk_and_k_lb`):**
For `ℓ ≥ 1`, `k ≥ 1`, `n = 2 ^ ℓ`, `m := ptrBlockSize n k / 2 - 2`, any `(∧, k)`-branching
program `P : AndKBP n k` computing `fun x => !gnk n k x` satisfies
`2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * n + 1) * P.size) ^ k`. -/
theorem ss01_thm13_not_gnk_and_k_lb {ℓ k : Nat} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (P : AndKBP (2 ^ ℓ) k) (hcomp : ∀ x : Fin (2 ^ ℓ) → Bool, P.eval x = !gnk (2 ^ ℓ) k x) :
    let m := ptrBlockSize (2 ^ ℓ) k / 2 - 2
    2 ^ ((m / k) / 4 ^ k) < 2 * ((2 * (2 ^ ℓ) + 1) * P.size) ^ k := by
  have hs_le : ptrBlockSize (2 ^ ℓ) k ≤ 2 ^ ℓ := Nat.div_le_self _ _
  have hm : ptrBlockSize (2 ^ ℓ) k / 2 - 2 ≤ k * (2 ^ ℓ) :=
    le_trans (Nat.sub_le _ _) (le_trans (Nat.div_le_self _ 2) (le_trans hs_le (Nat.le_mul_of_pos_left _ hk)))
  have hfull : IsFullSensitiveFun (ptrBlockSize (2 ^ ℓ) k / 2 - 2) k (fun x => !(!gnk (2 ^ ℓ) k x)) := by
    simpa [Bool.not_not] using gnk_isFullSensitive hℓ hk
  exact ss01_thm9_and_k_bp_lb hk hm hfull P hcomp

end MultipointerLowerBounds

/-! ## Section 4: Size-Preserving Variable Casting & Prefix Restriction -/

section BPVariablePadding

/-- Cast variables of a `DetBP m` into `Fin n` (`m ≤ n`), leaving the DAG structure unchanged. -/
def detBPCastVars {m n : Nat} (hmn : m ≤ n) (P : DetBP m) : DetBP n where
  nodes := P.nodes.map fun nd => match nd with
    | .sink b => .sink b
    | .branch v lo hi => .branch ⟨v.1, lt_of_lt_of_le v.isLt hmn⟩ lo hi
  start := P.start
  start_lt := by simp [P.start_lt]
  children_lt u hu v lo hi hnd := by
    simp only [List.length_map] at hu
    rw [List.getElem_map] at hnd
    cases h : P.nodes[u] with
    | sink b => simp [h] at hnd
    | branch v' lo' hi' =>
        simp only [h] at hnd
        injection hnd with _ hlo hhi
        subst hlo hhi
        simpa [List.length_map] using P.children_lt u hu v' lo' hi' h
  rank := P.rank
  rank_lt u hu v lo hi hnd := by
    simp only [List.length_map] at hu
    rw [List.getElem_map] at hnd
    cases h : P.nodes[u] with
    | sink b => simp [h] at hnd
    | branch v' lo' hi' =>
        simp only [h] at hnd
        injection hnd with _ hlo hhi
        subst hlo hhi
        exact P.rank_lt u hu v' lo' hi' h

private theorem detBPCastVars_size {m n : Nat} (hmn : m ≤ n) (P : DetBP m) :
    (detBPCastVars hmn P).size = P.size := by
  simp [DetBP.size, detBPCastVars]

private theorem detBPCastVars_evalFrom {m n : Nat} (hmn : m ≤ n) (P : DetBP m) (x : Fin n → Bool)
    (u : Nat) (hu : u < P.nodes.length) (hu' : u < (detBPCastVars hmn P).nodes.length) :
    (detBPCastVars hmn P).evalFrom x u hu' =
      P.evalFrom (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩) u hu := by
  match hnd : P.nodes[u] with
  | .sink b =>
      have hnd' : (detBPCastVars hmn P).nodes[u] = .sink b := by
        simp [detBPCastVars, hnd]
      rw [P.evalFrom_sink _ hu hnd, (detBPCastVars hmn P).evalFrom_sink _ hu' hnd']
  | .branch v lo hi =>
      have hnd' : (detBPCastVars hmn P).nodes[u] = .branch ⟨v.1, lt_of_lt_of_le v.isLt hmn⟩ lo hi := by
        simp [detBPCastVars, hnd]
      have hch := P.children_lt u hu v lo hi hnd
      have hch' := (detBPCastVars hmn P).children_lt u hu' ⟨v.1, lt_of_lt_of_le v.isLt hmn⟩ lo hi hnd'
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      rw [P.evalFrom_branch _ hu hnd, (detBPCastVars hmn P).evalFrom_branch _ hu' hnd']
      cases hxv : x ⟨v.1, lt_of_lt_of_le v.isLt hmn⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact detBPCastVars_evalFrom hmn P x lo hch.1 hch'.1
      · simp only [↓reduceIte]
        exact detBPCastVars_evalFrom hmn P x hi hch.2 hch'.2
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals omega

private theorem detBPCastVars_walk {m n : Nat} (hmn : m ≤ n) (P : DetBP m) :
    ∀ u v p, (detBPCastVars hmn P).Walk u v p →
      ∃ q : List (Nat × Fin m × Bool),
        P.Walk u v q ∧ q.map (fun s => s.2.1.1) = p.map (fun s => s.2.1.1)
  | u, v, [], hw => by
      rcases hw with ⟨rfl, hu⟩
      simp only [detBPCastVars, List.length_map] at hu
      exact ⟨[], ⟨rfl, hu⟩, rfl⟩
  | u, v, s :: rest, hw => by
      rcases hw with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      have hu' : s.1 < P.nodes.length := by simpa [detBPCastVars] using hu
      have hbr' : (detBPCastVars hmn P).nodes[s.1] = .branch s.2.1 lo hi := hbr
      simp only [detBPCastVars, List.getElem_map] at hbr'
      cases hnd : P.nodes[s.1] with
      | sink b => simp [hnd] at hbr'
      | branch v₀ lo₀ hi₀ =>
          simp only [hnd] at hbr'
          injection hbr' with hv₀ hlo₀ hhi₀
          obtain ⟨q', hq', hmap⟩ := detBPCastVars_walk hmn P (if s.2.2 then hi else lo) v rest hrest
          have hq'' : P.Walk (if s.2.2 then hi₀ else lo₀) v q' := by
            rw [hlo₀, hhi₀]; exact hq'
          refine ⟨(s.1, v₀, s.2.2) :: q', ⟨rfl, hu', lo₀, hi₀, hnd, hq''⟩, ?_⟩
          have hv_val : v₀.1 = s.2.1.1 := congrArg Fin.val hv₀
          simp only [List.map_cons, hmap, hv_val]

/-- Extend a permutation `π : Equiv.Perm (Fin m)` to `Fin n` (`m ≤ n`) by fixing `m ≤ i < n`. -/
def extendPerm {m n : Nat} (hmn : m ≤ n) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun i := if h : i.1 < m then ⟨(π ⟨i.1, h⟩).1, lt_of_lt_of_le (π ⟨i.1, h⟩).isLt hmn⟩ else i
  invFun i := if h : i.1 < m then ⟨(π.symm ⟨i.1, h⟩).1, lt_of_lt_of_le (π.symm ⟨i.1, h⟩).isLt hmn⟩ else i
  left_inv i := by
    dsimp only
    by_cases h : i.1 < m
    · have hpi : (π ⟨i.1, h⟩).1 < m := (π ⟨i.1, h⟩).isLt
      simp only [h, ↓reduceDIte, hpi]
      apply Fin.ext
      change (π.symm ⟨(π ⟨i.1, h⟩).1, hpi⟩).1 = i.1
      rw [show (⟨(π ⟨i.1, h⟩).1, hpi⟩ : Fin m) = π ⟨i.1, h⟩ from rfl, π.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    dsimp only
    by_cases h : i.1 < m
    · have hpi : (π.symm ⟨i.1, h⟩).1 < m := (π.symm ⟨i.1, h⟩).isLt
      simp only [h, ↓reduceDIte, hpi]
      apply Fin.ext
      change (π ⟨(π.symm ⟨i.1, h⟩).1, hpi⟩).1 = i.1
      rw [show (⟨(π.symm ⟨i.1, h⟩).1, hpi⟩ : Fin m) = π.symm ⟨i.1, h⟩ from rfl, π.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

private theorem extendPerm_symm_cast {m n : Nat} (hmn : m ≤ n) (π : Equiv.Perm (Fin m)) (v : Fin m) :
    ((extendPerm hmn π).symm ⟨v.1, lt_of_lt_of_le v.isLt hmn⟩).1 = (π.symm v).1 := by
  change (if h : v.1 < m then (⟨(π.symm ⟨v.1, h⟩).1, _⟩ : Fin n) else _).1 = (π.symm v).1
  simp only [v.isLt, ↓reduceDIte]

/-- `detBPCastVars` preserves the OBDD property under `extendPerm hmn π`. -/
theorem detBPCastVars_isOBDD {m n : Nat} {hmn : m ≤ n} {P : DetBP m} {π : Equiv.Perm (Fin m)}
    (hob : P.IsOBDD π) : (detBPCastVars hmn P).IsOBDD (extendPerm hmn π) := by
  intro u hu v lo hi hnd
  have hu' : u < P.nodes.length := by simpa [detBPCastVars] using hu
  have hnd0 := hnd
  simp only [detBPCastVars, List.getElem_map] at hnd0
  cases h0 : P.nodes[u] with
  | sink b => simp [h0] at hnd0
  | branch v₀ lo₀ hi₀ =>
      simp only [h0] at hnd0
      injection hnd0 with hv hlo hhi
      subst hv hlo hhi
      have hmain := hob u hu' v₀ lo₀ hi₀ h0
      refine ⟨?_, ?_⟩
      · intro v1 lo1 hi1 hopt
        simp only [detBPCastVars, List.getElem?_map] at hopt
        cases h01 : P.nodes[lo₀]? with
        | none => simp [h01] at hopt
        | some nd =>
            cases nd with
            | sink _ => simp [h01] at hopt
            | branch v2 lo2 hi2 =>
                simp only [h01, Option.map_some, Option.some.injEq] at hopt
                injection hopt with hv2 _ _
                subst hv2
                rw [extendPerm_symm_cast hmn π v₀, extendPerm_symm_cast hmn π v2]
                exact hmain.1 v2 lo2 hi2 h01
      · intro v1 lo1 hi1 hopt
        simp only [detBPCastVars, List.getElem?_map] at hopt
        cases h01 : P.nodes[hi₀]? with
        | none => simp [h01] at hopt
        | some nd =>
            cases nd with
            | sink _ => simp [h01] at hopt
            | branch v2 lo2 hi2 =>
                simp only [h01, Option.map_some, Option.some.injEq] at hopt
                injection hopt with hv2 _ _
                subst hv2
                rw [extendPerm_symm_cast hmn π v₀, extendPerm_symm_cast hmn π v2]
                exact hmain.2 v2 lo2 hi2 h01

/-- Cast variables of a `SyntacticROBP m` into `Fin n` (`m ≤ n`). -/
def roBPCastVars {m n : Nat} (hmn : m ≤ n) (P : SyntacticROBP m) : SyntacticROBP n where
  toDetBP := detBPCastVars hmn P.toDetBP
  readOnce v p hw := by
    obtain ⟨q, hqw, hmap⟩ := detBPCastVars_walk hmn P.toDetBP P.toDetBP.start v p hw
    have hnd := P.readOnce v q hqw
    have hnd_val : (q.map (fun s => s.2.1.1)).Nodup := by
      have : q.map (fun s => s.2.1.1) = (q.map (fun s => s.2.1)).map Fin.val := by
        simp [Function.comp]
      rw [this]
      exact hnd.map Fin.val_injective
    rw [hmap] at hnd_val
    have : p.map (fun s => s.2.1.1) = (p.map (fun s => s.2.1)).map Fin.val := by
      simp [Function.comp]
    rw [this] at hnd_val
    exact List.Nodup.of_map Fin.val hnd_val

/-- Size and evaluation specification for `roBPCastVars`. -/
theorem roBPCastVars_spec {m n : Nat} (hmn : m ≤ n) (P : SyntacticROBP m) :
    (roBPCastVars hmn P).size = P.size ∧
    ∀ x : Fin n → Bool,
      (roBPCastVars hmn P).eval x = P.eval (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩) := by
  refine ⟨detBPCastVars_size hmn P.toDetBP, fun x => ?_⟩
  exact detBPCastVars_evalFrom hmn P.toDetBP x P.toDetBP.start P.toDetBP.start_lt
    (roBPCastVars hmn P).toDetBP.start_lt

/-- Cast variables of an `XorKBP m k` into `Fin n` (`m ≤ n`). -/
def xorKBPCastVars {m n k : Nat} (hmn : m ≤ n) (P : XorKBP m k) : XorKBP n k where
  branches i := roBPCastVars hmn (P.branches i)

/-- Cast variables of an `OrKBP m k` into `Fin n` (`m ≤ n`). -/
def orKBPCastVars {m n k : Nat} (hmn : m ≤ n) (P : OrKBP m k) : OrKBP n k where
  branches i := roBPCastVars hmn (P.branches i)

/-- Cast variables of an `AndKBP m k` into `Fin n` (`m ≤ n`). -/
def andKBPCastVars {m n k : Nat} (hmn : m ≤ n) (P : AndKBP m k) : AndKBP n k where
  branches i := roBPCastVars hmn (P.branches i)

/-- Zero-pad an `m`-bit assignment to `n` bits (`m ≤ n`). -/
def padZero {m n : Nat} (_hmn : m ≤ n) (x : Fin m → Bool) : Fin n → Bool :=
  fun i => if h : i.1 < m then x ⟨i.1, h⟩ else false

private def resolveNode (m : Nat) {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) : Nat :=
  match hnd : P.nodes[u] with
  | .sink _ => u
  | .branch v lo hi =>
      if _hv : v.1 < m then u
      else
        have hch := P.children_lt u hu v lo hi hnd
        have hrk := P.rank_lt u hu v lo hi hnd
        have _hrm := P.rank_le_maxRank hch.1
        resolveNode m P lo hch.1
termination_by P.maxRank - P.rank u
decreasing_by omega

private theorem resolveNode_sink (m : Nat) {n : Nat} (P : DetBP n) {u : Nat} (hu : u < P.nodes.length)
    {b : Bool} (hb : P.nodes[u] = .sink b) : resolveNode m P u hu = u := by
  rw [resolveNode]; split
  · rfl
  · next heq => rw [hb] at heq; cases heq

private theorem resolveNode_branch (m : Nat) {n : Nat} (P : DetBP n) {u : Nat}
    (hu : u < P.nodes.length) {v : Fin n} {lo hi : Nat} (hbr : P.nodes[u] = .branch v lo hi) :
    resolveNode m P u hu = if v.1 < m then u else resolveNode m P lo (P.children_lt u hu v lo hi hbr).1 := by
  conv_lhs => rw [resolveNode]
  split
  · next heq => rw [hbr] at heq; cases heq
  · next v' lo' hi' heq =>
      rw [hbr] at heq; injection heq with hv hlo hhi; subst hv hlo hhi
      split_ifs with hv' <;> simp

private theorem resolveNode_lt (m : Nat) {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) :
    resolveNode m P u hu < P.nodes.length := by
  match hnd : P.nodes[u] with
  | .sink b =>
      rw [resolveNode_sink m P hu hnd]
      exact hu
  | .branch v lo hi =>
      rw [resolveNode_branch m P hu hnd]
      split_ifs with hv
      · exact hu
      · have hch := P.children_lt u hu v lo hi hnd
        have hrk := P.rank_lt u hu v lo hi hnd
        have _hrm := P.rank_le_maxRank hch.1
        exact resolveNode_lt m P lo hch.1
termination_by P.maxRank - P.rank u
decreasing_by omega

private theorem resolveNode_rank_le (m : Nat) {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) :
    P.rank u ≤ P.rank (resolveNode m P u hu) := by
  match hnd : P.nodes[u] with
  | .sink b =>
      rw [resolveNode_sink m P hu hnd]
  | .branch v lo hi =>
      rw [resolveNode_branch m P hu hnd]
      split_ifs with hv
      · exact le_rfl
      · have hch := P.children_lt u hu v lo hi hnd
        have hrk := P.rank_lt u hu v lo hi hnd
        have _hrm := P.rank_le_maxRank hch.1
        exact le_trans (le_of_lt hrk.1) (resolveNode_rank_le m P lo hch.1)
termination_by P.maxRank - P.rank u
decreasing_by omega

private theorem resolveNode_branch_lt (m : Nat) {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length)
    {v : Fin n} {lo hi : Nat}
    (hbr : P.nodes[resolveNode m P u hu]'(resolveNode_lt m P u hu) = .branch v lo hi) :
    v.1 < m := by
  match hnd : P.nodes[u] with
  | .sink b =>
      have hsr : resolveNode m P u hu = u := resolveNode_sink m P hu hnd
      simp only [hsr, hnd] at hbr
      cases hbr
  | .branch v₀ lo₀ hi₀ =>
      by_cases hv : v₀.1 < m
      · have hsr : resolveNode m P u hu = u := by
          rw [resolveNode_branch m P hu hnd, ite_eq_left_of_eq_true _ _ (eq_true hv)]
        simp only [hsr, hnd] at hbr
        injection hbr with hv_eq _ _
        subst hv_eq
        exact hv
      · have hch := P.children_lt u hu v₀ lo₀ hi₀ hnd
        have hrk := P.rank_lt u hu v₀ lo₀ hi₀ hnd
        have _hrm := P.rank_le_maxRank hch.1
        have hsr : resolveNode m P u hu = resolveNode m P lo₀ hch.1 := by
          rw [resolveNode_branch m P hu hnd, ite_eq_right_of_eq_false _ _ (eq_false hv)]
        simp only [hsr] at hbr
        exact resolveNode_branch_lt m P lo₀ hch.1 hbr
termination_by P.maxRank - P.rank u
decreasing_by omega

private def resolveWalk (m : Nat) {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) :
    List (Nat × Fin n × Bool) :=
  match hnd : P.nodes[u] with
  | .sink _ => []
  | .branch v lo hi =>
      if _hv : v.1 < m then []
      else
        have hch := P.children_lt u hu v lo hi hnd
        have hrk := P.rank_lt u hu v lo hi hnd
        have _hrm := P.rank_le_maxRank hch.1
        (u, v, false) :: resolveWalk m P lo hch.1
termination_by P.maxRank - P.rank u
decreasing_by omega

private theorem resolveWalk_spec {m n : Nat} (hmn : m ≤ n) (P : DetBP n) (x : Fin m → Bool)
    (u : Nat) (hu : u < P.nodes.length) :
    P.Walk u (resolveNode m P u hu) (resolveWalk m P u hu) ∧
    DetBP.WalkConsistent (padZero hmn x) (resolveWalk m P u hu) := by
  match hnd : P.nodes[u] with
  | .sink b =>
      have hsw : resolveWalk m P u hu = [] := by
        rw [resolveWalk]; split
        · rfl
        · next heq => rw [hnd] at heq; cases heq
      rw [resolveNode_sink m P hu hnd, hsw]
      exact ⟨⟨rfl, hu⟩, fun _ hm => by cases hm⟩
  | .branch v lo hi =>
      have hsw : resolveWalk m P u hu =
          if v.1 < m then [] else (u, v, false) :: resolveWalk m P lo (P.children_lt u hu v lo hi hnd).1 := by
        conv_lhs => rw [resolveWalk]
        split
        · next heq => rw [hnd] at heq; cases heq
        · next v' lo' hi' heq =>
            rw [hnd] at heq; injection heq with hv hlo hhi; subst hv hlo hhi
            split_ifs with hv' <;> simp
      by_cases hv : v.1 < m
      · rw [resolveNode_branch m P hu hnd, hsw,
          ite_eq_left_of_eq_true _ _ (eq_true hv), ite_eq_left_of_eq_true _ _ (eq_true hv)]
        exact ⟨⟨rfl, hu⟩, fun _ hm => by cases hm⟩
      · have hch := P.children_lt u hu v lo hi hnd
        have hrk := P.rank_lt u hu v lo hi hnd
        have _hrm := P.rank_le_maxRank hch.1
        have hih := resolveWalk_spec hmn P x lo hch.1
        rw [resolveNode_branch m P hu hnd, hsw,
          ite_eq_right_of_eq_false _ _ (eq_false hv), ite_eq_right_of_eq_false _ _ (eq_false hv)]
        refine ⟨⟨rfl, hu, lo, hi, hnd, hih.1⟩, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · simp [padZero, hv]
        · exact hih.2 s hs'
termination_by P.maxRank - P.rank u
decreasing_by omega

/-- Size-preserving prefix restriction substituting `x_j := false` for `m ≤ j < n`. -/
def detBPRestrictPrefix {m n : Nat} (_hmn : m ≤ n) (P : DetBP n) : DetBP m where
  nodes := List.ofFn fun u : Fin P.nodes.length =>
    match hnd : P.nodes[u.1] with
    | .sink b => .sink b
    | .branch v lo hi =>
        if hv : v.1 < m then
          have hch := P.children_lt u.1 u.isLt v lo hi hnd
          .branch ⟨v.1, hv⟩ (resolveNode m P lo hch.1) (resolveNode m P hi hch.2)
        else
          .sink false
  start := resolveNode m P P.start P.start_lt
  start_lt := by
    rw [List.length_ofFn]
    exact resolveNode_lt m P P.start P.start_lt
  children_lt u hu v lo hi hnd := by
    rw [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    split at hnd
    · cases hnd
    · rename_i v₀ lo₀ hi₀ h0
      split_ifs at hnd with hv
      injection hnd with _ hlo hhi
      subst hlo hhi
      rw [List.length_ofFn]
      have hch := P.children_lt u hu v₀ lo₀ hi₀ h0
      exact ⟨resolveNode_lt m P lo₀ hch.1, resolveNode_lt m P hi₀ hch.2⟩
  rank := P.rank
  rank_lt u hu v lo hi hnd := by
    rw [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    split at hnd
    · cases hnd
    · rename_i v₀ lo₀ hi₀ h0
      split_ifs at hnd with hv
      injection hnd with _ hlo hhi
      subst hlo hhi
      have hch := P.children_lt u hu v₀ lo₀ hi₀ h0
      have hrk := P.rank_lt u hu v₀ lo₀ hi₀ h0
      exact ⟨lt_of_lt_of_le hrk.1 (resolveNode_rank_le m P lo₀ hch.1),
        lt_of_lt_of_le hrk.2 (resolveNode_rank_le m P hi₀ hch.2)⟩

private theorem detBPRestrictPrefix_size {m n : Nat} (hmn : m ≤ n) (P : DetBP n) :
    (detBPRestrictPrefix hmn P).size = P.size := by
  simp [DetBP.size, detBPRestrictPrefix]

private theorem detBPRestrictPrefix_evalFrom {m n : Nat} (hmn : m ≤ n) (P : DetBP n) (x : Fin m → Bool)
    (u : Nat) (hu : u < P.nodes.length) (hr : resolveNode m P u hu < (detBPRestrictPrefix hmn P).nodes.length) :
    (detBPRestrictPrefix hmn P).evalFrom x (resolveNode m P u hu) hr =
      P.evalFrom (padZero hmn x) u hu := by
  let r := resolveNode m P u hu
  have hru : r < P.nodes.length := resolveNode_lt m P u hu
  have hres := resolveWalk_spec hmn P x u hu
  have heq_u : P.evalFrom (padZero hmn x) u hu = P.evalFrom (padZero hmn x) r hru :=
    P.evalFrom_eq_of_walk hres.1 hres.2
  rw [heq_u]
  match hnd : P.nodes[r] with
  | .sink b =>
      have hnd' : (detBPRestrictPrefix hmn P).nodes[r] = .sink b := by
        simp only [detBPRestrictPrefix, List.getElem_ofFn]
        split
        · rename_i b' heq; rw [hnd] at heq; injection heq with hb'; subst hb'; rfl
        · rename_i v' lo' hi' heq; rw [hnd] at heq; cases heq
      rw [(detBPRestrictPrefix hmn P).evalFrom_sink x hr hnd', P.evalFrom_sink _ hru hnd]
  | .branch v lo hi =>
      have hv : v.1 < m := resolveNode_branch_lt m P u hu hnd
      have hch := P.children_lt r hru v lo hi hnd
      have hnd' : (detBPRestrictPrefix hmn P).nodes[r] =
          .branch ⟨v.1, hv⟩ (resolveNode m P lo hch.1) (resolveNode m P hi hch.2) := by
        simp only [detBPRestrictPrefix, List.getElem_ofFn]
        split
        · rename_i b heq; rw [hnd] at heq; cases heq
        · rename_i v' lo' hi' heq
          rw [hnd] at heq; injection heq with hv' hlo' hhi'
          subst hv' hlo' hhi'
          simp [hv]
      have hch' := (detBPRestrictPrefix hmn P).children_lt r hr ⟨v.1, hv⟩
        (resolveNode m P lo hch.1) (resolveNode m P hi hch.2) hnd'
      have hrk := P.rank_lt r hru v lo hi hnd
      have _hrm1 := P.rank_le_maxRank (resolveNode_lt m P lo hch.1)
      have _hrm2 := P.rank_le_maxRank (resolveNode_lt m P hi hch.2)
      have hle_lo : P.rank lo ≤ P.rank (resolveNode m P lo hch.1) := resolveNode_rank_le m P lo hch.1
      have hle_hi : P.rank hi ≤ P.rank (resolveNode m P hi hch.2) := resolveNode_rank_le m P hi hch.2
      have hle_ru : P.rank u ≤ P.rank r := resolveNode_rank_le m P u hu
      have _hrm_r := P.rank_le_maxRank hru
      rw [(detBPRestrictPrefix hmn P).evalFrom_branch x hr hnd', P.evalFrom_branch _ hru hnd]
      have hpx : padZero hmn x v = x ⟨v.1, hv⟩ := by simp [padZero, hv]
      rw [hpx]
      cases x ⟨v.1, hv⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact detBPRestrictPrefix_evalFrom hmn P x lo hch.1 hch'.1
      · simp only [↓reduceIte]
        exact detBPRestrictPrefix_evalFrom hmn P x hi hch.2 hch'.2
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals omega

private theorem detBPRestrictPrefix_walk {m n : Nat} (hmn : m ≤ n) (P : DetBP n) (x : Fin m → Bool) :
    ∀ (u : Nat) (hu : u < P.nodes.length) (v : Nat) (q : List (Nat × Fin m × Bool)),
      (detBPRestrictPrefix hmn P).Walk (resolveNode m P u hu) v q →
      ∃ (w : Nat) (qP : List (Nat × Fin n × Bool)),
        P.Walk u w qP ∧ (q.map fun s => s.2.1.1).Sublist (qP.map fun s => s.2.1.1)
  | u, hu, v, [], hw => by
      have hres := resolveWalk_spec hmn P x u hu
      exact ⟨resolveNode m P u hu, resolveWalk m P u hu, hres.1, List.nil_sublist _⟩
  | u, hu, v, s :: rest, hw => by
      rcases hw with ⟨_, hr_lt, lo', hi', hbr', hrest⟩
      let r := resolveNode m P u hu
      have hru : r < P.nodes.length := resolveNode_lt m P u hu
      have hres := resolveWalk_spec hmn P x u hu
      have hbr'' : (detBPRestrictPrefix hmn P).nodes[r]'hr_lt =
          .branch s.2.1 lo' hi' := hbr'
      simp only [detBPRestrictPrefix, List.getElem_ofFn] at hbr''
      split at hbr''
      · cases hbr''
      · rename_i v₀ lo₀ hi₀ hnd
        split_ifs at hbr'' with hv
        injection hbr'' with hsv hlo' hhi'
        have hch := P.children_lt r hru v₀ lo₀ hi₀ hnd
        let nxt := if s.2.2 then hi₀ else lo₀
        have hnxt_lt : nxt < P.nodes.length := by
          dsimp only [nxt]; split_ifs <;> [exact hch.2; exact hch.1]
        have hr_nxt : resolveNode m P nxt hnxt_lt =
            if s.2.2 then resolveNode m P hi₀ hch.2 else resolveNode m P lo₀ hch.1 := by
          dsimp only [nxt]; split_ifs <;> rfl
        have hrest' : (detBPRestrictPrefix hmn P).Walk (resolveNode m P nxt hnxt_lt) v rest := by
          rw [hr_nxt, hlo', hhi']
          exact hrest
        obtain ⟨w, qP', hqP', hsub⟩ := detBPRestrictPrefix_walk hmn P x nxt hnxt_lt v rest hrest'
        have hstep_walk : P.Walk r w ((r, v₀, s.2.2) :: qP') :=
          ⟨rfl, hru, lo₀, hi₀, hnd, by simpa [nxt] using hqP'⟩
        have hfull : P.Walk u w (resolveWalk m P u hu ++ (r, v₀, s.2.2) :: qP') :=
          hres.1.append hstep_walk
        refine ⟨w, resolveWalk m P u hu ++ (r, v₀, s.2.2) :: qP', hfull, ?_⟩
        have hv_eq : s.2.1.1 = v₀.1 := congrArg Fin.val hsv.symm
        simp only [List.map_append, List.map_cons, hv_eq]
        exact List.Sublist.trans (List.Sublist.cons_cons _ hsub) (List.sublist_append_right _ _)

/-- Size-preserving prefix restriction of a `SyntacticROBP n` to `m ≤ n` variables. -/
def roBPRestrictPrefix {m n : Nat} (hmn : m ≤ n) (P : SyntacticROBP n) : SyntacticROBP m where
  toDetBP := detBPRestrictPrefix hmn P.toDetBP
  readOnce v p hw := by
    obtain ⟨w, qP, hqP, hsub⟩ := detBPRestrictPrefix_walk hmn P.toDetBP (fun _ => false)
      P.toDetBP.start P.toDetBP.start_lt v p hw
    have hnd := P.readOnce w qP hqP
    have hnd_val : (qP.map (fun s => s.2.1.1)).Nodup := by
      have : qP.map (fun s => s.2.1.1) = (qP.map (fun s => s.2.1)).map Fin.val := by
        simp [Function.comp]
      rw [this]
      exact hnd.map Fin.val_injective
    have hp_val : (p.map (fun s => s.2.1.1)).Nodup := hnd_val.sublist hsub
    have : p.map (fun s => s.2.1.1) = (p.map (fun s => s.2.1)).map Fin.val := by
      simp [Function.comp]
    rw [this] at hp_val
    exact List.Nodup.of_map Fin.val hp_val

private theorem roBPRestrictPrefix_spec {m n : Nat} (hmn : m ≤ n) (P : SyntacticROBP n) :
    (roBPRestrictPrefix hmn P).size = P.size ∧
    ∀ x : Fin m → Bool, (roBPRestrictPrefix hmn P).eval x = P.eval (padZero hmn x) :=
  ⟨detBPRestrictPrefix_size hmn P.toDetBP, fun x =>
    detBPRestrictPrefix_evalFrom hmn P.toDetBP x P.toDetBP.start P.toDetBP.start_lt
      (roBPRestrictPrefix hmn P).toDetBP.start_lt⟩

/-- Size-preserving prefix restriction of an `XorKBP n k` to `m ≤ n` variables. -/
def xorKBPRestrictPrefix {m n k : Nat} (hmn : m ≤ n) (P : XorKBP n k) : XorKBP m k where
  branches i := roBPRestrictPrefix hmn (P.branches i)

/-- Size-preserving prefix restriction of an `OrKBP n k` to `m ≤ n` variables. -/
def orKBPRestrictPrefix {m n k : Nat} (hmn : m ≤ n) (P : OrKBP n k) : OrKBP m k where
  branches i := roBPRestrictPrefix hmn (P.branches i)

/-- Size-preserving prefix restriction of an `AndKBP n k` to `m ≤ n` variables. -/
def andKBPRestrictPrefix {m n k : Nat} (hmn : m ≤ n) (P : AndKBP n k) : AndKBP m k where
  branches i := roBPRestrictPrefix hmn (P.branches i)

/-- Size and evaluation specification for `xorKBPRestrictPrefix`. -/
theorem xorKBPRestrictPrefix_spec {m n k : Nat} (hmn : m ≤ n) (P : XorKBP n k) :
    (xorKBPRestrictPrefix hmn P).size = P.size ∧
    ∀ x : Fin m → Bool, (xorKBPRestrictPrefix hmn P).eval x = P.eval (padZero hmn x) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold XorKBP.size xorKBPRestrictPrefix
    congr 1
    exact Finset.sum_congr rfl fun i _ => (roBPRestrictPrefix_spec hmn (P.branches i)).1
  · unfold XorKBP.eval xorKBPRestrictPrefix
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [(roBPRestrictPrefix_spec hmn (P.branches i)).2]

/-- Size and evaluation specification for `orKBPRestrictPrefix`. -/
theorem orKBPRestrictPrefix_spec {m n k : Nat} (hmn : m ≤ n) (P : OrKBP n k) :
    (orKBPRestrictPrefix hmn P).size = P.size ∧
    ∀ x : Fin m → Bool, (orKBPRestrictPrefix hmn P).eval x = P.eval (padZero hmn x) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold OrKBP.size orKBPRestrictPrefix
    congr 1
    exact Finset.sum_congr rfl fun i _ => (roBPRestrictPrefix_spec hmn (P.branches i)).1
  · unfold OrKBP.eval orKBPRestrictPrefix
    simp only [(roBPRestrictPrefix_spec hmn (P.branches _)).2]

/-- Size and evaluation specification for `andKBPRestrictPrefix`. -/
theorem andKBPRestrictPrefix_spec {m n k : Nat} (hmn : m ≤ n) (P : AndKBP n k) :
    (andKBPRestrictPrefix hmn P).size = P.size ∧
    ∀ x : Fin m → Bool, (andKBPRestrictPrefix hmn P).eval x = P.eval (padZero hmn x) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold AndKBP.size andKBPRestrictPrefix
    congr 1
    exact Finset.sum_congr rfl fun i _ => (roBPRestrictPrefix_spec hmn (P.branches i)).1
  · unfold AndKBP.eval andKBPRestrictPrefix
    simp only [(roBPRestrictPrefix_spec hmn (P.branches _)).2]

/-- Largest power of `2` not exceeding `n^{1 / k}` (`n_tilde = 2 ^ (Nat.log 2 n / max 1 k)`). -/
def nTilde (n k : Nat) : Nat :=
  2 ^ (Nat.log 2 n / max 1 k)

/-- Bound `nTilde n k ≤ n` for `1 ≤ n`. -/
theorem nTilde_le_self {n k : Nat} (hn : 1 ≤ n) : nTilde n k ≤ n := by
  have hpow : nTilde n k ≤ 2 ^ Nat.log 2 n :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  exact le_trans hpow (Nat.pow_log_le_self 2 (by omega))

/-- Exact integer degree identity `(nTilde n k) ^ k ≤ n` for `1 ≤ n, 1 ≤ k`. -/
theorem nTilde_pow_k_le {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) : (nTilde n k) ^ k ≤ n := by
  unfold nTilde
  rw [max_eq_right hk, ← Nat.pow_mul]
  have hmul : (Nat.log 2 n / k) * k ≤ Nat.log 2 n := Nat.div_mul_le_self _ _
  exact le_trans (Nat.pow_le_pow_right (by decide) hmul) (Nat.pow_log_le_self 2 (by omega))

/-- Exact `[SS-E3]` integer degree bound `((nTilde n k) ^ (k + 2)) ^ k ≤ n ^ (k + 2)` (so
`nTilde^{k + 2} ≤ n^{1 + 2 / k}` without `Nat` division truncation). -/
theorem nTilde_pow_k2_pow_k_le {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((nTilde n k) ^ (k + 2)) ^ k ≤ n ^ (k + 2) := by
  rw [← Nat.pow_mul, Nat.mul_comm (k + 2) k, Nat.pow_mul]
  exact Nat.pow_le_pow_left (nTilde_pow_k_le hn hk) (k + 2)

/-- For `k ≥ 2` and `n ≥ 1`, `nTilde n k ^ (k + 2) ≤ n ^ 2`. -/
theorem nTilde_pow_k2_le_sq {n k : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (nTilde n k) ^ (k + 2) ≤ n ^ 2 := by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  have hp : 1 ≤ nTilde n k := Nat.pow_pos (by decide)
  have hk_le : (nTilde n k) ^ k ≤ n := nTilde_pow_k_le hn hk1
  have h2_le : (nTilde n k) ^ 2 ≤ n :=
    le_trans (Nat.pow_le_pow_right hp hk) hk_le
  rw [Nat.pow_add]
  calc (nTilde n k) ^ k * (nTilde n k) ^ 2 ≤ n * n := Nat.mul_le_mul hk_le h2_le
    _ = n ^ 2 := (Nat.pow_two n).symm

private theorem two_mul_add_two_le_pow {y : Nat} (hy : 3 ≤ y) : 2 * y + 2 ≤ 2 ^ y := by
  induction y with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 3
      · have : m = 2 := by omega
        subst this; decide
      · have h1 := ih (by omega)
        rw [Nat.pow_succ]
        omega

private theorem poly_lt_exp_threshold (A D : Nat) :
    ∃ U₀ : Nat, ∀ u : Nat, U₀ ≤ u → A * (u + 1) ^ D ≤ 2 ^ u := by
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨A, fun u hu => ?_⟩
    simp only [Nat.pow_zero, Nat.mul_one]
    exact le_trans hu (le_of_lt (Nat.lt_pow_self (by decide)))
  · have hD : 1 ≤ D := Nat.pos_of_ne_zero hD0
    let K₀ := (D + 1) ^ D
    refine ⟨max (6 * D) (2 * (A * K₀)), fun u hu => ?_⟩
    have hu6 : 6 * D ≤ u := le_trans (le_max_left _ _) hu
    have huA : 2 * (A * K₀) ≤ u := le_trans (le_max_right _ _) hu
    let q := u / D
    have hq6 : 6 ≤ q := (Nat.le_div_iff_mul_le hD).mpr hu6
    have hq_succ : u + 1 ≤ (D + 1) * (q + 1) := by
      have hlt := Nat.lt_mul_div_succ u hD
      have hle : D * (q + 1) ≤ (D + 1) * (q + 1) := Nat.mul_le_mul_right _ (Nat.le_succ D)
      change u < D * (q + 1) at hlt
      omega
    have hq_pow : q + 1 ≤ 2 ^ (q / 2) := by
      have hq2 : 3 ≤ q / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      have h2 := two_mul_add_two_le_pow hq2
      omega
    have hpow_u1 : (u + 1) ^ D ≤ K₀ * 2 ^ (u / 2) := by
      have h1 : (u + 1) ^ D ≤ ((D + 1) * (q + 1)) ^ D := Nat.pow_le_pow_left hq_succ D
      have h2 : (q + 1) ^ D ≤ (2 ^ (q / 2)) ^ D := Nat.pow_le_pow_left hq_pow D
      have h3 : (q / 2) * D ≤ u / 2 := by
        apply (Nat.le_div_iff_mul_le (by decide)).mpr
        have hqd : q * D ≤ u := Nat.div_mul_le_self u D
        have hq2d : (q / 2) * 2 ≤ q := Nat.div_mul_le_self q 2
        calc (q / 2) * D * 2 = ((q / 2) * 2) * D := by ring
          _ ≤ q * D := Nat.mul_le_mul_right D hq2d
          _ ≤ u := hqd
      calc (u + 1) ^ D ≤ ((D + 1) * (q + 1)) ^ D := h1
        _ = K₀ * (q + 1) ^ D := by rw [Nat.mul_pow]
        _ ≤ K₀ * (2 ^ (q / 2)) ^ D := Nat.mul_le_mul_left K₀ h2
        _ = K₀ * 2 ^ ((q / 2) * D) := by rw [← Nat.pow_mul]
        _ ≤ K₀ * 2 ^ (u / 2) := Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_right (by decide) h3)
    have hAK : A * K₀ ≤ 2 ^ (u - u / 2) := by
      have hsub : A * K₀ ≤ u - u / 2 := by omega
      exact le_trans hsub (le_of_lt (Nat.lt_pow_self (by decide)))
    calc A * (u + 1) ^ D ≤ A * (K₀ * 2 ^ (u / 2)) := Nat.mul_le_mul_left A hpow_u1
      _ = (A * K₀) * 2 ^ (u / 2) := by ring
      _ ≤ 2 ^ (u - u / 2) * 2 ^ (u / 2) := Nat.mul_le_mul_right _ hAK
      _ = 2 ^ ((u - u / 2) + u / 2) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ u := by rw [Nat.sub_add_cancel (Nat.div_le_self u 2)]

/-- Exponential threshold bounding `A * (L + 1) ^ D ≤ 2 ^ (Nat.sqrt L / 7)` for large `L`. -/
theorem poly_log_le_exp_sqrt_div7 (A D : Nat) :
    ∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → A * (L + 1) ^ D ≤ 2 ^ (Nat.sqrt L / 7) := by
  obtain ⟨U₀, hU₀⟩ := poly_lt_exp_threshold (A * 65 ^ D) (2 * D)
  refine ⟨(7 * (U₀ + 1)) ^ 2, fun L hL => ?_⟩
  let u := Nat.sqrt L / 7
  have hsq_ge : 7 * (U₀ + 1) ≤ Nat.sqrt L :=
    Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using hL)
  have hu_ge : U₀ ≤ u := by
    have h1 : U₀ + 1 ≤ u := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega
  have hL_lt : L + 1 ≤ (7 * (u + 1)) ^ 2 := by
    have hsq_lt : L < (Nat.sqrt L + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt L
      simpa [Nat.pow_two] using this
    have hsu : Nat.sqrt L + 1 ≤ 7 * (u + 1) := by omega
    have hsq2 : (Nat.sqrt L + 1) ^ 2 ≤ (7 * (u + 1)) ^ 2 := Nat.pow_le_pow_left hsu 2
    omega
  have hL1 : L + 1 ≤ 65 * (u + 1) ^ 2 := by
    calc L + 1 ≤ (7 * (u + 1)) ^ 2 := hL_lt
      _ = 49 * (u + 1) ^ 2 := by ring
      _ ≤ 65 * (u + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
  calc A * (L + 1) ^ D ≤ A * (65 * (u + 1) ^ 2) ^ D := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hL1 D)
    _ = (A * 65 ^ D) * (u + 1) ^ (2 * D) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    _ ≤ 2 ^ u := hU₀ u hu_ge

private theorem two_k_add_sqrt_div7_le_div {k L : Nat} (h9 : 9 * k ^ 2 ≤ 4 * L) :
    k * (2 * k + Nat.sqrt L / 7) ≤ L := by
  let r := Nat.sqrt L / 7
  have hr_sq : 49 * r ^ 2 ≤ L := by
    have h7 : 7 * r ≤ Nat.sqrt L := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ 7
    have hsq : Nat.sqrt L * Nat.sqrt L ≤ L := by rw [← Nat.pow_two]; exact Nat.sqrt_le' L
    calc 49 * r ^ 2 = (7 * r) * (7 * r) := by ring
      _ ≤ Nat.sqrt L * Nat.sqrt L := Nat.mul_le_mul h7 h7
      _ ≤ L := hsq
  have hk_sq : (9 : Int) * (k : Int) ^ 2 ≤ 4 * (L : Int) := by exact_mod_cast h9
  have hr_int : (49 : Int) * (r : Int) ^ 2 ≤ (L : Int) := by exact_mod_cast hr_sq
  have hcross : (84 : Int) * ((k : Int) * (r : Int)) ≤ 8 * (L : Int) := by
    nlinarith [sq_nonneg (3 * (k : Int) - 14 * (r : Int))]
  have hcomb : (63 : Int) * ((k : Int) * (2 * (k : Int) + (r : Int))) ≤ 63 * (L : Int) := by
    nlinarith
  have hres : (k : Int) * (2 * (k : Int) + (r : Int)) ≤ (L : Int) := by linarith
  exact_mod_cast hres

/-- Quantified exponential lower bound over `nTilde n k` beating any `A * n ^ d` polynomial
when `9 * k ^ 2 ≤ 4 * Nat.log 2 n` and `Nat.sqrt (Nat.log 2 n) / 7` dominates poly-log. -/
theorem ptr_lb_exceeds_poly {A d n k : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h9 : 9 * k ^ 2 ≤ 4 * Nat.log 2 n)
    (hL : let L := Nat.log 2 n
          4 * L ^ 4 * ((Nat.log 2 (3 * A + 1) + d + 9) * (L + 1) ^ 2) ≤ 2 ^ (Nat.sqrt L / 7)) :
    let n_t := nTilde n k
    let m := ptrBlockSize n_t k / 2 - 2
    2 * ((2 * n_t + 1) * (A * n ^ d)) ^ k ≤ 2 ^ ((m / k) / 4 ^ k) := by
  let L := Nat.log 2 n
  have hL_pos : 1 ≤ L := by
    have h4 : 9 * 1 ^ 2 ≤ 9 * k ^ 2 := Nat.mul_le_mul_left 9 (Nat.pow_pos hk)
    omega
  have hkn : k ≤ L := by
    have hk_sq : k ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left k hk
    omega
  let ℓ := L / k
  have h2k_r : 2 * k + Nat.sqrt L / 7 ≤ ℓ :=
    (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact two_k_add_sqrt_div7_le_div h9)
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hℓ_le : ℓ ≤ L := Nat.div_le_self L k
  let n_t := nTilde n k
  have hnt_eq : n_t = 2 ^ ℓ := by simp [n_t, nTilde, max_eq_right hk, ℓ, L]
  have hnt_le : n_t ≤ n := nTilde_le_self hn
  let B := 2 + L * (Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1))
  have hB3 : B + 3 ≤ (Nat.log 2 (3 * A + 1) + d + 9) * (L + 1) ^ 2 := by
    have h1 : 1 ≤ (L + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos L)
    have hL_le1 : L ≤ L + 1 := Nat.le_succ L
    calc B + 3 = 5 + L * (Nat.log 2 (3 * A + 1) + 1) + L * (d + 1) * (L + 1) := by
          dsimp only [B]; ring
      _ ≤ 5 * (L + 1) ^ 2 + (L + 1) * (Nat.log 2 (3 * A + 1) + 1) * (L + 1) +
            (L + 1) * (d + 1) * (L + 1) := by
          have ha : 5 ≤ 5 * (L + 1) ^ 2 := Nat.le_mul_of_pos_right 5 h1
          have hb : L * (Nat.log 2 (3 * A + 1) + 1) ≤ (L + 1) * (Nat.log 2 (3 * A + 1) + 1) * (L + 1) := by
            calc L * (Nat.log 2 (3 * A + 1) + 1) ≤ (L + 1) * (Nat.log 2 (3 * A + 1) + 1) :=
                  Nat.mul_le_mul_right _ hL_le1
              _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
          have hc : L * (d + 1) * (L + 1) ≤ (L + 1) * (d + 1) * (L + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL_le1)
          omega
      _ = (Nat.log 2 (3 * A + 1) + d + 7) * (L + 1) ^ 2 := by ring
      _ ≤ (Nat.log 2 (3 * A + 1) + d + 9) * (L + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  let D := k * (k + 1) * ℓ
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos hk (Nat.succ_pos k)) hℓ_pos
  have hD_le : D ≤ 2 * L ^ 3 := by
    have hk1 : k + 1 ≤ 2 * L := by omega
    calc D = k * (k + 1) * ℓ := rfl
      _ ≤ L * (2 * L) * L := Nat.mul_le_mul (Nat.mul_le_mul hkn hk1) hℓ_le
      _ = 2 * L ^ 3 := by ring
  have h2Dk : 2 * D * k ≤ 4 * L ^ 4 := by
    calc 2 * D * k ≤ 2 * (2 * L ^ 3) * L := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD_le) hkn
      _ = 4 * L ^ 4 := by ring
  have hnt_ge : (2 * D) * (k * 4 ^ k * (B + 3)) ≤ n_t := by
    have h4k_eq : 4 ^ k = 2 ^ (2 * k) := by
      calc 4 ^ k = (2 ^ 2) ^ k := rfl
        _ = 2 ^ (2 * k) := (Nat.pow_mul 2 2 k).symm
    have hpow : 4 ^ k * 2 ^ (Nat.sqrt L / 7) ≤ n_t := by
      rw [hnt_eq, h4k_eq, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) h2k_r
    have hL' : 4 * L ^ 4 * (B + 3) ≤ 2 ^ (Nat.sqrt L / 7) :=
      le_trans (Nat.mul_le_mul_left _ hB3) hL
    calc (2 * D) * (k * 4 ^ k * (B + 3)) = 4 ^ k * ((2 * D * k) * (B + 3)) := by ring
      _ ≤ 4 ^ k * (4 * L ^ 4 * (B + 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2Dk)
      _ ≤ 4 ^ k * 2 ^ (Nat.sqrt L / 7) := Nat.mul_le_mul_left _ hL'
      _ ≤ n_t := hpow
  have hu_ge : k * 4 ^ k * (B + 3) ≤ n_t / (2 * D) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * D)).mpr (by rw [Nat.mul_comm]; exact hnt_ge)
  have hm_ge : k * 4 ^ k * B ≤ ptrBlockSize n_t k / 2 - 2 := by
    have hlog_nt : Nat.log 2 n_t = ℓ := by rw [hnt_eq, Nat.log_pow (by decide)]
    have hdiv : ptrBlockSize n_t k / 2 = n_t / (2 * D) := by
      unfold ptrBlockSize D
      rw [hlog_nt, Nat.div_div_eq_div_mul, Nat.mul_comm (k * (k + 1) * ℓ) 2]
    have hk4 : 2 ≤ k * 4 ^ k * 3 := by
      have h4p : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) 4
      calc 2 ≤ 1 * 4 * 3 := by decide
        _ ≤ k * 4 ^ k * 3 := Nat.mul_le_mul_right 3 (Nat.mul_le_mul hk h4p)
    rw [hdiv]
    rw [Nat.mul_add] at hu_ge
    omega
  have hB_exp : B ≤ (ptrBlockSize n_t k / 2 - 2) / k / 4 ^ k := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos hk (Nat.pow_pos (by decide)))).mpr
      (by rw [Nat.mul_comm]; exact hm_ge)
  have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have h3A_le : 3 * A ≤ 2 ^ (Nat.log 2 (3 * A + 1) + 1) :=
    le_trans (Nat.le_succ _) (le_of_lt (Nat.lt_pow_succ_log_self (by decide) (3 * A + 1)))
  have hbase : (2 * n_t + 1) * (A * n ^ d) ≤ 2 ^ (Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1)) := by
    have h2nt1 : 2 * n_t + 1 ≤ 3 * n := by omega
    calc (2 * n_t + 1) * (A * n ^ d) ≤ (3 * n) * (A * n ^ d) := Nat.mul_le_mul_right _ h2nt1
      _ = (3 * A) * n ^ (d + 1) := by rw [Nat.pow_succ]; ring
      _ ≤ 2 ^ (Nat.log 2 (3 * A + 1) + 1) * (2 ^ (L + 1)) ^ (d + 1) :=
        Nat.mul_le_mul h3A_le (Nat.pow_le_pow_left (le_of_lt hn_lt) (d + 1))
      _ = 2 ^ (Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1)) := by
        rw [← Nat.pow_mul, Nat.mul_comm (L + 1) (d + 1), ← Nat.pow_add]
  have hrhs : 2 * ((2 * n_t + 1) * (A * n ^ d)) ^ k ≤ 2 ^ B := by
    have hpow_k : ((2 * n_t + 1) * (A * n ^ d)) ^ k ≤
        (2 ^ (Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1))) ^ k := Nat.pow_le_pow_left hbase k
    have hk_mono : (2 ^ (Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1))) ^ k ≤
        (2 ^ (Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1))) ^ L :=
      Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hkn
    calc 2 * ((2 * n_t + 1) * (A * n ^ d)) ^ k
        ≤ 2 * 2 ^ ((Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1)) * L) := by
          have h1 := le_trans hpow_k hk_mono
          rw [← Nat.pow_mul] at h1
          exact Nat.mul_le_mul_left 2 h1
      _ ≤ 2 ^ (1 + L * (Nat.log 2 (3 * A + 1) + 1 + (d + 1) * (L + 1))) := by
          rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm L]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by dsimp only [B]; omega)
  exact le_trans hrhs (Nat.pow_le_pow_right (by decide) hB_exp)

/-- Walk-rank monotonicity and node-uniqueness (`Nodup` on node indices) in any `DetBP n`. -/
theorem detBP_walk_nodes_nodup {n : Nat} (P : DetBP n) :
    ∀ {u v : Nat} {p : List (Nat × Fin n × Bool)}, P.Walk u v p →
      (p.map Prod.fst).Nodup ∧ (∀ s ∈ p, P.rank u ≤ P.rank s.1 ∧ s.1 < P.nodes.length) ∧
      (∀ s ∈ p, P.rank s.1 < P.rank v)
  | _, _, [], _ => ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | _, _, t :: rest, hw => by
      rcases hw with ⟨rfl, hu, lo, hi, hbr, hrest⟩
      have ih := detBP_walk_nodes_nodup P hrest
      have hrk := P.rank_lt t.1 hu t.2.1 lo hi hbr
      have hstep : P.rank t.1 < P.rank (if t.2.2 then hi else lo) := by
        cases t.2.2 <;> [exact hrk.1; exact hrk.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih.1⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨s, hs, hst⟩
        have hle := (ih.2.1 s hs).1
        rw [hst] at hle
        exact absurd (lt_of_lt_of_le hstep hle) (Nat.lt_irrefl _)
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨le_rfl, hu⟩
        · exact ⟨le_of_lt (lt_of_lt_of_le hstep (ih.2.1 s hs').1), (ih.2.1 s hs').2⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact lt_of_lt_of_le hstep (Nat.le_trans (Nat.le_add_right _ _) hrest.rank_le)
        · exact ih.2.2 s hs'

/-- Single-node constant `SyntacticROBP n` returning `b`. -/
def constROBP (n : Nat) (b : Bool) : SyntacticROBP n where
  toDetBP :=
    { nodes := [.sink b]
      start := 0
      start_lt := by simp
      children_lt := fun u hu _ _ _ hnd => by
        have : u = 0 := by simpa using hu
        subst this
        cases hnd
      rank := fun _ => 0
      rank_lt := fun u hu _ _ _ hnd => by
        have : u = 0 := by simpa using hu
        subst this
        cases hnd }
  readOnce v p hw := by
    cases p with
    | nil => simp
    | cons s rest =>
        rcases hw with ⟨_, _, _, _, hbr, _⟩
        cases hbr

/-- Size, evaluation, and OBDD specification for `constROBP`. -/
theorem constROBP_spec (n : Nat) (b : Bool) :
    (constROBP n b).size = 1 ∧ (∀ x, (constROBP n b).eval x = b) ∧
    (constROBP n b).toDetBP.IsOBDD (Equiv.refl (Fin n)) := by
  refine ⟨rfl, fun x => (constROBP n b).toDetBP.evalFrom_sink x (by simp [constROBP]) rfl, ?_⟩
  intro u hu v lo hi hnd
  have : u = 0 := by simpa [constROBP] using hu
  subst this
  cases hnd

/-- Split a sum over `Fin (k + 1)` into the first `k` indices via `Fin.castSucc` plus `Fin.last k`. -/
theorem sum_fin_succ_cast {M : Type*} [AddCommMonoid M] {k : Nat} (f : Fin (k + 1) → M) :
    (∑ i : Fin (k + 1), f i) = (∑ i : Fin k, f i.castSucc) + f (Fin.last k) := by
  conv_lhs => rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (Fin.last k)), add_comm]
  congr 1
  symm
  refine Finset.sum_nbij (Fin.castSucc (n := k)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _; simp [Finset.mem_erase, Fin.ext_iff, Fin.last, Fin.castSucc, Nat.ne_of_lt i.isLt]
  · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := k + 1)) h)
  · intro j hj
    have hne : j.1 ≠ k := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
    exact ⟨⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hne⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Size bound helper when appending one constant size-`1` branch to a `k`-branch program. -/
theorem mono_branches_size_le {n k A d : Nat} (hn : 1 ≤ n)
    (b0 : Fin k → SyntacticROBP n) (lastB : SyntacticROBP n)
    (hlast : lastB.size = 1) (hPsz : 1 + ∑ i : Fin k, (b0 i).size ≤ A * n ^ d) :
    1 + ∑ i : Fin (k + 1), (if hi : i.1 < k then b0 ⟨i.1, hi⟩ else lastB).size ≤ (A + 1) * n ^ d := by
  rw [sum_fin_succ_cast]
  have hfront : (∑ i : Fin k, (if hi : i.castSucc.1 < k then b0 ⟨i.castSucc.1, hi⟩ else lastB).size) =
      ∑ i : Fin k, (b0 i).size :=
    Finset.sum_congr rfl fun i _ => by simp [Fin.castSucc, i.isLt]
  have hl : (if hi : (Fin.last k).1 < k then b0 ⟨(Fin.last k).1, hi⟩ else lastB).size = 1 := by
    simp [hlast]
  rw [hfront, hl]
  have h1 : 1 ≤ n ^ d := Nat.pow_pos hn
  rw [Nat.add_mul, Nat.one_mul]
  omega

end BPVariablePadding

end PNP.SavickySielingFullDegSensitiveLBTheorem
