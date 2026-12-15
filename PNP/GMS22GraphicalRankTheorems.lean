/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GMS22GenRankMatrixSpaceCore
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# GMS22 Graphical Generalized Rank Theorems and Sharpness Counterexamples

This module formalizes the core structural theorems of Alexander Guterman, Roy Meshulam, and
Igor Spiridonov, *Maximal generalized rank in graphical matrix spaces* (*Israel J. Math.*
**256**:297–309, 2023, `doi:10.1007/s11856-023-2508-6`, `arXiv:2212.11193v1`), over arbitrary
fields `F` and arbitrary nonvanishing permutation weight sequences `ω`:

1. **König Bipartite Duality (`Section 1`):**
   - `bipartiteMatchingNum_le_cover` and `koenig_bipartite_duality`, proved via Hall's marriage
     theorem (`Fintype.all_card_le_filter_rel_iff_exists_injective`) on a minimum-weight vertex
     subset.
2. **Bipartite Graphical Matrix Spaces and Generalized Flanders Inequality (`Section 2`):**
   - `gms22_claim_2_1`: `maxGenRank ω (bipartiteMatSpace F B) = bipartiteMatchingNum B` over every
     field `F` and every `NonvanishingWeight ω`.
   - `gms22_prop_2_2`: `bipartiteMatchingNum (leadingLexSet S) ≤ maxGenRank ω S` via Alon's
     Combinatorial Nullstellensatz (`d_j = 1 < 2 ≤ |F|`).
   - `gms22_thm_1_5` and `gms22_cor_1_6`: exact bipartite subgraph extremality in `M_B(F)` and
     the rectangular/square generalized Flanders bound `dim S ≤ k * n`.
3. **Permanent-Rank Flanders Equality, Threshold Repair, and Negative Controls (`Section 3`):**
   - `gms22_prop_3_1`: guarded row/column strip rigidity for `M_{k+1}(F)` when `2 ≤ k` and
     `(2 : F) ≠ 0`.
   - `gms22_thm_1_7`: repaired permanent-rank Flanders equality characterization over `(2 : F) ≠ 0`
     for all `(k, n)` with `k ≤ n` and `(k ≠ 1 ∨ n ≠ 2)`.
   - `gms22_negative_control_prop_3_1_k_eq_1` (`W_{(1,1)}` in `M_2(F)`) and
     `gms22_negative_control_zmod2_dim3_perRank1` (`dim = 3, ρ_1 = 1` over `ZMod 2`).
4. **Alternating Graphical Spaces, Erdős–Gallai Bound, and Remarks (`Section 4`):**
   - `gms22_claim_4_1`: `maxGenRank (sgnWeight F) (altGraphMatSpace F E) = 2 * graphMatchingNum E`
     over every field `F` via principal alternating submatrices and Pfaffians.
   - `gms22_thm_4_2`: `2 * graphMatchingNum (leadingLexGraph U) ≤ maxGenRank (sgnWeight F) U`.
   - `erdos_gallai_matching_bound`, `gms22_thm_1_8`, and `gms22_rem_1_9`: elementary Erdős–Gallai
     extremal edge theorem, graphical alternating extremality, and sharpness witnesses.
-/

set_option autoImplicit false

namespace PNP.GMS22GraphicalRankTheorems

open scoped BigOperators Matrix
open PNP.Meshulam17PfaffianNullstellensatzCore
open PNP.GMS22GenRankMatrixSpaceCore

/-! ## Section 1: König Bipartite Matching–Vertex Cover Duality -/

section KoenigDuality

private noncomputable def bipNbrs {m n : ℕ} (B : Fin m → Fin n → Prop)
    (S : Finset (Fin m)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ i ∈ S, B i j

private noncomputable def coverObjective {m n : ℕ} (B : Fin m → Fin n → Prop)
    (S : Finset (Fin m)) : ℕ :=
  (m - S.card) + (bipNbrs B S).card

/-- Every bipartite matching has cardinality at most the size of any bipartite vertex cover. -/
theorem bipartiteMatchingNum_le_cover {m n : ℕ} {B : Fin m → Fin n → Prop}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hcov : IsBipartiteVertexCover B I J) :
    bipartiteMatchingNum B ≤ I.card + J.card := by
  classical
  unfold bipartiteMatchingNum
  refine Finset.sup_le fun M hM => ?_
  have hmatch : IsBipartiteMatching B M := (Finset.mem_filter.mp hM).2
  let f : M → I ⊕ J := fun e =>
    if hi : e.1.1 ∈ I then Sum.inl ⟨e.1.1, hi⟩
    else Sum.inr ⟨e.1.2, (hcov e.1.1 e.1.2 (hmatch.1 e.1 e.2)).resolve_left hi⟩
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    by_contra hne
    have hne' : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    have hpair := hmatch.2 e₁.1 e₁.2 e₂.1 e₂.2 hne'
    dsimp [f] at heq
    split_ifs at heq with h1 h2 h2
    · exact hpair.1 (congrArg (fun x => x.1) (Sum.inl.inj heq))
    · exact hpair.2 (congrArg (fun x => x.1) (Sum.inr.inj heq))
  have hcard := Fintype.card_le_of_injective f hfinj
  simpa only [Fintype.card_coe, Fintype.card_sum] using hcard

/-- **König's Bipartite Theorem (`koenig_bipartite_duality`):**
Every bipartite relation `B ⊆ [m] × [n]` admits a vertex cover `(I, J)` whose size equals the
maximum bipartite matching number `bipartiteMatchingNum B`. -/
theorem koenig_bipartite_duality {m n : ℕ} (B : Fin m → Fin n → Prop) :
    ∃ (I : Finset (Fin m)) (J : Finset (Fin n)),
      IsBipartiteVertexCover B I J ∧ I.card + J.card = bipartiteMatchingNum B := by
  classical
  obtain ⟨S₀, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Finset (Fin m))) (coverObjective B)
      Finset.univ_nonempty
  let I : Finset (Fin m) := Finset.univ \ S₀
  let J : Finset (Fin n) := bipNbrs B S₀
  have hcov : IsBipartiteVertexCover B I J := by
    intro i j hij
    by_cases hi : i ∈ S₀
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hij⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
  have hIcard : I.card = m - S₀.card := by
    have hs := Finset.card_sdiff_of_subset (Finset.subset_univ S₀)
    simpa [I, Fintype.card_fin] using hs
  have hobj0 : I.card + J.card = coverObjective B S₀ := by
    rw [hIcard]; rfl
  let r₁ : I → {j : Fin n // j ∉ J} → Prop := fun a b => B a.1 b.1
  have hHall₁ : ∀ (A : Finset I),
      A.card ≤ (Finset.univ.filter fun b : {j : Fin n // j ∉ J} => ∃ a ∈ A, r₁ a b).card := by
    intro A
    let Am : Finset (Fin m) := A.image Subtype.val
    let S₁ : Finset (Fin m) := S₀ ∪ Am
    have hdisj : Disjoint S₀ Am := Finset.disjoint_left.mpr fun x hxS hxAm => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxAm
      exact (Finset.mem_sdiff.mp a.2).2 hxS
    have hAm_card : Am.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hS1_card : S₁.card = S₀.card + A.card := by
      rw [Finset.card_union_of_disjoint hdisj, hAm_card]
    have hS1_le : S₁.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S₁
    let Nsub : Finset {j : Fin n // j ∉ J} :=
      Finset.univ.filter fun b => ∃ a ∈ A, r₁ a b
    have hN1_sub : bipNbrs B S₁ ⊆ J ∪ Nsub.image Subtype.val := by
      intro j hj
      obtain ⟨i, hiS1, hij⟩ := (Finset.mem_filter.mp hj).2
      rcases Finset.mem_union.mp hiS1 with hiS0 | hiAm
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS0, hij⟩)
      · by_cases hjJ : j ∈ J
        · exact Finset.mem_union_left _ hjJ
        · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hiAm
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨j, hjJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, hij⟩, rfl⟩)
    have hN1_card : (bipNbrs B S₁).card ≤ J.card + Nsub.card := by
      calc (bipNbrs B S₁).card
          ≤ (J ∪ Nsub.image Subtype.val).card := Finset.card_le_card hN1_sub
        _ ≤ J.card + (Nsub.image Subtype.val).card := Finset.card_union_le _ _
        _ = J.card + Nsub.card := by
            rw [Finset.card_image_of_injective Nsub Subtype.val_injective]
    have hNsub_eq : (Finset.univ.filter fun b => ∃ a ∈ A, r₁ a b) = Nsub := rfl
    have hAm_le : S₀.card + A.card ≤ m := hS1_card ▸ hS1_le
    have hm1 : m - (S₀.card + A.card) + (S₀.card + A.card) = m := Nat.sub_add_cancel hAm_le
    have hm0 : m - S₀.card + S₀.card = m := Nat.sub_add_cancel (by omega)
    have hobj_le := hmin S₁ (Finset.mem_univ _)
    dsimp only [coverObjective] at hobj_le
    change (m - S₀.card) + J.card ≤ (m - S₁.card) + (bipNbrs B S₁).card at hobj_le
    rw [hS1_card] at hobj_le
    rw [hNsub_eq]
    omega
  obtain ⟨f₁, hf₁_inj, hf₁_rel⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective r₁).mp hHall₁
  let r₂ : J → S₀ → Prop := fun b a => B a.1 b.1
  have hHall₂ : ∀ (T : Finset J),
      T.card ≤ (Finset.univ.filter fun a : S₀ => ∃ b ∈ T, r₂ b a).card := by
    intro T
    let filt : Finset S₀ := Finset.univ.filter fun a => ∃ b ∈ T, r₂ b a
    let ST : Finset (Fin m) := filt.image Subtype.val
    let S₁ : Finset (Fin m) := S₀ \ ST
    have hST_sub : ST ⊆ S₀ := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.2
    have hST_card : ST.card = filt.card := Finset.card_image_of_injective filt Subtype.val_injective
    have hS0_le : S₀.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ S₀
    have hS1_card : S₁.card = S₀.card - filt.card := by
      rw [Finset.card_sdiff_of_subset hST_sub, hST_card]
    have hfilt_le : filt.card ≤ S₀.card := by
      calc filt.card = ST.card := hST_card.symm
        _ ≤ S₀.card := Finset.card_le_card hST_sub
    have hN1_sub : bipNbrs B S₁ ⊆ J \ T.image Subtype.val := by
      intro j hj
      obtain ⟨i, hiS1, hij⟩ := (Finset.mem_filter.mp hj).2
      have hiS0 : i ∈ S₀ := (Finset.mem_sdiff.mp hiS1).1
      have hiST : i ∉ ST := (Finset.mem_sdiff.mp hiS1).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS0, hij⟩, ?_⟩
      intro hjT
      obtain ⟨b, hbT, rfl⟩ := Finset.mem_image.mp hjT
      exact hiST (Finset.mem_image.mpr
        ⟨⟨i, hiS0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbT, hij⟩, rfl⟩)
    have hT_sub : T.image Subtype.val ⊆ J := by
      intro j hj
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      exact b.2
    have hT_card : (T.image Subtype.val).card = T.card :=
      Finset.card_image_of_injective T Subtype.val_injective
    have hN1_card : (bipNbrs B S₁).card ≤ J.card - T.card := by
      calc (bipNbrs B S₁).card
          ≤ (J \ T.image Subtype.val).card := Finset.card_le_card hN1_sub
        _ = J.card - T.card := by rw [Finset.card_sdiff_of_subset hT_sub, hT_card]
    have hT_le : T.card ≤ J.card := by
      rw [← hT_card]; exact Finset.card_le_card hT_sub
    have hfilt_eq : (Finset.univ.filter fun a : S₀ => ∃ b ∈ T, r₂ b a) = filt := rfl
    have hm1 : m - (S₀.card - filt.card) + (S₀.card - filt.card) = m :=
      Nat.sub_add_cancel (le_trans (Nat.sub_le _ _) hS0_le)
    have hm0 : m - S₀.card + S₀.card = m := Nat.sub_add_cancel hS0_le
    have hsf : S₀.card - filt.card + filt.card = S₀.card := Nat.sub_add_cancel hfilt_le
    have hjc : J.card - T.card + T.card = J.card := Nat.sub_add_cancel hT_le
    have hobj_le := hmin S₁ (Finset.mem_univ _)
    dsimp only [coverObjective] at hobj_le
    change (m - S₀.card) + J.card ≤ (m - S₁.card) + (bipNbrs B S₁).card at hobj_le
    rw [hS1_card] at hobj_le
    rw [hfilt_eq]
    omega
  obtain ⟨f₂, hf₂_inj, hf₂_rel⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective r₂).mp hHall₂
  let M₁ : Finset (Fin m × Fin n) := Finset.univ.image fun a : I => (a.1, (f₁ a).1)
  let M₂ : Finset (Fin m × Fin n) := Finset.univ.image fun b : J => ((f₂ b).1, b.1)
  have hM1_inj : Function.Injective (fun a : I => (a.1, (f₁ a).1)) := fun _ _ h =>
    Subtype.ext (Prod.ext_iff.mp h).1
  have hM2_inj : Function.Injective (fun b : J => ((f₂ b).1, b.1)) := fun _ _ h =>
    Subtype.ext (Prod.ext_iff.mp h).2
  have hM_disj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hp2
    have hi : (f₂ b).1 = a.1 := (Prod.ext_iff.mp h).1
    exact (Finset.mem_sdiff.mp a.2).2 (hi ▸ (f₂ b).2)
  let M : Finset (Fin m × Fin n) := M₁ ∪ M₂
  have hM_match : IsBipartiteMatching B M := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he1
        exact hf₁_rel a
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he2
        exact hf₂_rel b
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
      · obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h2
        have ha : a₁ ≠ a₂ := fun h => hne (congrArg (fun a : I => (a.1, (f₁ a).1)) h)
        exact ⟨fun h => ha (Subtype.ext h), fun h => ha (hf₁_inj (Subtype.ext h))⟩
      · obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨fun h => (Finset.mem_sdiff.mp a₁.2).2 (by dsimp at h; exact h ▸ (f₂ b₂).2),
          fun h => (f₁ a₁).2 (by dsimp at h; exact h ▸ b₂.2)⟩
      · obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨fun h => (Finset.mem_sdiff.mp a₂.2).2 (by dsimp at h; exact h.symm ▸ (f₂ b₁).2),
          fun h => (f₁ a₂).2 (by dsimp at h; exact h.symm ▸ b₁.2)⟩
      · obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp h2
        have hb : b₁ ≠ b₂ := fun h => hne (congrArg (fun b : J => ((f₂ b).1, b.1)) h)
        exact ⟨fun h => hb (hf₂_inj (Subtype.ext h)), fun h => hb (Subtype.ext h)⟩
  have hM_card : M.card = I.card + J.card := by
    rw [Finset.card_union_of_disjoint hM_disj, Finset.card_image_of_injective _ hM1_inj,
      Finset.card_image_of_injective _ hM2_inj]
    simp only [Finset.card_univ, Fintype.card_coe]
  have hle : I.card + J.card ≤ bipartiteMatchingNum B := by
    rw [← hM_card]
    unfold bipartiteMatchingNum
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_match⟩)
  exact ⟨I, J, hcov, le_antisymm (bipartiteMatchingNum_le_cover hcov) hle |>.symm⟩

end KoenigDuality

/-! ## Section 2: Generalized Rank in Graphical Spaces and Generalized Flanders Bounds -/

section GraphicalGenRankBounds

/-- **GMS22 Claim 2.1 (`gms22_claim_2_1`):**
Over every field `F` and for every nonvanishing weight sequence `ω`, the maximal `ω`-rank on the
bipartite graphical matrix space `M_B(F)` equals the bipartite matching number `ν(B)`. -/
theorem gms22_claim_2_1 {m n : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    (hω : NonvanishingWeight ω) (B : Fin m → Fin n → Prop) :
    maxGenRank ω (bipartiteMatSpace F B) = bipartiteMatchingNum B := by
  classical
  apply le_antisymm
  · obtain ⟨I, J, hcov, hIJ⟩ := koenig_bipartite_duality B
    rw [maxGenRank_le_iff]
    intro A hA
    rw [genRank_le_iff]
    intro r hr R C hR hC
    unfold schurFunc
    refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
    have hex : ∃ i : Fin r, (R.orderIsoOfFin hR i).1 ∉ I ∧ (C.orderIsoOfFin hC (σ i)).1 ∉ J := by
      by_contra hnone
      push Not at hnone
      let S₁ : Finset (Fin r) := Finset.univ.filter fun i => (R.orderIsoOfFin hR i).1 ∈ I
      let S₂ : Finset (Fin r) := Finset.univ.filter fun i => (R.orderIsoOfFin hR i).1 ∉ I
      have hcard1 : S₁.card ≤ I.card := by
        let g : S₁ → I := fun i => ⟨(R.orderIsoOfFin hR i.1).1, (Finset.mem_filter.mp i.2).2⟩
        have hginj : Function.Injective g := fun a b h => by
          have ha : (R.orderIsoOfFin hR a.1) = R.orderIsoOfFin hR b.1 :=
            Subtype.ext (congrArg (fun x : I => x.1) h)
          exact Subtype.ext ((R.orderIsoOfFin hR).injective ha)
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
      have hcard2 : S₂.card ≤ J.card := by
        let g : S₂ → J := fun i =>
          ⟨(C.orderIsoOfFin hC (σ i.1)).1,
            hnone i.1 (Finset.mem_filter.mp i.2).2⟩
        have hginj : Function.Injective g := fun a b h => by
          have hc : C.orderIsoOfFin hC (σ a.1) = C.orderIsoOfFin hC (σ b.1) :=
            Subtype.ext (congrArg (fun x : J => x.1) h)
          exact Subtype.ext (σ.injective ((C.orderIsoOfFin hC).injective hc))
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (p := fun i => (R.orderIsoOfFin hR i).1 ∈ I)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      change S₁.card + S₂.card = r at hsum
      omega
    obtain ⟨i, hiI, hiJ⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change A (R.orderIsoOfFin hR i).1 (C.orderIsoOfFin hC (σ i)).1 = 0
    by_contra hnz
    rcases hcov _ _ (hA _ _ hnz) with h | h
    · exact hiI h
    · exact hiJ h
  · have hne : (Finset.univ.filter (IsBipartiteMatching B)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter (IsBipartiteMatching B)) Finset.card hne
    have hM : IsBipartiteMatching B M := (Finset.mem_filter.mp hM_mem).2
    have hnu : bipartiteMatchingNum B = M.card := by
      unfold bipartiteMatchingNum
      exact le_antisymm (Finset.sup_le fun N hN => hM_max N hN)
        (Finset.le_sup (f := Finset.card) hM_mem)
    rw [hnu]
    by_cases hM0 : M.card = 0
    · rw [hM0]; exact Nat.zero_le _
    · have hMpos : 1 ≤ M.card := Nat.pos_of_ne_zero hM0
      let R : Finset (Fin m) := M.image Prod.fst
      let C : Finset (Fin n) := M.image Prod.snd
      have hR_inj : Set.InjOn Prod.fst (M : Set (Fin m × Fin n)) := fun a ha b hb heq => by
        by_contra hne
        exact (hM.2 a ha b hb hne).1 heq
      have hC_inj : Set.InjOn Prod.snd (M : Set (Fin m × Fin n)) := fun a ha b hb heq => by
        by_contra hne
        exact (hM.2 a ha b hb hne).2 heq
      have hR : R.card = M.card := Finset.card_image_of_injOn hR_inj
      have hC : C.card = M.card := Finset.card_image_of_injOn hC_inj
      let A : Matrix (Fin m) (Fin n) F := Matrix.of fun i j => if (i, j) ∈ M then 1 else 0
      have hAS : A ∈ bipartiteMatSpace F B := fun i j hij => by
        dsimp [A] at hij
        split_ifs at hij with hmem
        · exact hM.1 (i, j) hmem
        · exact absurd rfl hij
      let rMap : Fin M.card ≃ R := (R.orderIsoOfFin hR).toEquiv
      let cMap : Fin M.card ≃ C := (C.orderIsoOfFin hC).toEquiv
      let rowToEdge : Fin M.card → M := fun i =>
        let p := Classical.choose (Finset.mem_image.mp (rMap i).2)
        ⟨p, (Classical.choose_spec (Finset.mem_image.mp (rMap i).2)).1⟩
      have hrowToEdge_fst : ∀ i, (rowToEdge i).1.1 = (rMap i).1 := fun i =>
        (Classical.choose_spec (Finset.mem_image.mp (rMap i).2)).2
      have hrowToEdge_inj : Function.Injective rowToEdge := fun a b h => by
        apply rMap.injective; apply Subtype.ext
        rw [← hrowToEdge_fst a, ← hrowToEdge_fst b, congrArg (fun x : M => x.1.1) h]
      let f : Fin M.card → Fin M.card := fun i =>
        cMap.symm ⟨(rowToEdge i).1.2, Finset.mem_image.mpr ⟨(rowToEdge i).1, (rowToEdge i).2, rfl⟩⟩
      have hf_inj : Function.Injective f := fun a b h => by
        have h2 : (rowToEdge a).1.2 = (rowToEdge b).1.2 :=
          congrArg (fun x : C => x.1) (cMap.symm.injective h)
        by_contra hne
        have he := (hM.2 (rowToEdge a).1 (rowToEdge a).2 (rowToEdge b).1 (rowToEdge b).2
          (fun h' => hne (hrowToEdge_inj (Subtype.ext h')))).2
        exact he h2
      let σ₀ : Equiv.Perm (Fin M.card) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hσ₀_mem : ∀ i, ((rMap i).1, (cMap (σ₀ i)).1) ∈ M := fun i => by
        have h1 : (rMap i).1 = (rowToEdge i).1.1 := (hrowToEdge_fst i).symm
        have h2 : (cMap (σ₀ i)).1 = (rowToEdge i).1.2 := by
          change (cMap (f i)).1 = (rowToEdge i).1.2
          simp [f]
        rw [h1, h2, Prod.mk.eta]
        exact (rowToEdge i).2
      have hsub_val : schurFunc (ω M.card) (submatrixOrdered A R C hR hC) = ω M.card σ₀ := by
        unfold schurFunc
        rw [Finset.sum_eq_single σ₀]
        · have hprod : (∏ i : Fin M.card, submatrixOrdered A R C hR hC i (σ₀ i)) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            change A (rMap i).1 (cMap (σ₀ i)).1 = 1
            simp [A, hσ₀_mem i]
          rw [hprod, mul_one]
        · intro σ _ hne
          have hex : ∃ i, σ i ≠ σ₀ i := by
            by_contra h
            push Not at h
            exact hne (Equiv.ext h)
          obtain ⟨i, hi⟩ := hex
          have hnot : ((rMap i).1, (cMap (σ i)).1) ∉ M := by
            intro hmem
            have hcol : (cMap (σ i)).1 = (cMap (σ₀ i)).1 := by
              by_contra hne2
              have heq_edge : ((rMap i).1, (cMap (σ i)).1) ≠ ((rMap i).1, (cMap (σ₀ i)).1) :=
                fun h => hne2 (Prod.ext_iff.mp h).2
              exact (hM.2 _ hmem _ (hσ₀_mem i) heq_edge).1 rfl
            exact hi (cMap.injective (Subtype.ext hcol))
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
          change A (rMap i).1 (cMap (σ i)).1 = 0
          simp [A, hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hne0 : schurFunc (ω M.card) (submatrixOrdered A R C hR hC) ≠ 0 := by
        rw [hsub_val]; exact hω M.card σ₀
      exact le_trans (le_genRank_of_submatrixOrdered ω hMpos R C hR hC hne0)
        (genRank_le_maxGenRank ω hAS)

private theorem mvPoly_monomial_prod {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (g : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (MvPolynomial.monomial (g i) (1 : R))) =
      MvPolynomial.monomial (∑ i ∈ s, g i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem mvPoly_totalDegree_submatrix_entry {r m n : ℕ} {F : Type*} [Field F]
    (A : Fin r → Matrix (Fin m) (Fin n) F) (α : Fin r ↪o Fin m) (β : Fin r ↪o Fin n)
    (i j : Fin r) :
    ((∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) F) •
        ((A k).map MvPolynomial.C : Matrix (Fin m) (Fin n) (MvPolynomial (Fin r) F))) (α i) (β j)).totalDegree ≤ 1 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, add_zero]

private theorem perm_id_of_forall_le {r : ℕ} (φ : Equiv.Perm (Fin r))
    (hle : ∀ i : Fin r, (φ i).1 ≤ i.1) : φ = 1 := by
  have hsum : ∑ i : Fin r, (φ i).1 = ∑ i : Fin r, i.1 :=
    Equiv.sum_comp φ Fin.val
  have heq_val : ∀ i : Fin r, (φ i).1 = i.1 := fun i => by
    have hfin := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin r)))
      (fun j _ => hle j) |>.mp hsum
    exact hfin i (Finset.mem_univ i)
  ext i
  exact heq_val i

/-- **GMS22 Proposition 2.2 (`gms22_prop_2_2`):**
Over every field `F` and for every nonvanishing weight sequence `ω`, every bipartite matching `M`
inside the leading lexicographic support `leadingLexSet S` has `M.card ≤ maxGenRank ω S`. -/
theorem gms22_prop_2_2 {m n : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    (hω : NonvanishingWeight ω) (S : Submodule F (Matrix (Fin m) (Fin n) F))
    (M : Finset (Fin m × Fin n))
    (hM : IsBipartiteMatching (fun i j => (i, j) ∈ leadingLexSet S) M) :
    M.card ≤ maxGenRank ω S := by
  classical
  by_cases hM0 : M.card = 0
  · rw [hM0]; exact Nat.zero_le _
  have hMpos : 1 ≤ M.card := Nat.pos_of_ne_zero hM0
  let r := M.card
  let R : Finset (Fin m) := M.image Prod.fst
  let C : Finset (Fin n) := M.image Prod.snd
  have hR_inj : Set.InjOn Prod.fst (M : Set (Fin m × Fin n)) := fun a ha b hb heq => by
    by_contra hne; exact (hM.2 a ha b hb hne).1 heq
  have hC_inj : Set.InjOn Prod.snd (M : Set (Fin m × Fin n)) := fun a ha b hb heq => by
    by_contra hne; exact (hM.2 a ha b hb hne).2 heq
  have hR : R.card = r := Finset.card_image_of_injOn hR_inj
  have hC : C.card = r := Finset.card_image_of_injOn hC_inj
  let α : Fin r ↪o Fin m :=
    (R.orderIsoOfFin hR).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let β : Fin r ↪o Fin n :=
    (C.orderIsoOfFin hC).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let rowEdge : Fin r → M := fun i =>
    let p := Classical.choose (Finset.mem_image.mp (R.orderIsoOfFin hR i).2)
    ⟨p, (Classical.choose_spec (Finset.mem_image.mp (R.orderIsoOfFin hR i).2)).1⟩
  have hrowEdge_fst : ∀ i, (rowEdge i).1.1 = α i := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (R.orderIsoOfFin hR i).2)).2
  let colOf : Fin r → Fin n := fun i => (rowEdge i).1.2
  have hcol_mem : ∀ i, (α i, colOf i) ∈ M := fun i => by
    have hmk : (α i, colOf i) = (rowEdge i).1 := by
      apply Prod.ext
      · exact (hrowEdge_fst i).symm
      · rfl
    rw [hmk]; exact (rowEdge i).2
  let π₀ : Equiv.Perm (Fin r) := by
    let g : Fin r → Fin r := fun i =>
      (C.orderIsoOfFin hC).symm ⟨colOf i, Finset.mem_image.mpr ⟨(α i, colOf i), hcol_mem i, rfl⟩⟩
    have hginj : Function.Injective g := fun a b h => by
      have hcol : colOf a = colOf b :=
        congrArg Subtype.val ((C.orderIsoOfFin hC).symm.injective h)
      by_contra hne
      have heq := (hM.2 _ (hcol_mem a) _ (hcol_mem b)
        (fun he => hne (α.injective (Prod.ext_iff.mp he).1))).2
      exact heq hcol
    exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hpi₀ : ∀ i, β (π₀ i) = colOf i := fun i => by
    change ((C.orderIsoOfFin hC) ((C.orderIsoOfFin hC).symm ⟨colOf i, _⟩)).1 = colOf i
    simp
  have hmemLex : ∀ i : Fin r, (α i, colOf i) ∈ leadingLexSet S := fun i =>
    hM.1 _ (hcol_mem i)
  let A : Fin r → Matrix (Fin m) (Fin n) F := fun k =>
    Classical.choose (mem_leadingLexSet.mp (hmemLex k))
  have hAS : ∀ k, A k ∈ S := fun k =>
    Classical.choose (Classical.choose_spec (mem_leadingLexSet.mp (hmemLex k)))
  have hA0 : ∀ k, A k ≠ 0 := fun k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (mem_leadingLexSet.mp (hmemLex k))))
  have hApos : ∀ k, leadingLexPos (A k) (hA0 k) = (α k, colOf k) := fun k =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (mem_leadingLexSet.mp (hmemLex k))))
  let P : Matrix (Fin m) (Fin n) (MvPolynomial (Fin r) F) :=
    ∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) F) •
      ((A k).map MvPolynomial.C : Matrix (Fin m) (Fin n) (MvPolynomial (Fin r) F))
  let f : MvPolynomial (Fin r) F :=
    schurFunc (fun σ => MvPolynomial.C (ω r σ)) (submatrixEmb P α β)
  have hdeg : f.totalDegree ≤ ∑ _ : Fin r, (1 : ℕ) := by
    unfold f schurFunc
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun σ _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) (Finset.sum_le_sum fun i _ => ?_)
    exact mvPoly_totalDegree_submatrix_entry A α β i (σ i)
  let m₁ : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have hm1_apply : ∀ k : Fin r, m₁ k = 1 := fun k => rfl
  have hcoeff : f.coeff m₁ = ω r π₀ * ∏ i : Fin r, A i (α i) (colOf i) := by
    have hP_entry : ∀ i j, submatrixEmb P α β i j =
        ∑ k : Fin r, MvPolynomial.C (A k (α i) (β j)) * MvPolynomial.X k := fun i j => by
      change (∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) F) •
        ((A k).map MvPolynomial.C : Matrix (Fin m) (Fin n) (MvPolynomial (Fin r) F)))
        (α i) (β j) = _
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hterm : ∀ σ : Equiv.Perm (Fin r),
        (∏ i : Fin r, submatrixEmb P α β i (σ i)).coeff m₁ =
          if σ = π₀ then ∏ i : Fin r, A i (α i) (colOf i) else 0 := fun σ => by
      simp_rw [hP_entry]
      rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
      have hphi : ∀ φ : Fin r → Fin r,
          (∏ i : Fin r, MvPolynomial.C (A (φ i) (α i) (β (σ i))) * MvPolynomial.X (φ i)).coeff m₁ =
            if φ = id ∧ σ = π₀ then ∏ i : Fin r, A i (α i) (colOf i) else 0 := fun φ => by
        rw [Finset.prod_mul_distrib]
        have hXprod : (∏ i : Fin r, (MvPolynomial.X (φ i) : MvPolynomial (Fin r) F)) =
            MvPolynomial.monomial (∑ i : Fin r, Finsupp.single (φ i) 1) 1 := by
          simpa [MvPolynomial.X] using
            mvPoly_monomial_prod Finset.univ (fun i => Finsupp.single (φ i) 1)
        have hCprod : (∏ i : Fin r, (MvPolynomial.C (A (φ i) (α i) (β (σ i))) :
            MvPolynomial (Fin r) F)) = MvPolynomial.C (∏ i : Fin r, A (φ i) (α i) (β (σ i))) :=
          (map_prod MvPolynomial.C _ _).symm
        rw [hCprod, hXprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        split_ifs with heq hcond hcond
        · rcases hcond with ⟨rfl, rfl⟩
          simp [hpi₀]
        · have hbij : Function.Bijective φ := by
            have hinj : Function.Injective φ := fun x y hxy => by
              by_contra hne
              have hx : (∑ i : Fin r, Finsupp.single (φ i) 1) (φ x) = 1 := by
                rw [heq, hm1_apply]
              have hge : 2 ≤ ∑ i : Fin r, (Finsupp.single (φ i) 1) (φ x) := by
                have h2 : ∑ i ∈ ({x, y} : Finset (Fin r)), (Finsupp.single (φ i) 1) (φ x) = 2 := by
                  rw [Finset.sum_pair hne]; simp [hxy]
                rw [← h2]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
              rw [Finset.sum_apply'] at hx; omega
            exact Finite.injective_iff_bijective.mp hinj
          let eφ : Equiv.Perm (Fin r) := Equiv.ofBijective φ hbij
          by_cases hnz : (∏ i : Fin r, A (φ i) (α i) (β (σ i))) = 0
          · rw [hnz, zero_mul]
          · exfalso
            have hall_nz : ∀ i : Fin r, A (φ i) (α i) (β (σ i)) ≠ 0 :=
              fun i => Finset.prod_ne_zero_iff.mp hnz i (Finset.mem_univ i)
            have hle_phi : ∀ i : Fin r, (eφ i).1 ≤ i.1 := by
              intro i
              have hlex := leadingLexPos_le (A (φ i)) (hA0 (φ i)) (hall_nz i)
              rw [hApos (φ i)] at hlex
              have hrow : α (φ i) ≤ α i := by
                rcases hlex with hlt | ⟨heq, _⟩
                · exact le_of_lt hlt
                · exact le_of_eq heq
              exact α.le_iff_le.mp hrow
            have he1 : eφ = 1 := perm_id_of_forall_le eφ hle_phi
            have hphi_id : φ = id := funext fun i => by
              change eφ i = i
              rw [he1]; rfl
            have hle_sig : ∀ i : Fin r, (π₀ i).1 ≤ (σ i).1 := by
              intro i
              have hi_nz : A i (α i) (β (σ i)) ≠ 0 := by
                have := hall_nz i; rwa [hphi_id] at this
              have hlex := leadingLexPos_le (A i) (hA0 i) hi_nz
              rw [hApos i] at hlex
              have hcol : colOf i ≤ β (σ i) := by
                rcases hlex with hlt | ⟨_, hle⟩
                · exact absurd hlt (lt_irrefl _)
                · exact hle
              rw [← hpi₀ i] at hcol
              exact β.le_iff_le.mp hcol
            have hsum_eq : ∑ i : Fin r, (π₀ i).1 = ∑ i : Fin r, (σ i).1 :=
              (Equiv.sum_comp π₀ Fin.val).trans (Equiv.sum_comp σ Fin.val).symm
            have hsig_eq : σ = π₀ := Equiv.ext fun i => by
              have hfin := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin r)))
                (fun j _ => hle_sig j)).mp hsum_eq i (Finset.mem_univ i)
              exact Fin.ext hfin.symm
            exact hcond ⟨hphi_id, hsig_eq⟩
        · exfalso
          apply heq
          rcases hcond with ⟨rfl, _⟩
          ext k
          rw [Finset.sum_apply', hm1_apply]
          change (∑ i : Fin r, Finsupp.single i 1 k) = 1
          rw [Finset.sum_eq_single k (fun i _ hne => by simp [hne])
            (fun hk => absurd (Finset.mem_univ _) hk)]
          simp
        · simp
      rw [Finset.sum_congr rfl (fun φ _ => hphi φ)]
      split_ifs with hσ
      · subst hσ
        rw [Finset.sum_eq_single id
          (fun φ _ hne => by simp [hne])
          (fun hid => absurd (Finset.mem_univ _) hid)]
        simp
      · exact Finset.sum_eq_zero fun φ _ => by simp [hσ]
    unfold f schurFunc
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul, hterm]
    rw [Finset.sum_eq_single π₀ (fun σ _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hcoeff_nz : f.coeff m₁ ≠ 0 := by
    rw [hcoeff]
    refine mul_ne_zero (hω r π₀) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    have := leadingLexPos_ne_zero (A i) (hA0 i)
    rwa [hApos i] at this
  obtain ⟨S₀, hS0⟩ := hasAtLeastCard_two_of_field F
  obtain ⟨x, _, hx_ne⟩ := alon_combinatorial_nullstellensatz f (fun _ => 1) hdeg hcoeff_nz
    (fun _ => S₀) (fun _ => by omega)
  let A₀ : Matrix (Fin m) (Fin n) F := ∑ k : Fin r, x k • A k
  have hA0_mem : A₀ ∈ S := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hAS k)
  have heval_eq : MvPolynomial.eval x f = schurFunc (ω r) (submatrixOrdered A₀ R C hR hC) := by
    have hev_sub : (submatrixEmb P α β).map (MvPolynomial.eval x) = submatrixOrdered A₀ R C hR hC := by
      ext i j
      simp only [submatrixEmb, submatrixOrdered, Matrix.map_apply, Matrix.submatrix_apply, P, A₀,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, α, β]
      rfl
    unfold f
    rw [← schurFunc_map (MvPolynomial.eval x) (fun σ => MvPolynomial.C (ω r σ)) (submatrixEmb P α β),
      hev_sub]
    simp
  have hne_minor : schurFunc (ω r) (submatrixOrdered A₀ R C hR hC) ≠ 0 := by
    rwa [← heval_eq]
  exact le_trans (le_genRank_of_submatrixOrdered ω hMpos R C hR hC hne_minor)
    (genRank_le_maxGenRank ω hA0_mem)

/-- Matching number of the leading lexicographic support of `S` never exceeds `maxGenRank ω S`. -/
theorem bipartiteMatchingNum_leadingLexSet_le_maxGenRank {m n : ℕ} {F : Type*} [Field F]
    (ω : WeightSeq F) (hω : NonvanishingWeight ω)
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) :
    bipartiteMatchingNum (fun i j => (i, j) ∈ leadingLexSet S) ≤ maxGenRank ω S := by
  classical
  unfold bipartiteMatchingNum
  refine Finset.sup_le fun M hM => ?_
  exact gms22_prop_2_2 ω hω S M (Finset.mem_filter.mp hM).2

/-- **GMS22 Theorem 1.5 (`gms22_thm_1_5`):**
For every bipartite relation `B ⊆ [m] × [n]` and `k : ℕ`, the maximal dimension of a subspace
`W ≤ M_B(F)` satisfying `maxGenRank ω W ≤ k` equals the maximum cardinality of a subgraph
`B' ⊆ B` with `ν(B') ≤ k`, over every field `F` and every nonvanishing weight `ω`. -/
theorem gms22_thm_1_5 {m n k : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    (hω : NonvanishingWeight ω) (B : Fin m → Fin n → Prop) [DecidableRel B] :
    (∀ W : Submodule F (Matrix (Fin m) (Fin n) F),
      W ≤ bipartiteMatSpace F B → maxGenRank ω W ≤ k →
      ∃ B' ⊆ Finset.univ.filter (fun p : Fin m × Fin n => B p.1 p.2),
        bipartiteMatchingNum (fun i j => (i, j) ∈ B') ≤ k ∧ Module.finrank F W = B'.card) ∧
    (∀ B' ⊆ Finset.univ.filter (fun p : Fin m × Fin n => B p.1 p.2),
      bipartiteMatchingNum (fun i j => (i, j) ∈ B') ≤ k →
      ∃ W : Submodule F (Matrix (Fin m) (Fin n) F),
        W ≤ bipartiteMatSpace F B ∧ maxGenRank ω W ≤ k ∧ Module.finrank F W = B'.card) := by
  constructor
  · intro W hWB hrk
    refine ⟨leadingLexSet W, ?_, ?_, (leadingLexSet_card_eq_finrank W).symm⟩
    · intro p hp
      obtain ⟨A, hAW, hA0, rfl⟩ := mem_leadingLexSet.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hWB hAW _ _ (leadingLexPos_ne_zero A hA0)⟩
    · exact le_trans (bipartiteMatchingNum_leadingLexSet_le_maxGenRank ω hω W) hrk
  · intro B' hB' hnu
    refine ⟨bipartiteMatSpace F fun i j => (i, j) ∈ B', ?_, ?_, ?_⟩
    · intro A hA i j hij
      exact (Finset.mem_filter.mp (hB' (hA i j hij))).2
    · rw [gms22_claim_2_1 ω hω]
      exact hnu
    · obtain ⟨L, hLcard, hLiff⟩ :=
        leadingLexSet_bipartiteMatSpace F (fun i j => (i, j) ∈ B')
      have hLB' : L = B' := Finset.ext hLiff
      rw [← hLcard, hLB']

private theorem finrank_le_mul_of_bipartiteMatchingNum_le {m n k : ℕ}
    {B : Fin m → Fin n → Prop} (hmn : m ≤ n) (hnu : bipartiteMatchingNum B ≤ k)
    (L : Finset (Fin m × Fin n)) (hL : ∀ p ∈ L, B p.1 p.2) :
    L.card ≤ k * n := by
  classical
  obtain ⟨I, J, hcov, hIJ⟩ := koenig_bipartite_duality B
  have hIJk : I.card + J.card ≤ k := hIJ ▸ hnu
  let Rstrip : Finset (Fin m × Fin n) := I ×ˢ Finset.univ
  let Cstrip : Finset (Fin m × Fin n) := Finset.univ ×ˢ J
  have hsub : L ⊆ Rstrip ∪ Cstrip := by
    intro p hp
    rcases hcov p.1 p.2 (hL p hp) with hi | hj
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩)
  have hinter : Rstrip ∩ Cstrip = I ×ˢ J := by
    ext p; simp [Rstrip, Cstrip]
  have hunion : (Rstrip ∪ Cstrip).card + (I ×ˢ J).card =
      I.card * n + m * J.card := by
    rw [← hinter, Finset.card_union_add_card_inter]
    simp [Rstrip, Cstrip, Finset.card_product, Fintype.card_fin]
  have hL_le : L.card + I.card * J.card ≤ I.card * n + m * J.card := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product] at hunion
    omega
  have hmJ : m * J.card ≤ n * J.card := Nat.mul_le_mul_right J.card hmn
  have hmul : (I.card + J.card) * n ≤ k * n := Nat.mul_le_mul_right n hIJk
  nlinarith

/-- **GMS22 Corollary 1.6 (`gms22_cor_1_6`):**
Generalized Flanders inequality over arbitrary fields `F` and arbitrary nonvanishing weight
sequences `ω`: if `m ≤ n` and `S ≤ M_{m, n}(F)` satisfies `maxGenRank ω S ≤ k`, then
`Module.finrank F S ≤ k * n`. In particular, for `S ≤ M_n(F)` with permanental rank at most
`k` (`ω = trivWeight F`), `dim S ≤ k * n`. -/
theorem gms22_cor_1_6 {m n k : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    (hω : NonvanishingWeight ω) (hmn : m ≤ n)
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) (hrk : maxGenRank ω S ≤ k) :
    Module.finrank F S ≤ k * n := by
  rw [← leadingLexSet_card_eq_finrank S]
  exact finrank_le_mul_of_bipartiteMatchingNum_le hmn
    (le_trans (bipartiteMatchingNum_leadingLexSet_le_maxGenRank ω hω S) hrk)
    (leadingLexSet S) (fun _ hp => hp)

end GraphicalGenRankBounds

/-! ## Section 3: Permanent-Rank Flanders Equality, Threshold Repair, and Negative Controls -/

section PermFlandersEquality

/-- Subspace `M_{I × [n]}(F)` of `n × n` matrices supported on rows in `I`. -/
def rowStripSpace {n : ℕ} (F : Type*) [Field F] (I : Finset (Fin n)) :
    Submodule F (Matrix (Fin n) (Fin n) F) :=
  bipartiteMatSpace F fun i _ => i ∈ I

/-- Subspace `M_{[n] × J}(F)` of `n × n` matrices supported on columns in `J`. -/
def colStripSpace {n : ℕ} (F : Type*) [Field F] (J : Finset (Fin n)) :
    Submodule F (Matrix (Fin n) (Fin n) F) :=
  bipartiteMatSpace F fun _ j => j ∈ J

/-- Dimension of `rowStripSpace F I` equals `I.card * n`. -/
theorem finrank_rowStripSpace {n : ℕ} (F : Type*) [Field F] (I : Finset (Fin n)) :
    Module.finrank F (rowStripSpace F I) = I.card * n := by
  classical
  obtain ⟨L, hLcard, hLiff⟩ := leadingLexSet_bipartiteMatSpace F (fun (i _ : Fin n) => i ∈ I)
  have hLeq : L = I ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext p; simp [hLiff]
  unfold rowStripSpace
  rw [← hLcard, hLeq, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Dimension of `colStripSpace F J` equals `J.card * n`. -/
theorem finrank_colStripSpace {n : ℕ} (F : Type*) [Field F] (J : Finset (Fin n)) :
    Module.finrank F (colStripSpace F J) = J.card * n := by
  classical
  obtain ⟨L, hLcard, hLiff⟩ := leadingLexSet_bipartiteMatSpace F (fun (_ j : Fin n) => j ∈ J)
  have hLeq : L = (Finset.univ : Finset (Fin n)) ×ˢ J := by
    ext p; simp [hLiff]
  unfold colStripSpace
  rw [← hLcard, hLeq, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

private def evalSub {n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin n) (Fin n) F))
    (L : Finset (Fin n × Fin n)) : S →ₗ[F] (L → F) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalSub_bijective_of_leadingLexSet_eq {n : ℕ} {F : Type*} [Field F]
    {S : Submodule F (Matrix (Fin n) (Fin n) F)} {L : Finset (Fin n × Fin n)}
    (hL : leadingLexSet S = L) :
    Function.Bijective (evalSub S L) := by
  have hinj : Function.Injective (evalSub S L) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨A, hAS⟩ hker
    apply Subtype.ext
    by_contra hA0
    have hp : leadingLexPos A hA0 ∈ L := hL ▸ mem_leadingLexSet.mpr ⟨A, hAS, hA0, rfl⟩
    have h0 : evalSub S L ⟨A, hAS⟩ ⟨leadingLexPos A hA0, hp⟩ = 0 :=
      congrFun (LinearMap.mem_ker.mp hker) ⟨leadingLexPos A hA0, hp⟩
    exact leadingLexPos_ne_zero A hA0 h0
  have hdim : Module.finrank F S = Module.finrank F (L → F) := by
    rw [← leadingLexSet_card_eq_finrank S, hL, Module.finrank_pi, Fintype.card_coe]
  have hrg : LinearMap.range (evalSub S L) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top
      ((LinearMap.finrank_range_of_inj hinj).trans (hdim.trans (finrank_top F (L → F)).symm))
  exact ⟨hinj, LinearMap.range_eq_top.mp hrg⟩

private theorem schurFunc_triv_eq_zero_of_maxGenRank_le {n k r : ℕ} {F : Type*} [Field F]
    {S : Submodule F (Matrix (Fin n) (Fin n) F)}
    (hrk : maxGenRank (trivWeight F) S ≤ k) (hr : k < r)
    {A : Matrix (Fin n) (Fin n) F} (hA : A ∈ S)
    (R C : Finset (Fin n)) (hR : R.card = r) (hC : C.card = r) :
    schurFunc (trivWeight F r) (submatrixOrdered A R C hR hC) = 0 :=
  (genRank_le_iff (trivWeight F) A).mp (le_trans (genRank_le_maxGenRank (trivWeight F) hA) hrk)
    r hr R C hR hC

private theorem perm_insert_unique_cols {m : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin m) (Fin m) F) (S : Finset (Fin m)) {r₀ c₀ : Fin m}
    (hr₀ : r₀ ∉ S) (hS : insert r₀ S = Finset.univ)
    (g : Fin m → Fin m)
    (hg_inj : Set.InjOn g (S : Set (Fin m)))
    (hg_ne : ∀ i ∈ S, g i ≠ c₀)
    (hzero : ∀ i ∈ S, ∀ j : Fin m, j ≠ g i → A i j = 0) :
    schurFunc (trivWeight F m) A = A r₀ c₀ * ∏ i ∈ S, A i (g i) := by
  classical
  let f : Fin m → Fin m := fun i => if i ∈ S then g i else c₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · dsimp [f] at hab
      simp only [ha, hb, ↓reduceIte] at hab
      exact hg_inj ha hb hab
    · exfalso
      dsimp [f] at hab
      simp only [ha, hb, ↓reduceIte] at hab
      exact hg_ne a ha hab
    · exfalso
      dsimp [f] at hab
      simp only [ha, hb, ↓reduceIte] at hab
      exact hg_ne b hb hab.symm
    · have ha' : a = r₀ := (Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ a)).resolve_right ha
      have hb' : b = r₀ := (Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ b)).resolve_right hb
      exact ha'.trans hb'.symm
  let σ₀ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ₀_S : ∀ i ∈ S, σ₀ i = g i := fun i hi => by
    change (if i ∈ S then g i else c₀) = g i; simp [hi]
  have hσ₀_r : σ₀ r₀ = c₀ := by
    change (if r₀ ∈ S then g r₀ else c₀) = c₀; simp [hr₀]
  unfold schurFunc trivWeight
  simp only [one_mul]
  rw [Finset.sum_eq_single σ₀]
  · rw [← hS, Finset.prod_insert hr₀, hσ₀_r]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hσ₀_S i hi]
  · intro σ _ hne
    have hex : ∃ i : Fin m, σ i ≠ σ₀ i := by
      by_contra h
      push Not at h
      exact hne (Equiv.ext h)
    have hexS : ∃ i ∈ S, σ i ≠ g i := by
      by_contra hall
      push Not at hall
      apply hne
      refine Equiv.ext fun x => ?_
      by_cases hx : x ∈ S
      · rw [hσ₀_S x hx]; exact hall x hx
      · have hxr : x = r₀ := (Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ x)).resolve_right hx
        rw [hxr, hσ₀_r]
        have hin : σ.symm c₀ = r₀ ∨ σ.symm c₀ ∈ S :=
          Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ (σ.symm c₀))
        rcases hin with h | h
        · exact ((Equiv.symm_apply_eq σ).mp h).symm
        · exact absurd (by rw [← hall _ h]; exact σ.apply_symm_apply c₀) (hg_ne _ h)
    obtain ⟨i, hiS, hne_i⟩ := hexS
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i hiS (σ i) hne_i)
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem perm_insert_two_choice_cols {m : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin m) (Fin m) F) (S' : Finset (Fin m)) {i₀ r₀ u₀ v₀ : Fin m}
    (hi₀S' : i₀ ∉ S') (hr₀S' : r₀ ∉ S') (hir : i₀ ≠ r₀) (huv : u₀ ≠ v₀)
    (hS : insert r₀ (insert i₀ S') = Finset.univ)
    (g : Fin m → Fin m)
    (hg_inj : Set.InjOn g (S' : Set (Fin m)))
    (hg_ne_u : ∀ i ∈ S', g i ≠ u₀) (hg_ne_v : ∀ i ∈ S', g i ≠ v₀)
    (hzero_S' : ∀ i ∈ S', ∀ j : Fin m, j ≠ g i → A i j = 0)
    (hzero_i0 : ∀ j : Fin m, j ≠ u₀ → j ≠ v₀ → A i₀ j = 0) :
    schurFunc (trivWeight F m) A =
      (A i₀ u₀ * A r₀ v₀ + A i₀ v₀ * A r₀ u₀) * ∏ i ∈ S', A i (g i) := by
  classical
  let f₁ : Fin m → Fin m := fun x => if x ∈ S' then g x else if x = i₀ then u₀ else v₀
  have hf1_inj : Function.Injective f₁ := by
    intro a b hab
    by_cases ha : a ∈ S' <;> by_cases hb : b ∈ S'
    · simp only [f₁, ha, hb, ↓reduceIte] at hab; exact hg_inj ha hb hab
    · exfalso; simp only [f₁, ha, hb, ↓reduceIte] at hab
      split_ifs at hab
      · exact hg_ne_u a ha hab
      · exact hg_ne_v a ha hab
    · exfalso; simp only [f₁, ha, hb, ↓reduceIte] at hab
      split_ifs at hab
      · exact hg_ne_u b hb hab.symm
      · exact hg_ne_v b hb hab.symm
    · have ha' : a = r₀ ∨ a = i₀ :=
        (Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ a)).imp id
          fun h => (Finset.mem_insert.mp h).resolve_right ha
      have hb' : b = r₀ ∨ b = i₀ :=
        (Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ b)).imp id
          fun h => (Finset.mem_insert.mp h).resolve_right hb
      simp only [f₁, ha, hb, ↓reduceIte] at hab
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · simp only [hir.symm, ↓reduceIte] at hab; exact absurd hab.symm huv
      · simp only [hir.symm, ↓reduceIte] at hab; exact absurd hab huv
      · rfl
  let σ₁ : Equiv.Perm (Fin m) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf1_inj)
  let σ₂ : Equiv.Perm (Fin m) := σ₁ * Equiv.swap i₀ r₀
  have hσ₁_S' : ∀ i ∈ S', σ₁ i = g i := fun i hi => by
    change f₁ i = g i; simp [f₁, hi]
  have hσ₁_i0 : σ₁ i₀ = u₀ := by change f₁ i₀ = u₀; simp [f₁, hi₀S']
  have hσ₁_r0 : σ₁ r₀ = v₀ := by change f₁ r₀ = v₀; simp [f₁, hr₀S', hir.symm]
  have hσ₂_S' : ∀ i ∈ S', σ₂ i = g i := fun i hi => by
    have hne1 : i ≠ i₀ := fun h => hi₀S' (h ▸ hi)
    have hne2 : i ≠ r₀ := fun h => hr₀S' (h ▸ hi)
    simp only [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact hσ₁_S' i hi
  have hσ₂_i0 : σ₂ i₀ = v₀ := by
    simp only [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσ₁_r0]
  have hσ₂_r0 : σ₂ r₀ = u₀ := by
    simp only [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hσ₁_i0]
  have hσ_ne : σ₁ ≠ σ₂ := fun h => huv (by
    have := Equiv.congr_fun h i₀
    rwa [hσ₁_i0, hσ₂_i0] at this)
  unfold schurFunc trivWeight
  simp only [one_mul]
  have hsplit : ∀ σ : Equiv.Perm (Fin m), σ ≠ σ₁ → σ ≠ σ₂ →
      (∏ i : Fin m, A i (σ i)) = 0 := by
    intro σ h1 h2
    by_cases hS' : ∀ i ∈ S', σ i = g i
    · by_cases hi0 : σ i₀ = u₀ ∨ σ i₀ = v₀
      · have hs_u : σ.symm u₀ = r₀ ∨ σ.symm u₀ = i₀ := by
          have := Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ (σ.symm u₀))
          refine this.imp id fun h => (Finset.mem_insert.mp h).resolve_right fun hmem => ?_
          exact hg_ne_u _ hmem (by rw [← hS' _ hmem]; exact σ.apply_symm_apply u₀)
        have hs_v : σ.symm v₀ = r₀ ∨ σ.symm v₀ = i₀ := by
          have := Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ (σ.symm v₀))
          refine this.imp id fun h => (Finset.mem_insert.mp h).resolve_right fun hmem => ?_
          exact hg_ne_v _ hmem (by rw [← hS' _ hmem]; exact σ.apply_symm_apply v₀)
        have hr0_in : σ r₀ = u₀ ∨ σ r₀ = v₀ := by
          rcases hs_u with hu | hu
          · left; exact ((Equiv.symm_apply_eq σ).mp hu).symm
          · right
            rcases hs_v with hv | hv
            · exact ((Equiv.symm_apply_eq σ).mp hv).symm
            · have heq := ((Equiv.symm_apply_eq σ).mp hu).trans
                ((Equiv.symm_apply_eq σ).mp hv).symm
              exact absurd heq huv
        exfalso
        rcases hi0 with hi | hi <;> rcases hr0_in with hr | hr
        · exact absurd (hi.trans hr.symm) (fun heq => hir (σ.injective heq))
        · apply h1; refine Equiv.ext fun x => ?_
          by_cases hx : x ∈ S'
          · rw [hS' x hx, hσ₁_S' x hx]
          · rcases (Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ x)).imp id
              fun h => (Finset.mem_insert.mp h).resolve_right hx with rfl | rfl
            · exact hr.trans hσ₁_r0.symm
            · exact hi.trans hσ₁_i0.symm
        · apply h2; refine Equiv.ext fun x => ?_
          by_cases hx : x ∈ S'
          · rw [hS' x hx, hσ₂_S' x hx]
          · rcases (Finset.mem_insert.mp (hS.symm ▸ Finset.mem_univ x)).imp id
              fun h => (Finset.mem_insert.mp h).resolve_right hx with rfl | rfl
            · exact hr.trans hσ₂_r0.symm
            · exact hi.trans hσ₂_i0.symm
        · exact absurd (hi.trans hr.symm) (fun heq => hir (σ.injective heq))
      · push Not at hi0
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hzero_i0 (σ i₀) hi0.1 hi0.2)
    · push Not at hS'
      obtain ⟨i, hiS', hne⟩ := hS'
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero_S' i hiS' (σ i) hne)
  rw [Finset.sum_eq_add σ₁ σ₂ hσ_ne (fun σ _ ⟨h1, h2⟩ => hsplit σ h1 h2)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  have hprod1 : (∏ i : Fin m, A i (σ₁ i)) = A i₀ u₀ * A r₀ v₀ * ∏ i ∈ S', A i (g i) := by
    rw [← hS, Finset.prod_insert (by simp [hr₀S', hir.symm]), Finset.prod_insert hi₀S',
      hσ₁_r0, hσ₁_i0]
    have hcongr : (∏ i ∈ S', A i (σ₁ i)) = ∏ i ∈ S', A i (g i) :=
      Finset.prod_congr rfl fun i hi => by rw [hσ₁_S' i hi]
    rw [hcongr]; ring
  have hprod2 : (∏ i : Fin m, A i (σ₂ i)) = A i₀ v₀ * A r₀ u₀ * ∏ i ∈ S', A i (g i) := by
    rw [← hS, Finset.prod_insert (by simp [hr₀S', hir.symm]), Finset.prod_insert hi₀S',
      hσ₂_r0, hσ₂_i0]
    have hcongr : (∏ i ∈ S', A i (σ₂ i)) = ∏ i ∈ S', A i (g i) :=
      Finset.prod_congr rfl fun i hi => by rw [hσ₂_S' i hi]
    rw [hcongr]; ring
  rw [hprod1, hprod2]; ring

private theorem rowExtBasis_vanishes_outside {n k : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (S : Submodule F (Matrix (Fin n) (Fin n) F))
    (hrk : maxGenRank (trivWeight F) S ≤ k)
    (I : Finset (Fin n)) (hI : I.card = k) (hkn : k < n) (hk1 : k = 1 → k < n → 3 ≤ n)
    (hbij : Function.Bijective (evalSub S (I ×ˢ (Finset.univ : Finset (Fin n))))) :
    S ≤ rowStripSpace F I := by
  classical
  let L : Finset (Fin n × Fin n) := I ×ˢ (Finset.univ : Finset (Fin n))
  let E : L → S := fun p => Classical.choose (hbij.2 fun q => if q = p then 1 else 0)
  have hE_spec : ∀ p q : L, (E p).1 q.1.1 q.1.2 = if q = p then 1 else 0 := fun p q =>
    congrFun (Classical.choose_spec (hbij.2 fun r => if r = p then 1 else 0)) q
  let Etilde : Fin n → Fin n → S := fun i j =>
    if hi : i ∈ I then E ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩⟩
    else ⟨0, S.zero_mem⟩
  have hEtilde_row : ∀ {i} (_ : i ∈ I) (j : Fin n) {i'} (_ : i' ∈ I) (c : Fin n),
      (Etilde i j).1 i' c = if i' = i ∧ c = j then 1 else 0 := by
    intro i hi j i' hi' c
    dsimp [Etilde]
    simp only [hi, ↓reduceDIte]
    have hval := hE_spec ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩⟩
      ⟨(i', c), Finset.mem_product.mpr ⟨hi', Finset.mem_univ _⟩⟩
    simpa [Subtype.ext_iff, Prod.ext_iff] using hval
  have hvanish_row_ext : ∀ (r : Fin n) (_ : r ∉ I),
      ∀ {i₀} (_ : i₀ ∈ I) (u c : Fin n), c ≠ u → (Etilde i₀ u).1 r c = 0 := by
    intro r hrI i₀ hi₀ u c hcu
    by_cases hk0 : k = 0
    · subst hk0
      have hIe : I = ∅ := Finset.card_eq_zero.mp hI
      rw [hIe] at hi₀; exact False.elim (Finset.notMem_empty _ hi₀)
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let R : Finset (Fin n) := insert r I
    have hR : R.card = k + 1 := by rw [Finset.card_insert_of_notMem hrI, hI]
    let rMap := R.orderIsoOfFin hR
    let S_rows : Finset (Fin (k + 1)) :=
      Finset.univ.image fun i : I => rMap.symm ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    let rIdx : Fin (k + 1) := rMap.symm ⟨r, Finset.mem_insert_self r I⟩
    have hrIdx_not : rIdx ∉ S_rows := fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have heq : i.1 = r := congrArg Subtype.val (rMap.symm.injective hi)
      exact hrI (heq ▸ i.2)
    have hR_cover : insert rIdx S_rows = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      have hinj_S : Function.Injective (fun i : I => rMap.symm ⟨i.1, Finset.mem_insert_of_mem i.2⟩) :=
        fun a b h => Subtype.ext (congrArg (fun x : ↥R => x.1) (rMap.symm.injective h))
      have hS_card : S_rows.card = k := by
        dsimp only [S_rows]
        rw [Finset.card_image_of_injective _ hinj_S, Finset.card_univ, Fintype.card_coe, hI]
      rw [Finset.card_insert_of_notMem hrIdx_not, hS_card, Finset.card_univ, Fintype.card_fin]
    have hrIdx_val : (rMap rIdx).1 = r := by simp [rIdx]
    have havail : (Finset.univ \ ({u, c} : Finset (Fin n))).card ≥ (I.erase i₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hcu.symm, Finset.card_erase_of_mem hi₀, hI]
      omega
    obtain ⟨J₀, hJ0_sub, hJ0_card⟩ := Finset.exists_subset_card_eq havail
    let iso : ↥(I.erase i₀) ≃ ↥J₀ :=
      (I.erase i₀).equivFinOfCardEq hJ0_card.symm |>.trans J₀.equivFin.symm
    let τ : Fin n → Fin n := fun i =>
      if hi : i ∈ I.erase i₀ then (iso ⟨i, hi⟩).1 else u
    have hτ_inj : Set.InjOn τ ((I.erase i₀) : Set (Fin n)) := fun a ha b hb hab => by
      have ha' : a ∈ I.erase i₀ := Finset.mem_coe.mp ha
      have hb' : b ∈ I.erase i₀ := Finset.mem_coe.mp hb
      simp only [τ, ha', hb', ↓reduceDIte] at hab
      exact congrArg Subtype.val (iso.injective (Subtype.ext hab))
    have hτ_neu : ∀ i ∈ I.erase i₀, τ i ≠ u := fun i hi heq => by
      simp only [τ, hi, ↓reduceDIte] at heq
      have hmem := (Finset.mem_sdiff.mp (hJ0_sub (iso ⟨i, hi⟩).2)).2
      rw [heq] at hmem
      exact hmem (by simp)
    have hτ_nec : ∀ i ∈ I.erase i₀, τ i ≠ c := fun i hi heq => by
      simp only [τ, hi, ↓reduceDIte] at heq
      have hmem := (Finset.mem_sdiff.mp (hJ0_sub (iso ⟨i, hi⟩).2)).2
      rw [heq] at hmem
      exact hmem (by simp)
    let g : Fin n → Fin n := fun i => if i = i₀ then u else τ i
    have hg_inj : Set.InjOn g (I : Set (Fin n)) := fun a ha b hb hab => by
      by_cases ha0 : a = i₀ <;> by_cases hb0 : b = i₀
      · exact ha0.trans hb0.symm
      · exfalso; simp only [g, ha0, hb0, ↓reduceIte] at hab
        exact hτ_neu b (Finset.mem_erase.mpr ⟨hb0, hb⟩) hab.symm
      · exfalso; simp only [g, ha0, hb0, ↓reduceIte] at hab
        exact hτ_neu a (Finset.mem_erase.mpr ⟨ha0, ha⟩) hab
      · exact hτ_inj (Finset.mem_erase.mpr ⟨ha0, ha⟩) (Finset.mem_erase.mpr ⟨hb0, hb⟩)
          (by simpa [g, ha0, hb0] using hab)
    have hg_ne : ∀ i ∈ I, g i ≠ c := fun i hi heq => by
      by_cases hi0' : i = i₀
      · simp only [g, hi0', ↓reduceIte] at heq; exact hcu heq.symm
      · exact hτ_nec i (Finset.mem_erase.mpr ⟨hi0', hi⟩) (by simpa [g, hi0'] using heq)
    have hBt : ∀ (t : F), t ≠ 0 →
        (Etilde i₀ u + t • ∑ i ∈ I.erase i₀, Etilde i (τ i)).1 r c = 0 := by
      intro t ht0
      let B := Etilde i₀ u + t • ∑ i ∈ I.erase i₀, Etilde i (τ i)
      let weight : Fin n → F := fun i => if i = i₀ then 1 else t
      have hBrow : ∀ i ∈ I, ∀ j : Fin n, B.1 i j = if j = g i then weight i else 0 := by
        intro i hi j
        simp only [B, weight, g, Submodule.coe_add, SetLike.val_smul,
          AddSubmonoidClass.coe_finsetSum, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul]
        by_cases hi0' : i = i₀
        · rw [hi0', hEtilde_row hi₀ u hi₀ j, Finset.sum_eq_zero (fun a ha => by
            rw [hEtilde_row (Finset.erase_subset _ _ ha) (τ a) hi₀ j]
            simp [(Finset.mem_erase.mp ha).1.symm])]
          simp
        · have him : i ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hi0', hi⟩
          rw [hEtilde_row hi₀ u hi j]
          simp only [hi0', false_and, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single i (fun a ha hne => by
              rw [hEtilde_row (Finset.erase_subset _ _ ha) (τ a) hi j]
              simp [hne.symm])
              (fun h => absurd him h),
            hEtilde_row hi (τ i) hi j]
          simp only [true_and]
          split_ifs <;> simp
      let C : Finset (Fin n) := insert c (I.image g)
      have hc_not : c ∉ I.image g := fun h => by
        obtain ⟨i, hiI, hi⟩ := Finset.mem_image.mp h
        exact hg_ne i hiI hi
      have hC : C.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hc_not, Finset.card_image_of_injOn hg_inj, hI]
      let cMap := C.orderIsoOfFin hC
      let cIdx : Fin (k + 1) := cMap.symm ⟨c, Finset.mem_insert_self c _⟩
      let gIdx : Fin (k + 1) → Fin (k + 1) := fun a =>
        if ha : (rMap a).1 ∈ I then
          cMap.symm ⟨g (rMap a).1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g ha)⟩
        else cIdx
      have hgIdx_inj : Set.InjOn gIdx (S_rows : Set (Fin (k + 1))) := fun a ha b hb hab => by
        obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
        have h1 : (rMap (rMap.symm ⟨ia.1, Finset.mem_insert_of_mem ia.2⟩)).1 = ia.1 := by simp
        have h2 : (rMap (rMap.symm ⟨ib.1, Finset.mem_insert_of_mem ib.2⟩)).1 = ib.1 := by simp
        dsimp [gIdx] at hab
        simp only [h1, h2, ia.2, ib.2, ↓reduceDIte] at hab
        congr 1; exact Subtype.ext (hg_inj ia.2 ib.2 (congrArg Subtype.val (cMap.symm.injective hab)))
      have hgIdx_ne : ∀ a ∈ S_rows, gIdx a ≠ cIdx := fun a ha heq => by
        obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
        have h1 : (rMap (rMap.symm ⟨ia.1, Finset.mem_insert_of_mem ia.2⟩)).1 = ia.1 := by simp
        dsimp [gIdx] at heq; simp only [h1, ia.2, ↓reduceDIte] at heq
        exact hg_ne ia.1 ia.2 (congrArg Subtype.val (cMap.symm.injective heq))
      have hzero : ∀ a ∈ S_rows, ∀ j : Fin (k + 1), j ≠ gIdx a →
          submatrixOrdered B.1 R C hR hC a j = 0 := fun a ha j hne => by
        obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
        have h1 : (rMap (rMap.symm ⟨ia.1, Finset.mem_insert_of_mem ia.2⟩)).1 = ia.1 := by simp
        change B.1 (rMap _).1 (cMap j).1 = 0
        rw [h1, hBrow ia.1 ia.2 (cMap j).1]
        have hjne : (cMap j).1 ≠ g ia.1 := fun h => hne (by
          dsimp [gIdx]; simp only [h1, ia.2, ↓reduceDIte]
          exact cMap.injective (Subtype.ext (by simp [h])))
        simp [hjne]
      have hperm0 := schurFunc_triv_eq_zero_of_maxGenRank_le hrk (by omega : k < k + 1) B.2 R C hR hC
      rw [perm_insert_unique_cols (submatrixOrdered B.1 R C hR hC) S_rows hrIdx_not hR_cover
        gIdx hgIdx_inj hgIdx_ne hzero] at hperm0
      have hrc_val : submatrixOrdered B.1 R C hR hC rIdx cIdx = B.1 r c := by
        change B.1 (rMap rIdx).1 (cMap cIdx).1 = B.1 r c
        have hcv : (cMap cIdx).1 = c := by simp [cIdx]
        rw [hrIdx_val, hcv]
      have hprod_eq : (∏ a ∈ S_rows, submatrixOrdered B.1 R C hR hC a (gIdx a)) = t ^ (k - 1) := by
        have himg_eq : S_rows = I.image (fun i =>
            if hi : i ∈ I then rMap.symm ⟨i, Finset.mem_insert_of_mem hi⟩ else rIdx) := by
          ext a; simp only [S_rows, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [hi]⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [hi]⟩
        rw [himg_eq, Finset.prod_image]
        · have h1' : (∏ i ∈ I, submatrixOrdered B.1 R C hR hC
              (if hi : i ∈ I then rMap.symm ⟨i, Finset.mem_insert_of_mem hi⟩ else rIdx)
              (gIdx (if hi : i ∈ I then rMap.symm ⟨i, Finset.mem_insert_of_mem hi⟩ else rIdx))) =
              ∏ i ∈ I, weight i := by
            refine Finset.prod_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceDIte]
            change B.1 (rMap (rMap.symm ⟨i, Finset.mem_insert_of_mem hi⟩)).1
              (cMap (gIdx (rMap.symm ⟨i, Finset.mem_insert_of_mem hi⟩))).1 = weight i
            have h1 : (rMap (rMap.symm ⟨i, Finset.mem_insert_of_mem hi⟩)).1 = i := by simp
            have h2' : (cMap (gIdx (rMap.symm ⟨i, Finset.mem_insert_of_mem hi⟩))).1 = g i := by
              dsimp [gIdx]; simp [hi]
            rw [h1, h2', hBrow i hi (g i)]
            simp
          rw [h1', ← Finset.insert_erase hi₀, Finset.prod_insert (Finset.notMem_erase _ _)]
          have hw0 : weight i₀ = 1 := by simp [weight]
          have hwr : (∏ i ∈ I.erase i₀, weight i) = ∏ _ ∈ I.erase i₀, t :=
            Finset.prod_congr rfl fun i hi => by simp [weight, (Finset.mem_erase.mp hi).1]
          rw [hw0, one_mul, hwr, Finset.prod_const, Finset.card_erase_of_mem hi₀, hI]
        · intro x hx y hy heq
          simp only [Finset.mem_coe.mp hx, Finset.mem_coe.mp hy, ↓reduceDIte] at heq
          exact congrArg Subtype.val (rMap.symm.injective heq)
      rw [hrc_val, hprod_eq] at hperm0
      exact (mul_eq_zero.mp hperm0).resolve_right (pow_ne_zero (k - 1) ht0)
    have h1 := hBt 1 one_ne_zero
    have hm1 := hBt (-1) (neg_ne_zero.mpr one_ne_zero)
    simp only [Submodule.coe_add, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, one_mul,
      neg_one_mul] at h1 hm1
    have h2a : (2 : F) * (Etilde i₀ u).1 r c = 0 := by
      calc (2 : F) * (Etilde i₀ u).1 r c
          = ((Etilde i₀ u).1 r c + ∑ x ∈ I.erase i₀, (Etilde x (τ x)).1 r c) +
            ((Etilde i₀ u).1 r c + -(∑ x ∈ I.erase i₀, (Etilde x (τ x)).1 r c)) := by ring
        _ = 0 + 0 := by rw [h1, hm1]
        _ = 0 := add_zero 0
    exact (mul_eq_zero.mp h2a).resolve_left h2
  have hvanish_diag : ∀ (r : Fin n) (_ : r ∉ I) {i₀} (_ : i₀ ∈ I) (j₀ : Fin n),
      (Etilde i₀ j₀).1 r j₀ = 0 := by
    intro r hrI i₀ hi₀ j₀
    by_cases hk0 : k = 0
    · subst hk0
      have hIe : I = ∅ := Finset.card_eq_zero.mp hI
      rw [hIe] at hi₀; exact False.elim (Finset.notMem_empty _ hi₀)
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let R : Finset (Fin n) := insert r I
    have hR : R.card = k + 1 := by rw [Finset.card_insert_of_notMem hrI, hI]
    let rMap := R.orderIsoOfFin hR
    let S_rows : Finset (Fin (k + 1)) :=
      Finset.univ.image fun i : I => rMap.symm ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    let rIdx : Fin (k + 1) := rMap.symm ⟨r, Finset.mem_insert_self r I⟩
    have hrIdx_not : rIdx ∉ S_rows := fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have heq : i.1 = r := congrArg Subtype.val (rMap.symm.injective hi)
      exact hrI (heq ▸ i.2)
    have hS_card : S_rows.card = k := by
      have hinj_S : Function.Injective (fun i : I => rMap.symm ⟨i.1, Finset.mem_insert_of_mem i.2⟩) :=
        fun a b h => Subtype.ext (congrArg (fun x : ↥R => x.1) (rMap.symm.injective h))
      dsimp only [S_rows]
      rw [Finset.card_image_of_injective _ hinj_S, Finset.card_univ, Fintype.card_coe, hI]
    have hR_cover : insert rIdx S_rows = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_insert_of_notMem hrIdx_not, hS_card, Finset.card_univ, Fintype.card_fin]
    have hrIdx_val : (rMap rIdx).1 = r := by simp [rIdx]
    have hpair_sum : ∀ (u v w : Fin n), u ≠ v → w ≠ u → w ≠ v →
        (Etilde i₀ u).1 r u + (Etilde i₀ v).1 r v = 0 := by
      intro u v w huv hwu hwv
      by_cases hk1' : k = 1
      · have hIe : I.erase i₀ = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi₀, hI, hk1']
        let C1 : Finset (Fin n) := insert u {v}
        have hC1 : C1.card = k + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton, hk1']
        let cMap := C1.orderIsoOfFin hC1
        let B := Etilde i₀ u + Etilde i₀ v
        let uIdx := cMap.symm ⟨u, Finset.mem_insert_self u _⟩
        let vIdx := cMap.symm ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
        let i0Idx := rMap.symm ⟨i₀, Finset.mem_insert_of_mem hi₀⟩
        let S'_rows : Finset (Fin (k + 1)) := S_rows.erase i0Idx
        have hi0_in_S : i0Idx ∈ S_rows :=
          Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, rfl⟩
        have hS'_e : S'_rows = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi0_in_S, hS_card, hk1']
        have hi0_not : i0Idx ∉ S'_rows := Finset.notMem_erase _ _
        have hr0_not : rIdx ∉ S'_rows := fun h => hrIdx_not (Finset.erase_subset _ _ h)
        have hir_ne : i0Idx ≠ rIdx := fun h => by
          have heq : i₀ = r := congrArg Subtype.val (rMap.symm.injective h)
          exact hrI (heq ▸ hi₀)
        have huv_idx : uIdx ≠ vIdx := fun h => huv (congrArg Subtype.val (cMap.symm.injective h))
        have hS'_cover : insert rIdx (insert i0Idx S'_rows) = Finset.univ := by
          rw [Finset.insert_erase hi0_in_S]
          exact hR_cover
        have hperm0 := schurFunc_triv_eq_zero_of_maxGenRank_le hrk (by omega : k < k + 1) B.2 R C1 hR hC1
        rw [perm_insert_two_choice_cols (submatrixOrdered B.1 R C1 hR hC1) S'_rows hi0_not hr0_not
          hir_ne huv_idx hS'_cover id (fun _ ha _ hb => by rw [hS'_e] at ha; exact absurd ha (Finset.notMem_empty _))
          (fun _ ha => by rw [hS'_e] at ha; exact absurd ha (Finset.notMem_empty _))
          (fun _ ha => by rw [hS'_e] at ha; exact absurd ha (Finset.notMem_empty _))
          (fun _ ha => by rw [hS'_e] at ha; exact absurd ha (Finset.notMem_empty _))
          (fun j hju hjv => by
            exfalso
            have hjmem : (cMap j).1 ∈ C1 := (cMap j).2
            rcases Finset.mem_insert.mp hjmem with h | h
            · exact hju (cMap.injective (Subtype.ext (by simp [uIdx, h])))
            · exact hjv (cMap.injective (Subtype.ext (by simp [vIdx, Finset.mem_singleton.mp h]))))] at hperm0
        rw [hS'_e, Finset.prod_empty, mul_one] at hperm0
        have hi0v : (rMap i0Idx).1 = i₀ := by simp [i0Idx]
        have huv1 : submatrixOrdered B.1 R C1 hR hC1 i0Idx uIdx = 1 := by
          change B.1 (rMap i0Idx).1 (cMap uIdx).1 = 1
          have hu_v : (cMap uIdx).1 = u := by simp [uIdx]
          rw [hi0v, hu_v]
          simp [B, hEtilde_row hi₀ u hi₀ u, hEtilde_row hi₀ v hi₀ u, huv]
        have huv2 : submatrixOrdered B.1 R C1 hR hC1 i0Idx vIdx = 1 := by
          change B.1 (rMap i0Idx).1 (cMap vIdx).1 = 1
          have hv_v : (cMap vIdx).1 = v := by simp [vIdx]
          rw [hi0v, hv_v]
          simp [B, hEtilde_row hi₀ u hi₀ v, hEtilde_row hi₀ v hi₀ v, huv.symm]
        have hru : submatrixOrdered B.1 R C1 hR hC1 rIdx uIdx = (Etilde i₀ u).1 r u := by
          change B.1 (rMap rIdx).1 (cMap uIdx).1 = (Etilde i₀ u).1 r u
          have hu_v : (cMap uIdx).1 = u := by simp [uIdx]
          rw [hrIdx_val, hu_v]
          simp only [B, Submodule.coe_add, Matrix.add_apply, hvanish_row_ext r hrI hi₀ v u huv,
            add_zero]
        have hrv : submatrixOrdered B.1 R C1 hR hC1 rIdx vIdx = (Etilde i₀ v).1 r v := by
          change B.1 (rMap rIdx).1 (cMap vIdx).1 = (Etilde i₀ v).1 r v
          have hv_v : (cMap vIdx).1 = v := by simp [vIdx]
          rw [hrIdx_val, hv_v]
          simp only [B, Submodule.coe_add, Matrix.add_apply,
            hvanish_row_ext r hrI hi₀ u v huv.symm, zero_add]
        rw [huv1, huv2, hru, hrv, one_mul, one_mul, add_comm] at hperm0
        exact hperm0
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨i₁, hi1⟩ := (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀, hI]; omega) :
          (I.erase i₀).Nonempty)
        have hi1I : i₁ ∈ I := Finset.erase_subset _ _ hi1
        let I₂ := (I.erase i₀).erase i₁
        have hJ2_avail : (Finset.univ \ ({u, v, w} : Finset (Fin n))).card ≥ I₂.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have h3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hwv.symm]
          rw [Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem hi₀, hI]
          omega
        obtain ⟨J₂, hJ2_sub, hJ2_card⟩ := Finset.exists_subset_card_eq hJ2_avail
        let iso2 : ↥I₂ ≃ ↥J₂ := I₂.equivFinOfCardEq hJ2_card.symm |>.trans J₂.equivFin.symm
        let τ : Fin n → Fin n := fun i =>
          if hi : i = i₁ then w else if hi2 : i ∈ I₂ then (iso2 ⟨i, hi2⟩).1 else u
        have hτ_inj : Set.InjOn τ ((I.erase i₀) : Set (Fin n)) := fun a ha b hb hab => by
          by_cases ha1 : a = i₁ <;> by_cases hb1 : b = i₁
          · exact ha1.trans hb1.symm
          · exfalso
            have hb2 : b ∈ I₂ := Finset.mem_erase.mpr ⟨hb1, hb⟩
            have heq' : w = (iso2 ⟨b, hb2⟩).1 := by simpa [τ, ha1, hb1, hb2] using hab
            have hsd := Finset.mem_sdiff.mp (hJ2_sub (iso2 ⟨b, hb2⟩).2)
            exact hsd.2 (heq' ▸ by simp)
          · exfalso
            have ha2 : a ∈ I₂ := Finset.mem_erase.mpr ⟨ha1, ha⟩
            have heq' : (iso2 ⟨a, ha2⟩).1 = w := by simpa [τ, ha1, hb1, ha2] using hab
            have hsd := Finset.mem_sdiff.mp (hJ2_sub (iso2 ⟨a, ha2⟩).2)
            exact hsd.2 (heq' ▸ by simp)
          · have ha2 : a ∈ I₂ := Finset.mem_erase.mpr ⟨ha1, ha⟩
            have hb2 : b ∈ I₂ := Finset.mem_erase.mpr ⟨hb1, hb⟩
            simp only [τ, ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
            exact congrArg Subtype.val (iso2.injective (Subtype.ext hab))
        have hτ_neu : ∀ i ∈ I.erase i₀, τ i ≠ u := fun i hi heq => by
          by_cases hi1' : i = i₁
          · simp only [τ, hi1', ↓reduceDIte] at heq; exact hwu heq
          · have hi2 : i ∈ I₂ := Finset.mem_erase.mpr ⟨hi1', hi⟩
            have heq' : (iso2 ⟨i, hi2⟩).1 = u := by simpa [τ, hi1', hi2] using heq
            exact (Finset.mem_sdiff.mp (hJ2_sub (iso2 ⟨i, hi2⟩).2)).2 (heq' ▸ by simp)
        have hτ_nev : ∀ i ∈ I.erase i₀, τ i ≠ v := fun i hi heq => by
          by_cases hi1' : i = i₁
          · simp only [τ, hi1', ↓reduceDIte] at heq; exact hwv heq
          · have hi2 : i ∈ I₂ := Finset.mem_erase.mpr ⟨hi1', hi⟩
            have heq' : (iso2 ⟨i, hi2⟩).1 = v := by simpa [τ, hi1', hi2] using heq
            exact (Finset.mem_sdiff.mp (hJ2_sub (iso2 ⟨i, hi2⟩).2)).2 (heq' ▸ by simp)
        let C2 : Finset (Fin n) := insert u (insert v ((I.erase i₀).image τ))
        have hu_not : u ∉ insert v ((I.erase i₀).image τ) := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact huv rfl
          · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h'; exact hτ_neu i hi heq
        have hv_not : v ∉ (I.erase i₀).image τ := fun h => by
          obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h; exact hτ_nev i hi heq
        have hC2 : C2.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not,
            Finset.card_image_of_injOn hτ_inj, Finset.card_erase_of_mem hi₀, hI]
          omega
        let cMap := C2.orderIsoOfFin hC2
        let uIdx := cMap.symm ⟨u, Finset.mem_insert_self u _⟩
        let vIdx := cMap.symm ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v _)⟩
        let i0Idx := rMap.symm ⟨i₀, Finset.mem_insert_of_mem hi₀⟩
        let S'_rows : Finset (Fin (k + 1)) := S_rows.erase i0Idx
        have hi0_in_S : i0Idx ∈ S_rows := Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, rfl⟩
        have hi0_not : i0Idx ∉ S'_rows := Finset.notMem_erase _ _
        have hr0_not : rIdx ∉ S'_rows := fun h => hrIdx_not (Finset.erase_subset _ _ h)
        have hir_ne : i0Idx ≠ rIdx := fun h => by
          have heq : i₀ = r := congrArg Subtype.val (rMap.symm.injective h)
          rw [heq] at hi₀; exact hrI hi₀
        have huv_idx : uIdx ≠ vIdx := fun h => huv (congrArg Subtype.val (cMap.symm.injective h))
        have hS'_cover : insert rIdx (insert i0Idx S'_rows) = Finset.univ := by
          rw [Finset.insert_erase hi0_in_S]; exact hR_cover
        let B := Etilde i₀ u + Etilde i₀ v + ∑ i ∈ I.erase i₀, Etilde i (τ i)
        have hBi0 : ∀ j : Fin n, B.1 i₀ j = if j = u ∨ j = v then 1 else 0 := fun j => by
          simp only [B, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum,
            Matrix.add_apply, Matrix.sum_apply, hEtilde_row hi₀ u hi₀ j, hEtilde_row hi₀ v hi₀ j,
            true_and]
          rw [Finset.sum_eq_zero (fun a ha => by
            rw [hEtilde_row (Finset.erase_subset _ _ ha) (τ a) hi₀ j]
            simp [(Finset.mem_erase.mp ha).1.symm]), add_zero]
          by_cases h1 : j = u <;> by_cases h2 : j = v
          · exact absurd (h1.symm.trans h2) huv
          · simp [h2]
          · simp [h1]
          · simp [h1, h2]
        have hB_other : ∀ i ∈ I.erase i₀, ∀ j : Fin n, B.1 i j = if j = τ i then 1 else 0 := by
          intro i hi j
          have hiI : i ∈ I := Finset.erase_subset _ _ hi
          have hii0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp only [B, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum,
            Matrix.add_apply, Matrix.sum_apply, hEtilde_row hi₀ u hiI j, hEtilde_row hi₀ v hiI j]
          simp only [hii0, false_and, ↓reduceIte, add_zero, zero_add]
          rw [Finset.sum_eq_single i (fun a ha hne => by
              rw [hEtilde_row (Finset.erase_subset _ _ ha) (τ a) hiI j]
              simp [hne.symm])
            (fun h => absurd hi h), hEtilde_row hiI (τ i) hiI j]
          simp
        let gIdx : Fin (k + 1) → Fin (k + 1) := fun a =>
          if ha : (rMap a).1 ∈ I.erase i₀ then
            cMap.symm ⟨τ (rMap a).1,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ ha))⟩
          else uIdx
        have ha_in_erase : ∀ a ∈ S'_rows, (rMap a).1 ∈ I.erase i₀ := fun a ha => by
          obtain ⟨hnea, haS⟩ := Finset.mem_erase.mp ha
          obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp haS
          have h1 : (rMap (rMap.symm ⟨ia.1, Finset.mem_insert_of_mem ia.2⟩)).1 = ia.1 := by simp
          rw [h1]
          exact Finset.mem_erase.mpr ⟨fun h => hnea (by subst h; rfl), ia.2⟩
        have hgIdx_inj : Set.InjOn gIdx (S'_rows : Set (Fin (k + 1))) := fun a ha b hb hab => by
          have ha' := ha_in_erase a ha
          have hb' := ha_in_erase b hb
          dsimp [gIdx] at hab; simp only [ha', hb', ↓reduceDIte] at hab
          exact rMap.injective (Subtype.ext (hτ_inj ha' hb' (congrArg Subtype.val (cMap.symm.injective hab))))
        have hgIdx_ne_u : ∀ a ∈ S'_rows, gIdx a ≠ uIdx := fun a ha heq => by
          have ha' := ha_in_erase a ha
          dsimp [gIdx] at heq; simp only [ha', ↓reduceDIte] at heq
          exact hτ_neu _ ha' (congrArg Subtype.val (cMap.symm.injective heq))
        have hgIdx_ne_v : ∀ a ∈ S'_rows, gIdx a ≠ vIdx := fun a ha heq => by
          have ha' := ha_in_erase a ha
          dsimp [gIdx] at heq; simp only [ha', ↓reduceDIte] at heq
          exact hτ_nev _ ha' (congrArg Subtype.val (cMap.symm.injective heq))
        have hzero_S' : ∀ a ∈ S'_rows, ∀ j : Fin (k + 1), j ≠ gIdx a →
            submatrixOrdered B.1 R C2 hR hC2 a j = 0 := fun a ha j hne => by
          have ha' := ha_in_erase a ha
          change B.1 (rMap a).1 (cMap j).1 = 0
          rw [hB_other _ ha' (cMap j).1]
          have hjne : (cMap j).1 ≠ τ (rMap a).1 := fun h => hne (by
            dsimp [gIdx]; simp only [ha', ↓reduceDIte]
            exact cMap.injective (Subtype.ext (by simp [h])))
          simp [hjne]
        have hzero_i0 : ∀ j : Fin (k + 1), j ≠ uIdx → j ≠ vIdx →
            submatrixOrdered B.1 R C2 hR hC2 i0Idx j = 0 := fun j hju hjv => by
          change B.1 (rMap i0Idx).1 (cMap j).1 = 0
          have hi0v : (rMap i0Idx).1 = i₀ := by simp [i0Idx]
          rw [hi0v, hBi0 (cMap j).1]
          have h1 : (cMap j).1 ≠ u := fun h => hju (cMap.injective (Subtype.ext (by simp [uIdx, h])))
          have h2' : (cMap j).1 ≠ v := fun h => hjv (cMap.injective (Subtype.ext (by simp [vIdx, h])))
          simp [h1, h2']
        have hperm0 := schurFunc_triv_eq_zero_of_maxGenRank_le hrk (by omega : k < k + 1) B.2 R C2 hR hC2
        rw [perm_insert_two_choice_cols (submatrixOrdered B.1 R C2 hR hC2) S'_rows hi0_not hr0_not
          hir_ne huv_idx hS'_cover gIdx hgIdx_inj hgIdx_ne_u hgIdx_ne_v hzero_S' hzero_i0] at hperm0
        have hprod_one : (∏ a ∈ S'_rows, submatrixOrdered B.1 R C2 hR hC2 a (gIdx a)) = 1 := by
          refine Finset.prod_eq_one fun a ha => ?_
          have ha' := ha_in_erase a ha
          change B.1 (rMap a).1 (cMap (gIdx a)).1 = 1
          have hcg : (cMap (gIdx a)).1 = τ (rMap a).1 := by
            dsimp [gIdx]; simp only [ha', ↓reduceDIte]; simp
          rw [hcg, hB_other _ ha' (τ (rMap a).1)]
          simp
        rw [hprod_one, mul_one] at hperm0
        have hi0v : (rMap i0Idx).1 = i₀ := by simp [i0Idx]
        have hu_v : (cMap uIdx).1 = u := by simp [uIdx]
        have hv_v : (cMap vIdx).1 = v := by simp [vIdx]
        have hbu : submatrixOrdered B.1 R C2 hR hC2 i0Idx uIdx = 1 := by
          change B.1 (rMap i0Idx).1 (cMap uIdx).1 = 1
          rw [hi0v, hu_v, hBi0 u]; simp
        have hbv : submatrixOrdered B.1 R C2 hR hC2 i0Idx vIdx = 1 := by
          change B.1 (rMap i0Idx).1 (cMap vIdx).1 = 1
          rw [hi0v, hv_v, hBi0 v]; simp
        have hru : submatrixOrdered B.1 R C2 hR hC2 rIdx uIdx = (Etilde i₀ u).1 r u := by
          change B.1 (rMap rIdx).1 (cMap uIdx).1 = (Etilde i₀ u).1 r u
          rw [hrIdx_val, hu_v]
          simp only [B, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum,
            Matrix.add_apply, Matrix.sum_apply]
          rw [hvanish_row_ext r hrI hi₀ v u huv, add_zero,
            Finset.sum_eq_zero (fun i hi => hvanish_row_ext r hrI (Finset.erase_subset _ _ hi)
              (τ i) u (hτ_neu i hi).symm), add_zero]
        have hrv : submatrixOrdered B.1 R C2 hR hC2 rIdx vIdx = (Etilde i₀ v).1 r v := by
          change B.1 (rMap rIdx).1 (cMap vIdx).1 = (Etilde i₀ v).1 r v
          rw [hrIdx_val, hv_v]
          simp only [B, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum,
            Matrix.add_apply, Matrix.sum_apply]
          rw [hvanish_row_ext r hrI hi₀ u v huv.symm, zero_add,
            Finset.sum_eq_zero (fun i hi => hvanish_row_ext r hrI (Finset.erase_subset _ _ hi)
              (τ i) v (hτ_nev i hi).symm), add_zero]
        rw [hbu, hbv, hru, hrv, one_mul, one_mul, add_comm] at hperm0
        exact hperm0
    have hn3 : 3 ≤ n := by
      by_cases hk1' : k = 1
      · exact hk1 hk1' hkn
      · omega
    have hrest : (Finset.univ.erase j₀ : Finset (Fin n)).card ≥ 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨s₂, hs2_sub, hs2_card⟩ := Finset.exists_subset_card_eq hrest
    obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hs2_card
    have hj10 : j₁ ≠ j₀ :=
      (Finset.mem_erase.mp (hs2_sub (Finset.mem_insert_self j₁ {j₂}))).1
    have hj20 : j₂ ≠ j₀ :=
      (Finset.mem_erase.mp (hs2_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)))).1
    have hs1 := hpair_sum j₀ j₁ j₂ hj10.symm hj20 hj12.symm
    have hs2 := hpair_sum j₀ j₂ j₁ hj20.symm hj10 hj12
    have hs3 := hpair_sum j₁ j₂ j₀ hj12 hj10.symm hj20.symm
    have h2d : (2 : F) * (Etilde i₀ j₀).1 r j₀ = 0 := by
      calc (2 : F) * (Etilde i₀ j₀).1 r j₀
          = ((Etilde i₀ j₀).1 r j₀ + (Etilde i₀ j₁).1 r j₁) +
            ((Etilde i₀ j₀).1 r j₀ + (Etilde i₀ j₂).1 r j₂) -
            ((Etilde i₀ j₁).1 r j₁ + (Etilde i₀ j₂).1 r j₂) := by ring
        _ = 0 + 0 - 0 := by rw [hs1, hs2, hs3]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2d).resolve_left h2
  intro A hAS r c hrc
  by_contra hrI
  have heq_sub : (⟨A, hAS⟩ : S) = ∑ p : L, A p.1.1 p.1.2 • E p := by
    apply hbij.1
    ext q
    change A q.1.1 q.1.2 = (∑ p : L, A p.1.1 p.1.2 • E p).1 q.1.1 q.1.2
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q
      (fun p _ hne => by rw [hE_spec p q]; simp [hne.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [hE_spec q q]; simp
  have hAval : A r c = ∑ p : L, A p.1.1 p.1.2 * (E p).1 r c := by
    have := congrFun (congrFun (congrArg Subtype.val heq_sub) r) c
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] using this
  apply hrc
  rw [hAval]
  refine Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
  have hpI : p.1.1 ∈ I := (Finset.mem_product.mp p.2).1
  have heq_E : E p = Etilde p.1.1 p.1.2 := by
    dsimp [Etilde]; simp [hpI]
  rw [heq_E]
  by_cases hcp : c = p.1.2
  · subst hcp; exact hvanish_diag r hrI hpI p.1.2
  · exact hvanish_row_ext r hrI hpI p.1.2 c hcp

private theorem perm_flanders_equality_core {n k : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (S : Submodule F (Matrix (Fin n) (Fin n) F))
    (hrk : maxGenRank (trivWeight F) S ≤ k) (hdim : Module.finrank F S = k * n)
    (hk : k ≤ n) (hguard : k = 1 → k < n → 3 ≤ n) :
    ∃ I : Finset (Fin n), I.card = k ∧ (S = rowStripSpace F I ∨ S = colStripSpace F I) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using hdim)
    refine ⟨∅, Finset.card_empty, Or.inl ?_⟩
    have hrow0 : rowStripSpace F (∅ : Finset (Fin n)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [finrank_rowStripSpace, Finset.card_empty, zero_mul])
    exact hbot.trans hrow0.symm
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  by_cases hkn : k = n
  · subst hkn
    refine ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin k), Or.inl ?_⟩
    have htop1 : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simp only [hdim, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one])
    have htop2 : rowStripSpace F (Finset.univ : Finset (Fin k)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        simp only [finrank_rowStripSpace, Finset.card_univ, Module.finrank_matrix,
          Fintype.card_fin, Module.finrank_self, mul_one])
    exact htop1.trans htop2.symm
  have hklt : k < n := lt_of_le_of_ne hk hkn
  have hn0 : 0 < n := by omega
  let B : Fin n → Fin n → Prop := fun i j => (i, j) ∈ leadingLexSet S
  obtain ⟨I, J, hcov, hIJ⟩ := koenig_bipartite_duality B
  have hnu : bipartiteMatchingNum B ≤ k :=
    le_trans (bipartiteMatchingNum_leadingLexSet_le_maxGenRank (trivWeight F)
      (trivWeight_nonvanishing F) S) hrk
  have hIJ_le : I.card + J.card ≤ k := hIJ ▸ hnu
  let Rstrip : Finset (Fin n × Fin n) := I ×ˢ Finset.univ
  let Cstrip : Finset (Fin n × Fin n) := Finset.univ ×ˢ J
  have hsub : leadingLexSet S ⊆ Rstrip ∪ Cstrip := fun p hp => by
    rcases hcov p.1 p.2 hp with hi | hj
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩)
  have hinter : Rstrip ∩ Cstrip = I ×ˢ J := by ext p; simp [Rstrip, Cstrip]
  have hunion : (Rstrip ∪ Cstrip).card + (I ×ˢ J).card = I.card * n + n * J.card := by
    rw [← hinter, Finset.card_union_add_card_inter]
    simp [Rstrip, Cstrip, Finset.card_product, Fintype.card_fin]
  have hLcard : (leadingLexSet S).card = k * n := (leadingLexSet_card_eq_finrank S).trans hdim
  have hcard_le : k * n + I.card * J.card ≤ I.card * n + n * J.card := by
    have hc := Finset.card_le_card hsub
    rw [hLcard] at hc
    rw [Finset.card_product] at hunion
    omega
  have hsum_kn : (I.card + J.card) * n ≤ k * n := Nat.mul_le_mul_right n hIJ_le
  have hprod0 : I.card * J.card = 0 := by nlinarith
  have hsum_k : I.card + J.card = k := by nlinarith
  rcases Nat.mul_eq_zero.mp hprod0 with hI0 | hJ0
  · have hJcard : J.card = k := by omega
    have hsubJ : leadingLexSet S ⊆ Cstrip := by
      intro p hp
      rcases hcov p.1 p.2 hp with hi | hj
      · have hIe : I = ∅ := Finset.card_eq_zero.mp hI0
        rw [hIe] at hi; exact False.elim (Finset.notMem_empty _ hi)
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩
    have hLeq : leadingLexSet S = Cstrip := Finset.eq_of_subset_of_card_le hsubJ (by
      rw [hLcard, Finset.card_product, Finset.card_univ, Fintype.card_fin, hJcard, Nat.mul_comm])
    have hbijS := evalSub_bijective_of_leadingLexSet_eq hLeq
    let tr : Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
      Matrix.transposeLinearEquiv (Fin n) (Fin n) F F
    let S' : Submodule F (Matrix (Fin n) (Fin n) F) := S.map tr.toLinearMap
    have hbijS' : Function.Bijective (evalSub S' (J ×ˢ Finset.univ)) := by
      have hinj : Function.Injective (evalSub S' (J ×ˢ Finset.univ)) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨A', hA'⟩ hker
        obtain ⟨A, hAS, rfl⟩ := hA'
        have hA0 : evalSub S Cstrip ⟨A, hAS⟩ = 0 := by
          ext q
          have hq' : (q.1.2, q.1.1) ∈ J ×ˢ (Finset.univ : Finset (Fin n)) :=
            Finset.mem_product.mpr ⟨(Finset.mem_product.mp q.2).2, Finset.mem_univ _⟩
          have h0 := congrFun (LinearMap.mem_ker.mp hker) ⟨(q.1.2, q.1.1), hq'⟩
          exact h0
        have heq0 : (⟨A, hAS⟩ : S) = 0 := hbijS.1 hA0
        have hAeq0 : A = 0 := congrArg Subtype.val heq0
        apply Subtype.ext
        change tr A = 0
        rw [hAeq0, map_zero]
      have hdimS' : Module.finrank F S' =
          Module.finrank F ((J ×ˢ (Finset.univ : Finset (Fin n))) → F) := by
        have heq_dim : Module.finrank F S' = Module.finrank F S :=
          (S.equivMapOfInjective tr.toLinearMap tr.injective).finrank_eq.symm
        rw [heq_dim, hdim, Module.finrank_pi, Fintype.card_coe, Finset.card_product,
          Finset.card_univ, Fintype.card_fin, hJcard]
      have hrg : LinearMap.range (evalSub S' (J ×ˢ Finset.univ)) = ⊤ :=
        Submodule.eq_of_le_of_finrank_eq le_top
          ((LinearMap.finrank_range_of_inj hinj).trans (hdimS'.trans (finrank_top F _).symm))
      exact ⟨hinj, LinearMap.range_eq_top.mp hrg⟩
    have hrkS' : maxGenRank (trivWeight F) S' ≤ k := by
      dsimp [S', tr]
      rw [maxGenRank_triv_transpose]
      exact hrk
    have hS'sub := rowExtBasis_vanishes_outside h2 S' hrkS' J hJcard hklt hguard hbijS'
    refine ⟨J, hJcard, Or.inr ?_⟩
    have hSsub : S ≤ colStripSpace F J := fun A hAS i j hij =>
      hS'sub ⟨A, hAS, rfl⟩ j i hij
    exact Submodule.eq_of_le_of_finrank_eq hSsub (by rw [hdim, finrank_colStripSpace, hJcard])
  · have hIcard : I.card = k := by omega
    have hsubI : leadingLexSet S ⊆ Rstrip := by
      intro p hp
      rcases hcov p.1 p.2 hp with hi | hj
      · exact Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩
      · have hJe : J = ∅ := Finset.card_eq_zero.mp hJ0
        rw [hJe] at hj; exact False.elim (Finset.notMem_empty _ hj)
    have hLeq : leadingLexSet S = Rstrip := Finset.eq_of_subset_of_card_le hsubI (by
      rw [hLcard, Finset.card_product, Finset.card_univ, Fintype.card_fin, hIcard])
    have hbijS := evalSub_bijective_of_leadingLexSet_eq hLeq
    have hSsub := rowExtBasis_vanishes_outside h2 S hrk I hIcard hklt hguard hbijS
    exact ⟨I, hIcard, Or.inl (Submodule.eq_of_le_of_finrank_eq hSsub
      (by rw [hdim, finrank_rowStripSpace, hIcard]))⟩

/-- **GMS22 Proposition 3.1 (Guarded `2 ≤ k`, `gms22_prop_3_1`):**
Over any field `F` with `(2 : F) ≠ 0`, for any `2 ≤ k` and any subspace `S ≤ M_{k+1}(F)` of
dimension `k * (k + 1)` with permanental rank `maxGenRank (trivWeight F) S ≤ k`, `S` is either
a `k`-row strip `rowStripSpace F I` or a `k`-column strip `colStripSpace F J`. -/
theorem gms22_prop_3_1 {k : ℕ} (hk : 2 ≤ k) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (S : Submodule F (Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (hrk : maxGenRank (trivWeight F) S ≤ k)
    (hdim : Module.finrank F S = k * (k + 1)) :
    ∃ I : Finset (Fin (k + 1)), I.card = k ∧ (S = rowStripSpace F I ∨ S = colStripSpace F I) :=
  perm_flanders_equality_core h2 S hrk hdim (Nat.le_succ k) (fun h1 _ => by omega)

/-- **GMS22 Theorem 1.7 (Repaired Equality Theorem, `gms22_thm_1_7`):**
Over any field `F` with `(2 : F) ≠ 0`, for every `(k, n)` with `k ≤ n` and `(k ≠ 1 ∨ n ≠ 2)`,
any subspace `S ≤ M_n(F)` with permanental rank at most `k` and dimension `k * n` equals a
`k`-row strip `rowStripSpace F I` or a `k`-column strip `colStripSpace F I`. -/
theorem gms22_thm_1_7 {n k : ℕ} {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (hk : k ≤ n) (hguard : k ≠ 1 ∨ n ≠ 2)
    (S : Submodule F (Matrix (Fin n) (Fin n) F))
    (hrk : maxGenRank (trivWeight F) S ≤ k)
    (hdim : Module.finrank F S = k * n) :
    ∃ I : Finset (Fin n), I.card = k ∧ (S = rowStripSpace F I ∨ S = colStripSpace F I) :=
  perm_flanders_equality_core h2 S hrk hdim hk fun h1 hkn => by
    have hn2 : n ≠ 2 := hguard.resolve_left (not_not.mpr h1)
    omega

/-- **Negative Control (`Prop 3.1` failure at `k = 1`, `W_{(1, 1)}`):**
Over every field `F` with `(2 : F) ≠ 0`, `W_{(1,1)} = span { !![1, 0; 1, 0], !![0, 1; 0, -1] }`
in `M_2(F)` has dimension `2 = 1 * (1 + 1)` and permanental rank `1`, yet is neither a row strip
nor a column strip. -/
theorem gms22_negative_control_prop_3_1_k_eq_1 {F : Type*} [Field F] (_ : (2 : F) ≠ 0) :
    ∃ S : Submodule F (Matrix (Fin 2) (Fin 2) F),
      maxGenRank (trivWeight F) S ≤ 1 ∧ Module.finrank F S = 1 * (1 + 1) ∧
      ¬ (∃ I : Finset (Fin 2), I.card = 1 ∧
        (S = rowStripSpace F I ∨ S = colStripSpace F I)) := by
  let E0 : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 0]
  let E1 : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, -1]
  let basis : Fin 2 → Matrix (Fin 2) (Fin 2) F := ![E0, E1]
  let S : Submodule F (Matrix (Fin 2) (Fin 2) F) := Submodule.span F (Set.range basis)
  have hli : LinearIndependent F basis := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 := congrFun (congrFun hc 0) 0
    have hc1 := congrFun (congrFun hc 0) 1
    simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, basis, Matrix.cons_val_zero, Matrix.cons_val_one, E0, E1,
      Matrix.of_apply, Matrix.cons_val_fin_one] at hc0 hc1
    fin_cases i
    · simpa using hc0
    · simpa using hc1
  have hrk : maxGenRank (trivWeight F) S ≤ 1 := by
    rw [maxGenRank_le_iff]
    intro A hA
    rw [Submodule.mem_span_range_iff_exists_fun] at hA
    obtain ⟨c, rfl⟩ := hA
    rw [genRank_le_iff]
    intro r hr R C hR hC
    have hRle : R.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ R
    have hr2 : r = 2 := by omega
    subst hr2
    have hperm : ∀ M : Matrix (Fin 2) (Fin 2) F,
        schurFunc (trivWeight F 2) M = M 0 0 * M 1 1 + M 0 1 * M 1 0 := fun M => by
      unfold schurFunc trivWeight
      simp only [one_mul]
      let σ0 : Equiv.Perm (Fin 2) := 1
      let σ1 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hne : σ0 ≠ σ1 := fun h => by
        have := Equiv.congr_fun h 0
        change (0 : Fin 2) = 1 at this
        exact absurd this (by decide)
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {σ0, σ1} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ {σ0, σ1}) (by
          rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide)).symm
      rw [huniv, Finset.sum_pair hne]
      simp [σ0, σ1]
    rw [hperm]
    let M := submatrixOrdered (∑ i : Fin 2, c i • basis i) R C hR hC
    change M 0 0 * M 1 1 + M 0 1 * M 1 0 = 0
    have hR01 : ∀ x : Fin 2, (R.orderIsoOfFin hR x).1 = x := fun x => by
      have h01 : (R.orderIsoOfFin hR 0).1.1 < (R.orderIsoOfFin hR 1).1.1 :=
        (R.orderIsoOfFin hR).strictMono (by decide)
      have h0lt : (R.orderIsoOfFin hR 0).1.1 < 2 := (R.orderIsoOfFin hR 0).1.isLt
      have h1lt : (R.orderIsoOfFin hR 1).1.1 < 2 := (R.orderIsoOfFin hR 1).1.isLt
      have h0 : (R.orderIsoOfFin hR 0).1.1 = 0 := by omega
      have h1 : (R.orderIsoOfFin hR 1).1.1 = 1 := by omega
      fin_cases x
      · exact Fin.ext h0
      · exact Fin.ext h1
    have hC01 : ∀ x : Fin 2, (C.orderIsoOfFin hC x).1 = x := fun x => by
      have h01 : (C.orderIsoOfFin hC 0).1.1 < (C.orderIsoOfFin hC 1).1.1 :=
        (C.orderIsoOfFin hC).strictMono (by decide)
      have h0lt : (C.orderIsoOfFin hC 0).1.1 < 2 := (C.orderIsoOfFin hC 0).1.isLt
      have h1lt : (C.orderIsoOfFin hC 1).1.1 < 2 := (C.orderIsoOfFin hC 1).1.isLt
      have h0 : (C.orderIsoOfFin hC 0).1.1 = 0 := by omega
      have h1 : (C.orderIsoOfFin hC 1).1.1 = 1 := by omega
      fin_cases x
      · exact Fin.ext h0
      · exact Fin.ext h1
    have hM : ∀ a b : Fin 2, M a b = (∑ i : Fin 2, c i • basis i) a b := fun a b => by
      change (∑ i : Fin 2, c i • basis i) (R.orderIsoOfFin hR a).1 (C.orderIsoOfFin hC b).1 = _
      rw [hR01 a, hC01 b]
    rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0]
    simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, basis,
      Matrix.cons_val_zero, Matrix.cons_val_one, E0, E1, Matrix.of_apply, Matrix.cons_val_fin_one]
    ring
  have hdim : Module.finrank F S = 1 * (1 + 1) := by
    have hfl := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    rw [Set.finrank] at hfl
    dsimp [S]
    rw [hfl, Fintype.card_fin]
  refine ⟨S, hrk, hdim, ?_⟩
  rintro ⟨I, hI, hrow | hcol⟩
  · have hE0 : E0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    rw [hrow] at hE0
    have h0 : (0 : Fin 2) ∈ I := hE0 0 0 (by simp [E0])
    have h1 : (1 : Fin 2) ∈ I := hE0 1 0 (by simp [E0])
    have huniv : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by fin_cases x <;> assumption
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hI
    omega
  · have hE01 : E0 + E1 ∈ S := S.add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
    rw [hcol] at hE01
    have h0 : (0 : Fin 2) ∈ I := hE01 0 0 (by simp [E0, E1])
    have h1 : (1 : Fin 2) ∈ I := hE01 0 1 (by simp [E0, E1])
    have huniv : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by fin_cases x <;> assumption
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hI
    omega

/-- **Negative Control (`char = 2` Flanders equality failure at `k = 1, n = 3`):**
Over `ZMod 2`, the `3`-dimensional space spanned by rank-`1` constant-column matrices has
permanental rank `1` and dimension `3 = 1 * 3`, yet has full `3 × 3` nonzero row and column
support, refuting Theorem 1.7 in characteristic `2`. -/
theorem gms22_negative_control_zmod2_dim3_perRank1 :
    ∃ S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)),
      maxGenRank (trivWeight (ZMod 2)) S ≤ 1 ∧ Module.finrank (ZMod 2) S = 1 * 3 ∧
      ¬ (∃ I : Finset (Fin 3), I.card = 1 ∧
        (S = rowStripSpace (ZMod 2) I ∨ S = colStripSpace (ZMod 2) I)) := by
  let B : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun j =>
    Matrix.of fun _ c => if c = j then 1 else 0
  let S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) := Submodule.span (ZMod 2) (Set.range B)
  have hli : LinearIndependent (ZMod 2) B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrFun (congrFun hc 0) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, B,
      Matrix.of_apply] at hj
    rw [Finset.sum_eq_single j (fun k _ hne => by simp [hne.symm]) (fun h => absurd (Finset.mem_univ _) h)] at hj
    simpa using hj
  have hrk : maxGenRank (trivWeight (ZMod 2)) S ≤ 1 := by
    rw [maxGenRank_le_iff]
    intro A hA
    rw [Submodule.mem_span_range_iff_exists_fun] at hA
    obtain ⟨c, rfl⟩ := hA
    rw [genRank_le_iff]
    intro r hr R C hR hC
    rw [charTwo_per_eq_det]
    have hr2 : 2 ≤ r := hr
    have hrow_eq : (submatrixOrdered (∑ j : Fin 3, c j • B j) R C hR hC) ⟨0, by omega⟩ =
        (submatrixOrdered (∑ j : Fin 3, c j • B j) R C hR hC) ⟨1, by omega⟩ := by
      ext b
      simp only [submatrixOrdered, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, B, Matrix.of_apply]
    have h0r : 0 < r := by omega
    have h1r : 1 < r := by omega
    exact Matrix.det_zero_of_row_eq (by simp [Fin.ext_iff] : (⟨0, h0r⟩ : Fin r) ≠ ⟨1, h1r⟩) hrow_eq
  have hdim : Module.finrank (ZMod 2) S = 1 * 3 := by
    have hfl := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    rw [Set.finrank] at hfl
    dsimp [S]
    rw [hfl, Fintype.card_fin]
  refine ⟨S, hrk, hdim, ?_⟩
  have hones : (B 0 + B 1 + B 2) ∈ S :=
    S.add_mem (S.add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.subset_span ⟨2, rfl⟩)
  rintro ⟨I, hI, hrow | hcol⟩
  · have hS0 := hrow ▸ hones
    have h0 : (0 : Fin 3) ∈ I := hS0 0 0 (by decide)
    have h1 : (1 : Fin 3) ∈ I := hS0 1 0 (by decide)
    have h2 : (2 : Fin 3) ∈ I := hS0 2 0 (by decide)
    have huniv : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by fin_cases x <;> assumption
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hI
    omega
  · have hS0 := hcol ▸ hones
    have h0 : (0 : Fin 3) ∈ I := hS0 0 0 (by decide)
    have h1 : (1 : Fin 3) ∈ I := hS0 0 1 (by decide)
    have h2 : (2 : Fin 3) ∈ I := hS0 0 2 (by decide)
    have huniv : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by fin_cases x <;> assumption
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hI
    omega

end PermFlandersEquality

/-! ## Section 4: Alternating Graphical Spaces, Erdős–Gallai Bound, and Sharpness -/

section AltGraphSpaces

/-- Over every commutative ring `R` (including fields of characteristic `2`), every odd-order
alternating matrix has determinant `0`. -/
theorem alt_det_eq_zero_of_odd {r : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin r) (Fin r) R) (hP : IsAlternating P) (hr : r % 2 = 1) :
    P.det = 0 := by
  classical
  rw [Matrix.det_apply']
  let f : Equiv.Perm (Fin r) → R := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin r, P (σ i) i
  have hsum : (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : R) *
      ∏ i : Fin r, P (σ i) i) = ∑ σ : Equiv.Perm (Fin r), f σ := rfl
  rw [hsum]
  refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ (fun σ _ => Finset.mem_univ _)
    (fun σ _ => inv_inv σ)
  · intro σ _
    change ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i : Fin r, P (σ i) i) +
      ((Equiv.Perm.sign σ⁻¹ : ℤ) : R) * (∏ i : Fin r, P (σ⁻¹ i) i) = 0
    have hsign : ((Equiv.Perm.sign σ⁻¹ : ℤ) : R) = ((Equiv.Perm.sign σ : ℤ) : R) := by
      rw [Equiv.Perm.sign_inv]
    have hprod_inv : (∏ i : Fin r, P (σ⁻¹ i) i) = -(∏ i : Fin r, P (σ i) i) := by
      have hre : (∏ i : Fin r, P (σ⁻¹ i) i) = ∏ i : Fin r, P i (σ i) := by
        refine (Fintype.prod_equiv σ (fun i => P i (σ i)) (fun i => P (σ⁻¹ i) i)
          fun i => ?_).symm
        simp
      rw [hre]
      have hneg : (∏ i : Fin r, P i (σ i)) = ∏ i : Fin r, -P (σ i) i :=
        Finset.prod_congr rfl fun i _ => hP.2 i (σ i)
      rw [hneg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
        Odd.neg_one_pow (Nat.odd_iff.mpr hr), neg_one_mul]
    rw [hsign, hprod_inv, mul_neg, add_neg_cancel]
  · intro σ _ hnz hinv
    exfalso
    have hfix : ∃ i₀ : Fin r, σ i₀ = i₀ := by
      by_contra hnofix
      push Not at hnofix
      let U : Finset (Fin r) := Finset.univ.filter fun i => i < σ i
      let D : Finset (Fin r) := Finset.univ.filter fun i => σ i < i
      have hdisj : Disjoint U D := Finset.disjoint_left.mpr fun i hiU hiD =>
        lt_asymm (Finset.mem_filter.mp hiU).2 (Finset.mem_filter.mp hiD).2
      have hcov : U ∪ D = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun i => Finset.mem_union.mpr ?_
        rcases lt_or_gt_of_ne (hnofix i).symm with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hsq : ∀ i : Fin r, σ (σ i) = i := fun i => by
        calc σ (σ i) = σ (σ⁻¹ i) := by rw [hinv]
          _ = i := σ.apply_symm_apply i
      have himg : U.image σ = D := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U, D]
        constructor
        · rintro ⟨i, hi, rfl⟩; rwa [hsq i]
        · intro hj; exact ⟨σ j, by rwa [hsq j], hsq j⟩
      have hU_eq_D : D.card = U.card := by
        rw [← himg, Finset.card_image_of_injective U σ.injective]
      have hcard : r = 2 * U.card := by
        calc r = (Finset.univ : Finset (Fin r)).card := (Fintype.card_fin r).symm
          _ = (U ∪ D).card := by rw [hcov]
          _ = U.card + D.card := Finset.card_union_of_disjoint hdisj
          _ = 2 * U.card := by rw [hU_eq_D]; omega
      omega
    obtain ⟨i₀, hi₀⟩ := hfix
    have hprod0 : (∏ i : Fin r, P (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, hP.1 i₀])
    apply hnz
    dsimp [f]
    rw [hprod0, mul_zero]

private theorem alt_submatrix_det_ne_zero {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsAlternating A) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → Fin n),
      Function.Injective a ∧ Fintype.card κ = A.rank ∧ (A.submatrix a a).det ≠ 0 := by
  classical
  obtain ⟨κ₀, a₀, ha₀_inj, hsp, hli⟩ := exists_linearIndependent' F A.row
  have hfin : Finite κ₀ := Finite.of_injective a₀ ha₀_inj
  have : Fintype κ₀ := Fintype.ofFinite κ₀
  have hcard_k : Fintype.card κ₀ = A.rank := by
    have hfl := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    rw [Set.finrank, hsp] at hfl
    rw [Matrix.rank_eq_finrank_span_row, hfl]
  let eκ : κ₀ ≃ Fin (Fintype.card κ₀) := Fintype.equivFin κ₀
  let a : Fin (Fintype.card κ₀) → Fin n := a₀ ∘ eκ.symm
  have ha_inj : Function.Injective a := ha₀_inj.comp eκ.symm.injective
  have hli' : LinearIndependent F (A.row ∘ a) := hli.comp eκ.symm eκ.symm.injective
  have hsp' : Submodule.span F (Set.range (A.row ∘ a)) = Submodule.span F (Set.range A.row) := by
    have hrange : Set.range (A.row ∘ a) = Set.range (A.row ∘ a₀) := by
      change Set.range ((A.row ∘ a₀) ∘ eκ.symm) = Set.range (A.row ∘ a₀)
      exact eκ.symm.surjective.range_comp _
    rw [hrange, hsp]
  let P : Matrix (Fin (Fintype.card κ₀)) (Fin (Fintype.card κ₀)) F := A.submatrix a a
  have hker : ∀ v : Fin (Fintype.card κ₀) → F, P *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hsum_row : (∑ i : Fin (Fintype.card κ₀), v i • (A.row ∘ a) i) = 0 := by
      ext k
      have hk_mem : A.row k ∈ Submodule.span F (Set.range (A.row ∘ a)) := by
        rw [hsp']
        exact Submodule.subset_span ⟨k, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hk_mem
      obtain ⟨c, hc⟩ := hk_mem
      have hkc : ∀ j, (∑ i, c i • A (a i)) j = A k j := fun j => congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
        Matrix.row_apply]
      calc (∑ i, v i * A (a i) k)
          = ∑ i, v i * (-A k (a i)) := Finset.sum_congr rfl fun i _ => by rw [hA.2 (a i) k]
        _ = -(∑ i, v i * A k (a i)) := by simp [mul_neg, Finset.sum_neg_distrib]
        _ = -(∑ i, v i * ∑ j, c j * A (a j) (a i)) := by
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            have := hkc (a i)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
            rw [← this]
        _ = -(∑ j, c j * (P *ᵥ v) j) := by
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, P, Matrix.submatrix_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by
            rw [Finset.sum_eq_zero (fun j _ => by simp [congrFun hv j]), neg_zero]
    exact funext (Fintype.linearIndependent_iff.mp hli' v hsum_row)
  have hinj : Function.Injective P.mulVecLin :=
    LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr hker)
  let eqv := LinearEquiv.ofBijective P.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B := LinearMap.toMatrix' (eqv.symm : (Fin (Fintype.card κ₀) → F) →ₗ[F] (Fin (Fintype.card κ₀) → F))
  have hPB : P * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    change P.mulVecLin.comp (LinearMap.toMatrix'.symm (LinearMap.toMatrix' eqv.symm.toLinearMap)) = _
    rw [LinearMap.toMatrix'.symm_apply_apply]
    exact LinearMap.ext fun v => eqv.apply_symm_apply v
  exact ⟨Fin (Fintype.card κ₀), inferInstance, inferInstance, a, ha_inj,
    (Fintype.card_fin _).trans hcard_k, Matrix.det_ne_zero_of_right_inverse hPB⟩

/-- For every alternating matrix `A` supported on `E` over **every** field `F`,
`A.rank ≤ 2 * graphMatchingNum E`. -/
theorem alt_rank_le_two_mul_graphMatchingNum {n : ℕ} {F : Type*} [Field F]
    {E : Finset (Sym2 (Fin n))} {A : Matrix (Fin n) (Fin n) F}
    (hA : IsAlternating A) (hAE : ∀ i j, A i j ≠ 0 → s(i, j) ∈ E) :
    A.rank ≤ 2 * graphMatchingNum E := by
  classical
  obtain ⟨κ, _, _, a, ha_inj, hcard_k, hdet_ne⟩ := alt_submatrix_det_ne_zero hA
  let r := Fintype.card κ
  let e : Fin r ≃ κ := (Fintype.equivFin κ).symm
  let P : Matrix (Fin r) (Fin r) F := (A.submatrix a a).submatrix e e
  have hP_alt : IsAlternating P := ⟨fun i => hA.1 _, fun i j => hA.2 _ _⟩
  have hP_det : P.det ≠ 0 := by
    rwa [Matrix.det_submatrix_equiv_self e (A.submatrix a a)]
  have hreven : r % 2 = 0 := by
    by_contra hodd
    have h1 : r % 2 = 1 := by omega
    exact hP_det (alt_det_eq_zero_of_odd P hP_alt h1)
  let t := r / 2
  have h2t : r = 2 * t := by omega
  let e₂ : Fin (2 * t) ≃ Fin r := finCongr h2t.symm
  let Q : Matrix (Fin (2 * t)) (Fin (2 * t)) F := P.submatrix e₂ e₂
  have hQ_alt : IsAlternating Q := ⟨fun i => hP_alt.1 _, fun i j => hP_alt.2 _ _⟩
  have hQ_det : Q.det ≠ 0 := by
    rwa [Matrix.det_submatrix_equiv_self e₂ P]
  have hpf_ne : pfaffian Q ≠ 0 := by
    intro h0
    apply hQ_det
    rw [det_eq_pfaffian_sq Q hQ_alt, h0]
    simp
  obtain ⟨σ, _, hσ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpf_ne
  have hterm_nz : ∀ j : Fin t, Q (σ.1 ⟨2 * j.1, by omega⟩) (σ.1 ⟨2 * j.1 + 1, by omega⟩) ≠ 0 := by
    intro j hj
    apply hσ_ne
    unfold pfTerm
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
  let emb : Fin (2 * t) → Fin n := a ∘ e ∘ e₂
  have hemb_inj : Function.Injective emb := ha_inj.comp (e.injective.comp e₂.injective)
  let edge : Fin t → Sym2 (Fin n) := fun j =>
    s(emb (σ.1 ⟨2 * j.1, by omega⟩), emb (σ.1 ⟨2 * j.1 + 1, by omega⟩))
  let M : Finset (Sym2 (Fin n)) := Finset.univ.image edge
  have hedge_inj : Function.Injective edge := fun j₁ j₂ heq => by
    by_contra hne
    have hmem : emb (σ.1 ⟨2 * j₁.1, by omega⟩) ∈ edge j₂ := by
      rw [← heq]; simp [edge, Sym2.mem_iff]
    simp only [edge, Sym2.mem_iff] at hmem
    rcases hmem with h | h <;> have h' := σ.1.injective (hemb_inj h) <;>
      have hv := congrArg Fin.val h' <;> dsimp at hv <;> omega
  have hM : IsLoopMatching (E.filter fun e => ¬ e.IsDiag) M := by
    constructor
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨hAE _ _ (hterm_nz j), ?_⟩
      rw [Sym2.mk_isDiag_iff]
      intro h
      have hv := congrArg Fin.val (σ.1.injective (hemb_inj h))
      dsimp at hv
      omega
    · intro e₁ he₁ e₂' he₂' hne v hv₁ hv₂
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp he₂'
      have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      simp only [edge, Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
        have hv := congrArg Fin.val (σ.1.injective (hemb_inj h)) <;>
        dsimp at hv <;> omega
  have ht_le : t ≤ graphMatchingNum E := by
    unfold graphMatchingNum matchingCount
    calc t = M.card := by
            rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
  calc A.rank = r := hcard_k.symm
    _ = 2 * t := h2t
    _ ≤ 2 * graphMatchingNum E := by omega

/-- **GMS22 Claim 4.1 (`gms22_claim_4_1`):**
Over every field `F` and for every undirected graph `E`, the maximum determinant-rank in the
alternating graphical matrix space `altGraphMatSpace F E` equals `2 * graphMatchingNum E`. -/
theorem gms22_claim_4_1 {n : ℕ} (F : Type*) [Field F] (E : Finset (Sym2 (Fin n))) :
    maxGenRank (sgnWeight F) (altGraphMatSpace F E) = 2 * graphMatchingNum E := by
  classical
  apply le_antisymm
  · rw [maxGenRank_le_iff]
    intro A hA
    rw [genRank_sgn_eq_rank]
    exact alt_rank_le_two_mul_graphMatchingNum hA.1 hA.2
  · let E₀ := E.filter fun e => ¬ e.IsDiag
    let S := altGraphMatSpace F E
    have halt : ∀ A ∈ S, IsAlternating A := fun _ h => h.1
    have hsub : E₀ ⊆ matchingEdges S := by
      intro e he
      have he_nd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
      have he_E : e ∈ E := (Finset.mem_filter.mp he).1
      let B := altEdgeBasis F e
      have hBS : B ∈ S := altEdgeBasis_mem F he_E
      have hB0 : B ≠ 0 := by
        intro h0
        have h1 : B (sym2Min e) (sym2Max e) = 1 := by
          dsimp [B]
          rw [altEdgeBasis_apply_sym2 F e e he_nd]
          simp
        rw [h0] at h1
        exact one_ne_zero h1.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hBS, hB0, ?_⟩
      have h_ord := colexMaxPos_ne_zero B hB0
      have hval : B (colexMaxPos B hB0).1 (colexMaxPos B hB0).2 =
          altEdgeBasis F e (colexMaxPos B hB0).1 (colexMaxPos B hB0).2 := rfl
      rw [hval] at h_ord
      simp only [altEdgeBasis, Matrix.of_apply, he_nd, ↓reduceIte] at h_ord
      by_cases h1 : (colexMaxPos B hB0).1 = sym2Min e ∧ (colexMaxPos B hB0).2 = sym2Max e
      · unfold colexEdge; rw [h1.1, h1.2, mk_sym2Min_sym2Max]
      · by_cases h2 : (colexMaxPos B hB0).1 = sym2Max e ∧ (colexMaxPos B hB0).2 = sym2Min e
        · unfold colexEdge; rw [h2.1, h2.2, Sym2.eq_swap, mk_sym2Min_sym2Max]
        · exfalso; apply h_ord; simp [h1, h2]
    have hm : graphMatchingNum E ≤ matchingCount (matchingEdges S) := by
      unfold graphMatchingNum matchingCount
      refine Finset.sup_mono ?_
      intro M hM
      rw [Finset.mem_filter] at hM ⊢
      exact ⟨hM.1, hM.2.1.trans hsub, hM.2.2⟩
    obtain ⟨A, hAS, hrank⟩ := meshulam17_thm1_2_alternating S halt
    calc 2 * graphMatchingNum E ≤ 2 * matchingCount (matchingEdges S) := by omega
      _ ≤ A.rank := hrank
      _ = genRank (sgnWeight F) A := (genRank_sgn_eq_rank A).symm
      _ ≤ maxGenRank (sgnWeight F) S := genRank_le_maxGenRank (sgnWeight F) hAS

/-- **GMS22 Theorem 4.2 (`gms22_thm_4_2`):**
For every alternating matrix subspace `U` over an arbitrary field `F`, twice the simple
matching number of its leading lexicographic graph is at most `maxGenRank (sgnWeight F) U`. -/
theorem gms22_thm_4_2 {n : ℕ} {F : Type*} [Field F]
    (U : Submodule F (Matrix (Fin n) (Fin n) F)) (halt : ∀ A ∈ U, IsAlternating A) :
    2 * graphMatchingNum (leadingLexGraph U) ≤ maxGenRank (sgnWeight F) U := by
  classical
  have hws : ∀ A ∈ U, IsWeaklySymmetric A := fun A hA i j => by
    have hij := (halt A hA).2 i j
    exact ⟨fun h => neg_eq_zero.mp (h ▸ hij).symm,
      fun h => by rw [hij, h, neg_zero]⟩
  have hnd : ∀ e ∈ leadingLexGraph U, ¬ e.IsDiag := by
    intro e he
    obtain ⟨A, hAU, hA0, rfl⟩ := (Finset.mem_filter.mp he).2
    rw [Sym2.mk_isDiag_iff]
    intro heq
    have hnz := leadingLexPos_ne_zero A hA0
    rw [heq] at hnz
    exact hnz ((halt A hAU).1 _)
  have hgraph_eq : graphMatchingNum (leadingLexGraph U) = matchingCount (leadingLexGraph U) := by
    unfold graphMatchingNum
    rw [Finset.filter_true_of_mem hnd]
  let Urev := U.map (revMatLinearEquiv n F).toLinearMap
  have hUrev_alt : ∀ B ∈ Urev, IsAlternating B := by
    rintro B ⟨A, hAU, rfl⟩
    exact revMat_isAlternating (halt A hAU)
  obtain ⟨B, hBUrev, hBrank⟩ := meshulam17_thm1_2_alternating Urev hUrev_alt
  obtain ⟨A, hAU, rfl⟩ := hBUrev
  have hm := matchingCount_revMat_ge_leadingLexGraph U hws
  have hm' : matchingCount (leadingLexGraph U) ≤ matchingCount (matchingEdges Urev) := hm
  calc 2 * graphMatchingNum (leadingLexGraph U)
      = 2 * matchingCount (leadingLexGraph U) := by rw [hgraph_eq]
    _ ≤ 2 * matchingCount (matchingEdges Urev) := by omega
    _ ≤ (revMatLinearEquiv n F A).rank := hBrank
    _ = A.rank := revMat_rank_eq A
    _ = genRank (sgnWeight F) A := (genRank_sgn_eq_rank A).symm
    _ ≤ maxGenRank (sgnWeight F) U := genRank_le_maxGenRank (sgnWeight F) hAU

/-- When `¬ HasAtLeastCard F 3` (over `GF(2)`), every nonvanishing weight `ω` agrees with the
ordinary rank, so Theorem 4.2 extends automatically from `sgnWeight F` to all nonvanishing `ω`. -/
theorem gms22_thm_4_2_not_atLeast3 {n : ℕ} {F : Type*} [Field F]
    (hF : ¬ HasAtLeastCard F 3) (ω : WeightSeq F) (hω : NonvanishingWeight ω)
    (U : Submodule F (Matrix (Fin n) (Fin n) F)) (halt : ∀ A ∈ U, IsAlternating A) :
    2 * graphMatchingNum (leadingLexGraph U) ≤ maxGenRank ω U := by
  have hgen : ∀ A : Matrix (Fin n) (Fin n) F, genRank ω A = genRank (sgnWeight F) A := by
    intro A
    have hwit : ∀ r, hasGenRankWitness ω A r ↔ hasGenRankWitness (sgnWeight F) A r := by
      intro r
      unfold hasGenRankWitness
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · have hne : ∀ I J (hI : I.card = r) (hJ : J.card = r),
            schurFunc (ω r) (submatrixOrdered A I J hI hJ) ≠ 0 ↔
              schurFunc (sgnWeight F r) (submatrixOrdered A I J hI hJ) ≠ 0 := by
          intro I J hI hJ
          rw [schurFunc_eq_det_of_not_atLeast3 hF (hω r),
            schurFunc_eq_det_of_not_atLeast3 hF (sgnWeight_nonvanishing F r)]
        constructor <;> rintro (hrz | ⟨hr1, I, J, hI, hJ, hsch⟩)
        · exact Or.inl hrz
        · exact Or.inr ⟨hr1, I, J, hI, hJ, (hne I J hI hJ).mp hsch⟩
        · exact Or.inl hrz
        · exact Or.inr ⟨hr1, I, J, hI, hJ, (hne I J hI hJ).mpr hsch⟩
    unfold genRank
    congr 1
    ext r
    simp only [Finset.mem_filter, hwit]
  have hmax : maxGenRank ω U = maxGenRank (sgnWeight F) U := by
    apply le_antisymm
    · rw [maxGenRank_le_iff]
      intro A hAU
      rw [hgen A]
      exact genRank_le_maxGenRank (sgnWeight F) hAU
    · rw [maxGenRank_le_iff]
      intro A hAU
      rw [← hgen A]
      exact genRank_le_maxGenRank ω hAU
  rw [hmax]
  exact gms22_thm_4_2 U halt

private def graphDeg {n : ℕ} (G : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => s(v, w) ∈ G).card

private theorem card_coveredVerts_eq {n : ℕ} {G M : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ G, ¬ e.IsDiag) (hM : IsLoopMatching G M) :
    (coveredVerts M).card = 2 * M.card := by
  classical
  have hbi : coveredVerts M = M.biUnion edgeFinset := by
    ext v; simp [coveredVerts, edgeFinset]
  rw [hbi, Finset.card_biUnion]
  · calc ∑ e ∈ M, (edgeFinset e).card
        = ∑ _ ∈ M, 2 := Finset.sum_congr rfl fun e he => by
            have hd := hsimple e (hM.1 he)
            induction e using Sym2.ind with
            | _ a b =>
                have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hd
                rw [edgeFinset_card]
                simp [hne]
      _ = M.card * 2 := Finset.sum_const 2
      _ = 2 * M.card := mul_comm _ _
  · intro e₁ he₁ e₂ he₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [edgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v hv₁ hv₂

private theorem two_mul_filter_edges_within_le {n : ℕ} {G : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ G, ¬ e.IsDiag) (S : Finset (Fin n)) :
    2 * (G.filter fun e => ∀ v ∈ e, v ∈ S).card ≤ S.card * (S.card - 1) := by
  have hsub : (G.filter fun e => ∀ v ∈ e, v ∈ S) ⊆
      Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimple e he'.1, he'.2⟩
  have hle := Finset.card_le_card hsub
  have heq := two_mul_clique_edges_card S
  omega

private theorem isLoopMatching_insert_of_disj {n : ℕ} {G M : Finset (Sym2 (Fin n))}
    {u v : Fin n} (hM : IsLoopMatching G M) (hG : s(u, v) ∈ G)
    (hu : u ∉ coveredVerts M) (hv : v ∉ coveredVerts M) :
    IsLoopMatching G (insert s(u, v) M) ∧
    (insert s(u, v) M).card = M.card + 1 ∧
    coveredVerts (insert s(u, v) M) = insert u (insert v (coveredVerts M)) := by
  have hnotM : s(u, v) ∉ M := fun h =>
    hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(u, v), h, by simp [Sym2.mem_iff]⟩)
  have hM' : IsLoopMatching G (insert s(u, v) M) := by
    refine ⟨Finset.insert_subset_iff.mpr ⟨hG, hM.1⟩, ?_⟩
    intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp he₂ with rfl | h2
    · exact hne rfl
    · have hxcov : x ∈ coveredVerts M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, h2, hx₂⟩
      rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> [exact hu hxcov; exact hv hxcov]
    · have hxcov : x ∈ coveredVerts M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, h1, hx₁⟩
      rcases Sym2.mem_iff.mp hx₂ with rfl | rfl <;> [exact hu hxcov; exact hv hxcov]
    · exact hM.2 e₁ h1 e₂ h2 hne x hx₁ hx₂
  have hcov : coveredVerts (insert s(u, v) M) = insert u (insert v (coveredVerts M)) := by
    ext x
    simp only [coveredVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨e, rfl | heM, hxe⟩
      · rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨e, heM, hxe⟩)
    · rintro (rfl | rfl | ⟨e, heM, hxe⟩)
      · exact ⟨s(x, v), Or.inl rfl, by rw [Sym2.mem_iff]; exact Or.inl rfl⟩
      · exact ⟨s(u, x), Or.inl rfl, by rw [Sym2.mem_iff]; exact Or.inr rfl⟩
      · exact ⟨e, Or.inr heM, hxe⟩
  exact ⟨hM', Finset.card_insert_of_notMem hnotM, hcov⟩

private theorem greedy_extend_matching_real {n : ℕ} {G : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ G, ¬ e.IsDiag) (S : Finset (Fin n)) :
    ∀ M₀ : Finset (Sym2 (Fin n)),
      IsLoopMatching G M₀ → Disjoint (coveredVerts M₀) S →
      (∀ v ∈ S, (coveredVerts M₀).card + 2 * S.card - 1 ≤ graphDeg G v) →
      ∃ M : Finset (Sym2 (Fin n)), IsLoopMatching G M ∧ M.card = M₀.card + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro M₀ hM₀ _ _
      exact ⟨M₀, hM₀, by simp⟩
  | @insert v S' hv ih =>
      intro M₀ hM₀ hdisj hdeg
      let U := coveredVerts M₀
      have hvU : v ∉ U := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self v S')
      have hcardS : (insert v S').card = S'.card + 1 := Finset.card_insert_of_notMem hv
      have hforbid_lt : (U ∪ S').card < (Finset.univ.filter fun w => s(v, w) ∈ G).card := by
        have h1 : (U ∪ S').card ≤ U.card + S'.card := Finset.card_union_le U S'
        have h2 : graphDeg G v ≥ U.card + 2 * (S'.card + 1) - 1 := by
          simpa [U, hcardS] using hdeg v (Finset.mem_insert_self v S')
        change (Finset.univ.filter fun w => s(v, w) ∈ G).card ≥ U.card + 2 * (S'.card + 1) - 1 at h2
        omega
      have hdiff_ne : ((Finset.univ.filter fun w => s(v, w) ∈ G) \ (U ∪ S')).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle := Finset.card_le_card hempty
        omega
      obtain ⟨w, hw⟩ := hdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union] at hw
      rcases hw with ⟨⟨_, hvwG⟩, hw_not⟩
      have hwU : w ∉ U := fun h => hw_not (Or.inl h)
      have hwS' : w ∉ S' := fun h => hw_not (Or.inr h)
      have hvw_ne : v ≠ w := fun heq => by
        subst heq; exact hsimple s(v, v) hvwG (by simp [Sym2.mk_isDiag_iff])
      obtain ⟨hM₁, hM₁_card, hcov₁⟩ := isLoopMatching_insert_of_disj hM₀ hvwG hvU hwU
      have hdisj₁ : Disjoint (coveredVerts (insert s(v, w) M₀)) S' := by
        rw [hcov₁, Finset.disjoint_left]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv
        · rcases Finset.mem_insert.mp hx' with rfl | hxU
          · exact hwS'
          · exact fun hS => (Finset.disjoint_left.mp hdisj) hxU (Finset.mem_insert_of_mem hS)
      have hv_notU' : v ∉ insert w U := fun h => (Finset.mem_insert.mp h).elim hvw_ne hvU
      have hcard₁ : (coveredVerts (insert s(v, w) M₀)).card = U.card + 2 := by
        rw [hcov₁, Finset.card_insert_of_notMem hv_notU', Finset.card_insert_of_notMem hwU]
      have hdeg₁ : ∀ x ∈ S',
          (coveredVerts (insert s(v, w) M₀)).card + 2 * S'.card - 1 ≤ graphDeg G x := by
        intro x hx
        have hdx := hdeg x (Finset.mem_insert_of_mem hx)
        rw [hcard₁]
        rw [hcardS] at hdx
        change U.card + 2 * (S'.card + 1) - 1 ≤ graphDeg G x at hdx
        omega
      obtain ⟨M, hM, hMcard⟩ := ih (insert s(v, w) M₀) hM₁ hdisj₁ hdeg₁
      refine ⟨M, hM, ?_⟩
      rw [hMcard, hM₁_card, hcardS]
      omega

private theorem erdos_gallai_high_deg_card_le {n k : ℕ} {G : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ G, ¬ e.IsDiag) (hk : matchingCount G ≤ k) :
    (Finset.univ.filter fun v : Fin n => 2 * k < graphDeg G v).card ≤ k := by
  classical
  let I := Finset.univ.filter fun v : Fin n => 2 * k < graphDeg G v
  by_contra hlt
  change ¬ (I.card ≤ k) at hlt
  have hge : k + 1 ≤ I.card := by omega
  obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hM0 : IsLoopMatching G ∅ := ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hcov0 : coveredVerts (∅ : Finset (Sym2 (Fin n))) = ∅ := by
    ext x; simp [coveredVerts]
  have hdegT : ∀ v ∈ T, (coveredVerts (∅ : Finset (Sym2 (Fin n)))).card + 2 * T.card - 1 ≤
      graphDeg G v := fun v hv => by
    have hvI := (Finset.mem_filter.mp (hTI hv)).2
    rw [hcov0, Finset.card_empty, hTcard]
    omega
  obtain ⟨M, hM, hMcard⟩ :=
    greedy_extend_matching_real hsimple T ∅ hM0 (by rw [hcov0]; exact Finset.disjoint_empty_left _) hdegT
  rw [Finset.card_empty, zero_add, hTcard] at hMcard
  have hle : M.card ≤ matchingCount G :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
  omega

private theorem erdos_gallai_delete_high_deg {n k : ℕ} {G : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ G, ¬ e.IsDiag) (hk : matchingCount G ≤ k) :
    matchingCount (G.filter fun e => ∀ v ∈ e, ¬ (2 * k < graphDeg G v)) ≤
      k - (Finset.univ.filter fun v : Fin n => 2 * k < graphDeg G v).card := by
  classical
  let I := Finset.univ.filter fun v : Fin n => 2 * k < graphDeg G v
  let G₀ := G.filter fun e => ∀ v ∈ e, ¬ (2 * k < graphDeg G v)
  have hs_le : I.card ≤ k := erdos_gallai_high_deg_card_le hsimple hk
  unfold matchingCount
  refine Finset.sup_le fun M₀ hM₀_mem => ?_
  have hM₀ := (Finset.mem_filter.mp hM₀_mem).2
  have hM₀_G : IsLoopMatching G M₀ := ⟨hM₀.1.trans (Finset.filter_subset _ _), hM₀.2⟩
  by_contra hgt
  change ¬ (M₀.card ≤ k - I.card) at hgt
  have hM₀_ge : k - I.card + 1 ≤ M₀.card := by omega
  obtain ⟨M₁, hM₁_sub, hM₁_card⟩ := Finset.exists_subset_card_eq hM₀_ge
  have hM₁_G : IsLoopMatching G M₁ :=
    ⟨hM₁_sub.trans hM₀_G.1, fun e₁ he₁ e₂ he₂ => hM₀_G.2 e₁ (hM₁_sub he₁) e₂ (hM₁_sub he₂)⟩
  have hdisj : Disjoint (coveredVerts M₁) I := by
    rw [Finset.disjoint_left]
    intro v hvM hvI
    obtain ⟨e, heM₁, hve⟩ := (Finset.mem_filter.mp hvM).2
    have heG₀ := (Finset.mem_filter.mp (hM₀.1 (hM₁_sub heM₁))).2
    exact heG₀ v hve (Finset.mem_filter.mp hvI).2
  have hdegI : ∀ v ∈ I, (coveredVerts M₁).card + 2 * I.card - 1 ≤ graphDeg G v := fun v hv => by
    rw [card_coveredVerts_eq hsimple hM₁_G, hM₁_card]
    have hvdeg := (Finset.mem_filter.mp hv).2
    omega
  obtain ⟨M, hM, hMcard⟩ := greedy_extend_matching_real hsimple I M₁ hM₁_G hdisj hdegI
  have hle : M.card ≤ matchingCount G :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
  rw [hM₁_card] at hMcard
  omega

private theorem eg_low_quad (a b k : ℕ) (hr : a + b ≤ k) :
    2 * k * a + 2 * a * b + 2 * b + b * (2 * b - 1) ≤ k * (2 * k + 1) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hka : 2 * k * a ≤ 2 * k * k := Nat.mul_le_mul_left (2 * k) hr
    nlinarith
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hsub : b * (2 * b - 1) + b = 2 * b * b := by
      zify [show 1 ≤ 2 * b by omega]; ring
    have h1 : 2 * b * (a + b) ≤ 2 * b * k := Nat.mul_le_mul_left (2 * b) hr
    have h2 : 2 * k * (a + b) ≤ 2 * k * k := Nat.mul_le_mul_left (2 * k) hr
    have hcomb : 2 * a * b + 2 * b + b * (2 * b - 1) = 2 * b * (a + b) + b := by
      calc 2 * a * b + 2 * b + b * (2 * b - 1)
          = 2 * a * b + b + (b * (2 * b - 1) + b) := by ring
        _ = 2 * a * b + b + 2 * b * b := by rw [hsub]
        _ = 2 * b * (a + b) + b := by ring
    have hbk : b ≤ k := by omega
    calc 2 * k * a + 2 * a * b + 2 * b + b * (2 * b - 1)
        = 2 * k * a + (2 * a * b + 2 * b + b * (2 * b - 1)) := by ring
      _ = 2 * k * a + (2 * b * (a + b) + b) := by rw [hcomb]
      _ ≤ 2 * k * a + (2 * b * k + b) := by linarith
      _ = 2 * k * (a + b) + b := by ring
      _ ≤ 2 * k * k + k := by linarith
      _ = k * (2 * k + 1) := by ring

private theorem erdos_gallai_low_deg_case {n k : ℕ} {G : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ G, ¬ e.IsDiag) (hk : matchingCount G ≤ k)
    (hlow : ∀ v : Fin n, graphDeg G v ≤ 2 * k) :
    G.card ≤ k * (2 * k + 1) := by
  classical
  have hne : (Finset.univ.filter (IsLoopMatching G)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hM_mem, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hM : IsLoopMatching G M := (Finset.mem_filter.mp hM_mem).2
  have hM_max : ∀ M', IsLoopMatching G M' → M'.card ≤ M.card := fun M' hM' => by
    have hle : M'.card ≤ matchingCount G :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)
    unfold matchingCount at hle
    rw [hsup] at hle
    exact hle
  let U : Finset (Fin n) := Finset.univ \ coveredVerts M
  let nbrsU : Fin n → Finset (Fin n) := fun v => U.filter fun w => s(v, w) ∈ G
  have hU_indep : ∀ x ∈ U, ∀ y ∈ U, s(x, y) ∉ G := by
    intro x hx y hy hxyG
    have hxU : x ∉ coveredVerts M := (Finset.mem_sdiff.mp hx).2
    have hyU : y ∉ coveredVerts M := (Finset.mem_sdiff.mp hy).2
    obtain ⟨hM', hcard, _⟩ := isLoopMatching_insert_of_disj hM hxyG hxU hyU
    have hle := hM_max _ hM'
    omega
  have hcov_erase : ∀ e ∈ M, ∀ e' ∈ M.erase e, ∀ x ∈ e', x ∉ e := by
    intro e heM e' he' x hx hxe
    exact hM.2 e' (Finset.mem_erase.mp he').2 e heM (Finset.mem_erase.mp he').1 x hx hxe
  have hno_two_one : ∀ e ∈ M, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      2 ≤ (nbrsU u).card → (nbrsU v).card = 0 := by
    intro e heM u hu v hv huv h2u
    by_contra h0
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hw₂U : w₂ ∈ U := (Finset.mem_filter.mp hw₂).1
    have hvw₂G : s(v, w₂) ∈ G := (Finset.mem_filter.mp hw₂).2
    have hcard_er : 1 ≤ ((nbrsU u).erase w₂).card := by
      have h2' : 2 ≤ (nbrsU u).card := h2u
      have hsub : nbrsU u ⊆ insert w₂ ((nbrsU u).erase w₂) := fun y hy =>
        if h : y = w₂ then h ▸ Finset.mem_insert_self _ _
        else Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hy⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hcard_er
    have hw₁₂ : w₁ ≠ w₂ := (Finset.mem_erase.mp hw₁).1
    have hw₁U : w₁ ∈ U := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁).2).1
    have huw₁G : s(u, w₁) ∈ G := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁).2).2
    let M₀ := M.erase e
    have hM₀ : IsLoopMatching G M₀ :=
      ⟨(Finset.erase_subset e M).trans hM.1, fun e₁ he₁ e₂ he₂ =>
        hM.2 e₁ (Finset.mem_erase.mp he₁).2 e₂ (Finset.mem_erase.mp he₂).2⟩
    have hcov0 : ∀ x, x ∈ coveredVerts M₀ → x ∈ coveredVerts M ∧ x ∉ e := fun x hx => by
      obtain ⟨e', he', hxe'⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', (Finset.mem_erase.mp he').2, hxe'⟩,
        hcov_erase e heM e' he' x hxe'⟩
    have hu0 : u ∉ coveredVerts M₀ := fun h => (hcov0 u h).2 hu
    have hw₁0 : w₁ ∉ coveredVerts M₀ := fun h => (Finset.mem_sdiff.mp hw₁U).2 (hcov0 w₁ h).1
    obtain ⟨hM₁, hcard₁, hcov₁⟩ := isLoopMatching_insert_of_disj hM₀ huw₁G hu0 hw₁0
    have hvM : v ∈ coveredVerts M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heM, hv⟩
    have hv_ne_w₁ : v ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw₁U).2 (h ▸ hvM)
    have hu_ne_w₂ : u ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw₂U).2 (h ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heM, hu⟩)
    have hv1 : v ∉ coveredVerts (insert s(u, w₁) M₀) := by
      rw [hcov₁]
      intro h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact huv rfl
      · rcases Finset.mem_insert.mp h' with rfl | h0'
        · exact hv_ne_w₁ rfl
        · exact (hcov0 v h0').2 hv
    have hw₂1 : w₂ ∉ coveredVerts (insert s(u, w₁) M₀) := by
      rw [hcov₁]
      intro h
      rcases Finset.mem_insert.mp h with h' | h'
      · exact hu_ne_w₂ h'.symm
      · rcases Finset.mem_insert.mp h' with h'' | h0'
        · exact hw₁₂ h''.symm
        · exact (Finset.mem_sdiff.mp hw₂U).2 (hcov0 w₂ h0').1
    obtain ⟨hM₂, hcard₂, _⟩ := isLoopMatching_insert_of_disj hM₁ hvw₂G hv1 hw₂1
    have hcard_le := hM_max _ hM₂
    rw [hcard₂, hcard₁, Finset.card_erase_of_mem heM] at hcard_le
    have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨e, heM⟩
    omega
  let rep : Sym2 (Fin n) → Fin n := fun e =>
    if 2 ≤ (nbrsU (sym2Min e)).card then sym2Min e else sym2Max e
  let other : Sym2 (Fin n) → Fin n := fun e =>
    if 2 ≤ (nbrsU (sym2Min e)).card then sym2Max e else sym2Min e
  have hmem_pair : ∀ {e : Sym2 (Fin n)} {x y : Fin n}, s(x, y) = e → x ∈ e ∧ y ∈ e := fun h => by
    rw [← h, Sym2.mem_iff, Sym2.mem_iff]; exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hrep_mem : ∀ e, rep e ∈ e := fun e => by
    obtain ⟨h1, h2⟩ := hmem_pair (mk_sym2Min_sym2Max e)
    dsimp [rep]; split_ifs <;> assumption
  have hother_mem : ∀ e, other e ∈ e := fun e => by
    obtain ⟨h1, h2⟩ := hmem_pair (mk_sym2Min_sym2Max e)
    dsimp [other]; split_ifs <;> assumption
  have hrep_ne_other : ∀ e ∈ M, rep e ≠ other e := fun e he => by
    have hlt := (sym2Min_lt_sym2Max_iff e).mpr (hsimple e (hM.1 he))
    dsimp [rep, other]; split_ifs <;> [exact ne_of_lt hlt; exact ne_of_gt hlt]
  let A := M.filter fun e => 2 ≤ (nbrsU (rep e)).card
  let B := M \ A
  have hA_other0 : ∀ e ∈ A, (nbrsU (other e)).card = 0 := fun e he =>
    hno_two_one e (Finset.mem_filter.mp he).1 (rep e) (hrep_mem e) (other e) (hother_mem e)
      (hrep_ne_other e (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
  have hB_le1 : ∀ e ∈ B, ∀ x ∈ e, (nbrsU x).card ≤ 1 := fun e he x hx => by
    have heM := (Finset.mem_sdiff.mp he).1
    have henotA := (Finset.mem_sdiff.mp he).2
    have hnot2_rep : ¬ (2 ≤ (nbrsU (rep e)).card) := fun h =>
      henotA (Finset.mem_filter.mpr ⟨heM, h⟩)
    have hnot2_min : ¬ (2 ≤ (nbrsU (sym2Min e)).card) := fun h => by
      have : rep e = sym2Min e := by simp [rep, h]
      exact hnot2_rep (this ▸ h)
    have hrep_max : rep e = sym2Max e := by simp [rep, hnot2_min]
    have hnot2_max : ¬ (2 ≤ (nbrsU (sym2Max e)).card) := hrep_max ▸ hnot2_rep
    rw [← mk_sym2Min_sym2Max e] at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
  have hA_other_indep : ∀ e₁ ∈ A, ∀ e₂ ∈ A, s(other e₁, other e₂) ∉ G := by
    intro e₁ he₁ e₂ he₂ hedge
    have he₁M := (Finset.mem_filter.mp he₁).1
    have he₂M := (Finset.mem_filter.mp he₂).1
    have h12 : e₁ ≠ e₂ := fun heq => by
      subst heq; exact hsimple _ hedge (by simp [Sym2.mk_isDiag_iff])
    have hpos1 : 1 ≤ (nbrsU (rep e₁)).card := by
      have h2 := (Finset.mem_filter.mp he₁).2; exact le_trans (by decide) h2
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hpos1
    have hw₁U : w₁ ∈ U := (Finset.mem_filter.mp hw₁).1
    have hw₁G : s(rep e₁, w₁) ∈ G := (Finset.mem_filter.mp hw₁).2
    have hcard_er : 1 ≤ ((nbrsU (rep e₂)).erase w₁).card := by
      have h2 := (Finset.mem_filter.mp he₂).2
      have hsub : nbrsU (rep e₂) ⊆ insert w₁ ((nbrsU (rep e₂)).erase w₁) := fun y hy =>
        if h : y = w₁ then h ▸ Finset.mem_insert_self _ _
        else Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hy⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp hcard_er
    have hw₁₂ : w₁ ≠ w₂ := (Finset.mem_erase.mp hw₂).1.symm
    have hw₂U : w₂ ∈ U := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂).2).1
    have hw₂G : s(rep e₂, w₂) ∈ G := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂).2).2
    let M₀ := (M.erase e₁).erase e₂
    have hM₀ : IsLoopMatching G M₀ :=
      ⟨(Finset.erase_subset e₂ (M.erase e₁)).trans ((Finset.erase_subset e₁ M).trans hM.1),
        fun a ha b hb =>
          hM.2 a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
            b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2⟩
    have hcov0 : ∀ x, x ∈ coveredVerts M₀ → x ∈ coveredVerts M ∧ x ∉ e₁ ∧ x ∉ e₂ := fun x hx => by
      obtain ⟨e', he', hxe'⟩ := (Finset.mem_filter.mp hx).2
      have he'1 := (Finset.mem_erase.mp he').2
      have he'2 : e' ∈ M.erase e₂ :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1, (Finset.mem_erase.mp he'1).2⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', (Finset.mem_erase.mp he'1).2, hxe'⟩,
        hcov_erase e₁ he₁M e' he'1 x hxe', hcov_erase e₂ he₂M e' he'2 x hxe'⟩
    have ho₁0 : other e₁ ∉ coveredVerts M₀ := fun h => (hcov0 _ h).2.1 (hother_mem e₁)
    have ho₂0 : other e₂ ∉ coveredVerts M₀ := fun h => (hcov0 _ h).2.2 (hother_mem e₂)
    obtain ⟨hM₁, hcard₁, hcov₁⟩ := isLoopMatching_insert_of_disj hM₀ hedge ho₁0 ho₂0
    have hnot_eq : ∀ e ∈ M, ∀ w ∈ U, ∀ x ∈ e, x ≠ w := fun e heM w hwU x hxe heq =>
      (Finset.mem_sdiff.mp hwU).2 (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heM, hxe⟩)
    have hdisjM : ∀ x ∈ e₁, ∀ y ∈ e₂, x ≠ y := fun x hx y hy heq =>
      hM.2 e₁ he₁M e₂ he₂M h12 x hx (heq ▸ hy)
    have hr₁1 : rep e₁ ∉ coveredVerts (insert s(other e₁, other e₂) M₀) := by
      rw [hcov₁]; intro h
      rcases Finset.mem_insert.mp h with heq | h'
      · exact hrep_ne_other e₁ he₁M heq
      · rcases Finset.mem_insert.mp h' with heq | h0
        · exact hdisjM (rep e₁) (hrep_mem e₁) (other e₂) (hother_mem e₂) heq
        · exact (hcov0 _ h0).2.1 (hrep_mem e₁)
    have hw₁1 : w₁ ∉ coveredVerts (insert s(other e₁, other e₂) M₀) := by
      rw [hcov₁]; intro h
      rcases Finset.mem_insert.mp h with heq | h'
      · exact (hnot_eq e₁ he₁M w₁ hw₁U _ (hother_mem e₁)) heq.symm
      · rcases Finset.mem_insert.mp h' with heq | h0
        · exact (hnot_eq e₂ he₂M w₁ hw₁U _ (hother_mem e₂)) heq.symm
        · exact (Finset.mem_sdiff.mp hw₁U).2 (hcov0 _ h0).1
    obtain ⟨hM₂, hcard₂, hcov₂⟩ := isLoopMatching_insert_of_disj hM₁ hw₁G hr₁1 hw₁1
    have hr₂2 : rep e₂ ∉ coveredVerts (insert s(rep e₁, w₁) (insert s(other e₁, other e₂) M₀)) := by
      rw [hcov₂, hcov₁]; intro h
      rcases Finset.mem_insert.mp h with heq | h'
      · exact hdisjM (rep e₁) (hrep_mem e₁) (rep e₂) (hrep_mem e₂) heq.symm
      · rcases Finset.mem_insert.mp h' with heq | h''
        · exact hnot_eq e₂ he₂M w₁ hw₁U _ (hrep_mem e₂) heq
        · rcases Finset.mem_insert.mp h'' with heq | h'''
          · exact hdisjM (other e₁) (hother_mem e₁) (rep e₂) (hrep_mem e₂) heq.symm
          · rcases Finset.mem_insert.mp h''' with heq | h0
            · exact hrep_ne_other e₂ he₂M heq
            · exact (hcov0 _ h0).2.2 (hrep_mem e₂)
    have hw₂2 : w₂ ∉ coveredVerts (insert s(rep e₁, w₁) (insert s(other e₁, other e₂) M₀)) := by
      rw [hcov₂, hcov₁]; intro h
      rcases Finset.mem_insert.mp h with heq | h'
      · exact (hnot_eq e₁ he₁M w₂ hw₂U _ (hrep_mem e₁)) heq.symm
      · rcases Finset.mem_insert.mp h' with heq | h''
        · exact hw₁₂ heq.symm
        · rcases Finset.mem_insert.mp h'' with heq | h'''
          · exact (hnot_eq e₁ he₁M w₂ hw₂U _ (hother_mem e₁)) heq.symm
          · rcases Finset.mem_insert.mp h''' with heq | h0
            · exact (hnot_eq e₂ he₂M w₂ hw₂U _ (hother_mem e₂)) heq.symm
            · exact (Finset.mem_sdiff.mp hw₂U).2 (hcov0 _ h0).1
    obtain ⟨hM₃, hcard₃, _⟩ := isLoopMatching_insert_of_disj hM₂ hw₂G hr₂2 hw₂2
    have hcard_le := hM_max _ hM₃
    rw [hcard₃, hcard₂, hcard₁,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, he₂M⟩),
      Finset.card_erase_of_mem he₁M] at hcard_le
    have hge2 : 2 ≤ M.card := by
      have hsub2 : ({e₁, e₂} : Finset (Sym2 (Fin n))) ⊆ M := fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun h => h ▸ he₁M)
          (fun h => (Finset.mem_singleton.mp h) ▸ he₂M)
      have := Finset.card_le_card hsub2
      rwa [Finset.card_pair h12] at this
    omega
  let a := A.card
  let b := B.card
  have hab_eq : a + b = M.card := by
    have hsubA : A ⊆ M := Finset.filter_subset _ _
    dsimp [a, b, B]
    rw [Finset.card_sdiff_of_subset hsubA]
    have hle := Finset.card_le_card hsubA
    omega
  have hr_le : a + b ≤ k := by
    have hle : M.card ≤ matchingCount G :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
    have hle2 := hM_max M hM
    omega
  let A_rep := A.image rep
  let A_other := A.image other
  let VB := B.biUnion edgeFinset
  have hArep_card : A_rep.card = a := Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => by
    by_contra hne
    exact hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne
      (rep e₁) (hrep_mem e₁) (heq ▸ hrep_mem e₂)
  have hAother_card : A_other.card = a := Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => by
    by_contra hne
    exact hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne
      (other e₁) (hother_mem e₁) (heq ▸ hother_mem e₂)
  have hB_match : IsLoopMatching G B :=
    ⟨Finset.sdiff_subset.trans hM.1, fun e₁ he₁ e₂ he₂ =>
      hM.2 e₁ (Finset.mem_sdiff.mp he₁).1 e₂ (Finset.mem_sdiff.mp he₂).1⟩
  have hVB_eq : VB = coveredVerts B := by ext v; simp [VB, coveredVerts, edgeFinset]
  have hVB_card : VB.card = 2 * b := by
    rw [hVB_eq]; exact card_coveredVerts_eq hsimple hB_match
  let G₁ := G.filter fun e => ∃ x ∈ A_rep, x ∈ e
  let G₂ := G.filter fun e => (∃ x ∈ A_other, x ∈ e) ∧ (∃ y ∈ VB, y ∈ e)
  let G₃ := G.filter fun e => (∃ x ∈ VB, x ∈ e) ∧ (∃ y ∈ U, y ∈ e)
  let G₄ := G.filter fun e => ∀ v ∈ e, v ∈ VB
  have hcovG : G ⊆ G₁ ∪ G₂ ∪ G₃ ∪ G₄ := by
    intro e heG
    have he_nd := hsimple e heG
    let u := sym2Min e
    let v := sym2Max e
    have he_eq : s(u, v) = e := mk_sym2Min_sym2Max e
    have hclass : ∀ z : Fin n, z ∈ A_rep ∨ z ∈ A_other ∨ z ∈ VB ∨ z ∈ U := fun z => by
      by_cases hzM : z ∈ coveredVerts M
      · obtain ⟨e₀, he₀M, hze₀⟩ := (Finset.mem_filter.mp hzM).2
        by_cases he₀A : e₀ ∈ A
        · have hdisj : z = rep e₀ ∨ z = other e₀ := by
            have he₀eq : e₀ = s(rep e₀, other e₀) :=
              (mk_eq_of_mem_of_ne (hrep_mem e₀) (hother_mem e₀) (hrep_ne_other e₀ he₀M)).symm
            rw [he₀eq] at hze₀; exact Sym2.mem_iff.mp hze₀
          rcases hdisj with rfl | rfl
          · exact Or.inl (Finset.mem_image_of_mem rep he₀A)
          · exact Or.inr (Or.inl (Finset.mem_image_of_mem other he₀A))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_sdiff.mpr
            ⟨he₀M, he₀A⟩, by simp [edgeFinset, hze₀]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzM⟩)))
    by_cases h1 : ∃ x ∈ A_rep, x ∈ e
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨heG, h1⟩)))
    · have hu_mem : u ∈ e := by rw [← he_eq]; simp [Sym2.mem_iff]
      have hv_mem : v ∈ e := by rw [← he_eq]; simp [Sym2.mem_iff]
      have hu_nA : u ∉ A_rep := fun h => h1 ⟨u, h, hu_mem⟩
      have hv_nA : v ∉ A_rep := fun h => h1 ⟨v, h, hv_mem⟩
      rcases (hclass u).resolve_left hu_nA with huAo | huVB | huU <;>
        rcases (hclass v).resolve_left hv_nA with hvAo | hvVB | hvU
      · obtain ⟨e₁, he₁A, hu_eq⟩ := Finset.mem_image.mp huAo
        obtain ⟨e₂, he₂A, hv_eq⟩ := Finset.mem_image.mp hvAo
        exfalso; exact hA_other_indep e₁ he₁A e₂ he₂A (by rw [hu_eq, hv_eq, he_eq]; exact heG)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨heG, ⟨u, huAo, hu_mem⟩, ⟨v, hvVB, hv_mem⟩⟩)))
      · obtain ⟨e₁, he₁A, hu_eq⟩ := Finset.mem_image.mp huAo
        exfalso
        have hmem : v ∈ nbrsU (other e₁) := Finset.mem_filter.mpr ⟨hvU, by rw [hu_eq, he_eq]; exact heG⟩
        rw [Finset.card_eq_zero.mp (hA_other0 e₁ he₁A)] at hmem
        exact Finset.notMem_empty _ hmem
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨heG, ⟨v, hvAo, hv_mem⟩, ⟨u, huVB, hu_mem⟩⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heG, fun w hw => by
          rw [← he_eq] at hw
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨heG, ⟨u, huVB, hu_mem⟩, ⟨v, hvU, hv_mem⟩⟩))
      · obtain ⟨e₁, he₁A, hv_eq⟩ := Finset.mem_image.mp hvAo
        exfalso
        have hmem : u ∈ nbrsU (other e₁) :=
          Finset.mem_filter.mpr ⟨huU, by rw [hv_eq, Sym2.eq_swap, he_eq]; exact heG⟩
        rw [Finset.card_eq_zero.mp (hA_other0 e₁ he₁A)] at hmem
        exact Finset.notMem_empty _ hmem
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨heG, ⟨v, hvVB, hv_mem⟩, ⟨u, huU, hu_mem⟩⟩))
      · exfalso; exact hU_indep u huU v hvU (he_eq.symm ▸ heG)
  have hG1_le : G₁.card ≤ 2 * k * a := by
    have hsub : G₁ ⊆ A_rep.biUnion fun x => (Finset.univ.filter fun w => s(x, w) ∈ G).image
        fun w => s(x, w) := by
      intro e he
      have heG := (Finset.mem_filter.mp he).1
      obtain ⟨x, hxA, hxe⟩ := (Finset.mem_filter.mp he).2
      let w := if sym2Min e = x then sym2Max e else sym2Min e
      have hxw : s(x, w) = e := by
        dsimp [w]; split_ifs with h
        · rw [← h, mk_sym2Min_sym2Max]
        · rw [← mk_sym2Min_sym2Max e] at hxe
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact absurd rfl h
          · rw [Sym2.eq_swap, mk_sym2Min_sym2Max]
      exact Finset.mem_biUnion.mpr ⟨x, hxA,
        Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw.symm ▸ heG⟩, hxw⟩⟩
    calc G₁.card ≤ (A_rep.biUnion _).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ A_rep, ((Finset.univ.filter fun w => s(x, w) ∈ G).image fun w => s(x, w)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ A_rep, (2 * k) := Finset.sum_le_sum fun x _ =>
            le_trans Finset.card_image_le (hlow x)
      _ = a * (2 * k) := by rw [Finset.sum_const, hArep_card, smul_eq_mul]
      _ = 2 * k * a := mul_comm _ _
  have hG2_le : G₂.card ≤ 2 * a * b := by
    have hsub : G₂ ⊆ (A_other ×ˢ VB).image fun p => s(p.1, p.2) := by
      intro e he
      obtain ⟨_, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := Finset.mem_filter.mp he
      have hne : x ≠ y := fun h => by
        subst h
        obtain ⟨e₁, he₁A, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨e₂, he₂B, hye₂⟩ := Finset.mem_biUnion.mp hy
        have he₁M := (Finset.mem_filter.mp he₁A).1
        have he₂M := (Finset.mem_sdiff.mp he₂B).1
        have hne12 : e₁ ≠ e₂ := fun heq => (Finset.mem_sdiff.mp he₂B).2 (heq ▸ he₁A)
        rw [edgeFinset, Finset.mem_filter] at hye₂
        exact hM.2 e₁ he₁M e₂ he₂M hne12 _ (hother_mem e₁) hye₂.2
      exact Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, mk_eq_of_mem_of_ne hxe hye hne⟩
    calc G₂.card ≤ ((A_other ×ˢ VB).image fun p => s(p.1, p.2)).card := Finset.card_le_card hsub
      _ ≤ (A_other ×ˢ VB).card := Finset.card_image_le
      _ = a * (2 * b) := by rw [Finset.card_product, hAother_card, hVB_card]
      _ = 2 * a * b := by ring
  have hG3_le : G₃.card ≤ 2 * b := by
    have hsub : G₃ ⊆ VB.biUnion fun x => (nbrsU x).image fun y => s(x, y) := by
      intro e he
      obtain ⟨heG, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := Finset.mem_filter.mp he
      have hxy_ne : x ≠ y := fun h => by
        subst h
        rw [hVB_eq] at hx
        obtain ⟨e', he', hxe'⟩ := (Finset.mem_filter.mp hx).2
        have hxm : x ∈ coveredVerts M :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', (Finset.mem_sdiff.mp he').1, hxe'⟩
        exact (Finset.mem_sdiff.mp hy).2 hxm
      have he_eq : s(x, y) = e := mk_eq_of_mem_of_ne hxe hye hxy_ne
      exact Finset.mem_biUnion.mpr ⟨x, hx,
        Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, he_eq.symm ▸ heG⟩, he_eq⟩⟩
    calc G₃.card ≤ (VB.biUnion fun x => (nbrsU x).image fun y => s(x, y)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ x ∈ VB, ((nbrsU x).image fun y => s(x, y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ VB, 1 := Finset.sum_le_sum fun x hx => by
            obtain ⟨e₀, he₀B, hxe₀⟩ := Finset.mem_biUnion.mp hx
            rw [edgeFinset, Finset.mem_filter] at hxe₀
            exact le_trans Finset.card_image_le (hB_le1 e₀ he₀B x hxe₀.2)
      _ = 2 * b := by rw [Finset.sum_const, smul_eq_mul, mul_one, hVB_card]
  have hG4_le : G₄.card ≤ b * (2 * b - 1) := by
    have h2 := two_mul_filter_edges_within_le hsimple VB
    rw [hVB_card] at h2
    have h2' : 2 * G₄.card ≤ 2 * (b * (2 * b - 1)) := by
      calc 2 * G₄.card ≤ (2 * b) * (2 * b - 1) := h2
        _ = 2 * (b * (2 * b - 1)) := by ring
    omega
  have hG_sum : G.card ≤ G₁.card + G₂.card + G₃.card + G₄.card := by
    have h1 := Finset.card_le_card hcovG
    have h2 := Finset.card_union_le (G₁ ∪ G₂ ∪ G₃) G₄
    have h3 := Finset.card_union_le (G₁ ∪ G₂) G₃
    have h4 := Finset.card_union_le G₁ G₂
    omega
  have hG_quad := eg_low_quad a b k hr_le
  omega

private theorem eg_arith_s_eq_k (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    2 * k * (n - k) + k * (k - 1) = 2 * (k * n - k * (k + 1) / 2) := by
  have hk_dvd : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ k)
  have h2kn : k * (k + 1) ≤ 2 * (k * n) := by
    have hle1 : k + 1 ≤ 2 * n := by omega
    have hle2 := Nat.mul_le_mul_left k hle1
    linarith
  have hle : k * (k + 1) / 2 ≤ k * n := by omega
  have hkn : k ≤ n := by omega
  have hsub : 2 * (k * n - k * (k + 1) / 2) = 2 * (k * n) - k * (k + 1) := by omega
  rw [hsub]
  zify [hkn, hk, h2kn]
  ring

private theorem eg_arith_small_branch (k n s r : ℕ) (hs1 : 1 ≤ s) (hsk : s < k)
    (hsn : s ≤ n) (hr : r = k - s) (hn : 2 * k + 2 ≤ n)
    (hcmp : r * (n - s) - r * (r + 1) / 2 ≤ r * (2 * r + 1)) :
    2 * (r * (2 * r + 1)) + s * (s - 1) + 2 * s * (n - s) ≤ 2 * (k * (2 * k + 1)) := by
  have hr_pos : 1 ≤ r := by omega
  have hr_dvd : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ r)
  have hns_ge : r + 1 ≤ 2 * (n - s) := by omega
  have hr_le : r * (r + 1) ≤ 2 * (r * (n - s)) := by
    have := Nat.mul_le_mul_left r hns_ge
    linarith
  have hr_div_le : r * (r + 1) / 2 ≤ r * (n - s) := by omega
  have h2r : r * (2 * (n - s)) ≤ r * (5 * r + 3) := by
    calc r * (2 * (n - s)) = 2 * (r * (n - s)) := by ring
      _ ≤ 2 * (r * (2 * r + 1)) + r * (r + 1) := by omega
      _ = r * (5 * r + 3) := by ring
  have h2n : 2 * n ≤ 5 * k - 3 * s + 3 := by
    have := Nat.le_of_mul_le_mul_left h2r hr_pos
    omega
  have halg : 2 * (r * (2 * r + 1)) + s * (s - 1) + 2 * s * (n - s) +
      s * (8 * k - 3 * s + 3 - 2 * n) = 2 * (k * (2 * k + 1)) := by
    subst hr
    zify [show s ≤ k by omega, hsn, hs1, h2n,
      show 3 * s ≤ 5 * k by omega, show 3 * s ≤ 8 * k by omega,
      show 2 * n ≤ 8 * k - 3 * s + 3 by omega]
    ring
  omega

private theorem eg_arith_large_branch (k n s r : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ k)
    (hsn : s ≤ n) (hr : r = k - s) (hn : 2 * k + 2 ≤ n) :
    2 * (r * (n - s) - r * (r + 1) / 2) + s * (s - 1) + 2 * s * (n - s) =
      2 * (k * n - k * (k + 1) / 2) := by
  have hk_dvd : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ k)
  have hr_dvd : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ r)
  have hkn_le : k * (k + 1) ≤ 2 * (k * n) := by
    have := Nat.mul_le_mul_left k (show k + 1 ≤ 2 * n by omega)
    linarith
  have hrn_le : r * (r + 1) ≤ 2 * (r * (n - s)) := by
    have := Nat.mul_le_mul_left r (show r + 1 ≤ 2 * (n - s) by omega)
    linarith
  have hL : 2 * (r * (n - s) - r * (r + 1) / 2) = 2 * (r * (n - s)) - r * (r + 1) := by omega
  have hR : 2 * (k * n - k * (k + 1) / 2) = 2 * (k * n) - k * (k + 1) := by omega
  rw [hL, hR]
  subst hr
  zify [hsk, hsn, hs1, hkn_le, hrn_le]
  ring

private theorem eg_arith_small_n (k n : ℕ) (_hk : 1 ≤ k) (hn : n ≤ 2 * k + 1) :
    n * (n - 1) ≤ 2 * (k * (2 * k + 1)) := by
  have hle : n * (n - 1) ≤ (2 * k + 1) * (2 * k) := Nat.mul_le_mul hn (by omega)
  linarith

/-- **Erdős–Gallai Matching Extremal Theorem (`erdos_gallai_matching_bound`):**
Every simple graph `G` on `n` vertices with `graphMatchingNum G ≤ k` has at most
`max (k * (2 * k + 1)) (k * n - k * (k + 1) / 2)` edges. -/
theorem erdos_gallai_matching_bound :
    ∀ (k n : ℕ) (G : Finset (Sym2 (Fin n))),
      (∀ e ∈ G, ¬ e.IsDiag) → graphMatchingNum G ≤ k →
      G.card ≤ max (k * (2 * k + 1)) (k * n - k * (k + 1) / 2) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro n G hsimple hk
      have hmatch_eq : graphMatchingNum G = matchingCount G := by
        unfold graphMatchingNum; rw [Finset.filter_true_of_mem hsimple]
      have hk' : matchingCount G ≤ k := hmatch_eq ▸ hk
      by_cases hk0 : k = 0
      · subst hk0
        have hempty : G = ∅ := by
          by_contra hne
          obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have h1 : IsLoopMatching G {e} := ⟨Finset.singleton_subset_iff.mpr he,
            fun e₁ he₁ e₂ he₂ hne' => by
              rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne'
              exact absurd rfl hne'⟩
          have hle : ({e} : Finset (Sym2 (Fin n))).card ≤ matchingCount G :=
            Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          rw [Finset.card_singleton] at hle
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hn_small : n ≤ 2 * k + 1
      · have hall : 2 * G.card ≤ n * (n - 1) := by
          have := two_mul_filter_edges_within_le hsimple Finset.univ
          simpa using this
        have h2 := eg_arith_small_n k n hk_pos hn_small
        exact le_trans (by omega : G.card ≤ k * (2 * k + 1)) (le_max_left _ _)
      have hn_big : 2 * k + 2 ≤ n := by omega
      let I : Finset (Fin n) := Finset.univ.filter fun v => 2 * k < graphDeg G v
      let s := I.card
      have hs_le : s ≤ k := erdos_gallai_high_deg_card_le hsimple hk'
      by_cases hs0 : s = 0
      · have hlow : ∀ v : Fin n, graphDeg G v ≤ 2 * k := fun v => by
          by_contra hgt
          have hv : v ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hpos : 0 < I.card := Finset.card_pos.mpr ⟨v, hv⟩
          change 0 < s at hpos
          omega
        exact le_trans (erdos_gallai_low_deg_case hsimple hk' hlow) (le_max_left _ _)
      have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
      let G₀ := G.filter fun e => ∀ v ∈ e, v ∉ I
      let G_in := G.filter fun e => ∀ v ∈ e, v ∈ I
      let G_cross := G.filter fun e => (∃ v ∈ e, v ∈ I) ∧ (∃ w ∈ e, w ∉ I)
      have hG_cov : G ⊆ G₀ ∪ G_in ∪ G_cross := by
        intro e he
        by_cases h0 : ∀ v ∈ e, v ∉ I
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h0⟩))
        · push Not at h0
          by_cases hin : ∀ v ∈ e, v ∈ I
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, hin⟩))
          · push Not at hin
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h0, hin⟩)
      have hG_in_le : 2 * G_in.card ≤ s * (s - 1) := two_mul_filter_edges_within_le hsimple I
      have hG_cross_le : G_cross.card ≤ s * (n - s) := by
        let V' := Finset.univ \ I
        have hsub : G_cross ⊆ (I ×ˢ V').image fun p => s(p.1, p.2) := by
          intro e he
          obtain ⟨_, ⟨v, hve, hvI⟩, ⟨w, hwe, hwI⟩⟩ := Finset.mem_filter.mp he
          have hne : v ≠ w := fun h => hwI (h ▸ hvI)
          exact Finset.mem_image.mpr
            ⟨(v, w), Finset.mem_product.mpr ⟨hvI, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwI⟩⟩,
              mk_eq_of_mem_of_ne hve hwe hne⟩
        calc G_cross.card ≤ ((I ×ˢ V').image fun p => s(p.1, p.2)).card := Finset.card_le_card hsub
          _ ≤ (I ×ˢ V').card := Finset.card_image_le
          _ = s * (n - s) := by
                rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin]
      have hdel_le : matchingCount G₀ ≤ k - s := by
        have := erdos_gallai_delete_high_deg hsimple hk'
        simpa [G₀, I, s] using this
      let r := k - s
      have hr_lt : r < k := by omega
      let V' := Finset.univ \ I
      have hV' : V'.card = n - s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      let iso := V'.orderIsoOfFin hV'
      let emb : Fin (n - s) → Fin n := fun i => (iso i).1
      have hemb_inj : Function.Injective emb := fun a b h => iso.injective (Subtype.ext h)
      let G' : Finset (Sym2 (Fin (n - s))) := Finset.univ.filter fun e' => e'.map emb ∈ G₀
      have hG'_simple : ∀ e' ∈ G', ¬ e'.IsDiag := fun e' he' hd =>
        hsimple _ (Finset.filter_subset _ _ (Finset.mem_filter.mp he').2)
          ((Sym2.isDiag_map hemb_inj).mpr hd)
      have hG₀_img : G₀ = G'.image (Sym2.map emb) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, G']
        constructor
        · intro heG₀
          have heV' := (Finset.mem_filter.mp heG₀).2
          let u := sym2Min e
          let v := sym2Max e
          have he_eq : s(u, v) = e := mk_sym2Min_sym2Max e
          have huV' : u ∈ V' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heV' u
            (by rw [← he_eq]; simp [Sym2.mem_iff])⟩
          have hvV' : v ∈ V' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heV' v
            (by rw [← he_eq]; simp [Sym2.mem_iff])⟩
          refine ⟨s(iso.symm ⟨u, huV'⟩, iso.symm ⟨v, hvV'⟩), ?_, ?_⟩
          · rw [Sym2.map_mk]
            show s(emb (iso.symm ⟨u, huV'⟩), emb (iso.symm ⟨v, hvV'⟩)) ∈ G₀
            have hu' : emb (iso.symm ⟨u, huV'⟩) = u := by simp [emb]
            have hv' : emb (iso.symm ⟨v, hvV'⟩) = v := by simp [emb]
            rwa [hu', hv', he_eq]
          · rw [Sym2.map_mk]
            have hu' : emb (iso.symm ⟨u, huV'⟩) = u := by simp [emb]
            have hv' : emb (iso.symm ⟨v, hvV'⟩) = v := by simp [emb]
            change s(emb (iso.symm ⟨u, huV'⟩), emb (iso.symm ⟨v, hvV'⟩)) = e
            rw [hu', hv', he_eq]
        · rintro ⟨e', he', rfl⟩; exact he'
      have hG'_card : G'.card = G₀.card := by
        rw [hG₀_img, Finset.card_image_of_injective G' (Sym2.map.injective hemb_inj)]
      have hG'_match : graphMatchingNum G' ≤ r := by
        unfold graphMatchingNum matchingCount
        rw [Finset.filter_true_of_mem hG'_simple]
        refine Finset.sup_le fun M' hM' => ?_
        have hM'_spec := (Finset.mem_filter.mp hM').2
        let M₀ := M'.image (Sym2.map emb)
        have hM₀_match : IsLoopMatching G₀ M₀ := by
          constructor
          · intro x hx
            obtain ⟨e', he'M, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp (hM'_spec.1 he'M)).2
          · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp he₁
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp he₂
            obtain ⟨w₁, hw₁, rfl⟩ := Sym2.mem_map.mp hv₁
            obtain ⟨w₂, hw₂, hw_eq⟩ := Sym2.mem_map.mp hv₂
            have h12 : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
            exact hM'_spec.2 x₁ hx₁ x₂ hx₂ h12 w₁ hw₁ (hemb_inj hw_eq ▸ hw₂)
        have hM₀_le : M₀.card ≤ matchingCount G₀ :=
          Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀_match⟩)
        rw [Finset.card_image_of_injective M' (Sym2.map.injective hemb_inj)] at hM₀_le
        exact le_trans hM₀_le hdel_le
      have hIH := ih r hr_lt (n - s) G' hG'_simple hG'_match
      rw [hG'_card] at hIH
      have hG_parts : G.card ≤ G₀.card + G_in.card + G_cross.card := by
        have h1 := Finset.card_le_card hG_cov
        have h2 := Finset.card_union_le (G₀ ∪ G_in) G_cross
        have h3 := Finset.card_union_le G₀ G_in
        omega
      have hs_dvd : 2 * (s * (s - 1) / 2) = s * (s - 1) := by
        have : 2 ∣ (s - 1) * s := by
          have := two_dvd_mul_succ (s - 1)
          rwa [show s - 1 + 1 = s from by omega] at this
        rw [mul_comm s (s - 1)]
        exact Nat.mul_div_cancel' this
      have h2cross : 2 * G_cross.card ≤ 2 * s * (n - s) := by linarith [hG_cross_le]
      have h2G_sum : 2 * G.card ≤ 2 * G₀.card + s * (s - 1) + 2 * s * (n - s) := by omega
      rcases le_max_iff.mp hIH with hbranch1 | hbranch2
      · by_cases hs_k : s = k
        · have hr0 : r = 0 := by omega
          rw [hr0, zero_mul] at hbranch1
          have hbound := eg_arith_s_eq_k k n hk_pos hn_big
          have h2G : 2 * G.card ≤ 2 * (k * n - k * (k + 1) / 2) := by
            calc 2 * G.card ≤ 2 * 0 + k * (k - 1) + 2 * k * (n - k) := by rw [← hs_k]; omega
              _ = 2 * k * (n - k) + k * (k - 1) := by ring
              _ = 2 * (k * n - k * (k + 1) / 2) := hbound
          exact le_trans (by omega : G.card ≤ k * n - k * (k + 1) / 2) (le_max_right _ _)
        · have hsk : s < k := by omega
          by_cases hcmp : r * (n - s) - r * (r + 1) / 2 ≤ r * (2 * r + 1)
          · have hbig := eg_arith_small_branch k n s r hs_pos hsk (by omega) rfl hn_big hcmp
            have h2G : 2 * G.card ≤ 2 * (k * (2 * k + 1)) := by omega
            exact le_trans (by omega : G.card ≤ k * (2 * k + 1)) (le_max_left _ _)
          · have hlt_cmp : r * (2 * r + 1) ≤ r * (n - s) - r * (r + 1) / 2 := by omega
            have hbig := eg_arith_large_branch k n s r hs_pos hs_le (by omega) rfl hn_big
            have h2G : 2 * G.card ≤ 2 * (k * n - k * (k + 1) / 2) := by omega
            exact le_trans (by omega : G.card ≤ k * n - k * (k + 1) / 2) (le_max_right _ _)
      · have hbig := eg_arith_large_branch k n s r hs_pos hs_le (by omega) rfl hn_big
        have h2G : 2 * G.card ≤ 2 * (k * n - k * (k + 1) / 2) := by omega
        exact le_trans (by omega : G.card ≤ k * n - k * (k + 1) / 2) (le_max_right _ _)

/-- **GMS22 Theorem 1.8 (`gms22_thm_1_8`):**
For any simple undirected graph `E` on `n` vertices and any field `F`:
1. Every alternating subspace `U ≤ altGraphMatSpace F E` with `maxGenRank (sgnWeight F) U ≤ 2 * k`
   has `leadingLexGraph U ⊆ E`, `graphMatchingNum (leadingLexGraph U) ≤ k`,
   `Module.finrank F U = (leadingLexGraph U).card`, and
   `Module.finrank F U ≤ max (k * (2 * k + 1)) (k * n - k * (k + 1) / 2)`.
2. Conversely, every subgraph `G' ⊆ E` with `graphMatchingNum G' ≤ k` produces an alternating
   graphical subspace `altGraphMatSpace F G' ≤ altGraphMatSpace F E` of determinant rank `≤ 2 * k`
   and dimension `G'.card`. -/
theorem gms22_thm_1_8 {n k : ℕ} {F : Type*} [Field F] {E : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ E, ¬ e.IsDiag) :
    (∀ (U : Submodule F (Matrix (Fin n) (Fin n) F)),
      U ≤ altGraphMatSpace F E → maxGenRank (sgnWeight F) U ≤ 2 * k →
      leadingLexGraph U ⊆ E ∧
      graphMatchingNum (leadingLexGraph U) ≤ k ∧
      Module.finrank F U = (leadingLexGraph U).card ∧
      Module.finrank F U ≤ max (k * (2 * k + 1)) (k * n - k * (k + 1) / 2)) ∧
    (∀ G' : Finset (Sym2 (Fin n)), G' ⊆ E → graphMatchingNum G' ≤ k →
      altGraphMatSpace F G' ≤ altGraphMatSpace F E ∧
      maxGenRank (sgnWeight F) (altGraphMatSpace F G') ≤ 2 * k ∧
      Module.finrank F (altGraphMatSpace F G') = G'.card) := by
  classical
  constructor
  · intro U hU_sub hrk
    have halt : ∀ A ∈ U, IsAlternating A := fun A hA => (hU_sub hA).1
    have hG_sub : leadingLexGraph U ⊆ E := by
      intro e he
      obtain ⟨A, hAU, h0, rfl⟩ := (Finset.mem_filter.mp he).2
      exact (hU_sub hAU).2 _ _ (leadingLexPos_ne_zero A h0)
    have hnu : graphMatchingNum (leadingLexGraph U) ≤ k := by
      have h42 := gms22_thm_4_2 U halt
      omega
    have hdim_eq : Module.finrank F U = (leadingLexGraph U).card := by
      rw [← leadingLexSet_card_eq_finrank U]
      have himg : leadingLexGraph U = (leadingLexSet U).image (fun p : Fin n × Fin n => s(p.1, p.2)) := by
        ext e
        simp only [leadingLexGraph, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_leadingLexSet]
        constructor
        · rintro ⟨A, hAU, h0, rfl⟩
          exact ⟨leadingLexPos A h0, ⟨A, hAU, h0, rfl⟩, rfl⟩
        · rintro ⟨⟨i, j⟩, ⟨A, hAU, h0, hp⟩, rfl⟩
          exact ⟨A, hAU, h0, by rw [hp]⟩
      rw [himg]
      refine (Finset.card_image_of_injOn ?_).symm
      intro p₁ hp₁ p₂ hp₂ heq
      have plt : ∀ p ∈ leadingLexSet U, p.1 < p.2 := fun p hp => by
        obtain ⟨A, hAU, h0, hpos⟩ := mem_leadingLexSet.mp (Finset.mem_coe.mp hp)
        have hnz : A p.1 p.2 ≠ 0 := by rw [← hpos]; exact leadingLexPos_ne_zero A h0
        have hskew : A p.2 p.1 ≠ 0 := by
          rw [(halt A hAU).2 p.2 p.1]
          exact neg_ne_zero.mpr hnz
        have hne : p.1 ≠ p.2 := fun h => hnz (by rw [h]; exact (halt A hAU).1 p.2)
        have hlex := leadingLexPos_le A h0 hskew
        rw [hpos] at hlex
        rcases hlex with hlt | ⟨heq', _⟩
        · exact hlt
        · exact absurd heq' hne
      have hp1_lt := plt p₁ hp₁
      have hp2_lt := plt p₂ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have : p₁.1 < p₁.1 := calc p₁.1 < p₁.2 := hp1_lt
          _ = p₂.1 := h2
          _ < p₂.2 := hp2_lt
          _ = p₁.1 := h1.symm
        exact lt_irrefl _ this
    have hG_simple : ∀ e ∈ leadingLexGraph U, ¬ e.IsDiag := fun e he => hsimple e (hG_sub he)
    have hEG := erdos_gallai_matching_bound k n (leadingLexGraph U) hG_simple hnu
    exact ⟨hG_sub, hnu, hdim_eq, hdim_eq ▸ hEG⟩
  · intro G' hG'sub hG'nu
    have hsub : altGraphMatSpace F G' ≤ altGraphMatSpace F E := fun A hA =>
      ⟨hA.1, fun i j hij => hG'sub (hA.2 i j hij)⟩
    have hrk : maxGenRank (sgnWeight F) (altGraphMatSpace F G') ≤ 2 * k := by
      rw [gms22_claim_4_1]
      omega
    have hdim : Module.finrank F (altGraphMatSpace F G') = G'.card :=
      finrank_altGraphMatSpace_simple F fun e he => hsimple e (hG'sub he)
    exact ⟨hsub, hrk, hdim⟩

/-- **GMS22 Remark 1.9 — Tightness (`gms22_rem_1_9_sharpness`):**
Both branches of the Erdős–Gallai bound in Theorem 1.8 are attained: by `K_{2k+1}` whenever
`2 * k + 1 ≤ n`, and by `K_k ∨ \overline{K_{n-k}}` whenever `k ≤ n`. -/
theorem gms22_rem_1_9_sharpness (F : Type*) [Field F] (k n : ℕ) :
    (2 * k + 1 ≤ n →
      ∃ E₁ : Finset (Sym2 (Fin n)), (∀ e ∈ E₁, ¬ e.IsDiag) ∧
        graphMatchingNum E₁ ≤ k ∧
        maxGenRank (sgnWeight F) (altGraphMatSpace F E₁) ≤ 2 * k ∧
        Module.finrank F (altGraphMatSpace F E₁) = k * (2 * k + 1)) ∧
    (k ≤ n →
      ∃ E₂ : Finset (Sym2 (Fin n)), (∀ e ∈ E₂, ¬ e.IsDiag) ∧
        graphMatchingNum E₂ ≤ k ∧
        maxGenRank (sgnWeight F) (altGraphMatSpace F E₂) ≤ 2 * k ∧
        Module.finrank F (altGraphMatSpace F E₂) = k * n - k * (k + 1) / 2) := by
  classical
  constructor
  · intro hn
    let V₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n => v.1 < 2 * k + 1
    let E₁ : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V₁
    have hsimple₁ : ∀ e ∈ E₁, ¬ e.IsDiag := fun e he => (Finset.mem_filter.mp he).2.1
    have hV₁_card : V₁.card = 2 * k + 1 := card_filter_val_lt hn
    have hnu₁ : graphMatchingNum E₁ ≤ k := by
      unfold graphMatchingNum matchingCount
      rw [Finset.filter_true_of_mem hsimple₁]
      refine Finset.sup_le fun M hM => ?_
      have hM_spec := (Finset.mem_filter.mp hM).2
      have hsub : coveredVerts M ⊆ V₁ := fun v hv => by
        obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp hv).2
        exact (Finset.mem_filter.mp (hM_spec.1 heM)).2.2 v hve
      have hcard := card_coveredVerts_eq hsimple₁ hM_spec
      have hle := Finset.card_le_card hsub
      rw [hcard, hV₁_card] at hle
      omega
    have hE₁_card : E₁.card = k * (2 * k + 1) := by
      have h2 := two_mul_clique_edges_card V₁
      rw [hV₁_card] at h2
      have hmul : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
      change 2 * E₁.card = (2 * k + 1) * (2 * k + 1 - 1) at h2
      omega
    refine ⟨E₁, hsimple₁, hnu₁, ?_, ?_⟩
    · rw [gms22_claim_4_1]; omega
    · rw [finrank_altGraphMatSpace_simple F hsimple₁, hE₁_card]
  · intro hn
    let K : Finset (Fin n) := Finset.univ.filter fun v : Fin n => v.1 < k
    let E₂ : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∃ v ∈ e, v ∈ K
    have hsimple₂ : ∀ e ∈ E₂, ¬ e.IsDiag := fun e he => (Finset.mem_filter.mp he).2.1
    have hK_card : K.card = k := card_filter_val_lt hn
    have hnu₂ : graphMatchingNum E₂ ≤ k := by
      unfold graphMatchingNum matchingCount
      rw [Finset.filter_true_of_mem hsimple₂]
      refine Finset.sup_le fun M hM => ?_
      have hM_spec := (Finset.mem_filter.mp hM).2
      let pick : M → K := fun e =>
        let hex := (Finset.mem_filter.mp (hM_spec.1 e.2)).2.2
        ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
      have hpick_inj : Function.Injective pick := fun e₁ e₂ heq => by
        by_contra hne
        have hmem1 : (pick e₁).1 ∈ e₁.1 :=
          (Classical.choose_spec (Finset.mem_filter.mp (hM_spec.1 e₁.2)).2.2).1
        have hmem2 : (pick e₁).1 ∈ e₂.1 := by
          have h12 : (pick e₁).1 = (pick e₂).1 := congrArg Subtype.val heq
          rw [h12]
          exact (Classical.choose_spec (Finset.mem_filter.mp (hM_spec.1 e₂.2)).2.2).1
        exact hM_spec.2 e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h)) _ hmem1 hmem2
      have := Fintype.card_le_of_injective pick hpick_inj
      simpa only [Fintype.card_coe, hK_card] using this
    let E_KK : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K
    let E_Kr : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e =>
      (∃ v ∈ e, v ∈ K) ∧ (∃ w ∈ e, w ∉ K)
    have hE₂_eq : E₂ = E_KK ∪ E_Kr := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E₂, E_KK, E_Kr]
      constructor
      · rintro ⟨hnd, v, hv, hvK⟩
        by_cases hall : ∀ w ∈ e, w ∈ K
        · exact Or.inl ⟨hnd, hall⟩
        · push Not at hall; exact Or.inr ⟨⟨v, hv, hvK⟩, hall⟩
      · rintro (⟨hnd, hall⟩ | ⟨⟨v, hv, hvK⟩, ⟨w, hw, hwK⟩⟩)
        · induction e using Sym2.ind with
          | _ a b => exact ⟨hnd, a, by simp [Sym2.mem_iff], hall a (by simp [Sym2.mem_iff])⟩
        · have hne : v ≠ w := fun h => hwK (h ▸ hvK)
          have hnd : ¬ e.IsDiag := by
            induction e using Sym2.ind with
            | _ a b =>
                simp only [Sym2.mk_isDiag_iff]
                intro hab; subst hab
                simp only [Sym2.mem_iff] at hv hw
                rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> exact hne rfl
          exact ⟨hnd, v, hv, hvK⟩
    have hdisj : Disjoint E_KK E_Kr := Finset.disjoint_left.mpr fun e h1 h2 => by
      have hall := (Finset.mem_filter.mp h1).2.2
      obtain ⟨w, hw, hwK⟩ := (Finset.mem_filter.mp h2).2.2
      exact hwK (hall w hw)
    have hE_KK_card : 2 * E_KK.card = k * (k - 1) := by
      have h2 := two_mul_clique_edges_card K
      rwa [hK_card] at h2
    have hE_Kr_card : E_Kr.card = k * (n - k) := by
      let V' := Finset.univ \ K
      have himg : E_Kr = (K ×ˢ V').image fun p => s(p.1, p.2) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_filter, E_Kr, V']
        constructor
        · rintro ⟨⟨v, hv, hvK⟩, ⟨w, hw, hwK⟩⟩
          have hne : v ≠ w := fun h => hwK (h ▸ hvK)
          exact ⟨(v, w), ⟨hvK, hwK⟩, mk_eq_of_mem_of_ne hv hw hne⟩
        · rintro ⟨⟨v, w⟩, ⟨hvK, hwK⟩, rfl⟩
          exact ⟨⟨v, by simp [Sym2.mem_iff], hvK⟩, ⟨w, by simp [Sym2.mem_iff], hwK⟩⟩
      rw [himg, Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hK_card]
      · intro ⟨v₁, w₁⟩ h1 ⟨v₂, w₂⟩ h2 heq
        have hv1 := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
        have hw2 := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hv1 hw2
    have hE₂_card : E₂.card = k * n - k * (k + 1) / 2 := by
      rw [hE₂_eq, Finset.card_union_of_disjoint hdisj, hE_Kr_card]
      have hk_dvd : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (two_dvd_mul_succ k)
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : E_KK.card = 0 := by omega
        simp [h0]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkn2 : k * (k + 1) ≤ 2 * (k * n) := by
          have := Nat.mul_le_mul_left k (show k + 1 ≤ 2 * n by omega)
          linarith
        have h2rhs : 2 * (k * n - k * (k + 1) / 2) = 2 * (k * n) - k * (k + 1) := by omega
        have halg : 2 * (k * (n - k)) + 2 * E_KK.card = 2 * (k * n) - k * (k + 1) := by
          rw [hE_KK_card]
          zify [hn, hk1, hkn2]
          ring
        omega
    refine ⟨E₂, hsimple₂, hnu₂, ?_, ?_⟩
    · rw [gms22_claim_4_1]; omega
    · rw [finrank_altGraphMatSpace_simple F hsimple₂, hE₂_card]

/-- **GMS22 Remark 1.9 — Characteristic-2 Loops vs Alternating Contrast (`gms22_rem_1_9_gf2_loops`):**
Over `ZMod 2`, diagonal entries are no longer forced to vanish by symmetry (`Aᵀ = A`).
While `meshulam17_cor1_3_gf2_symmetric` bounds `A.rank` below by `matchingCount` (with weight `1`
for loops, not `2`), `meshulam17_rem2_gf2_counterexamples` shows the `2 * matchingCount` bound
fails, and the full `2 × 2` symmetric space over `ZMod 2` attains dimension `3 > 1` with rank
at most `2 = 2 * 1` (exceeding the alternating bound `1` on `K_2`). -/
theorem gms22_rem_1_9_gf2_loops :
    (∀ (n : ℕ) (S : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))),
      (∀ A ∈ S, Aᵀ = A) → ∃ A ∈ S, matchingCount (matchingEdges S) ≤ A.rank) ∧
    (∃ (S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))),
      (∀ A ∈ S, IsWeaklySymmetric A) ∧ 3 ≤ loopMatchingWeight (matchingEdges S) ∧
      ∀ A ∈ S, A.rank < 3) ∧
    (∃ (S : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      (∀ A ∈ S, Aᵀ = A) ∧ maxGenRank (sgnWeight (ZMod 2)) S ≤ 2 ∧
      Module.finrank (ZMod 2) S = 3 ∧
      Module.finrank (ZMod 2) (altGraphMatSpace (ZMod 2) {s((0 : Fin 2), 1)}) = 1) := by
  refine ⟨fun n S hsym => meshulam17_cor1_3_gf2_symmetric S hsym,
    meshulam17_rem2_gf2_counterexamples.{0}.1, ?_⟩
  let B0 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
  let B1 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 0, 1]
  let B2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod 2) := ![B0, B1, B2]
  let S : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range B)
  have hsym : ∀ A ∈ S, Aᵀ = A := by
    intro A hA
    rw [Submodule.mem_span_range_iff_exists_fun] at hA
    obtain ⟨c, rfl⟩ := hA
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, B0, B1, B2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  have hrk : maxGenRank (sgnWeight (ZMod 2)) S ≤ 2 := by
    rw [maxGenRank_le_iff]
    intro A _
    rw [genRank_sgn_eq_rank]
    exact le_trans A.rank_le_card_height (by simp)
  have hli : LinearIndependent (ZMod 2) B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    have h01 := congrFun (congrFun hc 0) 1
    have hc0 : c 0 = 0 := by
      simpa [Matrix.sum_apply, Fin.sum_univ_three, B, B0, B1, B2] using h00
    have hc1 : c 1 = 0 := by
      simpa [Matrix.sum_apply, Fin.sum_univ_three, B, B0, B1, B2] using h11
    have hc2 : c 2 = 0 := by
      simpa [Matrix.sum_apply, Fin.sum_univ_three, B, B0, B1, B2] using h01
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hdimS : Module.finrank (ZMod 2) S = 3 := by
    have hfl := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    rw [Set.finrank] at hfl
    dsimp [S]
    rwa [Fintype.card_fin] at hfl
  have hdimAlt : Module.finrank (ZMod 2) (altGraphMatSpace (ZMod 2) {s((0 : Fin 2), 1)}) = 1 := by
    rw [finrank_altGraphMatSpace_simple _ (fun e he => by
      rw [Finset.mem_singleton] at he; subst he; simp [Sym2.mk_isDiag_iff])]
    exact Finset.card_singleton _
  exact ⟨S, hsym, hrk, hdimS, hdimAlt⟩

end AltGraphSpaces

end PNP.GMS22GraphicalRankTheorems
