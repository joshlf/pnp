/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.Trev01WeakDesignAndECCCore

/-!
# Trevisan's Information-Theoretic Reconstruction Lemma (`Trev01ReconstructionLemmaCore`)

This module formalizes the core information-theoretic reconstruction engine of Luca Trevisan
(*Extractors and pseudorandom generators*, *J. ACM* 48(4):860–879, 2001,
`doi:10.1145/502090.502099`):

1. **Min-entropy sources, flat sources, and Chor–Goldreich convex decomposition:**
   Built directly over `PNP.NisanZuckermanExtractorCore.Dist`, `tvDist`, and `HasMinEntropy`.
   Proves `minEntropy_convex_combination_flat`: every finite `ℚ`-valued `k`-source on `Fin n → Bool`
   decomposes constructively as an exact convex combination of flat `k`-sources supported on
   `2 ^ k`-element sets.
2. **Standard and strong extractors (`IsExtractor`, `IsStrongExtractor`) & Trevisan's extractor
   (`trevisanExt`):**
   Evaluates the Nisan–Wigderson generator `trevisanExt Enc D x y i = Enc x (y|_{S_i})` by treating
   the weak source `x` as the truth table of the list-decodably encoded Boolean function `Enc x`.
3. **Yao's next-bit predictor hybrid lemma (`yao_strong_nextBit_predictor_exists`,
   `yao_standard_nextBit_predictor_exists`):**
   Any statistical distinguisher `T` achieving advantage `> ε` against `(U_d, trevisanExt(X, U_d))`
   yields an index `i : Fin m` and fixed randomness `(y_out*, b*, u*)` (independent of `x`) whose
   next-bit predictor predicts `Enc x (y_in)` with average success probability `> 1/2 + ε / m`.
4. **Advice compression & Trevisan's counting reconstruction lemma
   (`trevisan_reconstruction_lemma`, `trevisan_strong_extractor_of_listDecodable`):**
   Every "bad" source string `x` well-predicted by the fixed next-bit predictor (agreement
   `≥ 1/2 + ε / (2m)`) is uniquely identified by an advice table of
   `∑_{j < i} 2 ^ |S i ∩ S j| ≤ ρ · (m - 1)` bits describing the restricted prefix functions
   `y_in|_{S i ∩ S j} ↦ Enc x (y|_{S j})` together with a list-decoding index in `Fin M`.
   Consequently `|Bad| ≤ 2 ^ (weakDesignOverlapSum D.sets i) · M`, proving that `trevisanExt` is an
   unconditional `(k, ε)`-strong extractor whenever
   `(2 ^ (weakDesignOverlapSum D.sets i) · M) · m ≤ ε · 2 ^ k` for all `i`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Trev01ReconstructionLemmaCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.Trev01WeakDesignAndECCCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Min-Entropy Sources, Flat Sources, & Convex Decomposition -/

section MinEntropyAndFlatSources

/-- A `k`-source on `Fin n → Bool`: a finite `ℚ`-valued probability distribution with min-entropy
at least `k` (`∀ x, X.p x ≤ 1 / 2 ^ k`). -/
structure MinEntropySource (n k : Nat) where
  -- Underlying finite rational probability distribution on `n`-bit strings.
  dist : NisanZuckermanExtractorCore.Dist (Fin n → Bool)
  -- Min-entropy bound `H_∞(dist) ≥ k`.
  minEntropy : HasMinEntropy dist k

/-- Uniform distribution supported on a nonempty finite set `S : Finset α`. -/
def flatDist {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hne : S.Nonempty) : NisanZuckermanExtractorCore.Dist α where
  p x := if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have hpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    calc
      ∑ x : α, (if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0)
          = ∑ _x ∈ S, (1 : ℚ) / (S.card : ℚ) := by
            rw [← Finset.sum_filter]
            congr 1
            ext x
            simp
      _ = (S.card : ℚ) * ((1 : ℚ) / (S.card : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp [ne_of_gt hpos]

/-- Pointwise mass formula for `flatDist`. -/
@[simp] theorem flatDist_apply {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hne : S.Nonempty) (x : α) :
    (flatDist S hne).p x = if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0 := rfl

/-- A distribution on `Fin n → Bool` is a **flat `k`-source** if it is uniform on some subset
`S` of exact cardinality `2 ^ k`. -/
def IsFlatSource (n k : Nat) (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) : Prop :=
  ∃ (S : Finset (Fin n → Bool)) (hne : S.Nonempty), S.card = 2 ^ k ∧ X = flatDist S hne

/-- Any `flatDist S hne` with `2 ^ k ≤ S.card` has min-entropy at least `k`. -/
theorem flatDist_hasMinEntropy {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hne : S.Nonempty) {k : Nat} (hcard : 2 ^ k ≤ S.card) :
    HasMinEntropy (flatDist S hne) k := by
  intro x
  simp only [flatDist_apply]
  split_ifs
  · have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hle : (2 : ℚ) ^ k ≤ (S.card : ℚ) := by exact_mod_cast hcard
    exact one_div_le_one_div_of_le hpos hle
  · positivity

/-- Every flat `k`-source has min-entropy at least `k`. -/
theorem IsFlatSource.hasMinEntropy {n k : Nat} {X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)}
    (hflat : IsFlatSource n k X) : HasMinEntropy X k := by
  rcases hflat with ⟨S, hne, hcard, rfl⟩
  exact flatDist_hasMinEntropy S hne (le_of_eq hcard.symm)

private theorem peel_k_uniform_aux {α : Type} [Fintype α] [DecidableEq α]
    (K : Nat) (hK : 1 ≤ K) :
    ∀ (r : Nat) (w : α → ℚ) (M : ℚ),
      0 ≤ M → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ M) →
      ∑ x : α, w x = (K : ℚ) * M →
      (Finset.univ.filter (fun x : α => 0 < w x ∧ w x < M)).card ≤ r →
      ∃ L : List (ℚ × Finset α),
        (∀ cS ∈ L, 0 ≤ cS.1 ∧ cS.2.card = K) ∧
        (L.map Prod.fst).sum = M ∧
        (∀ x : α, w x = (L.map (fun cS => if x ∈ cS.2 then cS.1 else 0)).sum) := by
  intro r
  induction r with
  | zero =>
      intro w M hM hw0 hwM hsum hr
      by_cases hM0 : M = 0
      · subst hM0
        refine ⟨[], by simp, by simp, fun x => ?_⟩
        have h1 := hw0 x
        have h2 := hwM x
        simp; linarith
      have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hmid_empty : (Finset.univ.filter (fun x : α => 0 < w x ∧ w x < M)) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
      let Thi := Finset.univ.filter (fun x : α => w x = M)
      have htrich : ∀ x : α, w x = 0 ∨ w x = M := by
        intro x
        by_contra h
        have hx0 : 0 < w x := lt_of_le_of_ne (hw0 x) (fun h0 => h (Or.inl h0.symm))
        have hxM : w x < M := lt_of_le_of_ne (hwM x) (fun h1 => h (Or.inr h1))
        have hmem : x ∈ Finset.univ.filter (fun y : α => 0 < w y ∧ w y < M) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hxM⟩
        rw [hmid_empty] at hmem
        exact Finset.notMem_empty x hmem
      have hsum_hi : ∑ x : α, w x = (Thi.card : ℚ) * M := by
        calc
          ∑ x : α, w x = ∑ x : α, (if w x = M then M else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rcases htrich x with h0 | h1
                · have hne : w x ≠ M := by linarith
                  simp [h0, hne]
                · simp [h1]
          _ = ∑ _x ∈ Thi, M := by rw [← Finset.sum_filter]
          _ = (Thi.card : ℚ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : Thi.card = K := by
        have hq : (Thi.card : ℚ) * M = (K : ℚ) * M := by linarith
        have hq' : (Thi.card : ℚ) = (K : ℚ) := mul_right_cancel₀ (ne_of_gt hM_pos) hq
        exact_mod_cast hq'
      refine ⟨[(M, Thi)], ?_, by simp, fun x => ?_⟩
      · intro cS hcS
        simp only [List.mem_singleton] at hcS
        subst hcS
        exact ⟨hM, hcard_eq⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Thi,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rcases htrich x with h0 | h1
        · have hne : w x ≠ M := by linarith
          simp [h0, hne]
        · simp [h1]
  | succ r ih =>
      intro w M hM hw0 hwM hsum hr
      by_cases hM0 : M = 0
      · subst hM0
        refine ⟨[], by simp, by simp, fun x => ?_⟩
        have h1 := hw0 x
        have h2 := hwM x
        simp; linarith
      have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      let Tmid := Finset.univ.filter (fun x : α => 0 < w x ∧ w x < M)
      by_cases hmid_ne : Tmid.Nonempty
      · let Thi := Finset.univ.filter (fun x : α => w x = M)
        have hdisj : Disjoint Thi Tmid := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 : w x = M := (Finset.mem_filter.mp hx1).2
          have h2 : w x < M := (Finset.mem_filter.mp hx2).2.2
          linarith
        have hhi_lt : Thi.card < K := by
          rcases hmid_ne with ⟨z, hz⟩
          have hz_pos : 0 < w z := (Finset.mem_filter.mp hz).2.1
          have hz_not_hi : z ∉ Thi := by
            intro hmem
            have h1 : w z = M := (Finset.mem_filter.mp hmem).2
            have h2 : w z < M := (Finset.mem_filter.mp hz).2.2
            linarith
          have hsum_gt : (Thi.card : ℚ) * M < ∑ x : α, w x := by
            have hsub : insert z Thi ⊆ Finset.univ := Finset.subset_univ _
            have hle_sum : ∑ x ∈ insert z Thi, w x ≤ ∑ x : α, w x :=
              Finset.sum_le_univ_sum_of_nonneg hw0
            rw [Finset.sum_insert hz_not_hi] at hle_sum
            have hthi_sum : ∑ x ∈ Thi, w x = (Thi.card : ℚ) * M := by
              calc
                ∑ x ∈ Thi, w x = ∑ _x ∈ Thi, M :=
                  Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
                _ = (Thi.card : ℚ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
            linarith
          have hcard_q : (Thi.card : ℚ) < (K : ℚ) := by nlinarith
          exact_mod_cast hcard_q
        have htot_ge : K ≤ Thi.card + Tmid.card := by
          have hsum_le : ∑ x : α, w x ≤ ((Thi ∪ Tmid).card : ℚ) * M := by
            have hsplit : ∑ x : α, w x = ∑ x ∈ Thi ∪ Tmid, w x := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
              have hnot1 : w x ≠ M := fun h1 =>
                hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩))
              have hltM : w x < M := lt_of_le_of_ne (hwM x) hnot1
              have hnot2 : ¬(0 < w x ∧ w x < M) := fun h2 =>
                hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩))
              have hle0 : w x ≤ 0 := le_of_not_gt fun hpos => hnot2 ⟨hpos, hltM⟩
              linarith [hw0 x]
            rw [hsplit]
            calc
              ∑ x ∈ Thi ∪ Tmid, w x ≤ ∑ _x ∈ Thi ∪ Tmid, M :=
                Finset.sum_le_sum fun x _ => hwM x
              _ = ((Thi ∪ Tmid).card : ℚ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.card_union_of_disjoint hdisj] at hsum_le
          have hq : (K : ℚ) ≤ ((Thi.card + Tmid.card : Nat) : ℚ) := by
            push_cast at hsum_le ⊢
            nlinarith
          exact_mod_cast hq
        have hneed : K - Thi.card ≤ Tmid.card := by omega
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hneed
        let A : Finset α := Thi ∪ B
        have hdisjAB : Disjoint Thi B := Disjoint.mono_right hBsub hdisj
        have hAcard : A.card = K := by
          rw [Finset.card_union_of_disjoint hdisjAB, hBcard]
          omega
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        have hAcne : (Finset.univ \ A).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have hAuniv : A = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hemp
          have hcard_univ : Fintype.card α = K := by
            rw [← Finset.card_univ, ← hAuniv, hAcard]
          rcases hmid_ne with ⟨z, hz⟩
          have hz_lt : w z < M := (Finset.mem_filter.mp hz).2.2
          have hstrict : ∑ x : α, w x < ∑ _x : α, M :=
            Finset.sum_lt_sum (fun x _ => hwM x) ⟨z, Finset.mem_univ z, hz_lt⟩
          rw [Finset.sum_const, Finset.card_univ, hcard_univ, nsmul_eq_mul] at hstrict
          linarith
        let a1 : ℚ := A.inf' hAne w
        let a2 : ℚ := (Finset.univ \ A).inf' hAcne (fun x => M - w x)
        let αs : ℚ := min a1 a2
        have ha1_pos : 0 < a1 := by
          rw [Finset.lt_inf'_iff]
          intro x hx
          rcases Finset.mem_union.mp hx with hxhi | hxB
          · have h1 : w x = M := (Finset.mem_filter.mp hxhi).2
            linarith
          · exact (Finset.mem_filter.mp (hBsub hxB)).2.1
        have ha2_pos : 0 < a2 := by
          rw [Finset.lt_inf'_iff]
          intro x hx
          have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hx).2
          have hxnotHi : x ∉ Thi := fun h => hxnotA (Finset.mem_union_left _ h)
          have hneM : w x ≠ M := fun h => hxnotHi (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          have hltM : w x < M := lt_of_le_of_ne (hwM x) hneM
          linarith
        have hα_pos : 0 < αs := lt_min ha1_pos ha2_pos
        have hα_le_a1 : αs ≤ a1 := min_le_left _ _
        have hα_le_a2 : αs ≤ a2 := min_le_right _ _
        have hα_le_M : αs ≤ M := by
          rcases hAne with ⟨x₀, hx₀⟩
          have h1 : a1 ≤ w x₀ := Finset.inf'_le w hx₀
          linarith [hwM x₀]
        let w' : α → ℚ := fun x => if x ∈ A then w x - αs else w x
        let M' : ℚ := M - αs
        have hM'0 : 0 ≤ M' := by linarith
        have hw'0 : ∀ x, 0 ≤ w' x := by
          intro x
          dsimp only [w']
          split_ifs with hx
          · have h1 : a1 ≤ w x := Finset.inf'_le w hx
            linarith
          · exact hw0 x
        have hw'M : ∀ x, w' x ≤ M' := by
          intro x
          dsimp only [w', M']
          split_ifs with hx
          · linarith [hwM x]
          · have hmem : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
            have h2 : a2 ≤ M - w x := Finset.inf'_le (fun y => M - w y) hmem
            linarith
        have hsum' : ∑ x : α, w' x = (K : ℚ) * M' := by
          calc
            ∑ x : α, w' x = ∑ x : α, (w x - if x ∈ A then αs else 0) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  dsimp only [w']
                  split_ifs <;> ring
            _ = (∑ x : α, w x) - ∑ x : α, (if x ∈ A then αs else 0) :=
                  Finset.sum_sub_distrib _ _
            _ = (K : ℚ) * M - (A.card : ℚ) * αs := by
                  rw [hsum, ← Finset.sum_filter]
                  have hfilt : Finset.univ.filter (fun x : α => x ∈ A) = A := by ext x; simp
                  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
            _ = (K : ℚ) * M' := by rw [hAcard]; dsimp only [M']; ring
        let Tmid' := Finset.univ.filter (fun x : α => 0 < w' x ∧ w' x < M')
        have hsub_mid : Tmid' ⊆ Tmid := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hx1, hx2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, ?_⟩
          · dsimp only [w'] at hx1
            split_ifs at hx1 <;> linarith
          · dsimp only [w', M'] at hx2
            split_ifs at hx2
            · linarith
            · linarith
        have hlt_mid : Tmid'.card < Tmid.card := by
          by_cases hM'eq : M' = 0
          · have hemp' : Tmid' = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
              linarith
            rw [hemp', Finset.card_empty]
            exact Finset.card_pos.mpr hmid_ne
          · have hM'_pos : 0 < M' := lt_of_le_of_ne hM'0 (Ne.symm hM'eq)
            by_cases hle12 : a1 ≤ a2
            · have hαeq : αs = a1 := min_eq_left hle12
              obtain ⟨z₀, hz₀A, hz₀eq⟩ := Finset.exists_mem_eq_inf' hAne w
              have hz₀_not_mid' : z₀ ∉ Tmid' := by
                intro hmem
                have hpos' : 0 < w' z₀ := (Finset.mem_filter.mp hmem).2.1
                simp only [w', hz₀A, ↓reduceIte] at hpos'
                linarith
              have hz₀_mid : z₀ ∈ Tmid := by
                rcases Finset.mem_union.mp hz₀A with hz_hi | hz_B
                · have h1 : w z₀ = M := (Finset.mem_filter.mp hz_hi).2
                  exfalso
                  have : M' = 0 := by dsimp only [M']; linarith
                  exact hM'eq this
                · exact hBsub hz_B
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub_mid, fun heq => hz₀_not_mid' (heq.symm ▸ hz₀_mid)⟩)
            · have hαeq : αs = a2 := min_eq_right (le_of_not_ge hle12)
              obtain ⟨z₀, hz₀Ac, hz₀eq⟩ := Finset.exists_mem_eq_inf' hAcne (fun y => M - w y)
              have hz₀_notA : z₀ ∉ A := (Finset.mem_sdiff.mp hz₀Ac).2
              have hz₀_not_mid' : z₀ ∉ Tmid' := by
                intro hmem
                have hlt' : w' z₀ < M' := (Finset.mem_filter.mp hmem).2.2
                simp only [w', hz₀_notA, ↓reduceIte, M'] at hlt'
                linarith
              have hz₀_mid : z₀ ∈ Tmid := by
                have hz_not_hi : z₀ ∉ Thi := fun h => hz₀_notA (Finset.mem_union_left _ h)
                have hneM : w z₀ ≠ M :=
                  fun h => hz_not_hi (Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, h⟩)
                have hltM : w z₀ < M := lt_of_le_of_ne (hwM z₀) hneM
                have hpos : 0 < w z₀ := by
                  by_contra hle0
                  have hw0z : w z₀ = 0 := le_antisymm (le_of_not_gt hle0) (hw0 z₀)
                  have : M' = 0 := by dsimp only [M']; linarith
                  exact hM'eq this
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hpos, hltM⟩
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub_mid, fun heq => hz₀_not_mid' (heq.symm ▸ hz₀_mid)⟩)
        have hTmid_le : Tmid.card ≤ r + 1 := hr
        have hr' : Tmid'.card ≤ r := by omega
        obtain ⟨L', hL'inv, hL'sum, hL'rep⟩ := ih w' M' hM'0 hw'0 hw'M hsum' hr'
        refine ⟨(αs, A) :: L', ?_, ?_, fun x => ?_⟩
        · intro cS hcS
          rcases List.mem_cons.mp hcS with rfl | hmem
          · exact ⟨le_of_lt hα_pos, hAcard⟩
          · exact hL'inv cS hmem
        · simp only [List.map_cons, List.sum_cons, hL'sum, M']
          ring
        · simp only [List.map_cons, List.sum_cons, ← hL'rep x]
          dsimp only [w']
          split_ifs <;> ring
      · have hemp : Tmid = ∅ := Finset.not_nonempty_iff_eq_empty.mp hmid_ne
        have hr0 : Tmid.card ≤ r := by rw [hemp]; exact Nat.zero_le r
        exact ih w M hM hw0 hwM hsum hr0

/-- **Chor–Goldreich Flat-Source Convex Decomposition Theorem (`minEntropy_convex_combination_flat`):**
Every finite `ℚ`-valued `k`-source `X` on `Fin n → Bool` is an exact finite `ℚ`-convex combination
of flat `k`-sources supported on `2 ^ k`-element subsets. -/
theorem minEntropy_convex_combination_flat {n k : Nat} (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    (hmin : HasMinEntropy X k) :
    ∃ L : List (ℚ × Finset (Fin n → Bool)),
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.2.card = 2 ^ k) ∧
      (L.map Prod.fst).sum = 1 ∧
      (∀ x : Fin n → Bool,
        X.p x = (L.map (fun p =>
          p.1 * if x ∈ p.2 then (1 : ℚ) / (2 : ℚ) ^ k else 0)).sum) := by
  have hK : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hM : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ k := by positivity
  have hsum : ∑ x : Fin n → Bool, X.p x = ((2 ^ k : Nat) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by
    rw [X.sum_one]
    have hne : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  obtain ⟨L0, hinv0, hsum0, hrep0⟩ :=
    peel_k_uniform_aux (2 ^ k) hK
      (Finset.univ.filter (fun x : Fin n → Bool => 0 < X.p x ∧ X.p x < (1 : ℚ) / (2 : ℚ) ^ k)).card
      X.p ((1 : ℚ) / (2 : ℚ) ^ k) hM X.nonneg hmin hsum le_rfl
  let L : List (ℚ × Finset (Fin n → Bool)) := L0.map (fun p => (p.1 * (2 : ℚ) ^ k, p.2))
  refine ⟨L, ?_, ?_, fun x => ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
    exact ⟨mul_nonneg (hinv0 p0 hp0).1 (by positivity), (hinv0 p0 hp0).2⟩
  · have hmap_fst : L.map Prod.fst = (L0.map Prod.fst).map (fun c => c * (2 : ℚ) ^ k) := by
      simp [L, List.map_map, Function.comp_def]
    rw [hmap_fst]
    have hscale : ∀ (xs : List ℚ) (s : ℚ), (xs.map (fun c => c * s)).sum = xs.sum * s := by
      intro xs s
      induction xs with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    rw [hscale, hsum0]
    have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [hne]
  · rw [hrep0 x]
    dsimp only [L]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun p0 _ => ?_
    dsimp only [Function.comp_apply]
    have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
    split_ifs
    · field_simp [hne]
    · ring

end MinEntropyAndFlatSources

/-! ## Section 2: Standard & Strong Extractors and Trevisan's Extractor -/

section ExtractorDefs

/-- Output distribution `Ext(X, U_d)` of an extractor `Ext` on source `X`. -/
def extDist {n d m : Nat}
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) : NisanZuckermanExtractorCore.Dist (Fin m → Bool) :=
  mapDist (fun xy => Ext xy.1 xy.2) (prodDist X (unifDist (Fin d → Bool)))

/-- Joint seed-output distribution `(U_d, Ext(X, U_d))` of a strong extractor `Ext` on source `X`. -/
def strongExtDist {n d m : Nat}
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    NisanZuckermanExtractorCore.Dist ((Fin d → Bool) × (Fin m → Bool)) :=
  mapDist (fun xy => (xy.2, Ext xy.1 xy.2)) (prodDist X (unifDist (Fin d → Bool)))

/-- `Ext` is a `(k, ε)`-**extractor** if for every `k`-source `X`, `Ext(X, U_d)` is `ε`-close in
total variation distance to `U_m`. -/
def IsExtractor (n d m k : Nat) (ε : ℚ)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) : Prop :=
  ∀ X : NisanZuckermanExtractorCore.Dist (Fin n → Bool), HasMinEntropy X k →
    tvDist (extDist Ext X) (unifDist (Fin m → Bool)) ≤ ε

/-- `Ext` is a `(k, ε)`-**strong extractor** if for every `k`-source `X`, `(U_d, Ext(X, U_d))` is
`ε`-close in total variation distance to `U_d × U_m`. -/
def IsStrongExtractor (n d m k : Nat) (ε : ℚ)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) : Prop :=
  ∀ X : NisanZuckermanExtractorCore.Dist (Fin n → Bool), HasMinEntropy X k →
    tvDist (strongExtDist Ext X) (unifDist ((Fin d → Bool) × (Fin m → Bool))) ≤ ε

/-- Every `(k, ε)`-strong extractor is a `(k, ε)`-extractor (by marginalizing out the seed). -/
theorem IsStrongExtractor.toIsExtractor {n d m k : Nat} {ε : ℚ}
    {Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hstrong : IsStrongExtractor n d m k ε Ext) :
    IsExtractor n d m k ε Ext := by
  intro X hmin
  have h1 : extDist Ext X = mapDist Prod.snd (strongExtDist Ext X) := by
    unfold extDist strongExtDist
    rw [mapDist_comp]
  have h2 : unifDist (Fin m → Bool) =
      mapDist Prod.snd (unifDist ((Fin d → Bool) × (Fin m → Bool))) := by
    symm
    refine mapDist_unif_of_regular Prod.snd (Fintype.card (Fin d → Bool)) fun z => ?_
    have hfilt : Finset.univ.filter (fun p : (Fin d → Bool) × (Fin m → Bool) => p.2 = z) =
        Finset.univ.image (fun y : Fin d → Bool => (y, z)) := by
      ext ⟨y, z'⟩
      simp [eq_comm]
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
  rw [h1, h2]
  exact le_trans (tvDist_mapDist_le Prod.snd _ _) (hstrong X hmin)

/-- Restrict a seed `y : Fin d → Bool` to the `ℓ` coordinates of `D.sets i` in increasing order. -/
def restrictSeed {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m)
    (y : Fin d → Bool) : Fin ℓ → Bool :=
  fun r => y ((D.sets i).orderEmbOfFin (D.card_eq i) r)

/-- **Trevisan's Extractor (`trevisanExt`):**
Given a binary encoder `Enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool)` and a weak design
`D : WeakDesign m d ℓ ρ`, maps source `x` and seed `y` to the `m`-bit string whose `i`-th bit is
`Enc x (bitsToFin (restrictSeed D i y))`. -/
def trevisanExt {n m d ℓ : Nat} {ρ : ℚ}
    (Enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool))
    (D : WeakDesign m d ℓ ρ)
    (x : Fin n → Bool) (y : Fin d → Bool) : Fin m → Bool :=
  fun i => Enc x (bitsToFin (restrictSeed D i y))

end ExtractorDefs

/-! ## Section 3: Yao's Next-Bit Predictor Hybrid Lemma (Strong & Standard Variants) -/

section YaoHybrid

/-- Hybrid `m`-bit string taking the first `k` bits from `Ext x y` and the remaining bits from
uniform `u`. -/
def hybridVec {n d m : Nat}
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) (y : Fin d → Bool) (u : Fin m → Bool) (k : Nat) : Fin m → Bool :=
  fun j => if j.val < k then Ext x y j else u j

/-- Acceptance probability of strong distinguisher `T` on the `k`-th hybrid distribution. -/
def strongHybridProb {n d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (k : Nat) : ℚ :=
  probEvent (prodDist X (prodDist (unifDist (Fin d → Bool)) (unifDist (Fin m → Bool))))
    (fun xyu => T (xyu.2.1, hybridVec Ext xyu.1 xyu.2.1 xyu.2.2 k))

/-- Explicit expectation expansion of `strongHybridProb`. -/
theorem strongHybridProb_eq {n d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (k : Nat) :
    strongHybridProb T Ext X k =
      ∑ x : Fin n → Bool, X.p x *
        ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
              if T (y, hybridVec Ext x y u k) = true then (1 : ℚ) else 0)) := by
  unfold strongHybridProb probEvent prodDist
  simp only [unifDist_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

/-- At `k = 0`, `strongHybridProb` equals the uniform acceptance probability of `T`. -/
theorem strongHybridProb_zero {n d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    strongHybridProb T Ext X 0 =
      probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T := by
  rw [strongHybridProb_eq]
  have hhyb : ∀ x y u, hybridVec Ext x y u 0 = u := fun x y u => by
    funext j; simp [hybridVec]
  simp_rw [hhyb]
  have hfact :
      ∑ x : Fin n → Bool, X.p x *
        ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
              if T (y, u) = true then (1 : ℚ) else 0)) =
      (∑ x : Fin n → Bool, X.p x) *
        ((Fintype.card ((Fin d → Bool) × (Fin m → Bool)) : ℚ)⁻¹ *
          ∑ yu : (Fin d → Bool) × (Fin m → Bool),
            if T yu = true then (1 : ℚ) else 0) := by
    rw [← Finset.sum_mul, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
    ring
  rw [hfact, X.sum_one, one_mul]
  unfold probEvent
  simp only [unifDist_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun yu _ => by split_ifs <;> ring

/-- At `k = m`, `strongHybridProb` equals the extractor acceptance probability of `T`. -/
theorem strongHybridProb_full {n d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    strongHybridProb T Ext X m = probEvent (strongExtDist Ext X) T := by
  rw [strongHybridProb_eq]
  have hhyb : ∀ x y u, hybridVec Ext x y u m = Ext x y := fun x y u => by
    funext j; simp [hybridVec, j.isLt]
  simp_rw [hhyb]
  have hconst : ∀ x y,
      (Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
        ∑ _u : Fin m → Bool, (if T (y, Ext x y) = true then (1 : ℚ) else 0) =
      if T (y, Ext x y) = true then (1 : ℚ) else 0 := by
    intro x y
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (Fin m → Bool) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hne]
  have hstep :
      ∑ x : Fin n → Bool, X.p x *
        ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ _u : Fin m → Bool,
              if T (y, Ext x y) = true then (1 : ℚ) else 0)) =
      ∑ x : Fin n → Bool, ∑ y : Fin d → Bool,
        if T (y, Ext x y) = true then X.p x * (Fintype.card (Fin d → Bool) : ℚ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc := hconst x y
    have hmul : (Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
        ∑ _u : Fin m → Bool, (if T (y, Ext x y) = true then (1 : ℚ) else 0) =
      if T (y, Ext x y) = true then (1 : ℚ) else 0 := hc
    calc
      X.p x * ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ _u : Fin m → Bool, if T (y, Ext x y) = true then (1 : ℚ) else 0))
          = X.p x * ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
              (if T (y, Ext x y) = true then (1 : ℚ) else 0)) := by rw [hmul]
      _ = if T (y, Ext x y) = true then X.p x * (Fintype.card (Fin d → Bool) : ℚ)⁻¹ else 0 := by
            split_ifs <;> ring
  rw [hstep]
  unfold strongExtDist
  rw [probEvent_mapDist]
  unfold probEvent prodDist
  rw [Fintype.sum_prod_type]
  simp [unifDist_apply]

/-- **Strong Hybrid Lemma (`strong_hybrid_step_exists`):**
If `T` distinguishes `(U_d, Ext(X, U_d))` from `U_d × U_m` with advantage `> ε` (`m > 0`), then
some coordinate `i : Fin m` satisfies `strongHybridProb (i + 1) - strongHybridProb i > ε / m`. -/
theorem strong_hybrid_step_exists {n d m : Nat} (hm : 0 < m)
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) {ε : ℚ}
    (hadv : ε < probEvent (strongExtDist Ext X) T -
      probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) :
    ∃ i : Fin m,
      ε / (m : ℚ) < strongHybridProb T Ext X (i.val + 1) - strongHybridProb T Ext X i.val := by
  have htele :
      ∑ i : Fin m, (strongHybridProb T Ext X (i.val + 1) - strongHybridProb T Ext X i.val) =
        strongHybridProb T Ext X m - strongHybridProb T Ext X 0 := by
    have hrange :
        ∑ i : Fin m, (strongHybridProb T Ext X (i.val + 1) - strongHybridProb T Ext X i.val) =
        ∑ k ∈ Finset.range m, (strongHybridProb T Ext X (k + 1) - strongHybridProb T Ext X k) := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hrange]
    exact Finset.sum_range_sub (strongHybridProb T Ext X) m
  rw [strongHybridProb_full, strongHybridProb_zero] at htele
  by_contra hall
  push Not at hall
  have hsum_le :
      ∑ i : Fin m, (strongHybridProb T Ext X (i.val + 1) - strongHybridProb T Ext X i.val) ≤ ε := by
    calc
      ∑ i : Fin m, (strongHybridProb T Ext X (i.val + 1) - strongHybridProb T Ext X i.val)
          ≤ ∑ _i : Fin m, ε / (m : ℚ) := Finset.sum_le_sum fun i _ => hall i
      _ = (m : ℚ) * (ε / (m : ℚ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ε := by
            have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
            field_simp [hm_ne]
  linarith

/-- Splice a prefix `p : {j : Fin m // j.val < i.val} → Bool`, bit `b : Bool` at position `i`,
and suffix `u : Fin m → Bool` into a full `m`-bit string. -/
def spliceVec {m : Nat} (i : Fin m) (p : {j : Fin m // j.val < i.val} → Bool)
    (b : Bool) (u : Fin m → Bool) : Fin m → Bool :=
  fun j => if hj : j.val < i.val then p ⟨j, hj⟩ else if j = i then b else u j

/-- Yao's next-bit predictor from a strong distinguisher `T`: feeds `(y, spliceVec i p b u)` to `T`
and outputs `b` if `T` accepts, or `!b` if `T` rejects. -/
def yaoNextBitPred {d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (i : Fin m) (y : Fin d → Bool)
    (p : {j : Fin m // j.val < i.val} → Bool)
    (b : Bool) (u : Fin m → Bool) : Bool :=
  if T (y, spliceVec i p b u) then b else !b

/-- Pointwise Yao next-bit identity (exact before averaging over `y, u`):
averaging `1[yaoNextBitPred ... b = c]` over uniform `b ∈ {false, true}` equals
`1/2 + (1[T(y, z_c)] - E_b[1[T(y, z_b)]])`. -/
theorem yao_nextBit_pointwise_eq {d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (i : Fin m) (y : Fin d → Bool)
    (p : {j : Fin m // j.val < i.val} → Bool)
    (u : Fin m → Bool) (c : Bool) :
    ((if yaoNextBitPred T i y p false u = c then (1 : ℚ) else 0) +
     (if yaoNextBitPred T i y p true u = c then (1 : ℚ) else 0)) / 2 =
    1 / 2 + ((if T (y, spliceVec i p c u) = true then (1 : ℚ) else 0) -
      ((if T (y, spliceVec i p false u) = true then (1 : ℚ) else 0) +
       (if T (y, spliceVec i p true u) = true then (1 : ℚ) else 0)) / 2) := by
  unfold yaoNextBitPred
  cases c <;>
    cases h0 : T (y, spliceVec i p false u) <;>
    cases h1 : T (y, spliceVec i p true u) <;>
    norm_num

private theorem spliceVec_eq_hybrid_succ {n d m : Nat}
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) (y : Fin d → Bool) (u : Fin m → Bool) (i : Fin m) :
    spliceVec i (fun j => Ext x y j.1) (Ext x y i) u = hybridVec Ext x y u (i.val + 1) := by
  funext j
  unfold spliceVec hybridVec
  by_cases hlt : j.val < i.val
  · have hlt1 : j.val < i.val + 1 := by omega
    simp [hlt, hlt1]
  · by_cases heq : j = i
    · subst heq
      simp
    · have hge : ¬(j.val < i.val + 1) := by
        have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
        omega
      simp [hlt, heq, hge]

private theorem sum_spliceVec_bool_eq_hybrid {n d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) (y : Fin d → Bool) (i : Fin m) :
    ∑ u : Fin m → Bool,
      (((if T (y, spliceVec i (fun j => Ext x y j.1) false u) = true then (1 : ℚ) else 0) +
        (if T (y, spliceVec i (fun j => Ext x y j.1) true u) = true then (1 : ℚ) else 0)) / 2) =
    ∑ u : Fin m → Bool,
      if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0 := by
  let upd : Bool → (Fin m → Bool) → (Fin m → Bool) := fun b u j => if j = i then b else u j
  have hsplice_upd : ∀ b u,
      spliceVec i (fun j => Ext x y j.1) b u = hybridVec Ext x y (upd b u) i.val := by
    intro b u
    funext j
    unfold spliceVec hybridVec upd
    by_cases hlt : j.val < i.val
    · simp [hlt]
    · by_cases heq : j = i
      · subst heq; simp
      · simp [hlt, heq]
  simp_rw [hsplice_upd]
  have hflip_sum :
      ∑ u : Fin m → Bool,
        (if T (y, hybridVec Ext x y (upd false u) i.val) = true then (1 : ℚ) else 0) +
      ∑ u : Fin m → Bool,
        (if T (y, hybridVec Ext x y (upd true u) i.val) = true then (1 : ℚ) else 0) =
      2 * ∑ u : Fin m → Bool,
        if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0 := by
    let flipI : (Fin m → Bool) → (Fin m → Bool) := fun u j => if j = i then !u j else u j
    have hinv : ∀ u, flipI (flipI u) = u := by
      intro u; funext j; dsimp only [flipI]; split_ifs <;> simp
    have hsplit : ∀ u : Fin m → Bool,
        (if T (y, hybridVec Ext x y (upd false u) i.val) = true then (1 : ℚ) else 0) +
        (if T (y, hybridVec Ext x y (upd true u) i.val) = true then (1 : ℚ) else 0) =
        (if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0) +
        (if T (y, hybridVec Ext x y (flipI u) i.val) = true then (1 : ℚ) else 0) := by
      intro u
      cases hui : u i
      · have h0 : upd false u = u := by
          funext j; dsimp only [upd]; split_ifs with h <;> [subst h; rfl]; exact hui.symm
        have h1 : upd true u = flipI u := by
          funext j; dsimp only [upd, flipI]; split_ifs with h <;> [subst h; rfl]; simp [hui]
        rw [h0, h1]
      · have h0 : upd true u = u := by
          funext j; dsimp only [upd]; split_ifs with h <;> [subst h; rfl]; exact hui.symm
        have h1 : upd false u = flipI u := by
          funext j; dsimp only [upd, flipI]; split_ifs with h <;> [subst h; rfl]; simp [hui]
        rw [h0, h1, add_comm]
    rw [← Finset.sum_add_distrib]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hbij :
        ∑ u : Fin m → Bool,
          (if T (y, hybridVec Ext x y (flipI u) i.val) = true then (1 : ℚ) else 0) =
        ∑ u : Fin m → Bool,
          (if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0) := by
      refine Fintype.sum_equiv
        ⟨flipI, flipI, hinv, hinv⟩ _ _ (fun _ => rfl)
    rw [hbij]; ring
  calc
    ∑ u : Fin m → Bool,
        (((if T (y, hybridVec Ext x y (upd false u) i.val) = true then (1 : ℚ) else 0) +
          (if T (y, hybridVec Ext x y (upd true u) i.val) = true then (1 : ℚ) else 0)) / 2)
        = (∑ u : Fin m → Bool,
            (if T (y, hybridVec Ext x y (upd false u) i.val) = true then (1 : ℚ) else 0) +
           ∑ u : Fin m → Bool,
            (if T (y, hybridVec Ext x y (upd true u) i.val) = true then (1 : ℚ) else 0)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ u : Fin m → Bool,
          if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0 := by
          rw [hflip_sum]; ring

/-- **Yao's Strong Next-Bit Predictor Exact Identity (`yao_strong_nextBit_prob_eq`):**
The prediction probability of `yaoNextBitPred T i` over `x ← X, y ← U_d, b ← U_1, u ← U_m` equals
`1/2 + (strongHybridProb T Ext X (i + 1) - strongHybridProb T Ext X i)`. -/
theorem yao_strong_nextBit_prob_eq {n d m : Nat}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (i : Fin m) :
    probEvent
      (prodDist X (prodDist (unifDist (Fin d → Bool))
        (prodDist (unifDist Bool) (unifDist (Fin m → Bool)))))
      (fun xybu =>
        decide (yaoNextBitPred T i xybu.2.1 (fun j => Ext xybu.1 xybu.2.1 j.1)
          xybu.2.2.1 xybu.2.2.2 = Ext xybu.1 xybu.2.1 i)) =
    1 / 2 + (strongHybridProb T Ext X (i.val + 1) - strongHybridProb T Ext X i.val) := by
  have hLHS :
      probEvent
        (prodDist X (prodDist (unifDist (Fin d → Bool))
          (prodDist (unifDist Bool) (unifDist (Fin m → Bool)))))
        (fun xybu =>
          decide (yaoNextBitPred T i xybu.2.1 (fun j => Ext xybu.1 xybu.2.1 j.1)
            xybu.2.2.1 xybu.2.2.2 = Ext xybu.1 xybu.2.1 i)) =
      ∑ x : Fin n → Bool, X.p x *
        ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
              ((if yaoNextBitPred T i y (fun j => Ext x y j.1) false u = Ext x y i
                  then (1 : ℚ) else 0) +
               (if yaoNextBitPred T i y (fun j => Ext x y j.1) true u = Ext x y i
                  then (1 : ℚ) else 0)) / 2)) := by
    unfold probEvent prodDist
    simp only [unifDist_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcardBool : (Fintype.card Bool : ℚ) = 2 := by simp
    rw [hcardBool]
    simp only [decide_eq_true_eq]
    split_ifs <;> ring
  rw [hLHS]
  simp_rw [yao_nextBit_pointwise_eq, spliceVec_eq_hybrid_succ]
  have hinner : ∀ x : Fin n → Bool,
      (Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
        ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
          ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
            (1 / 2 + ((if T (y, hybridVec Ext x y u (i.val + 1)) = true then (1 : ℚ) else 0) -
              ((if T (y, spliceVec i (fun j => Ext x y j.1) false u) = true then (1 : ℚ) else 0) +
               (if T (y, spliceVec i (fun j => Ext x y j.1) true u) = true then (1 : ℚ) else 0)) / 2))) =
      1 / 2 +
        ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
              if T (y, hybridVec Ext x y u (i.val + 1)) = true then (1 : ℚ) else 0) -
         (Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
              if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0)) := by
    intro x
    have hsum_y : ∀ y : Fin d → Bool,
        ∑ u : Fin m → Bool,
          (1 / 2 + ((if T (y, hybridVec Ext x y u (i.val + 1)) = true then (1 : ℚ) else 0) -
            ((if T (y, spliceVec i (fun j => Ext x y j.1) false u) = true then (1 : ℚ) else 0) +
             (if T (y, spliceVec i (fun j => Ext x y j.1) true u) = true then (1 : ℚ) else 0)) / 2)) =
        (Fintype.card (Fin m → Bool) : ℚ) * (1 / 2) +
          ((∑ u : Fin m → Bool, if T (y, hybridVec Ext x y u (i.val + 1)) = true then (1 : ℚ) else 0) -
           (∑ u : Fin m → Bool, if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0)) := by
      intro y
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, sum_spliceVec_bool_eq_hybrid]
    simp_rw [hsum_y]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hd_ne : (Fintype.card (Fin d → Bool) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hm_ne : (Fintype.card (Fin m → Bool) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hd_ne, hm_ne]
  simp_rw [hinner]
  rw [strongHybridProb_eq, strongHybridProb_eq]
  calc
    ∑ x : Fin n → Bool, X.p x * (1 / 2 + (
        (Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
              if T (y, hybridVec Ext x y u (i.val + 1)) = true then (1 : ℚ) else 0) -
        (Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
          ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
              if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0)))
        = (∑ x : Fin n → Bool, X.p x) * (1 / 2) +
          ((∑ x : Fin n → Bool, X.p x *
              ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
                ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
                  ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
                    if T (y, hybridVec Ext x y u (i.val + 1)) = true then (1 : ℚ) else 0))) -
           (∑ x : Fin n → Bool, X.p x *
              ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
                ((Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
                  ∑ y : Fin d → Bool, ∑ u : Fin m → Bool,
                    if T (y, hybridVec Ext x y u i.val) = true then (1 : ℚ) else 0)))) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = 1 / 2 + _ := by rw [X.sum_one, one_mul]

/-- **Yao's Strong Next-Bit Predictor Existence (`yao_strong_nextBit_predictor_exists`):**
Any strong distinguisher `T` with advantage `> ε` yields a coordinate `i : Fin m` whose Yao
next-bit predictor succeeds with probability `> 1/2 + ε / m`. -/
theorem yao_strong_nextBit_predictor_exists {n d m : Nat} (hm : 0 < m)
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) {ε : ℚ}
    (hadv : ε < probEvent (strongExtDist Ext X) T -
      probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) :
    ∃ i : Fin m,
      1 / 2 + ε / (m : ℚ) <
        probEvent
          (prodDist X (prodDist (unifDist (Fin d → Bool))
            (prodDist (unifDist Bool) (unifDist (Fin m → Bool)))))
          (fun xybu =>
            decide (yaoNextBitPred T i xybu.2.1 (fun j => Ext xybu.1 xybu.2.1 j.1)
              xybu.2.2.1 xybu.2.2.2 = Ext xybu.1 xybu.2.1 i)) := by
  obtain ⟨i, hi⟩ := strong_hybrid_step_exists hm T Ext X hadv
  refine ⟨i, ?_⟩
  rw [yao_strong_nextBit_prob_eq]
  linarith

/-- **Yao's Standard Next-Bit Predictor Existence (`yao_standard_nextBit_predictor_exists`):**
Specializing `yao_strong_nextBit_predictor_exists` to a seed-oblivious distinguisher
`T_std : (Fin m → Bool) → Bool`. -/
theorem yao_standard_nextBit_predictor_exists {n d m : Nat} (hm : 0 < m)
    (T_std : (Fin m → Bool) → Bool)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) {ε : ℚ}
    (hadv : ε < probEvent (extDist Ext X) T_std - probEvent (unifDist (Fin m → Bool)) T_std) :
    ∃ i : Fin m,
      1 / 2 + ε / (m : ℚ) <
        probEvent
          (prodDist X (prodDist (unifDist (Fin d → Bool))
            (prodDist (unifDist Bool) (unifDist (Fin m → Bool)))))
          (fun xybu =>
            decide (yaoNextBitPred (fun p => T_std p.2) i xybu.2.1
              (fun j => Ext xybu.1 xybu.2.1 j.1) xybu.2.2.1 xybu.2.2.2 =
              Ext xybu.1 xybu.2.1 i)) := by
  have h1 : probEvent (strongExtDist Ext X) (fun p => T_std p.2) = probEvent (extDist Ext X) T_std := by
    unfold strongExtDist extDist
    rw [probEvent_mapDist, probEvent_mapDist]
  have h2 : probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) (fun p => T_std p.2) =
      probEvent (unifDist (Fin m → Bool)) T_std := by
    have hmar : unifDist (Fin m → Bool) =
        mapDist Prod.snd (unifDist ((Fin d → Bool) × (Fin m → Bool))) := by
      symm
      refine mapDist_unif_of_regular Prod.snd (Fintype.card (Fin d → Bool)) fun z => ?_
      have hfilt : Finset.univ.filter (fun p : (Fin d → Bool) × (Fin m → Bool) => p.2 = z) =
          Finset.univ.image (fun y : Fin d → Bool => (y, z)) := by
        ext ⟨y, z'⟩; simp [eq_comm]
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
    rw [hmar, probEvent_mapDist]
  exact yao_strong_nextBit_predictor_exists hm (fun p => T_std p.2) Ext X (by linarith)

end YaoHybrid

/-! ## Section 4: Seed Splitting, Advice Compression, & Trevisan's Reconstruction Lemma -/

section AdviceCompression

/-- Complement cardinality `(Finset.univ \ D.sets i).card = d - ℓ`. -/
theorem card_compl_design_set {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m) :
    (Finset.univ \ D.sets i).card = d - ℓ := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, D.card_eq i]

/-- Coordinate equivalence `Fin ℓ ⊕ Fin (d - ℓ) ≃ Fin d` separating `D.sets i` from its complement. -/
noncomputable def designCoordEquiv {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m) :
    Fin ℓ ⊕ Fin (d - ℓ) ≃ Fin d :=
  let eIn : Fin ℓ ≃ {c : Fin d // c ∈ D.sets i} :=
    ((D.sets i).orderIsoOfFin (D.card_eq i)).toEquiv
  let eOut : Fin (d - ℓ) ≃ {c : Fin d // c ∈ Finset.univ \ D.sets i} :=
    ((Finset.univ \ D.sets i).orderIsoOfFin (card_compl_design_set D i)).toEquiv
  let eCompl : {c : Fin d // c ∈ Finset.univ \ D.sets i} ≃ {c : Fin d // c ∉ D.sets i} :=
    Equiv.subtypeEquivRight (fun c => by simp)
  (Equiv.sumCongr eIn (eOut.trans eCompl)).trans (Equiv.sumCompl (· ∈ D.sets i))

/-- Seed splitting equivalence `(Fin d → Bool) ≃ (Fin ℓ → Bool) × (Fin (d - ℓ) → Bool)` separating
the coordinates inside `D.sets i` from the outside coordinates. -/
noncomputable def seedSplitEquiv {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m) :
    (Fin d → Bool) ≃ (Fin ℓ → Bool) × (Fin (d - ℓ) → Bool) :=
  (Equiv.arrowCongr (designCoordEquiv D i).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin ℓ) (Fin (d - ℓ)) Bool)

/-- Recombine inside bits `yIn : Fin ℓ → Bool` and outside bits `yOut : Fin (d - ℓ) → Bool` into a
full `d`-bit seed `Fin d → Bool`. -/
noncomputable def recombineSeed {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m)
    (yIn : Fin ℓ → Bool) (yOut : Fin (d - ℓ) → Bool) : Fin d → Bool :=
  (seedSplitEquiv D i).symm (yIn, yOut)

/-- Evaluating `recombineSeed D i yIn yOut` on `D.sets i` recovers `yIn` verbatim. -/
theorem restrictSeed_recombineSeed {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m)
    (yIn : Fin ℓ → Bool) (yOut : Fin (d - ℓ) → Bool) :
    restrictSeed D i (recombineSeed D i yIn yOut) = yIn := by
  funext r
  have hcoord : designCoordEquiv D i (Sum.inl r) = (D.sets i).orderEmbOfFin (D.card_eq i) r := rfl
  unfold restrictSeed recombineSeed seedSplitEquiv
  rw [← hcoord]
  simp

/-- Evaluating `recombineSeed D i yIn yOut` at any coordinate `c ∉ D.sets i` depends only on `yOut`
(and is independent of `yIn`). -/
theorem recombineSeed_eq_of_notMem {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m)
    (yIn₁ yIn₂ : Fin ℓ → Bool) (yOut : Fin (d - ℓ) → Bool) {c : Fin d} (hc : c ∉ D.sets i) :
    recombineSeed D i yIn₁ yOut c = recombineSeed D i yIn₂ yOut c := by
  let hc' : c ∈ Finset.univ \ D.sets i := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
  let rOut : Fin (d - ℓ) := ((Finset.univ \ D.sets i).orderIsoOfFin (card_compl_design_set D i)).symm ⟨c, hc'⟩
  have hcoord : designCoordEquiv D i (Sum.inr rOut) = c := by
    unfold designCoordEquiv
    simp [rOut]
  unfold recombineSeed seedSplitEquiv
  rw [← hcoord]
  simp

/-- Project `yIn : Fin ℓ → Bool` (coordinates on `D.sets i`) onto the overlap `D.sets i ∩ D.sets j`. -/
noncomputable def projectToInter {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i j : Fin m)
    (yIn : Fin ℓ → Bool) : Fin (D.sets i ∩ D.sets j).card → Bool :=
  fun t =>
    let c := (D.sets i ∩ D.sets j).orderEmbOfFin rfl t
    have hc : c ∈ D.sets i := (Finset.mem_inter.mp ((D.sets i ∩ D.sets j).orderEmbOfFin_mem rfl t)).1
    yIn (((D.sets i).orderIsoOfFin (D.card_eq i)).symm ⟨c, hc⟩)

/-- Extend an overlap assignment `v : Fin (D.sets i ∩ D.sets j).card → Bool` by `false` outside
`D.sets i ∩ D.sets j` to an assignment on `D.sets i`. -/
noncomputable def extendFromInter {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i j : Fin m)
    (v : Fin (D.sets i ∩ D.sets j).card → Bool) : Fin ℓ → Bool :=
  fun r =>
    let c := (D.sets i).orderEmbOfFin (D.card_eq i) r
    if hc : c ∈ D.sets i ∩ D.sets j then
      v (((D.sets i ∩ D.sets j).orderIsoOfFin rfl).symm ⟨c, hc⟩)
    else false

/-- Key intersection-locality lemma: for fixed `yOut`, restricting `recombineSeed D i yIn yOut` to
`D.sets j` depends ONLY on `projectToInter D i j yIn`! -/
theorem restrictSeed_recombineSeed_eq_extendFromInter {m d ℓ : Nat} {ρ : ℚ}
    (D : WeakDesign m d ℓ ρ) (i j : Fin m)
    (yIn : Fin ℓ → Bool) (yOut : Fin (d - ℓ) → Bool) :
    restrictSeed D j (recombineSeed D i yIn yOut) =
      restrictSeed D j (recombineSeed D i (extendFromInter D i j (projectToInter D i j yIn)) yOut) := by
  funext s
  unfold restrictSeed
  set c : Fin d := (D.sets j).orderEmbOfFin (D.card_eq j) s
  have hcj : c ∈ D.sets j := (D.sets j).orderEmbOfFin_mem (D.card_eq j) s
  by_cases hci : c ∈ D.sets i
  · let r : Fin ℓ := ((D.sets i).orderIsoOfFin (D.card_eq i)).symm ⟨c, hci⟩
    have hr_eq : (D.sets i).orderEmbOfFin (D.card_eq i) r = c := by
      change (((D.sets i).orderIsoOfFin (D.card_eq i) r) : Fin d) = c
      simp [r]
    have h1 : recombineSeed D i yIn yOut c = yIn r := by
      have h := congrFun (restrictSeed_recombineSeed D i yIn yOut) r
      simpa [restrictSeed, hr_eq] using h
    have h2 : recombineSeed D i (extendFromInter D i j (projectToInter D i j yIn)) yOut c =
        extendFromInter D i j (projectToInter D i j yIn) r := by
      have h := congrFun
        (restrictSeed_recombineSeed D i (extendFromInter D i j (projectToInter D i j yIn)) yOut) r
      simpa [restrictSeed, hr_eq] using h
    rw [h1, h2]
    unfold extendFromInter projectToInter
    have hcij : c ∈ D.sets i ∩ D.sets j := Finset.mem_inter.mpr ⟨hci, hcj⟩
    simp only [hr_eq, hcij, ↓reduceDIte]
    have hback : (D.sets i ∩ D.sets j).orderEmbOfFin rfl
        (((D.sets i ∩ D.sets j).orderIsoOfFin rfl).symm ⟨c, hcij⟩) = c := by
      change (((D.sets i ∩ D.sets j).orderIsoOfFin rfl
        (((D.sets i ∩ D.sets j).orderIsoOfFin rfl).symm ⟨c, hcij⟩)) : Fin d) = c
      simp
    simp only [hback, r]
  · exact recombineSeed_eq_of_notMem D i yIn _ yOut hci

/-- Binary advice table space for row `i` of weak design `D`: for each `j < i`, stores a Boolean
truth table on `|D.sets i ∩ D.sets j|` bits. -/
abbrev AdviceTable {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m) : Type :=
  (j : {j : Fin m // j.val < i.val}) → ((Fin (D.sets i ∩ D.sets j.1).card → Bool) → Bool)

/-- Exact cardinality of `AdviceTable D i`: `2 ^ (weakDesignOverlapSum D.sets i)`. -/
theorem card_adviceTable {m d ℓ : Nat} {ρ : ℚ} (D : WeakDesign m d ℓ ρ) (i : Fin m) :
    Fintype.card (AdviceTable D i) = 2 ^ (weakDesignOverlapSum D.sets i) := by
  unfold AdviceTable weakDesignOverlapSum
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro j₁ _ j₂ _ h; exact Subtype.ext h
  · intro j hj
    exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Extract the advice table of `x : Fin n → Bool` at row `i` given fixed outside seed `yOut`. -/
noncomputable def extractAdvice {n m d ℓ : Nat} {ρ : ℚ}
    (Enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool))
    (D : WeakDesign m d ℓ ρ) (i : Fin m)
    (yOut : Fin (d - ℓ) → Bool) (x : Fin n → Bool) : AdviceTable D i :=
  fun j v => Enc x (bitsToFin (restrictSeed D j.1 (recombineSeed D i (extendFromInter D i j.1 v) yOut)))

/-- Predictor truth table `Fin (2 ^ ℓ) → Bool` determined purely by `(T, D, i, yOut, b, u)` and an
advice table `adv : AdviceTable D i` (completely independent of `x`). -/
noncomputable def advicePredictorWord {m d ℓ : Nat} {ρ : ℚ}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (D : WeakDesign m d ℓ ρ) (i : Fin m)
    (yOut : Fin (d - ℓ) → Bool) (b : Bool) (u : Fin m → Bool)
    (adv : AdviceTable D i) : Fin (2 ^ ℓ) → Bool :=
  fun idx =>
    let yIn := finToBits idx
    yaoNextBitPred T i (recombineSeed D i yIn yOut)
      (fun j => adv j (projectToInter D i j.1 yIn)) b u

/-- Exact agreement between `advicePredictorWord` fed `extractAdvice x` and `yaoNextBitPred` run on
the true prefix of `trevisanExt Enc D x`. -/
theorem advicePredictorWord_extractAdvice_eq {n m d ℓ : Nat} {ρ : ℚ}
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (Enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool))
    (D : WeakDesign m d ℓ ρ) (i : Fin m)
    (yOut : Fin (d - ℓ) → Bool) (b : Bool) (u : Fin m → Bool)
    (x : Fin n → Bool) (idx : Fin (2 ^ ℓ)) :
    advicePredictorWord T D i yOut b u (extractAdvice Enc D i yOut x) idx =
      yaoNextBitPred T i (recombineSeed D i (finToBits idx) yOut)
        (fun j => trevisanExt Enc D x (recombineSeed D i (finToBits idx) yOut) j.1) b u := by
  unfold advicePredictorWord extractAdvice trevisanExt
  dsimp only
  congr 1
  funext j
  rw [restrictSeed_recombineSeed_eq_extendFromInter D i j.1 (finToBits idx) yOut]

/-- **Trevisan's Information-Theoretic Counting Reconstruction Lemma (`trevisan_reconstruction_lemma`):**
Fix any strong distinguisher `T`, row `i : Fin m`, outside seed `yOut`, flip bit `b`, suffix `u`,
and list-decodable code `C : ListDecodableCode n ℓ δ M`. The set `Bad` of source strings `x` whose
codeword `C.enc x` is predicted by `yaoNextBitPred` (with fixed `yOut, b, u`) on at least a
`1/2 + δ` fraction of `yIn ∈ Fin (2 ^ ℓ)` has cardinality at most
`2 ^ (weakDesignOverlapSum D.sets i) * M`. -/
theorem trevisan_reconstruction_lemma {n m d ℓ M : Nat} {ρ δ : ℚ}
    (C : ListDecodableCode n ℓ δ M)
    (D : WeakDesign m d ℓ ρ)
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool)
    (i : Fin m) (yOut : Fin (d - ℓ) → Bool) (b : Bool) (u : Fin m → Bool) :
    let Bad : Finset (Fin n → Bool) :=
      Finset.univ.filter (fun x : Fin n → Bool =>
        (1 / 2 + δ) * ((2 ^ ℓ : Nat) : ℚ) ≤
          (agreeCount (C.enc x)
            (fun idx =>
              yaoNextBitPred T i (recombineSeed D i (finToBits idx) yOut)
                (fun j => trevisanExt C.enc D x (recombineSeed D i (finToBits idx) yOut) j.1)
                b u) : ℚ))
    Bad.card ≤ 2 ^ (weakDesignOverlapSum D.sets i) * M := by
  intro Bad
  let f : (Fin n → Bool) → AdviceTable D i := extractAdvice C.enc D i yOut
  have hfiber : ∀ adv : AdviceTable D i,
      (Bad.filter (fun x => f x = adv)).card ≤ M := by
    intro adv
    let w : Fin (2 ^ ℓ) → Bool := advicePredictorWord T D i yOut b u adv
    have hsub : Bad.filter (fun x => f x = adv) ⊆
        Finset.univ.filter (fun x : Fin n → Bool =>
          (hammingDist (C.enc x) w : ℚ) ≤ (1 / 2 - δ) * ((2 ^ ℓ : Nat) : ℚ)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxBad, hfx⟩
      have hag : (1 / 2 + δ) * ((2 ^ ℓ : Nat) : ℚ) ≤
          (agreeCount (C.enc x) w : ℚ) := by
        have h1 := (Finset.mem_filter.mp hxBad).2
        have hpred_eq :
            (fun idx : Fin (2 ^ ℓ) =>
              yaoNextBitPred T i (recombineSeed D i (finToBits idx) yOut)
                (fun j => trevisanExt C.enc D x (recombineSeed D i (finToBits idx) yOut) j.1)
                b u) = w := by
          funext idx
          dsimp only [w]
          rw [← hfx]
          exact (advicePredictorWord_extractAdvice_eq T C.enc D i yOut b u x idx).symm
        rwa [hpred_eq] at h1
      have htot := hammingDist_add_agreeCount (C.enc x) w
      rw [Fintype.card_fin] at htot
      have htot_q : (hammingDist (C.enc x) w : ℚ) + (agreeCount (C.enc x) w : ℚ) =
          ((2 ^ ℓ : Nat) : ℚ) := by exact_mod_cast htot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩
    exact le_trans (Finset.card_le_card hsub) (C.list_bound w)
  have hpart : Bad.card = ∑ adv : AdviceTable D i, (Bad.filter (fun x => f x = adv)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hx => ⟨f x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  calc
    Bad.card = ∑ adv : AdviceTable D i, (Bad.filter (fun x => f x = adv)).card := hpart
    _ ≤ ∑ _adv : AdviceTable D i, M := Finset.sum_le_sum fun adv _ => hfiber adv
    _ = Fintype.card (AdviceTable D i) * M := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 2 ^ (weakDesignOverlapSum D.sets i) * M := by rw [card_adviceTable]

/-- **Trevisan's Generic Strong Extractor Theorem (`trevisan_strong_extractor_of_listDecodable`):**
If `D` is an `(ℓ, ρ)`-weak design, `C` is a `(ε / (2m), M)`-list-decodable code, `0 < m`, `0 < ε`,
and for every row `i : Fin m`,
`(2 ^ (weakDesignOverlapSum D.sets i) * M) * m ≤ ε * 2 ^ k`,
then `trevisanExt C.enc D` is an unconditional `(k, ε)`-strong extractor! -/
theorem trevisan_strong_extractor_of_listDecodable {n m d ℓ M k : Nat} {ρ ε : ℚ}
    (hm : 0 < m) (hε : 0 < ε)
    (D : WeakDesign m d ℓ ρ)
    (C : ListDecodableCode n ℓ (ε / (2 * (m : ℚ))) M)
    (hk : ∀ i : Fin m,
      ((2 ^ (weakDesignOverlapSum D.sets i) * M : Nat) : ℚ) * (m : ℚ) ≤
        ε * ((2 ^ k : Nat) : ℚ)) :
    IsStrongExtractor n d m k ε (trevisanExt C.enc D) := by
  intro X hmin
  by_contra hgt
  push Not at hgt
  set P := strongExtDist (trevisanExt C.enc D) X
  set Q := unifDist ((Fin d → Bool) × (Fin m → Bool))
  let T : (Fin d → Bool) × (Fin m → Bool) → Bool := fun z => decide (Q.p z ≤ P.p z)
  have hadv : ε < probEvent P T - probEvent Q T := by
    rw [tvDist_achieved P Q]
    exact hgt
  obtain ⟨i, hi⟩ := yao_strong_nextBit_predictor_exists hm T (trevisanExt C.enc D) X hadv
  -- Rewrite the prediction probability by splitting `y : Fin d → Bool` into `(yIn, yOut)`
  let g : (Fin n → Bool) → (Fin (d - ℓ) → Bool) → Bool → (Fin m → Bool) → Fin (2 ^ ℓ) → ℚ :=
    fun x yOut b u idx =>
      if yaoNextBitPred T i (recombineSeed D i (finToBits idx) yOut)
          (fun j => trevisanExt C.enc D x (recombineSeed D i (finToBits idx) yOut) j.1) b u =
        C.enc x idx
      then 1 else 0
  let avgScore : (Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool) → ℚ :=
    fun r => ∑ x : Fin n → Bool, X.p x *
      (((2 ^ ℓ : Nat) : ℚ)⁻¹ * ∑ idx : Fin (2 ^ ℓ), g x r.1 r.2.1 r.2.2 idx)
  have hprob_eq_avg :
      probEvent
        (prodDist X (prodDist (unifDist (Fin d → Bool))
          (prodDist (unifDist Bool) (unifDist (Fin m → Bool)))))
        (fun xybu =>
          decide (yaoNextBitPred T i xybu.2.1 (fun j => trevisanExt C.enc D xybu.1 xybu.2.1 j.1)
            xybu.2.2.1 xybu.2.2.2 = trevisanExt C.enc D xybu.1 xybu.2.1 i)) =
      (Fintype.card ((Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool)) : ℚ)⁻¹ *
        ∑ r : (Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool), avgScore r := by
    have hcard_d : (Fintype.card (Fin d → Bool) : ℚ) =
        ((2 ^ ℓ : Nat) : ℚ) * (Fintype.card (Fin (d - ℓ) → Bool) : ℚ) := by
      have hbij : Fintype.card (Fin d → Bool) =
          Fintype.card ((Fin ℓ → Bool) × (Fin (d - ℓ) → Bool)) :=
        Fintype.card_congr (seedSplitEquiv D i)
      rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    have hinner_y : ∀ x b u,
        ∑ y : Fin d → Bool,
          (if yaoNextBitPred T i y (fun j => trevisanExt C.enc D x y j.1) b u =
              trevisanExt C.enc D x y i then (1 : ℚ) else 0) =
        ∑ yOut : Fin (d - ℓ) → Bool, ∑ idx : Fin (2 ^ ℓ), g x yOut b u idx := by
      intro x b u
      let e : Fin (2 ^ ℓ) × (Fin (d - ℓ) → Bool) ≃ (Fin d → Bool) :=
        (Equiv.prodCongr (bitsEquivFin ℓ).symm (Equiv.refl _)).trans (seedSplitEquiv D i).symm
      have hsum_e :
          ∑ p : Fin (2 ^ ℓ) × (Fin (d - ℓ) → Bool), g x p.2 b u p.1 =
          ∑ y : Fin d → Bool,
            (if yaoNextBitPred T i y (fun j => trevisanExt C.enc D x y j.1) b u =
                trevisanExt C.enc D x y i then (1 : ℚ) else 0) := by
        refine Fintype.sum_equiv e _ _ (fun p => ?_)
        have he : e p = recombineSeed D i (finToBits p.1) p.2 := rfl
        rw [he]
        have htrev : trevisanExt C.enc D x (recombineSeed D i (finToBits p.1) p.2) i = C.enc x p.1 := by
          unfold trevisanExt
          rw [restrictSeed_recombineSeed, bitsToFin_finToBits]
        rw [htrev]
      rw [← hsum_e, Fintype.sum_prod_type, Finset.sum_comm]
    unfold probEvent prodDist
    simp only [unifDist_apply, decide_eq_true_eq]
    rw [Fintype.sum_prod_type]
    have hstep1 :
        ∑ x : Fin n → Bool, ∑ ybu : (Fin d → Bool) × Bool × (Fin m → Bool),
          (if yaoNextBitPred T i ybu.1 (fun j => trevisanExt C.enc D x ybu.1 j.1) ybu.2.1 ybu.2.2 =
              trevisanExt C.enc D x ybu.1 i
            then X.p x * ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
              ((Fintype.card Bool : ℚ)⁻¹ * (Fintype.card (Fin m → Bool) : ℚ)⁻¹))
            else 0) =
        ∑ x : Fin n → Bool, X.p x *
          ((Fintype.card ((Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool)) : ℚ)⁻¹ *
            (((2 ^ ℓ : Nat) : ℚ)⁻¹ *
              ∑ r : (Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool),
                ∑ idx : Fin (2 ^ ℓ), g x r.1 r.2.1 r.2.2 idx)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hpull :
          ∑ y : Fin d → Bool, ∑ b : Bool, ∑ u : Fin m → Bool,
            (if yaoNextBitPred T i y (fun j => trevisanExt C.enc D x y j.1) b u =
                trevisanExt C.enc D x y i
              then X.p x * ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
                ((Fintype.card Bool : ℚ)⁻¹ * (Fintype.card (Fin m → Bool) : ℚ)⁻¹))
              else 0) =
          X.p x * ((Fintype.card (Fin d → Bool) : ℚ)⁻¹ *
            ((Fintype.card Bool : ℚ)⁻¹ * (Fintype.card (Fin m → Bool) : ℚ)⁻¹)) *
            ∑ b : Bool, ∑ u : Fin m → Bool, ∑ y : Fin d → Bool,
              (if yaoNextBitPred T i y (fun j => trevisanExt C.enc D x y j.1) b u =
                  trevisanExt C.enc D x y i then (1 : ℚ) else 0) := by
        rw [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [hpull]
      simp_rw [hinner_y]
      have hcomm :
          ∑ b : Bool, ∑ u : Fin m → Bool, ∑ yOut : Fin (d - ℓ) → Bool, ∑ idx : Fin (2 ^ ℓ),
            g x yOut b u idx =
          ∑ yOut : Fin (d - ℓ) → Bool, ∑ b : Bool, ∑ u : Fin m → Bool, ∑ idx : Fin (2 ^ ℓ),
            g x yOut b u idx := by
        conv_lhs =>
          arg 2; ext b
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hcomm, hcard_d]
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv]
      ring
    rw [hstep1]
    dsimp only [avgScore]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun idx _ => by ring
  rw [hprob_eq_avg] at hi
  -- By averaging over `r = (yOut, b, u)`, there exists a fixed `r*` with `avgScore r* > 1/2 + ε/m`.
  have hex_r : ∃ r : (Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool),
      1 / 2 + ε / (m : ℚ) < avgScore r := by
    by_contra hall
    push Not at hall
    have hle :
        (Fintype.card ((Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool)) : ℚ)⁻¹ *
          ∑ r : (Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool), avgScore r ≤
        1 / 2 + ε / (m : ℚ) := by
      have hpos : (0 : ℚ) < (Fintype.card ((Fin (d - ℓ) → Bool) × Bool × (Fin m → Bool)) : ℚ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc
        (Fintype.card _ : ℚ)⁻¹ * ∑ r, avgScore r
            ≤ (Fintype.card _ : ℚ)⁻¹ * ∑ _r, (1 / 2 + ε / (m : ℚ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hall r) (by positivity)
        _ = 1 / 2 + ε / (m : ℚ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [ne_of_gt hpos]
    linarith
  rcases hex_r with ⟨⟨yOut, b, u⟩, hr⟩
  -- Define `Bad` for this single fixed `(yOut, b, u)`
  let predX : (Fin n → Bool) → Fin (2 ^ ℓ) → Bool := fun x idx =>
    yaoNextBitPred T i (recombineSeed D i (finToBits idx) yOut)
      (fun j => trevisanExt C.enc D x (recombineSeed D i (finToBits idx) yOut) j.1) b u
  let agreeX : (Fin n → Bool) → ℚ := fun x =>
    ((2 ^ ℓ : Nat) : ℚ)⁻¹ * ∑ idx : Fin (2 ^ ℓ), g x yOut b u idx
  let Bad : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool =>
      (1 / 2 + ε / (2 * (m : ℚ))) * ((2 ^ ℓ : Nat) : ℚ) ≤
        (agreeCount (C.enc x) (predX x) : ℚ))
  have hpow_pos : (0 : ℚ) < ((2 ^ ℓ : Nat) : ℚ) := by positivity
  have hagree_eq : ∀ x : Fin n → Bool,
      ∑ idx : Fin (2 ^ ℓ), g x yOut b u idx = (agreeCount (C.enc x) (predX x) : ℚ) := by
    intro x
    unfold agreeCount g
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext idx
    simp [predX, eq_comm]
  have hagree_le_one : ∀ x, agreeX x ≤ 1 := by
    intro x
    dsimp only [agreeX]
    rw [hagree_eq]
    have hcard_le : agreeCount (C.enc x) (predX x) ≤ 2 ^ ℓ := by
      have h := Finset.card_le_univ (Finset.univ.filter (fun idx : Fin (2 ^ ℓ) =>
        C.enc x idx = predX x idx))
      simpa [agreeCount, Fintype.card_fin] using h
    have hq : (agreeCount (C.enc x) (predX x) : ℚ) ≤ ((2 ^ ℓ : Nat) : ℚ) := by
      exact_mod_cast hcard_le
    calc
      ((2 ^ ℓ : Nat) : ℚ)⁻¹ * (agreeCount (C.enc x) (predX x) : ℚ)
          ≤ ((2 ^ ℓ : Nat) : ℚ)⁻¹ * ((2 ^ ℓ : Nat) : ℚ) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpow_pos)
  -- Markov / averaging lower bound on `Pr_{x ← X}[x ∈ Bad]`
  have hmarkov :
      ∑ x : Fin n → Bool, X.p x * agreeX x ≤
        (1 / 2 + ε / (2 * (m : ℚ))) + (1 / 2) * ∑ x ∈ Bad, X.p x := by
    have hpt : ∀ x : Fin n → Bool,
        X.p x * agreeX x ≤
          X.p x * (1 / 2 + ε / (2 * (m : ℚ))) +
            (if x ∈ Bad then X.p x * (1 / 2) else 0) := by
      intro x
      by_cases hx : x ∈ Bad
      · simp only [hx, ↓reduceIte]
        have h1 := hagree_le_one x
        have h0 := X.nonneg x
        have hεm : 0 ≤ ε / (2 * (m : ℚ)) := by positivity
        nlinarith
      · simp only [hx, ↓reduceIte, add_zero]
        have hlt : ¬((1 / 2 + ε / (2 * (m : ℚ))) * ((2 ^ ℓ : Nat) : ℚ) ≤
            (agreeCount (C.enc x) (predX x) : ℚ)) :=
          fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        have hle : agreeX x ≤ 1 / 2 + ε / (2 * (m : ℚ)) := by
          dsimp only [agreeX]
          rw [hagree_eq]
          have hlt' : (agreeCount (C.enc x) (predX x) : ℚ) ≤
              (1 / 2 + ε / (2 * (m : ℚ))) * ((2 ^ ℓ : Nat) : ℚ) := le_of_not_ge hlt
          calc
            ((2 ^ ℓ : Nat) : ℚ)⁻¹ * (agreeCount (C.enc x) (predX x) : ℚ)
                ≤ ((2 ^ ℓ : Nat) : ℚ)⁻¹ * ((1 / 2 + ε / (2 * (m : ℚ))) * ((2 ^ ℓ : Nat) : ℚ)) :=
                  mul_le_mul_of_nonneg_left hlt' (by positivity)
            _ = 1 / 2 + ε / (2 * (m : ℚ)) := by field_simp [ne_of_gt hpow_pos]
        exact mul_le_mul_of_nonneg_left hle (X.nonneg x)
    calc
      ∑ x : Fin n → Bool, X.p x * agreeX x
          ≤ ∑ x : Fin n → Bool,
              (X.p x * (1 / 2 + ε / (2 * (m : ℚ))) + if x ∈ Bad then X.p x * (1 / 2) else 0) :=
            Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : Fin n → Bool, X.p x) * (1 / 2 + ε / (2 * (m : ℚ))) +
            (1 / 2) * ∑ x ∈ Bad, X.p x := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun x : Fin n → Bool => x ∈ Bad) = Bad := by
              ext x; simp
            rw [hfilt, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = (1 / 2 + ε / (2 * (m : ℚ))) + (1 / 2) * ∑ x ∈ Bad, X.p x := by
            rw [X.sum_one, one_mul]
  have hbad_prob_gt : ε / (m : ℚ) < ∑ x ∈ Bad, X.p x := by
    have hhr : 1 / 2 + ε / (m : ℚ) < ∑ x : Fin n → Bool, X.p x * agreeX x := hr
    have hhalf : ε / (m : ℚ) = 2 * (ε / (2 * (m : ℚ))) := by
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp [hm_ne]
    linarith
  have hbad_prob_le : ∑ x ∈ Bad, X.p x ≤ (Bad.card : ℚ) / ((2 ^ k : Nat) : ℚ) := by
    calc
      ∑ x ∈ Bad, X.p x ≤ ∑ _x ∈ Bad, (1 : ℚ) / (2 : ℚ) ^ k :=
            Finset.sum_le_sum fun x _ => hmin x
      _ = (Bad.card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Bad.card : ℚ) / ((2 ^ k : Nat) : ℚ) := by push_cast; ring
  have hrecon : Bad.card ≤ 2 ^ (weakDesignOverlapSum D.sets i) * M :=
    trevisan_reconstruction_lemma C D T i yOut b u
  have hrecon_q : (Bad.card : ℚ) ≤ ((2 ^ (weakDesignOverlapSum D.sets i) * M : Nat) : ℚ) := by
    exact_mod_cast hrecon
  have h2k_pos : (0 : ℚ) < ((2 ^ k : Nat) : ℚ) := by positivity
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hstrict : ε / (m : ℚ) < ((2 ^ (weakDesignOverlapSum D.sets i) * M : Nat) : ℚ) /
      ((2 ^ k : Nat) : ℚ) := by
    have hdiv : (Bad.card : ℚ) / ((2 ^ k : Nat) : ℚ) ≤
        ((2 ^ (weakDesignOverlapSum D.sets i) * M : Nat) : ℚ) / ((2 ^ k : Nat) : ℚ) :=
      div_le_div_of_nonneg_right hrecon_q (le_of_lt h2k_pos)
    linarith
  have hmul_strict : ε * ((2 ^ k : Nat) : ℚ) <
      ((2 ^ (weakDesignOverlapSum D.sets i) * M : Nat) : ℚ) * (m : ℚ) := by
    rwa [div_lt_div_iff₀ hm_pos h2k_pos] at hstrict
  linarith [hk i]

end AdviceCompression

end PNP.Trev01ReconstructionLemmaCore
