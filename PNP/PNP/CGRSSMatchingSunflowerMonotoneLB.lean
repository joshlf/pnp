/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PerfectMatchingPrincipleCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.RobustSunflowerEncodingLemma
import PNP.RW92MatchingKWGameCore
import PNP.MonotoneNCHierarchyCore
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.Borodin77SavitchMatrixSquareCore
import PNP.Nisan91ParityHardnessPRGCore
import PNP.AKLLR79USTCONInRLAndUTSTheorem
import PNP.NaturalProofsBarrier
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # CGRSS ('26) Matching Sunflower Lemma & Exponential Monotone Lower Bounds
Formalizes Cavalar, Göös, Riazanov, Sofronova, and Sokolov (*STOC '26*, `doi:10.1145/3798129.3800824`,
`arXiv:2507.16105`) on top of `PNP.{RobustSunflowerEncodingLemma,MonotoneKWAndRazborovBarrier,
RW92MatchingKWGameCore,Borodin77SpaceDepthEquivTheorem,Nisan91ParityHardnessPRGCore,
AKLLR79USTCONInRLAndUTSTheorem,NaturalProofsBarrier}`:
- **§1–2 `𝒟₀` & Guard:** `IsOddColoring`, `oddCutBipAssign_no_pm`, `(n-|M|)!`, `2^(2n-|M|-1)`, `K_{3,3}`, `K_{4,4}`.
- **§3–4 Sunflower & `Match` LB:** `exists_blocky_matching_subfamily`, `matching_sunflower_lemma`, `2^t ≤ C.size`.
- **§5–6 `Odd` & Grigni–Sipser:** `USTCON∈L→Odd∈L`, `Odd∈L/poly`, `Odd∈NC²⊆DSPACE(log²n)`, `Odd` LB, `f_k∈AC⁰` vs QP.
- **§7 Barriers:** `approximator_cannot_close_under_negation` & `razborov_rudich_natural_proofs_barrier`. -/

set_option autoImplicit false

namespace PNP.CGRSSMatchingSunflowerMonotoneLB
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation PNP.MonotoneKWAndRazborovBarrier PNP.ALWZSpreadDistributionCore
open PNP.RossmanThresholdGraphPatternCore PNP.RobustSunflowerEncodingLemma PNP.RW92MatchingKWGameCore
open PNP.MonotoneNCHierarchyCore PNP.Borodin77DepthSpaceCore PNP.Borodin77SpaceDepthEquivTheorem
open PNP.Borodin77SavitchMatrixSquareCore PNP.Nisan91ParityHardnessPRGCore PNP.AKLLR79GraphRandomWalkCore
open PNP.AKLLR79CoverTimeAndUTSCore PNP.AKLLR79USTCONInRLAndUTSTheorem PNP.NaturalProofsBarrier
open Finset (mem_filter mem_image mem_univ mem_sdiff card_le_card mem_union mem_union_left mem_union_right mem_biUnion
  card_image_of_injOn notMem_empty card_sdiff_of_subset sum_congr sum_le_sum subset_univ mem_product disjoint_left
  card_union_of_disjoint filter_subset card_biUnion_le card_union_le mem_powersetCard mem_coe card_image_of_injective
  card_univ mem_singleton_self sdiff_union_of_subset union_subset card_pos nodup_toList mul_sum sum_mul card_image_le
  sum_const filter_empty filter_insert filter_singleton card_singleton card_empty card_eq_zero filter_eq_empty_iff
  card_insert_of_notMem card_filter sum_comm mem_insert mem_Icc univ empty_subset subset_empty inter_subset_left
  inter_subset_right sdiff_subset card_product card_range card_fin card_powersetCard union_sdiff_of_subset
  union_sdiff_cancel_left not_nonempty_iff_eq_empty nonempty_iff_ne_empty card_sdiff_add_card_inter inter_comm mem_erase
  eq_of_subset_of_card_le sum_range_succ sum_biUnion disjoint_filter disjoint_right range_one card_le_card_of_injOn
  image_nonempty)
open List (finRange length_map length_finRange mem_map length_cons getElem_mem map_cons mem_cons_of_mem mem_cons_self
  mem_cons any_eq_true sum_cons foldr_cons length_append length_nil mem_append getElem_map length_drop all_cons map_map
  all_eq_true getD_eq_getElem?_getD getElem?_eq_getElem getElem_finRange nodup_cons length_take_of_le length_singleton
  map_congr_left getElem_append_left getElem_append_right getElem_cons_zero getD_cons_zero not_mem_nil length_take
  mem_of_mem_take mem_of_mem_drop flatten_cons take_append_drop any_map all_map mem_iff_getElem getElem_singleton
  take_length mem_finRange cons_append map_append map_singleton reverseRecOn mem_append_left mem_append_right
  length_eq_zero_iff drop_length drop_zero countP_map drop_eq_getElem_cons countP_eq_length_filter)
/-! ## Section 1: Odd-Cut Distribution `𝒟₀`, Odd-Coloring Guard, & Exact Matching Counts -/
/-- Left-side vertex `u : Fin n` embedded into `Fin (n * 2)`. -/
def leftVtx (n : Nat) (u : Fin n) : Fin (n * 2) := ⟨u.val, by omega⟩
/-- Right-side vertex `v : Fin n` embedded into `Fin (n * 2)`. -/
def rightVtx (n : Nat) (v : Fin n) : Fin (n * 2) := ⟨n + v.val, by omega⟩
/-- Left and right vertex injections are disjoint. -/
theorem leftVtx_ne_rightVtx {n : Nat} (u v : Fin n) : leftVtx n u ≠ rightVtx n v := fun h => by
  have hv := congrArg Fin.val h; dsimp only [leftVtx, rightVtx] at hv; omega
/-- Injectivity of `leftVtx n`. -/
theorem leftVtx_injective (n : Nat) : Function.Injective (leftVtx n) := fun _ _ h =>
  Fin.ext (by simpa [leftVtx] using congrArg Fin.val h)
/-- Injectivity of `rightVtx n`. -/
theorem rightVtx_injective (n : Nat) : Function.Injective (rightVtx n) := fun _ _ h => by
  have hv := congrArg Fin.val h; dsimp only [rightVtx] at hv; exact Fin.ext (by omega)
/-- Number of `true`-colored vertices in `c : Fin (n * 2) → Bool`. -/
def onesCount {n : Nat} (c : Fin (n * 2) → Bool) : Nat := (univ.filter fun x : Fin (n * 2) => c x = true).card
/-- Number of `true`-colored left vertices in `c : Fin (n * 2) → Bool`. -/
def leftOnesCount {n : Nat} (c : Fin (n * 2) → Bool) : Nat := (univ.filter fun u : Fin n => c (leftVtx n u) = true).card
/-- Number of `true`-colored right vertices in `c : Fin (n * 2) → Bool`. -/
def rightOnesCount {n : Nat} (c : Fin (n * 2) → Bool) : Nat :=
  (univ.filter fun v : Fin n => c (rightVtx n v) = true).card
/-- Decomposition `onesCount c = leftOnesCount c + rightOnesCount c`. -/
theorem onesCount_eq_left_add_right {n : Nat} (c : Fin (n * 2) → Bool) :
    onesCount c = leftOnesCount c + rightOnesCount c := by
  let L := univ.filter fun u : Fin n => c (leftVtx n u) = true
  let R := univ.filter fun v : Fin n => c (rightVtx n v) = true
  have hdisj : Disjoint (L.image (leftVtx n)) (R.image (rightVtx n)) := disjoint_left.mpr fun _ hL hR => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hL; obtain ⟨v, _, hv⟩ := mem_image.mp hR; exact leftVtx_ne_rightVtx u v hv.symm
  have hunion : univ.filter (fun x : Fin (n * 2) => c x = true) = L.image (leftVtx n) ∪ R.image (rightVtx n) := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, L, R]
    refine ⟨fun hx => ?_, by rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) <;> assumption⟩; by_cases hlt : x.val < n
    · exact Or.inl ⟨⟨x.val, hlt⟩, by simpa [leftVtx] using hx, Fin.ext rfl⟩
    · have heq : rightVtx n ⟨x.val - n, by omega⟩ = x := Fin.ext (by dsimp [rightVtx]; omega)
      exact Or.inr ⟨⟨x.val - n, by omega⟩, by rwa [heq], heq⟩
  unfold onesCount leftOnesCount rightOnesCount
  rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ (leftVtx_injective n),
    card_image_of_injective _ (rightVtx_injective n)]
/-- **Mandatory Odd-Coloring Guard (`IsOddColoring`):** vertex `2`-coloring `c : Fin (n * 2) → Bool`
has an odd number of `true`-colored vertices (`|c⁻¹(1)|` odd), defining the support of `𝒟₀`. -/
def IsOddColoring {n : Nat} (c : Fin (n * 2) → Bool) : Prop := onesCount c % 2 = 1
/-- Decidability of `IsOddColoring`. -/
instance instDecidableIsOddColoring {n : Nat} (c : Fin (n * 2) → Bool) : Decidable (IsOddColoring c) :=
  inferInstanceAs (Decidable (onesCount c % 2 = 1))
/-- Finite support `𝒟₀` of all odd `2`-colorings on `Fin (n * 2)`. -/
def allOddColorings (n : Nat) : Finset (Fin (n * 2) → Bool) := univ.filter IsOddColoring
/-- Bipartite graph `oddCutBipAssign n c` on `K_{n,n}` keeping all monochromatic edges
`c (leftVtx n u) = c (rightVtx n v)`. -/
def oddCutBipAssign (n : Nat) (c : Fin (n * 2) → Bool) : Assignment (n * n) :=
  fun e => decide (c (leftVtx n (bipLeft e)) = c (rightVtx n (bipRight e)))
/-- Value of `oddCutBipAssign n c` on edge `(u, v)`. -/
@[simp] theorem oddCutBipAssign_bipIdx (n : Nat) (c : Fin (n * 2) → Bool) (u v : Fin n) :
    oddCutBipAssign n c (bipIdx n u v) = decide (c (leftVtx n u) = c (rightVtx n v)) := by simp [oddCutBipAssign]
/-- A monochromatic cut graph `oddCutBipAssign n c` has a bipartite perfect matching if and
only if its left and right `true`-color counts match (`leftOnesCount c = rightOnesCount c`). -/
theorem bipPMFn_oddCutBipAssign_iff {n : Nat} (c : Fin (n * 2) → Bool) :
    bipPMFn n (oddCutBipAssign n c) = true ↔ leftOnesCount c = rightOnesCount c := by
  rw [bipPMFn_eq_true_iff]; let L1 := univ.filter fun u : Fin n => c (leftVtx n u) = true
  let R1 := univ.filter fun v : Fin n => c (rightVtx n v) = true; constructor
  · rintro ⟨σ, hσ⟩
    have hmem : ∀ u, u ∈ L1 ↔ σ u ∈ R1 := fun u => by
      have h := hσ u; simp only [oddCutBipAssign_bipIdx, decide_eq_true_eq] at h; simp [L1, R1, h]
    have himg : L1.image σ = R1 := by
      ext v; exact ⟨fun h => by obtain ⟨u, hu, rfl⟩ := mem_image.mp h; exact (hmem u).mp hu,
        fun hv => mem_image.mpr ⟨σ.symm v, (hmem _).mpr (by simpa using hv), Equiv.apply_symm_apply σ v⟩⟩
    exact (card_image_of_injective L1 σ.injective).symm.trans (congrArg Finset.card himg)
  · intro hEq; let L0 := univ \ L1; let R0 := univ \ R1
    have hL0R0 : L0.card = R0.card := by
      simp only [L0, R0, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      change n - leftOnesCount c = n - rightOnesCount c; omega
    let mkE {A B : Finset (Fin n)} (h : A.card = B.card) : A ≃ B :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).trans
        ((Fin.castOrderIso h).toEquiv.trans (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm)
    let e1 := mkE hEq; let e0 := mkE hL0R0
    let f : Fin n → Fin n := fun u => if hu : u ∈ L1 then (e1 ⟨u, hu⟩).1 else (e0 ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩).1
    have hmemR : ∀ u (hu : u ∈ L1), f u ∈ R1 := fun u hu => by simp only [f, hu, ↓reduceDIte]; exact (e1 ⟨u, hu⟩).2
    have hmemR0 : ∀ u (hu : u ∉ L1), f u ∈ R0 := fun u hu => by
      simp only [f, hu, ↓reduceDIte]; exact (e0 ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩).2
    have hf_inj : Function.Injective f := fun u₁ u₂ heq => by
      by_cases h1 : u₁ ∈ L1 <;> by_cases h2 : u₂ ∈ L1
      · simp only [f, h1, h2, ↓reduceDIte] at heq; exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
      · exact absurd (heq ▸ hmemR u₁ h1) (mem_sdiff.mp (hmemR0 u₂ h2)).2
      · exact absurd (heq.symm ▸ hmemR u₂ h2) (mem_sdiff.mp (hmemR0 u₁ h1)).2
      · simp only [f, h1, h2, ↓reduceDIte] at heq; exact congrArg Subtype.val (e0.injective (Subtype.ext heq))
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun u => ?_⟩
    simp only [oddCutBipAssign_bipIdx, decide_eq_true_eq, Equiv.ofBijective_apply]; by_cases hu : u ∈ L1
    · rw [(mem_filter.mp hu).2, (mem_filter.mp (hmemR u hu)).2]
    · rw [Bool.eq_false_iff.mpr fun h => hu (mem_filter.mpr ⟨mem_univ u, h⟩),
        Bool.eq_false_iff.mpr fun h => (mem_sdiff.mp (hmemR0 u hu)).2 (mem_filter.mpr ⟨mem_univ _, h⟩)]
/-- **Soundness of `𝒟₀` (`oddCutBipAssign_no_pm`):** Every odd vertex coloring `c : Fin (n * 2) → Bool` induces a cut
graph `oddCutBipAssign n c` with zero bipartite perfect matchings (`bipPMFn n (oddCutBipAssign n c) = false`). -/
theorem oddCutBipAssign_no_pm {n : Nat} {c : Fin (n * 2) → Bool} (hodd : IsOddColoring c) :
    bipPMFn n (oddCutBipAssign n c) = false := by
  by_contra hne; have ht : bipPMFn n (oddCutBipAssign n c) = true := by simpa using hne
  have hEq := (bipPMFn_oddCutBipAssign_iff c).mp ht; have hsum := onesCount_eq_left_add_right c
  unfold IsOddColoring at hodd; omega
/-- A subset of bipartite edges `M : Finset (Fin n × Fin n)` is a partial matching if left
and right projections are injective on `M`. -/
def IsMatching {n : Nat} (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)
/-- Decidability of `IsMatching`. -/
instance instDecidableIsMatching {n : Nat} (M : Finset (Fin n × Fin n)) : Decidable (IsMatching M) := decidable_of_iff
    ((∀ e₁ : {e // e ∈ M}, ∀ e₂ : {e // e ∈ M}, e₁.1.1 = e₂.1.1 → e₁.1 = e₂.1) ∧
     (∀ e₁ : {e // e ∈ M}, ∀ e₂ : {e // e ∈ M}, e₁.1.2 = e₂.1.2 → e₁.1 = e₂.1))
    ⟨fun ⟨h1, h2⟩ => ⟨fun e1 h1m e2 h2m h => h1 ⟨e1, h1m⟩ ⟨e2, h2m⟩ h, fun e1 h1m e2 h2m h => h2 ⟨e1, h1m⟩ ⟨e2, h2m⟩ h⟩,
     fun ⟨h1, h2⟩ => ⟨fun e1 e2 h => h1 e1.1 e1.2 e2.1 e2.2 h, fun e1 e2 h => h2 e1.1 e1.2 e2.1 e2.2 h⟩⟩
/-- Subsets of matchings are matchings. -/
theorem isMatching_subset {n : Nat} {M₁ M₂ : Finset (Fin n × Fin n)}
    (hsub : M₁ ⊆ M₂) (hM : IsMatching M₂) : IsMatching M₁ :=
  ⟨fun e₁ h1 e₂ h2 => hM.1 e₁ (hsub h1) e₂ (hsub h2), fun e₁ h1 e₂ h2 => hM.2 e₁ (hsub h1) e₂ (hsub h2)⟩
/-- Left vertex endpoints of a partial matching `M` inside `Fin (n * 2)`. -/
def matchLeftVerts {n : Nat} (M : Finset (Fin n × Fin n)) : Finset (Fin (n * 2)) := M.image (fun e => leftVtx n e.1)
/-- Right vertex endpoints of a partial matching `M` inside `Fin (n * 2)`. -/
def matchRightVerts {n : Nat} (M : Finset (Fin n × Fin n)) : Finset (Fin (n * 2)) := M.image (fun e => rightVtx n e.2)
/-- All vertex endpoints of a partial matching `M` inside `Fin (n * 2)`. -/
def matchVertices {n : Nat} (M : Finset (Fin n × Fin n)) : Finset (Fin (n * 2)) := matchLeftVerts M ∪ matchRightVerts M
/-- `matchLeftVerts M` and `matchRightVerts M` are disjoint. -/
theorem matchLeftVerts_disjoint_right {n : Nat} (M : Finset (Fin n × Fin n)) :
    Disjoint (matchLeftVerts M) (matchRightVerts M) := disjoint_left.mpr fun _ hxL hxR => by
  obtain ⟨e₁, _, rfl⟩ := mem_image.mp hxL; obtain ⟨e₂, _, he₂⟩ := mem_image.mp hxR
  exact leftVtx_ne_rightVtx e₁.1 e₂.2 he₂.symm
/-- Cardinality of `matchLeftVerts M` equals `M.card` for a matching. -/
theorem card_matchLeftVerts {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    (matchLeftVerts M).card = M.card :=
  card_image_of_injOn fun e₁ h1 e₂ h2 h => hM.1 e₁ h1 e₂ h2 (leftVtx_injective n h)
/-- Cardinality of `matchRightVerts M` equals `M.card` for a matching. -/
theorem card_matchRightVerts {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    (matchRightVerts M).card = M.card :=
  card_image_of_injOn fun e₁ h1 e₂ h2 h => hM.2 e₁ h1 e₂ h2 (rightVtx_injective n h)
/-- Cardinality of `matchVertices M` equals `2 * M.card` for a matching. -/
theorem card_matchVertices {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    (matchVertices M).card = 2 * M.card := by
  unfold matchVertices
  rw [card_union_of_disjoint (matchLeftVerts_disjoint_right M), card_matchLeftVerts hM, card_matchRightVerts hM]; ring
/-- Test whether all edges of `M` appear in bipartite graph `z : Assignment (n * n)`. -/
def matchInGraph {n : Nat} (M : Finset (Fin n × Fin n)) (z : Assignment (n * n)) : Bool :=
  decide (∀ e ∈ M, z (bipIdx n e.1 e.2) = true)
/-- Monotone DNF evaluation of an approximator family `A` of partial matchings. -/
def approxMatch {n : Nat} (A : Finset (Finset (Fin n × Fin n))) (z : Assignment (n * n)) : Bool :=
  decide (∃ M ∈ A, matchInGraph M z = true)
/-- Unfolding `matchInGraph` on `oddCutBipAssign n c`. -/
theorem matchInGraph_oddCutBipAssign_iff {n : Nat} (M : Finset (Fin n × Fin n)) (c : Fin (n * 2) → Bool) :
    matchInGraph M (oddCutBipAssign n c) = true ↔ ∀ e ∈ M, c (leftVtx n e.1) = c (rightVtx n e.2) := by
  simp [matchInGraph]
/-- Unfolding `matchInGraph` on `permAssign n σ`. -/
theorem matchInGraph_permAssign_iff {n : Nat} (M : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    matchInGraph M (permAssign n σ) = true ↔ ∀ e ∈ M, σ e.1 = e.2 := by simp [matchInGraph]
/-- Exact permutation count: for any matching `M`, `(n - M.card)!` permutations `σ` contain `M`. -/
theorem card_perm_containing_matching {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    (univ.filter fun σ : Equiv.Perm (Fin n) =>
      matchInGraph M (permAssign n σ) = true).card = (n - M.card).factorial := by
  classical
  let L := M.image Prod.fst; let R := M.image Prod.snd; let Lc := univ \ L; let Rc := univ \ R
  have hLcard : L.card = M.card := card_image_of_injOn hM.1; have hRcard : R.card = M.card := card_image_of_injOn hM.2
  have hLc : Lc.card = n - M.card := by rw [card_sdiff_of_subset (subset_univ _), card_fin, hLcard]
  have hRc : Rc.card = n - M.card := by rw [card_sdiff_of_subset (subset_univ _), card_fin, hRcard]
  have hMatchFn : ∀ u ∈ L, ∃! v, (u, v) ∈ M := fun _ hu => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hu; exact ⟨e.2, he, fun _ hv => congrArg Prod.snd (hM.1 (_, _) hv e he rfl)⟩
  have hRMatchFn : ∀ v ∈ R, ∃! u, (u, v) ∈ M := fun _ hv => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv; exact ⟨e.1, he, fun _ hu => congrArg Prod.fst (hM.2 (_, _) hu e he rfl)⟩
  let fM u hu := Classical.choose (hMatchFn u hu); let gM v hv := Classical.choose (hRMatchFn v hv)
  have hfM_mem u hu : (u, fM u hu) ∈ M := (Classical.choose_spec (hMatchFn u hu)).1
  have hgM_mem v hv : (gM v hv, v) ∈ M := (Classical.choose_spec (hRMatchFn v hv)).1
  have hfM_eq : ∀ {u v} (huv : (u, v) ∈ M), fM u (mem_image.mpr ⟨(u, v), huv, rfl⟩) = v := fun huv =>
    ((Classical.choose_spec (hMatchFn _ (mem_image.mpr ⟨_, huv, rfl⟩))).2 _ huv).symm
  let Fset := univ.filter fun σ : Equiv.Perm (Fin n) => matchInGraph M (permAssign n σ) = true
  have hEquiv : {σ : Equiv.Perm (Fin n) // σ ∈ Fset} ≃ (Lc ≃ Rc) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hσM : ∀ e ∈ M, σ e.1 = e.2 := (matchInGraph_permAssign_iff M σ).mp (mem_filter.mp hσ).2
        { toFun := fun ⟨u, hu⟩ => ⟨σ u, mem_sdiff.mpr ⟨mem_univ _, fun hR => (mem_sdiff.mp hu).2
            (mem_image.mpr ⟨(gM (σ u) hR, σ u), hgM_mem _ hR, σ.injective (hσM _ (hgM_mem _ hR))⟩)⟩⟩
          invFun := fun ⟨v, hv⟩ => ⟨σ.symm v, mem_sdiff.mpr ⟨mem_univ _, fun hL => by
            have hv' := hσM _ (hfM_mem (σ.symm v) hL); rw [Equiv.apply_symm_apply] at hv'
            exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨_,
              (Prod.ext rfl hv'.symm : (σ.symm v, fM (σ.symm v) hL) = (σ.symm v, v)) ▸ hfM_mem _ hL, rfl⟩)⟩⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (σ.symm_apply_apply u)
          right_inv := fun ⟨v, _⟩ => Subtype.ext (σ.apply_symm_apply v) }
      invFun := fun ψ =>
        let fn u := if hu : u ∈ L then fM u hu else (ψ ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩).1
        let invFn v := if hv : v ∈ R then gM v hv else (ψ.symm ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩).1
        have hleft : Function.LeftInverse invFn fn := fun u => by
          dsimp only [fn, invFn]; by_cases hu : u ∈ L
          · have hR : fM u hu ∈ R := mem_image.mpr ⟨(u, fM u hu), hfM_mem u hu, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hR)]
            exact congrArg Prod.fst (hM.2 _ (hgM_mem _ hR) _ (hfM_mem u hu) rfl)
          · have hm : u ∈ Lc := mem_sdiff.mpr ⟨mem_univ u, hu⟩
            have hnotR : (ψ ⟨u, hm⟩).1 ∉ R := (mem_sdiff.mp (ψ ⟨u, hm⟩).2).2
            rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hnotR)]
            exact congrArg Subtype.val (ψ.symm_apply_apply ⟨u, hm⟩)
        have hright : Function.RightInverse invFn fn := fun v => by
          dsimp only [fn, invFn]; by_cases hv : v ∈ R
          · have hL : gM v hv ∈ L := mem_image.mpr ⟨(gM v hv, v), hgM_mem v hv, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hL)]
            exact congrArg Prod.snd (hM.1 _ (hfM_mem _ hL) _ (hgM_mem v hv) rfl)
          · have hm : v ∈ Rc := mem_sdiff.mpr ⟨mem_univ v, hv⟩
            have hnotL : (ψ.symm ⟨v, hm⟩).1 ∉ L := (mem_sdiff.mp (ψ.symm ⟨v, hm⟩).2).2
            rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hnotL)]
            exact congrArg Subtype.val (ψ.apply_symm_apply ⟨v, hm⟩)
        let σ : Equiv.Perm (Fin n) := ⟨fn, invFn, hleft, hright⟩
        ⟨σ, mem_filter.mpr ⟨mem_univ _, (matchInGraph_permAssign_iff M σ).mpr fun e he => by
          dsimp only [σ, Equiv.coe_fn_mk, fn]
          rw [dite_eq_left_of_eq_true (eq_true (mem_image.mpr ⟨e, he, rfl⟩ : e.1 ∈ L))]; exact hfM_eq he⟩⟩
      left_inv := fun ⟨σ, hσ⟩ => Subtype.ext (Equiv.ext fun u => by
        dsimp only [Equiv.coe_fn_mk]; split_ifs with hu
        · exact ((matchInGraph_permAssign_iff M σ).mp (mem_filter.mp hσ).2 _ (hfM_mem u hu)).symm
        · rfl)
      right_inv := fun ψ => Equiv.ext fun ⟨u, hu⟩ => by
        dsimp only [Equiv.coe_fn_mk]; split_ifs; exact absurd ‹u ∈ L› (mem_sdiff.mp hu).2; rfl }
  let eL : Lc ≃ Fin (n - M.card) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hLc])
  let eR : Rc ≃ Fin (n - M.card) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRc])
  exact ((Fintype.card_coe Fset).symm.trans (Fintype.card_congr hEquiv)).trans ((Fintype.card_congr
    (⟨fun ψ => eL.symm.trans (ψ.trans eR), fun π => eL.trans (π.trans eR.symm),
      fun ψ => Equiv.ext fun x => by dsimp; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply],
      fun π => Equiv.ext fun x => by dsimp; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩ :
      (Lc ≃ Rc) ≃ Equiv.Perm (Fin (n - M.card)))).trans
    (by rw [Fintype.card_perm, Fintype.card_fin]))
/-- Arithmetic factorial ratio bound: `(n - s)! * (n - s + 1)^s ≤ n!` for `s ≤ n`. -/
theorem factorial_mul_pow_le_factorial {n s : Nat} (hsn : s ≤ n) :
    (n - s).factorial * (n - s + 1) ^ s ≤ n.factorial := by
  induction s with | zero => simp | succ s ih =>
    have ih' := ih (by omega); have hsub : n - s = (n - (s + 1)) + 1 := by omega
    have hmul1 : (n - (s + 1)).factorial * (n - s) = (n - s).factorial := by rw [hsub, Nat.factorial_succ, mul_comm]
    have hpow_le : (n - (s + 1) + 1) ^ (s + 1) ≤ (n - s) * (n - s + 1) ^ s := by
      rw [pow_succ', ← hsub]; exact Nat.mul_le_mul_left (n - s) (Nat.pow_le_pow_left (by omega) s)
    exact ((Nat.mul_le_mul_left _ hpow_le).trans_eq (by rw [← mul_assoc, hmul1])).trans ih'
/-- Exact uniform coloring count for a matching `M`:
exactly `2 ^ (2 * n - M.card)` colorings `c : Fin (n * 2) → Bool` make `M` monochromatic. -/
theorem card_colorings_containing_matching {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    (univ.filter fun c : Fin (n * 2) → Bool =>
      matchInGraph M (oddCutBipAssign n c) = true).card = 2 ^ (2 * n - M.card) := by
  classical
  let R := matchRightVerts M; let S := (univ : Finset (Fin (n * 2))) \ R; have hScard : S.card = 2 * n - M.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_fin, card_matchRightVerts hM]; omega
  have hMatchR : ∀ x ∈ R, ∃! u : Fin n, ∃ v : Fin n, rightVtx n v = x ∧ (u, v) ∈ M := fun x hx => by
    obtain ⟨e, heM, rfl⟩ := mem_image.mp hx; exact ⟨e.1, ⟨e.2, rfl, heM⟩,
      fun u ⟨v, hv, huv⟩ => congrArg Prod.fst (hM.2 (u, v) huv e heM (rightVtx_injective n hv))⟩
  let partner x (hx : x ∈ R) := leftVtx n (Classical.choose (hMatchR x hx))
  have hpartner_mem : ∀ x hx, partner x hx ∈ S := fun x hx => mem_sdiff.mpr ⟨mem_univ _,
    fun hR => by obtain ⟨e, _, heq⟩ := mem_image.mp hR; exact leftVtx_ne_rightVtx _ _ heq.symm⟩
  have hpartner_spec : ∀ {u v} (huv : (u, v) ∈ M) (hx : rightVtx n v ∈ R),
      partner (rightVtx n v) hx = leftVtx n u := fun huv hx => by
    dsimp only [partner]; congr 1; exact ((Classical.choose_spec (hMatchR _ hx)).2 _ ⟨_, rfl, huv⟩).symm
  let Fset := univ.filter fun c : Fin (n * 2) → Bool => matchInGraph M (oddCutBipAssign n c) = true
  have hEquiv : {c : Fin (n * 2) → Bool // c ∈ Fset} ≃ (S → Bool) :=
    { toFun := fun ⟨c, _⟩ x => c x.1
      invFun := fun f =>
        let c x := if hx : x ∈ R then f ⟨partner x hx, hpartner_mem x hx⟩
          else f ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩
        ⟨c, mem_filter.mpr ⟨mem_univ _, (matchInGraph_oddCutBipAssign_iff M c).mpr fun e he => by
          have hxR : rightVtx n e.2 ∈ R := mem_image.mpr ⟨e, he, rfl⟩; have hnR : leftVtx n e.1 ∉ R := fun hR => by
            obtain ⟨e', _, heq⟩ := mem_image.mp hR; exact leftVtx_ne_rightVtx _ _ heq.symm
          simp only [c, hnR, ↓reduceDIte, hxR]; exact congrArg f (Subtype.ext (hpartner_spec he hxR).symm)⟩⟩
      left_inv := fun ⟨c, hc⟩ => Subtype.ext (funext fun x => by
        by_cases hx : x ∈ R <;> simp only [hx, ↓reduceDIte]
        obtain ⟨⟨v, rfl, huv⟩, _⟩ := Classical.choose_spec (hMatchR x hx)
        exact ((matchInGraph_oddCutBipAssign_iff M c).mp (mem_filter.mp hc).2 _ huv))
      right_inv := fun _ => funext fun ⟨_, hx⟩ => by simp only [(mem_sdiff.mp hx).2, ↓reduceDIte] }
  exact ((Fintype.card_coe Fset).symm.trans (Fintype.card_congr hEquiv)).trans
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hScard])
/-- Flipping vertex `v₀` flips the parity of `onesCount c`. -/
theorem onesCount_update_not {n : Nat} (c : Fin (n * 2) → Bool) (v₀ : Fin (n * 2)) :
    onesCount (Function.update c v₀ (!c v₀)) % 2 ≠ onesCount c % 2 := by
  let S0 := (univ.erase v₀).filter (fun x => c x = true); let c' := Function.update c v₀ (!c v₀)
  have hrest : (univ.erase v₀).filter (fun x => c' x = true) = S0 := by
    ext x; simp only [mem_filter, mem_erase, S0]
    exact ⟨fun ⟨⟨hne, hu⟩, hx⟩ => ⟨⟨hne, hu⟩, by dsimp only [c'] at hx; rwa [Function.update_of_ne hne] at hx⟩,
      fun ⟨⟨hne, hu⟩, hx⟩ => ⟨⟨hne, hu⟩, by dsimp only [c']; rwa [Function.update_of_ne hne]⟩⟩
  have hsplit : ∀ f : Fin (n * 2) → Bool, onesCount f = (if f v₀ = true then 1 else 0) +
      ((univ.erase v₀).filter (fun x => f x = true)).card := fun f => by
    unfold onesCount; let tail := (univ.erase v₀).filter (fun x => f x = true)
    have hpart : univ.filter (fun x => f x = true) = (if f v₀ = true then {v₀} else ∅) ∪ tail := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_union, tail, mem_erase]
      constructor
      · intro hx; by_cases hv : x = v₀
        · left; subst hv; simp only [hx, ↓reduceIte, Finset.mem_singleton_self]
        · right; exact ⟨⟨hv, trivial⟩, hx⟩
      · rintro (hx | ⟨_, hx⟩)
        · split_ifs at hx with hfv
          · rw [Finset.mem_singleton.mp hx]; exact hfv
          · exact False.elim (notMem_empty x hx)
        · exact hx
    have hdisj : Disjoint (if f v₀ = true then ({v₀} : Finset (Fin (n * 2))) else ∅) tail :=
      disjoint_left.mpr fun x hx1 hx2 => by
        split_ifs at hx1
        · exact (mem_erase.mp (mem_filter.mp hx2).1).1 (Finset.mem_singleton.mp hx1)
        · exact notMem_empty x hx1
    rw [hpart, card_union_of_disjoint hdisj]
    cases f v₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, card_empty, card_singleton] <;> rfl
  have h1 := hsplit c; have h2 := hsplit c'; change onesCount c = (if c v₀ = true then 1 else 0) + S0.card at h1
  rw [hrest] at h2; have hcv : c' v₀ = !c v₀ := Function.update_self v₀ (!c v₀) c
  change onesCount c' % 2 ≠ onesCount c % 2; rw [h1, h2, hcv]; cases c v₀ <;> simp only [Bool.not_false,
    Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega
private theorem isOddColoring_update_iff {n : Nat} (c : Fin (n * 2) → Bool) (v₀ : Fin (n * 2)) :
    IsOddColoring (Function.update c v₀ (!c v₀)) ↔ ¬ IsOddColoring c := by
  have hne := onesCount_update_not c v₀; have h1 := Nat.mod_two_eq_zero_or_one (onesCount c)
  have h2 := Nat.mod_two_eq_zero_or_one (onesCount (Function.update c v₀ (!c v₀))); unfold IsOddColoring; omega
/-- Every positive `n ≥ 1` has exactly `2 ^ (2 * n - 1)` odd colorings (`2 * |𝒟₀| = 2 ^ (2 * n)`). -/
theorem two_mul_card_allOddColorings {n : Nat} (hn : 1 ≤ n) : 2 * (allOddColorings n).card = 2 ^ (2 * n) := by
  let v₀ : Fin (n * 2) := ⟨0, by omega⟩; let flip (c : Fin (n * 2) → Bool) := Function.update c v₀ (!c v₀)
  have hinv : ∀ c, flip (flip c) = c := fun c => funext fun x => by by_cases hx : x = v₀ <;> simp [flip, hx]
  let E := univ.filter (fun c : Fin (n * 2) → Bool => ¬ IsOddColoring c)
  have himg : (allOddColorings n).image flip = E := by
    ext c; simp only [mem_image, allOddColorings, E, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨c', hc', h⟩ => h ▸ (isOddColoring_update_iff c' v₀).not.mpr (not_not.mpr hc'),
      fun hc => ⟨flip c, (isOddColoring_update_iff c v₀).mpr hc, hinv c⟩⟩
  have hEq : (allOddColorings n).card = E.card :=
    himg ▸ (card_image_of_injOn fun a _ b _ h => by rw [← hinv a, ← hinv b, h]).symm
  have hsum : (allOddColorings n).card + E.card = 2 ^ (2 * n) := (by
    unfold allOddColorings E
    rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring_nf); omega
/-- Exact count in `𝒟₀`: for any matching `M` with `M.card < n`,
exactly `2 * |{c ∈ 𝒟₀ | M ⊆ G(c)}| * 2 ^ M.card = 2 * |𝒟₀|`. -/
theorem card_oddColorings_containing_matching {n : Nat} {M : Finset (Fin n × Fin n)}
    (hM : IsMatching M) (hMn : M.card < n) :
    ((allOddColorings n).filter fun c => matchInGraph M (oddCutBipAssign n c) = true).card *
      2 ^ M.card = (allOddColorings n).card := by
  have hVlt : (matchVertices M).card < n * 2 := by rw [card_matchVertices hM]; omega
  obtain ⟨v₀, hv₀⟩ : (univ \ matchVertices M).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_fin]; omega
  have hv₀_not : v₀ ∉ matchVertices M := (mem_sdiff.mp hv₀).2
  let flip (c : Fin (n * 2) → Bool) := Function.update c v₀ (!c v₀)
  have hinv : ∀ c, flip (flip c) = c := fun c => funext fun x => by by_cases hx : x = v₀ <;> simp [flip, hx]
  have hpres : ∀ c, matchInGraph M (oddCutBipAssign n (flip c)) = matchInGraph M (oddCutBipAssign n c) := fun c =>
    Bool.eq_iff_iff.mpr (by
      simp only [matchInGraph_oddCutBipAssign_iff]
      refine ⟨fun h e he => ?_, fun h e he => ?_⟩ <;> ·
        have h1 : leftVtx n e.1 ≠ v₀ := fun hL => hv₀_not (hL ▸ mem_union_left _ (mem_image.mpr ⟨e, he, rfl⟩))
        have h2 : rightVtx n e.2 ≠ v₀ := fun hR => hv₀_not (hR ▸ mem_union_right _ (mem_image.mpr ⟨e, he, rfl⟩))
        simpa [flip, Function.update, h1, h2] using h e he)
  let A := (allOddColorings n).filter fun c => matchInGraph M (oddCutBipAssign n c) = true
  let B := univ.filter fun c : Fin (n * 2) → Bool => ¬ IsOddColoring c ∧ matchInGraph M (oddCutBipAssign n c) = true
  have himg : A.image flip = B := by
    ext c; simp only [mem_image, A, B, allOddColorings, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨c', ⟨hc'o, hc'm⟩, h⟩ => h ▸ ⟨(isOddColoring_update_iff c' v₀).not.mpr (not_not.mpr hc'o),
      by rwa [hpres]⟩,
      fun ⟨hce, hcm⟩ => ⟨flip c, ⟨(isOddColoring_update_iff c v₀).mpr hce, by rwa [hpres]⟩, hinv c⟩⟩
  have hAB : A.card = B.card := himg ▸ (card_image_of_injOn fun a _ b _ h => by rw [← hinv a, ← hinv b, h]).symm
  have hsplit : (univ.filter fun c : Fin (n * 2) → Bool => matchInGraph M (oddCutBipAssign n c) = true) = A ∪ B := by
    ext c; simp only [A, B, allOddColorings, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint A B := disjoint_left.mpr fun _ hcA hcB =>
    (mem_filter.mp hcB).2.1 (mem_filter.mp (mem_filter.mp hcA).1).2
  have hsum : A.card + B.card = 2 ^ (2 * n - M.card) :=
    by rw [← card_colorings_containing_matching hM, hsplit, card_union_of_disjoint hdisj]
  have h2odd := two_mul_card_allOddColorings (show 1 ≤ n by omega)
  have h2pow : 2 ^ (2 * n - M.card) * 2 ^ M.card = 2 ^ (2 * n) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h2A : 2 * A.card = 2 ^ (2 * n - M.card) := (by omega); exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two
    (((by ring : 2 * (A.card * 2 ^ M.card) = (2 * A.card) * 2 ^ M.card).trans
      (by rw [h2A]; exact h2pow)).trans h2odd.symm)
/-! ## Section 2: Mandatory Guard — Concrete `decide` Witnesses on `K_{3,3}` and `K_{4,4}` -/
/-- Decode bitmask `mask : Nat` into a `2`-coloring `Fin (n * 2) → Bool`. -/
def bitmaskColor (n mask : Nat) : Fin (n * 2) → Bool := fun i => mask.testBit i.val
/-- Computable `onesCount` on bitmask `mask` over `2 * n` vertices. -/
def bitmaskOnes (n mask : Nat) : Nat := ((finRange (n * 2)).filter fun i => bitmaskColor n mask i).length
/-- Computable `leftOnesCount` on bitmask `mask`. -/
def bitmaskLeftOnes (n mask : Nat) : Nat := ((finRange n).filter fun u => bitmaskColor n mask (leftVtx n u)).length
/-- Computable `rightOnesCount` on bitmask `mask`. -/
def bitmaskRightOnes (n mask : Nat) : Nat := ((finRange n).filter fun v => bitmaskColor n mask (rightVtx n v)).length
private theorem list_filter_finRange_eq {k : Nat} (p : Fin k → Bool) :
    ((finRange k).filter p).length = (univ.filter fun i : Fin k => p i = true).card := by
  have hperm : List.Perm ((finRange k).filter p) (univ.filter fun i : Fin k => p i = true).toList := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (nodup_toList _)]; intro i; simp [mem_finRange]
  rw [hperm.length_eq, Finset.length_toList]
private theorem bitmaskOnes_eq (n mask : Nat) : bitmaskOnes n mask = onesCount (bitmaskColor n mask) :=
  list_filter_finRange_eq _
private theorem bitmaskLeftOnes_eq (n mask : Nat) : bitmaskLeftOnes n mask = leftOnesCount (bitmaskColor n mask) :=
  list_filter_finRange_eq _
private theorem bitmaskRightOnes_eq (n mask : Nat) : bitmaskRightOnes n mask = rightOnesCount (bitmaskColor n mask) :=
  list_filter_finRange_eq _
private theorem bitmaskColor_inj (n : Nat) : Set.InjOn (bitmaskColor n) (Finset.range (2 ^ (n * 2)) : Set Nat) := by
  intro a ha b hb heq; have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
  apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < n * 2
  · exact congrFun heq ⟨k, hk⟩
  · have hpow := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' hpow)]
private def colorToMaskAux : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0 | k + 1, f => 2 * colorToMaskAux k (fun i => f i.succ) + (if f 0 then 1 else 0)
private theorem colorToMaskAux_lt (k : Nat) (f : Fin k → Bool) : colorToMaskAux k f < 2 ^ k := by
  induction k with | zero => simp only [colorToMaskAux, Nat.pow_zero, Nat.zero_lt_one] | succ k ih =>
      have := ih (fun i => f i.succ); dsimp only [colorToMaskAux]; rw [Nat.pow_succ, Nat.mul_two]; split_ifs <;> omega
private theorem testBit_colorToMaskAux (k : Nat) :
    ∀ (f : Fin k → Bool) (i : Fin k), (colorToMaskAux k f).testBit i.val = f i := by
  induction k with | zero => intro _ i; exact Fin.elim0 i | succ k ih =>
      intro f i; rcases i with ⟨_ | j, hj⟩
      · dsimp only [colorToMaskAux]; rw [Nat.testBit_zero]; cases h0 : f 0 <;> simp [h0, Nat.add_mod]
      · dsimp only [colorToMaskAux]
        have hih := ih (fun x => f x.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        have hsub : (if f 0 then 1 else 0) < 2 := by split_ifs <;> omega
        rw [Nat.testBit_add_one, Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hsub, Nat.add_zero]; exact hih
private theorem bitmaskColor_surj (n : Nat) (c : Fin (n * 2) → Bool) :
    ∃ m ∈ Finset.range (2 ^ (n * 2)), bitmaskColor n m = c :=
  ⟨colorToMaskAux (n * 2) c, Finset.mem_range.mpr (colorToMaskAux_lt _ c), funext fun i => testBit_colorToMaskAux _ c i⟩
private def countPredPow2Aux (p : Nat → Bool) (base : Nat) : Nat → Nat
  | 0 => if p base then 1 else 0 | d + 1 => countPredPow2Aux p base d + countPredPow2Aux p (base + 2 ^ d) d
private theorem countPredPow2Aux_eq (p : Nat → Bool) (d : Nat) :
    ∀ base : Nat, countPredPow2Aux p base d = ((Finset.range (2 ^ d)).filter fun j => p (base + j) = true).card := by
  induction d with
  | zero =>
      intro base; dsimp only [countPredPow2Aux]; rw [Nat.pow_zero, range_one]
      by_cases hp : p base = true <;> simp [hp, filter_singleton] | succ d ih =>
      intro base; dsimp only [countPredPow2Aux]; rw [ih base, ih (base + 2 ^ d)]
      let f1 := (Finset.range (2 ^ d)).filter fun j => p (base + j) = true
      let f2 := ((Finset.range (2 ^ d)).filter fun j => p (base + 2 ^ d + j) = true).image (fun x => 2 ^ d + x)
      have hdisj : Disjoint f1 f2 := disjoint_left.mpr fun _ hx1 hx2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx2; have := Finset.mem_range.mp (mem_filter.mp hx1).1; omega
      have hunion : (Finset.range (2 ^ (d + 1))).filter (fun j => p (base + j) = true) = f1 ∪ f2 := by
        have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        ext x; simp only [mem_filter, Finset.mem_range, mem_union, mem_image, f1, f2, h2d]
        refine ⟨fun ⟨hxlt, hpx⟩ => ?_, by rintro (⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;>
          [exact ⟨by omega, h2⟩; exact ⟨by omega, by rwa [show base + (2 ^ d + y) = base + 2 ^ d + y by omega]⟩]⟩
        by_cases hlow : x < 2 ^ d
        · exact Or.inl ⟨hlow, hpx⟩
        · exact Or.inr ⟨x - 2 ^ d, ⟨by omega, by rwa [show base + 2 ^ d + (x - 2 ^ d) = base + x by omega]⟩, by omega⟩
      rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ fun _ _ h => by omega]
private theorem card_colorings_eq_countPred (n : Nat) (P : (Fin (n * 2) → Bool) → Prop)
    [DecidablePred P] (p : Nat → Bool) (hp : ∀ m, m < 2 ^ (n * 2) → (P (bitmaskColor n m) ↔ p m = true)) :
    (univ.filter P).card = countPredPow2Aux p 0 (n * 2) := by
  have hbij : (univ.filter P).card = ((Finset.range (2 ^ (n * 2))).filter fun m => p m = true).card := by
    symm; refine Finset.card_nbij (bitmaskColor n) (fun m hm => mem_filter.mpr ⟨mem_univ _,
      (hp m (Finset.mem_range.mp (mem_filter.mp hm).1)).mpr (mem_filter.mp hm).2⟩)
      (fun _ ha _ hb => bitmaskColor_inj n (mem_filter.mp ha).1 (mem_filter.mp hb).1) fun c hc => by
        obtain ⟨m, hm, rfl⟩ := bitmaskColor_surj n c
        exact ⟨m, mem_coe.mpr (mem_filter.mpr ⟨hm, (hp m (Finset.mem_range.mp hm)).mp (mem_filter.mp hc).2⟩), rfl⟩
  rw [hbij, countPredPow2Aux_eq p (n * 2) 0]; congr 1; ext j; simp
private theorem card_odd_eq_cp_half (n : Nat) (hn : 1 ≤ n) : (allOddColorings n).card = 2 ^ (2 * n - 1) := by
  have h := two_mul_card_allOddColorings hn; rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ'] at h; omega
private theorem card_odd_pm_zero (n : Nat) :
    ((allOddColorings n).filter fun c => bipPMFn n (oddCutBipAssign n c) = true).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]; intro c hc h; rw [oddCutBipAssign_no_pm (mem_filter.mp hc).2] at h; cases h
private theorem card_even_pm_eq_cp (n : Nat) :
    (univ.filter fun c : Fin (n * 2) → Bool => ¬ IsOddColoring c ∧ bipPMFn n (oddCutBipAssign n c) = true).card =
      countPredPow2Aux (fun m => decide (bitmaskOnes n m % 2 ≠ 1 ∧ bitmaskLeftOnes n m = bitmaskRightOnes n m))
        0 (n * 2) :=
  card_colorings_eq_countPred n _ _ fun _ _ => by
    simp [IsOddColoring, bitmaskOnes_eq, bitmaskLeftOnes_eq, bitmaskRightOnes_eq, bipPMFn_oddCutBipAssign_iff]
private theorem card_ones_eq_cp (n k : Nat) : (univ.filter fun c : Fin (n * 2) → Bool => onesCount c = k).card =
      countPredPow2Aux (fun m => decide (bitmaskOnes n m = k)) 0 (n * 2) :=
  card_colorings_eq_countPred n _ _ fun _ _ => by simp [bitmaskOnes_eq]
/-- **Concrete `decide` Witness (`K_{3,3}`, odd colorings):**
Out of all `64` vertex `2`-colorings of `K_{3,3}`, there are `32` odd colorings (`IsOddColoring`),
and exactly **`0`** of them induce a monochromatic cut graph with a bipartite perfect matching. -/
theorem k33_odd_coloring_zero_pm : (allOddColorings 3).card = 32 ∧
    ((allOddColorings 3).filter fun c => bipPMFn 3 (oddCutBipAssign 3 c) = true).card = 0 :=
  ⟨card_odd_eq_cp_half 3 (by decide), card_odd_pm_zero 3⟩
/-- **Concrete `decide` Witness (`K_{3,3}`, even):** `20 = choose 6 3` even cuts match `K_{3,3}` (`0` when
`onesCount c = 3`). -/
theorem k33_even_coloring_twenty_pm : (univ.filter fun c : Fin (3 * 2) → Bool =>
      ¬ IsOddColoring c ∧ bipPMFn 3 (oddCutBipAssign 3 c) = true).card = Nat.choose 6 3 ∧ Nat.choose 6 3 = 20 ∧
    (univ.filter fun c : Fin (3 * 2) → Bool => onesCount c = 3).card = 20 ∧ (univ.filter fun c : Fin (3 * 2) → Bool =>
      onesCount c = 3 ∧ bipPMFn 3 (oddCutBipAssign 3 c) = true).card = 0 :=
  ⟨(card_even_pm_eq_cp 3).trans (by decide), by decide, (card_ones_eq_cp 3 3).trans (by decide),
    (card_colorings_eq_countPred 3 _ (fun m => decide (bitmaskOnes 3 m = 3 ∧ bitmaskLeftOnes 3 m =
      bitmaskRightOnes 3 m)) fun _ _ => by simp [bitmaskOnes_eq, bitmaskLeftOnes_eq, bitmaskRightOnes_eq,
      bipPMFn_oddCutBipAssign_iff]).trans (by decide)⟩
/-- **Concrete `decide` Witness (`K_{4,4}`, odd vs. even):** Out of `256` colorings, `128` are odd (`0` matchings),
while `70 = choose 8 4` even colorings match `K_{4,4}` (`onesCount c = 4`). -/
theorem k44_odd_zero_vs_even_seventy_pm : (allOddColorings 4).card = 128 ∧
    ((allOddColorings 4).filter fun c => bipPMFn 4 (oddCutBipAssign 4 c) = true).card = 0 ∧
    (univ.filter fun c : Fin (4 * 2) → Bool => ¬ IsOddColoring c ∧ bipPMFn 4 (oddCutBipAssign 4 c) = true).card =
      Nat.choose 8 4 ∧ Nat.choose 8 4 = 70 ∧ (univ.filter fun c : Fin (4 * 2) → Bool => onesCount c = 4).card = 70 :=
  ⟨card_odd_eq_cp_half 4 (by decide), card_odd_pm_zero 4,
    (card_even_pm_eq_cp 4).trans (by decide), by decide, (card_ones_eq_cp 4 4).trans (by decide)⟩
/-! ## Section 3: Blocky Matching Reduction & The Matching Sunflower Lemma -/
private theorem pow_log_prod_lt_pow (A N L L2 E : Nat) (hA : A < 2 ^ L) (hN : N + 2 < 2 ^ L2) (hN0 : 0 < N + 2) :
    A * (N + 2) ^ E < 2 ^ (L + E * L2) :=
  (Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos hN0)).trans_le
    ((Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hN.le _).trans_eq
      ((Nat.pow_mul _ _ _).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm _ _))))).trans_eq
      (pow_add 2 L (E * L2)).symm)
/-- Two-power-times-factorial inequality: `2 ^ (k - 1) ≤ k!` for every `k : Nat`,
written as `2 ^ k ≤ 2 * k!` so `k = 0` holds uniformly. -/
private theorem two_pow_le_two_mul_factorial (k : Nat) : 2 ^ k ≤ 2 * k.factorial := by
  induction k with | zero => decide | succ k ih =>
      rcases k with _ | k
      · decide
      · rw [Nat.pow_succ, Nat.factorial_succ]
        calc 2 ^ (k + 1) * 2 ≤ (2 * (k + 1).factorial) * 2 := Nat.mul_le_mul_right 2 ih
          _ ≤ (2 * (k + 1).factorial) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * ((k + 2) * (k + 1).factorial) := by ring
/-- Descending-factorial bound: `Nat.choose w k * k! ≤ w ^ k` for all `w k : Nat`. -/
private theorem choose_mul_factorial_le_pow (w k : Nat) : Nat.choose w k * k.factorial ≤ w ^ k :=
  (Nat.mul_comm _ _ ▸ (Nat.descFactorial_eq_factorial_mul_choose w k).symm) ▸ Nat.descFactorial_le_pow w k
/-- Core arithmetic bound for the blocky matching reduction: `(w + 1) ^ w ≤ 4 * w ^ w` for all `w : Nat`. -/
theorem succ_pow_le_four_mul_pow (w : Nat) : (w + 1) ^ w ≤ 4 * w ^ w := by
  by_cases hw : w = 0; · subst hw; decide
  · have hbinom : (w + 1) ^ w = ∑ k ∈ Finset.range (w + 1), Nat.choose w k * w ^ (w - k) := by
      have h := add_pow 1 w w; simp only [one_pow, one_mul, Nat.cast_id] at h; rw [add_comm w 1, h]
      exact sum_congr (by rw [add_comm]) fun _ _ => mul_comm _ _
    have hterm k (hk : k ∈ Finset.range (w + 1)) :
        2 ^ w * (Nat.choose w k * w ^ (w - k)) ≤ 2 ^ (w + 1 - k) * w ^ w := by
      have hkw := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); have h2k : 2 ^ w ≤ 2 ^ (w + 1 - k) * k.factorial := by
        rw [show 2 ^ w = 2 ^ (w - k) * 2 ^ k from by rw [← pow_add, Nat.sub_add_cancel hkw],
          show 2 ^ (w + 1 - k) = 2 ^ (w - k) * 2 from by rw [show w + 1 - k = (w - k) + 1 by omega, pow_succ]]
        exact (Nat.mul_le_mul_left _ (two_pow_le_two_mul_factorial k)).trans_eq (by ring)
      exact ((Nat.mul_le_mul_right _ h2k).trans_eq (by ring : 2 ^ (w + 1 - k) * k.factorial *
          (Nat.choose w k * w ^ (w - k)) = 2 ^ (w + 1 - k) * (w ^ (w - k) * (Nat.choose w k * k.factorial)))).trans
        ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_mul_factorial_le_pow w k))).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel hkw]))
    have hgeom : (∑ k ∈ Finset.range (w + 1), 2 ^ (w + 1 - k)) ≤ 4 * 2 ^ w := by
      clear hterm hbinom hw; induction w with
      | zero => decide | succ m ih =>
        rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
        have hs : (∑ k ∈ Finset.range (m + 1), 2 ^ (m + 1 + 1 - (k + 1))) =
            ∑ k ∈ Finset.range (m + 1), 2 ^ (m + 1 - k) := sum_congr rfl fun _ _ => by congr 1; omega
        rw [hs, show 2 ^ (m + 2) = 4 * 2 ^ m by rw [pow_add]; ring,
          show 2 ^ (m + 1) = 2 * 2 ^ m by rw [pow_succ]; ring]; omega
    exact Nat.le_of_mul_le_mul_left (((by rw [hbinom, mul_sum] : 2 ^ w * (w + 1) ^ w = _).trans_le
      ((sum_le_sum hterm).trans_eq (sum_mul _ _ _).symm)).trans ((Nat.mul_le_mul_right _ hgeom).trans_eq (by ring)))
      (Nat.pow_pos Nat.zero_lt_two)
/-- Exponential-factorial lower bound: `w ^ w ≤ w! * 4 ^ w` for all `w : Nat`. -/
theorem pow_le_factorial_mul_four_pow (w : Nat) : w ^ w ≤ w.factorial * 4 ^ w := by
  induction w with | zero => decide | succ w ih =>
      have hsucc := succ_pow_le_four_mul_pow w; rw [Nat.pow_succ, Nat.factorial_succ, Nat.pow_succ]
      exact ((Nat.mul_le_mul_right _ hsucc).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 ih))).trans_eq
        (by ring)
/-- Block consistency of a matching `M` with vertex block coloring `b : Fin (n * 2) → Fin w`: every edge `(u, v) ∈ M`
matches colors (`b (leftVtx n u) = b (rightVtx n v)`), and all edges of `M` occupy distinct color blocks. -/
def BlockConsistent {n w : Nat} (b : Fin (n * 2) → Fin w) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, b (leftVtx n e.1) = b (rightVtx n e.2)) ∧ Function.Injective (fun e : M => b (leftVtx n e.1.1))
/-- Decidability of `BlockConsistent`. -/
instance instDecidableBlockConsistent {n w : Nat} (b : Fin (n * 2) → Fin w)
    (M : Finset (Fin n × Fin n)) : Decidable (BlockConsistent b M) := decidable_of_iff
    ((∀ e : {e // e ∈ M}, b (leftVtx n e.1.1) = b (rightVtx n e.1.2)) ∧
     (∀ e₁ e₂ : {e // e ∈ M}, b (leftVtx n e₁.1.1) = b (leftVtx n e₂.1.1) → e₁ = e₂))
    ⟨fun ⟨h1, h2⟩ => ⟨fun e he => h1 ⟨e, he⟩, fun _ _ h => h2 _ _ h⟩,
     fun ⟨h1, h2⟩ => ⟨fun e => h1 e.1 e.2, fun e1 e2 h => @h2 e1 e2 h⟩⟩
/-- Exact count of block colorings `b : Fin (n * 2) → Fin w` making a `w`-matching `M`
`BlockConsistent`: `w! * w ^ (2 * n - 2 * w)`. -/
theorem card_blockConsistent {n w : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) (hMw : M.card = w) :
    (univ.filter fun b : Fin (n * 2) → Fin w => BlockConsistent b M).card =
      w.factorial * w ^ (2 * n - 2 * w) := by
  classical
  let L := matchLeftVerts M; let R := matchRightVerts M; let S := (univ : Finset (Fin (n * 2))) \ matchVertices M
  have hdisj := matchLeftVerts_disjoint_right M; have hScard : S.card = 2 * n - 2 * w :=
    by rw [card_sdiff_of_subset (subset_univ _), card_fin, card_matchVertices hM, hMw]; omega
  have hExL : ∀ x ∈ L, ∃! e : M, leftVtx n e.1.1 = x := fun _ hx => by
    obtain ⟨e, heM, rfl⟩ := mem_image.mp hx
    exact ⟨⟨e, heM⟩, rfl, fun ⟨e', he'M⟩ heq => Subtype.ext (hM.1 e' he'M e heM (leftVtx_injective n heq))⟩
  have hExR : ∀ x ∈ R, ∃! e : M, rightVtx n e.1.2 = x := fun _ hx => by
    obtain ⟨e, heM, rfl⟩ := mem_image.mp hx
    exact ⟨⟨e, heM⟩, rfl, fun ⟨e', he'M⟩ heq => Subtype.ext (hM.2 e' he'M e heM (rightVtx_injective n heq))⟩
  let eL x hx : M := Classical.choose (hExL x hx); let eR x hx : M := Classical.choose (hExR x hx)
  have heL {e : M} hx : eL (leftVtx n e.1.1) hx = e := ((Classical.choose_spec (hExL _ hx)).2 _ rfl).symm
  have heR {e : M} hx : eR (rightVtx n e.1.2) hx = e := ((Classical.choose_spec (hExR _ hx)).2 _ rfl).symm
  let Fset := univ.filter fun b : Fin (n * 2) → Fin w => BlockConsistent b M
  have hEquiv : {b : Fin (n * 2) → Fin w // b ∈ Fset} ≃ ((M ≃ Fin w) × (S → Fin w)) :=
    { toFun := fun ⟨b, hb⟩ => (Equiv.ofBijective (fun e : M => b (leftVtx n e.1.1))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨(mem_filter.mp hb).2.2, by rw [Fintype.card_coe, hMw, Fintype.card_fin]⟩), fun x => b x.1)
      invFun := fun ⟨φ, g⟩ =>
        let b x := if hxL : x ∈ L then φ (eL x hxL) else if hxR : x ∈ R then φ (eR x hxR)
          else g ⟨x, mem_sdiff.mpr ⟨mem_univ x, fun hV => (mem_union.mp hV).elim hxL hxR⟩⟩
        ⟨b, mem_filter.mpr ⟨mem_univ _, ⟨fun e he => by
          have hL : leftVtx n e.1 ∈ L := mem_image.mpr ⟨e, he, rfl⟩
          have hR : rightVtx n e.2 ∈ R := mem_image.mpr ⟨e, he, rfl⟩
          simp only [b, hL, show rightVtx n e.2 ∉ L from disjoint_right.mp hdisj hR, ↓reduceDIte, hR]
          exact (congrArg φ ((heL (e := ⟨e, he⟩) hL).trans (heR (e := ⟨e, he⟩) hR).symm) : _), fun e₁ e₂ heq => by
            have h1 : leftVtx n e₁.1.1 ∈ L := mem_image.mpr ⟨e₁.1, e₁.2, rfl⟩
            have h2 : leftVtx n e₂.1.1 ∈ L := mem_image.mpr ⟨e₂.1, e₂.2, rfl⟩
            simp only [b, h1, h2, ↓reduceDIte] at heq; exact (heL h1).symm.trans ((φ.injective heq).trans (heL h2))⟩⟩⟩
      left_inv := fun ⟨b, hb⟩ => Subtype.ext (funext fun x => by
        by_cases hxL : x ∈ L
        · simp only [hxL, ↓reduceDIte, Equiv.ofBijective_apply]; rw [(Classical.choose_spec (hExL x hxL)).1]
        · by_cases hxR : x ∈ R
          · simp only [hxL, hxR, ↓reduceDIte, Equiv.ofBijective_apply]
            rw [(mem_filter.mp hb).2.1 _ (eR x hxR).2, (Classical.choose_spec (hExR x hxR)).1]
          · simp only [hxL, hxR, ↓reduceDIte])
      right_inv := fun ⟨_, _⟩ => by
        ext
        · rename_i e; simp only [Equiv.ofBijective_apply]
          split_ifs with hL; · rw [heL hL]
          all_goals exact absurd (mem_image.mpr ⟨e.1, e.2, rfl⟩) hL
        · rename_i x; have hnL : x.1 ∉ L := fun h => (mem_sdiff.mp x.2).2 (mem_union_left R h)
          have hnR : x.1 ∉ R := fun h => (mem_sdiff.mp x.2).2 (mem_union_right L h); simp only [hnL, hnR, ↓reduceDIte] }
  let eM : M ≃ Fin w := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hMw])
  exact ((Fintype.card_coe Fset).symm.trans (Fintype.card_congr hEquiv)).trans (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hScard, Fintype.card_fin, Fintype.card_congr
      (⟨fun ψ => eM.symm.trans ψ, fun π => eM.trans π,
        fun ψ => Equiv.ext fun x => by dsimp; rw [Equiv.symm_apply_apply],
        fun π => Equiv.ext fun x => by dsimp; rw [Equiv.apply_symm_apply]⟩ :
        (M ≃ Fin w) ≃ Equiv.Perm (Fin w)), Fintype.card_perm, Fintype.card_fin])
/-- **Blocky Matching Reduction (`exists_blocky_matching_subfamily`):** Every family `ℱ` of `w`-matchings (`1 ≤ w`) has
a block coloring `b : Fin (n * 2) → Fin w` whose `BlockConsistent` subfamily `ℱ_b := ℱ.filter (BlockConsistent b)`
captures at least a `(4 * w) ^ (-w)` fraction of `ℱ`: `ℱ.card ≤ (4 * w) ^ w * (ℱ.filter (BlockConsistent b)).card`. -/
theorem exists_blocky_matching_subfamily {n w : Nat} (hw : 1 ≤ w)
    (ℱ : Finset (Finset (Fin n × Fin n))) (hℱ : ∀ M ∈ ℱ, IsMatching M ∧ M.card = w) :
    ∃ b : Fin (n * 2) → Fin w, ℱ.card ≤ (4 * w) ^ w * (ℱ.filter (BlockConsistent b)).card := by
  by_cases hemp : ℱ = ∅
  · subst hemp; exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  · obtain ⟨M₀, hM₀⟩ := nonempty_iff_ne_empty.mpr hemp
    have hwn : w ≤ n := (hℱ M₀ hM₀).2 ▸ by
      have hc := (card_le_card (fun _ hx => by
        obtain ⟨e, _, rfl⟩ := mem_image.mp hx; exact mem_image.mpr ⟨e.1, mem_univ _, rfl⟩ :
        matchLeftVerts M₀ ⊆ (univ : Finset (Fin n)).image (leftVtx n))).trans card_image_le
      rwa [card_matchLeftVerts (hℱ M₀ hM₀).1, card_fin] at hc
    have hsum_comm : (∑ b : Fin (n * 2) → Fin w, (ℱ.filter (BlockConsistent b)).card) =
        ℱ.card * (w.factorial * w ^ (2 * n - 2 * w)) := by
      simp only [card_filter]; rw [sum_comm]; exact ((sum_congr rfl fun _ _ => (card_filter _ _).symm).trans
        (sum_congr rfl fun M hM => card_blockConsistent (hℱ M hM).1 (hℱ M hM).2)).trans (by simp)
    have h4pow : w ^ (2 * n) ≤ (4 * w) ^ w * (w.factorial * w ^ (2 * n - 2 * w)) :=
      (by rw [← pow_add w w w, ← pow_add]; congr 1; omega :
        w ^ (2 * n) = (w ^ w * w ^ w) * w ^ (2 * n - 2 * w)).trans_le
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (pow_le_factorial_mul_four_pow w))).trans_eq
          (by rw [Nat.mul_pow]; ring))
    by_contra hnone; push Not at hnone
    have hlt := Finset.sum_lt_sum (fun b _ => le_of_lt (hnone b)) ⟨fun _ => ⟨0, by omega⟩, mem_univ _, hnone _⟩
    have htotal : ℱ.card * w ^ (2 * n) ≤ ∑ b : Fin (n * 2) → Fin w, (4 * w) ^ w * (ℱ.filter (BlockConsistent b)).card :=
      by rw [← mul_sum, hsum_comm]; exact (Nat.mul_le_mul_left _ h4pow).trans_eq (by ring)
    have hcard_univ : (∑ _b : Fin (n * 2) → Fin w, ℱ.card) = ℱ.card * w ^ (2 * n) := (by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul, mul_comm, mul_comm n 2]); omega
private theorem blockConsistent_edge_of_verts {n w : Nat} {b : Fin (n * 2) → Fin w}
    {B : Finset (Fin n × Fin n)} (hBCB : BlockConsistent b B) {e : Fin n × Fin n}
    (hLmem : leftVtx n e.1 ∈ matchVertices B) (hRmem : rightVtx n e.2 ∈ matchVertices B)
    (hb : b (leftVtx n e.1) = b (rightVtx n e.2)) : e ∈ B := by
  have hxL : leftVtx n e.1 ∈ matchLeftVerts B := (mem_union.mp hLmem).elim id fun h => by
    obtain ⟨_, _, heq⟩ := mem_image.mp h; exact absurd heq.symm (leftVtx_ne_rightVtx _ _)
  have hxR : rightVtx n e.2 ∈ matchRightVerts B := (mem_union.mp hRmem).elim (fun h => by
    obtain ⟨_, _, heq⟩ := mem_image.mp h; exact absurd heq (leftVtx_ne_rightVtx _ _)) id
  obtain ⟨eL, heLB, heL_eq⟩ := mem_image.mp hxL; obtain ⟨eR, heRB, heR_eq⟩ := mem_image.mp hxR
  have hb_eq : b (leftVtx n eL.1) = b (leftVtx n eR.1) := by rw [hBCB.1 eR heRB, heR_eq, ← hb, ← heL_eq]
  have heLR : eL = eR := congrArg Subtype.val (hBCB.2 (a₁ := ⟨eL, heLB⟩) (a₂ := ⟨eR, heRB⟩) hb_eq)
  have he_eq : e = eL := Prod.ext (leftVtx_injective n heL_eq).symm (by rw [heLR, rightVtx_injective n heR_eq])
  rwa [he_eq]
/-- Vertex-set injectivity on blocky matchings: if `M₁, M₂` are both `BlockConsistent b`
and have identical endpoint vertex sets `matchVertices M₁ = matchVertices M₂`, then `M₁ = M₂`. -/
theorem blockConsistent_matchVertices_injOn {n w : Nat} (b : Fin (n * 2) → Fin w) (ℱ : Finset (Finset (Fin n × Fin n)))
    (hℱ : ∀ M ∈ ℱ, IsMatching M ∧ BlockConsistent b M) :
    Set.InjOn matchVertices (ℱ : Set (Finset (Fin n × Fin n))) := by
  have hsub : ∀ A B : Finset (Fin n × Fin n), BlockConsistent b A → BlockConsistent b B →
      matchVertices A = matchVertices B → A ⊆ B := fun A B hBCA hBCB hV e heA => blockConsistent_edge_of_verts hBCB
      (hV ▸ mem_union_left _ (mem_image.mpr ⟨e, heA, rfl⟩))
      (hV ▸ mem_union_right _ (mem_image.mpr ⟨e, heA, rfl⟩)) (hBCA.1 e heA)
  exact fun M₁ h1 M₂ h2 heq => Finset.Subset.antisymm
    (hsub M₁ M₂ (hℱ M₁ h1).2 (hℱ M₂ h2).2 heq) (hsub M₂ M₁ (hℱ M₂ h2).2 (hℱ M₁ h1).2 heq.symm)
private noncomputable def cgrssAnchor {n w : Nat} (b : Fin (n * 2) → Fin w) (K_V : Finset (Fin (n * 2)))
    (blk : Fin w) : Option (Fin (n * 2)) :=
  if h : ∃ y₀, K_V.filter (fun y => b y = blk) = {y₀} then some (Classical.choose h) else none
private theorem cgrssAnchor_some_spec {n w : Nat} {b : Fin (n * 2) → Fin w}
    {K_V : Finset (Fin (n * 2))} {blk : Fin w} {y₀ : Fin (n * 2)} (h : cgrssAnchor b K_V blk = some y₀) :
    y₀ ∈ K_V ∧ K_V.filter (fun y => b y = blk) = {y₀} := by
  unfold cgrssAnchor at h; split_ifs at h with hex
  · cases h; have hsp := Classical.choose_spec hex
    have hy : Classical.choose hex ∈ {Classical.choose hex} := mem_singleton_self _
    rw [← hsp] at hy; exact ⟨(mem_filter.mp hy).1, hsp⟩
private theorem cgrssAnchor_eq_some_of_singleton {n w : Nat} (b : Fin (n * 2) → Fin w)
    (K_V : Finset (Fin (n * 2))) (blk : Fin w) (y₀ : Fin (n * 2))
    (hs : K_V.filter (fun y => b y = blk) = {y₀}) : cgrssAnchor b K_V blk = some y₀ := by
  unfold cgrssAnchor; split_ifs with hex
  · congr 1; exact Finset.singleton_injective ((Classical.choose_spec hex).symm.trans hs)
  · exact False.elim (hex ⟨y₀, hs⟩)
private noncomputable def cgrssToBern {n w : Nat} (b : Fin (n * 2) → Fin w)
    (K_V : Finset (Fin (n * 2))) (c : Fin (n * 2) → Bool) (x : Fin (n * 2)) : Bool :=
  if x ∈ K_V then c x else match cgrssAnchor b K_V (b x) with | some y₀ => xor (c x) (!(c y₀)) | none => c x
private theorem cgrssToBern_invol {n w : Nat} (b : Fin (n * 2) → Fin w)
    (K_V : Finset (Fin (n * 2))) (c : Fin (n * 2) → Bool) : cgrssToBern b K_V (cgrssToBern b K_V c) = c := by
  ext x; unfold cgrssToBern; by_cases hx : x ∈ K_V
  · simp [hx]
  · simp only [hx, ↓reduceIte]; cases ha : cgrssAnchor b K_V (b x) with
    | none => simp | some y₀ => simp only [(cgrssAnchor_some_spec ha).1, ↓reduceIte]; cases c x <;> cases c y₀ <;> rfl
private theorem bernoulliProb_half_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : (ι → Bool) → Prop) [DecidablePred E] :
    bernoulliProb (1 / 2 : ℝ) E = ((univ.filter E).card : ℝ) * (1 / 2 : ℝ) ^ Fintype.card ι := by
  unfold bernoulliProb bernoulliWeight
  have hw : ∀ W : ι → Bool, (∏ i : ι, (if W i then (1 / 2 : ℝ) else 1 - 1 / 2)) = (1 / 2 : ℝ) ^ Fintype.card ι :=
    fun W => (Finset.prod_congr rfl fun i _ => by cases W i <;> norm_num :
      (∏ i : ι, (if W i then (1 / 2 : ℝ) else 1 - 1 / 2)) = ∏ _i : ι, (1 / 2 : ℝ)).trans (by simp)
  have hrew : (∑ W : ι → Bool, @ite ℝ (E W) (Classical.propDecidable (E W))
        (∏ i : ι, (if W i then (1 / 2 : ℝ) else 1 - 1 / 2)) 0) =
      ∑ W : ι → Bool, if E W then (1 / 2 : ℝ) ^ Fintype.card ι else 0 :=
    sum_congr rfl fun W _ => by have hw' := hw W; simp only [one_div] at hw'; by_cases hEW : E W <;> simp [hEW, hw']
  rw [hrew]; simp [Finset.sum_ite]
/-- Canonical ALWZ spread parameter `κ_ALWZ(w, ε)` used in the Matching Sunflower Lemma. -/
noncomputable def cgrssSpreadParam (w : Nat) (ε : ℝ) : ℝ := max 2 (524288 * (Real.log ((2 * w + 1 : ℕ) / (ε / 2)) + 1))
private theorem cgrssToBern_anchor_color {n w : Nat} (b : Fin (n * 2) → Fin w)
    (K_V : Finset (Fin (n * 2))) (c : Fin (n * 2) → Bool) {x y : Fin (n * 2)}
    (hx : x ∉ K_V) (hanc : cgrssAnchor b K_V (b x) = some y) (hbit : cgrssToBern b K_V c x = true) : c x = c y := by
  simp only [cgrssToBern, hx, ↓reduceIte, hanc] at hbit; cases hcx : c x <;> cases hcy : c y <;> simp_all
/-- **CGRSS ('26) Matching Sunflower Lemma:** If `w`-matching family `ℱ` satisfies `|ℱ| > (4 * w * κ^2)^w`, there
exists `(ℱ', K)` (`ℱ' ⊆ ℱ`, `|ℱ'| ≥ 2`, `K ⊆ M`) with `Pr_{c ∈ 𝒟₀}[K ⊆ G(c) ∧ ¬∃ M ∈ ℱ', M ⊆ G(c)] ≤ ε`. -/
theorem matching_sunflower_lemma {n w : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (ℱ : Finset (Finset (Fin n × Fin n))) (hℱ : ∀ M ∈ ℱ, IsMatching M ∧ M.card = w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbig : (4 * (w : ℝ) * (cgrssSpreadParam w ε) ^ 2) ^ w < (ℱ.card : ℝ)) :
    ∃ (ℱ' : Finset (Finset (Fin n × Fin n))) (K : Finset (Fin n × Fin n)),
      ℱ' ⊆ ℱ ∧ 2 ≤ ℱ'.card ∧ IsMatching K ∧ K.card < w ∧ (∀ M ∈ ℱ', K ⊆ M) ∧ (((allOddColorings n).filter fun c =>
          matchInGraph K (oddCutBipAssign n c) = true ∧
          ¬ ∃ M ∈ ℱ', matchInGraph M (oddCutBipAssign n c) = true).card : ℝ) ≤ ε * ((allOddColorings n).card : ℝ) := by
  classical
  obtain ⟨b, hb_bound⟩ := exists_blocky_matching_subfamily hw ℱ hℱ; let ℱ_b := ℱ.filter (BlockConsistent b)
  let κ := cgrssSpreadParam w ε; have hκ2 : 2 ≤ κ := le_max_left 2 _; have hκ1 : 1 ≤ κ := le_trans (by norm_num) hκ2
  rw [mul_pow, ← pow_mul] at hbig; have hFb_big : κ ^ (2 * w) < (ℱ_b.card : ℝ) :=
    lt_of_mul_lt_mul_left (lt_of_lt_of_le hbig (by exact_mod_cast hb_bound)) (pow_nonneg (by positivity) w)
  let 𝒱 := ℱ_b.image matchVertices; have hV_inj : Set.InjOn matchVertices (ℱ_b : Set (Finset (Fin n × Fin n))) :=
    blockConsistent_matchVertices_injOn b ℱ_b fun M hM => ⟨(hℱ M (mem_filter.mp hM).1).1, (mem_filter.mp hM).2⟩
  have hV_size : ∀ V ∈ 𝒱, V.card ≤ 2 * w := fun V hV => by
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hV; have hM' := hℱ M (mem_filter.mp hM).1; rw [card_matchVertices hM'.1, hM'.2]
  obtain ⟨K_V, hKV_lt, hKV_ne, hKV_big, hKV_size, hKV_sp⟩ :=
    spread_reduction_core_width 𝒱 κ (2 * w) hκ1 hV_size ((card_image_of_injOn hV_inj) ▸ hFb_big)
  let 𝒱_filt := 𝒱.filter (K_V ⊆ ·); let 𝒱_link := 𝒱_filt.image (· \ K_V)
  let ℱ' := ℱ_b.filter (fun M => K_V ⊆ matchVertices M); have hF'_eq_image : ℱ'.image matchVertices = 𝒱_filt := by
    ext V; simp only [ℱ', 𝒱_filt, 𝒱, mem_image, mem_filter]
    exact ⟨fun ⟨M, ⟨hMb, hKM⟩, heq⟩ => ⟨⟨M, hMb, heq⟩, heq ▸ hKM⟩,
      fun ⟨⟨M, hMb, heq⟩, hKM⟩ => ⟨M, ⟨hMb, heq.symm ▸ hKM⟩, heq⟩⟩
  have hF'_card : ℱ'.card = 𝒱_filt.card :=
    hF'_eq_image ▸ (card_image_of_injOn (hV_inj.mono fun _ hM => (mem_filter.mp hM).1)).symm
  have hVlink_card : 𝒱_link.card = 𝒱_filt.card := card_image_of_injOn fun _ h1 _ h2 heq => by
    rw [mem_coe, mem_filter] at h1 h2; rw [← sdiff_union_of_subset h1.2, ← sdiff_union_of_subset h2.2, heq]
  have hF'_ge2 : 2 ≤ ℱ'.card := by
    have h2pow : (2 : ℝ) ≤ κ ^ (2 * w - K_V.card) := (pow_one 2).symm.le.trans
      ((pow_le_pow_right₀ (by norm_num) (Nat.sub_pos_of_lt hKV_lt)).trans (pow_le_pow_left₀ (by norm_num) hκ2 _))
    have : 2 < 𝒱_link.card := (by exact_mod_cast lt_of_le_of_lt h2pow hKV_big); omega
  obtain ⟨M₀, hM₀_mem⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hF'_ge2)
  have hM₀_Fb := (mem_filter.mp hM₀_mem).1; have hBC_M₀ := (mem_filter.mp hM₀_Fb).2
  have hK_M₀ := (mem_filter.mp hM₀_mem).2
  let K : Finset (Fin n × Fin n) := M₀.filter fun e => leftVtx n e.1 ∈ K_V ∧ rightVtx n e.2 ∈ K_V
  have hKM₀ : K ⊆ M₀ := filter_subset _ _
  have hK_match : IsMatching K := isMatching_subset hKM₀ (hℱ M₀ (mem_filter.mp hM₀_Fb).1).1
  have hK_sub_all : ∀ M ∈ ℱ', K ⊆ M := fun M hM e heK => blockConsistent_edge_of_verts
    (mem_filter.mp (mem_filter.mp hM).1).2 ((mem_filter.mp hM).2 (mem_filter.mp heK).2.1)
    ((mem_filter.mp hM).2 (mem_filter.mp heK).2.2) (hBC_M₀.1 e (hKM₀ heK))
  have hK_lt : K.card < w := by
    have h2K : (matchVertices K).card ≤ K_V.card := card_le_card fun _ hx => by
      rcases mem_union.mp hx with h | h <;> obtain ⟨e, heK, rfl⟩ := mem_image.mp h
      exacts [(mem_filter.mp heK).2.1, (mem_filter.mp heK).2.2]
    rw [card_matchVertices hK_match] at h2K; omega
  have hspread_req : 262144 * (Real.log (↑(2 * w - K_V.card + 1) / (ε / 2)) + 1) ≤ (1 / 2 : ℝ) * κ := by
    have hnum : ((2 * w - K_V.card + 1 : Nat) : ℝ) ≤ ((2 * w + 1 : Nat) : ℝ) :=
      by exact_mod_cast Nat.add_le_add_right (Nat.sub_le (2 * w) K_V.card) 1
    have hlog_le := Real.log_le_log (by positivity : 0 < ((2 * w - K_V.card + 1 : Nat) : ℝ) / (ε / 2))
      (div_le_div_of_nonneg_right hnum (by positivity))
    exact ((mul_le_mul_of_nonneg_left (add_le_add hlog_le le_rfl) (by norm_num)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have hcomp : bernoulliProb (1 / 2 : ℝ) (fun W => ∀ S' ∈ 𝒱_link, ¬ (S' ⊆ boolSupp W)) ≤ ε / 2 :=
    (isRobustSunflower_iff_complement 𝒱_link (1 / 2) (ε / 2)).mp
      (alwz_rao_spread_lemma 𝒱_link κ (1 / 2) (ε / 2) (2 * w - K_V.card) (image_nonempty.mpr hKV_ne)
        (by norm_num) (by norm_num) (half_pos hε0)
        ((div_le_div_of_nonneg_right hε1 (by norm_num)).trans (by norm_num)) (zero_lt_one.trans_le hκ1)
        hKV_size hKV_sp hspread_req)
  have hcoupl : ∀ c : Fin (n * 2) → Bool, matchInGraph K (oddCutBipAssign n c) = true →
      (∀ M ∈ ℱ', ¬ (matchInGraph M (oddCutBipAssign n c) = true)) →
      ∀ S' ∈ 𝒱_link, ¬ (S' ⊆ boolSupp (cgrssToBern b K_V c)) := by
    intro c hcK hcNo S' hS' hS'sub; obtain ⟨V, hVfilt, rfl⟩ := mem_image.mp hS'
    have hVmem := mem_filter.mp hVfilt; obtain ⟨M, hMb, rfl⟩ := mem_image.mp hVmem.1; have hMBC := (mem_filter.mp hMb).2
    apply hcNo M (mem_filter.mpr ⟨hMb, hVmem.2⟩); rw [matchInGraph_oddCutBipAssign_iff]; intro e heM
    have huniq_b : ∀ y ∈ matchVertices M, b y = b (leftVtx n e.1) →
        y = leftVtx n e.1 ∨ y = rightVtx n e.2 := fun y hy hby => by
      rcases mem_union.mp hy with hyL | hyR <;> obtain ⟨e', he'M, rfl⟩ := mem_image.mp ‹_›
      · exact Or.inl (congrArg (fun x : M => leftVtx n x.1.1) (@hMBC.2 ⟨e', he'M⟩ ⟨e, heM⟩ hby))
      · exact Or.inr (congrArg (fun x : M => rightVtx n x.1.2)
          (@hMBC.2 ⟨e', he'M⟩ ⟨e, heM⟩ ((hMBC.1 e' he'M).trans hby)))
    have hsdiff (h : leftVtx n e.1 ∈ K_V → False) := (mem_boolSupp _ _).mp
      (hS'sub (mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr ⟨e, heM, rfl⟩), h⟩))
    have hsdiffR (h : rightVtx n e.2 ∈ K_V → False) := (mem_boolSupp _ _).mp
      (hS'sub (mem_sdiff.mpr ⟨mem_union_right _ (mem_image.mpr ⟨e, heM, rfl⟩), h⟩))
    by_cases heL : leftVtx n e.1 ∈ K_V <;> by_cases heR : rightVtx n e.2 ∈ K_V
    · exact (matchInGraph_oddCutBipAssign_iff K c).mp hcK e (mem_filter.mpr
        ⟨blockConsistent_edge_of_verts hBC_M₀ (hK_M₀ heL) (hK_M₀ heR) (hMBC.1 e heM), heL, heR⟩)
    · have hfilt : K_V.filter (fun y => b y = b (rightVtx n e.2)) = {leftVtx n e.1} := by
        ext y; simp only [mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hyK, hby⟩ => (huniq_b y (hVmem.2 hyK) (hby.trans (hMBC.1 e heM).symm)).elim id
            fun h => absurd (h ▸ hyK) heR, fun h => h ▸ ⟨heL, hMBC.1 e heM⟩⟩
      exact (cgrssToBern_anchor_color b K_V c heR (cgrssAnchor_eq_some_of_singleton b K_V _ _ hfilt) (hsdiffR heR)).symm
    · have hfilt : K_V.filter (fun y => b y = b (leftVtx n e.1)) = {rightVtx n e.2} := by
        ext y; simp only [mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hyK, hby⟩ => (huniq_b y (hVmem.2 hyK) hby).elim (fun h => absurd (h ▸ hyK) heL) id,
          fun h => h ▸ ⟨heR, (hMBC.1 e heM).symm⟩⟩
      exact cgrssToBern_anchor_color b K_V c heL (cgrssAnchor_eq_some_of_singleton b K_V _ _ hfilt) (hsdiff heL)
    · have hanc_none : ∀ blk, blk = b (leftVtx n e.1) → cgrssAnchor b K_V blk = none := fun blk hblk => by
        cases ha : cgrssAnchor b K_V blk with | none => rfl | some y₀ =>
          obtain ⟨hyK, hsp⟩ := cgrssAnchor_some_spec ha
          exact (huniq_b y₀ (hVmem.2 hyK) ((mem_filter.mp (hsp ▸ mem_singleton_self _)).2.trans hblk)).elim
            (fun h => absurd (h ▸ hyK) heL) (fun h => absurd (h ▸ hyK) heR)
      have hbitL := hsdiff heL; have hbitR := hsdiffR heR
      simp only [cgrssToBern, heL, heR, ↓reduceIte, hanc_none _ rfl, hanc_none _ (hMBC.1 e heM).symm] at hbitL hbitR
      rw [hbitL, hbitR]
  let BadOdd := (allOddColorings n).filter fun c =>
    matchInGraph K (oddCutBipAssign n c) = true ∧ ¬ ∃ M ∈ ℱ', matchInGraph M (oddCutBipAssign n c) = true
  let BadAll := univ.filter fun W : Fin (n * 2) → Bool => ∀ S' ∈ 𝒱_link, ¬ (S' ⊆ boolSupp W)
  have hBad_card : BadOdd.card ≤ BadAll.card := card_le_card_of_injOn (cgrssToBern b K_V)
    (fun c hc => by simp only [BadOdd, BadAll, mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
                    exact hcoupl c hc.2.1 (fun M hM h => hc.2.2 ⟨M, hM, h⟩))
    (fun c₁ _ c₂ _ heq => by simpa [cgrssToBern_invol] using congrArg (cgrssToBern b K_V) heq)
  have hProb : (BadAll.card : ℝ) * (1 / 2 : ℝ) ^ (n * 2) ≤ ε / 2 :=
    by have hp := hcomp; rw [bernoulliProb_half_eq] at hp; simpa [BadAll, Fintype.card_fin] using hp
  have hBadAll_le : (BadAll.card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ (n * 2) := by
    have h1 := mul_le_mul_of_nonneg_right hProb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n * 2))
    rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (n * 2)), ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_pow, mul_one] at h1; exact h1
  have hodd_pow : (2 : ℝ) ^ (n * 2) = 2 * ((allOddColorings n).card : ℝ) :=
    (by exact_mod_cast (two_mul_card_allOddColorings hn).trans (congrArg (2 ^ ·) (mul_comm 2 n)) :
      (2 : ℝ) * ((allOddColorings n).card : ℝ) = (2 : ℝ) ^ (n * 2)).symm
  refine ⟨ℱ', K, fun M hM => (mem_filter.mp (mem_filter.mp hM).1).1,
    hF'_ge2, hK_match, hK_lt, hK_sub_all, ((by exact_mod_cast hBad_card : (BadOdd.card : ℝ) ≤ BadAll.card).trans
      hBadAll_le).trans_eq (by rw [hodd_pow]; ring)⟩
/-! ## Section 4: `Match ≥ 2^{n^{1/3 - o(1)}}` Monotone Circuit Lower Bound -/
/-- Plucking width `ℓ(t) = 2 * t + 12` (chosen so `4 * (ℓ + 1)^3 * 2^t ≤ 2^(ℓ + 1)`). -/
def cgrssEll (t : Nat) : Nat := 2 * t + 12
/-- Logarithmic slack `Nat.log 2 (t + 2) + 2` entering the CGRSS layer capacity. -/
def cgrssLogT (t : Nat) : Nat := Nat.log 2 (t + 2) + 2
/-- Upper bound `34603008 * ℓ(t) * cgrssLogT(t)` on `cgrssSpreadParam w (cgrssPluckEps t)`. -/
def cgrssSpreadCap (t : Nat) : Nat := 34603008 * cgrssEll t * cgrssLogT t
/-- Layer spread-free capacity `K₀(t) = 4 * ℓ(t) * cgrssSpreadCap(t)^2 = O(t^3 log^2 t)`. -/
def cgrssLayerCap (t : Nat) : Nat := 4 * cgrssEll t * (cgrssSpreadCap t) ^ 2
/-- Vertex threshold `8 * cgrssLayerCap(t) = O(t^3 log^2 t)` ensuring `2 ^ t ≤ C.size`. -/
def cgrssVertexThreshold (t : Nat) : Nat := 8 * cgrssLayerCap t
/-- Plucking odd-cut error parameter `ε(t) = 2 ^ (-(64 * ℓ(t) * cgrssLogT(t)))`. -/
noncomputable def cgrssPluckEps (t : Nat) : ℝ := (1 : ℝ) / (2 : ℝ) ^ (64 * cgrssEll t * cgrssLogT t)
private theorem real_log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_log (by norm_num) ((by norm_num : (2 : ℝ) = 1 + 1).symm ▸ Real.add_one_le_exp (1 : ℝ))).trans_eq
    (Real.log_exp 1)
private theorem nat_le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with | zero => exact Nat.zero_le _ | succ m ih =>
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [Nat.pow_succ, Nat.mul_two]; omega
private theorem three_le_cgrssLogT (t : Nat) (ht : 1 ≤ t) : 3 ≤ cgrssLogT t := by
  have := Nat.log_mono_right (show 2 ≤ t + 2 by omega) (b := 2); have h1 : Nat.log 2 2 = 1 := by decide
  unfold cgrssLogT; omega
private theorem eight_mul_add_50_le (m : Nat) : 8 * m + 50 ≤ 2 ^ (2 * m + 12) := by
  induction m with | zero => decide | succ m ih =>
    have h4 : 2 ^ 2 = 4 := rfl; rw [show 2 * (m + 1) + 12 = (2 * m + 12) + 2 by omega, Nat.pow_add]; omega
private theorem cgrssSpreadParam_le_spreadCap {t w : Nat} (ht : 1 ≤ t) (hw : 1 ≤ w) (hwl : w ≤ cgrssEll t) :
    cgrssSpreadParam w (cgrssPluckEps t) ≤ (cgrssSpreadCap t : ℝ) := by
  set ell := cgrssEll t; set lg := cgrssLogT t; have hL := three_le_cgrssLogT t ht
  have h14 : 14 ≤ ell := (by dsimp only [ell, cgrssEll]; omega); have h4l2 : 2 * (2 * w + 1) ≤ 2 ^ (ell * lg) := by
    have h1 : 2 * (2 * w + 1) ≤ 8 * t + 50 := by dsimp only [ell, cgrssEll] at hwl; omega
    have h2 : 2 * t + 12 ≤ ell * lg := Nat.le_mul_of_pos_right ell (by omega)
    exact h1.trans ((eight_mul_add_50_le t).trans (Nat.pow_le_pow_right (by decide) h2))
  set Eexp := 64 * ell * lg; set Cexp := ell * lg
  have hfrac : ((2 * w + 1 : Nat) : ℝ) / (cgrssPluckEps t / 2) ≤ (2 : ℝ) ^ (Cexp + Eexp) := by
    have hdiv : ((2 * w + 1 : Nat) : ℝ) / (cgrssPluckEps t / 2) = (2 * ((2 * w + 1 : Nat) : ℝ)) * (2 : ℝ) ^ Eexp := by
      dsimp only [cgrssPluckEps]; change ((2 * w + 1 : Nat) : ℝ) / ((1 : ℝ) / (2 : ℝ) ^ Eexp / 2) = _; field_simp
    rw [hdiv, pow_add]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4l2) (by positivity)
  have hl := Real.log_le_log (by unfold cgrssPluckEps; positivity) hfrac
  rw [Real.log_pow, show Cexp + Eexp = 65 * (ell * lg) by dsimp only [Cexp, Eexp]; ring] at hl
  have hprodR : (1 : ℝ) ≤ (ell : ℝ) * (lg : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hlt : ((65 * (ell * lg) : Nat) : ℝ) * Real.log 2 ≤ 65 * (ell : ℝ) * (lg : ℝ) :=
    (mul_le_mul_of_nonneg_left real_log_two_le_one (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)
  have hlog_le : Real.log (((2 * w + 1 : Nat) : ℝ) / (cgrssPluckEps t / 2)) + 1 ≤ 66 * (ell : ℝ) * (lg : ℝ) :=
    (add_le_add (hl.trans hlt) hprodR).trans_eq (by ring)
  have h2cap : 2 ≤ cgrssSpreadCap t := le_trans (by decide) ((Nat.mul_le_mul_left 34603008
    (Nat.mul_pos (by omega : 0 < ell) (by omega : 0 < lg))).trans_eq
    (by dsimp only [cgrssSpreadCap, ell, lg]; rw [mul_assoc]))
  unfold cgrssSpreadParam
  exact max_le (by exact_mod_cast h2cap) ((mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans_eq
    (by dsimp only [cgrssSpreadCap, ell, lg]; push_cast; ring))
private theorem cgrssLayerCap_le_pow {t : Nat} (ht : 1 ≤ t) : cgrssLayerCap t ≤ 2 ^ (25 * cgrssLogT t) := by
  have hL := three_le_cgrssLogT t ht; have hlt : t + 2 < 2 ^ (cgrssLogT t - 1) := by
    have h := Nat.lt_pow_succ_log_self Nat.one_lt_two (t + 2)
    rwa [show (Nat.log 2 (t + 2)).succ = cgrssLogT t - 1 from by unfold cgrssLogT; omega] at h
  have hell_le : cgrssEll t ≤ 2 ^ (cgrssLogT t + 1) := by
    unfold cgrssEll; have hp : 2 * (t + 2) < 2 ^ cgrssLogT t := by
      rw [show cgrssLogT t = (cgrssLogT t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2]; omega
    have h8 : 8 ≤ 2 ^ cgrssLogT t := Nat.pow_le_pow_right Nat.zero_lt_two hL
    have hexp : 2 ^ (cgrssLogT t + 1) = 2 ^ cgrssLogT t + 2 ^ cgrssLogT t := (by rw [Nat.pow_succ, Nat.mul_two]); omega
  have hp3 : (cgrssEll t) ^ 3 ≤ 2 ^ (3 * cgrssLogT t + 3) :=
    (Nat.pow_le_pow_left hell_le 3).trans_eq (by rw [← Nat.pow_mul]; congr 1; omega)
  have hp2 : (cgrssLogT t) ^ 2 ≤ 2 ^ (2 * cgrssLogT t) :=
    (Nat.pow_le_pow_left (nat_le_two_pow _) 2).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
  rw [show cgrssLayerCap t = 4 * 34603008 ^ 2 * (cgrssEll t) ^ 3 * (cgrssLogT t) ^ 2 by
    unfold cgrssLayerCap cgrssSpreadCap; ring]
  exact ((Nat.mul_le_mul (Nat.mul_le_mul (by norm_num : 4 * 34603008 ^ 2 ≤ 2 ^ 53) hp3) hp2).trans_eq
    (by rw [← pow_add, ← pow_add])).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
private theorem cgrssPluckEps_budget {t : Nat} (ht : 1 ≤ t) :
    16 * 2 ^ t * (cgrssLayerCap t) ^ (2 * cgrssEll t) ≤ 2 ^ (64 * cgrssEll t * cgrssLogT t) := by
  have hL := three_le_cgrssLogT t ht; let ell := cgrssEll t; let lg := cgrssLogT t
  have ht4_eq : 16 * 2 ^ t = 2 ^ (t + 4) := by rw [show (16 : Nat) = 2 ^ 4 by rfl, ← pow_add, Nat.add_comm]
  have ht4_exp : t + 4 ≤ ell * lg :=
    (show t + 4 ≤ ell by unfold ell cgrssEll; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have ht4 : 16 * 2 ^ t ≤ 2 ^ (ell * lg) := ht4_eq.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two ht4_exp)
  have hpow2 : (cgrssLayerCap t) ^ (2 * ell) ≤ 2 ^ (50 * (ell * lg)) :=
    (Nat.pow_le_pow_left (cgrssLayerCap_le_pow ht) _).trans_eq
      (by rw [← Nat.pow_mul, show 25 * lg * (2 * ell) = 50 * (ell * lg) by
        rw [Nat.mul_assoc 25, Nat.mul_comm lg (2 * ell), ← Nat.mul_assoc, ← Nat.mul_assoc 25 2, Nat.mul_assoc 50]])
  exact ((Nat.mul_le_mul ht4 hpow2).trans_eq
    (by rw [← pow_add, show ell * lg + 50 * (ell * lg) = 51 * (ell * lg) by omega])).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by rw [Nat.mul_assoc 64]; exact Nat.mul_le_mul_right _ (by decide)))
private theorem cgrssEll_cube_budget (t : Nat) (ht : 1 ≤ t) :
    4 * (cgrssEll t + 1) ^ 3 * 2 ^ t ≤ 2 ^ (cgrssEll t + 1) := by
  induction t, ht using Nat.le_induction with
  | base => show 4 * (2 * 1 + 12 + 1) ^ 3 * 2 ^ 1 ≤ 2 ^ (2 * 1 + 12 + 1); decide | succ t ht ih =>
      have ha : 15 ≤ cgrssEll t + 1 := by unfold cgrssEll; omega
      have hstep : cgrssEll (t + 1) + 1 = (cgrssEll t + 1) + 2 := by unfold cgrssEll; omega
      have hcube : (cgrssEll (t + 1) + 1) ^ 3 ≤ 2 * (cgrssEll t + 1) ^ 3 := by
        set m := cgrssEll t + 1; have h1 : 15 * m ^ 2 ≤ m ^ 3 := (Nat.mul_le_mul_right (m ^ 2) ha).trans_eq (by ring)
        have h2 : 15 * m ≤ m ^ 2 := (Nat.mul_le_mul_right m ha).trans_eq (sq m).symm
        have hexp : (m + 2) ^ 3 = m ^ 3 + 6 * m ^ 2 + 12 * m + 8 := by ring
        rw [hstep, hexp]; omega
      rw [show 2 ^ (cgrssEll (t + 1) + 1) = 4 * 2 ^ (cgrssEll t + 1) by rw [hstep, Nat.pow_add]; ring,
        Nat.pow_succ 2 t]
      exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcube)).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left 4 ih)
/-- Layer-wise matching spread-free invariant: every member of `A` is a matching of size `≤ ℓ`, and every sub-matching
`J` of size `j` is contained in at most `K₀ ^ (b - j)` members of layer `b ≤ ℓ`. -/
def IsLayerMatchSpreadFree {n : Nat} (ℓ K₀ : Nat) (A : Finset (Finset (Fin n × Fin n))) : Prop :=
  (∀ M ∈ A, IsMatching M ∧ M.card ≤ ℓ) ∧
  ∀ b ≤ ℓ, ∀ J : Finset (Fin n × Fin n), (A.filter fun M => M.card = b ∧ J ⊆ M).card ≤ K₀ ^ (b - J.card)
-- Decidability of `IsLayerMatchSpreadFree`.
noncomputable instance instDecidableIsLayerMatchSpreadFree {n : Nat} (ℓ K₀ : Nat)
    (A : Finset (Finset (Fin n × Fin n))) : Decidable (IsLayerMatchSpreadFree ℓ K₀ A) :=
  Classical.propDecidable _
private theorem empty_isLayerMatchSpreadFree {n : Nat} (ℓ K₀ : Nat) :
    IsLayerMatchSpreadFree ℓ K₀ (∅ : Finset (Finset (Fin n × Fin n))) :=
  ⟨fun _ h => False.elim (notMem_empty _ h), fun _ _ _ => by simp⟩
private theorem singleton_empty_isLayerMatchSpreadFree {n : Nat} (ℓ K₀ : Nat) :
    IsLayerMatchSpreadFree ℓ K₀ ({∅} : Finset (Finset (Fin n × Fin n))) := by
  refine ⟨fun M hM => ?_, fun b _ J => ?_⟩
  · rw [Finset.mem_singleton.mp hM]
    exact ⟨⟨fun _ h => False.elim (notMem_empty _ h), fun _ h => False.elim (notMem_empty _ h)⟩, Nat.zero_le _⟩
  · by_cases h : J = ∅ ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩; exact (card_le_card (filter_subset _ _)).trans (by simp)
    · have h0 : ({∅} : Finset (Finset (Fin n × Fin n))).filter (fun M => M.card = b ∧ J ⊆ M) = ∅ := by
        ext M; simp only [mem_filter, Finset.mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl, hc, hs⟩; exact h ⟨subset_empty.mp hs, by simpa using hc.symm⟩
      rw [h0]; simp
private theorem geom_pow_sum_le (K₀ : Nat) (hK₀ : 2 ≤ K₀) (m : Nat) :
    (∑ b ∈ Finset.range (m + 1), K₀ ^ b) ≤ 2 * K₀ ^ m := by
  induction m with | zero => simp | succ m ih =>
      rw [sum_range_succ, Nat.pow_succ]
      calc (∑ b ∈ Finset.range (m + 1), K₀ ^ b) + K₀ ^ m * K₀ ≤ 2 * K₀ ^ m + K₀ ^ m * K₀ := Nat.add_le_add_right ih _
        _ ≤ K₀ * K₀ ^ m + K₀ ^ m * K₀ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hK₀) _
        _ = 2 * (K₀ ^ m * K₀) := by ring
private theorem singleton_edge_isLayerMatchSpreadFree {n : Nat} {ℓ K₀ : Nat}
    (hℓ : 1 ≤ ℓ) (hK₀ : 1 ≤ K₀) (e : Fin n × Fin n) :
    IsLayerMatchSpreadFree ℓ K₀ ({({e} : Finset (Fin n × Fin n))} : Finset (Finset (Fin n × Fin n))) := by
  refine ⟨fun M hM => ?_, fun _ _ _ => ?_⟩
  · rw [Finset.mem_singleton.mp hM]; refine ⟨⟨fun _ ha _ hb _ => ?_, fun _ ha _ hb _ => ?_⟩, by simpa using hℓ⟩ <;> ·
      simp only [Finset.mem_singleton] at ha hb; rw [ha, hb]
  · exact ((card_le_card (filter_subset _ _)).trans (by simp)).trans (Nat.pow_pos hK₀)
/-- Total cardinality bound for `IsLayerMatchSpreadFree`: `A.card ≤ 2 * K₀ ^ ℓ` for `2 ≤ K₀`. -/
theorem card_layerMatchSpreadFree_le {n ℓ K₀ : Nat} (hK₀ : 2 ≤ K₀)
    {A : Finset (Finset (Fin n × Fin n))} (hA : IsLayerMatchSpreadFree ℓ K₀ A) : A.card ≤ 2 * K₀ ^ ℓ := by
  have hpart : A ⊆ (Finset.range (ℓ + 1)).biUnion fun b => A.filter (fun M => M.card = b) := fun M hM =>
    mem_biUnion.mpr ⟨M.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hA.1 M hM).2), mem_filter.mpr ⟨hM, rfl⟩⟩
  have hb1 : A.card ≤ 2 * K₀ ^ ℓ := ((card_le_card hpart).trans (card_biUnion_le.trans (sum_le_sum fun b hb => by
      simpa using hA.2 b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) ∅))).trans (geom_pow_sum_le K₀ hK₀ ℓ)
  exact hb1
/-- **Layer-wise Matching Plucking:** Plucks `A₀` (`M.card ≤ cgrssEll t`) into `IsLayerMatchSpreadFree` family `A`
with zero false negatives on `permAssign` and `|Bad| ≤ |A₀| * cgrssPluckEps t * |allOddColorings n|`. -/
theorem layerwise_matching_pluck {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    ∀ (m : Nat) (A₀ : Finset (Finset (Fin n × Fin n))), A₀.card ≤ m → (∀ M ∈ A₀, IsMatching M ∧ M.card ≤ cgrssEll t) →
      ∃ (A : Finset (Finset (Fin n × Fin n))) (Bad : Finset (Fin (n * 2) → Bool)),
        Bad ⊆ allOddColorings n ∧ IsLayerMatchSpreadFree (cgrssEll t) (cgrssLayerCap t) A ∧
        (∀ z : Assignment (n * n), approxMatch A₀ z = true → approxMatch A z = true) ∧
        (∀ c ∈ allOddColorings n, c ∉ Bad →
          approxMatch A (oddCutBipAssign n c) = true → approxMatch A₀ (oddCutBipAssign n c) = true) ∧
        (Bad.card : ℝ) ≤ (A₀.card : ℝ) * cgrssPluckEps t * ((allOddColorings n).card : ℝ) := by
  intro m; induction m with
  | zero =>
      intro A₀ hm _; have hA0 : A₀ = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm); subst hA0
      exact ⟨∅, ∅, empty_subset _, empty_isLayerMatchSpreadFree _ _, fun _ h => h, fun _ _ _ h => h, by simp⟩
  | succ m ih =>
      classical
      intro A₀ hm hA₀; by_cases hSF : IsLayerMatchSpreadFree (cgrssEll t) (cgrssLayerCap t) A₀
      · exact ⟨A₀, ∅, empty_subset _, hSF, fun _ h => h, fun _ _ _ h => h,
          by simp; unfold cgrssPluckEps; positivity⟩
      · obtain ⟨b, hb, J, hbig_nat⟩ : ∃ b ≤ cgrssEll t, ∃ J : Finset (Fin n × Fin n),
            (cgrssLayerCap t) ^ (b - J.card) < (A₀.filter fun M => M.card = b ∧ J ⊆ M).card := by
          unfold IsLayerMatchSpreadFree at hSF; push Not at hSF; exact hSF hA₀
        let ℱ_J_orig := A₀.filter fun M => M.card = b ∧ J ⊆ M
        have hJb_lt : J.card < b := by
          by_contra hge; have hsub1 : ℱ_J_orig.card ≤ 1 := (card_le_card fun M hM => by
            have hf := mem_filter.mp hM; have := card_le_card hf.2.2
            exact Finset.mem_singleton.mpr (eq_of_subset_of_card_le hf.2.2 (by rw [hf.2.1]; omega)).symm).trans
              (by simp)
          rw [show b - J.card = 0 by omega, pow_zero] at hbig_nat; change 1 < ℱ_J_orig.card at hbig_nat; omega
        let w := b - J.card; have hw1 : 1 ≤ w := (by omega); have hwl : w ≤ cgrssEll t := by omega
        let ℱ_J := ℱ_J_orig.image (· \ J)
        have hFJ_card : ℱ_J.card = ℱ_J_orig.card := card_image_of_injOn fun _ h1 _ h2 heq => by
          rw [← sdiff_union_of_subset (mem_filter.mp h1).2.2, heq, sdiff_union_of_subset (mem_filter.mp h2).2.2]
        have hFJ_spec : ∀ M' ∈ ℱ_J, IsMatching M' ∧ M'.card = w := fun _ hM' => by
          obtain ⟨M, hM, rfl⟩ := mem_image.mp hM'; have hMf := mem_filter.mp hM
          exact ⟨isMatching_subset sdiff_subset (hA₀ M hMf.1).1, by rw [card_sdiff_of_subset hMf.2.2, hMf.2.1]⟩
        have hbase : 4 * (w : ℝ) * (cgrssSpreadParam w (cgrssPluckEps t)) ^ 2 ≤ (cgrssLayerCap t : ℝ) := by
          unfold cgrssLayerCap; push_cast
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hwl) (by norm_num))
            (pow_le_pow_left₀ (by unfold cgrssSpreadParam; positivity) (cgrssSpreadParam_le_spreadCap ht hw1 hwl) 2)
            (by positivity) (by positivity)
        have hbigR : (4 * (w : ℝ) * (cgrssSpreadParam w (cgrssPluckEps t)) ^ 2) ^ w < (ℱ_J.card : ℝ) :=
          lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hbase w) (hFJ_card ▸ by exact_mod_cast hbig_nat)
        have heps0 : 0 < cgrssPluckEps t := by unfold cgrssPluckEps; positivity
        have heps1 : cgrssPluckEps t ≤ 1 := by
          unfold cgrssPluckEps; exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
        obtain ⟨ℱ'_link, K', hF'sub, hF'_ge2, _, hK'lt, hK'sub, hBad0⟩ :=
          matching_sunflower_lemma hn hw1 ℱ_J hFJ_spec heps0 heps1 hbigR
        let ℱ' := ℱ'_link.image (J ∪ ·); let K := J ∪ K'; have hF'_sub_A₀ : ℱ' ⊆ A₀ := fun _ hM => by
          obtain ⟨M', hM', rfl⟩ := mem_image.mp hM; obtain ⟨M₀, hM₀, hM₀_eq⟩ := mem_image.mp (hF'sub hM')
          have hM₀' := mem_filter.mp hM₀; rw [← hM₀_eq, union_sdiff_of_subset hM₀'.2.2]; exact hM₀'.1
        have hF'_card : ℱ'.card = ℱ'_link.card := card_image_of_injOn fun _ h1 _ h2 heq => by
          obtain ⟨A₁, _, rfl⟩ := mem_image.mp (hF'sub h1); obtain ⟨A₂, _, rfl⟩ := mem_image.mp (hF'sub h2)
          rw [← union_sdiff_cancel_left (disjoint_sdiff_self_right : Disjoint J (A₁ \ J)), heq,
            union_sdiff_cancel_left disjoint_sdiff_self_right]
        obtain ⟨M₁, hM₁⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two (hF'_card ▸ hF'_ge2))
        have hK_sub_all : ∀ M ∈ ℱ', K ⊆ M := fun _ hM => by
          obtain ⟨M', hM', rfl⟩ := mem_image.mp hM
          exact union_subset Finset.subset_union_left ((hK'sub M' hM').trans Finset.subset_union_right)
        have hK_match : IsMatching K := isMatching_subset (hK_sub_all M₁ hM₁) (hA₀ M₁ (hF'_sub_A₀ hM₁)).1
        have hK_lt_b : K.card < b := by
          have := card_union_le J K'; exact Nat.lt_of_le_of_lt this (by dsimp [w] at hK'lt; omega)
        let A₁ := (A₀ \ ℱ') ∪ {K}; have hA₁_card : 1 + A₁.card ≤ A₀.card := by
          have := card_le_card hF'_sub_A₀; have hcu : A₁.card ≤ (A₀ \ ℱ').card + 1 :=
            (card_union_le (A₀ \ ℱ') {K}).trans_eq (by rw [card_singleton])
          have := card_sdiff_of_subset hF'_sub_A₀; omega
        obtain ⟨A, Bad₁, hBad₁_sub, hA_SF, hMono₁, hBack₁, hErr₁⟩ :=
          ih A₁ (by omega) fun M hM => (mem_union.mp hM).elim
            (fun h => hA₀ M (mem_sdiff.mp h).1) (fun h => (Finset.mem_singleton.mp h) ▸ ⟨hK_match, by omega⟩)
        let Bad₀ := (allOddColorings n).filter fun c =>
          matchInGraph K (oddCutBipAssign n c) = true ∧ ¬ ∃ M ∈ ℱ', matchInGraph M (oddCutBipAssign n c) = true
        have hBad₀_le : (Bad₀.card : ℝ) ≤ cgrssPluckEps t * ((allOddColorings n).card : ℝ) := by
          have hsub : Bad₀ ⊆ (allOddColorings n).filter fun c => matchInGraph K' (oddCutBipAssign n c) = true ∧
              ¬ ∃ M' ∈ ℱ'_link, matchInGraph M' (oddCutBipAssign n c) = true := fun _ hc => by
            have hc' := mem_filter.mp hc
            refine mem_filter.mpr ⟨hc'.1, (matchInGraph_oddCutBipAssign_iff _ _).mpr fun e heK' =>
              (matchInGraph_oddCutBipAssign_iff _ _).mp hc'.2.1 e (mem_union_right J heK'), fun ⟨M', hM', hM'g⟩ =>
              hc'.2.2 ⟨J ∪ M', mem_image.mpr ⟨M', hM', rfl⟩, (matchInGraph_oddCutBipAssign_iff _ _).mpr fun e heJM =>
                (mem_union.mp heJM).elim (fun h => (matchInGraph_oddCutBipAssign_iff K _).mp hc'.2.1 e
                  (mem_union_left K' h)) ((matchInGraph_oddCutBipAssign_iff M' _).mp hM'g e)⟩⟩
          exact (by exact_mod_cast card_le_card hsub : (Bad₀.card : ℝ) ≤ _).trans hBad0
        refine ⟨A, Bad₀ ∪ Bad₁, union_subset (filter_subset _ _) hBad₁_sub, hA_SF, fun z hz => ?_,
          fun c hcO hcN hAc => ?_, ((by exact_mod_cast card_union_le Bad₀ Bad₁ : ((Bad₀ ∪ Bad₁).card : ℝ) ≤ _).trans
            ((add_le_add hBad₀_le hErr₁).trans_eq (by ring))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hA₁_card : (1 + A₁.card : ℝ) ≤ A₀.card) heps0.le) (Nat.cast_nonneg _))⟩
        · apply hMono₁; obtain ⟨M, hMA₀, hMz⟩ := of_decide_eq_true hz; by_cases hMF' : M ∈ ℱ'
          · exact decide_eq_true ⟨K, mem_union_right _ (mem_singleton_self _),
              decide_eq_true fun e heK => of_decide_eq_true hMz e (hK_sub_all M hMF' heK)⟩
          · exact decide_eq_true ⟨M, mem_union_left _ (mem_sdiff.mpr ⟨hMA₀, hMF'⟩), hMz⟩
        · obtain ⟨M, hMA₁, hMc⟩ := of_decide_eq_true (hBack₁ c hcO (fun h => hcN (mem_union_right _ h)) hAc)
          rcases mem_union.mp hMA₁ with h | h; · exact decide_eq_true ⟨M, (mem_sdiff.mp h).1, hMc⟩
          · rw [Finset.mem_singleton.mp h] at hMc; by_contra hA₀f
            exact hcN (mem_union_left _ (mem_filter.mpr ⟨hcO, hMc,
              fun ⟨M₂, hM₂F', hM₂g⟩ => hA₀f (decide_eq_true ⟨M₂, hF'_sub_A₀ hM₂F', hM₂g⟩)⟩))
/-- **CGRSS `(a, b, j)` `AND`-Discard Permutations Bound:** Layer-wise spread-free `A, B` satisfy
`ErrPerm.card * 2 ^ (ℓ + 1) ≤ (ℓ + 1) ^ 3 * n!`. -/
theorem matching_and_discard_error_le {n ℓ K₀ : Nat} (hK₀ : 2 ≤ K₀) (hℓn : 4 * ℓ ≤ n)
    (hKn : 8 * K₀ ≤ n) {A B : Finset (Finset (Fin n × Fin n))}
    (hA : IsLayerMatchSpreadFree ℓ K₀ A) (hB : IsLayerMatchSpreadFree ℓ K₀ B) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => ∃ M₁ ∈ A, ∃ M₂ ∈ B, IsMatching (M₁ ∪ M₂) ∧ ℓ + 1 ≤ (M₁ ∪ M₂).card ∧
        matchInGraph (M₁ ∪ M₂) (permAssign n σ) = true).card * 2 ^ (ℓ + 1) ≤ (ℓ + 1) ^ 3 * n.factorial := by
  classical
  let Disc := univ.filter fun σ : Equiv.Perm (Fin n) => ∃ M₁ ∈ A, ∃ M₂ ∈ B,
    IsMatching (M₁ ∪ M₂) ∧ ℓ + 1 ≤ (M₁ ∪ M₂).card ∧ matchInGraph (M₁ ∪ M₂) (permAssign n σ) = true
  let Triples := Finset.range (ℓ + 1) ×ˢ (Finset.range (ℓ + 1) ×ˢ Finset.range (ℓ + 1))
  let pairsOf (a b j : Nat) := (A.filter fun M => M.card = a).biUnion fun M₁ =>
    (M₁.powersetCard j).biUnion fun J => (B.filter fun M₂ => M₂.card = b ∧ M₁ ∩ M₂ = J).image (M₁ ∪ ·)
  let block (abj : Nat × (Nat × Nat)) :=
    ((pairsOf abj.1 abj.2.1 abj.2.2).filter fun U => IsMatching U ∧ ℓ + 1 ≤ U.card).biUnion fun U =>
      univ.filter fun σ : Equiv.Perm (Fin n) => matchInGraph U (permAssign n σ) = true
  have hcover : Disc ⊆ Triples.biUnion block := fun _ hσ => by
    obtain ⟨M₁, hM₁A, M₂, hM₂B, hUmatch, hUge, hUperm⟩ := (mem_filter.mp hσ).2
    exact mem_biUnion.mpr ⟨(M₁.card, (M₂.card, (M₁ ∩ M₂).card)), mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hA.1 M₁ hM₁A).2), mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB.1 M₂ hM₂B).2),
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans (hA.1 M₁ hM₁A).2))⟩⟩,
      mem_biUnion.mpr ⟨M₁ ∪ M₂, mem_filter.mpr ⟨mem_biUnion.mpr ⟨M₁, mem_filter.mpr ⟨hM₁A, rfl⟩, mem_biUnion.mpr
        ⟨M₁ ∩ M₂, mem_powersetCard.mpr ⟨inter_subset_left, rfl⟩, mem_image.mpr ⟨M₂, mem_filter.mpr ⟨hM₂B, rfl, rfl⟩,
          rfl⟩⟩⟩, hUmatch, hUge⟩, mem_filter.mpr ⟨mem_univ _, hUperm⟩⟩⟩
  have hblock_le : ∀ abj ∈ Triples, (block abj).card * 2 ^ (ℓ + 1) ≤ n.factorial := fun ⟨a, b, j⟩ habj => by
    have ha : a ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_product.mp habj).1)
    have hb : b ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_product.mp (mem_product.mp habj).2).1)
    let goodPairs := (pairsOf a b j).filter fun U => IsMatching U ∧ ℓ + 1 ≤ U.card
    have hcard_each : ∀ U ∈ goodPairs, (univ.filter fun σ : Equiv.Perm (Fin n) =>
        matchInGraph U (permAssign n σ) = true).card * 2 ^ (ℓ + 1) ≤ (n - (a + b - j)).factorial * 2 ^ (ℓ + 1) :=
      fun _ hU => by
        have hUf := mem_filter.mp hU; obtain ⟨M₁, hM₁, hM₁r⟩ := mem_biUnion.mp hUf.1
        obtain ⟨J, hJ, hJr⟩ := mem_biUnion.mp hM₁r; obtain ⟨M₂, hM₂, rfl⟩ := mem_image.mp hJr
        have hM₂f := mem_filter.mp hM₂; have hsum := Finset.card_union_add_card_inter M₁ M₂
        rw [(mem_filter.mp hM₁).2, hM₂f.2.1, hM₂f.2.2, (mem_powersetCard.mp hJ).2] at hsum
        rw [card_perm_containing_matching hUf.2.1, show (M₁ ∪ M₂).card = a + b - j by omega]
    have hpairs_le : goodPairs.card ≤ 2 ^ a * K₀ ^ (a + b - j) := by
      by_cases hjb : j ≤ b
      · have hs1 : goodPairs.card ≤ ∑ M₁ ∈ A.filter (·.card = a), ∑ _J ∈ M₁.powersetCard j, K₀ ^ (b - j) :=
          (card_le_card (filter_subset _ _)).trans (card_biUnion_le.trans (sum_le_sum fun M₁ _ =>
            card_biUnion_le.trans (sum_le_sum fun J hJ => card_image_le.trans ((card_le_card fun _ hM₂ => by
              have h := mem_filter.mp hM₂; exact mem_filter.mpr ⟨h.1, h.2.1, h.2.2 ▸ inter_subset_right⟩).trans
              ((mem_powersetCard.mp hJ).2 ▸ hB.2 b hb J)))))
        have hs2 : (∑ M₁ ∈ A.filter (·.card = a), ∑ _J ∈ M₁.powersetCard j, K₀ ^ (b - j)) ≤
            ∑ _M₁ ∈ A.filter (·.card = a), (2 ^ a * K₀ ^ (b - j)) := sum_le_sum fun M₁ hM₁ => by
          rw [sum_const, smul_eq_mul, card_powersetCard, (mem_filter.mp hM₁).2]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow a j)
        have hs3 : (∑ _M₁ ∈ A.filter (·.card = a), (2 ^ a * K₀ ^ (b - j))) ≤ K₀ ^ a * (2 ^ a * K₀ ^ (b - j)) := by
          rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by simpa using hA.2 a ha ∅)
        exact (hs1.trans (hs2.trans hs3)).trans_eq (by rw [← mul_assoc, mul_comm (K₀ ^ a), mul_assoc, ← pow_add,
          show a + (b - j) = a + b - j by omega])
      · have hemp : goodPairs = ∅ := by
          ext _; simp only [goodPairs, pairsOf, mem_filter, mem_biUnion, mem_powersetCard, mem_image, notMem_empty,
            iff_false]; rintro ⟨⟨_, _, ⟨J, ⟨_, hJc⟩, ⟨M₂, hM₂, _⟩⟩⟩, _, _⟩
          have := card_le_card (hM₂.2.2 ▸ inter_subset_right : J ⊆ M₂); have := hM₂.2.1; omega
        rw [hemp]; simp
    by_cases hgood_ne : goodPairs.Nonempty
    · obtain ⟨U₀, hU₀⟩ := hgood_ne; have hU₀f := mem_filter.mp hU₀
      obtain ⟨M₁₀, hM₁₀, hM₁₀r⟩ := mem_biUnion.mp hU₀f.1; obtain ⟨J₀, hJ₀, hJ₀r⟩ := mem_biUnion.mp hM₁₀r
      obtain ⟨M₂₀, hM₂₀, hU₀_eq⟩ := mem_image.mp hJ₀r; have hM₁₀c := (mem_filter.mp hM₁₀).2
      have hM₂₀f := mem_filter.mp hM₂₀; have hJ₀c := (mem_powersetCard.mp hJ₀).2
      have := Finset.card_union_add_card_inter M₁₀ M₂₀; rw [hU₀_eq, hM₁₀c, hM₂₀f.2.1, hM₂₀f.2.2, hJ₀c] at this
      let s := a + b - j; have hsl : ℓ + 1 ≤ s := (by dsimp only [s]; omega); have ha_le_s : a ≤ s := by
        have := hJ₀c ▸ hM₁₀c ▸ card_le_card (mem_powersetCard.mp hJ₀).1
        have := hJ₀c ▸ hM₂₀f.2.1 ▸ card_le_card (hM₂₀f.2.2 ▸ inter_subset_right); dsimp only [s]; omega
      have hs2l : s ≤ 2 * ℓ := (by dsimp only [s]; omega); have hsn : s ≤ n := (by omega)
      have hpow4 : 2 ^ s * (2 ^ a * K₀ ^ s) ≤ (n - s + 1) ^ s :=
        ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two ha_le_s))).trans_eq
          (by rw [← mul_pow, ← mul_pow])).trans (Nat.pow_le_pow_left (by omega) s)
      have hb1 := (Nat.mul_le_mul_right _ card_biUnion_le).trans ((sum_mul _ _ _).le.trans (sum_le_sum hcard_each))
      have hb2 : (∑ _U ∈ goodPairs, (n - s).factorial * 2 ^ (ℓ + 1)) ≤
          (n - s).factorial * (2 ^ s * (2 ^ a * K₀ ^ s)) := by
        rw [sum_const, smul_eq_mul]
        exact (Nat.mul_le_mul hpairs_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hsl))).trans_eq
          (by ring)
      exact hb1.trans (hb2.trans ((Nat.mul_le_mul_left _ hpow4).trans (factorial_mul_pow_le_factorial hsn)))
    · rw [not_nonempty_iff_eq_empty] at hgood_ne
      change (goodPairs.biUnion _).card * 2 ^ (ℓ + 1) ≤ n.factorial; rw [hgood_ne]; simp
  exact ((Nat.mul_le_mul_right _ (card_le_card hcover)).trans ((Nat.mul_le_mul_right _ card_biUnion_le).trans_eq
    (sum_mul _ _ _))).trans ((sum_le_sum hblock_le).trans_eq (by
      dsimp only [Triples]; rw [sum_const, smul_eq_mul, card_product, card_product, card_range]; ring))
private def approxOfWire {n : Nat} (apx : List (Finset (Finset (Fin n × Fin n)))) :
    MonoWire (n * n) → Finset (Finset (Fin n × Fin n))
  | .const false => ∅ | .const true => {∅} | .var e => {{(bipLeft e, bipRight e)}} | .gate idx => apx.getD idx ∅
private theorem approxOfWire_spreadFree {n ℓ K₀ : Nat} (hℓ : 1 ≤ ℓ) (hK₀ : 1 ≤ K₀)
    {apx : List (Finset (Finset (Fin n × Fin n)))} (hapx : ∀ fam ∈ apx, IsLayerMatchSpreadFree ℓ K₀ fam)
    (w : MonoWire (n * n)) : IsLayerMatchSpreadFree ℓ K₀ (approxOfWire apx w) := by
  cases w with
  | const b => cases b; exact empty_isLayerMatchSpreadFree _ _; exact singleton_empty_isLayerMatchSpreadFree _ _
  | var e => exact singleton_edge_isLayerMatchSpreadFree hℓ hK₀ (bipLeft e, bipRight e) | gate idx =>
      by_cases hlt : idx < apx.length
      · rw [approxOfWire, getD_eq_getElem?_getD, getElem?_eq_getElem hlt, Option.getD_some]
        exact hapx apx[idx] (getElem_mem hlt)
      · rw [approxOfWire, getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
        exact empty_isLayerMatchSpreadFree _ _
private theorem approxMatch_approxOfWire_const_var {n : Nat} (apx : List (Finset (Finset (Fin n × Fin n)))) :
    (∀ b z, approxMatch (approxOfWire apx (.const b)) z = b) ∧
    (∀ e z, approxMatch (approxOfWire apx (.var e)) z = z e) :=
  ⟨fun b z => by
    cases b
    · apply Bool.eq_false_iff.mpr; intro h; obtain ⟨_, hM, _⟩ := of_decide_eq_true h; exact notMem_empty _ hM
    · exact decide_eq_true ⟨∅, mem_singleton_self _, decide_eq_true (fun _ h => nomatch h)⟩,
   fun e z => Bool.eq_iff_iff.mpr ⟨fun h => by
     obtain ⟨M, hM, hMz⟩ := of_decide_eq_true h; rw [Finset.mem_singleton.mp hM] at hMz
     have he := of_decide_eq_true hMz _ (mem_singleton_self _); rwa [bipIdx_left_right] at he,
     fun hz => decide_eq_true ⟨{(bipLeft e, bipRight e)}, mem_singleton_self _,
       decide_eq_true (fun _ h => by rw [Finset.mem_singleton.mp h, bipIdx_left_right]; exact hz)⟩⟩⟩
private theorem approxMatch_empty_mem {n : Nat} {A : Finset (Finset (Fin n × Fin n))}
    (h0 : ∅ ∈ A) (z : Assignment (n * n)) : approxMatch A z = true :=
  decide_eq_true ⟨∅, h0, decide_eq_true (fun _ h => nomatch h)⟩
private theorem perm_approxMatch_union_discard {n ℓ : Nat} (A : Finset (Finset (Fin n × Fin n)))
    (h0 : ∅ ∉ A) (hA : ∀ M ∈ A, IsMatching M ∧ M.card ≤ ℓ) {K₀ : Nat}
    (hSF : IsLayerMatchSpreadFree ℓ K₀ A) (hℓn : 4 * ℓ ≤ n) (hKn : 8 * K₀ ≤ n) :
    3 * (univ.filter fun σ : Equiv.Perm (Fin n) => approxMatch A (permAssign n σ) = true).card ≤ n.factorial := by
  classical
  let Sat := univ.filter fun σ : Equiv.Perm (Fin n) => approxMatch A (permAssign n σ) = true
  have hsum_sat : Sat.card ≤ ∑ M ∈ A, (n - M.card).factorial := by
    have hcov : Sat ⊆ A.biUnion fun M => univ.filter fun σ : Equiv.Perm (Fin n) =>
        matchInGraph M (permAssign n σ) = true := fun _ hσ => by
      obtain ⟨M, hMA, hM⟩ := of_decide_eq_true (mem_filter.mp hσ).2
      exact mem_biUnion.mpr ⟨M, hMA, mem_filter.mpr ⟨mem_univ _, hM⟩⟩
    exact (card_le_card hcov).trans
      (card_biUnion_le.trans_eq (sum_congr rfl fun M hM => card_perm_containing_matching (hA M hM).1))
  let layerSum (w : Nat) : Nat := ∑ M ∈ A.filter (fun M => M.card = w), (n - M.card).factorial
  have hterm_w w (hw : w ∈ Finset.Icc 1 ℓ) : layerSum w * 4 ^ w ≤ n.factorial := by
    have hwl := (mem_Icc.mp hw).2
    have h0 : layerSum w * 4 ^ w = (A.filter (·.card = w)).card * ((n - w).factorial * 4 ^ w) := by
      dsimp only [layerSum]; rw [sum_congr rfl fun _ hM => by rw [(mem_filter.mp hM).2], sum_const, smul_eq_mul]; ring
    have h1 : (A.filter (·.card = w)).card * ((n - w).factorial * 4 ^ w) ≤ K₀ ^ w * ((n - w).factorial * 4 ^ w) :=
      Nat.mul_le_mul_right _ (by simpa using hSF.2 w hwl ∅)
    have h2 : K₀ ^ w * ((n - w).factorial * 4 ^ w) ≤ (n - w).factorial * (n - w + 1) ^ w := by
      rw [mul_comm (K₀ ^ w), mul_assoc, ← Nat.mul_pow, mul_comm 4 K₀]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) w)
    exact (h0.trans_le (h1.trans h2)).trans (factorial_mul_pow_le_factorial (by omega))
  have hgeom : (∑ w ∈ Finset.Icc 1 ℓ, (1 / 4 : ℝ) ^ w) ≤ 1 / 3 := by
    have hsub : ∀ k, (∑ w ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ w) + (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 1 / 3 := fun k => by
      induction k with | zero => norm_num | succ r ihr =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by ext x; simp; omega,
          Finset.sum_insert (by simp), pow_succ]
        exact ihr.trans_eq' (by ring)
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hsub ℓ)
  have hQ_bound : (∑ w ∈ Finset.Icc 1 ℓ, layerSum w) * 3 ≤ n.factorial := by
    have htermR w (hw : w ∈ Finset.Icc 1 ℓ) : (layerSum w : ℝ) ≤ (n.factorial : ℝ) * (1 / 4 : ℝ) ^ w := by
      rw [one_div, inv_pow]; exact (le_mul_inv_iff₀ (by positivity)).mpr (by exact_mod_cast hterm_w w hw)
    have hsumR := (sum_le_sum htermR).trans ((mul_sum (Finset.Icc 1 ℓ) (fun w => (1 / 4 : ℝ) ^ w)
      (n.factorial : ℝ)).symm.le.trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)))
    have h3 : (((∑ w ∈ Finset.Icc 1 ℓ, layerSum w) * 3 : Nat) : ℝ) ≤ n.factorial := by
      push_cast; exact (mul_le_mul_of_nonneg_right hsumR (by norm_num)).trans_eq
        (by rw [mul_assoc, show (1 / 3 : ℝ) * 3 = 1 by norm_num, mul_one])
    exact_mod_cast h3
  have hsum_le : ∑ M ∈ A, (n - M.card).factorial = ∑ w ∈ Finset.Icc 1 ℓ, layerSum w := by
    have heq : (Finset.Icc 1 ℓ).biUnion (fun w => A.filter (·.card = w)) = A := by
      ext M; simp only [mem_biUnion, mem_Icc, mem_filter]
      exact ⟨fun ⟨_, _, hM, _⟩ => hM, fun hM => ⟨M.card, ⟨Nat.pos_of_ne_zero fun h =>
        h0 (card_eq_zero.mp h ▸ hM), (hA M hM).2⟩, hM, rfl⟩⟩
    conv_lhs => rw [← heq]
    exact sum_biUnion fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  rw [hsum_le] at hsum_sat; rw [mul_comm]; exact (Nat.mul_le_mul_right 3 hsum_sat).trans hQ_bound
private theorem one_le_cgrssEll (t : Nat) : 1 ≤ cgrssEll t := by unfold cgrssEll; omega
private theorem one_le_cgrssLogT (t : Nat) : 1 ≤ cgrssLogT t := by unfold cgrssLogT; omega
private theorem two_le_cgrssSpreadCap (t : Nat) : 2 ≤ cgrssSpreadCap t := by
  have h1 := one_le_cgrssEll t; have h2 := one_le_cgrssLogT t; unfold cgrssSpreadCap
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2)
private theorem two_le_cgrssLayerCap (t : Nat) : 2 ≤ cgrssLayerCap t := by
  have h1 := one_le_cgrssEll t
  have h2 : 1 ≤ (cgrssSpreadCap t) ^ 2 := Nat.pow_pos (by have := two_le_cgrssSpreadCap t; omega)
  unfold cgrssLayerCap; exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2)
private theorem four_ell_le_cgrssVertexThreshold (t : Nat) : 4 * cgrssEll t ≤ cgrssVertexThreshold t := by
  have h2 : 1 ≤ (cgrssSpreadCap t) ^ 2 := Nat.pow_pos (by have := two_le_cgrssSpreadCap t; omega)
  unfold cgrssVertexThreshold cgrssLayerCap; have := Nat.le_mul_of_pos_right (4 * cgrssEll t) h2; omega
private theorem one_le_cgrssVertexThreshold (t : Nat) : 1 ≤ cgrssVertexThreshold t := by
  have := one_le_cgrssEll t; have := four_ell_le_cgrssVertexThreshold t; omega
private theorem prefix_mono_lt {n : Nat} {gs : List (MonoGate (n * n))} {k i : Nat} (hk : k < gs.length)
    (hik : i < k) {apx : List (Finset (Finset (Fin n × Fin n)))} (hlen : apx.length = k)
    (Anew : Finset (Finset (Fin n × Fin n))) (z : Assignment (n * n)) : (apx ++ [Anew]).getD i ∅ = apx.getD i ∅ ∧
    (evalMonoGates z (gs.take (k + 1)) []).getD i false = (evalMonoGates z (gs.take k) []).getD i false := by
  have hiApx : i < apx.length := hlen ▸ hik
  have hTake : gs.take (k + 1) = gs.take k ++ [gs[k]'hk] := List.take_succ_eq_append_getElem hk
  have hTakelen : (gs.take k).length = k := length_take_of_le (le_of_lt hk)
  have hiPre : i < (evalMonoGates z (gs.take k) []).length := by
    rw [evalMonoGates_length, length_nil, Nat.zero_add, hTakelen]; exact hik
  exact ⟨by simp only [getD_eq_getElem?_getD, List.getElem?_append_left hiApx],
    by rw [hTake, evalMonoGates_append]; simp only [getD_eq_getElem?_getD]
       rw [evalMonoGates_getElem?_prefix _ [gs[k]'hk] _ i hiPre]⟩
private theorem errOdd_union_step {n t k : Nat} {ErrOdd BadNew : Finset (Fin (n * 2) → Bool)}
    {A₀ : Finset (Finset (Fin n × Fin n))}
    (hOddB : (ErrOdd.card : ℝ) ≤ (k : ℝ) * 4 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) *
      cgrssPluckEps t * ((allOddColorings n).card : ℝ))
    (hErrNew : (BadNew.card : ℝ) ≤ (A₀.card : ℝ) * cgrssPluckEps t * ((allOddColorings n).card : ℝ))
    (hA₀ : A₀.card ≤ 4 * (cgrssLayerCap t) ^ (2 * cgrssEll t)) :
    ((ErrOdd ∪ BadNew).card : ℝ) ≤ ((k + 1 : Nat) : ℝ) * 4 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) *
      cgrssPluckEps t * ((allOddColorings n).card : ℝ) := by
  have heps : 0 ≤ cgrssPluckEps t := by unfold cgrssPluckEps; positivity
  have hA₀R : (A₀.card : ℝ) ≤ 4 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) := by exact_mod_cast hA₀
  have hBad' := hErrNew.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₀R heps) (Nat.cast_nonneg _))
  exact ((by exact_mod_cast card_union_le ErrOdd BadNew : ((ErrOdd ∪ BadNew).card : ℝ) ≤ _).trans
    (add_le_add hOddB hBad')).trans_eq (by push_cast; ring)
private abbrev PrefixApproxInv {n t : Nat} (C : MonotoneCircuit (n * n)) (k : Nat)
    (apx : List (Finset (Finset (Fin n × Fin n)))) (ErrPerm : Finset (Equiv.Perm (Fin n)))
    (ErrOdd : Finset (Fin (n * 2) → Bool)) : Prop :=
  apx.length = k ∧ ErrOdd ⊆ allOddColorings n ∧
  (∀ fam ∈ apx, IsLayerMatchSpreadFree (cgrssEll t) (cgrssLayerCap t) fam) ∧
  ErrPerm.card * 2 ^ (cgrssEll t + 1) ≤ k * (cgrssEll t + 1) ^ 3 * n.factorial ∧
  (ErrOdd.card : ℝ) ≤ (k : ℝ) * 4 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) *
    cgrssPluckEps t * ((allOddColorings n).card : ℝ) ∧
  (∀ i < k, ∀ (σ : Equiv.Perm (Fin n)), σ ∉ ErrPerm →
    (evalMonoGates (permAssign n σ) (C.gates.take k) []).getD i false = true →
    approxMatch (apx.getD i ∅) (permAssign n σ) = true) ∧
  (∀ i < k, ∀ (c : Fin (n * 2) → Bool), c ∈ allOddColorings n → c ∉ ErrOdd →
    approxMatch (apx.getD i ∅) (oddCutBipAssign n c) = true →
    (evalMonoGates (oddCutBipAssign n c) (C.gates.take k) []).getD i false = true)
private theorem prefix_circuit_approx_gate_step {n t k : Nat} (C : MonotoneCircuit (n * n))
    (hkl : k < C.gates.length) {apx : List (Finset (Finset (Fin n × Fin n)))}
    {ErrPerm DiscNew : Finset (Equiv.Perm (Fin n))} {ErrOdd BadNew : Finset (Fin (n * 2) → Bool)}
    {Anew A₀ : Finset (Finset (Fin n × Fin n))}
    (hInv : PrefixApproxInv (t := t) C k apx ErrPerm ErrOdd) (hBadSub : BadNew ⊆ allOddColorings n)
    (hAnewSF : IsLayerMatchSpreadFree (cgrssEll t) (cgrssLayerCap t) Anew)
    (hDiscB : (ErrPerm ∪ DiscNew).card * 2 ^ (cgrssEll t + 1) ≤ (k + 1) * (cgrssEll t + 1) ^ 3 * n.factorial)
    (hErrNew : (BadNew.card : ℝ) ≤ (A₀.card : ℝ) * cgrssPluckEps t * ((allOddColorings n).card : ℝ))
    (hA₀_card : A₀.card ≤ 4 * (cgrssLayerCap t) ^ (2 * cgrssEll t))
    (hStepFwd : ∀ σ ∉ ErrPerm ∪ DiscNew, (C.gates[k]'hkl).eval (permAssign n σ)
      (evalMonoGates (permAssign n σ) (C.gates.take k) []) = true → approxMatch Anew (permAssign n σ) = true)
    (hStepBwd : ∀ c ∈ allOddColorings n, c ∉ ErrOdd ∪ BadNew → approxMatch Anew (oddCutBipAssign n c) = true →
      (C.gates[k]'hkl).eval (oddCutBipAssign n c) (evalMonoGates (oddCutBipAssign n c) (C.gates.take k) []) = true) :
    PrefixApproxInv (t := t) C (k + 1) (apx ++ [Anew]) (ErrPerm ∪ DiscNew) (ErrOdd ∪ BadNew) := by
  obtain ⟨hlen, hErrOddSub, hSF, _, hOddB, hFwd, hBwd⟩ := hInv; have hapx_k : (apx ++ [Anew]).getD k ∅ = Anew := by
    rw [getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hsnoc z : (evalMonoGates z (C.gates.take (k + 1)) []).getD k false =
      (C.gates[k]'hkl).eval z (evalMonoGates z (C.gates.take k) []) := by
    rw [List.take_succ_eq_append_getElem hkl]
    simpa [length_take_of_le hkl.le] using evalMonoGates_snoc_getD z (C.gates.take k) (C.gates[k]'hkl)
  refine ⟨by rw [length_append, hlen, length_singleton], union_subset hErrOddSub hBadSub,
    fun _ h => (mem_append.mp h).elim (hSF _) (fun h1 => (List.mem_singleton.mp h1) ▸ hAnewSF),
    hDiscB, errOdd_union_step hOddB hErrNew hA₀_card, fun i hi σ hσ hv => ?_, fun i hi c hc hcN hv => ?_⟩
  · by_cases hik : i < k
    · obtain ⟨ha, hb⟩ := prefix_mono_lt hkl hik hlen Anew (permAssign n σ)
      rw [ha]; rw [hb] at hv; exact hFwd i hik σ (fun h => hσ (mem_union_left _ h)) hv
    · obtain rfl : i = k := by omega
      rw [hapx_k]; rw [hsnoc] at hv; exact hStepFwd σ hσ hv
  · by_cases hik : i < k
    · obtain ⟨ha, hb⟩ := prefix_mono_lt hkl hik hlen Anew (oddCutBipAssign n c)
      rw [ha] at hv; rw [hb]; exact hBwd i hik c hc (fun h => hcN (mem_union_left _ h)) hv
    · obtain rfl : i = k := by omega
      rw [hapx_k] at hv; rw [hsnoc]; exact hStepBwd c hc hcN hv
private theorem prefix_circuit_approx {n t : Nat} (ht : 1 ≤ t) (hn : cgrssVertexThreshold t ≤ n)
    (C : MonotoneCircuit (n * n)) (hC : C.WellFormed) :
    ∀ k ≤ C.gates.length, ∃ apx ErrPerm ErrOdd, PrefixApproxInv (t := t) C k apx ErrPerm ErrOdd := by
  classical
  have hn1 := (one_le_cgrssVertexThreshold t).trans hn; have hell1 := one_le_cgrssEll t
  have hK₀2 := two_le_cgrssLayerCap t; have hK₀1 : 1 ≤ cgrssLayerCap t := Nat.le_of_lt hK₀2
  have h4ln := (four_ell_le_cgrssVertexThreshold t).trans hn; have hKn : 8 * cgrssLayerCap t ≤ n := hn
  intro k; induction k with
  | zero => intro _; exact ⟨[], ∅, ∅, rfl, empty_subset _, fun _ h => False.elim (not_mem_nil h),
      by simp, by simp, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
      intro hk; have hkl : k < C.gates.length := hk; obtain ⟨apx, ErrPerm, ErrOdd, hInv⟩ := ih (Nat.le_of_lt hkl)
      have hgv := hC.2 k hkl; have hcv := approxMatch_approxOfWire_const_var apx
      have hWireEval (w : MonoWire (n * n)) (hw : w.valid k = true) :
          (∀ σ ∉ ErrPerm, w.eval (permAssign n σ) (evalMonoGates (permAssign n σ) (C.gates.take k) []) = true →
            approxMatch (approxOfWire apx w) (permAssign n σ) = true) ∧
          (∀ c ∈ allOddColorings n, c ∉ ErrOdd → approxMatch (approxOfWire apx w) (oddCutBipAssign n c) = true →
            w.eval (oddCutBipAssign n c) (evalMonoGates (oddCutBipAssign n c) (C.gates.take k) []) = true) := by
        cases w with
        | const b => exact ⟨fun _ _ h => by simpa [MonoWire.eval, hcv.1 b] using h,
            fun _ _ _ h => by simpa [MonoWire.eval, hcv.1 b] using h⟩
        | var e => exact ⟨fun _ _ h => by simpa [MonoWire.eval, hcv.2 e] using h,
            fun _ _ _ h => by simpa [MonoWire.eval, hcv.2 e] using h⟩
        | gate idx => exact ⟨fun σ => hInv.2.2.2.2.2.1 idx (of_decide_eq_true hw) σ,
            fun c => hInv.2.2.2.2.2.2 idx (of_decide_eq_true hw) c⟩
      cases hg : C.gates[k]'hkl with
      | or l r =>
          rw [hg] at hgv; obtain ⟨hlv, hrv⟩ := Bool.and_eq_true_iff.mp hgv
          let Al := approxOfWire apx l; let Ar := approxOfWire apx r; let A₀ := Al ∪ Ar
          have hAl := approxOfWire_spreadFree hell1 hK₀1 hInv.2.2.1 l
          have hAr := approxOfWire_spreadFree hell1 hK₀1 hInv.2.2.1 r
          have hA₀_card : A₀.card ≤ 4 * (cgrssLayerCap t) ^ (2 * cgrssEll t) := by
            have h1 := card_layerMatchSpreadFree_le hK₀2 hAl; have h2 := card_layerMatchSpreadFree_le hK₀2 hAr
            have h3 := Nat.pow_le_pow_right hK₀1 (Nat.le_mul_of_pos_left (cgrssEll t) Nat.zero_lt_two)
            have hu := card_union_le Al Ar; dsimp only [A₀, Al, Ar] at hu h1 h2 ⊢; omega
          obtain ⟨Anew, BadNew, hBadSub, hAnewSF, hMonoNew, hBackNew, hErrNew⟩ :=
            layerwise_matching_pluck hn1 ht A₀.card A₀ le_rfl fun M hM => (mem_union.mp hM).elim (hAl.1 M) (hAr.1 M)
          refine ⟨_, _, _, prefix_circuit_approx_gate_step (DiscNew := ∅) C hkl hInv hBadSub hAnewSF (by
            rw [Finset.union_empty]; exact hInv.2.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.le_succ k)))) hErrNew hA₀_card ?_ ?_⟩
          · intro σ hσ hv; rw [hg] at hv; dsimp only [MonoGate.eval] at hv
            have hσP : σ ∉ ErrPerm := fun h => hσ (mem_union_left _ h)
            apply hMonoNew; rcases (Bool.or_eq_true _ _).mp hv with hl | hr
            · obtain ⟨M, hM, hMg⟩ := of_decide_eq_true ((hWireEval l hlv).1 σ hσP hl)
              exact decide_eq_true ⟨M, mem_union_left _ hM, hMg⟩
            · obtain ⟨M, hM, hMg⟩ := of_decide_eq_true ((hWireEval r hrv).1 σ hσP hr)
              exact decide_eq_true ⟨M, mem_union_right _ hM, hMg⟩
          · intro c hc hcN hv; rw [hg]
            have hcOdd : c ∉ ErrOdd := fun h => hcN (mem_union_left _ h)
            obtain ⟨M, hM, hMg⟩ := of_decide_eq_true (hBackNew c hc (fun h => hcN (mem_union_right _ h)) hv)
            exact Bool.or_eq_true_iff.mpr ((mem_union.mp hM).elim
              (fun hM => Or.inl ((hWireEval l hlv).2 c hc hcOdd (decide_eq_true ⟨M, hM, hMg⟩)))
              fun hM => Or.inr ((hWireEval r hrv).2 c hc hcOdd (decide_eq_true ⟨M, hM, hMg⟩)))
      | and l r =>
          rw [hg] at hgv; obtain ⟨hlv, hrv⟩ := Bool.and_eq_true_iff.mp hgv
          let Al := approxOfWire apx l; let Ar := approxOfWire apx r
          have hAl := approxOfWire_spreadFree hell1 hK₀1 hInv.2.2.1 l
          have hAr := approxOfWire_spreadFree hell1 hK₀1 hInv.2.2.1 r
          let A₀ := ((Al ×ˢ Ar).image fun p => p.1 ∪ p.2).filter (fun M => IsMatching M ∧ M.card ≤ cgrssEll t)
          have hA₀_card : A₀.card ≤ 4 * (cgrssLayerCap t) ^ (2 * cgrssEll t) :=
            ((card_le_card (filter_subset _ _)).trans (card_image_le.trans (by rw [card_product]))).trans
              ((Nat.mul_le_mul (card_layerMatchSpreadFree_le hK₀2 hAl) (card_layerMatchSpreadFree_le hK₀2 hAr)).trans_eq
                (by rw [show 2 * cgrssEll t = cgrssEll t + cgrssEll t by omega, pow_add]; ring))
          obtain ⟨Anew, BadNew, hBadSub, hAnewSF, hMonoNew, hBackNew, hErrNew⟩ :=
            layerwise_matching_pluck hn1 ht A₀.card A₀ le_rfl fun M hM => (mem_filter.mp hM).2
          let DiscNew := univ.filter fun σ : Equiv.Perm (Fin n) => ∃ M₁ ∈ Al, ∃ M₂ ∈ Ar,
            IsMatching (M₁ ∪ M₂) ∧ cgrssEll t + 1 ≤ (M₁ ∪ M₂).card ∧ matchInGraph (M₁ ∪ M₂) (permAssign n σ) = true
          have hPermBound : (ErrPerm ∪ DiscNew).card * 2 ^ (cgrssEll t + 1) ≤ (k + 1) * (cgrssEll t + 1) ^ 3 *
            n.factorial :=
            ((Nat.mul_le_mul_right _ (card_union_le ErrPerm DiscNew)).trans_eq (add_mul _ _ _)).trans
              ((Nat.add_le_add hInv.2.2.2.1 (matching_and_discard_error_le hK₀2 h4ln hKn hAl hAr)).trans_eq
                (by rw [← Nat.add_mul, ← Nat.succ_mul]))
          refine ⟨_, _, _, prefix_circuit_approx_gate_step C hkl hInv hBadSub hAnewSF hPermBound hErrNew hA₀_card ?_ ?_⟩
          · intro σ hσ hv; rw [hg] at hv
            have hσP : σ ∉ ErrPerm := fun h => hσ (mem_union_left _ h)
            dsimp only [MonoGate.eval] at hv; obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hv
            obtain ⟨M₁, hM₁, hM₁g⟩ := of_decide_eq_true ((hWireEval l hlv).1 σ hσP hl)
            obtain ⟨M₂, hM₂, hM₂g⟩ := of_decide_eq_true ((hWireEval r hrv).1 σ hσP hr)
            have hUg : matchInGraph (M₁ ∪ M₂) (permAssign n σ) = true := (matchInGraph_permAssign_iff _ _).mpr
              fun e he => (mem_union.mp he).elim ((matchInGraph_permAssign_iff M₁ _).mp hM₁g e)
                ((matchInGraph_permAssign_iff M₂ _).mp hM₂g e)
            have hUmatch : IsMatching (M₁ ∪ M₂) := by
              have hp := (matchInGraph_permAssign_iff (M₁ ∪ M₂) σ).mp hUg
              exact ⟨fun _ h1 _ h2 hu => Prod.ext hu (by rw [← hp _ h1, ← hp _ h2, hu]),
                fun _ h1 _ h2 hv => Prod.ext (σ.injective ((hp _ h1).trans (hv.trans (hp _ h2).symm))) hv⟩
            have hUcard : (M₁ ∪ M₂).card ≤ cgrssEll t := by
              by_contra hgt; exact hσ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, M₁, hM₁, M₂, hM₂, hUmatch,
                Nat.succ_le_of_lt (Nat.lt_of_not_le hgt), hUg⟩))
            exact hMonoNew _ (decide_eq_true ⟨M₁ ∪ M₂, mem_filter.mpr
              ⟨mem_image.mpr ⟨(M₁, M₂), mem_product.mpr ⟨hM₁, hM₂⟩, rfl⟩, hUmatch, hUcard⟩, hUg⟩)
          · intro c hc hcN hv; rw [hg]
            have hcOdd : c ∉ ErrOdd := fun h => hcN (mem_union_left _ h)
            obtain ⟨U, hUA₀, hUg⟩ := of_decide_eq_true (hBackNew c hc (fun h => hcN (mem_union_right _ h)) hv)
            obtain ⟨⟨M₁, M₂⟩, hp, rfl⟩ := mem_image.mp (mem_filter.mp hUA₀).1
            obtain ⟨hM₁, hM₂⟩ := mem_product.mp hp; rw [matchInGraph_oddCutBipAssign_iff] at hUg
            have hM₁_ev : matchInGraph M₁ (oddCutBipAssign n c) = true :=
              (matchInGraph_oddCutBipAssign_iff M₁ c).mpr fun e he => hUg e (mem_union_left _ he)
            have hM₂_ev : matchInGraph M₂ (oddCutBipAssign n c) = true :=
              (matchInGraph_oddCutBipAssign_iff M₂ c).mpr fun e he => hUg e (mem_union_right _ he)
            exact Bool.and_eq_true_iff.mpr ⟨(hWireEval l hlv).2 c hc hcOdd (decide_eq_true ⟨M₁, hM₁, hM₁_ev⟩),
              (hWireEval r hrv).2 c hc hcOdd (decide_eq_true ⟨M₂, hM₂, hM₂_ev⟩)⟩
/-- **Core Exponential Separation Lemma (`cgrss_perm_vs_oddCut_monotone_lb`):** Any well-formed `MonotoneCircuit (n *
n)` separating all perfect-matching assignments `permAssign n σ` from all odd-coloring cut graphs `oddCutBipAssign n c`
(`c ∈ allOddColorings n`) has size at least `2 ^ t` whenever `1 ≤ t` and `n ≥ cgrssVertexThreshold t`. -/
theorem cgrss_perm_vs_oddCut_monotone_lb {n t : Nat} (ht : 1 ≤ t)
    (hn : cgrssVertexThreshold t ≤ n) (C : MonotoneCircuit (n * n)) (hC : C.WellFormed)
    (hPos : ∀ σ : Equiv.Perm (Fin n), C.eval (permAssign n σ) = true)
    (hNeg : ∀ c ∈ allOddColorings n, C.eval (oddCutBipAssign n c) = false) : 2 ^ t ≤ C.size := by
  by_contra hlt; have hsz : C.size < 2 ^ t := Nat.lt_of_not_le hlt
  obtain ⟨apx, ErrPerm, ErrOdd, _, _, hSF, hPermB, hOddB, hFwd, hBwd⟩ :=
    prefix_circuit_approx ht hn C hC C.gates.length le_rfl
  rw [take_length] at hFwd hBwd; have hn1 : 1 ≤ n := (one_le_cgrssVertexThreshold t).trans hn
  have hK₀1 : 1 ≤ cgrssLayerCap t := by have := two_le_cgrssLayerCap t; omega
  have h4ln : 4 * cgrssEll t ≤ n := (four_ell_le_cgrssVertexThreshold t).trans hn
  have hKn : 8 * cgrssLayerCap t ≤ n := by simpa [cgrssVertexThreshold] using hn
  let Aout := approxOfWire apx C.output; have hAoutSF := approxOfWire_spreadFree (one_le_cgrssEll t) hK₀1 hSF C.output
  have hPerm_strict : 4 * ErrPerm.card < n.factorial := by
    have hC_pos := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsz (by positivity)) (cgrssEll_cube_budget t ht)
    have hL : (4 * ErrPerm.card) * 2 ^ (cgrssEll t + 1) ≤ (4 * (cgrssEll t + 1) ^ 3 * C.size) * n.factorial :=
      (Nat.mul_assoc 4 ErrPerm.card (2 ^ (cgrssEll t + 1))).trans_le
        ((Nat.mul_le_mul_left 4 hPermB).trans_eq (by dsimp [MonotoneCircuit.size]; ring))
    exact Nat.lt_of_mul_lt_mul_right (hL.trans_lt ((Nat.mul_lt_mul_of_pos_right hC_pos (Nat.factorial_pos n)).trans_eq
      (mul_comm _ _)))
  have hOdd_strict : 4 * ErrOdd.card < (allOddColorings n).card := by
    have hodd_pos : 0 < (allOddColorings n).card :=
      by have := two_mul_card_allOddColorings hn1; have := Nat.pow_pos (a := 2) (n := 2 * n) Nat.zero_lt_two; omega
    have hbudR : 16 * (2 : ℝ) ^ t * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) * cgrssPluckEps t ≤ 1 := by
      unfold cgrssPluckEps; rw [mul_one_div]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast cgrssPluckEps_budget ht)
    have hpos_rest : 0 < 16 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) * cgrssPluckEps t := by
      unfold cgrssPluckEps; positivity
    have hcoef : 4 * ((C.size : ℝ) * 4 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) * cgrssPluckEps t) < 1 :=
      (by ring : 4 * ((C.size : ℝ) * 4 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) * cgrssPluckEps t) =
        (C.size : ℝ) * (16 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) * cgrssPluckEps t)) ▸
        ((mul_lt_mul_of_pos_right (by exact_mod_cast hsz : (C.size : ℝ) < (2 : ℝ) ^ t) hpos_rest).trans_eq
          (by ring)).trans_le hbudR
    have h1 : ((4 * ErrOdd.card : Nat) : ℝ) ≤ 4 * ((C.size : ℝ) * 4 * ((cgrssLayerCap t : ℝ) ^ (2 * cgrssEll t)) *
        cgrssPluckEps t) * ((allOddColorings n).card : ℝ) := by
      dsimp only [MonotoneCircuit.size] at *; rw [Nat.cast_mul, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left hOddB (by norm_num)).trans_eq (by ring)
    exact_mod_cast h1.trans_lt ((mul_lt_mul_of_pos_right hcoef (by exact_mod_cast hodd_pos)).trans_eq (one_mul _))
  by_cases h0 : ∅ ∈ Aout
  · have hsub : allOddColorings n ⊆ ErrOdd := fun c hc => by
      by_contra hnot; have hap := approxMatch_empty_mem h0 (oddCutBipAssign n c)
      have hev : C.eval (oddCutBipAssign n c) = true := by
        cases ho : C.output with
        | const b => cases b <;> [exact absurd h0 (by simp [Aout, ho, approxOfWire]);
            simp [MonotoneCircuit.eval, ho, MonoWire.eval]] | var e =>
            simpa [MonotoneCircuit.eval, ho, MonoWire.eval] using
              ((approxMatch_approxOfWire_const_var apx).2 e _).symm.trans (by simpa [Aout, ho] using hap) | gate idx =>
            have hval : (MonoWire.gate idx : MonoWire (n * n)).valid C.gates.length = true := ho ▸ hC.1
            simpa [MonotoneCircuit.eval, ho, MonoWire.eval] using
              hBwd idx (of_decide_eq_true hval) c hc hnot (by simpa [Aout, ho, approxOfWire] using hap)
      rw [hNeg c hc] at hev; cases hev
    have := card_le_card hsub; omega
  · have hSatPerm : univ \ ErrPerm ⊆ univ.filter fun σ : Equiv.Perm (Fin n) =>
        approxMatch Aout (permAssign n σ) = true := fun σ hσ => mem_filter.mpr ⟨mem_univ _, by
      cases ho : C.output with
      | const b => have hb : b = true := by simpa [MonotoneCircuit.eval, ho, MonoWire.eval] using hPos σ
                   subst hb; simpa [Aout, ho] using (approxMatch_approxOfWire_const_var apx).1 true (permAssign n σ)
      | var e =>
          simpa [Aout, ho] using ((approxMatch_approxOfWire_const_var apx).2 e (permAssign n σ)).trans
            (by simpa [MonotoneCircuit.eval, ho, MonoWire.eval] using hPos σ)
      | gate idx =>
          have hval : (MonoWire.gate idx : MonoWire (n * n)).valid C.gates.length = true := ho ▸ hC.1
          simpa [Aout, ho, approxOfWire] using hFwd idx (of_decide_eq_true hval) σ (mem_sdiff.mp hσ).2
            (by simpa [MonotoneCircuit.eval, ho, MonoWire.eval] using hPos σ)⟩
    have hle := card_le_card hSatPerm
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_perm, Fintype.card_fin] at hle
    have hsat_le := perm_approxMatch_union_discard Aout h0 hAoutSF.1 hAoutSF h4ln hKn; omega
/-- **CGRSS ('26) Main Theorem (`cgrss_bipPM_monotone_exp_lb`):** For every `t ≥ 1` and `n ≥ cgrssVertexThreshold t` (`=
O(t^3 · (log t + 2)^2)`), every well-formed `MonotoneCircuit (n * n)` computing bipartite perfect matching `bipPMFn n`
has size at least `2 ^ t` (`2 ^ Ω((n / log^2 n)^{1/3}) = 2 ^ {n^{1/3 - o(1)}}`). -/
theorem cgrss_bipPM_monotone_exp_lb {n t : Nat} (ht : 1 ≤ t) (hn : cgrssVertexThreshold t ≤ n)
    (C : MonotoneCircuit (n * n)) (hC : ComputesMonoFn C (bipPMFn n)) : 2 ^ t ≤ C.size :=
  cgrss_perm_vs_oddCut_monotone_lb ht hn C hC.1 (fun σ => (hC.2 _).trans (bipPMFn_permAssign σ))
    (fun _ hc => (hC.2 _).trans (oddCutBipAssign_no_pm (mem_filter.mp hc).2))
private theorem cgrssVT_reassoc (a b c : Nat) :
    8 * (4 * a * (b * a * c) ^ 2) = 8 * (4 * a ^ 3 * b ^ 2 * c ^ 2) := by ring
/-- Polynomial-log growth bound on `cgrssVertexThreshold`: explicitly
`cgrssVertexThreshold t ≤ 8 * 4 * 34603008^2 * (2 * t + 12)^3 * (Nat.log 2 (t + 2) + 2)^2`. -/
theorem cgrssVertexThreshold_le (t : Nat) : cgrssVertexThreshold t ≤
      8 * (4 * (2 * t + 12) ^ 3 * 34603008 ^ 2 * (Nat.log 2 (t + 2) + 2) ^ 2) := by
  unfold cgrssVertexThreshold cgrssLayerCap cgrssSpreadCap cgrssEll cgrssLogT
  exact le_of_eq (cgrssVT_reassoc (2 * t + 12) 34603008 (Nat.log 2 (t + 2) + 2))
private def substMonoWire {M K : Nat} (f : Fin M → MonoWire K) : MonoWire M → MonoWire K
  | .const b => .const b | .var e => f e | .gate idx => .gate idx
private def substMonoGate {M K : Nat} (f : Fin M → MonoWire K) : MonoGate M → MonoGate K
  | .and l r => .and (substMonoWire f l) (substMonoWire f r) | .or l r => .or (substMonoWire f l) (substMonoWire f r)
/-- Substitute input variables in a `MonotoneCircuit M` via wire map `f : Fin M → MonoWire K`. -/
def substMonoCircuit {M K : Nat} (f : Fin M → MonoWire K) (C : MonotoneCircuit M) : MonotoneCircuit K :=
  ⟨C.gates.map (substMonoGate f), substMonoWire f C.output⟩
private theorem substMonoCircuit_spec {M K : Nat} (f : Fin M → MonoWire K)
    (hf : ∀ e b, (f e).valid b = true) (hf_const : ∀ e z v, (f e).eval z v = (f e).eval z [])
    (C : MonotoneCircuit M) (hC : C.WellFormed) :
    (substMonoCircuit f C).WellFormed ∧ (substMonoCircuit f C).size = C.size ∧
    ∀ z : Assignment K, (substMonoCircuit f C).eval z = C.eval (fun e => (f e).eval z []) := by
  have hvalidW : ∀ b (w : MonoWire M), (substMonoWire f w).valid b = w.valid b := fun b w => by
    cases w with | const _ | gate _ => rfl | var e => exact hf e b
  refine ⟨⟨by simpa [substMonoCircuit, length_map, hvalidW] using hC.1, fun i hi => by
      have hi' : i < C.gates.length := by simpa [substMonoCircuit, length_map] using hi
      have hgi := hC.2 i hi'; simp only [substMonoCircuit, getElem_map]
      cases hg : C.gates[i] <;> simp [hg, substMonoGate, MonoGate.valid, hvalidW] at hgi ⊢ <;> exact hgi⟩,
    by simp [substMonoCircuit, MonotoneCircuit.size], fun z => ?_⟩
  have hwire_eval : ∀ (w : MonoWire M) (v : List Bool),
      (substMonoWire f w).eval z v = w.eval (fun e => (f e).eval z []) v := fun w v => by
    cases w with | const _ | gate _ => rfl | var e => exact hf_const e z v
  have hgates_eval : ∀ (gs : List (MonoGate M)) (acc : List Bool),
      evalMonoGates z (gs.map (substMonoGate f)) acc = evalMonoGates (fun e => (f e).eval z []) gs acc := by
    intro gs; induction gs with | nil => intro _; rfl | cons g gs ih =>
      intro acc; simp only [map_cons, evalMonoGates, List.foldl_cons] at ih ⊢
      rw [show (substMonoGate f g).eval z acc = g.eval (fun e => (f e).eval z []) acc by
        cases g <;> simp [substMonoGate, MonoGate.eval, hwire_eval]]
      exact ih _
  dsimp only [MonotoneCircuit.eval, substMonoCircuit]; rw [hgates_eval]; exact hwire_eval C.output _
private def restrictBipWireMap (n : Nat) : Fin ((n + n) * (n + n)) → MonoWire (n * n) := fun e =>
  match finSumFinEquiv.symm (finProdFinEquiv.symm e).1, finSumFinEquiv.symm (finProdFinEquiv.symm e).2 with
  | Sum.inl u, Sum.inr v => .var (bipIdx n u v) | _, _ => .const false
/-- Helper embedding of a monotone circuit along a variable projection `bipEmbed n`: maps any
well-formed `MonotoneCircuit ((n + n) * (n + n))` to a well-formed `MonotoneCircuit (n * n)`
of equal size computing `z ↦ C.eval (bipEmbed n z)`. -/
def restrictMonoCircuitBip (n : Nat) (C : MonotoneCircuit ((n + n) * (n + n))) : MonotoneCircuit (n * n) :=
  substMonoCircuit (restrictBipWireMap n) C
/-- Correctness, size preservation, and well-formedness of `restrictMonoCircuitBip`. -/
theorem restrictMonoCircuitBip_spec (n : Nat) (C : MonotoneCircuit ((n + n) * (n + n))) (hC : C.WellFormed) :
    (restrictMonoCircuitBip n C).WellFormed ∧ (restrictMonoCircuitBip n C).size = C.size ∧
    ∀ z : Assignment (n * n), (restrictMonoCircuitBip n C).eval z = C.eval (bipEmbed n z) := by
  have hs := substMonoCircuit_spec (restrictBipWireMap n)
    (fun e _ => by dsimp [restrictBipWireMap]; rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).1 <;>
      rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).2 <;> rfl)
    (fun e z _ => by dsimp [restrictBipWireMap]; rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).1 <;>
      rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).2 <;> rfl) C hC
  refine ⟨hs.1, hs.2.1, fun z => (hs.2.2 z).trans ?_⟩; congr 1; funext e; dsimp only [restrictBipWireMap, bipEmbed]
  rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).1 <;>
    rcases finSumFinEquiv.symm (finProdFinEquiv.symm e).2 <;> rfl
/-- **General Graph Perfect Matching Lower Bound (`cgrss_pm_general_monotone_exp_lb`):**
Every well-formed `MonotoneCircuit ((n + n) * (n + n))` computing general perfect matching
`pmFn (n + n)` has size at least `2 ^ t` whenever `1 ≤ t` and `n ≥ cgrssVertexThreshold t`. -/
theorem cgrss_pm_general_monotone_exp_lb {n t : Nat} (ht : 1 ≤ t)
    (hn : cgrssVertexThreshold t ≤ n) (C : MonotoneCircuit ((n + n) * (n + n)))
    (hC : ComputesMonoFn C (pmFn (n + n))) : 2 ^ t ≤ C.size := by
  obtain ⟨hwf, hsz, hev⟩ := restrictMonoCircuitBip_spec n C hC.1
  exact hsz ▸ cgrss_bipPM_monotone_exp_lb ht hn (restrictMonoCircuitBip n C)
    ⟨hwf, fun z => (hev z).trans ((hC.2 (bipEmbed n z)).trans (pmFn_bipEmbed z))⟩
private theorem nat_poly_le_two_pow (k : Nat) : ∀ C : Nat, ∃ M : Nat, ∀ x ≥ M, C * x ^ k ≤ 2 ^ x := by
  induction k with | zero =>
    intro C; exact ⟨C, fun x hx => by simp only [pow_zero, mul_one]; exact hx.trans (nat_le_two_pow x)⟩ | succ k ih =>
      intro C; obtain ⟨M₀, hM₀⟩ := ih (C * 3 ^ (k + 1)); refine ⟨2 * max M₀ 1, fun x hx => ?_⟩; let q := x / 2
      calc C * x ^ (k + 1) ≤ C * (3 * q) ^ (k + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = q * ((C * 3 ^ (k + 1)) * q ^ k) := by rw [Nat.mul_pow, Nat.pow_succ]; ring
        _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul (nat_le_two_pow q) (hM₀ q (by omega))
        _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
/-- **Beating Razborov ('85):** Monotone size for `bipPMFn n` exceeds `A * (n + 2) ^ (d * (log2(n+2)+1))` for
large `n`, beating `razborov_alon_boppana_exp_bound`'s `n^Ω(log n)` barrier. -/
private theorem mul_reassoc_4 (a b c d e : Nat) :
    8 * (4 * (a * b) * c * (d * e)) = 8 * (4 * a * c * d) * (b * e) := by ring
private def cgrssBeatC1 : Nat := 8 * (4 * 14 ^ 3 * 34603008 ^ 2 * 5 ^ 2)
/-- **Beating Razborov ('85):** Monotone size for `bipPMFn n` exceeds `A * (n + 2) ^ (d * (log2(n+2)+1))` for
large `n`, beating `razborov_alon_boppana_exp_bound`'s `n^Ω(log n)` barrier. -/
theorem cgrss_match_beats_razborov85_quasipoly (A d : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : MonotoneCircuit (n * n), ComputesMonoFn C (bipPMFn n) →
      A * (n + 2) ^ (d * (Nat.log 2 (n + 2) + 1)) < C.size := by
  obtain ⟨M₁, hM₁⟩ := nat_poly_le_two_pow 11 (8 * cgrssBeatC1)
  let Lmin := max 2 (max M₁ (d + Nat.log 2 (A + 1) + 2)); refine ⟨max 2 (2 ^ Lmin), fun n hn C hC => ?_⟩
  let L := Nat.log 2 (n + 2) + 2
  have hlog_ge : Lmin ≤ Nat.log 2 (n + 2) := (Nat.log_pow Nat.one_lt_two Lmin).symm ▸ Nat.log_mono_right (by omega)
  have hL2 : 2 ≤ L := (by omega); have ht1 : 1 ≤ L ^ 3 := Nat.pow_pos (by omega)
  have hlogt : Nat.log 2 (L ^ 3 + 2) + 2 ≤ 5 * L := by
    have hcube : L ^ 3 ≤ 2 ^ (3 * L) :=
      (Nat.pow_le_pow_left (nat_le_two_pow L) 3).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
    have h4L : 2 ^ (4 * L) = 2 ^ (3 * L) * 2 ^ L := by rw [← pow_add]; congr 1; omega
    have hlt : L ^ 3 + 2 < 2 ^ (4 * L) :=
      ((Nat.add_lt_add_left (by omega : 2 < 3 * 2 ^ (3 * L)) (L ^ 3)).trans_le (Nat.add_le_add_right hcube _)).trans_le
        (((show 2 ^ (3 * L) + 3 * 2 ^ (3 * L) = 2 ^ (3 * L) * 4 by omega).trans_le
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hL2))).trans_eq h4L.symm)
    have hmono := Nat.log_mono_right hlt.le (b := 2); rw [Nat.log_pow Nat.one_lt_two] at hmono; omega
  have hthresh_le : cgrssVertexThreshold (L ^ 3) ≤ cgrssBeatC1 * L ^ 11 :=
    (((cgrssVertexThreshold_le (L ^ 3)).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 2 * L ^ 3 + 12 ≤ 14 * L ^ 3) 3).trans_eq
        (by rw [Nat.mul_pow, ← Nat.pow_mul])))) ((Nat.pow_le_pow_left hlogt 2).trans_eq (Nat.mul_pow _ _ _))))).trans_eq
      (mul_reassoc_4 (14 ^ 3) (L ^ (3 * 3)) (34603008 ^ 2) (5 ^ 2) (L ^ 2))).trans_eq
      (congrArg (cgrssBeatC1 * ·) (by rw [← pow_add]))
  have h2L3 : cgrssBeatC1 * L ^ 11 ≤ 2 ^ (L - 3) := by
    have h := hM₁ L (by omega); have h2L : 2 ^ L = 8 * 2 ^ (L - 3) :=
      ((congrArg (2 ^ ·) (Nat.sub_add_cancel (by omega : 3 ≤ L)).symm).trans (pow_add 2 (L - 3) 3)).trans (Nat.mul_comm
        _ 8)
    rw [h2L] at h; exact Nat.le_of_mul_le_mul_left (by rwa [← Nat.mul_assoc]) (by decide : 0 < 8)
  have hn_ge_pow : 2 ^ (L - 3) ≤ n := by
    have hpow := Nat.pow_log_le_self 2 (Nat.add_pos_right n Nat.zero_lt_two).ne'
    have h2 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos Nat.one_lt_two (by omega)
    have h2sub : 2 ^ Nat.log 2 (n + 2) = 2 * 2 ^ (L - 3) :=
      (by rw [show Nat.log 2 (n + 2) = (L - 3) + 1 by dsimp only [L]; omega, Nat.pow_succ, Nat.mul_comm]); omega
  have hlb := cgrss_bipPM_monotone_exp_lb ht1 (hthresh_le.trans (h2L3.trans hn_ge_pow)) C hC
  have hn_lt : n + 2 < 2 ^ L := (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ _))
  have hA_lt : A + 1 ≤ 2 ^ L := (Nat.lt_pow_succ_log_self Nat.one_lt_two (A + 1)).le.trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hexp_gap : L + d * (Nat.log 2 (n + 2) + 1) * L ≤ L ^ 3 := by
    have h1 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left d (Nat.le_succ _ : Nat.log 2 (n + 2) + 1 ≤ L))
    have h2 : L + d * L * L ≤ (1 + d) * (L * L) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left L (Nat.lt_of_lt_of_le Nat.zero_lt_two hL2)) (Nat.mul_assoc _ _ _ ▸
        le_rfl)
    exact (Nat.add_le_add_left h1 L).trans
      (h2.trans ((Nat.mul_le_mul_right _ (by omega : 1 + d ≤ L)).trans_eq (by rw [← sq, ← pow_succ'])))
  exact (pow_log_prod_lt_pow A n L L (d * (Nat.log 2 (n + 2) + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self A) hA_lt)
    hn_lt (Nat.add_pos_right n Nat.zero_lt_two)).trans_le ((Nat.pow_le_pow_right Nat.zero_lt_two hexp_gap).trans hlb)
/-! ## Section 5: `Odd` Factor Problem — Logspace, `L/poly`, `NC²`, & `2^{n^{1/3 - o(1)}}` LB -/
/-- Symmetrized, loop-free edge predicate induced by adjacency assignment `x : Assignment (m * m)`. -/
def graphEdge {m : Nat} (x : Assignment (m * m)) (u v : Fin m) : Bool :=
  decide (u ≠ v) && (x (bipIdx m u v) || x (bipIdx m v u))
/-- `graphEdge` is symmetric. -/
theorem graphEdge_symm {m : Nat} (x : Assignment (m * m)) (u v : Fin m) : graphEdge x u v = graphEdge x v u := by
  by_cases huv : u = v <;> [(subst huv; simp [graphEdge]); simp [graphEdge, huv, Ne.symm huv, Bool.or_comm]]
/-- `graphEdge` is irreflexive. -/
theorem graphEdge_self {m : Nat} (x : Assignment (m * m)) (u : Fin m) : graphEdge x u u = false := by simp [graphEdge]
/-- `graphEdge` is monotone in edge variables. -/
theorem graphEdge_mono {m : Nat} {x y : Assignment (m * m)}
    (hxy : ∀ i, x i = true → y i = true) {u v : Fin m} (h : graphEdge x u v = true) :
    graphEdge y u v = true := by
  simp only [graphEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.2.elim (fun h1 => Or.inl (hxy _ h1)) (fun h2 => Or.inr (hxy _ h2))⟩
private theorem graphEdge_bipEmbed_inl_inl {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    graphEdge (bipEmbed n z) (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) = false := by
  dsimp only [graphEdge, bipEmbed, bipIdx]; simp only [Equiv.symm_apply_apply]; simp
private theorem graphEdge_bipEmbed_inr_inr {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    graphEdge (bipEmbed n z) (finSumFinEquiv (.inr u)) (finSumFinEquiv (.inr v)) = false := by
  dsimp only [graphEdge, bipEmbed, bipIdx]; simp only [Equiv.symm_apply_apply]; simp
private theorem graphEdge_bipEmbed_inl_inr {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    graphEdge (bipEmbed n z) (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inr v)) = z (bipIdx n u v) := by
  have hne : finSumFinEquiv (.inl u) ≠ finSumFinEquiv (.inr v) := fun h => by cases finSumFinEquiv.injective h
  dsimp only [graphEdge, bipEmbed, bipIdx]; repeat (first | rw [Equiv.symm_apply_apply] | dsimp only)
  simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.or_false]
private theorem graphEdge_bipEmbed_inr_inl {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    graphEdge (bipEmbed n z) (finSumFinEquiv (.inr v)) (finSumFinEquiv (.inl u)) = z (bipIdx n u v) :=
  (graphEdge_symm _ _ _).trans (graphEdge_bipEmbed_inl_inr z u v)
/-- **`Odd` Factor Predicate (`oddFactorFn`):** returns `true` iff the undirected graph encoded
by `x : Assignment (m * m)` has a spanning odd-degree subgraph. -/
def oddFactorFn (m : Nat) (x : Assignment (m * m)) : Bool :=
  decide (∃ H : Finset (Fin m × Fin m), (∀ e ∈ H, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ H) ∧
    ∀ u : Fin m, (H.filter fun e => e.1 = u).card % 2 = 1)
/-- Monotonicity of `oddFactorFn`: adding edges preserves existence of an odd factor. -/
theorem oddFactorFn_monotone {m : Nat} {x y : Assignment (m * m)}
    (hxy : ∀ i, x i = true → y i = true) (hx : oddFactorFn m x = true) :
    oddFactorFn m y = true := by
  unfold oddFactorFn at hx ⊢; rw [decide_eq_true_iff] at hx ⊢; obtain ⟨H, hHE, hHdeg⟩ := hx
  exact ⟨H, fun e he => ⟨graphEdge_mono hxy (hHE e he).1, (hHE e he).2⟩, hHdeg⟩
/-- Every permutation bipartite graph `bipEmbed n (permAssign n σ)` has an odd factor (`true`). -/
theorem oddFactorFn_bipEmbed_permAssign {n : Nat} (σ : Equiv.Perm (Fin n)) :
    oddFactorFn (n + n) (bipEmbed n (permAssign n σ)) = true := by
  unfold oddFactorFn; rw [decide_eq_true_iff]; let L := univ.image fun u : Fin n =>
    (finSumFinEquiv (.inl u : Fin n ⊕ Fin n), finSumFinEquiv (.inr (σ u) : Fin n ⊕ Fin n))
  let R := univ.image fun u : Fin n =>
    (finSumFinEquiv (.inr (σ u) : Fin n ⊕ Fin n), finSumFinEquiv (.inl u : Fin n ⊕ Fin n))
  refine ⟨L ∪ R, fun e he => ?_, fun u => ?_⟩
  · rcases mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := mem_image.mp h
    · exact ⟨by rw [graphEdge_bipEmbed_inl_inr, permAssign_bipIdx]; simp,
        mem_union_right _ (mem_image.mpr ⟨a, mem_univ _, rfl⟩)⟩
    · exact ⟨by rw [graphEdge_bipEmbed_inr_inl, permAssign_bipIdx]; simp,
        mem_union_left _ (mem_image.mpr ⟨a, mem_univ _, rfl⟩)⟩
  · have hmem p q : (p, q) ∈ L ∪ R ↔ (∃ a, finSumFinEquiv (.inl a) = p ∧ finSumFinEquiv (.inr (σ a)) = q) ∨
        (∃ a, finSumFinEquiv (.inr (σ a)) = p ∧ finSumFinEquiv (.inl a) = q) := by simp [L, R, Prod.ext_iff]
    rcases hsum : finSumFinEquiv.symm u with a | b <;>
      have hu := (Equiv.symm_apply_eq finSumFinEquiv).mp hsum <;> subst hu
    · have hfilt : (L ∪ R).filter (·.1 = finSumFinEquiv (.inl a)) =
          {(finSumFinEquiv (.inl a), finSumFinEquiv (.inr (σ a)))} := by
        ext ⟨p, q⟩; rw [mem_filter, hmem, Finset.mem_singleton, Prod.ext_iff]
        refine ⟨fun ⟨h, hp⟩ => ?_, fun ⟨hp, hq⟩ => ⟨Or.inl ⟨a, hp.symm, hq.symm⟩, hp⟩⟩
        rcases h with ⟨a', h1, h2⟩ | ⟨a', h1, _⟩
        · obtain rfl := Sum.inl.inj (finSumFinEquiv.injective (h1.trans hp)); exact ⟨hp, h2.symm⟩
        · cases finSumFinEquiv.injective (h1.trans hp)
      rw [hfilt, card_singleton]
    · have hfilt : (L ∪ R).filter (·.1 = finSumFinEquiv (.inr b)) =
          {(finSumFinEquiv (.inr b), finSumFinEquiv (.inl (σ.symm b)))} := by
        ext ⟨p, q⟩; rw [mem_filter, hmem, Finset.mem_singleton, Prod.ext_iff]
        refine ⟨fun ⟨h, hp⟩ => ?_, fun ⟨hp, hq⟩ => ⟨Or.inr ⟨σ.symm b, by simpa using hp.symm, hq.symm⟩, hp⟩⟩
        rcases h with ⟨a', h1, _⟩ | ⟨a', h1, h2⟩
        · cases finSumFinEquiv.injective (h1.trans hp)
        · obtain rfl := σ.eq_symm_apply.mpr (Sum.inr.inj (finSumFinEquiv.injective (h1.trans hp))); exact ⟨hp, h2.symm⟩
      rw [hfilt, card_singleton]
private theorem finset_even_card_of_fpf_invol {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → α) (hclosed : ∀ a ∈ S, f a ∈ S) (hinv : ∀ a ∈ S, f (f a) = a)
    (hfpf : ∀ a ∈ S, f a ≠ a) : S.card % 2 = 0 := by
  have hEv := AKLLR79GraphRandomWalkCore.even_card_of_fpf_invol (fun x : S => (⟨f x.1, hclosed x.1 x.2⟩ : S))
    (fun ⟨a, ha⟩ => Subtype.ext (hinv a ha)) (fun ⟨a, ha⟩ h => hfpf a ha (congrArg Subtype.val h))
  rw [Fintype.card_coe] at hEv; exact Nat.even_iff.mp hEv
private theorem symm_subgraph_card_even {m : Nat} (x : Assignment (m * m)) (H : Finset (Fin m × Fin m))
    (V : Finset (Fin m)) (hHE : ∀ e ∈ H, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ H)
    (hclosed : ∀ e ∈ H, e.1 ∈ V → e.2 ∈ V) (hdeg : ∀ u ∈ V, (H.filter fun e => e.1 = u).card % 2 = 1) :
    V.card % 2 = 0 := by
  let HV := H.filter fun e => e.1 ∈ V; have hEven : HV.card % 2 = 0 := finset_even_card_of_fpf_invol HV Prod.swap
    (fun e he => have he' := mem_filter.mp he; mem_filter.mpr ⟨(hHE e he'.1).2, hclosed e he'.1 he'.2⟩)
    (fun _ _ => rfl) fun e he hsw => by
      have hedge := (hHE e (mem_filter.mp he).1).1
      rw [show e.2 = e.1 from congrArg Prod.fst hsw, graphEdge_self] at hedge; cases hedge
  have hfib : HV.card = ∑ v ∈ V, (H.filter fun e => e.1 = v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := HV) (t := V) fun _ he => (mem_filter.mp he).2]
    exact sum_congr rfl fun v hv => congrArg Finset.card (by
      ext e; simp only [HV, mem_filter]
      exact ⟨fun ⟨⟨he, _⟩, hev⟩ => ⟨he, hev⟩, fun ⟨he, hev⟩ => ⟨⟨he, hev ▸ hv⟩, hev⟩⟩)
  have hsum : (∑ v ∈ V, (H.filter fun e => e.1 = v).card) % 2 = V.card % 2 := by
    rw [Finset.sum_nat_mod, sum_congr rfl hdeg]; simp
  exact hsum.symm.trans (hfib ▸ hEven)
private def sumColorIdx {n : Nat} (u : Fin (n + n)) : Fin (n * 2) :=
  match finSumFinEquiv.symm u with | .inl a => leftVtx n a | .inr b => rightVtx n b
private def sumColorVal {n : Nat} (c : Fin (n * 2) → Bool) (u : Fin (n + n)) : Bool := c (sumColorIdx u)
private theorem card_sumColorVal_true {n : Nat} (c : Fin (n * 2) → Bool) :
    (univ.filter fun u : Fin (n + n) => sumColorVal c u = true).card = onesCount c := by
  let eqv : Fin (n + n) ≃ Fin (n * 2) :=
    { toFun := sumColorIdx
      invFun := fun x =>
        if hx : x.val < n then finSumFinEquiv (.inl ⟨x.val, hx⟩) else finSumFinEquiv (.inr ⟨x.val - n, by omega⟩)
      left_inv := fun u => by
        rcases h : finSumFinEquiv.symm u with a | b <;> dsimp only [sumColorIdx] <;> rw [h]
        · simp [leftVtx, a.isLt]; exact ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm
        · have hn : ¬ n + b.val < n := by omega
          rw [← ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm]; exact Fin.ext (by simp [rightVtx, hn])
      right_inv := fun x => by
        by_cases hx : x.val < n <;> simp only [hx, ↓reduceDIte, sumColorIdx, Equiv.symm_apply_apply]
        exacts [Fin.ext rfl, Fin.ext (by dsimp [rightVtx]; omega)] }
  refine Finset.card_nbij eqv (fun _ hu => mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩))
    (fun _ _ _ _ h => eqv.injective h) fun x hx => ⟨eqv.symm x, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
      by change c (eqv (eqv.symm x)) = true; rw [eqv.apply_symm_apply]; exact (mem_filter.mp hx).2⟩),
      eqv.apply_symm_apply x⟩
/-- **Odd-Cut Soundness for `Odd` (`oddFactorFn_oddCutBipAssign_false`):**
Every odd vertex coloring `c ∈ allOddColorings n` induces a monochromatic bipartite cut graph
`bipEmbed n (oddCutBipAssign n c)` that has **no** spanning odd factor (`false`). -/
theorem oddFactorFn_oddCutBipAssign_false {n : Nat} {c : Fin (n * 2) → Bool} (hc : IsOddColoring c) :
    oddFactorFn (n + n) (bipEmbed n (oddCutBipAssign n c)) = false := by
  by_contra hne; have ht := Bool.eq_true_of_not_eq_false hne; unfold oddFactorFn at ht; rw [decide_eq_true_iff] at ht
  obtain ⟨H, hHE, hHdeg⟩ := ht; let V₁ := univ.filter fun u : Fin (n + n) => sumColorVal c u = true
  have hV₁_odd : V₁.card % 2 = 1 := (card_sumColorVal_true c).symm ▸ hc
  have hEven := symm_subgraph_card_even _ H V₁ hHE (fun e heH heV₁ => by
    have hedge := (hHE e heH).1; have h1 := (Equiv.apply_symm_apply finSumFinEquiv e.1).symm
    have h2 := (Equiv.apply_symm_apply finSumFinEquiv e.2).symm
    have hcol : sumColorVal c e.1 = sumColorVal c e.2 := by
      rcases hs1 : finSumFinEquiv.symm e.1 with a | b <;> rcases hs2 : finSumFinEquiv.symm e.2 with a' | b' <;>
        dsimp only [sumColorVal, sumColorIdx] <;> rw [hs1, hs2]
      · rw [h1, hs1, h2, hs2, graphEdge_bipEmbed_inl_inl] at hedge; cases hedge
      · rwa [h1, hs1, h2, hs2, graphEdge_bipEmbed_inl_inr, oddCutBipAssign_bipIdx, decide_eq_true_eq] at hedge
      · rw [h1, hs1, h2, hs2, graphEdge_bipEmbed_inr_inl, oddCutBipAssign_bipIdx, decide_eq_true_eq] at hedge
        exact hedge.symm
      · rw [h1, hs1, h2, hs2, graphEdge_bipEmbed_inr_inr] at hedge; cases hedge
    exact mem_filter.mpr ⟨mem_univ _, hcol ▸ (mem_filter.mp heV₁).2⟩) fun u _ => hHdeg u
  omega
/-- **Exponential Monotone LB for `Odd` (`oddFactor_monotone_exp_lb`):**
For every `t ≥ 1` and `n ≥ cgrssVertexThreshold t`, every well-formed monotone circuit
computing `oddFactorFn (n + n)` has size at least `2 ^ t` (`2 ^ {n^{1/3 - o(1)}}`). -/
theorem oddFactor_monotone_exp_lb {n t : Nat} (ht : 1 ≤ t) (hn : cgrssVertexThreshold t ≤ n)
    (C : MonotoneCircuit ((n + n) * (n + n))) (hC : ComputesMonoFn C (oddFactorFn (n + n))) :
    2 ^ t ≤ C.size := by
  obtain ⟨hwf, hsz, hev⟩ := restrictMonoCircuitBip_spec n C hC.1; rw [← hsz]
  exact cgrss_perm_vs_oddCut_monotone_lb ht hn (restrictMonoCircuitBip n C) hwf
    (fun σ => (hev _).trans ((hC.2 _).trans (oddFactorFn_bipEmbed_permAssign σ)))
    (fun c hc => (hev _).trans ((hC.2 _).trans (oddFactorFn_oddCutBipAssign_false (mem_filter.mp hc).2)))
section
open Classical
/-- Connected component of vertex `u` in the undirected graph `graphEdge x`. -/
noncomputable def graphComp {m : Nat} (x : Assignment (m * m)) (u : Fin m) : Finset (Fin m) :=
  univ.filter fun v : Fin m => Borodin77DepthSpaceCore.Reachable (graphEdge x) u v
private theorem mem_graphComp_iff {m : Nat} {x : Assignment (m * m)} {u v : Fin m} :
    v ∈ graphComp x u ↔ Borodin77DepthSpaceCore.Reachable (graphEdge x) u v := by
  unfold graphComp; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
end
private theorem graph_walkLe_rev {m : Nat} (x : Assignment (m * m)) {k : Nat} {u v : Fin m}
    (hw : WalkLe (graphEdge x) k u v) : WalkLe (graphEdge x) k v u := by
  induction hw with | refl => exact WalkLe.refl _ _ | step h _ ih =>
    exact walkLe_trans ih (WalkLe.step (graphEdge_symm x _ _ ▸ h) (WalkLe.refl 0 _))
private theorem graph_reachable_symm {m : Nat} (x : Assignment (m * m)) {u v : Fin m}
    (h : Borodin77DepthSpaceCore.Reachable (graphEdge x) u v) :
    Borodin77DepthSpaceCore.Reachable (graphEdge x) v u := ⟨h.choose, graph_walkLe_rev x h.choose_spec⟩
private theorem graph_reachable_trans {m : Nat} (x : Assignment (m * m)) {u v w : Fin m}
    (h1 : Borodin77DepthSpaceCore.Reachable (graphEdge x) u v)
    (h2 : Borodin77DepthSpaceCore.Reachable (graphEdge x) v w) :
    Borodin77DepthSpaceCore.Reachable (graphEdge x) u w :=
  ⟨h1.choose + h2.choose, walkLe_trans h1.choose_spec h2.choose_spec⟩
private theorem graphComp_eq_of_mem {m : Nat} (x : Assignment (m * m)) {u v : Fin m}
    (h : v ∈ graphComp x u) : graphComp x v = graphComp x u := by
  have huv := mem_graphComp_iff.mp h; ext w; simp only [mem_graphComp_iff]
  exact ⟨graph_reachable_trans x huv, graph_reachable_trans x (graph_reachable_symm x huv)⟩
private def edgeXOR {m : Nat} (A B : Finset (Fin m × Fin m)) : Finset (Fin m × Fin m) := (A \ B) ∪ (B \ A)
private theorem edgeXOR_valid {m : Nat} (x : Assignment (m * m)) {A B : Finset (Fin m × Fin m)}
    (hA : ∀ e ∈ A, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ A)
    (hB : ∀ e ∈ B, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ B) :
    ∀ e ∈ edgeXOR A B, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ edgeXOR A B := by
  intro e he; simp only [edgeXOR, mem_union, mem_sdiff] at he ⊢; rcases he with ⟨heA, heB⟩ | ⟨heB, heA⟩
  · exact ⟨(hA e heA).1, Or.inl ⟨(hA e heA).2, fun h => heB (hB _ h).2⟩⟩
  · exact ⟨(hB e heB).1, Or.inr ⟨(hB e heB).2, fun h => heA (hA _ h).2⟩⟩
private theorem edgeXOR_deg_mod2 {m : Nat} (A B : Finset (Fin m × Fin m)) (u : Fin m) :
    ((edgeXOR A B).filter fun e => e.1 = u).card % 2 =
      ((A.filter fun e => e.1 = u).card + (B.filter fun e => e.1 = u).card) % 2 := by
  have hf : (edgeXOR A B).filter (fun e => e.1 = u) = ((A.filter fun e => e.1 = u) \ (B.filter fun e => e.1 = u)) ∪
      ((B.filter fun e => e.1 = u) \ (A.filter fun e => e.1 = u)) := by
    ext e; simp only [edgeXOR, mem_filter, mem_union, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun ha => Or.inl ⟨⟨ha.1, h2⟩, fun hb => ha.2 hb.1⟩)
        (fun hb => Or.inr ⟨⟨hb.1, h2⟩, fun ha => hb.2 ha.1⟩),
      fun h => h.elim (fun ⟨⟨ha, hu⟩, hnb⟩ => ⟨Or.inl ⟨ha, fun hb => hnb ⟨hb, hu⟩⟩, hu⟩)
        (fun ⟨⟨hb, hu⟩, hna⟩ => ⟨Or.inr ⟨hb, fun ha => hna ⟨ha, hu⟩⟩, hu⟩)⟩
  rw [hf, card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1)]
  have ha := card_sdiff_add_card_inter (A.filter fun e => e.1 = u) (B.filter fun e => e.1 = u)
  have hb := card_sdiff_add_card_inter (B.filter fun e => e.1 = u) (A.filter fun e => e.1 = u)
  rw [inter_comm (B.filter _)] at hb; omega
private def foldEdgeXOR {m : Nat} : List (Finset (Fin m × Fin m)) → Finset (Fin m × Fin m)
  | [] => ∅ | A :: rest => edgeXOR A (foldEdgeXOR rest)
private theorem foldEdgeXOR_valid {m : Nat} (x : Assignment (m * m)) (L : List (Finset (Fin m × Fin m))) :
    (∀ S ∈ L, ∀ e ∈ S, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ S) →
    ∀ e ∈ foldEdgeXOR L, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ foldEdgeXOR L := by
  induction L with | nil => intro _ e he; exact False.elim (notMem_empty e he) | cons S rest ih =>
      intro hL e he; exact edgeXOR_valid x (hL S mem_cons_self) (ih (fun A hA => hL A (mem_cons_of_mem _ hA))) e he
private theorem foldEdgeXOR_deg_mod2 {m : Nat} (u : Fin m) (L : List (Finset (Fin m × Fin m))) :
    ((foldEdgeXOR L).filter fun e => e.1 = u).card % 2 = (L.map fun S => (S.filter fun e => e.1 = u).card).sum % 2 := by
  induction L with | nil => simp [foldEdgeXOR] | cons S rest ih =>
    simp only [foldEdgeXOR, map_cons, sum_cons, edgeXOR_deg_mod2]; omega
private theorem exists_pathEdges_of_walkLe {m : Nat} (x : Assignment (m * m)) {k : Nat} {u v : Fin m}
    (hw : WalkLe (graphEdge x) k u v) : ∃ S : Finset (Fin m × Fin m),
      (∀ e ∈ S, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ S) ∧
      ∀ y : Fin m, (S.filter fun e => e.1 = y).card % 2 =
        ((if y = u then 1 else 0) + (if y = v then 1 else 0)) % 2 := by
  induction hw with
  | @refl _ u => exact ⟨∅, fun _ h => False.elim (notMem_empty _ h), fun y => by by_cases h : y = u <;> simp [h]⟩
  | @step _ u w v h _ ih =>
      obtain ⟨S, hSV, hSD⟩ := ih; have huw : u ≠ w := fun heq => by rw [heq, graphEdge_self] at h; cases h
      let P : Finset (Fin m × Fin m) := {(u, w), (w, u)}
      have hPV : ∀ e ∈ P, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ P := fun e he => by
        rcases mem_insert.mp he with rfl | h1
        · exact ⟨h, Finset.mem_insert_of_mem (mem_singleton_self _)⟩
        · rw [Finset.mem_singleton.mp h1]; exact ⟨graphEdge_symm x u w ▸ h, Finset.mem_insert_self _ _⟩
      refine ⟨edgeXOR P S, edgeXOR_valid x hPV hSV, fun y => ?_⟩; rw [edgeXOR_deg_mod2, Nat.add_mod, hSD y]
      have hPdeg : (P.filter fun e => e.1 = y).card = (if y = u then 1 else 0) + (if y = w then 1 else 0) := by
        dsimp only [P]; rw [filter_insert, filter_singleton]; by_cases hyu : y = u
        · subst hyu; simp [huw, huw.symm]
        · by_cases hyw : y = w
          · subst hyw; simp [huw, huw.symm]
          · simp [hyu, hyw, Ne.symm hyu, Ne.symm hyw]
      rw [hPdeg]; by_cases hyw : y = w <;> simp [hyw]; omega
private theorem graphComp_even_edges {m : Nat} (x : Assignment (m * m)) (u₀ : Fin m) :
    ∀ l : List (Fin m), l.Nodup → l.length % 2 = 0 → (∀ v ∈ l, v ∈ graphComp x u₀) →
      ∃ S : Finset (Fin m × Fin m), (∀ e ∈ S, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ S) ∧
        ∀ y : Fin m, (S.filter fun e => e.1 = y).card % 2 = if y ∈ l then 1 else 0 := by
  intro l hnd hlen hsub; obtain ⟨k, hk⟩ : ∃ k, l.length = 2 * k := ⟨l.length / 2, by omega⟩
  induction k generalizing l with
  | zero =>
      cases l with
      | nil => exact ⟨∅, ⟨fun _ h => False.elim (notMem_empty _ h), fun _ => by simp⟩⟩
      | cons _ _ => simp at hk
  | succ k ih =>
      rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hk
      · simp at hk; omega
      · have hnd2 := nodup_cons.mp hnd; have hnd3 := nodup_cons.mp hnd2.2
        have hab := graph_reachable_trans x (graph_reachable_symm x (mem_graphComp_iff.mp (hsub a (by simp))))
          (mem_graphComp_iff.mp (hsub b (by simp)))
        obtain ⟨S₁, hS₁V, hS₁D⟩ := exists_pathEdges_of_walkLe x hab.choose_spec
        obtain ⟨S₂, hS₂V, hS₂D⟩ := ih rest hnd3.2 (by simp at hlen ⊢; omega) (fun v hv => hsub v (by simp [hv]))
          (by simp at hk; omega)
        refine ⟨edgeXOR S₁ S₂, edgeXOR_valid x hS₁V hS₂V, fun y => ?_⟩
        rw [edgeXOR_deg_mod2, Nat.add_mod, hS₁D y, hS₂D y]
        have hneab : a ≠ b := fun h => hnd2.1 (by simp [h]); simp only [mem_cons]; by_cases hya : y = a
        · subst hya; have hyr : y ∉ rest := fun h => hnd2.1 (mem_cons_of_mem _ h); simp [hneab, hyr]
        · by_cases hyb : y = b; · subst hyb; simp [hneab.symm, hnd3.1]
          · by_cases hyr : y ∈ rest <;> simp [hya, hyb, hyr]
private theorem oddFactor_of_even_components {m : Nat} (x : Assignment (m * m))
    (hEven : ∀ u : Fin m, (graphComp x u).card % 2 = 0) : oddFactorFn m x = true := by
  classical
  let Comps := (univ : Finset (Fin m)).image (graphComp x)
  have hPairComp : ∀ C ∈ Comps, ∃ S : Finset (Fin m × Fin m), (∀ e ∈ S, graphEdge x e.1 e.2 = true ∧ (e.2, e.1) ∈ S) ∧
      ∀ y : Fin m, (S.filter fun e => e.1 = y).card % 2 = if y ∈ C then 1 else 0 := fun C hC => by
    obtain ⟨u₀, _, rfl⟩ := mem_image.mp hC
    obtain ⟨S, hSV, hSD⟩ := graphComp_even_edges x u₀ (graphComp x u₀).toList (nodup_toList _)
      (by simpa [Finset.length_toList] using hEven u₀) fun _ hv => Finset.mem_toList.mp hv
    exact ⟨S, hSV, fun y => by simpa [Finset.mem_toList] using hSD y⟩
  choose compSub hcompV hcompD using fun C : Comps => hPairComp C.1 C.2; unfold oddFactorFn; rw [decide_eq_true_iff]
  refine ⟨foldEdgeXOR (Comps.attach.toList.map compSub),
    foldEdgeXOR_valid x _ (fun _ hS => by obtain ⟨C, _, rfl⟩ := mem_map.mp hS; exact hcompV C), fun u => ?_⟩
  rw [foldEdgeXOR_deg_mod2, map_map, Function.comp_def]
  have huC : graphComp x u ∈ Comps := mem_image.mpr ⟨u, mem_univ _, rfl⟩
  have huniq : ∀ C : Comps, u ∈ C.1 ↔ C = ⟨graphComp x u, huC⟩ := fun ⟨C, hC⟩ =>
    ⟨fun hu => by obtain ⟨_, _, rfl⟩ := mem_image.mp hC; exact Subtype.ext (graphComp_eq_of_mem x hu).symm,
     fun h => h ▸ mem_graphComp_iff.mpr ⟨0, WalkLe.refl 0 u⟩⟩
  have hmod : ∀ l : List Comps, (l.map fun C => ((compSub C).filter fun e => e.1 = u).card).sum % 2 =
      (l.map fun C => if u ∈ C.1 then 1 else 0).sum % 2 := fun l => by
    induction l with | nil => simp | cons C cs ih =>
      rw [map_cons, sum_cons, map_cons, sum_cons]; have hc := hcompD C u; omega
  have hsum : ∀ l : List Comps, l.Nodup → ⟨graphComp x u, huC⟩ ∈ l →
      (l.map fun C => if u ∈ C.1 then 1 else 0).sum = 1 := fun l hnd hm => by
    induction l with | nil => simp at hm | cons C cs ih =>
      rcases nodup_cons.mp hnd with ⟨hnot, hnd'⟩; simp only [map_cons, sum_cons]; rcases mem_cons.mp hm with rfl | hm'
      · have h0 : (cs.map fun C => if u ∈ C.1 then 1 else 0).sum = 0 := List.sum_eq_zero_iff.mpr fun z hz => by
          obtain ⟨C', hC', rfl⟩ := mem_map.mp hz; simp [((huniq C').not.mpr fun heq => hnot (heq ▸ hC'))]
        simp [(huniq _).mpr rfl, h0]
      · simp [(huniq C).not.mpr (fun h => hnot (h ▸ hm')), ih hnd' hm']
  rw [hmod, hsum Comps.attach.toList (nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_attach _ _))]
/-- **Odd-Factor Connected-Component Characterization (`oddFactorFn_iff_even_components`):** A graph `x : Assignment (m
* m)` has a spanning odd factor iff every connected component `graphComp x u` has even cardinality (`|C_u| % 2 = 0`). -/
theorem oddFactorFn_iff_even_components {m : Nat} (x : Assignment (m * m)) :
    oddFactorFn m x = true ↔ ∀ u : Fin m, (graphComp x u).card % 2 = 0 := by
  refine ⟨fun hx u => ?_, oddFactor_of_even_components x⟩
  unfold oddFactorFn at hx; rw [decide_eq_true_iff] at hx; obtain ⟨H, hHE, hHdeg⟩ := hx
  exact symm_subgraph_card_even x H (graphComp x u) hHE (fun e heH heCu => mem_graphComp_iff.mpr
    (graph_reachable_trans x (mem_graphComp_iff.mp heCu) ⟨1, WalkLe.step (hHE e heH).1 (WalkLe.refl 0 e.2)⟩))
    fun v _ => hHdeg v
/-- `N`-bit input encoding of `Odd`: interprets the first `(Nat.sqrt N)^2` bits of `x : Fin N → Bool`
as the adjacency matrix of an undirected graph on `Nat.sqrt N` vertices. -/
def oddFactorInput (N : Nat) (x : Fin N → Bool) : Bool :=
  oddFactorFn (Nat.sqrt N) fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.sqrt_le N)⟩
private def trivialSpaceMachine (N : Nat) : SpaceMachine N := ⟨1, 0, by decide, 0, 0, fun _ => .unconditional 0⟩
private def mapDetTransition {N A B : Nat} (f : Fin A → Fin B) : DetTransition N A → DetTransition N B
  | .unconditional next => .unconditional (f next) | .branch i ifFalse ifTrue => .branch i (f ifFalse) (f ifTrue)
private theorem mapDetTransition_step {N A B : Nat} (f : Fin A → Fin B) (tr : DetTransition N A) (x : Fin N → Bool) :
    (mapDetTransition f tr).step x = f (tr.step x) := by
  cases tr with
  | unconditional _ => rfl | branch i _ _ => dsimp only [mapDetTransition, DetTransition.step]; cases x i <;> rfl
private theorem spaceMachine_accepts_iff_lt {N : Nat} (M : SpaceMachine N) (x : Fin N → Bool) :
    M.accepts x ↔ ∃ t < M.numConfigs, M.run x t = M.accept := by
  classical
  refine ⟨fun hacc => ?_, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩; let t₀ := Nat.find hacc
  have ht₀ : M.run x t₀ = M.accept := Nat.find_spec hacc; by_contra hnone; push Not at hnone
  have hge : M.numConfigs ≤ t₀ := by by_contra hlt; exact hnone t₀ (Nat.lt_of_not_ge hlt) ht₀
  obtain ⟨i, j, hij_ne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (M.numConfigs + 1) => M.run x a.val) (by simp)
  wlog hij : i.val < j.val
  · exact this M x hacc ht₀ hnone hge j i hij_ne.symm heq.symm (by have := Fin.ext_iff.not.mp hij_ne; omega)
  exact Nat.find_min hacc (by omega : t₀ - (j.val - i.val) < t₀) (by
    dsimp only [SpaceMachine.run] at heq ht₀ ⊢
    rw [show t₀ - (j.val - i.val) = i.val + (t₀ - j.val) by omega, SpaceMachine.runFrom_add, heq,
      ← SpaceMachine.runFrom_add, show j.val + (t₀ - j.val) = t₀ by omega]; exact ht₀)
private theorem spaceMachine_accepts_of_reach_loop {N : Nat} (M : SpaceMachine N)
    (x : Fin N → Bool) (b : Bool) (halt : Fin M.numConfigs) (t : Nat)
    (hreach : M.run x t = if b then M.accept else halt) (hne : halt ≠ M.accept)
    (hloopA : M.step x M.accept = M.accept) (hloopR : M.step x halt = halt) :
    M.accepts x ↔ b = true := by
  have hfix : ∀ u (hstep : M.step x u = u) n, M.runFrom x u n = u := fun u hs n => by
    induction n with | zero => rfl | succ n ih => rw [SpaceMachine.runFrom, hs, ih]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun hb => by rw [hb] at hreach; exact ⟨t, hreach⟩⟩; by_contra hbf
  rw [Bool.eq_false_iff.mpr hbf] at hreach; simp only [Bool.false_eq_true, ↓reduceIte] at hreach; by_cases hle : n ≤ t
  · have h1 := SpaceMachine.runFrom_add M x M.start n (t - n); rw [show n + (t - n) = t by omega] at h1
    change M.run x t = M.runFrom x (M.run x n) (t - n) at h1; rw [hn, hfix M.accept hloopA, hreach] at h1; exact hne h1
  · have h1 := SpaceMachine.runFrom_add M x M.start t (n - t); rw [show t + (n - t) = n by omega] at h1
    change M.run x n = M.runFrom x (M.run x t) (n - t) at h1; rw [hreach, hfix halt hloopR, hn] at h1; exact hne h1.symm
private abbrev OddOracleState (m S : Nat) : Type := Bool ⊕ (Fin m × Fin m × Bool × Fin (2 ^ S + 1) × Fin (2 ^ S))
private noncomputable def oddOracleEquiv (m S : Nat) :
    OddOracleState m S ≃ Fin (Fintype.card (OddOracleState m S)) := Fintype.equivFin (OddOracleState m S)
private def oddOracleLiftQ {N S : Nat} (R : Fin (Nat.sqrt N) → Fin (Nat.sqrt N) → SpaceMachine N)
    (hS : ∀ u v, (R u v).space ≤ S) (u v : Fin (Nat.sqrt N)) (q : Fin (R u v).numConfigs) : Fin (2 ^ S) :=
  ⟨q.val, Nat.lt_of_lt_of_le q.isLt ((R u v).configs_le.trans (Nat.pow_le_pow_right (by omega) (hS u v)))⟩
private def oddOracleAfterPair {N S : Nat} (hm : 1 ≤ Nat.sqrt N)
    (R : Fin (Nat.sqrt N) → Fin (Nat.sqrt N) → SpaceMachine N) (hS : ∀ u v, (R u v).space ≤ S)
    (u v : Fin (Nat.sqrt N)) (par' : Bool) : OddOracleState (Nat.sqrt N) S :=
  let m := Nat.sqrt N; if hv : v.val + 1 < m then
    .inr (u, ⟨v.val + 1, hv⟩, par', 0, oddOracleLiftQ R hS u ⟨v.val + 1, hv⟩ (R u ⟨v.val + 1, hv⟩).start)
  else if par' then .inl false else if hu : u.val + 1 < m then
    .inr (⟨u.val + 1, hu⟩, ⟨0, hm⟩, false, 0,
      oddOracleLiftQ R hS ⟨u.val + 1, hu⟩ ⟨0, hm⟩ (R ⟨u.val + 1, hu⟩ ⟨0, hm⟩).start)
  else .inl true
private noncomputable def oddFactorMachineOfOracle {N S : Nat} (hm : 1 ≤ Nat.sqrt N)
    (R : Fin (Nat.sqrt N) → Fin (Nat.sqrt N) → SpaceMachine N) (hS : ∀ u v, (R u v).space ≤ S) : SpaceMachine N :=
  let m := Nat.sqrt N; let K := 2 ^ S; let e := oddOracleEquiv m S
  { numConfigs := Fintype.card (OddOracleState m S), space := 2 * Nat.clog 2 m + 2 * S + 4
    configs_le := by
      have hm_le : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
      have hcard : Fintype.card (OddOracleState m S) = 2 + m * (m * (2 * ((K + 1) * K))) := by
        dsimp only [K]; simp [OddOracleState, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      have hK2 : 2 ≤ 2 ^ (2 * Nat.clog 2 m + 2 * S + 2) :=
        (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hm2 : m * m ≤ 2 ^ (2 * Nat.clog 2 m) := by rw [two_mul, pow_add]; exact Nat.mul_le_mul hm_le hm_le
      have hKS : (K + 1) * K ≤ 2 ^ (2 * S + 1) := by
        have : 1 ≤ K := Nat.one_le_two_pow; exact (Nat.mul_le_mul_right K (by omega : K + 1 ≤ 2 * K)).trans_eq
          (by dsimp only [K]; rw [mul_assoc, ← pow_add, ← two_mul, pow_succ, mul_comm])
      have h1 : 2 + 2 * ((m * m) * ((K + 1) * K)) ≤ 2 + 2 ^ (2 * Nat.clog 2 m + 2 * S + 2) := by
        have hle := Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hm2 hKS)) 2
        have hpow : 2 * 2 ^ (2 * Nat.clog 2 m + (2 * S + 1)) = 2 ^ (2 * Nat.clog 2 m + 2 * S + 2) :=
          (pow_succ' 2 _).symm.trans (congrArg (2 ^ ·) (by omega))
        rw [← pow_add, hpow] at hle; exact hle
      rw [hcard, show 2 + m * (m * (2 * ((K + 1) * K))) = 2 + 2 * ((m * m) * ((K + 1) * K)) by ring,
        show 2 * Nat.clog 2 m + 2 * S + 4 = (2 * Nat.clog 2 m + 2 * S + 2) + 2 by omega, pow_add]; omega
    start := e (.inr (⟨0, hm⟩, ⟨0, hm⟩, false, 0, oddOracleLiftQ R hS ⟨0, hm⟩ ⟨0, hm⟩ (R ⟨0, hm⟩ ⟨0, hm⟩).start))
    accept := e (.inl true)
    trans := fun idx => match e.symm idx with
      | .inl b => .unconditional (e (.inl b)) | .inr (u, v, par, step, q) =>
          if hq : q.val < (R u v).numConfigs then
            let qR : Fin (R u v).numConfigs := ⟨q.val, hq⟩
            if qR = (R u v).accept then .unconditional (e (oddOracleAfterPair hm R hS u v (!par)))
            else if step.val = K then .unconditional (e (oddOracleAfterPair hm R hS u v par))
            else if hs : step.val < K then mapDetTransition (fun q' =>
              e (.inr (u, v, par, ⟨step.val + 1, by omega⟩, oddOracleLiftQ R hS u v q'))) ((R u v).trans qR)
            else .unconditional (e (.inl false))
          else .unconditional (e (.inl false)) }
private theorem spaceMachine_runFrom_trans {N : Nat} (M : SpaceMachine N) (x : Fin N → Bool)
    {c₁ c₂ c₃ : Fin M.numConfigs} {a b : Nat} (ha : M.runFrom x c₁ a = c₂) (hb : M.runFrom x c₂ b = c₃) :
    M.runFrom x c₁ (a + b) = c₃ :=
  (SpaceMachine.runFrom_add M x c₁ a b).trans ((congrArg (fun z => M.runFrom x z b) ha).trans hb)
private noncomputable def oddOracleCfg {N S : Nat} (hm : 1 ≤ Nat.sqrt N)
    (R : Fin (Nat.sqrt N) → Fin (Nat.sqrt N) → SpaceMachine N) (hS : ∀ u v, (R u v).space ≤ S)
    (s : OddOracleState (Nat.sqrt N) S) : Fin (oddFactorMachineOfOracle hm R hS).numConfigs :=
  oddOracleEquiv (Nat.sqrt N) S s
private theorem oddOracleCfg_injective {N S : Nat} (hm : 1 ≤ Nat.sqrt N)
    (R : Fin (Nat.sqrt N) → Fin (Nat.sqrt N) → SpaceMachine N) (hS : ∀ u v, (R u v).space ≤ S) :
    Function.Injective (oddOracleCfg hm R hS) := (oddOracleEquiv (Nat.sqrt N) S).injective
private theorem card_filter_ge_head {m : Nat} (P : Fin m → Bool) (vi : Nat) (hvl : vi < m) :
    (univ.filter fun w : Fin m => vi ≤ w.val ∧ P w = true).card = (if P ⟨vi, hvl⟩ = true then 1 else 0) +
      (univ.filter fun w : Fin m => vi + 1 ≤ w.val ∧ P w = true).card := by
  classical
  let v : Fin m := ⟨vi, hvl⟩; let tail := univ.filter fun w : Fin m => vi + 1 ≤ w.val ∧ P w = true
  have hvnot : v ∉ tail := fun h => by have := (mem_filter.mp h).2.1; change vi + 1 ≤ vi at this; omega
  by_cases hR : P v = true
  · rw [show (univ.filter fun w : Fin m => vi ≤ w.val ∧ P w = true) = insert v tail by
      ext w; simp only [tail, mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun ⟨hw, hRw⟩ => if hwv : w = v then Or.inl hwv
          else Or.inr ⟨by have := Fin.ext_iff.not.mp hwv; change w.val ≠ vi at this; omega, hRw⟩,
        fun h => h.elim (fun he => he ▸ ⟨le_rfl, hR⟩) fun ⟨hw, hRw⟩ => ⟨by omega, hRw⟩⟩,
      card_insert_of_notMem hvnot]; simp only [v, hR, ↓reduceIte]; dsimp only [tail]; omega
  · rw [show (univ.filter fun w : Fin m => vi ≤ w.val ∧ P w = true) = tail by
      ext w; simp only [tail, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hw, hRw⟩ => ⟨by by_contra hlt; exact hR ((Fin.ext (by change w.val = vi; omega) : w = v) ▸ hRw), hRw⟩,
        fun ⟨hw, hRw⟩ => ⟨by omega, hRw⟩⟩]
    simp only [v, hR, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
private theorem oddFactorMachineOfOracle_accepts {N S : Nat} (hm : 1 ≤ Nat.sqrt N)
    (R : Fin (Nat.sqrt N) → Fin (Nat.sqrt N) → SpaceMachine N) (hS : ∀ u v, (R u v).space ≤ S)
    (hAcc : ∀ u v x, (R u v).accepts x ↔ Borodin77DepthSpaceCore.Reachable
      (graphEdge fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le N)⟩) u v) (x : Fin N → Bool) :
    (oddFactorMachineOfOracle hm R hS).accepts x ↔ oddFactorInput N x = true := by
  classical
  let K := 2 ^ S; let cfg := oddOracleCfg hm R hS; let M := oddFactorMachineOfOracle hm R hS
  let xE : Assignment (Nat.sqrt N * Nat.sqrt N) := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le N)⟩
  let Rch := Borodin77DepthSpaceCore.Reachable (graphEdge xE)
  let liftQ := oddOracleLiftQ R hS; let afterPair := oddOracleAfterPair hm R hS
  let runM : OddOracleState (Nat.sqrt N) S → Nat → Fin M.numConfigs := fun s t => M.runFrom x (cfg s) t
  have hstep_inl : ∀ b, M.step x (cfg (.inl b)) = cfg (.inl b) := fun b => by
    dsimp only [M, SpaceMachine.step, oddFactorMachineOfOracle, cfg, oddOracleCfg]; rw [Equiv.symm_apply_apply]; rfl
  have hpair_run : ∀ (u v : Fin (Nat.sqrt N)) (par : Bool) (rem st : Nat) (hst : st + rem = K),
      (∀ t < st, (R u v).run x t ≠ (R u v).accept) → ∃ nsteps,
      runM (.inr (u, v, par, ⟨st, by omega⟩, liftQ u v ((R u v).run x st))) nsteps =
        cfg (afterPair u v (xor par (decide (Rch u v)))) := by
    intro u v par rem; let r := R u v
    let runFin (st : Nat) : Fin r.numConfigs := ⟨(r.run x st).val, (r.run x st).isLt⟩
    have hst_step : ∀ st hst, M.step x (cfg (.inr (u, v, par, ⟨st, hst⟩, liftQ u v (r.run x st)))) =
        if hacc : runFin st = r.accept then cfg (afterPair u v (!par))
        else if hstK : st = K then cfg (afterPair u v par)
        else cfg (.inr (u, v, par, ⟨st + 1, by omega⟩, liftQ u v (r.step x (r.run x st)))) := by
      intro st hst; dsimp only [M, SpaceMachine.step, oddFactorMachineOfOracle, cfg, oddOracleCfg]
      rw [Equiv.symm_apply_apply]; simp only [liftQ, oddOracleLiftQ, Fin.isLt, ↓reduceDIte, runFin, r]
      split_ifs <;> first | rfl | simp only [mapDetTransition_step] | omega
    induction rem with
    | zero =>
        intro st hst hno; obtain rfl : st = K := (by omega); have hacc_not : ¬ r.accepts x := by
          rw [spaceMachine_accepts_iff_lt]; rintro ⟨t, hlt, ht⟩
          exact hno t (Nat.lt_of_lt_of_le hlt (r.configs_le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (hS u v)))) ht
        have hnotR : ¬ Rch u v := fun h => hacc_not ((hAcc u v x).mpr h)
        have hne : runFin K ≠ r.accept := fun h => hacc_not ⟨K, Fin.ext (congrArg Fin.val h)⟩
        refine ⟨1, ?_⟩; change M.step x (cfg (.inr (u, v, par, ⟨K, by omega⟩, liftQ u v (r.run x K)))) = _
        rw [hst_step K (by omega), dite_eq_right_of_eq_false (eq_false hne), dite_eq_left_of_eq_true (eq_true rfl),
          decide_eq_false hnotR, Bool.xor_false]
    | succ rem ih =>
        intro st hst hno; by_cases heq : r.run x st = r.accept
        · refine ⟨1, ?_⟩; have hfin : runFin st = r.accept := Fin.ext (congrArg Fin.val heq)
          have hR : Rch u v := (hAcc u v x).mp ⟨st, heq⟩
          change M.step x (cfg (.inr (u, v, par, ⟨st, by omega⟩, liftQ u v (r.run x st)))) = _
          rw [hst_step st (by omega), dite_eq_left_of_eq_true (eq_true hfin), decide_eq_true hR, Bool.xor_true]
        · obtain ⟨ns, hns⟩ :=
            ih (st + 1) (by omega) fun t ht => if hlt : t < st then hno t hlt else (by omega : t = st) ▸ heq
          refine ⟨1 + ns, spaceMachine_runFrom_trans _ x ?_ hns⟩; dsimp only [SpaceMachine.runFrom]
          have hne_acc : runFin st ≠ r.accept := fun h => heq (Fin.ext (congrArg Fin.val h))
          rw [hst_step st (by omega)]; split_ifs with h1 h2
          · exact absurd h1 hne_acc
          · omega
          · exact congrArg (fun q => cfg (.inr (u, v, par, ⟨st + 1, _⟩, liftQ u v q)))
              (SpaceMachine.runFrom_add r x r.start st 1).symm
  have hrow_run : ∀ (u : Fin (Nat.sqrt N)) (rem vi : Nat) (par : Bool) (hvi : vi + rem = Nat.sqrt N)
      (hvl : vi < Nat.sqrt N), ∃ nsteps,
      runM (.inr (u, ⟨vi, hvl⟩, par, 0, liftQ u ⟨vi, hvl⟩ (R u ⟨vi, hvl⟩).start)) nsteps =
        let finalPar := xor par ((univ.filter fun v : Fin (Nat.sqrt N) => vi ≤ v.val ∧ Rch u v).card % 2 == 1)
        cfg (if finalPar then .inl false else if hu : u.val + 1 < Nat.sqrt N then
            .inr (⟨u.val + 1, hu⟩, ⟨0, hm⟩, false, 0, liftQ ⟨u.val + 1, hu⟩ ⟨0, hm⟩ (R ⟨u.val + 1, hu⟩ ⟨0, hm⟩).start)
          else .inl true) := by
    intro u rem; induction rem with | zero => intro vi par hvi hvl; omega | succ rem ih =>
      intro vi par hvi hvl; let v : Fin (Nat.sqrt N) := ⟨vi, hvl⟩; let p' := xor par (decide (Rch u v))
      obtain ⟨n1, hn1⟩ := hpair_run u v par K 0 (Nat.zero_add K) (fun _ h => absurd h (Nat.not_lt_zero _))
      have hfilt := card_filter_ge_head (fun w : Fin (Nat.sqrt N) => decide (Rch u w)) vi hvl
      simp only [decide_eq_true_eq] at hfilt; by_cases hlast : vi + 1 < Nat.sqrt N
      · obtain ⟨n2, hn2⟩ := ih (vi + 1) p' (by omega) hlast
        have hap : afterPair u v p' =
            .inr (u, ⟨vi + 1, hlast⟩, p', 0, liftQ u ⟨vi + 1, hlast⟩ (R u ⟨vi + 1, hlast⟩).start) :=
          by simp only [afterPair, oddOracleAfterPair, liftQ, v, hlast, ↓reduceDIte]
        refine ⟨n1 + n2, spaceMachine_runFrom_trans _ x (hn1.trans (congrArg cfg hap)) (hn2.trans (congrArg cfg ?_))⟩
        rw [hfilt]; rcases Nat.mod_two_eq_zero_or_one (univ.filter fun w : Fin (Nat.sqrt N) =>
            vi + 1 ≤ w.val ∧ Rch u w).card with hd | hd <;>
          (rw [Nat.add_mod, hd]; by_cases hR : Rch u v <;> cases par <;> simp [p', v, hR])
      · have hap : afterPair u v p' = if p' then .inl false else if hu : u.val + 1 < Nat.sqrt N then
            .inr (⟨u.val + 1, hu⟩, ⟨0, hm⟩, false, 0, liftQ ⟨u.val + 1, hu⟩ ⟨0, hm⟩ (R ⟨u.val + 1, hu⟩ ⟨0, hm⟩).start)
            else .inl true := by simp only [afterPair, oddOracleAfterPair, liftQ, v, hlast, ↓reduceDIte]
        have htail0 : (univ.filter fun w : Fin (Nat.sqrt N) => vi + 1 ≤ w.val ∧ Rch u w).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro w _; omega
        rw [htail0, Nat.add_zero] at hfilt; refine ⟨n1, (hn1.trans (congrArg cfg hap)).trans (congrArg cfg ?_)⟩
        rw [hfilt]; by_cases hR : Rch u v <;> cases par <;> simp [p', v, hR]
  have houter : ∀ (rem ui : Nat) (hui : ui + rem = Nat.sqrt N) (hul : ui < Nat.sqrt N),
      ∃ nsteps, runM (.inr (⟨ui, hul⟩, ⟨0, hm⟩, false, 0, liftQ ⟨ui, hul⟩ ⟨0, hm⟩ (R ⟨ui, hul⟩ ⟨0, hm⟩).start)) nsteps =
        cfg (.inl (decide (∀ u : Fin (Nat.sqrt N), ui ≤ u.val → (graphComp xE u).card % 2 = 0))) := by
    intro rem; induction rem with | zero => intro ui hui hul; omega | succ rem ih =>
      intro ui hui hul; let u : Fin (Nat.sqrt N) := ⟨ui, hul⟩
      obtain ⟨n1, hn1⟩ := hrow_run u (Nat.sqrt N) 0 false (Nat.zero_add (Nat.sqrt N)) hm
      rw [show (univ.filter fun v : Fin (Nat.sqrt N) => 0 ≤ v.val ∧ Rch u v) = graphComp xE u from
        by ext v; simp [mem_graphComp_iff, Rch], Bool.false_xor] at hn1
      by_cases hc : (graphComp xE u).card % 2 = 0
      · simp only [show ¬ ((graphComp xE u).card % 2 == 1) by simp only [beq_iff_eq]; omega,
          Bool.false_eq_true, ↓reduceIte] at hn1
        by_cases hlast : ui + 1 < Nat.sqrt N
        · obtain ⟨n2, hn2⟩ := ih (ui + 1) (by omega) hlast; simp only [u, hlast, ↓reduceDIte] at hn1
          refine ⟨n1 + n2, spaceMachine_runFrom_trans _ x hn1 (hn2.trans (congrArg cfg (congrArg Sum.inl ?_)))⟩
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          · exact ⟨fun h w hw => if hw0 : w = u then hw0 ▸ hc else h w (by
              have := Fin.ext_iff.not.mp hw0; change w.val ≠ ui at this; omega), fun h w hw => h w (by omega)⟩
        · simp only [u, hlast, ↓reduceDIte] at hn1
          exact ⟨n1, hn1.trans (congrArg cfg (congrArg Sum.inl (Bool.eq_iff_iff.mpr
            (by simp only [decide_eq_true_eq]
                exact ⟨fun _ w _ => (Fin.ext (by change w.val = ui; omega) : w = u) ▸ hc, fun _ => trivial⟩))))⟩
      · simp only [show ((graphComp xE u).card % 2 == 1) = true by simp only [beq_iff_eq]; omega, ↓reduceIte] at hn1
        exact ⟨n1, hn1.trans (congrArg cfg (congrArg Sum.inl (Bool.eq_iff_iff.mpr
          (by simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff, not_forall]; exact ⟨u, le_rfl, hc⟩))))⟩
  obtain ⟨tEnd, htEnd⟩ := houter (Nat.sqrt N) 0 (Nat.zero_add _) hm
  have hif : oddFactorInput N x = decide (∀ u : Fin (Nat.sqrt N), 0 ≤ u.val → (graphComp xE u).card % 2 = 0) :=
    Bool.eq_iff_iff.mpr (by
      simp only [oddFactorInput, oddFactorFn_iff_even_components, decide_eq_true_eq]
      exact ⟨fun h u _ => h u, fun h u => h u (Nat.zero_le _)⟩)
  have hgoal : M.run x tEnd = if oddFactorInput N x then M.accept else cfg (.inl false) := by
    rw [hif]; change runM (.inr (⟨0, hm⟩, ⟨0, hm⟩, false, 0, liftQ ⟨0, hm⟩ ⟨0, hm⟩ (R ⟨0, hm⟩ ⟨0, hm⟩).start)) tEnd = _
    rw [htEnd]; cases decide (∀ u : Fin (Nat.sqrt N), 0 ≤ u.val → (graphComp xE u).card % 2 = 0) <;> rfl
  exact spaceMachine_accepts_of_reach_loop M x (oddFactorInput N x) (cfg (.inl false)) tEnd hgoal
    (fun h => by cases Sum.inl.inj (oddOracleCfg_injective hm R hS h)) (hstep_inl true) (hstep_inl false)
/-- **Logspace Reduction `USTCON ∈ L → Odd ∈ L` (`oddFactor_in_L_of_ustcon_in_L`):**
Given any family `R N s t` of deterministic `O(log N)`-space `SpaceMachine N`s deciding undirected
`s-t` reachability on `Nat.sqrt N`-vertex graphs, `oddFactorInput` belongs to `InL`. -/
theorem oddFactor_in_L_of_ustcon_in_L (c_r : Nat) (R : (N : Nat) → Fin (Nat.sqrt N) → Fin (Nat.sqrt N) → SpaceMachine N)
    (hR_sp : ∀ N s t, (R N s t).space ≤ c_r * (Nat.log2 (N + 2) + 1))
    (hR_acc : ∀ N s t x, (R N s t).accepts x ↔ Borodin77DepthSpaceCore.Reachable
        (graphEdge fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le N)⟩) s t) :
    InL oddFactorInput := by
  refine ⟨2 + 2 * c_r + 4, fun N => if hm : 1 ≤ Nat.sqrt N then
      oddFactorMachineOfOracle hm (R N) (hR_sp N) else trivialSpaceMachine N, fun N => ?_⟩
  by_cases hm : 1 ≤ Nat.sqrt N
  · simp only [id, hm, ↓reduceDIte]
    have hclog : Nat.clog 2 (Nat.sqrt N) ≤ Nat.log2 (N + 2) + 1 := Nat.clog_le_of_le_pow (by
      have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (N + 2); rw [← Nat.log2_eq_log_two] at hlt
      exact (Nat.sqrt_le_self N).trans (by omega))
    refine ⟨?_, oddFactorMachineOfOracle_accepts hm (R N) (hR_sp N) (hR_acc N)⟩
    dsimp only [oddFactorMachineOfOracle]; have h1 : 1 ≤ Nat.log2 (N + 2) + 1 := Nat.le_add_left 1 _
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 c_r]; omega
  · simp only [hm, ↓reduceDIte, id]; refine ⟨Nat.zero_le _, fun x => ?_⟩; have hm0 : Nat.sqrt N = 0 := by omega
    have hx : oddFactorInput N x = true := by
      simp only [oddFactorInput, oddFactorFn_iff_even_components]; intro u; exact Fin.elim0 (u.cast hm0)
    rw [hx]; exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
/-- Port graph on `m` vertices (`d = m`) induced by `graphEdge x`. -/
def graphPortGraph {m : Nat} (x : Assignment (m * m)) : PortGraph m m where
  rot := fun (u, p) => if graphEdge x u p = true then (p, u) else (u, p)
  rot_invol := fun (u, p) => by by_cases h : graphEdge x u p = true <;> simp [h, graphEdge_symm x p u]
private theorem portGraph_walk_to_walkLe {m : Nat} (x : Assignment (m * m)) {s t : Fin m} {k : Nat}
    (hk : ReachableIn (graphPortGraph x).toUndirGraph s t k) :
    Borodin77DepthSpaceCore.Reachable (graphEdge x) s t := by
  induction hk with | refl => exact ⟨0, WalkLe.refl 0 _⟩ | step hadj _ ih =>
      refine graph_reachable_trans x ?_ ih
      dsimp only [PortGraph.toUndirGraph, graphPortGraph] at hadj; rcases hadj with ⟨p, hp⟩
      dsimp only at hp; split_ifs at hp with he
      · rw [← hp]; exact ⟨1, WalkLe.step he (WalkLe.refl 0 p)⟩
      · rw [← hp]; exact ⟨0, WalkLe.refl 0 _⟩
private theorem walkLe_to_portGraph {m : Nat} (x : Assignment (m * m)) {k : Nat} {s t : Fin m}
    (hw : WalkLe (graphEdge x) k s t) :
    AKLLR79GraphRandomWalkCore.Reachable (graphPortGraph x).toUndirGraph s t := by
  induction hw with | refl => exact AKLLR79GraphRandomWalkCore.reachable_refl _ _ | @step _ _ w _ h _ ih =>
      exact AKLLR79GraphRandomWalkCore.reachable_trans _
        ⟨1, ReachableIn.step ⟨w, by simp [PortGraph.toUndirGraph, graphPortGraph, h]⟩ (ReachableIn.refl _)⟩ ih
private theorem graphPortGraph_reachable_iff {m : Nat} (x : Assignment (m * m)) (s t : Fin m) :
    AKLLR79GraphRandomWalkCore.Reachable (graphPortGraph x).toUndirGraph s t ↔
      Borodin77DepthSpaceCore.Reachable (graphEdge x) s t :=
  ⟨fun ⟨_, hk⟩ => portGraph_walk_to_walkLe x hk, fun ⟨_, hk⟩ => walkLe_to_portGraph x hk⟩
private abbrev WalkReachState (m L : Nat) : Type := Bool ⊕ (Fin m × Fin (L + 1) × Fin 2 × Bool)
private noncomputable def walkReachEquiv (m L : Nat) :
    WalkReachState m L ≃ Fin (Fintype.card (WalkReachState m L)) := Fintype.equivFin (WalkReachState m L)
private noncomputable def walkReachMachine {N : Nat}
    (U : List (Fin (Nat.sqrt N))) (s t : Fin (Nat.sqrt N)) : SpaceMachine N :=
  let m := Nat.sqrt N; let e := walkReachEquiv m U.length
  let liftI : Fin (m * m) → Fin N := fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.sqrt_le N)⟩
  { numConfigs := Fintype.card (WalkReachState m U.length)
    space := Nat.clog 2 m + Nat.clog 2 (U.length + 1) + 4
    configs_le := by
      have hc : Fintype.card (WalkReachState m U.length) = 2 + 4 * (m * (U.length + 1)) := by
        simp [WalkReachState, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
      have h3 := (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two m)
        (Nat.le_pow_clog Nat.one_lt_two (U.length + 1))).trans_eq (pow_add _ _ _).symm
      have h4 : 2 ≤ 2 ^ (Nat.clog 2 m + Nat.clog 2 (U.length + 1) + 2) :=
        (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have h5 : 2 + 4 * (m * (U.length + 1)) ≤ 2 + 2 ^ (Nat.clog 2 m + Nat.clog 2 (U.length + 1) + 2) := by
        rw [show Nat.clog 2 m + Nat.clog 2 (U.length + 1) + 2 = (Nat.clog 2 m + Nat.clog 2 (U.length + 1)) + 2
          by omega, pow_add]; omega
      rw [hc, show Nat.clog 2 m + Nat.clog 2 (U.length + 1) + 4 = (Nat.clog 2 m + Nat.clog 2 (U.length + 1) + 2) + 2
        by omega, pow_add]; omega
    start := e (.inr (s, 0, 0, decide (s = t))), accept := e (.inl true)
    trans := fun idx => match e.symm idx with
      | .inl b => .unconditional (e (.inl b)) | .inr (v, k, sub, acc) =>
          if hk : k.val < U.length then
            let p := U[k.val]'hk
            let nextV (v' : Fin m) : WalkReachState m U.length :=
              .inr (v', ⟨k.val + 1, by omega⟩, 0, acc || decide (v' = t))
            if v = p then .unconditional (e (nextV v))
            else if sub.val = 0 then .branch (liftI (bipIdx m v p)) (e (.inr (v, k, 1, acc))) (e (nextV p))
            else .branch (liftI (bipIdx m p v)) (e (nextV v)) (e (nextV p))
          else .unconditional (e (.inl acc)) }
private noncomputable def walkReachCfg {N : Nat} (U : List (Fin (Nat.sqrt N))) (s t : Fin (Nat.sqrt N))
    (st : WalkReachState (Nat.sqrt N) U.length) : Fin (walkReachMachine U s t).numConfigs :=
  walkReachEquiv (Nat.sqrt N) U.length st
private theorem walkReachMachine_accepts {N : Nat}
    (U : List (Fin (Nat.sqrt N))) (s t : Fin (Nat.sqrt N)) (x : Fin N → Bool) : (walkReachMachine U s t).accepts x ↔
      walkCheckU (graphPortGraph fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le N)⟩) t s U = true := by
  classical
  let M := walkReachMachine U s t
  let liftI : Fin (Nat.sqrt N * Nat.sqrt N) → Fin N := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le N)⟩
  let xE : Assignment (Nat.sqrt N * Nat.sqrt N) := fun i => x (liftI i)
  let G := graphPortGraph xE; let cfg := walkReachCfg U s t
  let runM : WalkReachState (Nat.sqrt N) U.length → Nat → Fin M.numConfigs := fun st k => M.runFrom x (cfg st) k
  have hstep_inl : ∀ b, M.step x (cfg (.inl b)) = cfg (.inl b) := fun b => by
    dsimp only [M, SpaceMachine.step, walkReachMachine, cfg, walkReachCfg]; rw [Equiv.symm_apply_apply]; rfl
  have haux : ∀ (rem ki : Nat) (hki : ki + rem = U.length) (v : Fin (Nat.sqrt N)) (acc : Bool),
      ∃ nsteps, runM (.inr (v, ⟨ki, by omega⟩, 0, acc)) nsteps =
        cfg (.inl (walkCheckAux G t v acc (U.drop ki))) := by
    intro rem; induction rem with
    | zero =>
        intro ki hki v acc; have hkeq : ki = U.length := (by omega); subst hkeq; rw [drop_length]; refine ⟨1, ?_⟩
        dsimp only [runM, M, SpaceMachine.runFrom, SpaceMachine.step, walkReachMachine, cfg, walkReachCfg]
        rw [Equiv.symm_apply_apply]; simp only [Nat.lt_irrefl, ↓reduceDIte, DetTransition.step, walkCheckAux]
    | succ rem ih =>
        intro ki hki v acc; have hlt : ki < U.length := (by omega); let p := U[ki]'hlt
        let v' : Fin (Nat.sqrt N) := if graphEdge xE v p = true then p else v; have hv'_step : G.stepPort v p = v' := by
          by_cases h : graphEdge xE v p = true <;> simp [PortGraph.stepPort, G, graphPortGraph, v', h]
        have hstep2 : ∃ ns, runM (.inr (v, ⟨ki, by omega⟩, 0, acc)) ns =
            cfg (.inr (v', ⟨ki + 1, by omega⟩, 0, acc || decide (v' = t))) := by
          have hm0 : ∀ sub, M.step x (cfg (.inr (v, ⟨ki, by omega⟩, sub, acc))) =
              if v = p then cfg (.inr (v, ⟨ki + 1, by omega⟩, 0, acc || decide (v = t)))
              else if sub.val = 0 then DetTransition.step x (.branch (liftI (bipIdx (Nat.sqrt N) v p))
                (cfg (.inr (v, ⟨ki, by omega⟩, 1, acc))) (cfg (.inr (p, ⟨ki + 1, by omega⟩, 0, acc || decide (p = t)))))
              else DetTransition.step x (.branch (liftI (bipIdx (Nat.sqrt N) p v))
                (cfg (.inr (v, ⟨ki + 1, by omega⟩, 0, acc || decide (v = t))))
                (cfg (.inr (p, ⟨ki + 1, by omega⟩, 0, acc || decide (p = t))))) := fun sub => by
            dsimp only [M, SpaceMachine.step, walkReachMachine, cfg, walkReachCfg]; rw [Equiv.symm_apply_apply]
            simp only [p, hlt, ↓reduceDIte]; split_ifs <;> rfl
          by_cases hvp : v = p
          · refine ⟨1, ?_⟩; dsimp only [runM, SpaceMachine.runFrom]
            rw [show v' = v by simp [v', hvp, graphEdge_self], hm0 0]; simp [hvp]
          · by_cases hx1 : x (liftI (bipIdx (Nat.sqrt N) v p)) = true
            · refine ⟨1, ?_⟩; dsimp only [runM, SpaceMachine.runFrom]
              rw [show v' = p by simp [v', xE, graphEdge, hvp, hx1], hm0 0]; simp [hvp, DetTransition.step, hx1]
            · have hx1f := Bool.eq_false_iff.mpr hx1; refine ⟨2, ?_⟩
              have h1 : M.step x (cfg (.inr (v, ⟨ki, by omega⟩, 0, acc))) = cfg (.inr (v, ⟨ki, by omega⟩, 1, acc)) :=
                by rw [hm0 0]; simp [hvp, DetTransition.step, hx1f]
              change M.step x (M.step x _) = _; rw [h1, hm0 1]; simp [hvp]
              by_cases hx2 : x (liftI (bipIdx (Nat.sqrt N) p v)) = true
              · simp [v', xE, graphEdge, hvp, hx2, DetTransition.step]
              · have hx2f := Bool.eq_false_iff.mpr hx2; simp [v', xE, graphEdge, hvp, hx1f, hx2f, DetTransition.step]
        obtain ⟨n1, hn1⟩ := hstep2; obtain ⟨n2, hn2⟩ := ih (ki + 1) (by omega) v' (acc || decide (v' = t))
        exact ⟨n1 + n2, spaceMachine_runFrom_trans _ x hn1 (hn2.trans
          (by rw [drop_eq_getElem_cons hlt, ← hv'_step]; rfl))⟩
  obtain ⟨tEnd, htEnd⟩ := haux U.length 0 (Nat.zero_add U.length) s (decide (s = t)); rw [drop_zero] at htEnd
  have hgoal : M.run x tEnd = if walkCheckU G t s U then M.accept else cfg (.inl false) := by
    dsimp only [SpaceMachine.run, runM] at htEnd ⊢
    rw [show M.start = cfg (.inr (s, ⟨0, Nat.zero_lt_succ _⟩, 0, decide (s = t))) from rfl, htEnd]
    change cfg (.inl (walkCheckU G t s U)) = _; cases walkCheckU G t s U <;> rfl
  exact spaceMachine_accepts_of_reach_loop M x (walkCheckU G t s U) (cfg (.inl false)) tEnd hgoal
    (fun h => by cases Sum.inl.inj ((walkReachEquiv _ _).injective h)) (hstep_inl true) (hstep_inl false)
/-- **Unconditional `Odd ∈ L/poly` (`oddFactor_in_L_poly`):** Using AKLLR ('79) polynomial-length universal traversal
sequences `U` (`|U| ≤ 36 * (N + 2)^3`), every input size `N` has a deterministic `O(log N)`-space `SpaceMachine` (`space
≤ 34 * (log2(N+2)+1)`) receiving `U` as polynomial-size advice that decides `oddFactorInput N` with zero error. -/
theorem oddFactor_in_L_poly : ∀ N : Nat, ∃ (U : List (Fin (Nat.sqrt N))) (M : SpaceMachine N),
      U.length ≤ 36 * (N + 2) ^ 3 ∧ M.space ≤ 34 * (Nat.log2 (N + 2) + 1) ∧
      ∀ x : Fin N → Bool, M.accepts x ↔ oddFactorInput N x = true := by
  intro N; by_cases hm : 1 ≤ Nat.sqrt N
  · obtain ⟨U, _, hUlen, _, hUacc⟩ := akllr79_ustcon_in_l_poly (Nat.sqrt N) (Nat.sqrt N) hm hm
    let m := Nat.sqrt N; let lg := Nat.log2 (N + 2) + 1; have hm2 : m * m ≤ N := Nat.sqrt_le N
    have hm_le_N : m ≤ N := Nat.sqrt_le_self N; have hlog_N : 1 ≤ lg := (by omega); have hNpow : N + 2 ≤ 2 ^ lg := by
      have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (N + 2); rw [← Nat.log2_eq_log_two] at hlt; exact le_of_lt hlt
    have hclog_m : Nat.clog 2 m ≤ lg := Nat.clog_le_of_le_pow (by omega)
    have hUlen_N : U.length ≤ 36 * (N + 2) ^ 3 := by
      have hsq : m * m ≤ 2 ^ (2 * m) := (Nat.mul_le_mul (nat_le_two_pow m) (nat_le_two_pow m)).trans_eq
        (by rw [← pow_add, two_mul])
      have h1 : Nat.log 2 (m * m) ≤ 2 * m := Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow
        (Nat.ne_of_gt (Nat.mul_pos hm hm)) (by have := (Nat.one_le_two_pow (n := 2 * m)); rw [pow_succ]; omega))
      have hlog : m * (Nat.log 2 (m * m) + 1) ≤ 3 * (N + 2) :=
        (Nat.mul_le_mul_left m (by omega : Nat.log 2 (m * m) + 1 ≤ 2 * m + 1)).trans (by
          rw [mul_add, mul_one, mul_left_comm]; omega)
      have hm4 : m ^ 4 ≤ (N + 2) ^ 2 := (by ring : m ^ 4 = (m * m) ^ 2) ▸ Nat.pow_le_pow_left (by omega) 2
      have h12 : 12 * m ^ 2 * m ^ 3 * (Nat.log 2 (m * m) + 1) = 12 * (m ^ 4 * (m * (Nat.log 2 (m * m) + 1))) := by ring
      exact (hUlen.trans_eq h12).trans ((Nat.mul_le_mul_left 12 (Nat.mul_le_mul hm4 hlog)).trans_eq (by ring))
    have hwalk_sp : ∀ s t, (walkReachMachine U s t).space ≤ 14 * lg := fun s t => by
      dsimp only [walkReachMachine]
      have hU1 : U.length + 1 ≤ 37 * (N + 2) ^ 3 := by have : 1 ≤ (N + 2) ^ 3 := Nat.pow_pos (by omega); omega
      have hclog_U := Nat.clog_le_of_le_pow (((hU1.trans (Nat.mul_le_mul (by decide : 37 ≤ 2 ^ 6)
        (Nat.pow_le_pow_left hNpow 3))).trans_eq (by rw [← Nat.pow_mul, ← pow_add])).trans
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) : U.length + 1 ≤ 2 ^ (9 * lg))
      change Nat.clog 2 m + Nat.clog 2 (U.length + 1) + 4 ≤ 14 * lg; omega
    refine ⟨U, oddFactorMachineOfOracle hm (walkReachMachine U) hwalk_sp, hUlen_N, ?_,
      oddFactorMachineOfOracle_accepts hm (walkReachMachine U) hwalk_sp fun s t x => by
        rw [walkReachMachine_accepts, hUacc, graphPortGraph_reachable_iff]⟩
    dsimp only [oddFactorMachineOfOracle]; change 2 * Nat.clog 2 m + 2 * (14 * lg) + 4 ≤ 34 * lg; omega
  · refine ⟨[], trivialSpaceMachine N, Nat.zero_le _, by simp [trivialSpaceMachine], fun x => ?_⟩
    have hm0 : Nat.sqrt N = 0 := (by omega)
    rw [show oddFactorInput N x = true by
      simp only [oddFactorInput, oddFactorFn_iff_even_components]; intro u; exact Fin.elim0 (u.cast hm0)]
    exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
private def emitXorGate {n : Nat} (b : BorBuilder n) (u v : Nat) : BorBuilder n × Nat :=
  let (b1, o) := b.emit (.or u v); let (b2, a) := b1.emit (.and u v)
  let (b3, na) := b2.emit (.not a); b3.emit (.and o na)
private theorem emitXorGate_spec {n : Nat} (b : BorBuilder n) (u v du dv : Nat) (hb : b.WellFormed)
    (hu : u < b.size) (hv : v < b.size) (hdu : depthWire b.gates u ≤ du) (hdv : depthWire b.gates v ≤ dv) :
    let res := emitXorGate b u v; b.IsPrefix res.1 ∧ res.1.WellFormed ∧ res.2 < res.1.size ∧ res.1.size ≤ b.size + 4 ∧
    depthWire res.1.gates res.2 ≤ max du dv + 3 ∧
    ∀ x : Fin n → Bool, evalWire res.1.gates x res.2 = xor (evalWire b.gates x u) (evalWire b.gates x v) := by
  dsimp only [emitXorGate]; let r1 := b.emit (.or u v); let r2 := r1.1.emit (.and u v); let r3 := r2.1.emit (.not r2.2)
  have p1 := b.emit_isPrefix (.or u v); have p2 := r1.1.emit_isPrefix (.and u v)
  have p3 := r2.1.emit_isPrefix (.not r2.2); have p4 := r3.1.emit_isPrefix (.and r1.2 r3.2)
  have hb1 := b.emit_wellFormed (g := .or u v) hb (by dsimp [BorGate.WellFormed]; exact ⟨hu, hv⟩)
  have hb2 := r1.1.emit_wellFormed (g := .and u v) hb1
    (by dsimp [BorGate.WellFormed]; exact ⟨Nat.lt_of_lt_of_le hu p1.size_le, Nat.lt_of_lt_of_le hv p1.size_le⟩)
  have ho1 : r1.2 < r1.1.size := by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _
  have ha2 : r2.2 < r2.1.size := by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _
  have hna3 : r3.2 < r3.1.size := by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _
  have hb3 := r2.1.emit_wellFormed (g := .not r2.2) hb2 ha2
  have hb4 := r3.1.emit_wellFormed (g := .and r1.2 r3.2) hb3 ⟨Nat.lt_of_lt_of_le ho1 (p2.trans p3).size_le, hna3⟩
  refine ⟨p1.trans (p2.trans (p3.trans p4)), hb4, by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _,
    by simp only [BorBuilder.emit_size]; omega, ?_, fun x => ?_⟩
  · rw [(r3.1.emit_and_spec r1.2 r3.2 (fun _ => false)).2, (p2.trans p3).depthWire_eq r1.2 ho1,
      (r2.1.emit_not_spec r2.2 (fun _ => false)).2, (r1.1.emit_and_spec u v (fun _ => false)).2,
      p1.depthWire_eq u hu, p1.depthWire_eq v hv, (b.emit_or_spec u v (fun _ => false)).2]; omega
  · rw [(r3.1.emit_and_spec r1.2 r3.2 x).1, (p2.trans p3).evalWire_eq x r1.2 ho1, (r2.1.emit_not_spec r2.2 x).1,
      (r1.1.emit_and_spec u v x).1, p1.evalWire_eq x u hu, p1.evalWire_eq x v hv, (b.emit_or_spec u v x).1]
    cases evalWire b.gates x u <;> cases evalWire b.gates x v <;> rfl
private def emitSplitTree {n : Nat} (op : BorBuilder n → Nat → Nat → BorBuilder n × Nat)
    (ident : Bool) (b : BorBuilder n) (ws : List Nat) : BorBuilder n × Nat :=
  match ws with
  | [] => b.emit (.const ident) | [w] => (b, w) | w1 :: w2 :: rest =>
      let half := (w1 :: w2 :: rest).length / 2; let (b1, wl) := emitSplitTree op ident b ((w1 :: w2 :: rest).take half)
      let (b2, wr) := emitSplitTree op ident b1 ((w1 :: w2 :: rest).drop half); op b2 wl wr
termination_by ws.length
decreasing_by all_goals (simp only [length_take, length_drop, length_cons]; omega)
private theorem foldr_opB_append (opB : Bool → Bool → Bool) (ident : Bool)
    (hassoc : ∀ a b c, opB (opB a b) c = opB a (opB b c)) (hidl : ∀ a, opB ident a = a) (_ : ∀ a, opB a ident = a)
    (l1 l2 : List Bool) : (l1 ++ l2).foldr opB ident = opB (l1.foldr opB ident) (l2.foldr opB ident) := by
  induction l1 with | nil => simp [hidl] | cons _ _ ih => simp only [cons_append, foldr_cons, ih, hassoc]
private theorem emitSplitTree_spec {n : Nat}
    (op : BorBuilder n → Nat → Nat → BorBuilder n × Nat) (opB : Bool → Bool → Bool) (ident : Bool)
    (hassoc : ∀ a b c, opB (opB a b) c = opB a (opB b c)) (hidl : ∀ a, opB ident a = a) (hidr : ∀ a, opB a ident = a)
    (sStep dStep : Nat) (hs1 : 1 ≤ sStep)
    (hop : ∀ (b : BorBuilder n) (u v du dv : Nat), b.WellFormed → u < b.size → v < b.size →
      depthWire b.gates u ≤ du → depthWire b.gates v ≤ dv → let res := op b u v
      b.IsPrefix res.1 ∧ res.1.WellFormed ∧ res.2 < res.1.size ∧ res.1.size ≤ b.size + sStep ∧
      depthWire res.1.gates res.2 ≤ max du dv + dStep ∧
      ∀ x : Fin n → Bool, evalWire res.1.gates x res.2 = opB (evalWire b.gates x u) (evalWire b.gates x v))
    (ws : List Nat) (b : BorBuilder n) (d : Nat) (hb : b.WellFormed)
    (hws : ∀ w ∈ ws, w < b.size ∧ depthWire b.gates w ≤ d) :
    let res := emitSplitTree op ident b ws; b.IsPrefix res.1 ∧ res.1.WellFormed ∧ res.2 < res.1.size ∧
    res.1.size ≤ b.size + (if ws.isEmpty then 1 else ws.length - 1) * sStep ∧
    depthWire res.1.gates res.2 ≤ d + Nat.clog 2 ws.length * dStep ∧
    ∀ x : Fin n → Bool, evalWire res.1.gates x res.2 = (ws.map (evalWire b.gates x)).foldr opB ident := by
  induction hlen : ws.length using Nat.strong_induction_on generalizing ws b d with | h m ih =>
    rcases ws with _ | ⟨w1, _ | ⟨w2, rest2⟩⟩
    · rw [← hlen, emitSplitTree]; exact ⟨b.emit_isPrefix _, b.emit_wellFormed (g := .const ident) hb trivial,
        by rw [b.emit_size]; exact Nat.lt_succ_self _, by simp [b.emit_size]; exact hs1,
        by rw [(b.emit_const_spec ident (fun _ => false)).2]; exact Nat.zero_le _,
        fun x => (b.emit_const_spec ident x).1⟩
    · rw [← hlen, emitSplitTree]; have hw := hws w1 mem_cons_self
      exact ⟨BorBuilder.IsPrefix.refl b, hb, hw.1, Nat.le_add_right _ _, Nat.le_trans hw.2 (Nat.le_add_right _ _),
        fun x => by rw [List.map_singleton, List.foldr_cons, List.foldr_nil, hidr]⟩
    · let xs := w1 :: w2 :: rest2; let half := xs.length / 2
      have hl_len : (xs.take half).length = half := length_take_of_le (Nat.div_le_self _ _)
      have hr_len : (xs.drop half).length = xs.length - half := length_drop
      have ih1 := ih half (by dsimp [half, xs] at hlen ⊢; omega) (xs.take half) b d hb
        (fun w hw => hws w (mem_of_mem_take hw)) hl_len
      let p1 := emitSplitTree op ident b (xs.take half)
      have ih2 := ih (xs.length - half) (by dsimp [half, xs] at hlen ⊢; omega) (xs.drop half) p1.1 d ih1.2.1
        (fun w hw => have h0 := hws w (mem_of_mem_drop hw)
          ⟨Nat.lt_of_lt_of_le h0.1 ih1.1.size_le, (ih1.1.depthWire_eq w h0.1).symm ▸ h0.2⟩) hr_len
      let p2 := emitSplitTree op ident p1.1 (xs.drop half)
      have hne (l : List Nat) (hl : 0 < l.length) : l.isEmpty = false := by cases l <;> simp_all
      have hclog_k : 1 ≤ Nat.clog 2 xs.length := Nat.clog_pos Nat.one_lt_two (by dsimp [xs]; omega)
      have hpow : xs.length ≤ 2 * 2 ^ (Nat.clog 2 xs.length - 1) := by
        have h := Nat.le_pow_clog Nat.one_lt_two xs.length; rwa [← Nat.sub_add_cancel hclog_k, pow_succ, mul_comm] at h
      have hcl_l : Nat.clog 2 half ≤ Nat.clog 2 xs.length - 1 := Nat.clog_le_of_le_pow (by dsimp [half]; omega)
      have hcl_r : Nat.clog 2 (xs.length - half) ≤ Nat.clog 2 xs.length - 1 :=
        Nat.clog_le_of_le_pow (by dsimp [half]; omega)
      have hopS := hop p2.1 p1.2 p2.2 (d + (Nat.clog 2 xs.length - 1) * dStep)
        (d + (Nat.clog 2 xs.length - 1) * dStep) ih2.2.1 (Nat.lt_of_lt_of_le ih1.2.2.1 ih2.1.size_le) ih2.2.2.1
        ((ih2.1.depthWire_eq p1.2 ih1.2.2.1).symm ▸
          le_trans ih1.2.2.2.2.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcl_l) _))
        (le_trans ih2.2.2.2.2.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcl_r) _))
      rw [← hlen, emitSplitTree]; dsimp only
      refine ⟨(ih1.1.trans ih2.1).trans hopS.1, hopS.2.1, hopS.2.2.1, ?_, ?_, fun x => ?_⟩
      · have hsA := ih1.2.2.2.1; have hsB := ih2.2.2.2.1
        have hne1 := hne _ (by rw [hl_len]; dsimp [half, xs]; omega)
        have hne2 := hne _ (by rw [hr_len]; dsimp [half, xs]; omega)
        rw [hne1] at hsA; rw [hne2] at hsB; dsimp only [p2, p1, half] at hsA hsB ⊢
        simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte] at hsA hsB ⊢
        change _ ≤ b.size + (xs.length - 1) * sStep
        have : (xs.length / 2 - 1) * sStep + (xs.length - xs.length / 2 - 1) * sStep + sStep =
            (xs.length - 1) * sStep := by
          have hx : 2 ≤ xs.length := (by dsimp [xs]; omega); rw [← Nat.add_mul, ← Nat.succ_mul, Nat.succ_eq_add_one]
          congr 1; omega
        exact (hopS.2.2.2.1.trans (Nat.add_le_add_right (hsB.trans (Nat.add_le_add_right hsA _)) _)).trans_eq
          (by rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc _ _ sStep, this])
      · exact hopS.2.2.2.2.1.trans_eq
          (by rw [max_self, Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hclog_k])
      · have hdrop_map : (xs.drop half).map (evalWire p1.1.gates x) = (xs.drop half).map (evalWire b.gates x) :=
          map_congr_left fun w hw => ih1.1.evalWire_eq x w (hws w (mem_of_mem_drop hw)).1
        rw [hopS.2.2.2.2.2 x, ih2.1.evalWire_eq x p1.2 ih1.2.2.1, ih1.2.2.2.2.2 x, ih2.2.2.2.2.2 x, hdrop_map,
          ← foldr_opB_append opB ident hassoc hidl hidr, ← map_append, take_append_drop]
private def initGraphMat {N m : Nat} (hm2 : m * m ≤ N) : BorBuilder N × (Fin m → Fin m → Nat) :=
  let liftI : Fin (m * m) → Fin N := fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩
  emitEntriesAux (BorBuilder.empty N) (fun b u v =>
    if u = v then b.emit (.const true)
    else let (b1, w1) := b.emit (.var (liftI (bipIdx m u v)))
         let (b2, w2) := b1.emit (.var (liftI (bipIdx m v u))); b2.emit (.or w1 w2)) (fun _ _ => 0) (allFinPairs m)
private theorem initGraphMat_spec {N m : Nat} (hm2 : m * m ≤ N) :
    let res := initGraphMat hm2; res.1.WellFormed ∧ res.1.size ≤ 3 * m ^ 2 ∧
    (∀ u v, res.2 u v < res.1.size ∧ depthWire res.1.gates (res.2 u v) ≤ 1) ∧
    ∀ (x : Fin N → Bool) (u v : Fin m), evalWire res.1.gates x (res.2 u v) =
      reflEdge (graphEdge fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm2⟩) u v := by
  let liftI : Fin (m * m) → Fin N := fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩
  let initOne : BorBuilder N → Fin m → Fin m → BorBuilder N × Nat := fun b u v =>
    if u = v then b.emit (.const true)
    else let (b1, w1) := b.emit (.var (liftI (bipIdx m u v))); let (b2, w2) := b1.emit (.var (liftI (bipIdx m v u)))
         b2.emit (.or w1 w2)
  have hInit : ∀ (b : BorBuilder N) (u v : Fin m), b.WellFormed → let r := initOne b u v
      b.IsPrefix r.1 ∧ r.1.WellFormed ∧ r.2 < r.1.size ∧ r.1.size ≤ b.size + 3 ∧ depthWire r.1.gates r.2 ≤ 1 ∧
      ∀ x : Fin N → Bool, evalWire r.1.gates x r.2 = reflEdge (graphEdge fun i => x (liftI i)) u v := by
    intro b u v hb; dsimp only [initOne]; by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      exact ⟨b.emit_isPrefix _, b.emit_wellFormed (g := .const true) hb trivial,
        by rw [b.emit_size]; exact Nat.lt_succ_self _, by rw [b.emit_size]; omega,
        by rw [(b.emit_const_spec true (fun _ => false)).2]; exact Nat.zero_le _,
        fun x => by rw [(b.emit_const_spec true x).1, reflEdge_self]⟩
    · simp only [huv, ↓reduceIte]; let e1 := liftI (bipIdx m u v); let e2 := liftI (bipIdx m v u)
      let r1 := b.emit (.var e1); let r2 := r1.1.emit (.var e2)
      have p1 := b.emit_isPrefix (.var e1); have p2 := r1.1.emit_isPrefix (.var e2)
      have hb1 := b.emit_wellFormed (g := .var e1) hb trivial;
      have hb2 := r1.1.emit_wellFormed (g := .var e2) hb1 trivial
      have w1_lt : r1.2 < r1.1.size := by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _
      have hb3 := r2.1.emit_wellFormed (g := .or r1.2 r2.2) hb2
        ⟨Nat.lt_of_lt_of_le w1_lt p2.size_le, by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _⟩
      refine ⟨p1.trans (p2.trans (r2.1.emit_isPrefix _)), hb3, by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _,
        by repeat rw [BorBuilder.emit_size], ?_, fun x => ?_⟩
      · rw [(r2.1.emit_or_spec r1.2 r2.2 (fun _ => false)).2, p2.depthWire_eq r1.2 w1_lt,
          (b.emit_var_spec e1 (fun _ => false)).2, (r1.1.emit_var_spec e2 (fun _ => false)).2]; omega
      · rw [(r2.1.emit_or_spec r1.2 r2.2 x).1, p2.evalWire_eq x r1.2 w1_lt,
          (b.emit_var_spec e1 x).1, (r1.1.emit_var_spec e2 x).1]; simp [graphEdge, reflEdge, huv, e1, e2]
  have hE := emitEntriesAux_spec initOne 3 1 _ hInit (allFinPairs m) (BorBuilder.empty N) (fun _ _ => 0)
    (nodup_allFinPairs m) (BorBuilder.empty_wellFormed N)
  refine ⟨hE.2.1, ?_, fun u v => ?_, fun x u v => (hE.2.2.2.2 u v (mem_allFinPairs (u, v))).2.2 x⟩
  · have hsz := hE.2.2.1; rw [allFinPairs_length] at hsz; dsimp only [initGraphMat] at *
    exact hsz.trans_eq (by rw [show (BorBuilder.empty N).size = 0 from rfl, Nat.zero_add, Nat.mul_comm _ 3, sq])
  · exact ⟨(hE.2.2.2.2 u v (mem_allFinPairs (u, v))).1, (hE.2.2.2.2 u v (mem_allFinPairs (u, v))).2.1⟩
private def oddFactorNC2Rows {N m : Nat} (matF : Fin m → Fin m → Nat) (bReach : BorBuilder N)
    (us : List (Fin m)) : BorBuilder N × List Nat := us.foldr (fun u acc =>
    let (bT, wX) := emitSplitTree emitXorGate false acc.1 ((finRange m).map (matF u))
    let (bN, wE) := bT.emit (.not wX); (bN, wE :: acc.2)) (bReach, [])
private theorem oddFactorNC2Rows_nil {N m : Nat} (matF : Fin m → Fin m → Nat) (bReach : BorBuilder N) :
    oddFactorNC2Rows matF bReach [] = (bReach, []) := rfl
private theorem oddFactorNC2Rows_cons {N m : Nat} (matF : Fin m → Fin m → Nat) (bReach : BorBuilder N)
    (u : Fin m) (us : List (Fin m)) :
    oddFactorNC2Rows matF bReach (u :: us) =
      let acc := oddFactorNC2Rows matF bReach us
      let (bT, wX) := emitSplitTree emitXorGate false acc.1 ((finRange m).map (matF u))
      let (bN, wE) := bT.emit (.not wX); (bN, wE :: acc.2) := rfl
/-- Balanced binary `NC²` circuit deciding `oddFactorInput N`. -/
def oddFactorNC2Circuit (N : Nat) : BorCircuit N := let m := Nat.sqrt N; if _ : 1 ≤ m then
    let (bMat0, mat0) := initGraphMat (Nat.sqrt_le N); let (bReach, matF) := emitBoolMatIterSq bMat0 (Nat.clog 2 m) mat0
    let (bRows, evenWires) := oddFactorNC2Rows matF bReach (finRange m)
    let (bAnd, outW) := emitSplitTree (fun b u v => b.emit (.and u v)) true bRows evenWires; bAnd.toCircuit outW
  else let (b1, w) := (BorBuilder.empty N).emit (.const true); b1.toCircuit w
private theorem xor_foldr_bool_list (L : List Bool) : L.foldr xor false = decide (L.countP id % 2 = 1) := by
  induction L with | nil => rfl | cons a as ih =>
    simp only [foldr_cons, List.countP_cons, id_eq, ih]
    rcases Nat.mod_two_eq_zero_or_one (as.countP id) with h | h <;> cases a <;> simp [h, Nat.add_mod]
/-- **Unconditional `Odd ∈ NC² ⊆ DSPACE(log² n)` (`oddFactor_in_NC2_and_DSPACE_log_sq`):**
`oddFactorInput` is unconditionally computed by well-formed fan-in-2 Boolean circuits
`oddFactorNC2Circuit` of polynomial size `O(N^3)` and depth `O(log² N)`, and hence also belongs to
deterministic `DSPACE(O(log² N))` via Borodin's Theorem 1 (`borodin77_nc2_subseteq_dspace_log_sq`). -/
private theorem oddFactorNC2Rows_spec {N m dR : Nat} (hm : 1 ≤ m) (hm2 : m * m ≤ N)
    (bR : BorBuilder N) (matF : Fin m → Fin m → Nat) (hbR : bR.WellFormed)
    (hmat : ∀ u v, matF u v < bR.size ∧ depthWire bR.gates (matF u v) ≤ dR)
    (hreach : ∀ x u v, evalWire bR.gates x (matF u v) = true ↔ Borodin77DepthSpaceCore.Reachable
      (graphEdge fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm2⟩) u v) (us : List (Fin m)) :
    let res := oddFactorNC2Rows matF bR us
    bR.IsPrefix res.1 ∧ res.1.WellFormed ∧ res.2.length = us.length ∧ res.1.size ≤ bR.size + us.length * (4 * m + 1) ∧
    (∀ w ∈ res.2, w < res.1.size ∧ depthWire res.1.gates w ≤ dR + Nat.clog 2 m * 3 + 1) ∧
    ∀ x, res.2.map (evalWire res.1.gates x) = us.map (fun u => decide ((graphComp (fun idx =>
      x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) u).card % 2 = 0)) := by
  induction us with
  | nil => rw [oddFactorNC2Rows_nil]; exact ⟨BorBuilder.IsPrefix.refl _, hbR, rfl, Nat.le_add_right _ _,
      fun _ h => False.elim (not_mem_nil h), fun _ => rfl⟩ | cons u us ih =>
      rw [oddFactorNC2Rows_cons]; let acc := oddFactorNC2Rows matF bR us
      have hws : ∀ w ∈ (finRange m).map (matF u), w < acc.1.size ∧ depthWire acc.1.gates w ≤ dR := by
        intro w hw; obtain ⟨v, _, rfl⟩ := mem_map.mp hw
        exact ⟨Nat.lt_of_lt_of_le (hmat u v).1 ih.1.size_le, (ih.1.depthWire_eq _ (hmat u v).1).symm ▸ (hmat u v).2⟩
      have hX := emitSplitTree_spec emitXorGate xor false Bool.xor_assoc Bool.false_xor Bool.xor_false
        4 3 (by decide) emitXorGate_spec ((finRange m).map (matF u)) acc.1 dR ih.2.1 hws
      let resX := emitSplitTree emitXorGate false acc.1 ((finRange m).map (matF u)); let bT := resX.1; let wX := resX.2
      have pN := bT.emit_isPrefix (.not wX); have hbN := bT.emit_wellFormed (g := .not wX) hX.2.1 hX.2.2.1
      refine ⟨(ih.1.trans hX.1).trans pN, hbN, by simp only [length_cons, ih.2.2.1], ?_, fun w hw => ?_, fun x => ?_⟩
      · have hszX := hX.2.2.2.1; have hne : ((finRange m).map (matF u)).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, length_map, length_finRange]; exact hm
        simp only [hne, Bool.false_eq_true, ↓reduceIte, length_map, length_finRange] at hszX
        have hszIh := ih.2.2.2.1; change (bT.emit (.not wX)).1.size ≤ _; rw [BorBuilder.emit_size, length_cons]
        exact (Nat.succ_le_succ (hszX.trans (Nat.add_le_add_right hszIh _))).trans (by
          rw [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_assoc, Nat.succ_mul us.length (4 * m + 1)]; omega)
      · rcases mem_cons.mp hw with rfl | hw'
        · have hdX := hX.2.2.2.2.1; rw [length_map, length_finRange] at hdX
          exact ⟨by rw [BorBuilder.emit_size]; exact Nat.lt_succ_self _, by
            change depthWire (bT.emit (.not wX)).1.gates (bT.emit (.not wX)).2 ≤ dR + Nat.clog 2 m * 3 + 1
            rw [(bT.emit_not_spec wX (fun _ => false)).2]; exact Nat.add_le_add_right hdX 1⟩
        · have h0 := ih.2.2.2.2.1 w hw'; exact ⟨Nat.lt_of_lt_of_le h0.1 (hX.1.trans pN).size_le,
            by erw [(hX.1.trans pN).depthWire_eq w h0.1]; exact h0.2⟩
      · simp only [map_cons]
        have htail := map_congr_left fun w hw => (hX.1.trans pN).evalWire_eq x w (ih.2.2.2.2.1 w hw).1
        have hmap_eq : ((finRange m).map ((evalWire acc.1.gates x) ∘ matF u)).countP id =
            (graphComp (fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) u).card := by
          rw [countP_map, countP_eq_length_filter, list_filter_finRange_eq]; congr 1; ext v
          simp only [mem_filter, mem_univ, true_and, Function.comp_apply, id_eq, mem_graphComp_iff]
          rw [ih.1.evalWire_eq x _ (hmat u v).1, hreach x u v]
        have hhd : evalWire (bT.emit (.not wX)).1.gates x (bT.emit (.not wX)).2 =
            decide ((graphComp (fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) u).card % 2 = 0) := by
          rw [(bT.emit_not_spec wX x).1, hX.2.2.2.2.2 x, map_map, xor_foldr_bool_list, hmap_eq]
          rcases Nat.mod_two_eq_zero_or_one (graphComp (fun idx =>
              x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) u).card with h0 | h0 <;> simp [h0]
        erw [htail, ih.2.2.2.2.2 x, hhd]
/-- **Unconditional `Odd ∈ NC² ⊆ DSPACE(log² n)` (`oddFactor_in_NC2_and_DSPACE_log_sq`):**
`oddFactorInput` is unconditionally computed by well-formed fan-in-2 Boolean circuits
`oddFactorNC2Circuit` of polynomial size `O(N^3)` and depth `O(log² N)`, and hence also belongs to
deterministic `DSPACE(O(log² N))` via Borodin's Theorem 1 (`borodin77_nc2_subseteq_dspace_log_sq`). -/
theorem oddFactor_in_NC2_and_DSPACE_log_sq : InNCk 2 oddFactorInput ∧ InDSPACE_log_sq oddFactorInput := by
  have hnc2 : InNCk 2 oddFactorInput := by
    refine ⟨16, 3, 12, oddFactorNC2Circuit, fun N => ?_⟩; by_cases hm : 1 ≤ Nat.sqrt N
    · set m := Nat.sqrt N; have hm_le_N : m ≤ N := Nat.sqrt_le_self N; have hm2_le_N : m * m ≤ N := Nat.sqrt_le N
      have hlog_pos : 1 ≤ Nat.log2 (N + 2) + 1 := Nat.le_add_left 1 _
      have hclog_le : Nat.clog 2 m ≤ Nat.log2 (N + 2) + 1 := Nat.clog_le_of_le_pow (by
        have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (N + 2); rw [← Nat.log2_eq_log_two] at hlt; omega)
      let res0 := initGraphMat hm2_le_N; have hInit := initGraphMat_spec hm2_le_N
      have hIter := emitBoolMatIterSq_spec (Nat.clog 2 m) res0.1 res0.2 1
        (fun x => graphEdge fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm2_le_N⟩) hInit.1 hInit.2.2.1 hInit.2.2.2
      let resR := emitBoolMatIterSq res0.1 (Nat.clog 2 m) res0.2
      let dR := 1 + Nat.clog 2 m * (Nat.clog 2 m + 1); let dRow := dR + Nat.clog 2 m * 3 + 1
      let resRows := oddFactorNC2Rows resR.2 resR.1 (finRange m)
      have hRF := oddFactorNC2Rows_spec hm hm2_le_N resR.1 resR.2 hIter.2.1 hIter.2.2.2.1
        (fun x u v => (hIter.2.2.2.2 x u v).trans (walkLe_two_pow_clog_iff_reachable _ u v)) (finRange m)
      let resAnd := emitSplitTree (fun b u v => b.emit (.and u v)) true resRows.1 resRows.2
      have hA := emitSplitTree_spec (fun b u v => b.emit (.and u v)) Bool.and true Bool.and_assoc
        Bool.true_and Bool.and_true 1 1 le_rfl
        (fun b u v du dv hb hu hv hdu hdv => ⟨b.emit_isPrefix _,
          b.emit_wellFormed (g := .and u v) hb ⟨hu, hv⟩,
          by rw [b.emit_size]; exact Nat.lt_succ_self _, by rw [b.emit_size],
          by rw [(b.emit_and_spec u v (fun _ => false)).2]; omega, fun x => (b.emit_and_spec u v x).1⟩)
        resRows.2 resRows.1 dRow hRF.2.1 hRF.2.2.2.2.1
      dsimp only [oddFactorNC2Circuit]; rw [dite_eq_left_of_eq_true (eq_true hm)]
      refine ⟨⟨hA.2.2.1, hA.2.1⟩, ?_, ?_, ?_⟩
      · dsimp only [BorBuilder.toCircuit, BorCircuit.size]
        have ha := hInit.2.1; have hb := hIter.2.2.1; have hc := hRF.2.2.2.1; have hd := hA.2.2.2.1
        have hlenR : resRows.2.length = m := hRF.2.2.1.trans length_finRange
        have hneR : resRows.2.isEmpty = false := by
          cases h : resRows.2 with | nil => rw [h, length_nil] at hlenR; omega | cons _ _ => rfl
        simp only [hneR, Bool.false_eq_true, ↓reduceIte, hlenR, length_finRange, Nat.mul_one] at hc hd
        have hm2 : m * m ≤ N + 2 := hm2_le_N.trans (Nat.le_add_right N 2); have h1N : 1 ≤ N + 2 := Nat.le_add_left 1 _
        have hN3 : N + 2 ≤ (N + 2) ^ 3 :=
          (Nat.le_mul_of_pos_right _ h1N).trans ((Nat.le_mul_of_pos_right _ h1N).trans_eq (by ring))
        have hcube : (m * m) * (m * m) ≤ (N + 2) ^ 3 :=
          (Nat.mul_le_mul hm2 hm2).trans ((Nat.le_mul_of_pos_right _ h1N).trans_eq (by ring))
        have h2 : Nat.clog 2 m * (m * m * (m + max m 1)) ≤ 2 * (N + 2) ^ 3 := by
          rw [max_eq_left hm]; have h1 := (Nat.mul_le_mul (Nat.clog_le_of_le_pow (nat_le_two_pow m))
            (le_refl (m * m * (m + m)))).trans_eq (by ring : m * (m * m * (m + m)) = 2 * ((m * m) * (m * m))); omega
        have hchain : resAnd.1.size + 1 ≤ 3 * (m * m) + Nat.clog 2 m * (m * m * (m + max m 1)) +
            (4 * (m * m) + m) + (m - 1) + 1 := by
          have ha' : res0.1.size ≤ 3 * (m * m) := ha.trans_eq (by rw [sq])
          have hm4 : m * (4 * m + 1) = 4 * (m * m) + m := by ring
          dsimp only [resAnd, resRows, resR] at hb hc hd ⊢; omega
        change resAnd.1.size + 1 ≤ 16 * (N + 2) ^ 3; have : m ≤ N + 2 := hm_le_N.trans (Nat.le_add_right N 2); omega
      · dsimp only [BorBuilder.toCircuit, BorCircuit.depth, BorCircuit.depthWire]; have hd := hA.2.2.2.2.1
        rw [hRF.2.2.1, length_finRange] at hd; dsimp only [dRow, dR] at hd
        change depthWire resAnd.1.gates resAnd.2 ≤ 12 * (Nat.log2 (N + 2) + 1) ^ 2; set lg := Nat.log2 (N + 2) + 1
        have hsq := Nat.mul_le_mul hclog_le hclog_le; have hlg := Nat.le_mul_of_pos_left lg hlog_pos
        have hexp : 1 + Nat.clog 2 m * (Nat.clog 2 m + 1) + Nat.clog 2 m * 3 + 1 + Nat.clog 2 m * 1 =
            Nat.clog 2 m * Nat.clog 2 m + 5 * Nat.clog 2 m + 2 := by ring
        rw [sq]; exact (hd.trans_eq hexp).trans (by omega)
      · intro x; dsimp only [BorBuilder.toCircuit, BorCircuit.eval, BorCircuit.evalWire]
        erw [hA.2.2.2.2.2 x, hRF.2.2.2.2.2 x]; apply Bool.eq_iff_iff.mpr
        have hfold : ∀ L : List Bool, L.foldr Bool.and true = true ↔ ∀ b ∈ L, b = true := fun L => by
          induction L with | nil => simp | cons b bs ih =>
            simp only [foldr_cons, Bool.and_eq_true, mem_cons, forall_eq_or_imp, ih]
        simp only [oddFactorInput, oddFactorFn_iff_even_components, hfold, mem_map, forall_exists_index, and_imp]
        exact ⟨fun h u => decide_eq_true_eq.mp (h _ u (mem_finRange u) rfl),
          fun h _ u _ hu => hu ▸ decide_eq_true (h u)⟩
    · have hm0 : Nat.sqrt N = 0 := Nat.eq_zero_of_not_pos hm; dsimp only [oddFactorNC2Circuit]
      rw [dite_eq_right_of_eq_false (eq_false hm)]
      refine ⟨⟨by simp [BorBuilder.toCircuit, BorBuilder.emit, BorBuilder.empty],
          (BorBuilder.empty N).emit_wellFormed (g := .const true) (BorBuilder.empty_wellFormed N) trivial⟩,
          ?_, ?_, fun x => ?_⟩
      · have h1 : 1 ≤ (N + 2) ^ 3 := Nat.pow_pos (Nat.add_pos_right N Nat.zero_lt_two)
        simp [BorBuilder.toCircuit, BorCircuit.size, BorBuilder.emit, BorBuilder.empty]; omega
      · dsimp only [BorBuilder.toCircuit, BorCircuit.depth, BorCircuit.depthWire]
        rw [((BorBuilder.empty N).emit_const_spec true (fun _ => false)).2]; exact Nat.zero_le _
      · dsimp only [BorBuilder.toCircuit, BorCircuit.eval, BorCircuit.evalWire]
        rw [((BorBuilder.empty N).emit_const_spec true x).1]
        symm; simp only [oddFactorInput, oddFactorFn_iff_even_components]; intro u; exact Fin.elim0 (u.cast hm0)
  exact ⟨hnc2, borodin77_nc2_subseteq_dspace_log_sq hnc2⟩
/-! ## Section 6: Grigni–Sipser ('92) Resolution — `f_k ∈ AC⁰` vs `n^{Ω(log^k n)}` Monotone LB -/
/-- Uniform constant-depth, polynomial-size `AC⁰` over `Nisan91ParityHardnessPRGCore.AC0Circuit`. -/
def InAC0 (f : (N : Nat) → Assignment N → Bool) : Prop := ∃ (D A p : Nat) (C : (N : Nat) → AC0Circuit N), ∀ N : Nat,
    (C N).WellFormed ∧ (C N).size ≤ A * (N + 2) ^ p ∧ (C N).depth ≤ D ∧ ∀ x : Assignment N, (C N).eval x = f N x
private def GatesWF {N : Nat} (gs : List (AC0Gate N)) : Prop := ∀ i : Fin gs.length, (gs[i.val]).valid i.val = true
private abbrev wWF {N : Nat} (gs : List (AC0Gate N)) (D : Nat) (w : WireRef N) : Prop :=
  w.valid gs.length = true ∧ w.depthOf (gateDepths gs) ≤ D
private theorem gateDepths_length {N : Nat} (gs : List (AC0Gate N)) : (gateDepths gs).length = gs.length := by
  unfold gateDepths; rw [gateDepthsFrom_length, length_nil, Nat.zero_add]
private theorem evalGates_nil_length {N : Nat} (x : Fin N → Bool) (gs : List (AC0Gate N)) :
    (evalGates x gs []).length = gs.length := by rw [evalGates_length, length_nil, Nat.zero_add]
private def AC0Prefix {N : Nat} (gs₁ gs₂ : List (AC0Gate N)) : Prop := ∃ ext, gs₂ = gs₁ ++ ext
private theorem AC0Prefix.refl {N : Nat} (gs : List (AC0Gate N)) : AC0Prefix gs gs := ⟨[], by simp⟩
private theorem AC0Prefix.trans {N : Nat} {a b c : List (AC0Gate N)} (h1 : AC0Prefix a b)
    (h2 : AC0Prefix b c) : AC0Prefix a c := by
  rcases h1 with ⟨e1, rfl⟩; rcases h2 with ⟨e2, rfl⟩; exact ⟨e1 ++ e2, List.append_assoc _ _ _⟩
private theorem AC0Prefix.len_le {N : Nat} {a b : List (AC0Gate N)} (h : AC0Prefix a b) : a.length ≤ b.length := by
  rcases h with ⟨e, rfl⟩; simp
private theorem AC0Prefix.valid_mono {N : Nat} {a b : List (AC0Gate N)} (h : AC0Prefix a b) {r : WireRef N}
    (hr : r.valid a.length = true) : r.valid b.length = true := WireRef.valid_mono h.len_le hr
private theorem AC0Prefix.depthOf_eq {N : Nat} {a b : List (AC0Gate N)} (h : AC0Prefix a b) {r : WireRef N}
    (hr : r.valid a.length = true) : r.depthOf (gateDepths b) = r.depthOf (gateDepths a) := by
  rcases h with ⟨e, rfl⟩; unfold gateDepths; rw [gateDepthsFrom_append]
  exact WireRef.depthOf_stable e (gateDepthsFrom a [])
    (by rw [gateDepthsFrom_length, length_nil, Nat.zero_add]; exact hr)
private theorem AC0Prefix.eval_eq {N : Nat} {a b : List (AC0Gate N)} (h : AC0Prefix a b) (x : Assignment N)
    {r : WireRef N} (hr : r.valid a.length = true) : r.eval x (evalGates x b []) = r.eval x (evalGates x a []) := by
  rcases h with ⟨e, rfl⟩; rw [evalGates_append]
  exact WireRef.eval_stable x e _ (by rw [evalGates_nil_length]; exact hr)
private theorem AC0Prefix.all_eval_eq {N : Nat} {a b : List (AC0Gate N)} (h : AC0Prefix a b) (x : Assignment N)
    {ts : List (WireRef N)} (ht : ∀ r ∈ ts, r.valid a.length = true) :
    ts.all (WireRef.eval x (evalGates x b [])) = ts.all (WireRef.eval x (evalGates x a [])) := by
  induction ts with | nil => rfl | cons r rs ih =>
    simp only [all_cons, h.eval_eq x (ht r mem_cons_self), ih fun r' h' => ht r' (mem_cons_of_mem r h')]
private theorem AC0Prefix.map_eval_eq {N : Nat} {a b : List (AC0Gate N)} (h : AC0Prefix a b) (x : Assignment N)
    {ws : List (WireRef N)} (hw : ∀ w ∈ ws, w.valid a.length = true) :
    ws.map (WireRef.eval x (evalGates x b [])) = ws.map (WireRef.eval x (evalGates x a [])) :=
  map_congr_left fun w hwm => h.eval_eq x (hw w hwm)
private def emitDisjDNF {N : Nat} (prev : List (AC0Gate N))
    (terms : List (List (WireRef N))) : WireRef N × List (AC0Gate N) :=
  let base := prev.length
  (WireRef.gate (base + terms.length) true, prev ++ terms.map AC0Gate.andGate ++
     [AC0Gate.orGate ((List.range terms.length).map fun i => WireRef.gate (base + i) true)])
private theorem emitDisjDNF_spec {N D : Nat} (prev : List (AC0Gate N)) (terms : List (List (WireRef N)))
    (hpwf : GatesWF prev) (hpd : ∀ d ∈ gateDepths prev, d ≤ D + 2)
    (hv : ∀ t ∈ terms, ∀ r ∈ t, r.valid prev.length = true)
    (hd : ∀ t ∈ terms, ∀ r ∈ t, r.depthOf (gateDepths prev) ≤ D) :
    let res := emitDisjDNF prev terms; AC0Prefix prev res.2 ∧ res.2.length = prev.length + terms.length + 1 ∧
    res.1.valid res.2.length = true ∧ GatesWF res.2 ∧ (∀ d ∈ gateDepths res.2, d ≤ D + 2) ∧
    res.1.depthOf (gateDepths res.2) ≤ D + 2 ∧ ∀ x : Assignment N, res.1.eval x (evalGates x res.2 []) =
      terms.any fun t => t.all (WireRef.eval x (evalGates x prev [])) := by
  let base := prev.length; let andGs := terms.map AC0Gate.andGate
  let orRefs : List (WireRef N) := (List.range terms.length).map fun i => WireRef.gate (base + i) true
  let orG := AC0Gate.orGate orRefs; let newG := prev ++ andGs ++ [orG]
  have hlenP : (gateDepths prev).length = base := gateDepths_length prev
  have hAndSpec : ∀ ts : List (List (WireRef N)), (∀ t ∈ ts, ∀ r ∈ t, r.valid base = true) →
      (∀ t ∈ ts, ∀ r ∈ t, r.depthOf (gateDepths prev) ≤ D) →
      (∀ d ∈ gateDepthsFrom (ts.map AC0Gate.andGate) (gateDepths prev), d ≤ D + 2) ∧
      (∀ k < ts.length, (gateDepthsFrom (ts.map AC0Gate.andGate) (gateDepths prev)).getD (base + k) 0 ≤ D + 1) := by
    intro ts; induction ts using reverseRecOn with
    | nil => exact fun _ _ => ⟨hpd, fun _ hk => by simp at hk⟩ | append_singleton ts t ih =>
        intro hv1 hd1
        obtain ⟨ihd, ihk⟩ := ih (fun u hu => hv1 u (mem_append_left _ hu)) (fun u hu => hd1 u (mem_append_left _ hu))
        have ht_mem : t ∈ ts ++ [t] := mem_append_right _ (List.mem_singleton.mpr rfl); have hstep :
            (AC0Gate.andGate t).depthOf (gateDepthsFrom (ts.map AC0Gate.andGate) (gateDepths prev)) ≤ D + 1 := by
          simp only [AC0Gate.depthOf]; have hf := foldl_max_map_le (xs := t)
            (f := fun r => r.depthOf (gateDepthsFrom (ts.map AC0Gate.andGate) (gateDepths prev)))
            (Nat.zero_le D) fun r hr => (WireRef.depthOf_stable _ _ (hlenP ▸ hv1 t ht_mem r hr)) ▸ hd1 t ht_mem r hr
          omega
        have hsn : gateDepthsFrom ((ts ++ [t]).map AC0Gate.andGate) (gateDepths prev) =
            gateDepthsFrom (ts.map AC0Gate.andGate) (gateDepths prev) ++
              [(AC0Gate.andGate t).depthOf (gateDepthsFrom (ts.map AC0Gate.andGate) (gateDepths prev))] :=
          by rw [map_append, map_singleton, gateDepthsFrom_append]; rfl
        have hlen_sub : (gateDepthsFrom (ts.map AC0Gate.andGate) (gateDepths prev)).length = base + ts.length :=
          by rw [gateDepthsFrom_length, hlenP, length_map]
        refine ⟨fun d hd => ?_, fun k hk => ?_⟩
        · rw [hsn] at hd; rcases mem_append.mp hd with hd' | hd' <;>
            [exact ihd d hd'; exact (List.mem_singleton.mp hd').symm ▸ by omega]
        · rw [hsn]; by_cases hkt : k < ts.length
          · rw [getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_sub]; omega),
              ← getD_eq_getElem?_getD]; exact ihk k hkt
          · have hke : k = ts.length := by simp only [length_append, length_singleton] at hk; omega
            rw [hke, getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_sub, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]; exact hstep
  obtain ⟨hAndD, hAndK⟩ := hAndSpec terms hv hd
  have horD : orG.depthOf (gateDepthsFrom andGs (gateDepths prev)) ≤ D + 2 := by
    simp only [orG, AC0Gate.depthOf]
    have hf := foldl_max_map_le (xs := orRefs) (f := fun r => r.depthOf (gateDepthsFrom andGs (gateDepths prev)))
      (Nat.zero_le (D + 1)) fun r hr => by obtain ⟨k, hk, rfl⟩ := mem_map.mp hr; exact hAndK k (List.mem_range.mp hk)
    omega
  have hGD : gateDepths newG = gateDepthsFrom andGs (gateDepths prev) ++ [orG.depthOf (gateDepthsFrom andGs
      (gateDepths prev))] := by unfold gateDepths; rw [gateDepthsFrom_append, gateDepthsFrom_append]; rfl
  have hWF : GatesWF newG := fun ⟨i, hi⟩ => by
    dsimp only [newG] at hi ⊢; by_cases hpa : i < (prev ++ andGs).length
    · rw [getElem_append_left hpa]; by_cases h1 : i < base; · rw [getElem_append_left h1]; exact hpwf ⟨i, h1⟩
      · rw [getElem_append_right (Nat.le_of_not_lt h1)]
        have hk : i - base < andGs.length := by simp only [length_append] at hpa; omega
        simp only [andGs, getElem_map, AC0Gate.valid, all_eq_true]
        exact fun r hr => WireRef.valid_mono (by omega) (hv _ (getElem_mem _) r hr)
    · rw [getElem_append_right (Nat.le_of_not_lt hpa)]
      have hidx : i - (prev ++ andGs).length = 0 := by simp only [length_append, length_singleton] at hi hpa ⊢; omega
      simp only [hidx, getElem_cons_zero, orG, AC0Gate.valid, all_eq_true, orRefs, mem_map, List.mem_range]
      rintro _ ⟨k, hk, rfl⟩; simp only [WireRef.valid, decide_eq_true_eq, length_append, andGs, length_map] at hpa ⊢;
      omega
  have hDnew : ∀ d ∈ gateDepths newG, d ≤ D + 2 := fun d hd =>
    (mem_append.mp (hGD ▸ hd)).elim (hAndD d) fun h => (List.mem_singleton.mp h).symm ▸ horD
  have hlen_pa : (gateDepthsFrom andGs (gateDepths prev)).length = base + terms.length := by
    rw [gateDepthsFrom_length, hlenP, length_map]
  have hOutD : (WireRef.gate (base + terms.length) true : WireRef N).depthOf (gateDepths newG) ≤ D + 2 := by
    simp only [WireRef.depthOf, hGD, getD_eq_getElem?_getD]
    rwa [List.getElem?_append_right hlen_pa.le, hlen_pa, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  refine ⟨⟨andGs ++ [orG], by dsimp [emitDisjDNF, andGs, orG, orRefs, base]; rw [List.append_assoc]⟩,
    by simp [emitDisjDNF, Nat.add_assoc], by simp [emitDisjDNF, WireRef.valid], hWF, hDnew, hOutD, fun x => ?_⟩
  change (WireRef.gate (base + terms.length) true).eval x (evalGates x newG []) = _
  have hout : (evalGates x newG []).getD (base + terms.length) false = orG.eval x (evalGates x (prev ++ andGs) []) := by
    have h := evalGates_getD_eq x [orG] (evalGates x (prev ++ andGs) []) (i := 0) (by simp)
    rw [evalGates_nil_length, length_append, length_map, Nat.add_zero] at h
    dsimp only [newG]; rw [evalGates_append]; exact h
  simp only [WireRef.eval, ↓reduceIte, hout, orG, AC0Gate.eval, orRefs, any_map]
  rw [Bool.eq_iff_iff, any_eq_true, any_eq_true]; have hand_ev : ∀ (k : Nat) (hk : k < terms.length),
      (WireRef.gate (base + k) true).eval x (evalGates x (prev ++ andGs) []) =
        (terms[k]'hk).all (WireRef.eval x (evalGates x prev [])) := fun k hk => by
    have hk' : k < andGs.length := by simpa [andGs] using hk
    have hget := evalGates_getD_eq x andGs (evalGates x prev []) hk'; rw [evalGates_nil_length] at hget
    rw [evalGates_append]; simp only [WireRef.eval, ↓reduceIte]
    change (evalGates x andGs (evalGates x prev [])).getD (prev.length + k) false = _; rw [hget]
    simp only [andGs, getElem_map, AC0Gate.eval]
    have hpr : AC0Prefix prev (prev ++ andGs.take k) := ⟨andGs.take k, rfl⟩; rw [← evalGates_append]
    exact hpr.all_eval_eq x (hv _ (getElem_mem hk))
  exact ⟨fun ⟨k, hk, hkv⟩ => ⟨terms[k]'(List.mem_range.mp hk), getElem_mem (List.mem_range.mp hk),
    (hand_ev k (List.mem_range.mp hk)).symm.trans hkv⟩, fun ⟨t, ht, htv⟩ => by
    obtain ⟨k, hk, rfl⟩ := mem_iff_getElem.mp ht; exact ⟨k, List.mem_range.mpr hk, (hand_ev k hk).trans htv⟩⟩
private def emitMapDNF {N : Nat} {α : Type} (f : α → List (List (WireRef N))) (gs : List (AC0Gate N)) :
    List α → List (WireRef N) × List (AC0Gate N)
  | [] => ([], gs)
  | a :: as => let (w, gs1) := emitDisjDNF gs (f a); let (ws, gs2) := emitMapDNF f gs1 as; (w :: ws, gs2)
private theorem emitMapDNF_spec {N D : Nat} {α : Type} (f : α → List (List (WireRef N))) :
    ∀ (xs : List α) (gs : List (AC0Gate N)), GatesWF gs → (∀ d ∈ gateDepths gs, d ≤ D + 2) →
      (∀ a ∈ xs, ∀ t ∈ f a, ∀ r ∈ t, wWF gs D r) →
      let res := emitMapDNF f gs xs
      AC0Prefix gs res.2 ∧ res.2.length = gs.length + (xs.map fun a => (f a).length + 1).sum ∧
      res.1.length = xs.length ∧ GatesWF res.2 ∧ (∀ d ∈ gateDepths res.2, d ≤ D + 2) ∧
      (∀ w ∈ res.1, wWF res.2 (D + 2) w) ∧
      ∀ (k : Nat) (hk : k < xs.length) (x : Assignment N), (res.1.getD k (.const false)).eval x (evalGates x res.2 []) =
          (f (xs[k]'hk)).any fun t => t.all (WireRef.eval x (evalGates x gs [])) := by
  intro xs; induction xs with | nil => intro gs hwf hdp _; exact ⟨AC0Prefix.refl gs, rfl, rfl, hwf, hdp,
      fun _ h => False.elim (not_mem_nil h), fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩ | cons a as ih =>
      intro gs hwf hdp hts; have ha := hts a mem_cons_self; obtain ⟨hp1, hlen1, hwv, hwf1, hdp1, hwd1, hev1⟩ :=
        emitDisjDNF_spec gs (f a) hwf hdp (fun t ht r hr => (ha t ht r hr).1) (fun t ht r hr => (ha t ht r hr).2)
      let r1 := emitDisjDNF gs (f a); have has b (hb : b ∈ as) t (ht : t ∈ f b) r (hr : r ∈ t) : wWF r1.2 D r :=
        have hb0 := hts b (mem_cons_of_mem a hb) t ht r hr; ⟨hp1.valid_mono hb0.1, (hp1.depthOf_eq hb0.1).symm ▸ hb0.2⟩
      obtain ⟨hp2, hlen2, hlenW2, hwf2, hdp2, hws2, hev2⟩ := ih r1.2 hwf1 hdp1 has
      refine ⟨hp1.trans hp2, (by dsimp only [r1] at hlen2; simp only [emitMapDNF, map_cons, sum_cons]; omega),
        (by dsimp only [r1] at hlenW2; simp [emitMapDNF, hlenW2]), hwf2, hdp2, fun w hw => ?_, fun k hk x => ?_⟩
      · rcases mem_cons.mp hw with rfl | hw'
        exacts [⟨hp2.valid_mono hwv, (hp2.depthOf_eq hwv).symm ▸ hwd1⟩, hws2 w hw']
      · cases k with
        | zero => simp only [emitMapDNF, getD_cons_zero]; exact (hp2.eval_eq x hwv).trans (hev1 x) | succ k =>
            have hk' : k < as.length := by simpa using hk
            simp only [emitMapDNF, List.getD_cons_succ, List.getElem_cons_succ]; rw [hev2 k hk' x]
            refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => ?_⟩ <;>
              obtain ⟨t, ht, htv⟩ := any_eq_true.mp h <;> refine any_eq_true.mpr ⟨t, ht, ?_⟩
            · rwa [hp1.all_eval_eq x fun r hr => (hts _ (mem_cons_of_mem a (getElem_mem hk')) t ht r hr).1] at htv
            · rwa [hp1.all_eval_eq x fun r hr => (hts _ (mem_cons_of_mem a (getElem_mem hk')) t ht r hr).1]
private def wireParityTerms {N : Nat} : List (WireRef N) → Bool → List (List (WireRef N))
  | [], false => [] | [], true => [[]]
  | w :: ws, tgt => (wireParityTerms ws (!tgt)).map (w :: ·) ++ (wireParityTerms ws tgt).map (w.neg :: ·)
private theorem wireParityTerms_len {N : Nat} (ws : List (WireRef N)) (tgt : Bool) :
    (wireParityTerms ws tgt).length ≤ 2 ^ ws.length := by
  have hsum (l : List (WireRef N)) :
      (wireParityTerms l false).length + (wireParityTerms l true).length = 2 ^ l.length := by
    induction l with | nil => rfl | cons _ l ih =>
      simp only [wireParityTerms, Bool.not_false, Bool.not_true, length_append, length_map, length_cons, pow_succ]
      omega
  have := hsum ws; cases tgt <;> omega
private theorem wireParityTerms_wf {N D b : Nat} (ds : List Nat) (ws : List (WireRef N)) :
    ∀ (tgt : Bool), (∀ w ∈ ws, w.valid b = true ∧ w.depthOf ds ≤ D) →
      ∀ t ∈ wireParityTerms ws tgt, ∀ r ∈ t, r.valid b = true ∧ r.depthOf ds ≤ D := by
  induction ws with
  | nil => intro tgt _ t ht r hr; cases tgt <;> simp [wireParityTerms] at ht; subst ht; cases hr
  | cons w ws ih =>
      intro tgt hws t ht r hr; have ih1 := ih (!tgt) (fun u hu => hws u (mem_cons_of_mem w hu))
      have ih2 := ih tgt (fun u hu => hws u (mem_cons_of_mem w hu))
      simp only [wireParityTerms, mem_append, mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩ <;> rcases mem_cons.mp hr with rfl | hr'
      exacts [hws _ mem_cons_self, ih1 t' ht' _ hr', ⟨by simp [(hws _ mem_cons_self).1],
        by simp [(hws _ mem_cons_self).2]⟩, ih2 t' ht' _ hr']
private theorem wireParityTerms_eval {N : Nat} (x : Assignment N) (prev : List Bool) (ws : List (WireRef N)) :
    ∀ (tgt : Bool), ((wireParityTerms ws tgt).any fun t => t.all (WireRef.eval x prev)) =
        xor tgt ((ws.map (WireRef.eval x prev)).foldr xor false) := by
  induction ws with | nil => intro tgt; cases tgt <;> rfl | cons w ws ih =>
      intro tgt
      simp only [wireParityTerms, List.any_append, any_map, Function.comp_def, all_cons, map_cons, foldr_cons]
      have hm_false (l : List (List (WireRef N))) : l.any (fun t => false && t.all (WireRef.eval x prev)) = false :=
        Bool.eq_false_iff.mpr fun h => by obtain ⟨_, _, htv⟩ := any_eq_true.mp h; cases htv
      have hm_true (l : List (List (WireRef N))) : l.any (fun t => true && t.all (WireRef.eval x prev)) =
          l.any (fun t => t.all (WireRef.eval x prev)) := Bool.eq_iff_iff.mpr (by simp)
      cases hw : w.eval x prev <;> rw [WireRef.eval_neg, hw] <;>
        [rw [Bool.not_false, hm_false, hm_true, ih tgt, Bool.false_or];
         rw [Bool.not_true, hm_true, hm_false, ih (!tgt), Bool.or_false]] <;>
        cases tgt <;> cases (ws.map (WireRef.eval x prev)).foldr xor false <;> rfl
private def chunksOf {α : Type} (s : Nat) : List α → List (List α)
  | [] => [] | x :: xs => let k := max 1 s; ((x :: xs).take k) :: chunksOf k ((x :: xs).drop k)
termination_by xs => xs.length
decreasing_by simp only [length_drop, length_cons]; have : 1 ≤ max 1 s := Nat.le_max_left 1 s; omega
private theorem chunksOf_spec {α : Type} {s : Nat} (hs : 1 ≤ s) : ∀ (xs : List α),
      (∀ c ∈ chunksOf s xs, 1 ≤ c.length ∧ c.length ≤ s) ∧ (chunksOf s xs).flatten = xs ∧
      (1 ≤ xs.length → 1 ≤ (chunksOf s xs).length) ∧ (∀ q : Nat, xs.length ≤ s * q → (chunksOf s xs).length ≤ q) := by
  intro xs; induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h len ih =>
      cases xs with
      | nil => simp only [chunksOf]; exact ⟨fun _ h => False.elim (not_mem_nil h), rfl,
            fun h => by rw [← hn, length_nil] at h; omega, fun _ _ => by simp⟩
      | cons x ys =>
          have hmax : max 1 s = s := max_eq_right hs
          have hdrop_len : ((x :: ys).drop s).length < len := by rw [← hn, length_drop, length_cons]; omega
          obtain ⟨ihc, ihf, _, ihq⟩ := ih _ hdrop_len ((x :: ys).drop s) rfl
          have huf : chunksOf s (x :: ys) = (x :: ys).take s :: chunksOf s ((x :: ys).drop s) := by
            conv_lhs => unfold chunksOf; rw [hmax]
          refine ⟨fun c hc => ?_, by rw [huf, flatten_cons, ihf, take_append_drop],
            fun _ => by rw [huf]; simp, fun q hq => ?_⟩
          · rcases mem_cons.mp (huf ▸ hc) with rfl | hc'
            exacts [(by simp only [length_take, length_cons]; exact ⟨by omega, Nat.min_le_left _ _⟩), ihc c hc']
          · rw [← hn, length_cons] at hq
            have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by rw [hq0, Nat.mul_zero] at hq; omega
            rw [show s * q = s + s * (q - 1) from by
              conv_lhs => rw [← Nat.sub_add_cancel hq1, mul_add, mul_one, add_comm]] at hq
            have hle : ((x :: ys).drop s).length ≤ s * (q - 1) := by rw [length_drop, length_cons]; omega
            rw [huf, length_cons]; have := ihq (q - 1) hle; omega
private theorem foldr_xor_flatten (cs : List (List Bool)) :
    cs.flatten.foldr xor false = (cs.map (List.foldr xor false)).foldr xor false := by
  induction cs with | nil => rfl | cons c cs ih =>
    simp only [flatten_cons, map_cons, foldr_cons, ← ih]
    induction c with | nil => simp | cons b bs ihb => simp only [cons_append, foldr_cons, ihb, Bool.xor_assoc]
private theorem sum_parityTerms_le {N s : Nat} (h2s : 2 ^ s ≤ N + 2)
    (cs : List (List (WireRef N))) : (∀ c ∈ cs, c.length ≤ s) →
    (cs.map fun a => (wireParityTerms a false).length + 1).sum ≤ cs.length * (N + 3) := by
  induction cs with | nil => intro _; simp | cons c cs ih =>
      intro hc; have h1 : (wireParityTerms c false).length + 1 ≤ N + 3 := by
        have hl := wireParityTerms_len c false
        have hp := Nat.pow_le_pow_right Nat.zero_lt_two (hc c mem_cons_self); omega
      have h2 := ih fun a ha => hc a (mem_cons_of_mem c ha)
      simp only [map_cons, sum_cons, length_cons, Nat.succ_mul]; omega
private def parityRowsStepAC0 {N : Nat} (s : Nat) (gs : List (AC0Gate N)) :
    List (List (WireRef N)) → List (List (WireRef N)) × List (AC0Gate N)
  | [] => ([], gs) | r :: rs =>
      let (r', gs1) := emitMapDNF (wireParityTerms · false) gs (chunksOf s r)
      let (rs', gs2) := parityRowsStepAC0 s gs1 rs; (r' :: rs', gs2)
private theorem parityRowsStepAC0_spec {N D s m cap bound : Nat} (hs : 1 ≤ s) (h2s : 2 ^ s ≤ N + 2)
    (hqs : cap ≤ s * bound) :
    ∀ (rows : List (List (WireRef N))) (gs : List (AC0Gate N)), GatesWF gs → (∀ d ∈ gateDepths gs, d ≤ D + 2) →
      (∀ r ∈ rows, 1 ≤ r.length ∧ r.length ≤ m ∧ r.length ≤ cap ∧ ∀ w ∈ r, wWF gs D w) →
      let res := parityRowsStepAC0 s gs rows
      AC0Prefix gs res.2 ∧ res.2.length ≤ gs.length + rows.length * m * (N + 3) ∧
      res.1.length = rows.length ∧ GatesWF res.2 ∧ (∀ d ∈ gateDepths res.2, d ≤ D + 2) ∧
      (∀ r' ∈ res.1, 1 ≤ r'.length ∧ r'.length ≤ m ∧ r'.length ≤ bound ∧ ∀ w ∈ r', wWF res.2 (D + 2) w) ∧
      ∀ (k : Nat) (hk : k < rows.length) (x : Assignment N),
        ((res.1.getD k []).map (WireRef.eval x (evalGates x res.2 []))).foldr xor false =
          ((rows[k]'hk).map (WireRef.eval x (evalGates x gs []))).foldr xor false := by
  intro rows; induction rows with
  | nil =>
      intro gs hwf hdp _; exact ⟨AC0Prefix.refl gs, by simp [parityRowsStepAC0], rfl, hwf, hdp,
        fun _ h => by simp [parityRowsStepAC0] at h, fun _ hk => by simp at hk⟩
  | cons r rs ih =>
      intro gs hwf hdp hrows; have hr := hrows r mem_cons_self; obtain ⟨hcLen, hcFlat, hcPos, hcQ⟩ := chunksOf_spec hs r
      have hts : ∀ c ∈ chunksOf s r, ∀ t ∈ wireParityTerms c false, ∀ w ∈ t, wWF gs D w := fun c hc =>
        wireParityTerms_wf (gateDepths gs) c false fun u hu => hr.2.2.2 u (hcFlat ▸ List.mem_flatten.mpr ⟨c, hc, hu⟩)
      obtain ⟨hp1, hsz1, hlen1, hwf1, hdp1, hws1, hev1⟩ :=
        emitMapDNF_spec (wireParityTerms · false) (chunksOf s r) gs hwf hdp hts
      let p1 := emitMapDNF (wireParityTerms · false) gs (chunksOf s r)
      have hrs' : ∀ r2 ∈ rs, 1 ≤ r2.length ∧ r2.length ≤ m ∧ r2.length ≤ cap ∧ ∀ w ∈ r2, wWF p1.2 D w :=
        fun r2 hr2 => have hb := hrows r2 (mem_cons_of_mem r hr2); ⟨hb.1, hb.2.1, hb.2.2.1, fun w hw =>
          ⟨hp1.valid_mono (hb.2.2.2 w hw).1, (hp1.depthOf_eq (hb.2.2.2 w hw).1).symm ▸ (hb.2.2.2 w hw).2⟩⟩
      obtain ⟨hp2, hsz2, hlen2, hwf2, hdp2, hws2, hev2⟩ := ih p1.2 hwf1 hdp1 hrs'
      let p2 := parityRowsStepAC0 s p1.2 rs; have hch_m := hcQ m (hr.2.1.trans (Nat.le_mul_of_pos_left m hs))
      have h1_le : p1.2.length ≤ gs.length + m * (N + 3) := by
        have := sum_parityTerms_le h2s (chunksOf s r) fun c hc => (hcLen c hc).2
        have : (chunksOf s r).length * (N + 3) ≤ m * (N + 3) := Nat.mul_le_mul_right _ hch_m; dsimp only [p1]; omega
      refine ⟨hp1.trans hp2,
        (by dsimp only [parityRowsStepAC0]; dsimp only [p1] at h1_le hsz2; simp only [length_cons]
            exact (hsz2.trans (Nat.add_le_add_right h1_le _)).trans_eq (by ring)),
        (by dsimp only [p1] at hlen2; simp [parityRowsStepAC0, hlen2]), hwf2, hdp2, fun r' hr' => ?_, fun k hk x => ?_⟩
      · rcases mem_cons.mp hr' with rfl | hr''
        exacts [⟨hlen1 ▸ hcPos hr.1, hlen1 ▸ hch_m, hlen1 ▸ hcQ bound (hr.2.2.1.trans hqs), fun w hw =>
          ⟨hp2.valid_mono (hws1 w hw).1, (hp2.depthOf_eq (hws1 w hw).1).symm ▸ (hws1 w hw).2⟩⟩, hws2 r' hr'']
      · cases k with
        | zero =>
            simp only [parityRowsStepAC0, getD_cons_zero, getElem_cons_zero]
            have hm1 : p1.1.map (WireRef.eval x (evalGates x p2.2 [])) =
                (chunksOf s r).map fun c => (c.map (WireRef.eval x (evalGates x gs []))).foldr xor false := by
              refine List.ext_getElem (by rw [length_map, length_map, hlen1]) fun j _ hj2 => ?_
              have hj' : j < (chunksOf s r).length := by simpa using hj2
              simp only [getElem_map]; rw [hp2.eval_eq x (hws1 _ (getElem_mem (hlen1 ▸ hj'))).1]
              have hej := hev1 j hj' x
              simp only [getD_eq_getElem?_getD, getElem?_eq_getElem (hlen1.symm ▸ hj'), Option.getD_some] at hej
              rw [hej, wireParityTerms_eval, Bool.false_xor]
            rw [hm1, show ((chunksOf s r).map fun c => (c.map (WireRef.eval x (evalGates x gs []))).foldr xor false) =
              ((chunksOf s r).map (List.map (WireRef.eval x (evalGates x gs [])))).map (List.foldr xor false) by
                simp only [map_map, Function.comp_def], ← foldr_xor_flatten, ← List.map_flatten, hcFlat]
        | succ k =>
            have hk' : k < rs.length := by simpa using hk
            simp only [parityRowsStepAC0, List.getD_cons_succ, List.getElem_cons_succ]; rw [hev2 k hk' x]; congr 1
            exact hp1.map_eval_eq x fun w hw => ((hrows _ (mem_cons_of_mem r (getElem_mem hk'))).2.2.2 w hw).1
private theorem sum_map_const_nat {α : Type} (c : Nat) (xs : List α) : (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with | nil => simp | cons _ xs ih => simp only [map_cons, sum_cons, length_cons, ih]; ring
private def allTuplesFin : Nat → Nat → List (List Nat)
  | 0, _ => [[]] | k + 1, m => (List.range m).flatMap fun a => (allTuplesFin k m).map (a :: ·)
private def chainWires {N : Nat} (W : Nat → Nat → WireRef N) : Nat → List Nat → Nat → List (WireRef N)
  | u, [], v => [W u v] | u, a :: as, v => W u a :: chainWires W a as v
private theorem chainWires_mem {N : Nat} (W : Nat → Nat → WireRef N) {m : Nat} (t : List Nat) :
    ∀ (u v : Nat), u < m → v < m → (∀ a ∈ t, a < m) →
      ∀ r ∈ chainWires W u t v, ∃ i j : Fin m, r = W i.val j.val := by
  induction t with
  | nil => intro u v hu hv _ r hr; simp only [chainWires, List.mem_singleton] at hr; exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hr⟩
  | cons a t ih =>
      intro u v hu hv ht r hr
      simp only [chainWires, mem_cons] at hr; have ha := ht a mem_cons_self; rcases hr with rfl | hr'
      exacts [⟨⟨u, hu⟩, ⟨a, ha⟩, rfl⟩, ih a v ha hv (fun b hb => ht b (mem_cons_of_mem a hb)) r hr']
private theorem walkLe_mul_iff {N m step : Nat} (E : Fin m → Fin m → Bool)
    (W : Nat → Nat → WireRef N) (x : Assignment N) (prev : List Bool)
    (hW : ∀ i j (hi : i < m) (hj : j < m), (W i j).eval x prev = true ↔ WalkLe E step ⟨i, hi⟩ ⟨j, hj⟩)
    (k : Nat) : ∀ (u v : Fin m), WalkLe E ((k + 1) * step) u v ↔
      ∃ t ∈ allTuplesFin k m, (chainWires W u.val t v.val).all (WireRef.eval x prev) = true := by
  induction k with
  | zero =>
      intro u v; simp only [Nat.zero_add, Nat.one_mul, allTuplesFin, List.mem_singleton, exists_eq_left,
        chainWires, all_cons, List.all_nil, Bool.and_true, hW u.val v.val u.isLt v.isLt] | succ k ih =>
      intro u v; rw [show (k + 1 + 1) * step = step + (k + 1) * step by ring, walkLe_add_iff]; constructor
      · rintro ⟨w, hw1, hw2⟩; obtain ⟨t, ht, htv⟩ := (ih w v).mp hw2
        refine ⟨w.val :: t, List.mem_flatMap.mpr ⟨w.val, List.mem_range.mpr w.isLt, mem_map.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
        simp only [chainWires, all_cons, Bool.and_eq_true, hW u.val w.val u.isLt w.isLt]; exact ⟨hw1, htv⟩
      · rintro ⟨t', ht', htv'⟩; obtain ⟨a, ha0, hys⟩ := List.mem_flatMap.mp ht'
        obtain ⟨t, ht, rfl⟩ := mem_map.mp hys; have ha := List.mem_range.mp ha0
        simp only [chainWires, all_cons, Bool.and_eq_true, hW u.val a u.isLt ha] at htv'
        exact ⟨⟨a, ha⟩, htv'.1, (ih ⟨a, ha⟩ v).mpr ⟨t, ht, htv'.2⟩⟩
private theorem allTuplesFin_spec (k m : Nat) :
    (allTuplesFin k m).length = m ^ k ∧ ∀ t ∈ allTuplesFin k m, ∀ a ∈ t, a < m := by
  induction k with
  | zero => exact ⟨rfl, fun _ ht a ha => by simp [allTuplesFin] at ht; subst ht; cases ha⟩ | succ k ih =>
      refine ⟨?_, fun t ht a ha => ?_⟩
      · simp only [allTuplesFin, List.length_flatMap, length_map,
          ih.1, sum_map_const_nat, List.length_range, Nat.pow_succ]; ring
      · obtain ⟨b, hb0, hys⟩ := List.mem_flatMap.mp ht
        obtain ⟨t', ht', rfl⟩ := mem_map.mp hys; have hb := List.mem_range.mp hb0
        rcases mem_cons.mp ha with rfl | ha'; exacts [hb, ih.2 t' ht' a ha']
private def rowsGet {N : Nat} (rows : List (List (WireRef N))) (i j : Nat) : WireRef N :=
  (rows.getD i []).getD j (.const false)
private def initGraphAC0Rows {N m : Nat} (hm2 : m * m ≤ N) : List (List (WireRef N)) × List (AC0Gate N) :=
  (finRange m).foldr (fun u acc =>
    let (r, gs') := emitMapDNF (fun v : Fin m =>
      [[.const (u == v)], [.input ⟨(bipIdx m u v).val, Nat.lt_of_lt_of_le (bipIdx m u v).isLt hm2⟩ true],
       [.input ⟨(bipIdx m v u).val, Nat.lt_of_lt_of_le (bipIdx m v u).isLt hm2⟩ true]]) acc.2 (finRange m)
    (r :: acc.1, gs')) ([], [])
private def walkRoundAC0 {N : Nat} (m s : Nat) (gs : List (AC0Gate N))
    (rows : List (List (WireRef N))) : List (List (WireRef N)) × List (AC0Gate N) := (finRange m).foldr (fun u acc =>
    let (r, gs') := emitMapDNF (fun v : Fin m =>
      (allTuplesFin (s - 1) m).map fun t => chainWires (rowsGet rows) u.val t v.val) acc.2 (finRange m)
    (r :: acc.1, gs')) ([], gs)
private def iterWalkAC0 {N : Nat} (m s : Nat) : Nat → List (List (WireRef N)) → List (AC0Gate N) →
    List (List (WireRef N)) × List (AC0Gate N)
  | 0, rows, gs => (rows, gs)
  | r + 1, rows, gs => let (rows1, gs1) := walkRoundAC0 m s gs rows; iterWalkAC0 m s r rows1 gs1
private def iterParityAC0 {N : Nat} (s : Nat) : Nat → List (List (WireRef N)) → List (AC0Gate N) →
    List (List (WireRef N)) × List (AC0Gate N)
  | 0, rows, gs => (rows, gs)
  | r + 1, rows, gs => let (rows1, gs1) := parityRowsStepAC0 s gs rows; iterParityAC0 s r rows1 gs1
/-- Side parameter `s` (number of vertices per side, bipartite `K_{s,s}`) of the Grigni–Sipser function `grigniSipserFn
k N` at input dimension `N`. Zero below the threshold where `4 * ((3 * k + 10) * Nat.clog 2 (L + 2)) ^ 2 ≤ L := Nat.log
2 (N + 2)`; otherwise `min (Nat.sqrt N / 2) (L ^ (3 * k + 9))`. -/
def grigniSipserSide (k N : Nat) : Nat := let L := Nat.log 2 (N + 2); let E := 3 * k + 10; let y := Nat.clog 2 (L + 2)
  if 2 ≤ L ∧ 4 * (E * y) ^ 2 ≤ L then Nat.min (Nat.sqrt N / 2) (L ^ (3 * k + 9)) else 0
/-- Bit-count safety bound: `(2 * grigniSipserSide k N) ^ 2 ≤ N`. -/
theorem grigniSipserSide_sq_le (k N : Nat) :
    (grigniSipserSide k N + grigniSipserSide k N) * (grigniSipserSide k N + grigniSipserSide k N) ≤ N := by
  dsimp only [grigniSipserSide]; split
  · have hle : Nat.min (Nat.sqrt N / 2) (Nat.log 2 (N + 2) ^ (3 * k + 9)) ≤ Nat.sqrt N / 2 := Nat.min_le_left _ _
    have h2 : Nat.min (Nat.sqrt N / 2) (Nat.log 2 (N + 2) ^ (3 * k + 9)) * 2 ≤ Nat.sqrt N := by omega
    exact (Nat.mul_le_mul (by omega) (by omega)).trans (Nat.sqrt_le N)
  · simp
/-- **Grigni–Sipser (`1992`) Hard Monotone `AC⁰` Hierarchy (`grigniSipserFn k N`):**
Evaluates `oddFactorFn (2 * s)` (`s = grigniSipserSide k N`) on the first `(2 * s) ^ 2 ≤ N`
adjacency bits, padding unused inputs trivially (`O(polylog N)`-vertex Odd Factor in `N` bits). -/
def grigniSipserFn (k N : Nat) (x : Assignment N) : Bool := let s := grigniSipserSide k N
  oddFactorFn (s + s) fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (grigniSipserSide_sq_le k N)⟩
/-- Monotonicity of `grigniSipserFn k N`. -/
theorem grigniSipserFn_monotone (k N : Nat) {x y : Assignment N}
    (hxy : ∀ i, x i = true → y i = true) (hx : grigniSipserFn k N x = true) :
    grigniSipserFn k N y = true := oddFactorFn_monotone (fun _ => hxy _) hx
/-- Explicit constant-depth (`≤ 24 * k + 75`), quadratic-size (`≤ (24 * k + 77) * (N + 2)^2`)
`AC⁰` DAG circuit computing `grigniSipserFn k N`. -/
def grigniSipserCircuit (k N : Nat) : AC0Circuit N :=
  let m := grigniSipserSide k N + grigniSipserSide k N; if _ : 1 ≤ m then
    let L := Nat.log 2 (N + 2); let s := max 2 (L / ((3 * k + 10) * Nat.clog 2 (L + 2))); let r := 6 * k + 18
    let (rows0, gs0) := initGraphAC0Rows (grigniSipserSide_sq_le k N); let (rowsW, gsW) := iterWalkAC0 m s r rows0 gs0
    let (rowsP, gsP) := iterParityAC0 s r rowsW gsW
    ⟨gsP ++ [AC0Gate.andGate (rowsP.map fun row => (row.headD (.const false)).neg)], WireRef.gate gsP.length true⟩
  else ⟨[], .const true⟩
private theorem foldr_finRange_AC0 {N D m : Nat}
    (rowsTerms : Fin m → Fin m → List (List (WireRef N))) (gs : List (AC0Gate N))
    (hwf : GatesWF gs) (hdp : ∀ d ∈ gateDepths gs, d ≤ D + 2)
    (hts : ∀ u v : Fin m, ∀ t ∈ rowsTerms u v, ∀ r ∈ t, wWF gs D r) :
    let res := (finRange m).foldr (fun u acc =>
      let (r, gs') := emitMapDNF (rowsTerms u) acc.2 (finRange m); (r :: acc.1, gs')) ([], gs)
    AC0Prefix gs res.2 ∧ res.2.length = gs.length + ((finRange m).map fun u =>
      ((finRange m).map fun v => (rowsTerms u v).length + 1).sum).sum ∧
    res.1.length = m ∧ GatesWF res.2 ∧ (∀ d ∈ gateDepths res.2, d ≤ D + 2) ∧ (∀ row ∈ res.1, row.length = m ∧
      ∀ w ∈ row, wWF res.2 (D + 2) w) ∧
    (∀ (ui vi : Fin m), let w := rowsGet res.1 ui.val vi.val
      w.valid res.2.length = true ∧ w.depthOf (gateDepths res.2) ≤ D + 2 ∧
      ∀ x : Assignment N, w.eval x (evalGates x res.2 []) =
        (rowsTerms ui vi).any fun t => t.all (WireRef.eval x (evalGates x gs []))) := by
  have hL : ∀ (us : List (Fin m)),
      let res := us.foldr (fun u acc => let (r, gs') := emitMapDNF (rowsTerms u) acc.2 (finRange m); (r :: acc.1, gs'))
        ([], gs)
      AC0Prefix gs res.2 ∧ res.2.length = gs.length + (us.map fun u => ((finRange m).map fun v =>
        (rowsTerms u v).length + 1).sum).sum ∧ res.1.length = us.length ∧ GatesWF res.2 ∧
      (∀ d ∈ gateDepths res.2, d ≤ D + 2) ∧ (∀ row ∈ res.1, row.length = m ∧ ∀ w ∈ row, wWF res.2 (D + 2) w) ∧
      ∀ (k : Nat) (hk : k < us.length) (vi : Fin m), let w := rowsGet res.1 k vi.val
      w.valid res.2.length = true ∧ w.depthOf (gateDepths res.2) ≤ D + 2 ∧ ∀ x : Assignment N,
        w.eval x (evalGates x res.2 []) =
          (rowsTerms (us[k]'hk) vi).any fun t => t.all (WireRef.eval x (evalGates x gs [])) := fun us => by
    induction us with
    | nil => exact ⟨AC0Prefix.refl gs, by simp, rfl, hwf, hdp, fun _ h => by simp at h, fun _ hk => by simp at hk⟩
    | cons u us ih =>
        obtain ⟨hp1, hsz1, hlen1, hwf1, hdp1, hmem1, hrow1⟩ := ih
        let acc := us.foldr (fun u acc => let (r, gs') := emitMapDNF (rowsTerms u) acc.2 (finRange m)
          (r :: acc.1, gs')) ([], gs)
        have hts1 : ∀ v ∈ finRange m, ∀ t ∈ rowsTerms u v, ∀ r ∈ t,
            wWF acc.2 D r := fun v _ t ht r hr =>
          have hb := hts u v t ht r hr; ⟨hp1.valid_mono hb.1, (hp1.depthOf_eq hb.1).symm ▸ hb.2⟩
        obtain ⟨hp2, hsz2, hlen2, hwf2, hdp2, hws2, hev2⟩ :=
          emitMapDNF_spec (rowsTerms u) (finRange m) acc.2 hwf1 hdp1 hts1
        let r2 := emitMapDNF (rowsTerms u) acc.2 (finRange m)
        refine ⟨hp1.trans hp2, (by dsimp only [acc] at hsz1 hsz2; simp only [foldr_cons, map_cons, sum_cons]; omega),
          (by simp only [foldr_cons, length_cons]; exact congrArg (· + 1) hlen1), hwf2, hdp2, fun row hrow => ?_,
          fun k hk vi => ?_⟩
        · rcases mem_cons.mp hrow with rfl | hrow'; · exact ⟨hlen2.trans length_finRange, hws2⟩
          · exact ⟨(hmem1 row hrow').1, fun w hw => ⟨hp2.valid_mono ((hmem1 row hrow').2 w hw).1,
              (hp2.depthOf_eq ((hmem1 row hrow').2 w hw).1).symm ▸ ((hmem1 row hrow').2 w hw).2⟩⟩
        · cases k with
          | zero =>
              have hvi : vi.val < r2.1.length := by rw [hlen2, length_finRange]; exact vi.isLt
              have hwv := hws2 (r2.1.getD vi.val (.const false)) (by
                dsimp only [r2] at hvi ⊢
                rw [getD_eq_getElem?_getD, getElem?_eq_getElem hvi, Option.getD_some]; exact getElem_mem hvi)
              refine ⟨hwv.1, hwv.2, fun x => ?_⟩
              have h0 := hev2 vi.val (by rw [length_finRange]; exact vi.isLt) x; rw [getElem_finRange] at h0
              simpa only [foldr_cons, rowsGet, getD_cons_zero, getElem_cons_zero] using
                h0.trans (Bool.eq_iff_iff.mpr ⟨fun h => by
                    obtain ⟨t, ht, htv⟩ := any_eq_true.mp h; refine any_eq_true.mpr ⟨t, ht, ?_⟩
                    rwa [hp1.all_eval_eq x fun r hr => (hts u vi t ht r hr).1] at htv,
                  fun h => by
                    obtain ⟨t, ht, htv⟩ := any_eq_true.mp h; refine any_eq_true.mpr ⟨t, ht, ?_⟩
                    rwa [hp1.all_eval_eq x fun r hr => (hts u vi t ht r hr).1]⟩) | succ k =>
              have hk' : k < us.length := (by simpa using hk); obtain ⟨hwv, hwd, hev⟩ := hrow1 k hk' vi
              exact ⟨hp2.valid_mono hwv, (hp2.depthOf_eq hwv).symm ▸ hwd, fun x => (hp2.eval_eq x hwv).trans (hev x)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL (finRange m)
  exact ⟨h1, h2, h3.trans length_finRange, h4, h5, h6, fun ui vi => by
    have h7' := h7 ui.val (by simp) vi; simpa [getElem_finRange] using h7'⟩
private theorem iterWalkAC0_spec {N m s : Nat} (hm2 : m * m ≤ N) (hs1 : 1 ≤ s) :
    ∀ (rem a D : Nat) (rows : List (List (WireRef N))) (gs : List (AC0Gate N)),
      rows.length = m → GatesWF gs → (∀ d ∈ gateDepths gs, d ≤ D) →
      (∀ row ∈ rows, row.length = m ∧ ∀ w ∈ row, wWF gs D w) →
      (∀ u v : Fin m, let w := rowsGet rows u.val v.val
        w.valid gs.length = true ∧ w.depthOf (gateDepths gs) ≤ D ∧
        ∀ x : Assignment N, w.eval x (evalGates x gs []) = true ↔
          WalkLe (graphEdge fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) (s ^ a) u v) →
      let res := iterWalkAC0 m s rem rows gs
      AC0Prefix gs res.2 ∧ res.2.length ≤ gs.length + rem * (m * m * (m ^ (s - 1) + 1)) ∧
      res.1.length = m ∧ GatesWF res.2 ∧ (∀ d ∈ gateDepths res.2, d ≤ D + 2 * rem) ∧ (∀ row ∈ res.1, row.length = m ∧
        ∀ w ∈ row, wWF res.2 (D + 2 * rem) w) ∧
      ∀ u v : Fin m, let w := rowsGet res.1 u.val v.val
        w.valid res.2.length = true ∧ w.depthOf (gateDepths res.2) ≤ D + 2 * rem ∧
        ∀ x : Assignment N, w.eval x (evalGates x res.2 []) = true ↔
          WalkLe (graphEdge fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) (s ^ (a + rem)) u v := by
  intro rem; induction rem with
  | zero =>
      intro a D rows gs hrl hwf hdp hmem hW; dsimp only [iterWalkAC0]; rw [Nat.zero_mul, Nat.add_zero]
      exact ⟨AC0Prefix.refl gs, le_rfl, hrl, hwf, hdp, hmem, hW⟩ | succ rem ih =>
      intro a D rows gs hrl hwf hdp _ hW; let f : Fin m → Fin m → List (List (WireRef N)) := fun u v =>
        (allTuplesFin (s - 1) m).map fun t => chainWires (rowsGet rows) u.val t v.val
      have hts : ∀ u v : Fin m, ∀ t ∈ f u v, ∀ r ∈ t, wWF gs D r := fun u v t ht r hr => by
        obtain ⟨tup, htup, rfl⟩ := mem_map.mp ht
        obtain ⟨i, j, rfl⟩ := chainWires_mem (rowsGet rows) tup u.val v.val u.isLt v.isLt
          ((allTuplesFin_spec (s - 1) m).2 tup htup) r hr; exact ⟨(hW i j).1, (hW i j).2.1⟩
      obtain ⟨hp1, hsz1, hlen1, hwf1, hdp1, hmem1, hw1⟩ := foldr_finRange_AC0 f gs hwf
        (fun d hd => Nat.le_trans (hdp d hd) (Nat.le_add_right D 2)) hts
      let r1 := walkRoundAC0 m s gs rows
      have hpow : s ^ (a + 1) = (s - 1 + 1) * s ^ a := by rw [Nat.sub_add_cancel hs1, Nat.pow_succ, mul_comm]
      have hW1 : ∀ u v : Fin m, let w := rowsGet r1.1 u.val v.val
          w.valid r1.2.length = true ∧ w.depthOf (gateDepths r1.2) ≤ D + 2 ∧
          ∀ x : Assignment N, w.eval x (evalGates x r1.2 []) = true ↔ WalkLe (graphEdge
            fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) (s ^ (a + 1)) u v := fun u v => by
        refine ⟨(hw1 u v).1, (hw1 u v).2.1, fun x => ?_⟩; dsimp only [r1, walkRoundAC0]
        rw [(hw1 u v).2.2 x, any_eq_true, hpow,
          walkLe_mul_iff (graphEdge fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩)
            (rowsGet rows) x (evalGates x gs []) (fun i j hi hj => (hW ⟨i, hi⟩ ⟨j, hj⟩).2.2 x) (s - 1) u v]
        exact ⟨fun ⟨t, ht, htv⟩ => by obtain ⟨tup, htup, rfl⟩ := mem_map.mp ht; exact ⟨tup, htup, htv⟩,
          fun ⟨tup, htup, htv⟩ => ⟨_, mem_map.mpr ⟨tup, htup, rfl⟩, htv⟩⟩
      obtain ⟨hp2, hsz2, hlen2, hwf2, hdp2, hmem2, hW2⟩ := ih (a + 1) (D + 2) r1.1 r1.2 hlen1 hwf1 hdp1 hmem1 hW1
      have hsz1_le : r1.2.length ≤ gs.length + m * m * (m ^ (s - 1) + 1) := by
        dsimp only [r1, walkRoundAC0]; rw [hsz1]; simp only [f, length_map,
          (allTuplesFin_spec (s - 1) m).1, sum_map_const_nat, length_finRange, Nat.mul_assoc]; exact le_rfl
      have hsz_out : (iterWalkAC0 m s (rem + 1) rows gs).2.length ≤
          gs.length + (rem + 1) * (m * m * (m ^ (s - 1) + 1)) := by
        dsimp only [iterWalkAC0]; dsimp only [r1] at hsz1_le hsz2; rw [Nat.succ_mul]; omega
      have hD_step : D + 2 + 2 * rem = D + 2 * (rem + 1) := by omega
      refine ⟨hp1.trans hp2, hsz_out, hlen2, hwf2,
        fun d hd => hD_step ▸ hdp2 d hd, fun row hrow => ⟨(hmem2 row hrow).1, fun w hw =>
          ⟨((hmem2 row hrow).2 w hw).1, hD_step ▸ ((hmem2 row hrow).2 w hw).2⟩⟩, fun u v => ?_⟩
      dsimp only [iterWalkAC0]; obtain ⟨hva, hda, heva⟩ := hW2 u v
      exact ⟨hva, hD_step ▸ hda, fun x => by rw [heva x, show a + 1 + rem = a + (rem + 1) by omega]⟩
private theorem iterParityAC0_spec {N s m : Nat} (hs1 : 1 ≤ s) (h2s : 2 ^ s ≤ N + 2) :
    ∀ (rem D : Nat) (rows : List (List (WireRef N))) (gs : List (AC0Gate N)),
      rows.length = m → GatesWF gs → (∀ d ∈ gateDepths gs, d ≤ D) →
      (∀ r ∈ rows, 1 ≤ r.length ∧ r.length ≤ m ∧ r.length ≤ s ^ rem ∧ ∀ w ∈ r, wWF gs D w) →
      let res := iterParityAC0 s rem rows gs; AC0Prefix gs res.2 ∧ res.2.length ≤ gs.length + rem * (m * m * (N + 3)) ∧
      res.1.length = m ∧ GatesWF res.2 ∧ (∀ d ∈ gateDepths res.2, d ≤ D + 2 * rem) ∧ (∀ r' ∈ res.1, r'.length = 1 ∧
        ∀ w ∈ r', wWF res.2 (D + 2 * rem) w) ∧
      ∀ (k : Nat), k < m → ∀ (x : Assignment N),
        ((res.1.getD k []).headD (.const false)).eval x (evalGates x res.2 []) =
          ((rows.getD k []).map (WireRef.eval x (evalGates x gs []))).foldr xor false := by
  intro rem; induction rem with
  | zero =>
      intro D rows gs hrl hwf hdp hrows; dsimp only [iterParityAC0]; rw [Nat.zero_mul, Nat.add_zero]
      refine ⟨AC0Prefix.refl gs, le_rfl, hrl, hwf, hdp, fun r' hr' => ?_, fun k hk x => ?_⟩
      · have h0 := hrows r' hr'; rw [pow_zero] at h0; exact ⟨Nat.le_antisymm h0.2.2.1 h0.1, h0.2.2.2⟩
      · have hk' : k < rows.length := hrl.symm ▸ hk; have hr0 := hrows (rows[k]'hk') (getElem_mem hk')
        rw [pow_zero] at hr0; have hlen1 : (rows[k]'hk').length = 1 := Nat.le_antisymm hr0.2.2.1 hr0.1
        rcases hrow : rows[k]'hk' with _ | ⟨w, wt⟩; · rw [hrow] at hlen1; cases hlen1
        · have hwt : wt = [] := length_eq_zero_iff.mp (by rw [hrow, length_cons] at hlen1; omega); subst hwt
          simp only [getD_eq_getElem?_getD, getElem?_eq_getElem hk', hrow,
            Option.getD_some, List.headD_cons, map_cons, List.map_nil, foldr_cons, List.foldr_nil, Bool.xor_false]
  | succ rem ih =>
      intro D rows gs hrl hwf hdp hrows
      obtain ⟨hp1, hsz1, hlen1, hwf1, hdp1, hrows1, hev1⟩ := parityRowsStepAC0_spec hs1 h2s
        (le_of_eq (by rw [pow_succ, mul_comm])) rows gs hwf
        (fun d hd => Nat.le_trans (hdp d hd) (Nat.le_add_right D 2)) hrows
      let p1 := parityRowsStepAC0 s gs rows; obtain ⟨hp2, hsz2, hlen2, hwf2, hdp2, hrows2, hev2⟩ :=
        ih (D + 2) p1.1 p1.2 (hlen1.trans hrl) hwf1 hdp1 hrows1
      have hsz_out : (iterParityAC0 s (rem + 1) rows gs).2.length ≤ gs.length + (rem + 1) * (m * m * (N + 3)) := by
        dsimp only [iterParityAC0]; dsimp only [p1] at hsz1 hsz2; rw [hrl] at hsz1; rw [Nat.succ_mul]; omega
      have hD_step : D + 2 + 2 * rem = D + 2 * (rem + 1) := by omega
      refine ⟨hp1.trans hp2, hsz_out, hlen2, hwf2, fun d hd => hD_step ▸ hdp2 d hd, fun r' hr' =>
        ⟨(hrows2 r' hr').1, fun w hw => ⟨(hrows2 r' hr').2 w hw |>.1, hD_step ▸ ((hrows2 r' hr').2 w hw).2⟩⟩,
        fun k hk x => (hev2 k hk x).trans ((hev1 k (hrl.symm ▸ hk) x).trans (by
          rw [getD_eq_getElem?_getD, getElem?_eq_getElem (hrl.symm ▸ hk), Option.getD_some]))⟩
private theorem gateDepths_append_singleton {N : Nat} (gs : List (AC0Gate N)) (g : AC0Gate N) :
    gateDepths (gs ++ [g]) = gateDepths gs ++ [g.depthOf (gateDepths gs)] := by
  unfold gateDepths; rw [gateDepthsFrom_append]; rfl
private theorem initGraphAC0Rows_spec {N m : Nat} (hm2 : m * m ≤ N) :
    let liftI : Fin (m * m) → Fin N := fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩
    let p0 := initGraphAC0Rows hm2
    p0.2.length ≤ 4 * (m * m) ∧ p0.1.length = m ∧ GatesWF p0.2 ∧ (∀ d ∈ gateDepths p0.2, d ≤ 2) ∧
    (∀ row ∈ p0.1, row.length = m ∧ ∀ w ∈ row, wWF p0.2 2 w) ∧
    ∀ u v : Fin m, let w := rowsGet p0.1 u.val v.val
      w.valid p0.2.length = true ∧ w.depthOf (gateDepths p0.2) ≤ 2 ∧
      ∀ x : Assignment N, w.eval x (evalGates x p0.2 []) = true ↔
        WalkLe (graphEdge fun idx => x (liftI idx)) 1 u v := by
  let liftI : Fin (m * m) → Fin N := fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩
  let initF : Fin m → Fin m → List (List (WireRef N)) := fun u v =>
    [[.const (u == v)], [.input (liftI (bipIdx m u v)) true], [.input (liftI (bipIdx m v u)) true]]
  obtain ⟨_, hsz0, hlen0, hwf0, hdp0, hmem0, hw0⟩ := foldr_finRange_AC0 (D := 0) initF [] (fun ⟨_, h⟩ => by cases h)
    (fun _ h => by simp [gateDepths, gateDepthsFrom] at h) fun _ _ _ ht _ hr => by
      simp only [initF, mem_cons, not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> rcases List.mem_singleton.mp hr with rfl <;> exact ⟨rfl, Nat.zero_le _⟩
  have hlen0_g : (initGraphAC0Rows hm2).2.length ≤ 4 * (m * m) := by
    rw [show (initGraphAC0Rows hm2).2.length = ((finRange m).map fun _ => ((finRange m).map fun _ => 4).sum).sum from
      by dsimp only [initGraphAC0Rows]; rw [hsz0]; simp [initF]]; simp; exact Nat.le_of_eq (by ring)
  refine ⟨hlen0_g, hlen0, hwf0, hdp0, hmem0, fun u v => ⟨(hw0 u v).1, (hw0 u v).2.1, fun x => ?_⟩⟩
  dsimp only [initGraphAC0Rows]; rw [(hw0 u v).2.2 x, walkLe_one_iff_reflEdge]
  by_cases huv : u = v <;> simp [initF, liftI, WireRef.eval, graphEdge, reflEdge, huv]
private theorem grigniSipser_final_gate_spec {N k m s r : Nat} (hm2 : m * m ≤ N) (hm_sr : m ≤ s ^ r)
    (hr : r ≤ 6 * k + 18) (rowsW : List (List (WireRef N))) (gsW : List (AC0Gate N)) (hlenW : rowsW.length = m)
    (hmemW : ∀ row ∈ rowsW, row.length = m ∧ ∀ w ∈ row, wWF gsW (2 + 2 * r) w)
    (hWW : ∀ u v : Fin m, let w := rowsGet rowsW u.val v.val
      w.valid gsW.length = true ∧ w.depthOf (gateDepths gsW) ≤ 2 + 2 * r ∧
      ∀ x : Assignment N, w.eval x (evalGates x gsW []) = true ↔
        WalkLe (graphEdge fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) (s ^ r) u v)
    (rowsP : List (List (WireRef N))) (gsP : List (AC0Gate N)) (hlenP : rowsP.length = m) (hwfP : GatesWF gsP)
    (hdpP : ∀ d ∈ gateDepths gsP, d ≤ 2 + 2 * r + 2 * r) (hmemP : ∀ r' ∈ rowsP, r'.length = 1 ∧
      ∀ w ∈ r', wWF gsP (2 + 2 * r + 2 * r) w)
    (hevP : ∀ k0 < m, ∀ x : Assignment N, ((rowsP.getD k0 []).headD (.const false)).eval x (evalGates x gsP []) =
        ((rowsW.getD k0 []).map (WireRef.eval x (evalGates x gsW []))).foldr xor false)
    (hSz_bound : gsP.length + 1 ≤ (24 * k + 77) * (N + 2) ^ 2) :
    let outIns : List (WireRef N) := rowsP.map fun row => (row.headD (.const false)).neg
    let C : AC0Circuit N := ⟨gsP ++ [AC0Gate.andGate outIns], WireRef.gate gsP.length true⟩
    C.WellFormed ∧ C.size ≤ (24 * k + 77) * (N + 2) ^ 2 ∧ C.depth ≤ 24 * k + 75 ∧ ∀ x : Assignment N, C.eval x =
      oddFactorFn m fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩ := by
  let liftI : Fin (m * m) → Fin N := fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩
  let outIns : List (WireRef N) := rowsP.map fun row => (row.headD (.const false)).neg
  let outG := AC0Gate.andGate outIns; let allG := gsP ++ [outG]
  have hwfOut : ∀ w ∈ outIns, wWF gsP (24 * k + 74) w := fun w hw => by
    obtain ⟨row, hrow, rfl⟩ := mem_map.mp hw; obtain ⟨hrlen1, hrws⟩ := hmemP row hrow
    rcases row with _ | ⟨w0, _⟩; · cases hrlen1
    · have hw0 := hrws w0 mem_cons_self; exact ⟨by simpa using hw0.1, by simpa using hw0.2.trans (by omega)⟩
  have hWF : (⟨allG, WireRef.gate gsP.length true⟩ : AC0Circuit N).WellFormed :=
    ⟨by simp [allG, WireRef.valid], fun ⟨i, hi⟩ => by
      dsimp only [allG] at hi ⊢; by_cases hip : i < gsP.length
      · rw [getElem_append_left hip]; exact hwfP ⟨i, hip⟩
      · rw [getElem_append_right (Nat.le_of_not_lt hip)]
        simp only [getElem_singleton, outG, AC0Gate.valid, all_eq_true]
        exact fun w hw => WireRef.valid_mono (by omega) (hwfOut w hw).1⟩
  have hDepth : (⟨allG, WireRef.gate gsP.length true⟩ : AC0Circuit N).depth ≤ 24 * k + 75 :=
    foldl_max_le_of_forall (Nat.zero_le _) fun d hd => by
      rw [show allG = gsP ++ [outG] from rfl, gateDepths_append_singleton] at hd
      rcases mem_append.mp hd with hd' | hd'; · exact (hdpP d hd').trans (by omega)
      · rw [List.mem_singleton.mp hd']; simp only [outG, AC0Gate.depthOf]
        have hf := foldl_max_map_le (xs := outIns) (f := fun w => w.depthOf (gateDepths gsP))
          (Nat.zero_le (24 * k + 74)) fun w hw => (hwfOut w hw).2; omega
  refine ⟨hWF, by dsimp only [AC0Circuit.size, allG]; rw [length_append, length_singleton]; exact hSz_bound,
    hDepth, fun x => ?_⟩
  have hget : (evalGates x (gsP ++ [outG]) []).getD gsP.length false = outG.eval x (evalGates x gsP []) := by
    have h := evalGates_getD_eq x [outG] (evalGates x gsP []) (i := 0) (by simp)
    rw [evalGates_nil_length, Nat.add_zero] at h; rw [evalGates_append]; exact h
  have hrow_par : ∀ u : Fin m, (rowsW.getD u.val []).map (WireRef.eval x (evalGates x gsW [])) =
      (finRange m).map fun v : Fin m => decide (v ∈ graphComp (fun idx => x (liftI idx)) u) := fun u => by
    have huW : u.val < rowsW.length := hlenW.symm ▸ u.isLt; let row := rowsW.getD u.val []
    have hrow_eq : row = rowsW[u.val]'huW := by simp [row, getD_eq_getElem?_getD, getElem?_eq_getElem huW]
    have hrow_len : row.length = m := hrow_eq ▸ (hmemW _ (getElem_mem huW)).1
    refine List.ext_getElem (by rw [length_map, length_map, hrow_len, length_finRange]) fun j hj1 _ => ?_
    have hj : j < m := by rw [length_map, hrow_len] at hj1; exact hj1
    simp only [getElem_map, getElem_finRange, Fin.cast_mk]; have hgetW := (hWW u ⟨j, hj⟩).2.2 x
    have hel : rowsGet rowsW u.val j = row[j]'(hrow_len.symm ▸ hj) := by
      dsimp only [rowsGet]; change row.getD j (.const false) = _
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem (hrow_len.symm ▸ hj), Option.getD_some]
    rw [hel] at hgetW; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, liftI]; rw [hgetW, mem_graphComp_iff]
    exact ⟨fun hw => ⟨s ^ r, hw⟩, fun hr0 => walkLe_mono hm_sr (walkLe_of_reachable hr0)⟩
  have hrow_xor : ∀ u : Fin m, ((rowsP.getD u.val []).headD (.const false)).eval x (evalGates x gsP []) =
      decide ((graphComp (fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) u).card % 2 = 1) := fun u => by
    rw [hevP u.val u.isLt x, hrow_par u, xor_foldr_bool_list, countP_map, countP_eq_length_filter,
      list_filter_finRange_eq]
    exact congrArg (fun k => decide (k % 2 = 1)) (congrArg Finset.card (by ext v; simp [liftI]))
  dsimp only [AC0Circuit.eval]; rw [show (WireRef.gate gsP.length true).eval x (evalGates x (gsP ++ [outG]) []) =
    outG.eval x (evalGates x gsP []) by simp only [WireRef.eval, ↓reduceIte, hget]]
  simp only [outG, AC0Gate.eval, outIns, all_map, Function.comp_def, WireRef.eval_neg]
  rw [Bool.eq_iff_iff, oddFactorFn_iff_even_components, all_eq_true]; simp only [Bool.not_eq_true']
  have hgetP : ∀ ui (hui : ui < rowsP.length), rowsP[ui]'hui = rowsP.getD ui [] := fun ui hui => by
    simp [getD_eq_getElem?_getD, getElem?_eq_getElem hui]
  refine ⟨fun hall u => ?_, fun hev row hrow => ?_⟩
  · have hu : u.val < rowsP.length := hlenP.symm ▸ u.isLt; have h0 := hall _ (getElem_mem hu)
    rw [hgetP u.val hu, hrow_xor u] at h0
    rcases Nat.mod_two_eq_zero_or_one (graphComp (fun idx => x (liftI idx)) u).card with he | ho
    exacts [he, absurd (ho ▸ h0) (by decide)]
  · obtain ⟨ui, hui, rfl⟩ := mem_iff_getElem.mp hrow; rw [hgetP ui hui, hrow_xor ⟨ui, hlenP ▸ hui⟩, hev _]; decide
/-- **Unconditional `f_k ∈ AC⁰` (`grigniSipserFn_in_AC0`):** For every `k : Nat`, `grigniSipserFn k` is computed
unconditionally by the constant-depth, quadratic-size `AC⁰` circuit family `grigniSipserCircuit k N` (`depth ≤ 24 * k +
75`, `size ≤ (24 * k + 77) * (N + 2)^2`). -/
theorem grigniSipserFn_in_AC0 (k : Nat) : (∀ N : Nat, (grigniSipserCircuit k N).WellFormed ∧
      (grigniSipserCircuit k N).size ≤ (24 * k + 77) * (N + 2) ^ 2 ∧ (grigniSipserCircuit k N).depth ≤ 24 * k + 75 ∧
      ∀ x : Assignment N, (grigniSipserCircuit k N).eval x = grigniSipserFn k N x) ∧
    InAC0 (grigniSipserFn k) := by
  have hN : ∀ N : Nat, (grigniSipserCircuit k N).WellFormed ∧
      (grigniSipserCircuit k N).size ≤ (24 * k + 77) * (N + 2) ^ 2 ∧ (grigniSipserCircuit k N).depth ≤ 24 * k + 75 ∧
      ∀ x : Assignment N, (grigniSipserCircuit k N).eval x = grigniSipserFn k N x := fun N => by
    let side := grigniSipserSide k N; let m := side + side; by_cases hm : 1 ≤ m
    · have hm2 : m * m ≤ N := grigniSipserSide_sq_le k N; let L := Nat.log 2 (N + 2); let E := 3 * k + 10
      let y := Nat.clog 2 (L + 2); let Q := E * y; let q := L / Q; let s := max 2 q; let r := 6 * k + 18
      have hcond : 2 ≤ L ∧ 4 * Q ^ 2 ≤ L := by_contra fun h => by simp [m, side, grigniSipserSide, L, E, y, Q, h] at hm
      have hside_le : side ≤ L ^ (3 * k + 9) := by dsimp [side, grigniSipserSide]; simp [hcond.1, hcond.2, L, E, y, Q]
      have hm_le : m ≤ 2 * L ^ (3 * k + 9) := (by omega); have hQ10 : 10 ≤ Q := by
        simpa [Q] using Nat.mul_le_mul (Nat.le_add_left 10 _) (Nat.clog_pos Nat.one_lt_two (Nat.le_add_left 2 L))
      have hdiv : L < Q * (q + 1) := by
        have := Nat.mod_lt L (by omega : 0 < Q); have := Nat.div_add_mod L Q; dsimp [q]; rw [mul_add, mul_one]; omega
      have h4Q : 4 * Q ≤ q := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left
        (((by ring : Q * (4 * Q) = 4 * Q ^ 2).trans_le hcond.2).trans_lt hdiv))
      have hs_eq : s = q := max_eq_right (by omega); have h2Ls2 : 2 * L ≤ s ^ 2 := by
        rw [hs_eq]; exact ((Nat.mul_le_mul_left 2 hdiv.le).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q
          (by omega : q + 1 ≤ 2 * q)))).trans ((by ring : 2 * (Q * (2 * q)) = 4 * Q * q).trans_le
          ((Nat.mul_le_mul_right q h4Q).trans_eq (sq q).symm))
      have hm_sr : m ≤ s ^ r := ((hm_le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two
        (by omega : 1 ≤ 3 * k + 9)))).trans_eq (Nat.mul_pow 2 L _).symm).trans ((Nat.pow_le_pow_left h2Ls2 _).trans_eq
          (by rw [← Nat.pow_mul]; congr 1; dsimp [r]; ring))
      have hsL : s ≤ L := hs_eq ▸ Nat.div_le_self L Q; have h2L_N : 2 ^ L ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
      have h2s_N : 2 ^ s ≤ N + 2 := (Nat.pow_le_pow_right Nat.zero_lt_two hsL).trans h2L_N
      have hms1_N : m ^ (s - 1) ≤ N + 2 := by
        have hLy := Nat.le_pow_clog Nat.one_lt_two (L + 2)
        have h2y : 2 ≤ 2 ^ y := Nat.le_pow (Nat.clog_pos Nat.one_lt_two (Nat.le_add_left 2 L))
        have hmQ : m ≤ 2 ^ Q := (hm_le.trans (Nat.mul_le_mul h2y (Nat.pow_le_pow_left
          (Nat.le_trans (Nat.le_add_right L 2) hLy) _))).trans_eq
          (by rw [← Nat.pow_mul, ← pow_add]; congr 1; dsimp [Q, E, y]; ring)
        have hsm_L : (s - 1) * Nat.clog 2 m ≤ L :=
          ((Nat.mul_le_mul (Nat.sub_le _ _) (Nat.clog_le_of_le_pow hmQ)).trans_eq (hs_eq ▸ rfl)).trans
            (Nat.div_mul_le_self L Q)
        exact ((Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two m) _).trans_eq (by rw [← Nat.pow_mul,
          mul_comm])).trans
          ((Nat.pow_le_pow_right Nat.zero_lt_two hsm_L).trans h2L_N)
      obtain ⟨hlen0_g, hlen0, hwf0, hdp0, hmem0, hw0⟩ := initGraphAC0Rows_spec hm2; let p0 := initGraphAC0Rows hm2
      have hW0 : ∀ u v : Fin m, let w := rowsGet p0.1 u.val v.val; w.valid p0.2.length = true ∧
          w.depthOf (gateDepths p0.2) ≤ 2 ∧ ∀ x : Assignment N, w.eval x (evalGates x p0.2 []) = true ↔
          WalkLe (graphEdge fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) (s ^ 0) u v := fun u v =>
        ⟨(hw0 u v).1, (hw0 u v).2.1, fun x => by rw [pow_zero]; exact (hw0 u v).2.2 x⟩
      have hs1 : 1 ≤ s := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_max_left 2 q)
      obtain ⟨_, hszW, hlenW, hwfW, hdpW, hmemW, hWW⟩ := iterWalkAC0_spec hm2 hs1 r 0 2 p0.1 p0.2 hlen0 hwf0 hdp0 hmem0
        hW0
      let pW := iterWalkAC0 m s r p0.1 p0.2
      have hrowsW_in : ∀ row ∈ pW.1, 1 ≤ row.length ∧ row.length ≤ m ∧ row.length ≤ s ^ r ∧
          ∀ w ∈ row, wWF pW.2 (2 + 2 * r) w := fun row hrow =>
        ⟨(hmemW row hrow).1 ▸ hm, (hmemW row hrow).1.le, (hmemW row hrow).1 ▸ hm_sr, (hmemW row hrow).2⟩
      obtain ⟨_, hszP, hlenP, hwfP, hdpP, hmemP, hevP⟩ :=
        iterParityAC0_spec hs1 h2s_N r (2 + 2 * r) pW.1 pW.2 hlenW hwfW hdpW hrowsW_in
      let pP := iterParityAC0 s r pW.1 pW.2; have hSz_bound : pP.2.length + 1 ≤ (24 * k + 77) * (N + 2) ^ 2 := by
        have h1_sq : 1 ≤ (N + 2) ^ 2 := Nat.pow_pos (by omega)
        have h0_N2 : p0.2.length ≤ 4 * (N + 2) ^ 2 := hlen0_g.trans
          (Nat.mul_le_mul_left 4 (hm2.trans ((Nat.le_add_right N 2).trans (Nat.le_self_pow (by decide) _))))
        have hN3_le : m * m * (N + 3) ≤ 2 * (N + 2) ^ 2 :=
          (Nat.mul_le_mul (hm2.trans (Nat.le_add_right N 2)) (by omega : N + 3 ≤ 2 * (N + 2))).trans_eq (by ring)
        have hm1 : m * m * (m ^ (s - 1) + 1) ≤ m * m * (N + 3) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hms1_N 1)
        have hszW_bound : r * (m * m * (m ^ (s - 1) + 1)) + r * (m * m * (N + 3)) ≤ (24 * k + 72) * (N + 2) ^ 2 := by
          have hmN := Nat.add_le_add (hm1.trans hN3_le) hN3_le
          exact ((Nat.mul_add r _ _).symm.trans_le (Nat.mul_le_mul_left r hmN)).trans_eq (by dsimp [r]; ring)
        exact (by dsimp only [pP, pW] at hszW hszP ⊢; omega :
          pP.2.length + 1 ≤ 4 * (N + 2) ^ 2 + (24 * k + 72) * (N + 2) ^ 2 + (N + 2) ^ 2).trans_eq (by ring)
      dsimp only [grigniSipserCircuit, grigniSipserFn]
      have hm_circ : 1 ≤ grigniSipserSide k N + grigniSipserSide k N := hm; simp only [hm_circ, ↓reduceDIte]
      have hWW' : ∀ u v : Fin m, let w := rowsGet pW.1 u.val v.val
          w.valid pW.2.length = true ∧ w.depthOf (gateDepths pW.2) ≤ 2 + 2 * r ∧
          ∀ x : Assignment N, w.eval x (evalGates x pW.2 []) = true ↔
            WalkLe (graphEdge fun idx => x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hm2⟩) (s ^ r) u v := fun u v =>
        ⟨(hWW u v).1, (hWW u v).2.1, fun x => by rw [← Nat.zero_add r]; exact (hWW u v).2.2 x⟩
      exact grigniSipser_final_gate_spec hm2 hm_sr (le_refl _) pW.1 pW.2 hlenW hmemW hWW' pP.1 pP.2
        hlenP hwfP hdpP hmemP hevP hSz_bound
    · have hm0 : m = 0 := (by omega); dsimp only [grigniSipserCircuit]; rw [dite_eq_right_of_eq_false (eq_false hm)]
      refine ⟨⟨rfl, fun ⟨_, h⟩ => by cases h⟩, Nat.zero_le _, Nat.zero_le _, fun x => ?_⟩
      dsimp only [AC0Circuit.eval, WireRef.eval, grigniSipserFn]; symm; rw [oddFactorFn_iff_even_components]; intro u
      exact Fin.elim0 (u.cast hm0)
  exact ⟨hN, ⟨24 * k + 75, 24 * k + 77, 2, grigniSipserCircuit k, hN⟩⟩
private def grigniSipserC1 : Nat := 8 * (4 * 14 ^ 3 * 34603008 ^ 2)
/-- **Grigni–Sipser ('92) Monotone Quasipolynomial Hierarchy:** `grigniSipserFn k N` requires monotone circuit size
`> A * (N + 2) ^ (d * (Nat.log 2 (N + 2)) ^ k)` for all sufficiently large `N`. -/
theorem grigniSipserFn_monotone_quasipoly_hierarchy_lb (k A d : Nat) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ C : MonotoneCircuit N, ComputesMonoFn C (grigniSipserFn k N) →
      A * (N + 2) ^ (d * (Nat.log 2 (N + 2)) ^ k) < C.size := by
  let E := 3 * k + 10; obtain ⟨My, hMy⟩ := nat_poly_le_two_pow 2 (64 * E ^ 2)
  obtain ⟨Ms, hMs⟩ := nat_poly_le_two_pow (6 * k + 18) 16
  let tailMin := max (grigniSipserC1 * (k + 6) ^ 2) (2 * d + Nat.log 2 (A + 1) + 4)
  let Lmin := max 4 (max (2 ^ My) (max Ms tailMin)); refine ⟨2 ^ Lmin, fun N hN C hC => ?_⟩; let L := Nat.log 2 (N + 2)
  let y := Nat.clog 2 (L + 2)
  have hL_ge : Lmin ≤ L := (Nat.log_pow Nat.one_lt_two Lmin).symm ▸ Nat.log_mono_right (by omega)
  have hL4 := (le_max_left 4 _).trans hL_ge; have hLMy := ((le_max_left _ _).trans (le_max_right 4 _)).trans hL_ge
  have hLMs := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 4 _))).trans hL_ge
  have hLC1 := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right 4 _)))).trans hL_ge
  have hLdA := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right 4 _)))).trans hL_ge
  have hy_gt : My < y := by
    have h1 : 2 ^ My < 2 ^ y := hLMy.trans_lt ((Nat.lt_add_of_pos_right Nat.zero_lt_two).trans_le (Nat.le_pow_clog
      Nat.one_lt_two _))
    by_contra hle; exact Nat.not_lt_of_ge (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.not_lt.mp hle)) h1
  have hy1 : 1 ≤ y := Nat.lt_of_le_of_lt (Nat.zero_le My) hy_gt; have h4Ey : 4 * (E * y) ^ 2 ≤ L := by
    have h64 : 64 * (E ^ 2 * y ^ 2) ≤ 2 ^ y := (by ring : 64 * (E ^ 2 * y ^ 2) = 64 * E ^ 2 * y ^ 2).trans_le
      (hMy y hy_gt.le)
    have h2ym1 : 2 ^ (y - 1) < L + 2 := by
      by_contra hle; have := Nat.clog_le_of_le_pow (Nat.not_lt.mp hle); change y ≤ y - 1 at this; omega
    have h2y_eq : 2 ^ y = 2 * 2 ^ (y - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hy1, pow_succ, mul_comm]
    have hP1 : 1 ≤ E ^ 2 * y ^ 2 := Nat.mul_pos (Nat.pow_pos (by dsimp [E]; omega)) (Nat.pow_pos hy1)
    exact (by ring : 4 * (E * y) ^ 2 = 4 * (E ^ 2 * y ^ 2)).trans_le (by omega)
  have h2L_N := Nat.pow_log_le_self 2 (Nat.add_pos_right N Nat.zero_lt_two).ne'
  have hS_sq : L ^ (3 * k + 9) ≤ Nat.sqrt N / 2 := by
    let S := L ^ (3 * k + 9); have hS1 : 1 ≤ S := Nat.pow_pos (by omega)
    have hS_sq1 : S ≤ S ^ 2 := (Nat.le_mul_of_pos_right S hS1).trans_eq (sq S).symm; have h16 : 16 * S ^ 2 ≤ 2 ^ L :=
      (by dsimp [S]; rw [← Nat.pow_mul]; congr 2; ring : 16 * S ^ 2 = 16 * L ^ (6 * k + 18)) ▸ hMs L hLMs
    have hbound : (2 * S + 1) ^ 2 + 2 ≤ N + 2 := ((by ring : (2 * S + 1) ^ 2 + 2 = 4 * S ^ 2 + 4 * S + 3).trans_le
      (by have : 1 ≤ S ^ 2 := Nat.pow_pos hS1; omega)).trans (h16.trans h2L_N)
    have := Nat.le_sqrt.mpr ((sq (2 * S + 1)).symm ▸ (by omega : (2 * S + 1) ^ 2 ≤ N)); omega
  have hside_eq : grigniSipserSide k N = L ^ (3 * k + 9) := by
    have hc : 2 ≤ L ∧ 4 * (E * y) ^ 2 ≤ L := ⟨by omega, h4Ey⟩
    dsimp only [grigniSipserSide]; simp only [L, E, y, hc.1, hc.2, and_self, ↓reduceIte, Nat.min_eq_right hS_sq]
  let side := grigniSipserSide k N; let t := L ^ (k + 2); have ht1 : 1 ≤ t := Nat.pow_pos (by omega)
  have hlogt : Nat.log 2 (t + 2) + 2 ≤ (k + 6) * L := by
    have ht_le : t ≤ 2 ^ ((k + 2) * L) := (Nat.pow_le_pow_left (nat_le_two_pow L) _).trans_eq (by rw [← Nat.pow_mul,
      mul_comm])
    have hk2 : 2 ≤ (k + 2) * L := le_trans (by omega) (Nat.mul_le_mul (Nat.le_add_left 2 k) (by omega : 1 ≤ L))
    have h2k : 4 ≤ 2 ^ ((k + 2) * L) := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right Nat.zero_lt_two hk2
    have hlt := Nat.log_lt_of_lt_pow (Nat.add_pos_right t Nat.zero_lt_two).ne'
      (by rw [pow_succ]; omega : t + 2 < 2 ^ ((k + 2) * L + 1))
    have hmul : (k + 2) * L + 2 ≤ (k + 6) * L := (by rw [Nat.add_mul, Nat.add_mul]; omega); omega
  have hthresh : cgrssVertexThreshold t ≤ side := by
    dsimp only [side]; rw [hside_eq]
    have h1 := (cgrssVertexThreshold_le t).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 2 * t + 12 ≤ 14 * t) 3).trans_eq (Nat.mul_pow _ _ _))))
      ((Nat.pow_le_pow_left hlogt 2).trans_eq (Nat.mul_pow _ _ _))))
    have h3 := (h1.trans_eq ((mul_reassoc_4 _ _ _ _ _).trans (congrArg (· * _) (Nat.mul_assoc 8 _ _).symm))).trans
      (Nat.mul_le_mul hLC1 (Nat.mul_le_mul_right _
        ((by rw [← Nat.pow_mul, show (k + 2) * 3 = 3 * k + 6 by omega] : t ^ 3 = L ^ (3 * k + 6)).le)))
    exact h3.trans_eq (by rw [← pow_add, ← pow_succ'])
  let fmap : Fin N → MonoWire ((side + side) * (side + side)) := fun i =>
    if hi : i.val < (side + side) * (side + side) then .var ⟨i.val, hi⟩ else .const false
  have hsub := substMonoCircuit_spec fmap
    (fun i _ => by dsimp [fmap]; split <;> rfl) (fun i z _ => by dsimp [fmap]; split <;> rfl) C hC.1
  have hC' : ComputesMonoFn (substMonoCircuit fmap C) (oddFactorFn (side + side)) := ⟨hsub.1, fun z => by
    rw [hsub.2.2 z, hC.2]; dsimp [grigniSipserFn, fmap]; congr 1; funext idx
    have hlt : idx.val < (side + side) * (side + side) := idx.isLt; simp only [hlt]; rfl⟩
  have hlb := hsub.2.1 ▸ oddFactor_monotone_exp_lb ht1 hthresh (substMonoCircuit fmap C) hC'
  have hN_lt := Nat.lt_pow_succ_log_self Nat.one_lt_two (N + 2)
  have hA_lt := (Nat.lt_pow_succ_log_self Nat.one_lt_two (A + 1)).le.trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : Nat.log 2 (A + 1) + 1 ≤ L))
  have hexp : L + d * L ^ k * (L + 1) ≤ t := by
    have h1 : L + d * L ^ k * (L + 1) ≤ L * L ^ k + d * L ^ k * (2 * L) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right L (Nat.pow_pos (by omega)))
        (Nat.mul_le_mul_left _ (by omega : L + 1 ≤ 2 * L))
    have h2 : L * L ^ k + d * L ^ k * (2 * L) = (1 + 2 * d) * L ^ (k + 1) := by
      have hL : L * L ^ k = L ^ (k + 1) := (pow_succ' L k).symm; rw [← hL]; ring
    exact h1.trans (h2 ▸ ((Nat.mul_le_mul_right _ (by omega : 1 + 2 * d ≤ L)).trans_eq (pow_succ' L (k + 1)).symm))
  exact (pow_log_prod_lt_pow A N L (Nat.log 2 (N + 2)).succ (d * L ^ k) (by omega) hN_lt (by omega)).trans_le
    ((Nat.pow_le_pow_right Nat.zero_lt_two hexp).trans hlb)
/-! ## Section 7: Monotone Negation & Natural Proofs Barriers -/
private theorem oddFactorFn_false_zero {m : Nat} (hm : 1 ≤ m) : oddFactorFn m (fun _ => false) = false := by
  rw [Bool.eq_false_iff]; intro h; rw [oddFactorFn_iff_even_components] at h
  have hcomp : graphComp (fun _ => false) ⟨0, hm⟩ = {⟨0, hm⟩} := by
    ext v; simp only [mem_graphComp_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hw⟩ => by cases hw with | refl => rfl | step hedge _ => simp [graphEdge] at hedge,
      fun hv => hv ▸ ⟨0, WalkLe.refl 0 _⟩⟩
  have := h ⟨0, hm⟩; rw [hcomp, card_singleton] at this; omega
/-- **Negation Barrier for `Match`:** No monotone circuit agrees with `!bipPMFn n` on empty and complete
bipartite graphs (`approximator_cannot_close_under_negation`). -/
theorem bipPM_negation_barrier {n : Nat} (hn : 1 ≤ n) (C : MonotoneCircuit (n * n)) :
    C.eval (fun _ => false) ≠ !bipPMFn n (fun _ => false) ∨ C.eval (fun _ => true) ≠ !bipPMFn n (fun _ => true) :=
  approximator_cannot_close_under_negation (fun _ _ => rfl) (by
    unfold bipPMFn; rw [decide_eq_false_iff_not]; rintro ⟨σ, hσ⟩; cases hσ ⟨0, hn⟩)
    (by unfold bipPMFn; rw [decide_eq_true_iff]; exact ⟨Equiv.refl _, fun _ => rfl⟩) C
/-- **Negation Barrier for `Odd` (`Odd ∈ NC²` is non-monotone):** No monotone circuit computes `!oddFactorFn (n + n)`
across empty and complete graphs. -/
theorem oddFactor_negation_barrier {n : Nat} (hn : 1 ≤ n) (C : MonotoneCircuit ((n + n) * (n + n))) :
    C.eval (fun _ => false) ≠ !oddFactorFn (n + n) (fun _ => false) ∨
    C.eval (fun _ => true) ≠ !oddFactorFn (n + n) (fun _ => true) :=
  approximator_cannot_close_under_negation (fun _ _ => rfl)
    (oddFactorFn_false_zero (by omega))
    (oddFactorFn_monotone (fun _ _ => rfl) (oddFactorFn_bipEmbed_permAssign (Equiv.refl (Fin n)))) C
/-- **Negation Barrier for `grigniSipserFn k N` (`f_k ∈ AC⁰` vs Monotone Hierarchy):**
Whenever `1 ≤ grigniSipserSide k N`, no monotone circuit can compute `!grigniSipserFn k N`. -/
theorem grigniSipser_negation_barrier {k N : Nat} (hs : 1 ≤ grigniSipserSide k N) (C : MonotoneCircuit N) :
    C.eval (fun _ => false) ≠ !grigniSipserFn k N (fun _ => false) ∨
    C.eval (fun _ => true) ≠ !grigniSipserFn k N (fun _ => true) :=
  approximator_cannot_close_under_negation (fun _ _ => rfl)
    (by dsimp only [grigniSipserFn]; exact oddFactorFn_false_zero (by omega))
    (by
      dsimp only [grigniSipserFn]; exact oddFactorFn_monotone (fun _ _ => rfl)
        (oddFactorFn_bipEmbed_permAssign (Equiv.refl (Fin (grigniSipserSide k N))))) C
/-- **Natural Proofs Coexistence:** Packages `razborov_rudich_natural_proofs_barrier` and
`firstHardTable_useful_yet_anti_large` with `InAC0 (grigniSipserFn k)` and `InDSPACE_log_sq oddFactorInput`. -/
theorem cgrss_monotone_vs_natural_proofs_barrier (k : Nat) :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) → UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ LargeDensity (isFirstHardProp S) invDenom)) ∧ InAC0 (grigniSipserFn k) ∧ InDSPACE_log_sq oddFactorInput :=
  ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => firstHardTable_useful_yet_anti_large S hS, (grigniSipserFn_in_AC0 k).2,
   oddFactor_in_NC2_and_DSPACE_log_sq.2⟩
end PNP.CGRSSMatchingSunflowerMonotoneLB
