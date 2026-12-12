/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import PNP.DeterministicQueryLiftingCore
import PNP.RandomizedQueryAndCommCore
import PNP.KLMY21ANDLogRankAndLiftingTheorem

/-!
# Intersection Sampling Lemma & Sharpened Razborov Corruption (`Klauck10` §§3.4–3.5)

Formalizes the intersection distributions (`Definition 2`), coordinate-removal identities
(`Lemma 4`), sharpened first-principles Razborov rectangle corruption (`c_0 = 2904 / 4225 > 2 / 3`),
input-independent sub-universe averaging over `C([n'], 4m' - 1)`, additive and multiplicative
Intersection Sampling (`Lemmas 5 & 7`), and Stirling-free central-binomial dual growth
(`r_k = C(2k, k) (2 / 3)^k`) for Hartmut Klauck, *"A Strong Direct Product Theorem for
Disjointness"*, *STOC 2010* (`https://doi.org/10.1145/1806689.1806702` /
`https://doi.org/10.48550/arXiv.0908.2940`).
-/

set_option autoImplicit false

namespace PNP.Klauck10IntersectionSamplingCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.CommunicationComplexityClassesCore (BoolRect)
open PNP.RandomizedQueryAndCommCore (InputDist)

/-! ## Section 1: Finite Set-Pair Rectangles, Assignment Bridges, & `μ_{k, V, m}` -/

/-- A pair of finite subsets `(A, B)` over universe element type `α`. -/
abbrev SetPair (α : Type) := Finset α × Finset α
/-- A combinatorial rectangle `PA × PB` over finite subsets of `α`. -/
structure SetRect (α : Type) where
  -- Alice's subset-acceptance predicate.
  PA : Finset α → Bool
  -- Bob's subset-acceptance predicate.
  PB : Finset α → Bool
/-- Membership `(A, B) ∈ R` in a `SetRect α`. -/
def SetRect.mem {α : Type} (R : SetRect α) (A B : Finset α) : Bool := R.PA A && R.PB B
/-- Sub-rectangle `R_I` restricting `R` to pairs `(A, B)` containing `I` on both sides (`I ⊆ A` and `I ⊆ B`, i.e.
`I ⊆ A ∩ B`). -/
def SetRect.restrictTo {α : Type} [DecidableEq α] (R : SetRect α) (I : Finset α) : SetRect α where
  PA A := decide (I ⊆ A) && R.PA A
  PB B := decide (I ⊆ B) && R.PB B
/-- Projected rectangle `R'_I` on a reduced universe disjoint from `I`, obtained by reinserting the fixed
intersecting coordinates `I` into both inputs (`A' ↦ A' ∪ I`, `B' ↦ B' ∪ I`). -/
def SetRect.projectOut {α : Type} [DecidableEq α] (R : SetRect α) (I : Finset α) : SetRect α where
  PA A' := R.PA (A' ∪ I)
  PB B' := R.PB (B' ∪ I)
/-- Characteristic Boolean assignment of a subset `A : Finset (Fin n)`. -/
def finsetToAssign {n : ℕ} (A : Finset (Fin n)) : Assignment n := fun i => decide (i ∈ A)
/-- Convert an `n`-bit Boolean assignment `x : Assignment n` to its characteristic `Finset (Fin n)`. -/
def assignToFinset {n : ℕ} (x : Assignment n) : Finset (Fin n) := Finset.univ.filter fun i => x i = true
/-- Left inverse `assignToFinset (finsetToAssign A) = A` for subsets of `Fin n`. -/
theorem assignToFinset_finsetToAssign {n : ℕ} (A : Finset (Fin n)) : assignToFinset (finsetToAssign A) = A := by
  ext i; simp [assignToFinset, finsetToAssign]
/-- Right inverse `finsetToAssign (assignToFinset x) = x` for `n`-bit assignments. -/
theorem finsetToAssign_assignToFinset {n : ℕ} (x : Assignment n) : finsetToAssign (assignToFinset x) = x := by
  funext i
  simp only [finsetToAssign, assignToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> rfl
/-- Number of intersecting coordinates `i : Fin n` where `x i = true ∧ y i = true`. -/
def interCardAssign {n : ℕ} (x y : Assignment n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card
/-- `interCardAssign x y` coincides with `(assignToFinset x ∩ assignToFinset y).card`. -/
theorem interCardAssign_eq_card_inter {n : ℕ} (x y : Assignment n) :
    interCardAssign x y = (assignToFinset x ∩ assignToFinset y).card := by
  dsimp only [interCardAssign, assignToFinset]
  congr 1; ext i; simp
/-- Pull a `BoolRect (Assignment n) (Assignment n)` back along `finsetToAssign` to `SetRect (Fin n)`. -/
def SetRect.ofBoolRect {n : ℕ} (R : BoolRect (Assignment n) (Assignment n)) : SetRect (Fin n) where
  PA A := R.A (finsetToAssign A)
  PB B := R.B (finsetToAssign B)
/-- `SetRect.ofBoolRect` agrees pointwise with `BoolRect.mem` on all finite subsets `A, B`. -/
theorem SetRect.ofBoolRect_mem {n : ℕ} (R : BoolRect (Assignment n) (Assignment n)) (A B : Finset (Fin n)) :
    (SetRect.ofBoolRect R).mem A B = R.mem (finsetToAssign A) (finsetToAssign B) := rfl
/-- Exact-intersection slice `S_{I, V} ∩ {|A| = |B| = m}` (`Klauck10 Definition 2`): pairs `(A, B)` of `m`-element
subsets of `V` whose intersection is exactly `I`. -/
def sliceSupportOn {α : Type} [DecidableEq α] (V : Finset α) (m : ℕ) (I : Finset α) : Finset (SetPair α) :=
  ((V.powersetCard m) ×ˢ (V.powersetCard m)).filter fun p => p.1 ∩ p.2 = I
/-- Support `T_{k, V} ∩ {|A| = |B| = m}` of `μ_{k, |V|, m}` (`Klauck10 Definition 2`): pairs `(A, B)` of
`m`-element subsets of `V` with `(A ∩ B).card = k`. -/
def interSupportOn {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) : Finset (SetPair α) :=
  ((V.powersetCard m) ×ˢ (V.powersetCard m)).filter fun p => (p.1 ∩ p.2).card = k
/-- `interSupportOn V k m` partitions cleanly over `I ∈ V.powersetCard k` into the disjoint slices `sliceSupportOn
V m I`. -/
theorem interSupportOn_eq_biUnion_slice {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) :
    interSupportOn V k m = (V.powersetCard k).biUnion (sliceSupportOn V m) := by
  ext ⟨A, B⟩; simp only [interSupportOn, sliceSupportOn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨hAV, hAc⟩, ⟨hBV, hBc⟩⟩, hcard⟩
    exact ⟨A ∩ B, ⟨Finset.inter_subset_left.trans hAV, hcard⟩, ⟨⟨hAV, hAc⟩, ⟨hBV, hBc⟩⟩, rfl⟩
  · rintro ⟨I, ⟨_, hIc⟩, ⟨⟨hAV, hAc⟩, ⟨hBV, hBc⟩⟩, hAB⟩
    exact ⟨⟨⟨hAV, hAc⟩, ⟨hBV, hBc⟩⟩, by rw [hAB, hIc]⟩
/-- Distinct intersection witnesses `I₁ ≠ I₂` define disjoint slices `sliceSupportOn V m I`. -/
theorem pairwiseDisjoint_sliceSupportOn {α : Type} [DecidableEq α]
    (V : Finset α) (m : ℕ) {I₁ I₂ : Finset α} (hne : I₁ ≠ I₂) :
    Disjoint (sliceSupportOn V m I₁) (sliceSupportOn V m I₂) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
/-- Exact cardinality of a single intersection slice `sliceSupportOn V m I` for `I ⊆ V` with `I.card = k ≤ m`:
choosing `A \ I` of size `m - k` from `V \ I` (size `|V| - k`), then choosing `B \ I` of size `m - k` disjointly
from `(V \ I) \ (A \ I)` (size `|V| - m`). -/
theorem card_sliceSupportOn {α : Type} [DecidableEq α]
    {V I : Finset α} {k m : ℕ} (hIV : I ⊆ V) (hIk : I.card = k) (hkm : k ≤ m) : (sliceSupportOn V m I).card =
      Nat.choose (V.card - k) (m - k) * Nat.choose (V.card - m) (m - k) := by
  let S := ((V \ I).powersetCard (m - k)).sigma fun A' => ((V \ I) \ A').powersetCard (m - k)
  have hScard : S.card = Nat.choose (V.card - k) (m - k) * Nat.choose (V.card - m) (m - k) := by
    rw [Finset.card_sigma]
    have hVI : (V \ I).card = V.card - k := by
      rw [Finset.card_sdiff_of_subset hIV, hIk]
    by_cases hmk : m - k ≤ V.card - k
    · have hconst : ∀ A' ∈ (V \ I).powersetCard (m - k),
          (((V \ I) \ A').powersetCard (m - k)).card = Nat.choose (V.card - m) (m - k) := by
        intro A' hA'; obtain ⟨hA'sub, hA'c⟩ := Finset.mem_powersetCard.mp hA'
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hA'sub, hVI, hA'c]
        have : V.card - k - (m - k) = V.card - m := (by omega); rw [this]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hVI]
    · have hempty : (V \ I).powersetCard (m - k) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_powersetCard, hVI]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hempty, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  rw [← hScard]
  refine Finset.card_bij (fun p _ => ⟨p.1 \ I, p.2 \ I⟩) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    obtain ⟨hABp, hAB_eq⟩ := Finset.mem_filter.mp hp; obtain ⟨hAp, hBp⟩ := Finset.mem_product.mp hABp
    obtain ⟨hAV, hAc⟩ := Finset.mem_powersetCard.mp hAp; obtain ⟨hBV, hBc⟩ := Finset.mem_powersetCard.mp hBp
    have hIA : I ⊆ A := hAB_eq ▸ Finset.inter_subset_left; have hIB : I ⊆ B := hAB_eq ▸ Finset.inter_subset_right
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · exact Finset.sdiff_subset_sdiff hAV (Finset.Subset.refl I)
    · rw [Finset.card_sdiff_of_subset hIA, hAc, hIk]
    · intro x hx
      obtain ⟨hxB, hxI⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hBV hxB, hxI⟩, fun hxAI => ?_⟩
      have hxA := (Finset.mem_sdiff.mp hxAI).1; have : x ∈ I := hAB_eq ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩
      exact hxI this
    · rw [Finset.card_sdiff_of_subset hIB, hBc, hIk]
  · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hEq
    have hAB₁ := (Finset.mem_filter.mp hp₁).2; have hAB₂ := (Finset.mem_filter.mp hp₂).2
    have hIA₁ : I ⊆ A₁ := hAB₁ ▸ Finset.inter_subset_left; have hIB₁ : I ⊆ B₁ := hAB₁ ▸ Finset.inter_subset_right
    have hIA₂ : I ⊆ A₂ := hAB₂ ▸ Finset.inter_subset_left; have hIB₂ : I ⊆ B₂ := hAB₂ ▸ Finset.inter_subset_right
    have h1 : A₁ \ I = A₂ \ I := congrArg Sigma.fst hEq; have h2 : B₁ \ I = B₂ \ I := eq_of_heq (Sigma.mk.inj hEq).2
    have hA : A₁ = A₂ := by
      calc A₁ = (A₁ \ I) ∪ I := (Finset.sdiff_union_of_subset hIA₁).symm
        _ = (A₂ \ I) ∪ I := by rw [h1]
        _ = A₂ := Finset.sdiff_union_of_subset hIA₂
    have hB : B₁ = B₂ := by
      calc B₁ = (B₁ \ I) ∪ I := (Finset.sdiff_union_of_subset hIB₁).symm
        _ = (B₂ \ I) ∪ I := by rw [h2]
        _ = B₂ := Finset.sdiff_union_of_subset hIB₂
    exact Prod.ext hA hB
  · rintro ⟨A', B'⟩ hS
    obtain ⟨hA'p, hB'p⟩ := Finset.mem_sigma.mp hS; obtain ⟨hA'VI, hA'c⟩ := Finset.mem_powersetCard.mp hA'p
    obtain ⟨hB'VIA, hB'c⟩ := Finset.mem_powersetCard.mp hB'p
    have hdisjAI : Disjoint A' I := Finset.disjoint_left.mpr fun x hxA hxI =>
      (Finset.mem_sdiff.mp (hA'VI hxA)).2 hxI
    have hdisjBI : Disjoint B' I := Finset.disjoint_left.mpr fun x hxB hxI =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hB'VIA hxB)).1).2 hxI
    have hdisjAB : Disjoint A' B' := Finset.disjoint_left.mpr fun x hxA hxB =>
      (Finset.mem_sdiff.mp (hB'VIA hxB)).2 hxA
    refine ⟨(A' ∪ I, B' ∪ I), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hA'VI.trans Finset.sdiff_subset) hIV, ?_⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.union_subset
         ((hB'VIA.trans Finset.sdiff_subset).trans Finset.sdiff_subset) hIV, ?_⟩⟩, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjAI, hA'c, hIk]; omega
    · rw [Finset.card_union_of_disjoint hdisjBI, hB'c, hIk]; omega
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxA | hxI, hxB | hxI'⟩
        · exact False.elim (Finset.disjoint_left.mp hdisjAB hxA hxB)
        · exact hxI'
        · exact hxI
        · exact hxI
      · intro hxI
        exact ⟨Or.inr hxI, Or.inr hxI⟩
    · ext1
      · exact Finset.union_sdiff_cancel_right hdisjAI
      · exact heq_of_eq (Finset.union_sdiff_cancel_right hdisjBI)
/-- Elementary binomial product identity `C(n, k) · C(n - k, m - k) = C(n, m) · C(m, k)` for `k ≤ m ≤ n`, proved
combinatorially by nested subset selection `{ (M, I) | M ⊆ [n], I ⊆ M }`. -/
theorem choose_mul_choose_sub (n m k : ℕ) (hkm : k ≤ m) (_hmn : m ≤ n) :
    Nat.choose n k * Nat.choose (n - k) (m - k) = Nat.choose n m * Nat.choose m k :=
  (@Nat.choose_mul n m k hkm).symm
/-- Exact support cardinality of `interSupportOn V k m` (`Klauck10 Definition 2`): both `C(|V|, k) · C(|V| - k, m -
k) · C(|V| - m, m - k)` and `C(|V|, m) · C(m, k) · C(|V| - m, m - k)`. -/
theorem card_interSupportOn {α : Type} [DecidableEq α] (V : Finset α) {k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ V.card) :
    (interSupportOn V k m).card = Nat.choose V.card k *
        (Nat.choose (V.card - k) (m - k) * Nat.choose (V.card - m) (m - k)) ∧ (interSupportOn V k m).card =
      Nat.choose V.card m * Nat.choose m k * Nat.choose (V.card - m) (m - k) := by
  have hdisj : (V.powersetCard k : Set (Finset α)).PairwiseDisjoint (sliceSupportOn V m) :=
    fun _ _ _ _ hne => pairwiseDisjoint_sliceSupportOn V m hne
  have h1 : (interSupportOn V k m).card = Nat.choose V.card k *
        (Nat.choose (V.card - k) (m - k) * Nat.choose (V.card - m) (m - k)) := by
    rw [interSupportOn_eq_biUnion_slice, Finset.card_biUnion hdisj]
    have hconst : ∀ I ∈ V.powersetCard k, (sliceSupportOn V m I).card =
          Nat.choose (V.card - k) (m - k) * Nat.choose (V.card - m) (m - k) := by
      intro I hI; obtain ⟨hIV, hIk⟩ := Finset.mem_powersetCard.mp hI; exact card_sliceSupportOn hIV hIk hkm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  refine ⟨h1, ?_⟩
  rw [h1, ← Nat.mul_assoc, choose_mul_choose_sub V.card m k hkm hmn]
/-- `interSupportOn V k m` is nonempty (positive cardinality) whenever `k ≤ m` and `2 * m ≤ V.card + k`. -/
theorem card_interSupportOn_pos {α : Type} [DecidableEq α]
    (V : Finset α) {k m : ℕ} (hkm : k ≤ m) (h2m : 2 * m ≤ V.card + k) : 0 < (interSupportOn V k m).card := by
  have hmn : m ≤ V.card := by omega
  rw [(card_interSupportOn V hkm hmn).2]; exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hmn) (Nat.choose_pos hkm))
    (Nat.choose_pos (by omega))
/-- Pointwise probability mass `μ_{k, V, m}(A, B)` of the uniform distribution on `interSupportOn V k m` (`0`
outside `interSupportOn V k m`). -/
noncomputable def muOn {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) (p : SetPair α) : ℝ :=
  if p ∈ interSupportOn V k m then ((interSupportOn V k m).card : ℝ)⁻¹ else 0
/-- Rectangle measure `μ_{k, V, m}(R)` of `R : SetRect α` under `muOn V k m`. -/
noncomputable def muRectOn {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) (R : SetRect α) : ℝ :=
  (((interSupportOn V k m).filter fun p => R.mem p.1 p.2 = true).card : ℝ) / ((interSupportOn V k m).card : ℝ)
/-- `muRectOn V k m R` equals the sum of `muOn V k m p` over accepted pairs in `interSupportOn V k m`. -/
theorem muRectOn_eq_sum_muOn {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) (R : SetRect α) :
    muRectOn V k m R = ∑ p ∈ interSupportOn V k m, if R.mem p.1 p.2 = true then muOn V k m p else 0 := by
  dsimp only [muRectOn, muOn]; rw [← Finset.sum_filter]
  have hcongr : ∑ p ∈ (interSupportOn V k m).filter (fun p => R.mem p.1 p.2 = true),
      (if p ∈ interSupportOn V k m then ((interSupportOn V k m).card : ℝ)⁻¹ else 0) =
      ∑ _p ∈ (interSupportOn V k m).filter (fun p => R.mem p.1 p.2 = true),
        ((interSupportOn V k m).card : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [(Finset.mem_filter.mp hp).1]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
/-- Nonnegativity of `muRectOn V k m R`. -/
theorem muRectOn_nonneg {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) (R : SetRect α) :
    0 ≤ muRectOn V k m R := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Upper bound `muRectOn V k m R ≤ 1`. -/
theorem muRectOn_le_one {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) (R : SetRect α) :
    muRectOn V k m R ≤ 1 := by
  dsimp only [muRectOn]
  by_cases h0 : (interSupportOn V k m).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
/-- Total mass `∑ p ∈ interSupportOn V k m, muOn V k m p = 1` whenever `k ≤ m` and `2 * m ≤ V.card + k`. -/
theorem sum_muOn_eq_one {α : Type} [DecidableEq α]
    (V : Finset α) {k m : ℕ} (hkm : k ≤ m) (h2m : 2 * m ≤ V.card + k) :
    ∑ p ∈ interSupportOn V k m, muOn V k m p = 1 := by
  have hpos := card_interSupportOn_pos V hkm h2m; have hcongr : ∑ p ∈ interSupportOn V k m, muOn V k m p =
      ∑ _p ∈ interSupportOn V k m, ((interSupportOn V k m).card : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun p hp => by simp [muOn, hp]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))]
/-- Standard `Fin n` specialization `μ_{k, n, m}(R)` on `V = Finset.univ : Finset (Fin n)`. -/
noncomputable def muRect (k n m : ℕ) (R : SetRect (Fin n)) : ℝ := muRectOn (Finset.univ : Finset (Fin n)) k m R
/-- `InputDist` packaging of `μ_{k, n, m}` on `Assignment n × Assignment n`, bridging directly to
`RandomizedQueryAndCommCore.InputDist`. -/
noncomputable def muInputDist {k n m : ℕ} (hkm : k ≤ m) (h2m : 2 * m ≤ n + k) :
    InputDist (Assignment n × Assignment n) where
  prob q := muOn (Finset.univ : Finset (Fin n)) k m (assignToFinset q.1, assignToFinset q.2)
  nonneg q := by
    dsimp only [muOn]
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_refl 0
  sum_one := by
    have hV : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hsum1 := sum_muOn_eq_one (Finset.univ : Finset (Fin n)) hkm (by rw [hV]; exact h2m); rw [← hsum1]
    have hsub : ∑ q : Assignment n × Assignment n,
        muOn (Finset.univ : Finset (Fin n)) k m (assignToFinset q.1, assignToFinset q.2) =
        ∑ p : SetPair (Fin n), muOn (Finset.univ : Finset (Fin n)) k m p := by
      refine Fintype.sum_equiv
        { toFun := fun q => (assignToFinset q.1, assignToFinset q.2)
          invFun := fun p => (finsetToAssign p.1, finsetToAssign p.2)
          left_inv := fun q => Prod.ext (finsetToAssign_assignToFinset q.1)
            (finsetToAssign_assignToFinset q.2)
          right_inv := fun p => Prod.ext (assignToFinset_finsetToAssign p.1)
            (assignToFinset_finsetToAssign p.2) }
        _ _ fun _ => rfl
    rw [hsub]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp [muOn, hp]

/-! ## Section 2: Coordinate-Removal Bijections & All Four `Lemma 4` Identities -/

/-- Master coordinate-removal bijection: for `I ⊆ V` with `I.card = r ≤ M`, inserting `I` into both sets bijects
`interSupportOn (V \ I) j (M - r)` onto the `I`-containing pairs of `interSupportOn V (r + j) M`, mapping
`(R.projectOut I).mem` onto `(R.restrictTo I).mem`. -/
theorem card_interSupportOn_restrict_eq_project {α : Type} [DecidableEq α]
    {V I : Finset α} {r j M : ℕ} (hIV : I ⊆ V) (hIr : I.card = r) (hrM : r ≤ M) (R : SetRect α) :
    ((interSupportOn V (r + j) M).filter fun p => (R.restrictTo I).mem p.1 p.2 = true).card =
    ((interSupportOn (V \ I) j (M - r)).filter fun p' => (R.projectOut I).mem p'.1 p'.2 = true).card := by
  symm
  refine Finset.card_bij (fun p' _ => (p'.1 ∪ I, p'.2 ∪ I)) ?_ ?_ ?_
  · rintro ⟨A', B'⟩ hp'
    obtain ⟨hsupp, hmem⟩ := Finset.mem_filter.mp hp'; obtain ⟨hABp, hcardj⟩ := Finset.mem_filter.mp hsupp
    obtain ⟨hA'p, hB'p⟩ := Finset.mem_product.mp hABp; obtain ⟨hA'VI, hA'c⟩ := Finset.mem_powersetCard.mp hA'p
    obtain ⟨hB'VI, hB'c⟩ := Finset.mem_powersetCard.mp hB'p
    have hdA : Disjoint A' I := Finset.disjoint_left.mpr fun x hxA hxI => (Finset.mem_sdiff.mp (hA'VI hxA)).2 hxI
    have hdB : Disjoint B' I := Finset.disjoint_left.mpr fun x hxB hxI => (Finset.mem_sdiff.mp (hB'VI hxB)).2 hxI
    have hinter : (A' ∪ I) ∩ (B' ∪ I) = (A' ∩ B') ∪ I := by
      ext x; simp [Finset.mem_inter, Finset.mem_union]; tauto
    have hdAB_I : Disjoint (A' ∩ B') I := Finset.disjoint_of_subset_left Finset.inter_subset_left hdA
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hA'VI.trans Finset.sdiff_subset) hIV, ?_⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hB'VI.trans Finset.sdiff_subset) hIV, ?_⟩⟩,
      ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdA, hA'c, hIr]; omega
    · rw [Finset.card_union_of_disjoint hdB, hB'c, hIr]; omega
    · rw [hinter, Finset.card_union_of_disjoint hdAB_I, hcardj, hIr]; omega
    · dsimp only [SetRect.restrictTo, SetRect.mem]
      dsimp only [SetRect.projectOut, SetRect.mem] at hmem
      have h1 : decide (I ⊆ A' ∪ I) = true := decide_eq_true Finset.subset_union_right
      have h2 : decide (I ⊆ B' ∪ I) = true := decide_eq_true Finset.subset_union_right
      rw [h1, h2, Bool.true_and, Bool.true_and]; exact hmem
  · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hEq
    have hdA₁ : Disjoint A₁ I := Finset.disjoint_left.mpr fun x hx hxI =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1 hx)).2 hxI
    have hdB₁ : Disjoint B₁ I := Finset.disjoint_left.mpr fun x hx hxI =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2).1 hx)).2 hxI
    have hdA₂ : Disjoint A₂ I := Finset.disjoint_left.mpr fun x hx hxI =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).1).1 hx)).2 hxI
    have hdB₂ : Disjoint B₂ I := Finset.disjoint_left.mpr fun x hx hxI =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2).1 hx)).2 hxI
    have h1 : A₁ ∪ I = A₂ ∪ I := congrArg Prod.fst hEq; have h2 : B₁ ∪ I = B₂ ∪ I := congrArg Prod.snd hEq
    have hA : A₁ = A₂ := by
      calc A₁ = (A₁ ∪ I) \ I := (Finset.union_sdiff_cancel_right hdA₁).symm
        _ = (A₂ ∪ I) \ I := by rw [h1]
        _ = A₂ := Finset.union_sdiff_cancel_right hdA₂
    have hB : B₁ = B₂ := by
      calc B₁ = (B₁ ∪ I) \ I := (Finset.union_sdiff_cancel_right hdB₁).symm
        _ = (B₂ ∪ I) \ I := by rw [h2]
        _ = B₂ := Finset.union_sdiff_cancel_right hdB₂
    exact Prod.ext hA hB
  · rintro ⟨A, B⟩ hp
    obtain ⟨hsupp, hmem⟩ := Finset.mem_filter.mp hp; obtain ⟨hABp, hcardrj⟩ := Finset.mem_filter.mp hsupp
    obtain ⟨hAp, hBp⟩ := Finset.mem_product.mp hABp; obtain ⟨hAV, hAc⟩ := Finset.mem_powersetCard.mp hAp
    obtain ⟨hBV, hBc⟩ := Finset.mem_powersetCard.mp hBp; dsimp only [SetRect.restrictTo, SetRect.mem] at hmem
    obtain ⟨hAm, hBm⟩ := Bool.and_eq_true_iff.mp hmem; obtain ⟨hIAb, hPA⟩ := Bool.and_eq_true_iff.mp hAm
    obtain ⟨hIBb, hPB⟩ := Bool.and_eq_true_iff.mp hBm; have hIA : I ⊆ A := of_decide_eq_true hIAb
    have hIB : I ⊆ B := of_decide_eq_true hIBb
    have hAB_inter : (A \ I) ∩ (B \ I) = (A ∩ B) \ I := by
      ext x; simp [Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hIAB : I ⊆ A ∩ B := Finset.subset_inter hIA hIB
    refine ⟨(A \ I, B \ I), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hAV (Finset.Subset.refl I), ?_⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hBV (Finset.Subset.refl I), ?_⟩⟩,
      ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hIA, hAc, hIr]
    · rw [Finset.card_sdiff_of_subset hIB, hBc, hIr]
    · rw [hAB_inter, Finset.card_sdiff_of_subset hIAB, hcardrj, hIr]; omega
    · dsimp only [SetRect.projectOut, SetRect.mem]
      rw [Finset.sdiff_union_of_subset hIA, Finset.sdiff_union_of_subset hIB, hPA, hPB]; rfl
    · exact Prod.ext (Finset.sdiff_union_of_subset hIA) (Finset.sdiff_union_of_subset hIB)
/-- Unified `Lemma 4` measure-shift identity: for `I ⊆ V` with `I.card = r`, `r + j ≤ M`, and `2 * M ≤ V.card + r +
j`, `C(|V|, r + j) · μ_{r + j, V, M}(R_I) = C(|V| - r, j) · μ_{j, V \ I, M - r}(R'_I)`. -/
theorem lemma4_unified_muRectOn_shift {α : Type} [DecidableEq α]
    {V I : Finset α} {r j M : ℕ} (hIV : I ⊆ V) (hIr : I.card = r)
    (hrjM : r + j ≤ M) (h2M : 2 * M ≤ V.card + r + j) (R : SetRect α) :
    (Nat.choose V.card (r + j) : ℝ) * muRectOn V (r + j) M (R.restrictTo I) =
      (Nat.choose (V.card - r) j : ℝ) * muRectOn (V \ I) j (M - r) (R.projectOut I) := by
  have hMV : M ≤ V.card := (by omega); have hrM : r ≤ M := (by omega)
  have hVI : (V \ I).card = V.card - r := by rw [Finset.card_sdiff_of_subset hIV, hIr]
  have hjMr : j ≤ M - r := by omega
  have hMrVI : M - r ≤ (V \ I).card := by rw [hVI]; omega
  let rem := Nat.choose (V.card - (r + j)) (M - (r + j)) * Nat.choose (V.card - M) (M - (r + j))
  have hcard1 : (interSupportOn V (r + j) M).card = Nat.choose V.card (r + j) * rem :=
    (card_interSupportOn V hrjM hMV).1
  have hcard2 : (interSupportOn (V \ I) j (M - r)).card = Nat.choose (V.card - r) j * rem := by
    have hc := (card_interSupportOn (V \ I) hjMr hMrVI).1; rw [hVI] at hc
    have e1 : V.card - r - j = V.card - (r + j) := (by omega); have e2 : M - r - j = M - (r + j) := (by omega)
    have e3 : V.card - r - (M - r) = V.card - M := (by omega); rw [e1, e2, e3] at hc; exact hc
  have hpos1 := card_interSupportOn_pos V hrjM (by omega)
  have hpos2 : 0 < (interSupportOn (V \ I) j (M - r)).card :=
    card_interSupportOn_pos (V \ I) hjMr (by rw [hVI]; omega)
  have hrem_pos : 0 < rem := by
    by_contra h0
    have hz : rem = 0 := (by omega); rw [hcard1, hz, Nat.mul_zero] at hpos1; omega
  have hremR : (rem : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrem_pos)
  have hch1R : (Nat.choose V.card (r + j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hch2R : (Nat.choose (V.card - r) j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  dsimp only [muRectOn]; rw [card_interSupportOn_restrict_eq_project hIV hIr hrM R, hcard1, hcard2]
  push_cast; field_simp [hremR, hch1R, hch2R]
/-- **`Lemma 4(1)` (`Klauck10` §3.4):** On universe `V` of size `n + k` and fixed `k`-subset `I ⊆ V`, `μ_{2k, n +
k, m + k}(R_I) = (C(n, k) / C(n + k, 2k)) · μ_{k, V \ I, m}(R'_I)`. -/
theorem lemma4_part1_two_k {α : Type} [DecidableEq α]
    {V I : Finset α} {n k m : ℕ} (hV : V.card = n + k) (hIV : I ⊆ V) (hIk : I.card = k)
    (hkm : k ≤ m) (h2m : 2 * m ≤ n + k) (R : SetRect α) :
    muRectOn V (2 * k) (m + k) (R.restrictTo I) = ((Nat.choose n k : ℝ) / (Nat.choose (n + k) (2 * k) : ℝ)) *
        muRectOn (V \ I) k m (R.projectOut I) := by
  have hshift := lemma4_unified_muRectOn_shift (r := k) (j := k) (M := m + k)
    hIV hIk (by omega) (by omega) R
  have h2k : k + k = 2 * k := (by omega); have hsub1 : n + k - k = n := (by omega)
  have hsub2 : m + k - k = m := by omega
  rw [h2k, hV, hsub1, hsub2] at hshift; have hch : (Nat.choose (n + k) (2 * k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  rw [div_mul_eq_mul_div, eq_div_iff hch, mul_comm]; exact hshift
/-- **`Lemma 4(2)` (`Klauck10` §3.4):** On universe `V` of size `n + k` and fixed `k`-subset `I ⊆ V`, `μ_{k, n + k,
m + k}(R_I) = (1 / C(n + k, k)) · μ_{0, V \ I, m}(R'_I)`. -/
theorem lemma4_part2_k_to_zero {α : Type} [DecidableEq α]
    {V I : Finset α} {n k m : ℕ} (hV : V.card = n + k) (hIV : I ⊆ V) (hIk : I.card = k)
    (h2m : 2 * m ≤ n) (R : SetRect α) : muRectOn V k (m + k) (R.restrictTo I) =
      (1 / (Nat.choose (n + k) k : ℝ)) * muRectOn (V \ I) 0 m (R.projectOut I) := by
  have hshift := lemma4_unified_muRectOn_shift (r := k) (j := 0) (M := m + k)
    hIV hIk (by omega) (by omega) R
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_sub_cancel] at hshift
  rw [hV] at hshift
  have hch : (Nat.choose (n + k) k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  rw [one_div_mul_eq_div, eq_div_iff hch, mul_comm]; exact hshift
/-- **`Lemma 4(3)` (`Klauck10` §3.4):** On universe `V` of size `n` and fixed `k`-subset `I ⊆ V`, `μ_{k, n, m}(R_I)
= (1 / C(n, k)) · μ_{0, V \ I, m - k}(R'_I)`. -/
theorem lemma4_part3_k_remove {α : Type} [DecidableEq α]
    {V I : Finset α} {n k m : ℕ} (hV : V.card = n) (hIV : I ⊆ V) (hIk : I.card = k)
    (hkm : k ≤ m) (h2m : 2 * m ≤ n + k) (R : SetRect α) : muRectOn V k m (R.restrictTo I) =
      (1 / (Nat.choose n k : ℝ)) * muRectOn (V \ I) 0 (m - k) (R.projectOut I) := by
  have hshift := lemma4_unified_muRectOn_shift (r := k) (j := 0) (M := m)
    hIV hIk (by omega) (by omega) R
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hshift; rw [hV] at hshift
  have hch : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  rw [one_div_mul_eq_div, eq_div_iff hch, mul_comm]; exact hshift
/-- **`Lemma 4(4)` (`Klauck10` §3.4):** On universe `V` of size `n` and fixed `k`-subset `I ⊆ V`, `μ_{k + 1, n,
m}(R_I) = ((n - k) / C(n, k + 1)) · μ_{1, V \ I, m - k}(R'_I)`. -/
theorem lemma4_part4_succ_k_remove {α : Type} [DecidableEq α]
    {V I : Finset α} {n k m : ℕ} (hV : V.card = n) (hIV : I ⊆ V) (hIk : I.card = k)
    (hk1m : k + 1 ≤ m) (h2m : 2 * m ≤ n + k + 1) (R : SetRect α) :
    muRectOn V (k + 1) m (R.restrictTo I) = (((n - k : ℕ) : ℝ) / (Nat.choose n (k + 1) : ℝ)) *
        muRectOn (V \ I) 1 (m - k) (R.projectOut I) := by
  have hshift := lemma4_unified_muRectOn_shift (r := k) (j := 1) (M := m)
    hIV hIk hk1m (by omega) R
  rw [hV, Nat.choose_one_right] at hshift
  have hch : (Nat.choose n (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  rw [div_mul_eq_mul_div, eq_div_iff hch, mul_comm]; exact hshift
/-- Pointwise double-counting of `I ∈ V.powersetCard k` over `interSupportOn V r m` (`k ≤ r`): every `(A, B)` with
`(A ∩ B).card = r` belongs to exactly `C(r, k)` restricted rectangles `R_I`, giving `∑_{I ∈ C(V, k)} μ_{r, V,
m}(R_I) = C(r, k) · μ_{r, V, m}(R)`. -/
theorem sum_muRectOn_restrict_eq_choose_mul {α : Type} [DecidableEq α] (V : Finset α) (k r m : ℕ) (R : SetRect α) :
    ∑ I ∈ V.powersetCard k, muRectOn V r m (R.restrictTo I) = (Nat.choose r k : ℝ) * muRectOn V r m R := by
  dsimp only [muRectOn]; rw [← Finset.sum_div, ← mul_div_assoc]; congr 1; have hsum : ∑ I ∈ V.powersetCard k,
      (((interSupportOn V r m).filter fun p => (R.restrictTo I).mem p.1 p.2 = true).card : ℝ) =
      ((∑ I ∈ V.powersetCard k, ((interSupportOn V r m).filter fun p =>
          (R.restrictTo I).mem p.1 p.2 = true).card : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hsum, ← Nat.cast_mul]; congr 1
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨A, B⟩ hp => ?_
  obtain ⟨hABp, hABc⟩ := Finset.mem_filter.mp hp
  have hAV : A ⊆ V := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hABp).1).1
  by_cases hR : R.mem A B = true
  · simp only [hR, ↓reduceIte, Nat.mul_one]
    have hcongr : ∑ x ∈ V.powersetCard k, (if (R.restrictTo x).mem A B = true then (1 : ℕ) else 0) =
        ∑ x ∈ V.powersetCard k, (if x ⊆ A ∩ B then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      obtain ⟨hPA, hPB⟩ := Bool.and_eq_true_iff.mp hR
      simp only [SetRect.restrictTo, SetRect.mem, hPA, hPB, Bool.and_true]
      by_cases hsub : I ⊆ A ∩ B
      · have h1 : decide (I ⊆ A) = true := decide_eq_true (hsub.trans Finset.inter_subset_left)
        have h2 : decide (I ⊆ B) = true := decide_eq_true (hsub.trans Finset.inter_subset_right)
        simp [hsub, h1, h2]
      · have hnot : ¬ (I ⊆ A ∧ I ⊆ B) := fun ⟨h1, h2⟩ => hsub (Finset.subset_inter h1 h2)
        have hfb : (decide (I ⊆ A) && decide (I ⊆ B)) = false := by
          by_contra htr
          rw [Bool.not_eq_false] at htr; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp htr
          exact hnot ⟨of_decide_eq_true ha, of_decide_eq_true hb⟩
        simp [hsub, hfb]
    rw [hcongr, ← Finset.card_filter]
    have hfeq : (V.powersetCard k).filter (fun I => I ⊆ A ∩ B) = (A ∩ B).powersetCard k := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
        fun ⟨hsub, hc⟩ => ⟨⟨hsub.trans (Finset.inter_subset_left.trans hAV), hc⟩, hsub⟩⟩
    rw [hfeq, Finset.card_powersetCard, hABc]
  · simp only [hR, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
    refine Finset.sum_eq_zero fun I _ => ?_
    have hnot : (R.restrictTo I).mem A B ≠ true := by
      dsimp only [SetRect.restrictTo, SetRect.mem]; intro htr; obtain ⟨⟨_, hPA⟩, ⟨_, hPB⟩⟩ :=
        (Bool.and_eq_true_iff.mp htr).imp Bool.and_eq_true_iff.mp Bool.and_eq_true_iff.mp
      exact hR (by dsimp only [SetRect.mem]; rw [hPA, hPB]; rfl)
    simp [hnot]
/-- Partition sum at `r = k`: `∑_{I ∈ C(V, k)} μ_{k, V, m}(R_I) = μ_{k, V, m}(R)` (clarifying the printed `μ_{0, n,
m}(R_I)` typographical slip in Eq. (23) of `Klauck10` §3.5). -/
theorem sum_muRectOn_restrict_self {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) (R : SetRect α) :
    ∑ I ∈ V.powersetCard k, muRectOn V k m (R.restrictTo I) = muRectOn V k m R := by
  rw [sum_muRectOn_restrict_eq_choose_mul, Nat.choose_self, Nat.cast_one, one_mul]
/-- Double-counting identity at `r = k + 1` (`Eq. (16)` of `Klauck10` §3.5): `∑_{I ∈ C(V, k)} μ_{k + 1, V, m}(R_I)
= (k + 1) · μ_{k + 1, V, m}(R)`. -/
theorem sum_muRectOn_restrict_succ {α : Type} [DecidableEq α] (V : Finset α) (k m : ℕ) (R : SetRect α) :
    ∑ I ∈ V.powersetCard k, muRectOn V (k + 1) m (R.restrictTo I) = ((k + 1 : ℕ) : ℝ) * muRectOn V (k + 1) m R := by
  rw [sum_muRectOn_restrict_eq_choose_mul, Nat.choose_succ_self_right]
/-- Disjoint support verification (`r = 0`, `k ≥ 1`): `μ_{0, V, m}(R_I) = 0` for every nonempty `I`, confirming
that Eq. (23) in `Klauck10` §3.5 sums `μ_{k, n, m}(R_I)` (`= μ_{k, n, m}(R)`), not `μ_{0, n, m}(R_I)`. -/
theorem muRectOn_zero_restrict_eq_zero {α : Type} [DecidableEq α]
    (V : Finset α) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {I : Finset α} (hIk : I.card = k) (R : SetRect α) :
    muRectOn V 0 m (R.restrictTo I) = 0 := by
  dsimp only [muRectOn]
  suffices h0 : ((interSupportOn V 0 m).filter fun p => (R.restrictTo I).mem p.1 p.2 = true).card = 0 by
    simp [h0]
  refine Finset.card_eq_zero.mpr ?_
  ext ⟨A, B⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hsupp hmem; have hAB0 : (A ∩ B).card = 0 := (Finset.mem_filter.mp hsupp).2
  dsimp only [SetRect.restrictTo, SetRect.mem] at hmem; obtain ⟨hAm, hBm⟩ := Bool.and_eq_true_iff.mp hmem
  have hIA : I ⊆ A := of_decide_eq_true (Bool.and_eq_true_iff.mp hAm).1
  have hIB : I ⊆ B := of_decide_eq_true (Bool.and_eq_true_iff.mp hBm).1
  have hle := Finset.card_le_card (Finset.subset_inter hIA hIB); omega

/-! ## Section 3: First-Principles Sharpened Razborov '92 (`c_0 = 2904 / 4225 > 2 / 3`) -/

/-- Negative-control witness explaining why `KLMY21`'s `c_0 = 1 / 128` cannot drive Klauck's dual feasibility: `4 ·
(1 / 128) = 1 / 32 < 1`, so `C(2k, k) · (1 / 128)^k ≤ (1 / 32)^k < 1` for every `k ≥ 1`. -/
theorem klmy21_c0_one_over_128_insufficient (k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose (2 * k) k : ℝ) * (1 / 128 : ℝ) ^ k ≤ (1 / 32 : ℝ) ^ k ∧ (1 / 32 : ℝ) ^ k < 1 := by
  have hch : (Nat.choose (2 * k) k : ℝ) ≤ (4 : ℝ) ^ k := by
    have hnat : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := by
      have hcard := Finset.card_le_univ
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard k)
      simpa [Finset.card_powersetCard] using hcard
    have h4 : (2 ^ (2 * k) : ℕ) = 4 ^ k := by rw [Nat.pow_mul]
    exact_mod_cast (h4 ▸ hnat)
  constructor
  · calc (Nat.choose (2 * k) k : ℝ) * (1 / 128 : ℝ) ^ k
        ≤ (4 : ℝ) ^ k * (1 / 128 : ℝ) ^ k := mul_le_mul_of_nonneg_right hch (by positivity)
      _ = ((4 : ℝ) * (1 / 128 : ℝ)) ^ k := (mul_pow _ _ _).symm
      _ = (1 / 32 : ℝ) ^ k := by norm_num
  · exact pow_lt_one₀ (by positivity) (by norm_num) (by omega)
/-- Exact polynomial factorization underlying the hypergeometric step ratio on `W` (`|W| = 2m`, `|M| = t`): `(t -
j)(m - t + j + 1) - (j + 1)(m - j) = (m - t)(t - 2j - 1)`. -/
theorem hypergeom_diff_factorization (m t j : ℤ) :
    (t - j) * (m - t + j + 1) - (j + 1) * (m - j) = (m - t) * (t - 2 * j - 1) := by
  ring
private theorem choose_two_m_eq_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.choose (2 * m) m = 2 * Nat.choose (2 * m - 1) m := by
  have h1 : (2 * m - 1).succ = 2 * m := (by omega); have h2 : (m - 1).succ = m := (by omega)
  have hsym : Nat.choose (2 * m - 1) (m - 1) = Nat.choose (2 * m - 1) m := by
    have hch := Nat.choose_symm (show m - 1 ≤ 2 * m - 1 by omega)
    have hsub : 2 * m - 1 - (m - 1) = m := (by omega); rw [hsub] at hch; exact hch.symm
  have hchoose := Nat.choose_succ_succ (2 * m - 1) (m - 1); rw [h1, h2, hsym] at hchoose; omega
private theorem card_inter_eq_choose_general {α : Type} [DecidableEq α]
    (W M : Finset α) (hMW : M ⊆ W) (m j : ℕ) (hjm : j ≤ m) :
    ((W.powersetCard m).filter fun A => (A ∩ M).card = j).card =
      Nat.choose M.card j * Nat.choose (W \ M).card (m - j) := by
  let L := (M.powersetCard j) ×ˢ ((W \ M).powersetCard (m - j))
  have hcard : L.card = Nat.choose M.card j * Nat.choose (W \ M).card (m - j) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  rw [← hcard]
  refine Finset.card_bij (fun A _ => (A ∩ M, A \ M)) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAp, hjEq⟩ := Finset.mem_filter.mp hA; obtain ⟨hAW, hAm⟩ := Finset.mem_powersetCard.mp hAp
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hjEq⟩,
      Finset.mem_powersetCard.mpr ⟨fun x hx => by
        obtain ⟨hxA, hxM⟩ := Finset.mem_sdiff.mp hx; exact Finset.mem_sdiff.mpr ⟨hAW hxA, hxM⟩, ?_⟩⟩
    have hsplit := Finset.card_sdiff_add_card_inter A M; dsimp only; omega
  · intro A₁ _ A₂ _ hEq
    have h1 : A₁ ∩ M = A₂ ∩ M := congrArg Prod.fst hEq; have h2 : A₁ \ M = A₂ \ M := congrArg Prod.snd hEq
    calc A₁ = (A₁ \ M) ∪ (A₁ ∩ M) := (Finset.sdiff_union_inter A₁ M).symm
      _ = (A₂ \ M) ∪ (A₂ ∩ M) := by rw [h1, h2]
      _ = A₂ := Finset.sdiff_union_inter A₂ M
  · rintro ⟨S, T⟩ hST
    obtain ⟨hSp, hTp⟩ := Finset.mem_product.mp hST; obtain ⟨hSM, hSc⟩ := Finset.mem_powersetCard.mp hSp
    obtain ⟨hTWM, hTc⟩ := Finset.mem_powersetCard.mp hTp
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
      (Finset.mem_sdiff.mp (hTWM hxT)).2 (hSM hxS)
    have hST_M : (S ∪ T) ∩ M = S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxM⟩ => h.elim id fun hxT => absurd hxM (Finset.mem_sdiff.mp (hTWM hxT)).2,
        fun hxS => ⟨Or.inl hxS, hSM hxS⟩⟩
    have hST_sdiff : (S ∪ T) \ M = T := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hxM⟩ => h.elim (fun hxS => absurd (hSM hxS) hxM) id,
        fun hxT => ⟨Or.inr hxT, (Finset.mem_sdiff.mp (hTWM hxT)).2⟩⟩
    refine ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (hSM.trans hMW) (hTWM.trans Finset.sdiff_subset), ?_⟩, ?_⟩, Prod.ext hST_M hST_sdiff⟩
    · rw [Finset.card_union_of_disjoint hdisj, hSc, hTc]; omega
    · rw [hST_M, hSc]
-- Exact `50 / 51` hypergeometric step inequality for `m ≥ 5000`, `t = m / 50`, and `j < (49 * t) / 100`.
private theorem raz_hypergeom_step_50_51 {m j : ℕ} (hm : 5000 ≤ m) (hj : j < (49 * (m / 50)) / 100) :
    51 * (Nat.choose (m / 50) j * Nat.choose (2 * m - m / 50) (m - j)) ≤
      50 * (Nat.choose (m / 50) (j + 1) * Nat.choose (2 * m - m / 50) (m - (j + 1))) := by
  let t := m / 50
  have ht_ge : 100 ≤ t := by dsimp only [t]; omega
  have h50t : 50 * t ≤ m := Nat.mul_div_le m 50
  have hj100 : 100 * (j + 1) ≤ 49 * t := by
    have : j + 1 ≤ (49 * t) / 100 := by dsimp only [t]; omega
    omega
  have h1 : (j + 1) * Nat.choose t (j + 1) = (t - j) * Nat.choose t j := by
    have h := Nat.choose_succ_right_eq t j; linarith
  have h2 : (m - j) * Nat.choose (2 * m - t) (m - j) = (m - t + j + 1) * Nat.choose (2 * m - t) (m - (j + 1)) := by
    have heq : m - j = (m - (j + 1)) + 1 := by omega
    have hsub : 2 * m - t - (m - (j + 1)) = m - t + j + 1 := by omega
    have h := Nat.choose_succ_right_eq (2 * m - t) (m - (j + 1)); rw [← heq, hsub] at h; linarith
  have hc1 : 51 * (j + 1) ≤ 50 * (t - j) := (by omega); have hc2 : m - t + j + 1 ≤ m - j := (by omega)
  have hcoef : 51 * ((j + 1) * (m - t + j + 1)) ≤ 50 * ((t - j) * (m - j)) := by
    calc 51 * ((j + 1) * (m - t + j + 1))
        = (51 * (j + 1)) * (m - t + j + 1) := by ring
      _ ≤ (50 * (t - j)) * (m - j) := Nat.mul_le_mul hc1 hc2
      _ = 50 * ((t - j) * (m - j)) := by ring
  have hpos : 0 < (t - j) * (m - j) := by
    exact Nat.mul_pos (by omega) (by omega)
  have hprod : ((t - j) * (m - j)) * (51 * (Nat.choose t j * Nat.choose (2 * m - t) (m - j))) ≤
      ((t - j) * (m - j)) * (50 * (Nat.choose t (j + 1) * Nat.choose (2 * m - t) (m - (j + 1)))) := by
    have hlhs : ((t - j) * (m - j)) * (51 * (Nat.choose t j * Nat.choose (2 * m - t) (m - j))) =
        (51 * ((j + 1) * (m - t + j + 1))) * (Nat.choose t (j + 1) * Nat.choose (2 * m - t) (m - (j + 1))) := by
      calc ((t - j) * (m - j)) * (51 * (Nat.choose t j * Nat.choose (2 * m - t) (m - j)))
          = 51 * (((t - j) * Nat.choose t j) * ((m - j) * Nat.choose (2 * m - t) (m - j))) := by ring
        _ = 51 * (((j + 1) * Nat.choose t (j + 1)) *
              ((m - t + j + 1) * Nat.choose (2 * m - t) (m - (j + 1)))) := by rw [← h1, h2]
        _ = (51 * ((j + 1) * (m - t + j + 1))) *
              (Nat.choose t (j + 1) * Nat.choose (2 * m - t) (m - (j + 1))) := by ring
    have hrhs : ((t - j) * (m - j)) * (50 * (Nat.choose t (j + 1) * Nat.choose (2 * m - t) (m - (j + 1)))) =
        (50 * ((t - j) * (m - j))) * (Nat.choose t (j + 1) * Nat.choose (2 * m - t) (m - (j + 1))) := by ring
    rw [hlhs, hrhs]; exact Nat.mul_le_mul_right _ hcoef
  exact Nat.le_of_mul_le_mul_left hprod hpos
private theorem raz_hypergeom_shift_50_51 {m : ℕ} (hm : 5000 ≤ m) (j : ℕ) : ∀ s : ℕ, j + s ≤ (49 * (m / 50)) / 100 →
      51 ^ s * (Nat.choose (m / 50) j * Nat.choose (2 * m - m / 50) (m - j)) ≤
        50 ^ s * (Nat.choose (m / 50) (j + s) * Nat.choose (2 * m - m / 50) (m - (j + s)))
  | 0, _ => by simp
  | s + 1, hs => by
    have ih := raz_hypergeom_shift_50_51 hm j s (by omega)
    have hstep := raz_hypergeom_step_50_51 hm (j := j + s) (by omega)
    calc 51 ^ (s + 1) * (Nat.choose (m / 50) j * Nat.choose (2 * m - m / 50) (m - j))
        = 51 * (51 ^ s * (Nat.choose (m / 50) j *
            Nat.choose (2 * m - m / 50) (m - j))) := by rw [Nat.pow_succ]; ring
      _ ≤ 51 * (50 ^ s * (Nat.choose (m / 50) (j + s) *
            Nat.choose (2 * m - m / 50) (m - (j + s)))) := Nat.mul_le_mul_left 51 ih
      _ = 50 ^ s * (51 * (Nat.choose (m / 50) (j + s) * Nat.choose (2 * m - m / 50) (m - (j + s)))) := by ring
      _ ≤ 50 ^ s * (50 * (Nat.choose (m / 50) (j + s + 1) *
            Nat.choose (2 * m - m / 50) (m - (j + s + 1)))) := Nat.mul_le_mul_left _ hstep
      _ = 50 ^ (s + 1) * (Nat.choose (m / 50) (j + (s + 1)) *
            Nat.choose (2 * m - m / 50) (m - (j + (s + 1)))) := by
          rw [Nat.pow_succ, ← Nat.add_assoc]; ring
-- Complement symmetry inside `W.powersetCard m` (`|W| = 2m`, `M ⊆ W`, `2 * j₁ < |M|`).
private theorem card_inter_le_half_choose {α : Type} [DecidableEq α]
    {W M : Finset α} {m j₁ : ℕ} (hm : 1 ≤ m) (hMW : M ⊆ W) (hW : W.card = 2 * m) (hj₁ : 2 * j₁ < M.card) :
    ((W.powersetCard m).filter fun A => (A ∩ M).card ≤ j₁).card ≤ Nat.choose (2 * m - 1) m := by
  let S := (W.powersetCard m).filter fun A => (A ∩ M).card ≤ j₁
  let S' := (W.powersetCard m).filter fun A => j₁ < (A ∩ M).card
  have hdisj : Disjoint S S' := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hsub : S ∪ S' ⊆ W.powersetCard m := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le : S.card + S'.card ≤ 2 * Nat.choose (2 * m - 1) m := by
    rw [← Finset.card_union_of_disjoint hdisj, ← choose_two_m_eq_two_mul hm]
    calc (S ∪ S').card ≤ (W.powersetCard m).card := Finset.card_le_card hsub
      _ = Nat.choose (2 * m) m := by rw [Finset.card_powersetCard, hW]
  have hinj : S.card ≤ S'.card := by
    refine Finset.card_le_card_of_injOn (fun A => W \ A) ?_ ?_
    · intro A hA
      obtain ⟨hAp, hle⟩ := Finset.mem_filter.mp hA; obtain ⟨hAW, hAm⟩ := Finset.mem_powersetCard.mp hAp
      have hWA_M : ((W \ A) ∩ M) = M \ (A ∩ M) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨_, hxA⟩, hxM⟩ => ⟨hxM, fun ⟨hxA', _⟩ => hxA hxA'⟩,
          fun ⟨hxM, hnot⟩ => ⟨⟨hMW hxM, fun hxA => hnot ⟨hxA, hxM⟩⟩, hxM⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hAW, hW, hAm]; omega
      · rw [hWA_M, Finset.card_sdiff_of_subset Finset.inter_subset_right]
        omega
    · intro A₁ hA₁ A₂ hA₂ hEq
      have hAW₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₁).1).1
      have hAW₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₂).1).1
      calc A₁ = W \ (W \ A₁) := (Finset.sdiff_sdiff_eq_self hAW₁).symm
        _ = W \ (W \ A₂) := by dsimp only at hEq; rw [hEq]
        _ = A₂ := Finset.sdiff_sdiff_eq_self hAW₂
  dsimp only [S] at hsum_le hinj; omega
-- Combined hypergeometric tail bound on `W` (`|W| = 2m`, `|M| = m / 50`, `m ≥ 5000`).
private theorem raz_small_inter_tail_bound {α : Type} [DecidableEq α]
    {m : ℕ} (hm : 5000 ≤ m) {W M : Finset α} (hMW : M ⊆ W) (hW : W.card = 2 * m) (hM : M.card = m / 50) :
    51 ^ (m / 5000) * ((W.powersetCard m).filter fun A => 25 * (A ∩ M).card < 12 * (m / 50)).card ≤
      50 ^ (m / 5000) * Nat.choose (2 * m - 1) m := by
  let t := m / 50; let d := m / 5000
  have ht100 : 100 ≤ t := by dsimp only [t]; omega
  let j₀ := (12 * t - 1) / 25; let j₁ := (49 * t) / 100
  have hd_le : j₀ + d ≤ j₁ := by
    have hdt : d = t / 100 := by dsimp only [d, t]; omega
    omega
  have h2j₁ : 2 * j₁ < M.card := by rw [hM]; dsimp only [j₁, t]; omega
  have hWM : (W \ M).card = 2 * m - t := by
    rw [Finset.card_sdiff_of_subset hMW, hW, hM]
  let bucket : ℕ → Finset (Finset α) := fun j => (W.powersetCard m).filter fun A => (A ∩ M).card = j
  have hsmall_eq : ((W.powersetCard m).filter fun A => 25 * (A ∩ M).card < 12 * t).card =
      ∑ j ∈ Finset.range (j₀ + 1), (bucket j).card := by
    have hdisj : (Finset.range (j₀ + 1) : Set ℕ).PairwiseDisjoint bucket :=
      fun _ _ _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, bucket]
    constructor
    · rintro ⟨hA, hlt⟩
      exact ⟨(A ∩ M).card, by dsimp only [j₀]; omega, hA, rfl⟩
    · rintro ⟨j, hj, hA, heq⟩
      exact ⟨hA, by rw [heq]; dsimp only [j₀] at hj; omega⟩
  have hshift_sum : ∑ j ∈ Finset.range (j₀ + 1), (bucket (j + d)).card ≤ Nat.choose (2 * m - 1) m := by
    have hdisj : (Finset.range (j₀ + 1) : Set ℕ).PairwiseDisjoint (fun j => bucket (j + d)) :=
      fun _ _ _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (by omega)
    rw [← Finset.card_biUnion hdisj]; have hsub : (Finset.range (j₀ + 1)).biUnion (fun j => bucket (j + d)) ⊆
        (W.powersetCard m).filter (fun A => (A ∩ M).card ≤ j₁) := by
      intro A hA; obtain ⟨j, hj, hAb⟩ := Finset.mem_biUnion.mp hA
      have hjr := Finset.mem_range.mp hj; obtain ⟨hAp, hjEq⟩ := Finset.mem_filter.mp hAb
      exact Finset.mem_filter.mpr ⟨hAp, by omega⟩
    exact (Finset.card_le_card hsub).trans (card_inter_le_half_choose (by omega) hMW hW h2j₁)
  rw [hsmall_eq, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (j₀ + 1), 51 ^ d * (bucket j).card
      ≤ ∑ j ∈ Finset.range (j₀ + 1), 50 ^ d * (bucket (j + d)).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjle : j ≤ j₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); dsimp only [bucket]
        rw [card_inter_eq_choose_general W M hMW m j (by dsimp only [j₀, t] at hjle ⊢; omega),
          card_inter_eq_choose_general W M hMW m (j + d)
            (by dsimp only [j₁, t] at hd_le ⊢; omega),
          hM, hWM]
        exact raz_hypergeom_shift_50_51 hm j d (by dsimp only [j₁, t] at hd_le ⊢; omega)
    _ = 50 ^ d * ∑ j ∈ Finset.range (j₀ + 1), (bucket (j + d)).card := (Finset.mul_sum _ _ _).symm
    _ ≤ 50 ^ d * Nat.choose (2 * m - 1) m := Nat.mul_le_mul_left _ hshift_sum
private def razCntW {α : Type} (m : ℕ) (PA : Finset α → Bool) (W : Finset α) : ℕ :=
  ((W.powersetCard m).filter fun A => PA A = true).card
private def razCnt0 {α : Type} [DecidableEq α] (m : ℕ) (PA : Finset α → Bool) (W : Finset α) (i : α) : ℕ :=
  (((W.erase i).powersetCard m).filter fun A => PA A = true).card
private def razCnt1 {α : Type} [DecidableEq α] (m : ℕ) (PA : Finset α → Bool) (W : Finset α) (i : α) : ℕ :=
  ((W.powersetCard m).filter fun A => i ∈ A ∧ PA A = true).card
private theorem razCnt0_add_razCnt1 {α : Type} [DecidableEq α] (m : ℕ)
    (PA : Finset α → Bool) (W : Finset α) (i : α) : razCnt0 m PA W i + razCnt1 m PA W i = razCntW m PA W := by
  dsimp only [razCnt0, razCnt1, razCntW]; have h0eq : ((W.erase i).powersetCard m).filter (fun A => PA A = true) =
      (W.powersetCard m).filter (fun A => i ∉ A ∧ PA A = true) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
  rw [h0eq]; have hdisj : Disjoint
      ((W.powersetCard m).filter fun A => i ∉ A ∧ PA A = true)
      ((W.powersetCard m).filter fun A => i ∈ A ∧ PA A = true) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
private theorem sum_razCnt0_over_W {α : Type} [DecidableEq α] {m : ℕ}
    (PA : Finset α → Bool) (W : Finset α) (hW : W.card = 2 * m) :
    ∑ i ∈ W, razCnt0 m PA W i = m * razCntW m PA W := by
  have h0eq : ∀ i ∈ W, razCnt0 m PA W i = ((W.powersetCard m).filter fun A => PA A = true ∧ i ∉ A).card := by
    intro i _; dsimp only [razCnt0]; congr 1; ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
  rw [Finset.sum_congr rfl h0eq]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]; dsimp only [razCntW]; rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨hAW, hAm⟩ := Finset.mem_powersetCard.mp hA
  by_cases hPA : PA A = true
  · simp only [hPA, true_and, ↓reduceIte, Nat.mul_one]
    have hfilt : (∑ i ∈ W, if i ∉ A then (1 : ℕ) else 0) = (W \ A).card := by
      rw [← Finset.card_filter]; congr 1; ext i; simp [Finset.mem_sdiff]
    rw [hfilt, Finset.card_sdiff_of_subset hAW, hW, hAm]; omega
  · simp [hPA]
-- Reverse-Markov bad-element bound (`θ = 11 / 24`, `τ = 12 / 25`, slack `13 / 288`).
private theorem raz_bad_elements_lt_t {α : Type} [DecidableEq α] {m : ℕ} (hm : 5000 ≤ m)
    (PA : Finset α → Bool) (W : Finset α) (hW : W.card = 2 * m) (hnonsparse :
      288 * 50 ^ (m / 5000) * Nat.choose (2 * m - 1) m < 13 * 51 ^ (m / 5000) * razCntW m PA W) :
    (W.filter fun i => 24 * razCnt1 m PA W i < 11 * razCntW m PA W).card < m / 50 := by
  let t := m / 50; let d := m / 5000
  have ht_pos : 0 < t := by dsimp only [t]; omega
  by_contra hge
  have hle : t ≤ (W.filter fun i => 24 * razCnt1 m PA W i < 11 * razCntW m PA W).card := by
    dsimp only [t]; omega
  obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hle
  have hMW : M ⊆ W := hMsub.trans (Finset.filter_subset _ _)
  have hsum_lt : 24 * ∑ i ∈ M, razCnt1 m PA W i < 11 * t * razCntW m PA W := by
    rw [Finset.mul_sum]
    have hne : M.Nonempty := Finset.card_pos.mp (by omega)
    calc ∑ i ∈ M, 24 * razCnt1 m PA W i
        < ∑ _i ∈ M, 11 * razCntW m PA W := Finset.sum_lt_sum_of_nonempty hne fun i hi =>
            (Finset.mem_filter.mp (hMsub hi)).2
      _ = 11 * t * razCntW m PA W := by rw [Finset.sum_const, hMcard, smul_eq_mul]; ring
  have hswap : ∑ i ∈ M, razCnt1 m PA W i =
      ∑ A ∈ (W.powersetCard m).filter (fun A => PA A = true), (A ∩ M).card := by
    dsimp only [razCnt1]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hPA : PA A = true
    · simp only [hPA, and_true, ↓reduceIte]; rw [← Finset.card_filter]
      congr 1; ext i; simp [Finset.mem_inter, and_comm]
    · simp [hPA]
  let Acc := (W.powersetCard m).filter fun A => PA A = true
  let Big := Acc.filter fun A => 12 * t ≤ 25 * (A ∩ M).card
  let Small := (W.powersetCard m).filter fun A => 25 * (A ∩ M).card < 12 * t
  have hbig_le : 288 * t * Big.card ≤ 25 * (24 * ∑ i ∈ M, razCnt1 m PA W i) := by
    rw [hswap]
    calc 288 * t * Big.card = ∑ _A ∈ Big, 24 * (12 * t) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ A ∈ Big, 24 * (25 * (A ∩ M).card) :=
            Finset.sum_le_sum fun A hA => Nat.mul_le_mul_left 24 (Finset.mem_filter.mp hA).2
      _ = 25 * (24 * ∑ A ∈ Big, (A ∩ M).card) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 25 * (24 * ∑ A ∈ Acc, (A ∩ M).card) := Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left 24
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))
  have h288_big_lt : 288 * Big.card < 275 * razCntW m PA W := by
    have hmul : t * (288 * Big.card) < t * (275 * razCntW m PA W) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcov : razCntW m PA W ≤ Big.card + Small.card := by
    have hsub : Acc ⊆ Big ∪ Small := fun A hA => by
      by_cases h12 : 12 * t ≤ 25 * (A ∩ M).card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h12⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h13_lt : 13 * razCntW m PA W < 288 * Small.card := by omega
  have htail : 51 ^ d * Small.card ≤ 50 ^ d * Nat.choose (2 * m - 1) m :=
    raz_small_inter_tail_bound hm hMW hW hMcard
  have h51pos : 0 < 51 ^ d := Nat.pow_pos (by decide : 0 < 51)
  have h1 : 51 ^ d * (13 * razCntW m PA W) < 51 ^ d * (288 * Small.card) := Nat.mul_lt_mul_of_pos_left h13_lt h51pos
  have h2 : 288 * (51 ^ d * Small.card) ≤ 288 * (50 ^ d * Nat.choose (2 * m - 1) m) := Nat.mul_le_mul_left 288 htail
  dsimp only [d] at h1 h2; linarith
private def razTSet {α : Type} [DecidableEq α] (V : Finset α) (m : ℕ) : Finset (Finset α × α) :=
  ((V.powersetCard (2 * m)) ×ˢ V).filter fun p => p.2 ∈ p.1
private def razSwap {α : Type} [DecidableEq α] (V : Finset α) (p : Finset α × α) : Finset α × α :=
  (insert p.2 (V \ p.1), p.2)
private theorem razSwap_mem {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    (hm : 1 ≤ m) (hV : V.card = 4 * m - 1) {p : Finset α × α}
    (hp : p ∈ razTSet V m) : razSwap V p ∈ razTSet V m := by
  obtain ⟨hWV, hiW⟩ := Finset.mem_filter.mp hp; obtain ⟨hWp, hiV⟩ := Finset.mem_product.mp hWV
  obtain ⟨hWsub, hWc⟩ := Finset.mem_powersetCard.mp hWp
  have hnot : p.2 ∉ V \ p.1 := fun h => (Finset.mem_sdiff.mp h).2 hiW; dsimp only [razSwap]
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hiV, Finset.sdiff_subset⟩, ?_⟩,
     hiV⟩, Finset.mem_insert_self _ _⟩
  rw [Finset.card_insert_of_notMem hnot, Finset.card_sdiff_of_subset hWsub, hV, hWc]; omega
private theorem razSwap_invol {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    {p : Finset α × α} (hp : p ∈ razTSet V m) : razSwap V (razSwap V p) = p := by
  obtain ⟨hWV, hiW⟩ := Finset.mem_filter.mp hp; obtain ⟨hWp, _⟩ := Finset.mem_product.mp hWV
  have hWsub := (Finset.mem_powersetCard.mp hWp).1
  ext1
  · dsimp only [razSwap]
    ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]
    by_cases hx : x = p.2
    · subst hx; simp [hiW]
    · constructor
      · rintro (h | ⟨hxV, hnot⟩)
        · exact False.elim (hx h)
        · by_contra hxW
          exact hnot (Or.inr ⟨hxV, hxW⟩)
      · intro hxW
        exact Or.inr ⟨hWsub hxW, fun h => h.elim hx fun h2 => h2.2 hxW⟩
  · rfl
private theorem razSwap_sdiff_eq_erase {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    {p : Finset α × α} (hp : p ∈ razTSet V m) : V \ (razSwap V p).1 = p.1.erase p.2 := by
  have hWsub := (Finset.mem_powersetCard.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
  ext x; simp only [razSwap, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  constructor
  · rintro ⟨hxV, hne, hnot⟩
    refine ⟨hne, ?_⟩
    by_contra hxW
    exact hnot ⟨hxV, hxW⟩
  · rintro ⟨hne, hxW⟩
    exact ⟨hWsub hxW, hne, fun h => h.2 hxW⟩
private theorem razSwap_erase_eq_sdiff {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    {p : Finset α × α} (hp : p ∈ razTSet V m) : (razSwap V p).1.erase (razSwap V p).2 = V \ p.1 := by
  have hiW := (Finset.mem_filter.mp hp).2; dsimp only [razSwap]
  exact Finset.erase_insert fun h => (Finset.mem_sdiff.mp h).2 hiW
private def razW0 {α : Type} [DecidableEq α] (V : Finset α) (m : ℕ) (PA PB : Finset α → Bool) : ℕ :=
  ∑ p ∈ razTSet V m, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)
private def razW1 {α : Type} [DecidableEq α] (V : Finset α) (m : ℕ) (PA PB : Finset α → Bool) : ℕ :=
  ∑ p ∈ razTSet V m, razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2
private theorem raz_abad_bound {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    (hm : 5000 ≤ m) (PA PB : Finset α → Bool) :
    50 * ∑ p ∈ (razTSet V m).filter (fun p =>
        288 * 50 ^ (m / 5000) * Nat.choose (2 * m - 1) m < 13 * 51 ^ (m / 5000) * razCntW m PA p.1 ∧
        24 * razCnt1 m PA p.1 p.2 < 11 * razCntW m PA p.1),
        razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1) ≤ razW0 V m PA PB := by
  let C := Nat.choose (2 * m - 1) m; let d := m / 5000; let T := razTSet V m
  let isAbad : Finset α × α → Prop := fun p => 288 * 50 ^ d * C < 13 * 51 ^ d * razCntW m PA p.1 ∧
    24 * razCnt1 m PA p.1 p.2 < 11 * razCntW m PA p.1
  let Wset := V.powersetCard (2 * m); have hT_eq : ∀ f : Finset α × α → ℕ,
      ∑ p ∈ T, f p = ∑ W ∈ Wset, ∑ i ∈ W, f (W, i) := by
    intro f; rw [Finset.sum_sigma' Wset (fun W => W) (fun W i => f (W, i))]
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hWV, hi⟩ := Finset.mem_filter.mp hp; exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hWV).1, hi⟩
    · intro p₁ _ p₂ _ hEq; cases p₁; cases p₂; simp at hEq; exact Prod.ext hEq.1 hEq.2
    · rintro ⟨W, i⟩ hWi
      obtain ⟨hW, hi⟩ := Finset.mem_sigma.mp hWi; exact ⟨(W, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hW, (Finset.mem_powersetCard.mp hW).1 hi⟩, hi⟩, rfl⟩
    · intro _ _; rfl
  change 50 * ∑ p ∈ T.filter isAbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1) ≤ razW0 V m PA PB
  rw [Finset.sum_filter, hT_eq, razW0, hT_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun W hW => ?_
  have hWcard : W.card = 2 * m := (Finset.mem_powersetCard.mp hW).2
  have hsum_all : ∑ i ∈ W, razCnt0 m PA W i * razCntW m PB (V \ W) = m * razCntW m PA W * razCntW m PB (V \ W) := by
    rw [← Finset.sum_mul, sum_razCnt0_over_W PA W hWcard]
  rw [hsum_all]
  by_cases hns : 288 * 50 ^ d * C < 13 * 51 ^ d * razCntW m PA W
  · have hbad_lt := raz_bad_elements_lt_t hm PA W hWcard hns
    have h50t : 50 * (m / 50) ≤ m := Nat.mul_div_le m 50
    calc 50 * ∑ i ∈ W, (if isAbad (W, i) then razCnt0 m PA W i * razCntW m PB (V \ W) else 0)
        ≤ 50 * ∑ _i ∈ W.filter (fun i => 24 * razCnt1 m PA W i < 11 * razCntW m PA W),
            razCntW m PA W * razCntW m PB (V \ W) := by
          rw [← Finset.sum_filter]
          refine Nat.mul_le_mul_left 50 ?_
          have hsub : W.filter (fun i => isAbad (W, i)) ⊆
              W.filter (fun i => 24 * razCnt1 m PA W i < 11 * razCntW m PA W) := fun i hi =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2⟩
          calc ∑ i ∈ W.filter (fun i => isAbad (W, i)), razCnt0 m PA W i * razCntW m PB (V \ W)
              ≤ ∑ _i ∈ W.filter (fun i => isAbad (W, i)), razCntW m PA W * razCntW m PB (V \ W) :=
                Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _
                  (by have := razCnt0_add_razCnt1 m PA W i; omega)
            _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      _ = 50 * ((W.filter fun i => 24 * razCnt1 m PA W i < 11 * razCntW m PA W).card *
            (razCntW m PA W * razCntW m PB (V \ W))) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 50 * ((m / 50) * (razCntW m PA W * razCntW m PB (V \ W))) :=
          Nat.mul_le_mul_left 50 (Nat.mul_le_mul_right _ (Nat.le_of_lt hbad_lt))
      _ = (50 * (m / 50)) * (razCntW m PA W * razCntW m PB (V \ W)) := by ring
      _ ≤ m * (razCntW m PA W * razCntW m PB (V \ W)) := Nat.mul_le_mul_right _ h50t
      _ = m * razCntW m PA W * razCntW m PB (V \ W) := by ring
  · have hzero : ∑ i ∈ W, (if isAbad (W, i) then razCnt0 m PA W i * razCntW m PB (V \ W) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by have : ¬ isAbad (W, i) := fun h => hns h.1; simp [this]
    rw [hzero, Nat.mul_zero]; exact Nat.zero_le _
private theorem raz_tset_corruption {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    (hm : 5000 ≤ m) (hV : V.card = 4 * m - 1) (PA PB : Finset α → Bool) :
    (24 * 121) * (13 * 51 ^ (m / 5000) * razW0 V m PA PB) ≤
      (25 * 169) * (13 * 51 ^ (m / 5000) * razW1 V m PA PB) +
      (25 * 121 * 288) * (50 ^ (m / 5000) * ((razTSet V m).card * Nat.choose (2 * m - 1) m ^ 2)) := by
  let C := Nat.choose (2 * m - 1) m; let d := m / 5000; let T := razTSet V m
  have hm1 : 1 ≤ m := by omega
  have hcnt0_le : ∀ p ∈ T, razCnt0 m PA p.1 p.2 ≤ C := by
    intro p hp; obtain ⟨hWV, hi⟩ := Finset.mem_filter.mp hp
    have hW := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV).1).2
    have hle := Finset.card_filter_le ((p.1.erase p.2).powersetCard m) (fun A => PA A = true)
    rwa [Finset.card_powersetCard, Finset.card_erase_of_mem hi, hW] at hle
  have hcntB0_le : ∀ p ∈ T, razCntW m PB (V \ p.1) ≤ C := by
    intro p hp; obtain ⟨hWsub, hW⟩ := Finset.mem_powersetCard.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hle := Finset.card_filter_le ((V \ p.1).powersetCard m) (fun B => PB B = true)
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hWsub, hV, hW] at hle
    have heq : 4 * m - 1 - 2 * m = 2 * m - 1 := (by omega); rwa [heq] at hle
  let isAbad : Finset α × α → Prop := fun p => 288 * 50 ^ d * C < 13 * 51 ^ d * razCntW m PA p.1 ∧
    24 * razCnt1 m PA p.1 p.2 < 11 * razCntW m PA p.1
  let isBbad : Finset α × α → Prop := fun p => 288 * 50 ^ d * C < 13 * 51 ^ d * razCntW m PB (razSwap V p).1 ∧
    24 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2 < 11 * razCntW m PB (razSwap V p).1
  have hAbad_bound := raz_abad_bound (V := V) hm PA PB
  have hswap_w0 : razW0 V m PB PA = razW0 V m PA PB := by
    dsimp only [razW0]
    refine Finset.sum_bij (fun p _ => razSwap V p) ?_ ?_ ?_ ?_
    · intro p hp; exact razSwap_mem hm1 hV hp
    · intro p₁ hp₁ p₂ hp₂ hEq
      have := congrArg (razSwap V) hEq; rwa [razSwap_invol hp₁, razSwap_invol hp₂] at this
    · intro q hq; exact ⟨razSwap V q, razSwap_mem hm1 hV hq, razSwap_invol hq⟩
    · intro p hp
      have h1 : razCnt0 m PA (razSwap V p).1 (razSwap V p).2 = razCntW m PA (V \ p.1) := by
        dsimp only [razCnt0, razCntW]; rw [razSwap_erase_eq_sdiff hp]
      have h2 : razCntW m PB (V \ (razSwap V p).1) = razCnt0 m PB p.1 p.2 := by
        dsimp only [razCnt0, razCntW]; rw [razSwap_sdiff_eq_erase hp]
      rw [h1, h2, Nat.mul_comm]
  have hBbad_bound : 50 * ∑ p ∈ T.filter isBbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1) ≤
      razW0 V m PA PB := by
    let isAbadB : Finset α × α → Prop := fun q => 288 * 50 ^ d * C < 13 * 51 ^ d * razCntW m PB q.1 ∧
      24 * razCnt1 m PB q.1 q.2 < 11 * razCntW m PB q.1
    have hbij : ∑ p ∈ T.filter isBbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1) =
        ∑ q ∈ T.filter isAbadB, razCnt0 m PB q.1 q.2 * razCntW m PA (V \ q.1) := by
      refine Finset.sum_bij (fun p _ => razSwap V p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpT, hbad⟩ := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨razSwap_mem hm1 hV hpT, hbad⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have := congrArg (razSwap V) hEq
        rwa [razSwap_invol (Finset.mem_filter.mp hp₁).1, razSwap_invol (Finset.mem_filter.mp hp₂).1] at this
      · intro q hq
        obtain ⟨hqT, hqbad⟩ := Finset.mem_filter.mp hq
        refine ⟨razSwap V q, Finset.mem_filter.mpr ⟨razSwap_mem hm1 hV hqT, ?_⟩, razSwap_invol hqT⟩
        dsimp only [isBbad]; rwa [razSwap_invol hqT]
      · intro p hp
        have hpT := (Finset.mem_filter.mp hp).1
        have h1 : razCnt0 m PB (razSwap V p).1 (razSwap V p).2 = razCntW m PB (V \ p.1) := by
          dsimp only [razCnt0, razCntW]; rw [razSwap_erase_eq_sdiff hpT]
        have h2 : razCntW m PA (V \ (razSwap V p).1) = razCnt0 m PA p.1 p.2 := by
          dsimp only [razCnt0, razCntW]; rw [razSwap_sdiff_eq_erase hpT]
        rw [h1, h2, Nat.mul_comm]
    rw [hbij, ← hswap_w0]; exact raz_abad_bound (V := V) hm PB PA
  let K := 13 * 51 ^ d; have hpoint : ∀ p ∈ T, 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) ≤
        (if isAbad p then 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) else 0) +
        (if isBbad p then 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) else 0) +
        169 * (K * (razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2)) +
        (121 * 288) * (50 ^ d * C ^ 2) := by
    intro p hp
    by_cases hA : isAbad p
    · simp only [hA, ↓reduceIte]; omega
    · by_cases hB : isBbad p
      · simp only [hB, ↓reduceIte]; omega
      · simp only [hA, hB, ↓reduceIte, zero_add]
        by_cases hAs : K * razCntW m PA p.1 ≤ 288 * 50 ^ d * C
        · have h0le : razCnt0 m PA p.1 p.2 ≤ razCntW m PA p.1 := by
            have := razCnt0_add_razCnt1 m PA p.1 p.2; omega
          have hbound : K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) ≤ 288 * 50 ^ d * C ^ 2 := by
            calc K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))
                = (K * razCnt0 m PA p.1 p.2) * razCntW m PB (V \ p.1) := by ring
              _ ≤ (K * razCntW m PA p.1) * C := Nat.mul_le_mul (Nat.mul_le_mul_left _ h0le) (hcntB0_le p hp)
              _ ≤ (288 * 50 ^ d * C) * C := Nat.mul_le_mul_right C hAs
              _ = 288 * 50 ^ d * C ^ 2 := by ring
          have hm121 : 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) ≤
              (121 * 288) * (50 ^ d * C ^ 2) := by
            have h' := Nat.mul_le_mul_left 121 hbound
            calc 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)))
                ≤ 121 * (288 * 50 ^ d * C ^ 2) := h'
              _ = (121 * 288) * (50 ^ d * C ^ 2) := by ring
          exact Nat.le_trans hm121 (Nat.le_add_left _ _)
        · by_cases hBs : K * razCntW m PB (razSwap V p).1 ≤ 288 * 50 ^ d * C
          · have hble : razCntW m PB (V \ p.1) ≤ razCntW m PB (razSwap V p).1 := by
              have h1 : razCnt0 m PB (razSwap V p).1 (razSwap V p).2 = razCntW m PB (V \ p.1) := by
                dsimp only [razCnt0, razCntW]; rw [razSwap_erase_eq_sdiff hp]
              have := razCnt0_add_razCnt1 m PB (razSwap V p).1 (razSwap V p).2; omega
            have hbound : K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) ≤ 288 * 50 ^ d * C ^ 2 := by
              calc K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))
                  = razCnt0 m PA p.1 p.2 * (K * razCntW m PB (V \ p.1)) := by ring
                _ ≤ C * (K * razCntW m PB (razSwap V p).1) :=
                    Nat.mul_le_mul (hcnt0_le p hp) (Nat.mul_le_mul_left _ hble)
                _ ≤ C * (288 * 50 ^ d * C) := Nat.mul_le_mul_left C hBs
                _ = 288 * 50 ^ d * C ^ 2 := by ring
            have hm121 : 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) ≤
                (121 * 288) * (50 ^ d * C ^ 2) := by
              have h' := Nat.mul_le_mul_left 121 hbound
              calc 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)))
                  ≤ 121 * (288 * 50 ^ d * C ^ 2) := h'
                _ = (121 * 288) * (50 ^ d * C ^ 2) := by ring
            exact Nat.le_trans hm121 (Nat.le_add_left _ _)
          · have h0a : 11 * razCnt0 m PA p.1 p.2 ≤ 13 * razCnt1 m PA p.1 p.2 := by
              have haGood : 11 * razCntW m PA p.1 ≤ 24 * razCnt1 m PA p.1 p.2 := by
                by_contra hlt; exact hA ⟨by dsimp only [K] at hAs; omega, by omega⟩
              have := razCnt0_add_razCnt1 m PA p.1 p.2; omega
            have h0b : 11 * razCntW m PB (V \ p.1) ≤ 13 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2 := by
              have hbGood : 11 * razCntW m PB (razSwap V p).1 ≤
                  24 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2 := by
                by_contra hlt; exact hB ⟨by dsimp only [K] at hBs; omega, by omega⟩
              have h1 : razCnt0 m PB (razSwap V p).1 (razSwap V p).2 = razCntW m PB (V \ p.1) := by
                dsimp only [razCnt0, razCntW]; rw [razSwap_erase_eq_sdiff hp]
              have := razCnt0_add_razCnt1 m PB (razSwap V p).1 (razSwap V p).2; omega
            have hmul169 : 121 * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) ≤ 169 * (razCnt1 m PA p.1 p.2 *
                  razCnt1 m PB (razSwap V p).1 (razSwap V p).2) := by
              calc 121 * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))
                  = (11 * razCnt0 m PA p.1 p.2) * (11 * razCntW m PB (V \ p.1)) := by ring
                _ ≤ (13 * razCnt1 m PA p.1 p.2) *
                    (13 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2) := Nat.mul_le_mul h0a h0b
                _ = 169 * (razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2) := by ring
            have hmK : 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) ≤
                169 * (K * (razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2)) := by
              have h' := Nat.mul_le_mul_left K hmul169
              calc 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)))
                  = K * (121 * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) := by ring
                _ ≤ K * (169 * (razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2)) := h'
                _ = 169 * (K * (razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2)) := by ring
            exact Nat.le_trans hmK (Nat.le_add_right _ _)
  have hsum_all : 121 * (K * razW0 V m PA PB) ≤
      121 * (K * ∑ p ∈ T.filter isAbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) +
      121 * (K * ∑ p ∈ T.filter isBbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) +
      169 * (K * razW1 V m PA PB) + (121 * 288) * (50 ^ d * (T.card * C ^ 2)) := by
    dsimp only [razW0, razW1]; rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ p ∈ T, 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)))
        ≤ ∑ p ∈ T, ((if isAbad p then 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) else 0) +
             (if isBbad p then 121 * (K * (razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) else 0) +
             169 * (K * (razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2)) +
             (121 * 288) * (50 ^ d * C ^ 2)) := Finset.sum_le_sum hpoint
      _ = 121 * (K * ∑ p ∈ T.filter isAbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) +
          121 * (K * ∑ p ∈ T.filter isBbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) +
          169 * (K * ∑ p ∈ T, razCnt1 m PA p.1 p.2 * razCnt1 m PB (razSwap V p).1 (razSwap V p).2) +
          (121 * 288) * (50 ^ d * (T.card * C ^ 2)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h50A : 50 * (121 * (K * ∑ p ∈ T.filter isAbad,
      razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) ≤ 121 * (K * razW0 V m PA PB) := by
    calc 50 * (121 * (K * ∑ p ∈ T.filter isAbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)))
        = (121 * K) * (50 * ∑ p ∈ T.filter isAbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) := by ring
      _ ≤ (121 * K) * razW0 V m PA PB := Nat.mul_le_mul_left _ hAbad_bound
      _ = 121 * (K * razW0 V m PA PB) := by ring
  have h50B : 50 * (121 * (K * ∑ p ∈ T.filter isBbad,
      razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1))) ≤ 121 * (K * razW0 V m PA PB) := by
    calc 50 * (121 * (K * ∑ p ∈ T.filter isBbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)))
        = (121 * K) * (50 * ∑ p ∈ T.filter isBbad, razCnt0 m PA p.1 p.2 * razCntW m PB (V \ p.1)) := by ring
      _ ≤ (121 * K) * razW0 V m PA PB := Nat.mul_le_mul_left _ hBbad_bound
      _ = 121 * (K * razW0 V m PA PB) := by ring
  have h25 := Nat.mul_le_mul_left 25 hsum_all; dsimp only [K, T, C, d] at h25 h50A h50B; omega
private theorem razD0_double_count {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    (hm : 1 ≤ m) (hV : V.card = 4 * m - 1) (R : SetRect α) : razW0 V m R.PA R.PB = (m * Nat.choose (2 * m - 1) m) *
        ((interSupportOn V 0 m).filter fun ab => R.mem ab.1 ab.2 = true).card := by
  let Inc := ((razTSet V m) ×ˢ (interSupportOn V 0 m)).filter fun x =>
    R.mem x.2.1 x.2.2 = true ∧ x.2.1 ⊆ x.1.1.erase x.1.2 ∧ x.2.2 ⊆ V \ x.1.1
  have hlhs : razW0 V m R.PA R.PB = Inc.card := by
    dsimp only [razW0, razCnt0, razCntW, Inc]; rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hWsub := (Finset.mem_powersetCard.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
    rw [← Finset.card_product, ← Finset.card_filter]
    congr 1; ext ⟨A, B⟩; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard,
      interSupportOn, SetRect.mem, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨⟨hAe, hAm⟩, hPA⟩, ⟨⟨hBsub, hBm⟩, hPB⟩⟩
      obtain ⟨hAW, hiA⟩ := Finset.subset_erase.mp hAe
      have hdisj : (A ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        fun x hx => (Finset.mem_sdiff.mp (hBsub (Finset.mem_inter.mp hx).2)).2
          (hAW (Finset.mem_inter.mp hx).1))
      exact ⟨⟨⟨⟨hAW.trans hWsub, hAm⟩, ⟨hBsub.trans Finset.sdiff_subset, hBm⟩⟩, hdisj⟩,
        ⟨hPA, hPB⟩, Finset.subset_erase.mpr ⟨hAW, hiA⟩, hBsub⟩
    · rintro ⟨⟨⟨⟨_, hAm⟩, ⟨_, hBm⟩⟩, _⟩, ⟨hPA, hPB⟩, hAe, hBsub⟩
      exact ⟨⟨⟨hAe, hAm⟩, hPA⟩, ⟨⟨hBsub, hBm⟩, hPB⟩⟩
  have hrhs : Inc.card = (m * Nat.choose (2 * m - 1) m) *
        ((interSupportOn V 0 m).filter fun ab => R.mem ab.1 ab.2 = true).card := by
    dsimp only [Inc]; rw [Finset.card_filter, Finset.sum_product_right]
    have hfib : ∀ ab ∈ interSupportOn V 0 m, (∑ q ∈ razTSet V m,
          if R.mem ab.1 ab.2 = true ∧ ab.1 ⊆ q.1.erase q.2 ∧ ab.2 ⊆ V \ q.1
          then (1 : ℕ) else 0) =
        if R.mem ab.1 ab.2 = true then m * Nat.choose (2 * m - 1) m else 0 := by
      rintro ⟨A, B⟩ hab
      obtain ⟨hABp, hcard0⟩ := Finset.mem_filter.mp hab; obtain ⟨hAp, hBp⟩ := Finset.mem_product.mp hABp
      obtain ⟨hAV, hAm⟩ := Finset.mem_powersetCard.mp hAp; obtain ⟨hBV, hBm⟩ := Finset.mem_powersetCard.mp hBp
      have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp hcard0)
      by_cases hP : R.mem A B = true
      · simp only [hP, true_and, ↓reduceIte]; rw [← Finset.card_filter]
        let Rem := V \ (A ∪ B)
        have hRem : Rem.card = 2 * m - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hAV hBV),
            Finset.card_union_of_disjoint hdisj, hV, hAm, hBm]; omega
        let Dom := (Rem.powersetCard m).sigma fun S => S
        have hDom : Dom.card = m * Nat.choose (2 * m - 1) m := by
          rw [Finset.card_sigma]
          have hc : ∀ S ∈ Rem.powersetCard m, S.card = m := fun _ hS => (Finset.mem_powersetCard.mp hS).2
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hRem, Nat.mul_comm]
        rw [← hDom]
        refine Finset.card_bij (fun q _ => ⟨q.1 \ A, q.2⟩) ?_ ?_ ?_
        · rintro ⟨W, i⟩ hq
          obtain ⟨hqT, hAe, hBs⟩ := Finset.mem_filter.mp hq; obtain ⟨hWV, hiW⟩ := Finset.mem_filter.mp hqT
          obtain ⟨hWsub, hWc⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV).1
          obtain ⟨hAW, hiA⟩ := Finset.subset_erase.mp hAe
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩,
            Finset.mem_sdiff.mpr ⟨hiW, hiA⟩⟩
          · obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨hWsub hxW, fun hAB => (Finset.mem_union.mp hAB).elim hxA fun hxB =>
                (Finset.mem_sdiff.mp (hBs hxB)).2 hxW⟩
          · rw [Finset.card_sdiff_of_subset hAW, hWc, hAm]; omega
        · intro q₁ hq₁ q₂ hq₂ hEq
          have hA1 := (Finset.subset_erase.mp (Finset.mem_filter.mp hq₁).2.1).1
          have hA2 := (Finset.subset_erase.mp (Finset.mem_filter.mp hq₂).2.1).1
          have h1 : q₁.1 \ A = q₂.1 \ A := congrArg Sigma.fst hEq
          have h2 : q₁.2 = q₂.2 := eq_of_heq (Sigma.mk.inj hEq).2
          have hW : q₁.1 = q₂.1 := by
            calc q₁.1 = (q₁.1 \ A) ∪ A := (Finset.sdiff_union_of_subset hA1).symm
              _ = (q₂.1 \ A) ∪ A := by rw [h1]
              _ = q₂.1 := Finset.sdiff_union_of_subset hA2
          exact Prod.ext hW h2
        · rintro ⟨S, i⟩ hSi
          obtain ⟨hSp, hiS⟩ := Finset.mem_sigma.mp hSi; obtain ⟨hSR, hSc⟩ := Finset.mem_powersetCard.mp hSp
          have hdSA : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA =>
            (Finset.mem_sdiff.mp (hSR hxS)).2 (Finset.mem_union_left _ hxA)
          have hdSB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB =>
            (Finset.mem_sdiff.mp (hSR hxS)).2 (Finset.mem_union_right _ hxB)
          have hSV : S ⊆ V := hSR.trans Finset.sdiff_subset
          refine ⟨(S ∪ A, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.union_subset hSV hAV, ?_⟩, hSV hiS⟩, Finset.mem_union_left _ hiS⟩,
            Finset.subset_erase.mpr ⟨Finset.subset_union_right,
              fun hiA => Finset.disjoint_left.mp hdSA hiS hiA⟩, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdSA, hSc, hAm]; omega
          · intro x hxB
            refine Finset.mem_sdiff.mpr ⟨hBV hxB, fun hxSA => ?_⟩
            exact (Finset.mem_union.mp hxSA).elim
              (fun hxS => Finset.disjoint_left.mp hdSB hxS hxB)
              (fun hxA => Finset.disjoint_left.mp hdisj hxA hxB)
          · ext1
            · exact Finset.union_sdiff_cancel_right hdSA
            · exact HEq.rfl
      · simp [hP]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hlhs, hrhs]
private theorem razD1_double_count {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    (hm : 1 ≤ m) (hV : V.card = 4 * m - 1) (R : SetRect α) : razW1 V m R.PA R.PB = (2 * Nat.choose (2 * m - 1) m) *
        ((interSupportOn V 1 m).filter fun ab => R.mem ab.1 ab.2 = true).card := by
  let Inc := ((razTSet V m) ×ˢ (interSupportOn V 1 m)).filter fun x =>
    R.mem x.2.1 x.2.2 = true ∧ x.2.1 ⊆ x.1.1 ∧ x.2.2 ⊆ (razSwap V x.1).1 ∧ x.1.2 ∈ x.2.1 ∧ x.1.2 ∈ x.2.2
  have hlhs : razW1 V m R.PA R.PB = Inc.card := by
    dsimp only [razW1, razCnt1, Inc]; rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hWsub := (Finset.mem_powersetCard.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
    have hSWsub := (Finset.mem_powersetCard.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp (razSwap_mem hm hV hq)).1).1).1
    rw [← Finset.card_product, ← Finset.card_filter]
    congr 1; ext ⟨A, B⟩; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard,
      interSupportOn, SetRect.mem, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨⟨hAW, hAm⟩, hiA, hPA⟩, ⟨⟨hBW, hBm⟩, hiB, hPB⟩⟩
      have hinter : A ∩ B = {q.2} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxA, hxB⟩
          have hBW' : x ∈ insert q.2 (V \ q.1) := hBW hxB
          rcases Finset.mem_insert.mp hBW' with rfl | hxS
          · rfl
          · exact absurd (hAW hxA) (Finset.mem_sdiff.mp hxS).2
        · rintro rfl; exact ⟨hiA, hiB⟩
      exact ⟨⟨⟨⟨hAW.trans hWsub, hAm⟩, ⟨hBW.trans hSWsub, hBm⟩⟩,
        by rw [hinter, Finset.card_singleton]⟩, ⟨hPA, hPB⟩, hAW, hBW, hiA, hiB⟩
    · rintro ⟨⟨⟨⟨_, hAm⟩, ⟨_, hBm⟩⟩, _⟩, ⟨hPA, hPB⟩, hAW, hBW, hiA, hiB⟩
      exact ⟨⟨⟨hAW, hAm⟩, hiA, hPA⟩, ⟨⟨hBW, hBm⟩, hiB, hPB⟩⟩
  have hrhs : Inc.card = (2 * Nat.choose (2 * m - 1) m) *
        ((interSupportOn V 1 m).filter fun ab => R.mem ab.1 ab.2 = true).card := by
    dsimp only [Inc]; rw [Finset.card_filter, Finset.sum_product_right]; have h2m := choose_two_m_eq_two_mul hm
    have hfib : ∀ ab ∈ interSupportOn V 1 m, (∑ q ∈ razTSet V m,
          if R.mem ab.1 ab.2 = true ∧ ab.1 ⊆ q.1 ∧ ab.2 ⊆ (razSwap V q).1 ∧
            q.2 ∈ ab.1 ∧ q.2 ∈ ab.2 then (1 : ℕ) else 0) =
        if R.mem ab.1 ab.2 = true then 2 * Nat.choose (2 * m - 1) m else 0 := by
      rintro ⟨A, B⟩ hab
      obtain ⟨hABp, hcard1⟩ := Finset.mem_filter.mp hab; obtain ⟨hAp, hBp⟩ := Finset.mem_product.mp hABp
      obtain ⟨hAV, hAm⟩ := Finset.mem_powersetCard.mp hAp; obtain ⟨hBV, hBm⟩ := Finset.mem_powersetCard.mp hBp
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi₀A : i₀ ∈ A := (Finset.mem_inter.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).1
      have hi₀B : i₀ ∈ B := (Finset.mem_inter.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).2
      by_cases hP : R.mem A B = true
      · simp only [hP, true_and, ↓reduceIte]; rw [← Finset.card_filter, ← h2m]
        let Rem := V \ (A ∪ B)
        have hRem : Rem.card = 2 * m := by
          dsimp only at hAV hAm hBV hBm hcard1; have hABc := Finset.card_union_add_card_inter A B
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hAV hBV), hV]; omega
        rw [← hRem, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun q _ => q.1 \ A) ?_ ?_ ?_
        · rintro ⟨W, i⟩ hq
          obtain ⟨hqT, hAW, hBS, hiA, hiB⟩ := Finset.mem_filter.mp hq; obtain ⟨hWV, _⟩ := Finset.mem_filter.mp hqT
          obtain ⟨hWsub, hWc⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV).1
          have hi_eq : i = i₀ := Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_inter.mpr ⟨hiA, hiB⟩)
          subst hi_eq
          refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
          · obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
            refine Finset.mem_sdiff.mpr ⟨hWsub hxW, fun hAB => ?_⟩
            rcases Finset.mem_union.mp hAB with hxA' | hxB
            · exact hxA hxA'
            · rcases Finset.mem_insert.mp (hBS hxB) with rfl | hxS
              · exact hxA hi₀A
              · exact (Finset.mem_sdiff.mp hxS).2 hxW
          · rw [Finset.card_sdiff_of_subset hAW, hWc, hAm]; omega
        · intro q₁ hq₁ q₂ hq₂ hEq
          obtain ⟨_, hA1, _, hi1A, hi1B⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨_, hA2, _, hi2A, hi2B⟩ := Finset.mem_filter.mp hq₂
          have hq1_i : q₁.2 = i₀ := Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_inter.mpr ⟨hi1A, hi1B⟩)
          have hq2_i : q₂.2 = i₀ := Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_inter.mpr ⟨hi2A, hi2B⟩)
          have hW : q₁.1 = q₂.1 := by
            calc q₁.1 = (q₁.1 \ A) ∪ A := (Finset.sdiff_union_of_subset hA1).symm
              _ = (q₂.1 \ A) ∪ A := by rw [hEq]
              _ = q₂.1 := Finset.sdiff_union_of_subset hA2
          exact Prod.ext hW (hq1_i.trans hq2_i.symm)
        · intro S hSp
          obtain ⟨hSR, hSc⟩ := Finset.mem_powersetCard.mp hSp
          have hdSA : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA =>
            (Finset.mem_sdiff.mp (hSR hxS)).2 (Finset.mem_union_left _ hxA)
          have hdSB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB =>
            (Finset.mem_sdiff.mp (hSR hxS)).2 (Finset.mem_union_right _ hxB)
          have hSV : S ⊆ V := hSR.trans Finset.sdiff_subset
          refine ⟨(S ∪ A, i₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.union_subset hSV hAV, ?_⟩, hAV hi₀A⟩, Finset.mem_union_right _ hi₀A⟩,
            Finset.subset_union_right, ?_, hi₀A, hi₀B⟩, Finset.union_sdiff_cancel_right hdSA⟩
          · rw [Finset.card_union_of_disjoint hdSA, hSc, hAm]; omega
          · intro x hxB
            dsimp only [razSwap]
            by_cases hxi : x = i₀
            · subst hxi; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hBV hxB, fun hxSA => ?_⟩)
              rcases Finset.mem_union.mp hxSA with hxS | hxA
              · exact Finset.disjoint_left.mp hdSB hxS hxB
              · exact hxi (Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩))
      · simp [hP]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hlhs, hrhs]
/-- **First-Principles Sharpened Razborov Corruption (`c_0 = 2904 / 4225 > 2 / 3`, `|V| = 4m - 1`):** For every `m
≥ 1` and every finite universe `V` with `V.card = 4 * m - 1`, `μ_{1, V, m}(R) ≥ (2904 / 4225) · μ_{0, V, m}(R) - 32
· (50 / 51)^{m / 5000}` (with sharp prefactor `288 / 13 < 32` when `m ≥ 5000`, and trivial slack `32 ≥ 1` when `1 ≤
m < 5000`). -/
theorem razborov_c0_exact_4m_sub_1 {α : Type} [DecidableEq α]
    {V : Finset α} {m : ℕ} (hm : 1 ≤ m) (hV : V.card = 4 * m - 1) (R : SetRect α) : muRectOn V 1 m R ≥
      (2904 / 4225 : ℝ) * muRectOn V 0 m R - 32 * (50 / 51 : ℝ) ^ (m / 5000) := by
  by_cases hm5 : 5000 ≤ m
  · let C := Nat.choose (2 * m - 1) m
    let TW := (razTSet V m).card * C ^ 2; let allRect : SetRect α := ⟨fun _ => true, fun _ => true⟩
    have hD0_tot : (m * C) * (interSupportOn V 0 m).card = TW := by
      have h := razD0_double_count hm hV allRect
      simp only [allRect, SetRect.mem, Bool.and_self, Finset.filter_true] at h
      rw [← h]; dsimp only [TW, razW0, razCnt0, razCntW]; rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hWV, hi⟩ := Finset.mem_filter.mp hq
      obtain ⟨hWsub, hWc⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV).1
      simp only [Finset.filter_true, Finset.card_powersetCard, Finset.card_erase_of_mem hi,
        Finset.card_sdiff_of_subset hWsub, hV, hWc]
      have : 4 * m - 1 - 2 * m = 2 * m - 1 := (by omega); rw [this, sq]
    have hD1_tot : (2 * C) * (interSupportOn V 1 m).card = TW := by
      have h := razD1_double_count hm hV allRect
      simp only [allRect, SetRect.mem, Bool.and_self, Finset.filter_true] at h
      rw [← h]; dsimp only [TW, razW1]; rw [← smul_eq_mul, ← Finset.sum_const]
      have h2C := choose_two_m_eq_two_mul hm
      refine Finset.sum_congr rfl fun q hq => ?_
      have hcA : razCnt1 m allRect.PA q.1 q.2 = C := by
        obtain ⟨hWV, hi⟩ := Finset.mem_filter.mp hq
        have hWc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV).1).2
        have hsum := razCnt0_add_razCnt1 m allRect.PA q.1 q.2
        have h0 : razCnt0 m allRect.PA q.1 q.2 = C := by
          dsimp only [razCnt0, allRect]; simp [Finset.card_erase_of_mem hi, hWc, C]
        have hW : razCntW m allRect.PA q.1 = 2 * C := by
          dsimp only [razCntW, allRect]; simp [hWc, h2C, C]
        omega
      have hcB : razCnt1 m allRect.PB (razSwap V q).1 (razSwap V q).2 = C := by
        have hq' := razSwap_mem hm hV hq; obtain ⟨hWV', hi'⟩ := Finset.mem_filter.mp hq'
        have hWc' := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV').1).2
        have hsum := razCnt0_add_razCnt1 m allRect.PB (razSwap V q).1 (razSwap V q).2
        have h0 : razCnt0 m allRect.PB (razSwap V q).1 (razSwap V q).2 = C := by
          dsimp only [razCnt0, allRect]; simp [Finset.card_erase_of_mem hi', hWc', C]
        have hW : razCntW m allRect.PB (razSwap V q).1 = 2 * C := by
          dsimp only [razCntW, allRect]; simp [hWc', h2C, C]
        omega
      rw [hcA, hcB, sq]
    have hD0_pos : 0 < (interSupportOn V 0 m).card := card_interSupportOn_pos V (Nat.zero_le m) (by omega)
    have hC_pos : 0 < C := Nat.choose_pos (by omega)
    have hTW_pos : 0 < TW := by rw [← hD0_tot]; exact Nat.mul_pos (Nat.mul_pos hm hC_pos) hD0_pos
    have hcor := raz_tset_corruption hm5 hV R.PA R.PB
    rw [razD0_double_count hm hV R, razD1_double_count hm hV R] at hcor
    have hcorR : (2904 : ℝ) * (13 * 51 ^ (m / 5000) * (((m * C : ℕ) : ℝ) *
          (((interSupportOn V 0 m).filter fun ab => R.mem ab.1 ab.2 = true).card : ℝ))) ≤
      (4225 : ℝ) * (13 * 51 ^ (m / 5000) * (((2 * C : ℕ) : ℝ) *
          (((interSupportOn V 1 m).filter fun ab => R.mem ab.1 ab.2 = true).card : ℝ))) +
      (871200 : ℝ) * (50 ^ (m / 5000) * (TW : ℝ)) := by
      exact_mod_cast hcor
    have hmu0 : (((m * C : ℕ) : ℝ) * (((interSupportOn V 0 m).filter fun ab => R.mem ab.1 ab.2 = true).card : ℝ)) =
        (TW : ℝ) * muRectOn V 0 m R := by
      dsimp only [muRectOn]
      have htotR : ((m * C : ℕ) : ℝ) * ((interSupportOn V 0 m).card : ℝ) = (TW : ℝ) := by
        exact_mod_cast hD0_tot
      have hne : ((interSupportOn V 0 m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD0_pos)
      rw [← htotR]; field_simp [hne]
    have hmu1 : (((2 * C : ℕ) : ℝ) * (((interSupportOn V 1 m).filter fun ab => R.mem ab.1 ab.2 = true).card : ℝ)) =
        (TW : ℝ) * muRectOn V 1 m R := by
      dsimp only [muRectOn]
      have hD1_pos : 0 < (interSupportOn V 1 m).card := card_interSupportOn_pos V hm (by omega)
      have htotR : ((2 * C : ℕ) : ℝ) * ((interSupportOn V 1 m).card : ℝ) = (TW : ℝ) := by
        exact_mod_cast hD1_tot
      have hne : ((interSupportOn V 1 m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD1_pos)
      rw [← htotR]; field_simp [hne]
    rw [hmu0, hmu1] at hcorR; have hTW_posR : (0 : ℝ) < (TW : ℝ) := Nat.cast_pos.mpr hTW_pos
    have h51_posR : (0 : ℝ) < (51 : ℝ) ^ (m / 5000) := by positivity
    have hdiv : (2904 / 4225 : ℝ) * muRectOn V 0 m R ≤
        muRectOn V 1 m R + (34848 / 2197 : ℝ) * (50 / 51 : ℝ) ^ (m / 5000) := by
      rw [div_pow]
      have hpos_den : (0 : ℝ) < 4225 * 13 * (51 : ℝ) ^ (m / 5000) * (TW : ℝ) := by positivity
      rw [← mul_le_mul_iff_right₀ hpos_den]
      have lhs_eq : 4225 * 13 * (51 : ℝ) ^ (m / 5000) * (TW : ℝ) * ((2904 / 4225 : ℝ) * muRectOn V 0 m R) =
          2904 * (13 * (51 : ℝ) ^ (m / 5000) * ((TW : ℝ) * muRectOn V 0 m R)) := by ring
      have rhs_eq : 4225 * 13 * (51 : ℝ) ^ (m / 5000) * (TW : ℝ) * (muRectOn V 1 m R +
            (34848 / 2197 : ℝ) * ((50 : ℝ) ^ (m / 5000) / (51 : ℝ) ^ (m / 5000))) =
          4225 * (13 * (51 : ℝ) ^ (m / 5000) * ((TW : ℝ) * muRectOn V 1 m R)) +
          871200 * ((50 : ℝ) ^ (m / 5000) * (TW : ℝ)) := by
        have h51ne : (51 : ℝ) ^ (m / 5000) ≠ 0 := ne_of_gt h51_posR
        calc 4225 * 13 * (51 : ℝ) ^ (m / 5000) * (TW : ℝ) * (muRectOn V 1 m R +
                (34848 / 2197 : ℝ) * ((50 : ℝ) ^ (m / 5000) / (51 : ℝ) ^ (m / 5000)))
            = 4225 * (13 * (51 : ℝ) ^ (m / 5000) * ((TW : ℝ) * muRectOn V 1 m R)) + 871200 * (TW : ℝ) *
                ((51 : ℝ) ^ (m / 5000) * ((50 : ℝ) ^ (m / 5000) / (51 : ℝ) ^ (m / 5000))) := by
                ring
          _ = 4225 * (13 * (51 : ℝ) ^ (m / 5000) * ((TW : ℝ) * muRectOn V 1 m R)) +
              871200 * ((50 : ℝ) ^ (m / 5000) * (TW : ℝ)) := by
                rw [mul_div_cancel₀ _ h51ne]; ring
      rw [lhs_eq, rhs_eq]; exact hcorR
    have h288_lt : (34848 / 2197 : ℝ) * (50 / 51 : ℝ) ^ (m / 5000) ≤ 32 * (50 / 51 : ℝ) ^ (m / 5000) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · have hd0 : m / 5000 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hd0, pow_zero, mul_one]; have h0le := muRectOn_le_one V 0 m R
    have h1nn := muRectOn_nonneg V 1 m R; linarith

/-! ## Section 4: Sub-Universe Averaging (`∀ n' ≥ 4m' - 1`), `Lemmas 5 & 7`, & Stirling-Free `r_k` -/

/-- Exact input-independent sub-universe fiber count: for `V` (`|V| = n' ≥ 4m' - 1`), `m' ≥ 1`, `b ≤ m'`, and any
`(A, B) ∈ interSupportOn V b m'`, the number of `(4m' - 1)`-subsets `U ⊆ V` containing both `A` and `B` is
identically `C(n' - (2m' - b), 2m' - 1 + b)` (at `b = 0`: `C(n' - 2m', 2m' - 1)`; at `b = 1`: `C(n' - (2m' - 1),
2m')`). -/
theorem subUniverse_fiber_card {α : Type} [DecidableEq α]
    {V : Finset α} {m' b : ℕ} (hm' : 1 ≤ m') (hbm' : b ≤ m') (_hV : 4 * m' - 1 ≤ V.card)
    {p : SetPair α} (hp : p ∈ interSupportOn V b m') :
    ((V.powersetCard (4 * m' - 1)).filter fun U => p.1 ⊆ U ∧ p.2 ⊆ U).card =
      Nat.choose (V.card - (2 * m' - b)) (2 * m' - 1 + b) := by
  obtain ⟨hABp, hABc⟩ := Finset.mem_filter.mp hp; obtain ⟨hAp, hBp⟩ := Finset.mem_product.mp hABp
  obtain ⟨hAV, hAc⟩ := Finset.mem_powersetCard.mp hAp; obtain ⟨hBV, hBc⟩ := Finset.mem_powersetCard.mp hBp
  let AB := p.1 ∪ p.2; have hAB_sub : AB ⊆ V := Finset.union_subset hAV hBV
  have hAB_card : AB.card = 2 * m' - b := by
    have := Finset.card_union_add_card_inter p.1 p.2; dsimp only [AB]; omega
  let Rem := (V \ AB).powersetCard (2 * m' - 1 + b)
  have hRem_card : Rem.card = Nat.choose (V.card - (2 * m' - b)) (2 * m' - 1 + b) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hAB_sub, hAB_card]
  rw [← hRem_card]
  refine Finset.card_bij (fun U _ => U \ AB) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hUp, hAU, hBU⟩ := Finset.mem_filter.mp hU; obtain ⟨hUV, hUc⟩ := Finset.mem_powersetCard.mp hUp
    have hABU : AB ⊆ U := Finset.union_subset hAU hBU
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hUV (Finset.Subset.refl AB), ?_⟩
    rw [Finset.card_sdiff_of_subset hABU, hUc, hAB_card]; omega
  · intro U₁ hU₁ U₂ hU₂ hEq
    have h1 : AB ⊆ U₁ := Finset.union_subset (Finset.mem_filter.mp hU₁).2.1
      (Finset.mem_filter.mp hU₁).2.2
    have h2 : AB ⊆ U₂ := Finset.union_subset (Finset.mem_filter.mp hU₂).2.1
      (Finset.mem_filter.mp hU₂).2.2
    calc U₁ = (U₁ \ AB) ∪ AB := (Finset.sdiff_union_of_subset h1).symm
      _ = (U₂ \ AB) ∪ AB := by rw [hEq]
      _ = U₂ := Finset.sdiff_union_of_subset h2
  · intro S hS
    obtain ⟨hSV, hSc⟩ := Finset.mem_powersetCard.mp hS
    have hd : Disjoint S AB := Finset.disjoint_left.mpr fun x hxS hxAB => (Finset.mem_sdiff.mp (hSV hxS)).2 hxAB
    refine ⟨S ∪ AB, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (hSV.trans Finset.sdiff_subset) hAB_sub, ?_⟩,
      Finset.subset_union_left.trans Finset.subset_union_right,
      Finset.subset_union_right.trans Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hd⟩
    rw [Finset.card_union_of_disjoint hd, hSc, hAB_card]; omega
/-- **5-Line Exact Sub-Universe Averaging Identity (`subUniverse_muRectOn_avg`):** Sampling `U ∈ V.powersetCard
(4m' - 1)` uniformly and then `(A, B) ~ μ_{b, U, m'}` reproduces `μ_{b, V, m'}` identically for every `b ≤ m'` and
`|V| ≥ 4m' - 1`. -/
theorem subUniverse_muRectOn_avg {α : Type} [DecidableEq α]
    {V : Finset α} {m' b : ℕ} (hm' : 1 ≤ m') (hbm' : b ≤ m') (hV : 4 * m' - 1 ≤ V.card) (R : SetRect α) :
    (Nat.choose V.card (4 * m' - 1) : ℝ)⁻¹ * ∑ U ∈ V.powersetCard (4 * m' - 1), muRectOn U b m' R =
      muRectOn V b m' R := by
  let subC := Nat.choose (4 * m' - 1) m' * Nat.choose m' b * Nat.choose ((4 * m' - 1) - m') (m' - b)
  let fibC := Nat.choose (V.card - (2 * m' - b)) (2 * m' - 1 + b)
  have hU_denom : ∀ U ∈ V.powersetCard (4 * m' - 1), (interSupportOn U b m').card = subC := by
    intro U hU; have hUc := (Finset.mem_powersetCard.mp hU).2
    rw [(card_interSupportOn U hbm' (by omega)).2, hUc]
  have hcount : ∀ Q : SetRect α, ∑ U ∈ V.powersetCard (4 * m' - 1),
        ((interSupportOn U b m').filter fun p => Q.mem p.1 p.2 = true).card =
      fibC * ((interSupportOn V b m').filter fun p => Q.mem p.1 p.2 = true).card := by
    intro Q
    simp_rw [Finset.card_filter]
    have hU_sub : ∀ U ∈ V.powersetCard (4 * m' - 1),
        ∑ p ∈ interSupportOn U b m', (if Q.mem p.1 p.2 = true then (1 : ℕ) else 0) = ∑ p ∈ interSupportOn V b m',
          (if (p.1 ⊆ U ∧ p.2 ⊆ U) ∧ Q.mem p.1 p.2 = true then (1 : ℕ) else 0) := by
      intro U hU; have hUV := (Finset.mem_powersetCard.mp hU).1
      have hfeq : (interSupportOn V b m').filter (fun p => p.1 ⊆ U ∧ p.2 ⊆ U) = interSupportOn U b m' := by
        ext ⟨A, B⟩; simp only [interSupportOn, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨⟨⟨_, hAm⟩, ⟨_, hBm⟩⟩, hc⟩, hAU, hBU⟩ => ⟨⟨⟨hAU, hAm⟩, ⟨hBU, hBm⟩⟩, hc⟩,
          fun ⟨⟨⟨hAU, hAm⟩, ⟨hBU, hBm⟩⟩, hc⟩ => ⟨⟨⟨⟨hAU.trans hUV, hAm⟩, ⟨hBU.trans hUV, hBm⟩⟩, hc⟩, hAU, hBU⟩⟩
      rw [← hfeq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : p.1 ⊆ U ∧ p.2 ⊆ U <;> simp [h1]
    rw [Finset.sum_congr rfl hU_sub, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hQ : Q.mem p.1 p.2 = true
    · simp only [hQ, and_true, ↓reduceIte, Nat.mul_one, ← Finset.card_filter]
      exact subUniverse_fiber_card hm' hbm' hV hp
    · simp [hQ]
  have htot := hcount ⟨fun _ => true, fun _ => true⟩
  simp only [SetRect.mem, Bool.and_self, Finset.filter_true] at htot
  rw [Finset.sum_congr rfl hU_denom, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard] at htot
  have hVpos : 0 < (interSupportOn V b m').card := card_interSupportOn_pos V hbm' (by omega)
  have hch_pos : 0 < Nat.choose V.card (4 * m' - 1) := Nat.choose_pos hV
  have hsub_pos : 0 < subC := by
    dsimp only [subC]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos hbm'))
      (Nat.choose_pos (by omega))
  have hsumR : ∑ U ∈ V.powersetCard (4 * m' - 1), muRectOn U b m' R =
      (((fibC : ℝ) * (((interSupportOn V b m').filter
        fun p => R.mem p.1 p.2 = true).card : ℝ)) / (subC : ℝ)) := by
    have hcongr : ∑ U ∈ V.powersetCard (4 * m' - 1), muRectOn U b m' R = ∑ U ∈ V.powersetCard (4 * m' - 1),
          (((interSupportOn U b m').filter fun p => R.mem p.1 p.2 = true).card : ℝ) / (subC : ℝ) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      dsimp only [muRectOn]; rw [hU_denom U hU]
    rw [hcongr, ← Finset.sum_div]; congr 1; exact_mod_cast hcount R
  rw [hsumR]; dsimp only [muRectOn]; have htotR : (Nat.choose V.card (4 * m' - 1) : ℝ) * (subC : ℝ) =
      (fibC : ℝ) * ((interSupportOn V b m').card : ℝ) := by exact_mod_cast htot
  have h1 : (Nat.choose V.card (4 * m' - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch_pos)
  have h2 : (subC : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsub_pos)
  have h3 : ((interSupportOn V b m').card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hVpos)
  field_simp [h1, h2, h3]
  nlinarith [htotR]
/-- **Tilt-Free Lifted Razborov Corruption for All `|V| ≥ 4m' - 1` (`razborov_lifted_all_universes`):** Averaging
`razborov_c0_exact_4m_sub_1` over `U ∈ V.powersetCard (4m' - 1)` lifts both `c_0 = 2904 / 4225` and `c_0 = 2 / 3`
with zero tilt to every `m' ≥ 1` and every `V` with `V.card ≥ 4 * m' - 1`. -/
theorem razborov_lifted_all_universes {α : Type} [DecidableEq α]
    {V : Finset α} {m' : ℕ} (hm' : 1 ≤ m') (hV : 4 * m' - 1 ≤ V.card) (R : SetRect α) :
    muRectOn V 1 m' R ≥ (2904 / 4225 : ℝ) * muRectOn V 0 m' R - 32 * (50 / 51 : ℝ) ^ (m' / 5000) ∧
    muRectOn V 1 m' R ≥ (2 / 3 : ℝ) * muRectOn V 0 m' R - 32 * (50 / 51 : ℝ) ^ (m' / 5000) := by
  have h1 : muRectOn V 1 m' R ≥ (2904 / 4225 : ℝ) * muRectOn V 0 m' R - 32 * (50 / 51 : ℝ) ^ (m' / 5000) := by
    rw [← subUniverse_muRectOn_avg hm' hm' hV R, ← subUniverse_muRectOn_avg hm' (Nat.zero_le m') hV R]
    have hch_pos : (0 : ℝ) < (Nat.choose V.card (4 * m' - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hV)
    have hsum_ge : ∑ U ∈ V.powersetCard (4 * m' - 1), muRectOn U 1 m' R ≥ ∑ U ∈ V.powersetCard (4 * m' - 1),
          ((2904 / 4225 : ℝ) * muRectOn U 0 m' R - 32 * (50 / 51 : ℝ) ^ (m' / 5000)) :=
      Finset.sum_le_sum fun U hU => razborov_c0_exact_4m_sub_1 hm' (Finset.mem_powersetCard.mp hU).2 R
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powersetCard, nsmul_eq_mul] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (le_of_lt hch_pos))
    have hinv : (Nat.choose V.card (4 * m' - 1) : ℝ)⁻¹ *
        ((Nat.choose V.card (4 * m' - 1) : ℝ) * (32 * (50 / 51 : ℝ) ^ (m' / 5000))) =
        32 * (50 / 51 : ℝ) ^ (m' / 5000) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hch_pos), one_mul]
    linarith
  refine ⟨h1, ?_⟩
  have h0nn := muRectOn_nonneg V 0 m' R
  have h23 : (2 / 3 : ℝ) * muRectOn V 0 m' R ≤ (2904 / 4225 : ℝ) * muRectOn V 0 m' R :=
    mul_le_mul_of_nonneg_right (by norm_num) h0nn
  linarith
/-- **`Lemma 7` (Unconditional Additive Intersection Sampling, `Klauck10` §3.5):** For every finite universe `V`,
every `k, m` with `1 ≤ k ≤ m` and `4 * m - 1 ≤ V.card`, and every rectangle `R : SetRect α` (noting `V.card - j ≥ 4
* (m - j) - 1` at each step `0 ≤ j < k`), `μ_{k, V, m}(R) ≥ (2 / 3)^k · μ_{0, V, m}(R) - 3 · (32 · (50 / 51)^{(m -
k + 1) / 5000})`. -/
theorem lem_7_additive_intersection_sampling {α : Type} [DecidableEq α]
    (V : Finset α) {k m : ℕ} (_hk1 : 1 ≤ k) (hkm : k ≤ m) (hV : 4 * m - 1 ≤ V.card) (R : SetRect α) :
    muRectOn V k m R ≥ (2 / 3 : ℝ) ^ k * muRectOn V 0 m R - 3 * (32 * (50 / 51 : ℝ) ^ ((m - k + 1) / 5000)) := by
  have hstep : ∀ j : ℕ, j + 1 ≤ m → muRectOn V (j + 1) m R ≥
        (2 / 3 : ℝ) * muRectOn V j m R - 32 * (50 / 51 : ℝ) ^ ((m - j) / 5000) := by
    intro j hjm; have hsum1 := sum_muRectOn_restrict_succ V j m R; have hsum0 := sum_muRectOn_restrict_self V j m R
    have hch_pos : (0 : ℝ) < (Nat.choose V.card j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hch_id : ((j + 1 : ℕ) : ℝ) * (Nat.choose V.card (j + 1) : ℝ) =
        ((V.card - j : ℕ) : ℝ) * (Nat.choose V.card j : ℝ) := by
      have hnat : (j + 1) * Nat.choose V.card (j + 1) = (V.card - j) * Nat.choose V.card j := by
        have h := Nat.choose_succ_right_eq V.card j; linarith
      have hcast : (((j + 1) * Nat.choose V.card (j + 1) : ℕ) : ℝ) =
          (((V.card - j) * Nat.choose V.card j : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hterm : ∀ I ∈ V.powersetCard j, muRectOn V (j + 1) m (R.restrictTo I) ≥
          ((j + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * muRectOn V j m (R.restrictTo I) -
            (1 / (Nat.choose V.card j : ℝ)) * (32 * (50 / 51 : ℝ) ^ ((m - j) / 5000))) := by
      intro I hI; obtain ⟨hIV, hIj⟩ := Finset.mem_powersetCard.mp hI
      have hp4 := lemma4_part4_succ_k_remove (n := V.card) (k := j) (m := m)
        rfl hIV hIj hjm (by omega) R
      have hp3 := lemma4_part3_k_remove (n := V.card) (k := j) (m := m)
        rfl hIV hIj (by omega) (by omega) R
      have hVI_card : 4 * (m - j) - 1 ≤ (V \ I).card := by
        rw [Finset.card_sdiff_of_subset hIV, hIj]; omega
      have hraz := (razborov_lifted_all_universes (by omega : 1 ≤ m - j) hVI_card
        (R.projectOut I)).2
      have hcoef : ((V.card - j : ℕ) : ℝ) / (Nat.choose V.card (j + 1) : ℝ) =
          ((j + 1 : ℕ) : ℝ) * (1 / (Nat.choose V.card j : ℝ)) := by
        have hne1 : (Nat.choose V.card (j + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        have hne0 : (Nat.choose V.card j : ℝ) ≠ 0 := ne_of_gt hch_pos
        field_simp [hne1, hne0]
        linarith [hch_id]
      rw [hp4, hcoef, hp3]
      have hpos_mul : 0 ≤ ((j + 1 : ℕ) : ℝ) * (1 / (Nat.choose V.card j : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hraz hpos_mul; linarith
    have hsum_ineq := Finset.sum_le_sum hterm
    rw [hsum1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0,
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at hsum_ineq
    have hcancel : (Nat.choose V.card j : ℝ) *
        ((1 / (Nat.choose V.card j : ℝ)) * (32 * (50 / 51 : ℝ) ^ ((m - j) / 5000))) =
        32 * (50 / 51 : ℝ) ^ ((m - j) / 5000) := by
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hch_pos), one_mul]
    rw [hcancel] at hsum_ineq; exact le_of_mul_le_mul_left hsum_ineq hj1_pos
  let E := 32 * (50 / 51 : ℝ) ^ ((m - k + 1) / 5000)
  suffices htele : ∀ j : ℕ, j ≤ k → muRectOn V j m R ≥
        (2 / 3 : ℝ) ^ j * muRectOn V 0 m R - 3 * (1 - (2 / 3 : ℝ) ^ j) * E by
    have hk := htele k (le_refl k)
    have hpow_nn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k := by positivity
    have hE_nn : (0 : ℝ) ≤ E := by dsimp only [E]; positivity
    nlinarith
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hj1k; have ihj := ih (by omega)
      have hst := hstep j (by omega)
      have hmono : 32 * (50 / 51 : ℝ) ^ ((m - j) / 5000) ≤ E := by
        dsimp only [E]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow_succ : (2 / 3 : ℝ) ^ (j + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ j := by
        rw [pow_succ, mul_comm]
      rw [hpow_succ]; linarith
/-- Sharp integer decay threshold `(50 / 51)^{36} < 1 / 2` (while `(50 / 51)^{35} > 1 / 2`). -/
theorem fifty_over_fifty_one_pow_36_lt_half : 2 * 50 ^ 36 < 51 ^ 36 ∧ 51 ^ 35 < 2 * 50 ^ 35 ∧
    (50 / 51 : ℝ) ^ 36 < (1 / 2 : ℝ) := by
  refine ⟨by decide, by decide, ?_⟩
  have h : (2 : ℝ) * (50 : ℝ) ^ 36 < (51 : ℝ) ^ 36 := by exact_mod_cast (by decide : 2 * 50 ^ 36 < 51 ^ 36)
  rw [div_pow]
  have h51 : (0 : ℝ) < (51 : ℝ) ^ 36 := (by positivity); rw [div_lt_iff₀ h51]; linarith
/-- Concrete `m = 2 ^ 24` error-closure check: `960 · (1 / 2)^{93} < (1 / 2)^{83} ≤ (1 / 2)^{24}`. -/
theorem m_two_pow_24_error_bound : (960 : ℝ) * (1 / 2 : ℝ) ^ 93 < (1 / 2 : ℝ) ^ 83 ∧
    (1 / 2 : ℝ) ^ 83 < (1 / 2 : ℝ) ^ 24 := by
  constructor
  · have h1024 : (960 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
    calc (960 : ℝ) * (1 / 2 : ℝ) ^ 93
        < (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ 93 := mul_lt_mul_of_pos_right h1024 (by positivity)
      _ = (1 / 2 : ℝ) ^ 83 := by norm_num
  · exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide)
private theorem pow_50_51_le_half_div36 (d : ℕ) : (50 / 51 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (d / 36) := by
  have hdecomp : 36 * (d / 36) ≤ d := Nat.mul_div_le d 36
  calc (50 / 51 : ℝ) ^ d
      ≤ (50 / 51 : ℝ) ^ (36 * (d / 36)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hdecomp
    _ = ((50 / 51 : ℝ) ^ 36) ^ (d / 36) := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (d / 36) :=
        pow_le_pow_left₀ (by positivity) (le_of_lt fifty_over_fifty_one_pow_36_lt_half.2.2) _
/-- **`Lemma 5` (Multiplicative `9 / 10`-Slack & `1 / 2^{k + 1}` Intersection Sampling, `Klauck10` §3.4):** For
every `m ≥ 2 ^ 24`, finite universe `V` with `4 * m - 1 ≤ V.card ≤ 4 * m + 3`, `1 ≤ k ≤ V.card / 2 ^ 22`, and
rectangle `R` with `μ_{0, V, m}(R) ≥ (1 / 2)^{|V| / 2 ^ 22}`, `μ_{k, V, m}(R) ≥ (9 / 10) · (2 / 3)^k · μ_{0, V,
m}(R)` and `μ_{k, V, m}(R) ≥ (1 / 2)^{k + 1} · μ_{0, V, m}(R)`. -/
theorem lem_5_intersection_sampling {α : Type} [DecidableEq α] (V : Finset α) {k m : ℕ} (hm : 2 ^ 24 ≤ m)
    (hV_lo : 4 * m - 1 ≤ V.card) (hV_hi : V.card ≤ 4 * m + 3)
    (hk1 : 1 ≤ k) (hk_hi : k ≤ V.card / 2 ^ 22) (R : SetRect α)
    (hR_large : muRectOn V 0 m R ≥ (1 / 2 : ℝ) ^ (V.card / 2 ^ 22)) :
    muRectOn V k m R ≥ (9 / 10 : ℝ) * (2 / 3 : ℝ) ^ k * muRectOn V 0 m R ∧
    muRectOn V k m R ≥ (1 / 2 : ℝ) ^ (k + 1) * muRectOn V 0 m R := by
  have hkm : k ≤ m := by omega
  have hlem7 := lem_7_additive_intersection_sampling V hk1 hkm hV_lo R; let d := (m - k + 1) / 5000
  have hd36 : 10 + k + V.card / 2 ^ 22 ≤ d / 36 := by
    dsimp only [d]; omega
  have herr : 10 * (3 * (32 * (50 / 51 : ℝ) ^ d)) ≤ (2 / 3 : ℝ) ^ k * muRectOn V 0 m R := by
    calc 10 * (3 * (32 * (50 / 51 : ℝ) ^ d))
        = 960 * (50 / 51 : ℝ) ^ d := by ring
      _ ≤ 1024 * (1 / 2 : ℝ) ^ (d / 36) :=
          mul_le_mul (by norm_num) (pow_50_51_le_half_div36 d) (by positivity) (by norm_num)
      _ ≤ 1024 * (1 / 2 : ℝ) ^ (10 + k + V.card / 2 ^ 22) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd36) (by norm_num)
      _ = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (V.card / 2 ^ 22) := by
          rw [pow_add, pow_add]; ring
      _ ≤ (2 / 3 : ℝ) ^ k * muRectOn V 0 m R := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
            hR_large (by positivity) (by positivity)
  have hmain : muRectOn V k m R ≥ (9 / 10 : ℝ) * (2 / 3 : ℝ) ^ k * muRectOn V 0 m R := by
    dsimp only [d] at herr; linarith
  refine ⟨hmain, ?_⟩
  have hhalf : (1 / 2 : ℝ) ^ (k + 1) ≤ (9 / 10 : ℝ) * (2 / 3 : ℝ) ^ k := by
    rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ k)]
    have h1 : (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) := by norm_num
    have h2 : (1 / 2 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_right hhalf (muRectOn_nonneg V 0 m R)) hmain
/-- Zero-loss `2 / 3` `k = 1` Intersection Sampling (`2904 / 4225 - 2 / 3 = 262 / 12675 > 1 / 64`): absorbs the
additive error into the `262 / 12675` headroom above `2 / 3`, enabling the exact `4 / 3` ratio on `(T_{1, n}, T_{2,
n})` for `UAM(SEARCH_1^{(n)})` across all errors `ε < 1 / 4`. -/
theorem lem_5_exact_two_thirds_k1 {α : Type} [DecidableEq α] (V : Finset α) {m' : ℕ} (hm' : 2 ^ 24 ≤ m')
    (hV_lo : 4 * m' - 1 ≤ V.card) (hV_hi : V.card ≤ 4 * m' + 3) (R : SetRect α)
    (hR_large : muRectOn V 0 m' R ≥ (1 / 2 : ℝ) ^ (V.card / 2 ^ 22)) :
    muRectOn V 1 m' R ≥ (2 / 3 : ℝ) * muRectOn V 0 m' R := by
  have hraz := (razborov_lifted_all_universes (by omega : 1 ≤ m') hV_lo R).1
  let d := m' / 5000
  have hd36 : 11 + V.card / 2 ^ 22 ≤ d / 36 := by dsimp only [d]; omega
  have herr : 32 * (50 / 51 : ℝ) ^ d ≤ (262 / 12675 : ℝ) * muRectOn V 0 m' R := by
    calc 32 * (50 / 51 : ℝ) ^ d
        ≤ 32 * (1 / 2 : ℝ) ^ (d / 36) := mul_le_mul_of_nonneg_left (pow_50_51_le_half_div36 d) (by norm_num)
      _ ≤ 32 * (1 / 2 : ℝ) ^ (11 + V.card / 2 ^ 22) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd36) (by norm_num)
      _ = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (V.card / 2 ^ 22) := by rw [pow_add]; ring
      _ ≤ (262 / 12675 : ℝ) * muRectOn V 0 m' R := mul_le_mul (by norm_num) hR_large (by positivity) (by norm_num)
  dsimp only [d] at herr; linarith
/-- Exact binomial cancellation for `Eq. (13)` of `Klauck10` §3.4: `C(n, k) · C(n + k, k) = C(n + k, 2k) · C(2k,
k)` for all `k ≤ n`. -/
theorem choose_two_k_ratio (n k : ℕ) (hkn : k ≤ n) : Nat.choose n k * Nat.choose (n + k) k =
      Nat.choose (n + k) (2 * k) * Nat.choose (2 * k) k := by
  have h := choose_mul_choose_sub (n + k) (2 * k) k (by omega) (by omega)
  have e1 : n + k - k = n := (by omega); have e2 : 2 * k - k = k := (by omega)
  rw [e1, e2, Nat.mul_comm (Nat.choose (n + k) k)] at h; exact h
/-- Stirling-free central-binomial dual growth sequence `r_k := C(2k, k) · (2 / 3)^k`. -/
noncomputable def dualRatioSeq (k : ℕ) : ℝ := (Nat.choose (2 * k) k : ℝ) * (2 / 3 : ℝ) ^ k
/-- Base value `r_1 = C(2, 1) · (2 / 3) = 4 / 3`, and step doubling `r_{k + 1} ≥ 2 · r_k` for all `k ≥ 1` via `r_{k
+ 1} / r_k = 4 (2k + 1) / (3 (k + 1)) ≥ 2`. -/
theorem dualRatioSeq_base_and_doubling : dualRatioSeq 1 = (4 / 3 : ℝ) ∧
    ∀ k : ℕ, 1 ≤ k → 2 * dualRatioSeq k ≤ dualRatioSeq (k + 1) := by
  refine ⟨by dsimp only [dualRatioSeq]; norm_num, fun k hk => ?_⟩
  have hcid : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have hhalf := choose_two_m_eq_two_mul (by omega : 1 ≤ k + 1)
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have h := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
      have e : 2 * k + 1 - k = k + 1 := (by omega); rwa [e] at h
    have hmul := choose_mul_choose_sub (2 * k + 1) (2 * k) k (by omega) (by omega)
    have e1 : 2 * k + 1 - k = k + 1 := (by omega); have e2 : 2 * k - k = k := (by omega)
    have e3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have c1 : Nat.choose (k + 1) k = k + 1 := by
      have h := Nat.choose_symm (by omega : k ≤ k + 1)
      have es : k + 1 - k = 1 := (by omega); rw [es, Nat.choose_one_right] at h; exact h.symm
    have c2 : Nat.choose (2 * k + 1) (2 * k) = 2 * k + 1 := by
      have h := Nat.choose_symm (by omega : 2 * k ≤ 2 * k + 1)
      have es : 2 * k + 1 - 2 * k = 1 := (by omega); rw [es, Nat.choose_one_right] at h; exact h.symm
    rw [e1, e2, c1, c2] at hmul; rw [e3] at hhalf; rw [hhalf, hsym]; nlinarith
  have hcidR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      (2 * (2 * k + 1) : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
    have : (((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℝ) =
        ((2 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℝ) := by exact_mod_cast hcid
    push_cast at this ⊢; linarith
  dsimp only [dualRatioSeq]; rw [pow_succ]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := (by positivity); rw [← mul_le_mul_iff_right₀ hk1_pos]
  have hrhs : ((k + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((2 / 3 : ℝ) ^ k * (2 / 3 : ℝ))) =
      (((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) * ((2 / 3 : ℝ) ^ k * (2 / 3 : ℝ)) := by ring
  rw [hrhs, hcidR]
  have hge : (6 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 4 * (2 * (k : ℝ) + 1) := by
    push_cast; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hnn : (0 : ℝ) ≤ (Nat.choose (2 * k) k : ℝ) * (2 / 3 : ℝ) ^ k := (by positivity); nlinarith
/-- **Stirling-Free Dual Feasibility Growth (`nine_tenths_dualRatioSeq_ge`):** For every `k ≥ 1`, `(9 / 10) · r_k ≥
(6 / 5) · 2^{k - 1} ≥ (6 / 5)^k` with zero Stirling approximation and zero small-`k` threshold failure. -/
theorem nine_tenths_dualRatioSeq_ge (k : ℕ) (hk : 1 ≤ k) :
    (9 / 10 : ℝ) * dualRatioSeq k ≥ (6 / 5 : ℝ) * (2 : ℝ) ^ (k - 1) ∧
    (9 / 10 : ℝ) * dualRatioSeq k ≥ (6 / 5 : ℝ) ^ k := by
  obtain ⟨hbase, hstep⟩ := dualRatioSeq_base_and_doubling
  have haux : ∀ m : ℕ, (9 / 10 : ℝ) * dualRatioSeq (m + 1) ≥ (6 / 5 : ℝ) * (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => rw [Nat.zero_add, hbase]; norm_num
    | succ m ih =>
        have hd := hstep (m + 1) (by omega); rw [pow_succ]; linarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩; simp only [Nat.add_sub_cancel]
  refine ⟨haux m, le_trans ?_ (haux m)⟩
  calc (6 / 5 : ℝ) ^ (m + 1)
      = (6 / 5 : ℝ) * (6 / 5 : ℝ) ^ m := by rw [pow_succ, mul_comm]
    _ ≤ (6 / 5 : ℝ) * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num)
/-- Small-`k` failure witness for Klauck's unsharpened `(C(2k, k) / 2^{k + 1}) · 2^{-k / 2} ≥ 1` (`α = 1 / 2`, `1 /
2^{k + 1}` factor): `(C(2k, k))^2 < 2^{3k + 2}` for every `k ∈ {1, ..., 6}` (first passing at `k = 7`: `C(14, 7)^2
= 11,778,624 > 8,388,608 = 2^{23}`). -/
theorem klauck_original_half_exponent_fails_small_k :
    (∀ k ∈ ([1, 2, 3, 4, 5, 6] : List ℕ), Nat.choose (2 * k) k ^ 2 < 2 ^ (3 * k + 2)) ∧
    2 ^ (3 * 7 + 2) < Nat.choose (2 * 7) 7 ^ 2 := ⟨by decide, by decide⟩

end PNP.Klauck10IntersectionSamplingCore

