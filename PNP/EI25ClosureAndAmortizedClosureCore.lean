/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResXorLinearAlgebraCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plain Closure, Welsh–Rado Coverability, and Amortized Closure of `𝔽₂` Linear Forms (`EI '25`)

This module formalizes Section 2 of Klim Efremenko and Dmitry Itsykson, *Amortized Closure and Its
Applications in Lifting for Resolution over Parities* (*CCC 2025*, LIPIcs Vol. 339, Art. 8,
pp. 8:1–8:24, `doi:10.4230/LIPIcs.CCC.2025.8`; full version ECCC `TR25-039`,
https://eccc.weizmann.ac.il/report/2025/039/).

## Contents

1. **Binary-Weight Subset Order `⪯` (`Section 1`):**
   Total order `subsetWeight A = ∑ i ∈ A, 2 ^ i.val` on `Finset (Fin m)` and its exact
   max-symmetric-difference characterization (`subsetLt_iff_max_symmDiff`).
2. **Welsh–Rado Transversal Theorem & 1-Codimension Continuity (`Section 2`):**
   - `welsh_rado_coverable_iff` (*CCC '25* Theorem 17 / Welsh '71) over an arbitrary field `K` and
     finite-dimensional vector space `V`.
   - `ei25_lemma32_coverable_exclusion` (*CCC '25* Lemma 32) incorporating the verified errata:
     `B' ⊆ J` (not `[m] \ {ℓ, t'}`) and the Grassmann submodularity inequality `≤` (not `=`),
     together with the explicit `𝔽₂²` strict-inequality witness `ei25_lemma32_strict_ineq_witness`
     (`2 < 3`).
   - `ei25_theorem18_projection_continuity` (*CCC '25* Theorem 18, via Claims 29–31 and Lemma 32):
     any linear projection `π : L' →ₗ[K] L` with `finrank (ker π) ≤ 1` satisfies `S ⊆ T` and
     `(T \ S).card ≤ 1` for the `⪯`-maximal coverable subsets `S` and `T`.
3. **Block-Structured `𝔽₂` Linear Forms, Safe Sets, and Plain Closure (`Section 3`):**
   - Dual-space column model `colVec U x : Module.Dual (ZMod 2) U` giving canonical,
     basis-independent span invariance.
   - `ei25_theorem9_safe_iff_coverable_basis` (*CCC '25* Theorem 9), `plainClosure` via
     Algorithm 14 (`ei25_lemma15_alg14_invariant`), uniqueness (`ei25_lemma10_plainClosure_unique`),
     monotonicity (`ei25_lemma11_plainClosure_mono`), span invariance
     (`ei25_lemma12_plainClosure_span_invariant`), size bound
     (`ei25_lemma13_plainClosure_size_bound`), and step decomposition
     (`ei25_cor16_plainClosure_step`).
4. **Amortized Closure Engine (`Section 4`):**
   - `amortizedClosure`, `Theorem 7`, `Lemmas 19–28` (fixing the reversed inclusion typo in
     `TR25-039` Lemma 2.17 to `Cl(F) ⊊ Cl(F ∪ {f})`), the Case-2 non-membership foundation
     `ei25_amortizedClosure_growth_witness` (`Cl~(U ⊔ span {f}) ≠ Cl~(U) → f[\Cl(U)] ∉ U[\Cl(U)]`),
     and the concrete Example 6 witness showing plain closure jumps by `2` while amortized closure
     moves by at most `1` per step.
-/

set_option autoImplicit false

namespace PNP.EI25ClosureAndAmortizedClosureCore

open scoped BigOperators
open PNP.ResXorLinearAlgebraCore

/-! ## Section 1: Binary-Weight Total Order `⪯` on `Finset (Fin m)` -/

/-- Binary-representation integer weight `∑ i ∈ A, 2 ^ i.val` inducing the total order `⪯` on
subsets of `Fin m` (*CCC '25* §2.3). -/
def subsetWeight {m : Nat} (A : Finset (Fin m)) : Nat :=
  ∑ i ∈ A, 2 ^ i.val

/-- Total preorder `A ⪯ B` on `Finset (Fin m)` defined by `subsetWeight A ≤ subsetWeight B`. -/
def subsetLe {m : Nat} (A B : Finset (Fin m)) : Prop :=
  subsetWeight A ≤ subsetWeight B

/-- Strict order `A ≺ B` on `Finset (Fin m)` defined by `subsetWeight A < subsetWeight B`. -/
def subsetLt {m : Nat} (A B : Finset (Fin m)) : Prop :=
  subsetWeight A < subsetWeight B

/-- Sum of `2 ^ i.val` over any subset of indices strictly below `k` is strictly less than
`2 ^ k`. -/
theorem sum_two_pow_lt_of_lt {m : Nat} (A : Finset (Fin m)) (k : Nat)
    (h : ∀ i ∈ A, i.val < k) : subsetWeight A < 2 ^ k := by
  classical
  have hsub : A.image Fin.val ⊆ Finset.range k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (h i hi)
  have heq : subsetWeight A = ∑ x ∈ A.image Fin.val, 2 ^ x := by
    unfold subsetWeight
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext hab
  have hle : ∑ x ∈ A.image Fin.val, 2 ^ x ≤ ∑ x ∈ Finset.range k, 2 ^ x :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ n : Nat, ∑ x ∈ Finset.range n, 2 ^ x + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Nat.pow_succ]
        omega
  have hlt : ∑ x ∈ Finset.range k, 2 ^ x < 2 ^ k := by
    have := hgeom k
    omega
  omega

/-- Disjoint union additivity of `subsetWeight`. -/
theorem subsetWeight_union_disjoint {m : Nat} {A B : Finset (Fin m)} (hd : Disjoint A B) :
    subsetWeight (A ∪ B) = subsetWeight A + subsetWeight B :=
  Finset.sum_union hd

/-- Weight of inserting a fresh element `a ∉ A`. -/
theorem subsetWeight_insert {m : Nat} {A : Finset (Fin m)} {a : Fin m} (ha : a ∉ A) :
    subsetWeight (insert a A) = 2 ^ a.val + subsetWeight A :=
  Finset.sum_insert ha

/-- Weight of removing an element `a ∈ A`. -/
theorem subsetWeight_erase_add {m : Nat} {A : Finset (Fin m)} {a : Fin m} (ha : a ∈ A) :
    subsetWeight (A.erase a) + 2 ^ a.val = subsetWeight A := by
  have h := Finset.add_sum_erase A (fun i : Fin m => 2 ^ i.val) ha
  unfold subsetWeight
  omega

/-- Subset inclusion implies `subsetLe`. -/
theorem subsetLe_of_subset {m : Nat} {A B : Finset (Fin m)} (h : A ⊆ B) : subsetLe A B :=
  Finset.sum_le_sum_of_subset h

/-- Proper subset inclusion implies `subsetLt`. -/
theorem subsetLt_of_ssubset {m : Nat} {A B : Finset (Fin m)} (h : A ⊂ B) : subsetLt A B := by
  obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp h
  have hdiff : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun hBA => hne (Finset.Subset.antisymm hsub hBA))
  obtain ⟨x, hx⟩ := hdiff
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hsub
  have hw : subsetWeight B = subsetWeight A + subsetWeight (B \ A) := by
    conv_lhs => rw [← hunion]
    exact subsetWeight_union_disjoint hdisj
  have hpos : 0 < subsetWeight (B \ A) := by
    have hle : 2 ^ x.val ≤ subsetWeight (B \ A) :=
      Finset.single_le_sum (f := fun i : Fin m => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hx
    have h2 : 0 < 2 ^ x.val := Nat.pos_of_ne_zero (by positivity)
    omega
  unfold subsetLt
  omega

/-- If `k ∈ B \ A` dominates all elements where `A` and `B` differ, then `A ≺ B`. -/
theorem subsetLt_of_max_diff {m : Nat} {A B : Finset (Fin m)} (k : Fin m)
    (hkB : k ∈ B) (hkA : k ∉ A) (hdom : ∀ j : Fin m, k < j → (j ∈ A ↔ j ∈ B)) :
    subsetLt A B := by
  classical
  let hiA := A.filter (fun j => k < j)
  let hiB := B.filter (fun j => k < j)
  let loA := A.filter (fun j => ¬ k < j)
  let loB := B.filter (fun j => ¬ k < j)
  have hhi : hiA = hiB := by
    ext j
    simp only [hiA, hiB, Finset.mem_filter]
    constructor
    · rintro ⟨hjA, hkj⟩; exact ⟨(hdom j hkj).mp hjA, hkj⟩
    · rintro ⟨hjB, hkj⟩; exact ⟨(hdom j hkj).mpr hjB, hkj⟩
  have hsplitA : subsetWeight A = subsetWeight hiA + subsetWeight loA := by
    unfold subsetWeight
    rw [← Finset.sum_filter_add_sum_filter_not A (fun j => k < j)]
  have hsplitB : subsetWeight B = subsetWeight hiB + subsetWeight loB := by
    unfold subsetWeight
    rw [← Finset.sum_filter_add_sum_filter_not B (fun j => k < j)]
  have hloA_lt : subsetWeight loA < 2 ^ k.val := by
    refine sum_two_pow_lt_of_lt loA k.val fun j hj => ?_
    obtain ⟨hjA, hle⟩ := Finset.mem_filter.mp hj
    have hne : j ≠ k := fun h => hkA (h ▸ hjA)
    have hle' : j.val ≤ k.val := Nat.le_of_not_lt hle
    exact Nat.lt_of_le_of_ne hle' (fun h => hne (Fin.ext h))
  have hk_loB : k ∈ loB := Finset.mem_filter.mpr ⟨hkB, lt_irrefl k⟩
  have hloB_ge : 2 ^ k.val ≤ subsetWeight loB :=
    Finset.single_le_sum (f := fun i : Fin m => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hk_loB
  unfold subsetLt
  rw [hsplitA, hsplitB, hhi]
  omega

/-- Exact max-symmetric-difference characterization of `subsetLt` (*CCC '25* §2.3):
`A ≺ B` iff there exists `k ∈ B \ A` such that `A` and `B` agree on all indices `j > k`. -/
theorem subsetLt_iff_max_symmDiff {m : Nat} (A B : Finset (Fin m)) :
    subsetLt A B ↔ ∃ k : Fin m, k ∈ B ∧ k ∉ A ∧ ∀ j : Fin m, k < j → (j ∈ A ↔ j ∈ B) := by
  classical
  constructor
  · intro hlt
    have hne : A ≠ B := by
      intro h; subst h; exact Nat.lt_irrefl _ hlt
    let D : Finset (Fin m) := (A \ B) ∪ (B \ A)
    have hD : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      ext x
      have hx : x ∉ D := by simp [hempty]
      simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hx
      exact ⟨hx.1, hx.2⟩
    let k := D.max' hD
    have hkD : k ∈ D := Finset.max'_mem D hD
    have hdom : ∀ j : Fin m, k < j → (j ∈ A ↔ j ∈ B) := by
      intro j hkj
      have hjnot : j ∉ D := fun hjD => not_le_of_gt hkj (Finset.le_max' D j hjD)
      simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hjnot
      exact ⟨hjnot.1, hjnot.2⟩
    rcases Finset.mem_union.mp hkD with hkAB | hkBA
    · obtain ⟨hkA, hkB⟩ := Finset.mem_sdiff.mp hkAB
      have hgt : subsetLt B A := subsetLt_of_max_diff k hkA hkB (fun j hkj => (hdom j hkj).symm)
      unfold subsetLt at hlt hgt
      omega
    · obtain ⟨hkB, hkA⟩ := Finset.mem_sdiff.mp hkBA
      exact ⟨k, hkB, hkA, hdom⟩
  · rintro ⟨k, hkB, hkA, hdom⟩
    exact subsetLt_of_max_diff k hkB hkA hdom

/-- Injectivity of `subsetWeight`: distinct subsets have distinct binary weights. -/
theorem subsetWeight_injective {m : Nat} : Function.Injective (@subsetWeight m) := by
  intro A B h
  by_contra hne
  let D : Finset (Fin m) := (A \ B) ∪ (B \ A)
  have hD : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext x
    have hx : x ∉ D := by simp [hempty]
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hx
    exact ⟨hx.1, hx.2⟩
  let k := D.max' hD
  have hkD : k ∈ D := Finset.max'_mem D hD
  have hdom : ∀ j : Fin m, k < j → (j ∈ A ↔ j ∈ B) := by
    intro j hkj
    have hjnot : j ∉ D := fun hjD => not_le_of_gt hkj (Finset.le_max' D j hjD)
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hjnot
    exact ⟨hjnot.1, hjnot.2⟩
  rcases Finset.mem_union.mp hkD with hkAB | hkBA
  · obtain ⟨hkA, hkB⟩ := Finset.mem_sdiff.mp hkAB
    have hlt := subsetLt_of_max_diff k hkA hkB (fun j hkj => (hdom j hkj).symm)
    unfold subsetLt at hlt
    omega
  · obtain ⟨hkB, hkA⟩ := Finset.mem_sdiff.mp hkBA
    have hlt := subsetLt_of_max_diff k hkB hkA hdom
    unfold subsetLt at hlt
    omega

/-- Antisymmetry of `subsetLe`. -/
theorem subsetLe_antisymm {m : Nat} {A B : Finset (Fin m)} (h1 : subsetLe A B) (h2 : subsetLe B A) :
    A = B :=
  subsetWeight_injective (Nat.le_antisymm h1 h2)

/-- Swapping a smaller element `j ∈ A` for a larger fresh element `t ∉ A` (`j < t`) strictly
increases the binary order `A ≺ insert t (A.erase j)`. -/
theorem subsetLt_insert_erase {m : Nat} {A : Finset (Fin m)} {j t : Fin m}
    (ht : t ∉ A) (hjt : j < t) :
    subsetLt A (insert t (A.erase j)) := by
  refine subsetLt_of_max_diff t (Finset.mem_insert_self t _) ht fun x hxt => ?_
  have hne_t : x ≠ t := ne_of_gt hxt
  have hne_j : x ≠ j := ne_of_gt (lt_trans hjt hxt)
  simp [Finset.mem_insert, Finset.mem_erase, hne_t, hne_j]

/-- Monotonicity of `subsetLe` under taking union with a common set `T`. -/
theorem subsetLe_union_left {m : Nat} (T : Finset (Fin m)) {A B : Finset (Fin m)}
    (hdA : Disjoint T A) (hdB : Disjoint T B) (h : subsetLe A B) :
    subsetLe (T ∪ A) (T ∪ B) := by
  unfold subsetLe at h ⊢
  rw [subsetWeight_union_disjoint hdA, subsetWeight_union_disjoint hdB]
  omega

/-- Every predicate on `Finset (Fin m)` satisfied by at least one set admits a unique `⪯`-maximum. -/
theorem exists_unique_subsetLe_max {m : Nat} (P : Finset (Fin m) → Prop)
    (hne : ∃ A : Finset (Fin m), P A) :
    ∃! M : Finset (Fin m), P M ∧ ∀ A : Finset (Fin m), P A → subsetLe A M := by
  classical
  let S : Finset (Finset (Fin m)) := Finset.univ.filter P
  have hS : S.Nonempty := by
    obtain ⟨A, hA⟩ := hne
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S subsetWeight hS
  have hPM : P M := (Finset.mem_filter.mp hMS).2
  refine ⟨M, ⟨hPM, fun A hPA => hMmax A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hPA⟩)⟩, ?_⟩
  rintro M' ⟨hPM', hM'max⟩
  exact subsetLe_antisymm (hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hPM'⟩))
    (hM'max M hPM)

/-! ## Section 2: Coverable Sets, Welsh–Rado Theorem (Thm 17), Lemma 32, and Theorem 18 -/

section CoverableTheory

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A subset of block indices `A : Finset (Fin m)` is *coverable* with respect to vector families
`W : Fin m → Set V` if one can choose a linearly independent family `{v i ∈ W i | i ∈ A}`
(*CCC '25* §2.3). -/
def Coverable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : Nat} (W : Fin m → Set V) (A : Finset (Fin m)) : Prop :=
  ∃ v : A → V, (∀ i : A, v i ∈ W i.1) ∧ LinearIndependent K v

/-- Combined linear span `U(B) = ⟨⋃ i ∈ B, W i⟩` of vector sets indexed by `B : Finset (Fin m)`. -/
def spanBlocks (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : Nat} (W : Fin m → Set V) (B : Finset (Fin m)) : Submodule K V :=
  ⨆ i ∈ B, Submodule.span K (W i)

/-- The empty index set is trivially coverable. -/
theorem coverable_empty {m : Nat} (W : Fin m → Set V) : Coverable K W ∅ := by
  refine ⟨fun i => (Finset.notMem_empty i.1 i.2).elim, fun i => (Finset.notMem_empty i.1 i.2).elim, ?_⟩
  exact linearIndependent_empty_type

/-- Coverability is downward-closed under subset inclusion. -/
theorem coverable_mono {m : Nat} {W : Fin m → Set V} {A B : Finset (Fin m)}
    (hAB : A ⊆ B) (hB : Coverable K W B) : Coverable K W A := by
  obtain ⟨v, hvW, hvli⟩ := hB
  let f : A → B := fun i => ⟨i.1, hAB i.2⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun x : B => x.1) hab)
  exact ⟨v ∘ f, fun i => hvW (f i), hvli.comp f hf⟩

/-- Every vector in `W i` (`i ∈ B`) belongs to `spanBlocks W B`. -/
theorem mem_spanBlocks_of_mem {m : Nat} {W : Fin m → Set V} {B : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ B) {x : V} (hx : x ∈ W i) : x ∈ spanBlocks K W B :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (Submodule.subset_span hx))

/-- Monotonicity of `spanBlocks` in the index set. -/
theorem spanBlocks_mono {m : Nat} (W : Fin m → Set V) {A B : Finset (Fin m)} (h : A ⊆ B) :
    spanBlocks K W A ≤ spanBlocks K W B :=
  iSup₂_le fun i hi => le_iSup₂_of_le i (h hi) le_rfl

/-- Union distributes over `spanBlocks`: `U(A ∪ B) = U(A) ⊔ U(B)`. -/
theorem spanBlocks_union {m : Nat} (W : Fin m → Set V) (A B : Finset (Fin m)) :
    spanBlocks K W (A ∪ B) = spanBlocks K W A ⊔ spanBlocks K W B := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases Finset.mem_union.mp hi with hiA | hiB
    · exact le_sup_of_le_left (le_iSup₂_of_le i hiA le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i hiB le_rfl)
  · exact sup_le (spanBlocks_mono W Finset.subset_union_left)
      (spanBlocks_mono W Finset.subset_union_right)

/-- Intersection lower bound for `spanBlocks`: `U(A ∩ B) ≤ U(A) ⊓ U(B)`. -/
theorem spanBlocks_inter_le {m : Nat} (W : Fin m → Set V) (A B : Finset (Fin m)) :
    spanBlocks K W (A ∩ B) ≤ spanBlocks K W A ⊓ spanBlocks K W B :=
  le_inf (spanBlocks_mono W Finset.inter_subset_left)
    (spanBlocks_mono W Finset.inter_subset_right)

/-- `spanBlocks W B` equals the span of the union `⋃ i ∈ B, W i`. -/
theorem spanBlocks_eq_span_biUnion {m : Nat} (W : Fin m → Set V) (B : Finset (Fin m)) :
    spanBlocks K W B = Submodule.span K (⋃ i ∈ B, W i) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rw [Submodule.span_le]
    intro x hx
    exact Submodule.subset_span (Set.mem_biUnion hi hx)
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact mem_spanBlocks_of_mem hi hxi

/-- A coverable subset `A` satisfies `|B| ≤ finrank (spanBlocks W B)` for every `B ⊆ A`. -/
theorem coverable_card_le_finrank_spanBlocks [FiniteDimensional K V]
    {m : Nat} {W : Fin m → Set V} {A : Finset (Fin m)} (hA : Coverable K W A) :
    ∀ B ⊆ A, B.card ≤ Module.finrank K (spanBlocks K W B) := by
  intro B hBA
  obtain ⟨v, hvW, hvli⟩ := coverable_mono hBA hA
  let v' : B → spanBlocks K W B := fun i => ⟨v i, mem_spanBlocks_of_mem i.2 (hvW i)⟩
  have hv'li : LinearIndependent K v' :=
    LinearIndependent.of_comp (spanBlocks K W B).subtype hvli
  have hle := hv'li.fintype_card_le_finrank
  simpa using hle

/-- In particular, any coverable set has cardinality at most `finrank K V`. -/
theorem coverable_card_le_finrank [FiniteDimensional K V]
    {m : Nat} {W : Fin m → Set V} {A : Finset (Fin m)} (hA : Coverable K W A) :
    A.card ≤ Module.finrank K V := by
  have h1 := coverable_card_le_finrank_spanBlocks hA A Finset.Subset.rfl
  exact h1.trans (Submodule.finrank_le _)

private theorem exists_finset_subset_same_span [FiniteDimensional K V] (S : Set V) :
    ∃ F : Finset V, (F : Set V) ⊆ S ∧ Submodule.span K (F : Set V) = Submodule.span K S := by
  classical
  have hfg : (Submodule.span K S).FG := IsNoetherian.noetherian (Submodule.span K S)
  obtain ⟨F, hFS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  exact ⟨F, hFS, hspan.symm⟩

private theorem welsh_rado_finset_ind [FiniteDimensional K V] {m : Nat}
    (A : Finset (Fin m)) :
    ∀ (N : Nat) (S : Fin m → Finset V),
      (∑ i ∈ A, (S i).card) ≤ N →
      (∀ B ⊆ A, B.card ≤ Module.finrank K (spanBlocks K (fun i => (S i : Set V)) B)) →
      Coverable K (fun i => (S i : Set V)) A := by
  classical
  intro N
  induction N with
  | zero =>
      intro S hsum hcond
      have hA0 : A = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 := hcond {i} (Finset.singleton_subset_iff.mpr hi)
        have hcard0 : (S i).card = 0 := by
          have hle := Finset.single_le_sum (f := fun j => (S j).card) (fun _ _ => Nat.zero_le _) hi
          omega
        have hSi : S i = ∅ := Finset.card_eq_zero.mp hcard0
        have hbot : spanBlocks K (fun j => (S j : Set V)) {i} = ⊥ := by
          simp [spanBlocks, hSi]
        rw [hbot, finrank_bot] at h1
        simp at h1
      subst hA0
      exact coverable_empty _
  | succ N ih =>
      intro S hsum hcond
      by_cases hgt : ∃ i ∈ A, 2 ≤ (S i).card
      · obtain ⟨i₀, hi₀, hcard2⟩ := hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (S i₀).card)
        let Sx : Fin m → Finset V := fun i => if i = i₀ then (S i₀).erase x else S i
        let Sy : Fin m → Finset V := fun i => if i = i₀ then (S i₀).erase y else S i
        have hsum_drop : ∀ z ∈ S i₀,
            ∑ i ∈ A, (if i = i₀ then (S i₀).erase z else S i).card ≤ N := by
          intro z hz
          have hsplit := Finset.add_sum_erase A (fun i => (S i).card) hi₀
          have hsplit' := Finset.add_sum_erase A
            (fun i => (if i = i₀ then (S i₀).erase z else S i).card) hi₀
          have hrest : ∑ i ∈ A.erase i₀, (if i = i₀ then (S i₀).erase z else S i).card =
              ∑ i ∈ A.erase i₀, (S i).card := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [hne]
          have hcz : ((S i₀).erase z).card + 1 = (S i₀).card := Finset.card_erase_add_one hz
          simp only [↓reduceIte] at hsplit'
          omega
        by_cases hRx : ∀ B ⊆ A,
            B.card ≤ Module.finrank K (spanBlocks K (fun i => (Sx i : Set V)) B)
        · obtain ⟨v, hvS, hvli⟩ := ih Sx (hsum_drop x hx) hRx
          refine ⟨v, fun i => ?_, hvli⟩
          have hvi := hvS i
          by_cases h : i.1 = i₀
          · dsimp only [Sx] at hvi
            simp only [h, ↓reduceIte] at hvi
            exact Finset.mem_coe.mpr (h ▸ Finset.erase_subset x (S i₀) (Finset.mem_coe.mp hvi))
          · simpa [Sx, h] using hvi
        · by_cases hRy : ∀ B ⊆ A,
              B.card ≤ Module.finrank K (spanBlocks K (fun i => (Sy i : Set V)) B)
          · obtain ⟨v, hvS, hvli⟩ := ih Sy (hsum_drop y hy) hRy
            refine ⟨v, fun i => ?_, hvli⟩
            have hvi := hvS i
            by_cases h : i.1 = i₀
            · dsimp only [Sy] at hvi
              simp only [h, ↓reduceIte] at hvi
              exact Finset.mem_coe.mpr (h ▸ Finset.erase_subset y (S i₀) (Finset.mem_coe.mp hvi))
            · simpa [Sy, h] using hvi
          · exfalso
            push Not at hRx hRy
            obtain ⟨B₁, hB₁A, hB₁lt⟩ := hRx
            obtain ⟨B₂, hB₂A, hB₂lt⟩ := hRy
            have hi₀B₁ : i₀ ∈ B₁ := by
              by_contra hnot
              have heq : spanBlocks K (fun i => (Sx i : Set V)) B₁ =
                  spanBlocks K (fun i => (S i : Set V)) B₁ := by
                unfold spanBlocks
                refine iSup_congr fun i => iSup_congr fun hi => ?_
                have hne : i ≠ i₀ := fun h => hnot (h ▸ hi)
                simp [Sx, hne]
              rw [heq] at hB₁lt
              exact not_lt_of_ge (hcond B₁ hB₁A) hB₁lt
            have hi₀B₂ : i₀ ∈ B₂ := by
              by_contra hnot
              have heq : spanBlocks K (fun i => (Sy i : Set V)) B₂ =
                  spanBlocks K (fun i => (S i : Set V)) B₂ := by
                unfold spanBlocks
                refine iSup_congr fun i => iSup_congr fun hi => ?_
                have hne : i ≠ i₀ := fun h => hnot (h ▸ hi)
                simp [Sy, hne]
              rw [heq] at hB₂lt
              exact not_lt_of_ge (hcond B₂ hB₂A) hB₂lt
            let Ux := spanBlocks K (fun i => (Sx i : Set V)) B₁
            let Uy := spanBlocks K (fun i => (Sy i : Set V)) B₂
            have hsup : spanBlocks K (fun i => (S i : Set V)) (B₁ ∪ B₂) ≤ Ux ⊔ Uy := by
              refine iSup₂_le fun i hi => ?_
              by_cases hii₀ : i = i₀
              · subst hii₀
                rw [Submodule.span_le]
                intro z hz
                by_cases hzx : z = x
                · subst hzx
                  have hzy : z ∈ Sy i := by
                    simp only [Sy, ↓reduceIte, Finset.mem_erase]
                    exact ⟨hxy, hz⟩
                  exact Submodule.mem_sup_right (mem_spanBlocks_of_mem hi₀B₂ hzy)
                · have hzx' : z ∈ Sx i := by
                    simp only [Sx, ↓reduceIte, Finset.mem_erase]
                    exact ⟨hzx, hz⟩
                  exact Submodule.mem_sup_left (mem_spanBlocks_of_mem hi₀B₁ hzx')
              · rcases Finset.mem_union.mp hi with hi1 | hi2
                · rw [Submodule.span_le]
                  intro z hz
                  exact Submodule.mem_sup_left (mem_spanBlocks_of_mem hi1 (by simpa [Sx, hii₀] using hz))
                · rw [Submodule.span_le]
                  intro z hz
                  exact Submodule.mem_sup_right (mem_spanBlocks_of_mem hi2 (by simpa [Sy, hii₀] using hz))
            have hinf : spanBlocks K (fun i => (S i : Set V)) ((B₁ ∩ B₂).erase i₀) ≤
                Ux ⊓ Uy := by
              refine le_inf ?_ ?_
              · refine iSup₂_le fun i hi => ?_
                obtain ⟨hne, hinter⟩ := Finset.mem_erase.mp hi
                have hi1 := (Finset.mem_inter.mp hinter).1
                rw [Submodule.span_le]
                intro z hz
                exact mem_spanBlocks_of_mem hi1 (by simpa [Sx, hne] using hz)
              · refine iSup₂_le fun i hi => ?_
                obtain ⟨hne, hinter⟩ := Finset.mem_erase.mp hi
                have hi2 := (Finset.mem_inter.mp hinter).2
                rw [Submodule.span_le]
                intro z hz
                exact mem_spanBlocks_of_mem hi2 (by simpa [Sy, hne] using hz)
            have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Ux Uy
            have hle_sup := Submodule.finrank_mono hsup
            have hle_inf := Submodule.finrank_mono hinf
            dsimp only [Ux, Uy] at hgrass hle_sup hle_inf
            have hU := hcond (B₁ ∪ B₂) (Finset.union_subset hB₁A hB₂A)
            have hI := hcond ((B₁ ∩ B₂).erase i₀)
              ((Finset.erase_subset _ _).trans (Finset.inter_subset_left.trans hB₁A))
            have hcard_ui := Finset.card_union_add_card_inter B₁ B₂
            have hcard_er : ((B₁ ∩ B₂).erase i₀).card + 1 = (B₁ ∩ B₂).card :=
              Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hi₀B₁, hi₀B₂⟩)
            omega
      · push Not at hgt
        have hcard1 : ∀ i ∈ A, (S i).card = 1 := by
          intro i hi
          have hle1 : (S i).card ≤ 1 := Nat.lt_succ_iff.mp (hgt i hi)
          have hge1 : 1 ≤ (S i).card := by
            by_contra h0
            have hSi : S i = ∅ := Finset.card_eq_zero.mp (by omega)
            have h1 := hcond {i} (Finset.singleton_subset_iff.mpr hi)
            have hbot : spanBlocks K (fun j => (S j : Set V)) {i} = ⊥ := by
              simp [spanBlocks, hSi]
            rw [hbot, finrank_bot] at h1
            simp at h1
          omega
        have hex : ∀ i : A, ∃ x : V, S i.1 = {x} := fun i => Finset.card_eq_one.mp (hcard1 i.1 i.2)
        choose v hv using hex
        have hv_mem : ∀ i : A, v i ∈ (S i.1 : Set V) := fun i => by
          rw [hv i]; simp
        have hspan_eq : spanBlocks K (fun i => (S i : Set V)) A =
            Submodule.span K (Set.range v) := by
          apply le_antisymm
          · refine iSup₂_le fun i hi => ?_
            dsimp only
            rw [hv ⟨i, hi⟩, Finset.coe_singleton, Submodule.span_le]
            rintro x rfl
            exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact mem_spanBlocks_of_mem i.2 (hv_mem i)
        have hrank : A.card ≤ Module.finrank K (Submodule.span K (Set.range v)) := by
          rw [← hspan_eq]
          exact hcond A Finset.Subset.rfl
        have hvli : LinearIndependent K v :=
          linearIndependent_iff_card_le_finrank_span.mpr (by rwa [Fintype.card_coe])
        exact ⟨v, hv_mem, hvli⟩

/-- **Welsh–Rado Transversal Theorem (*CCC '25* Theorem 17; Welsh 1971):**
Over any field `K` and finite-dimensional vector space `V`, a subset `A : Finset (Fin m)` is
coverable with respect to vector sets `W : Fin m → Set V` if and only if every `B ⊆ A` satisfies
`B.card ≤ finrank K (spanBlocks W B)`. -/
theorem welsh_rado_coverable_iff [FiniteDimensional K V] {m : Nat}
    (W : Fin m → Set V) (A : Finset (Fin m)) :
    Coverable K W A ↔ ∀ B ⊆ A, B.card ≤ Module.finrank K (spanBlocks K W B) := by
  constructor
  · exact coverable_card_le_finrank_spanBlocks
  · intro hcond
    have hfin : ∀ i : Fin m, ∃ F : Finset V, (F : Set V) ⊆ W i ∧
        Submodule.span K (F : Set V) = Submodule.span K (W i) :=
      fun i => exists_finset_subset_same_span (W i)
    choose S hSW hSspan using hfin
    have hspanB : ∀ B : Finset (Fin m),
        spanBlocks K (fun i => (S i : Set V)) B = spanBlocks K W B := by
      intro B
      unfold spanBlocks
      exact iSup_congr fun i => iSup_congr fun _ => hSspan i
    have hcondS : ∀ B ⊆ A,
        B.card ≤ Module.finrank K (spanBlocks K (fun i => (S i : Set V)) B) := by
      intro B hBA
      rw [hspanB B]
      exact hcond B hBA
    obtain ⟨v, hvS, hvli⟩ := welsh_rado_finset_ind A (∑ i ∈ A, (S i).card) S le_rfl hcondS
    exact ⟨v, fun i => hSW i.1 (hvS i), hvli⟩

private theorem lemma32_extract_tight [FiniteDimensional K V] {m : Nat}
    (W : Fin m → Set V) (J : Finset (Fin m)) (u ℓ : Fin m)
    (_huJ : u ∉ J) (_hℓJ : ℓ ∉ J) (huℓ : u ≠ ℓ)
    (hJℓ : Coverable K W (insert ℓ J))
    (hcov_u : Coverable K W (insert u J))
    (hnot_u : ¬ Coverable K W (insert ℓ (insert u J))) :
    ∃ A' : Finset (Fin m), A' ⊆ J ∧
      Module.finrank K (spanBlocks K W (insert ℓ A')) = A'.card + 1 ∧
      spanBlocks K W {u} ≤ spanBlocks K W (insert ℓ A') := by
  classical
  rw [welsh_rado_coverable_iff] at hnot_u
  push Not at hnot_u
  obtain ⟨A, hAsub, hAlt⟩ := hnot_u
  have hℓA : ℓ ∈ A := by
    by_contra hnot
    have hsub : A ⊆ insert u J := fun x hx => by
      have hx' := hAsub hx
      rcases Finset.mem_insert.mp hx' with rfl | hrest
      · exact absurd hx hnot
      · exact hrest
    have hge := (welsh_rado_coverable_iff W (insert u J)).mp hcov_u A hsub
    omega
  have huA : u ∈ A := by
    by_contra hnot
    have hsub : A ⊆ insert ℓ J := fun x hx => by
      have hx' := hAsub hx
      rcases Finset.mem_insert.mp hx' with rfl | hrest
      · exact Finset.mem_insert_self x J
      · rcases Finset.mem_insert.mp hrest with rfl | hxJ
        · exact absurd hx hnot
        · exact Finset.mem_insert_of_mem hxJ
    have hge := (welsh_rado_coverable_iff W (insert ℓ J)).mp hJℓ A hsub
    omega
  let A' := (A.erase ℓ).erase u
  have hA'J : A' ⊆ J := fun x hx => by
    obtain ⟨hxu, hx1⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxℓ, hxA⟩ := Finset.mem_erase.mp hx1
    rcases Finset.mem_insert.mp (hAsub hxA) with rfl | hrest
    · exact absurd rfl hxℓ
    · rcases Finset.mem_insert.mp hrest with rfl | hxJ
      · exact absurd rfl hxu
      · exact hxJ
  have hℓ_not_A' : ℓ ∉ A' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hu_not_A' : u ∉ A' := fun h => (Finset.mem_erase.mp h).1 rfl
  have hAeq : A = insert ℓ (insert u A') := by
    ext x
    simp only [A', Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxℓ : x = ℓ
      · exact Or.inl hxℓ
      · by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · exact Or.inr (Or.inr ⟨hxu, hxℓ, hx⟩)
    · rintro (rfl | rfl | ⟨_, _, hx⟩)
      · exact hℓA
      · exact huA
      · exact hx
  have hcardA : A.card = A'.card + 2 := by
    have h1 : ℓ ∉ insert u A' := fun h => by
      rcases Finset.mem_insert.mp h with h2 | h2
      · exact huℓ h2.symm
      · exact hℓ_not_A' h2
    rw [hAeq, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hu_not_A']
  have hge_ℓ : A'.card + 1 ≤ Module.finrank K (spanBlocks K W (insert ℓ A')) := by
    have hsub : insert ℓ A' ⊆ insert ℓ J := Finset.insert_subset_insert ℓ hA'J
    have hc := (welsh_rado_coverable_iff W (insert ℓ J)).mp hJℓ (insert ℓ A') hsub
    rwa [Finset.card_insert_of_notMem hℓ_not_A'] at hc
  have hsub_ℓ : spanBlocks K W (insert ℓ A') ≤ spanBlocks K W A := by
    refine spanBlocks_mono W fun x hx => ?_
    rw [hAeq]
    rcases Finset.mem_insert.mp hx with rfl | hxA'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxA')
  have hle_ℓ := Submodule.finrank_mono hsub_ℓ
  have hfin_eq : Module.finrank K (spanBlocks K W (insert ℓ A')) =
      Module.finrank K (spanBlocks K W A) := by omega
  have hsub_eq : spanBlocks K W (insert ℓ A') = spanBlocks K W A :=
    Submodule.eq_of_le_of_finrank_eq hsub_ℓ hfin_eq
  have hu_le : spanBlocks K W {u} ≤ spanBlocks K W (insert ℓ A') := by
    rw [hsub_eq]
    exact spanBlocks_mono W (Finset.singleton_subset_iff.mpr huA)
  exact ⟨A', hA'J, by omega, hu_le⟩

/-- **`Lemma 32` (*CCC '25* §2.5, with verified errata fixed):**
If `J ⊆ Fin m` and `t, t', ℓ ∉ J` are pairwise distinct such that `J ∪ {ℓ}` is coverable while
neither `J ∪ {ℓ, t}` nor `J ∪ {ℓ, t'}` is coverable, then `J ∪ {t, t'}` is not coverable.
Uses `B' ⊆ J` and Grassmann submodularity `≤` (correcting the printed `=` and `[m] \ {ℓ, t'}`
typos in *CCC '25* p. 8:16). -/
theorem ei25_lemma32_coverable_exclusion [FiniteDimensional K V] {m : Nat}
    (W : Fin m → Set V) (J : Finset (Fin m)) (t t' ℓ : Fin m)
    (htJ : t ∉ J) (ht'J : t' ∉ J) (hℓJ : ℓ ∉ J)
    (htt' : t ≠ t') (htℓ : t ≠ ℓ) (ht'ℓ : t' ≠ ℓ)
    (hJℓ : Coverable K W (insert ℓ J))
    (hnot_t : ¬ Coverable K W (insert ℓ (insert t J)))
    (hnot_t' : ¬ Coverable K W (insert ℓ (insert t' J))) :
    ¬ Coverable K W (insert t (insert t' J)) := by
  classical
  intro hcov_tt'
  have hcov_t : Coverable K W (insert t J) :=
    coverable_mono (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxJ)) hcov_tt'
  have hcov_t' : Coverable K W (insert t' J) :=
    coverable_mono (fun x hx => Finset.mem_insert_of_mem hx) hcov_tt'
  obtain ⟨A', hA'J, hdimA', ht_le⟩ := lemma32_extract_tight W J t ℓ htJ hℓJ htℓ hJℓ hcov_t hnot_t
  obtain ⟨B', hB'J, hdimB', ht'_le⟩ := lemma32_extract_tight W J t' ℓ ht'J hℓJ ht'ℓ hJℓ hcov_t' hnot_t'
  have hℓ_not_A' : ℓ ∉ A' := fun h => hℓJ (hA'J h)
  have hℓ_not_AB : ℓ ∉ A' ∩ B' := fun h => hℓ_not_A' (Finset.mem_inter.mp h).1
  have ht_not_AB : t ∉ A' ∪ B' := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact htJ (hA'J h1)
    · exact htJ (hB'J h2)
  have ht'_not_AB : t' ∉ A' ∪ B' := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact ht'J (hA'J h1)
    · exact ht'J (hB'J h2)
  have ht_not_ins : t ∉ insert t' (A' ∪ B') := fun h => by
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact htt' h1
    · exact ht_not_AB h1
  have hlb : (A' ∪ B').card + 2 ≤
      Module.finrank K (spanBlocks K W (insert t (insert t' (A' ∪ B')))) := by
    have hsub : insert t (insert t' (A' ∪ B')) ⊆ insert t (insert t' J) :=
      Finset.insert_subset_insert t (Finset.insert_subset_insert t' (Finset.union_subset hA'J hB'J))
    have hc := (welsh_rado_coverable_iff W (insert t (insert t' J))).mp hcov_tt' _ hsub
    rw [Finset.card_insert_of_notMem ht_not_ins, Finset.card_insert_of_notMem ht'_not_AB] at hc
    exact hc
  have hcontain : spanBlocks K W (insert t (insert t' (A' ∪ B'))) ≤
      spanBlocks K W (insert ℓ (A' ∪ B')) := by
    refine iSup₂_le fun i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · exact (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl).trans
        (ht_le.trans (spanBlocks_mono W (Finset.insert_subset_insert ℓ Finset.subset_union_left)))
    · rcases Finset.mem_insert.mp hi1 with rfl | hi2
      · exact (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl).trans
          (ht'_le.trans (spanBlocks_mono W (Finset.insert_subset_insert ℓ Finset.subset_union_right)))
      · exact le_iSup₂_of_le i (Finset.mem_insert_of_mem hi2) le_rfl
  have hle1 : Module.finrank K (spanBlocks K W (insert t (insert t' (A' ∪ B')))) ≤
      Module.finrank K (spanBlocks K W (insert ℓ (A' ∪ B'))) :=
    Submodule.finrank_mono hcontain
  have hunion_eq : insert ℓ (A' ∪ B') = insert ℓ A' ∪ insert ℓ B' := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  have hinter_eq : insert ℓ (A' ∩ B') = insert ℓ A' ∩ insert ℓ B' := by
    ext x; simp only [Finset.mem_insert, Finset.mem_inter]; tauto
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (spanBlocks K W (insert ℓ A')) (spanBlocks K W (insert ℓ B'))
  rw [← spanBlocks_union, ← hunion_eq] at hgrass
  have hinf_ge : Module.finrank K (spanBlocks K W (insert ℓ (A' ∩ B'))) ≤
      Module.finrank K ↥(spanBlocks K W (insert ℓ A') ⊓
        spanBlocks K W (insert ℓ B')) := by
    rw [hinter_eq]
    exact Submodule.finrank_mono (spanBlocks_inter_le W (insert ℓ A') (insert ℓ B'))
  have hcov_inter : (A' ∩ B').card + 1 ≤
      Module.finrank K (spanBlocks K W (insert ℓ (A' ∩ B'))) := by
    have hsub : insert ℓ (A' ∩ B') ⊆ insert ℓ J :=
      Finset.insert_subset_insert ℓ (Finset.inter_subset_left.trans hA'J)
    have hc := (welsh_rado_coverable_iff W (insert ℓ J)).mp hJℓ _ hsub
    rwa [Finset.card_insert_of_notMem hℓ_not_AB] at hc
  have hcard_ui := Finset.card_union_add_card_inter A' B'
  omega

/-- **Erratum Witness for *CCC '25* Lemma 32 (L944):**
Over `𝔽₂²`, setting `W 0 = {e₁}`, `W 1 = {e₂}`, `W 2 = {e₁ + e₂}` yields
`finrank U({0, 1, 2}) = 2 < 3 = finrank U({0, 2}) + finrank U({1, 2}) - finrank U({2})`,
witnessing that the printed `=` in *CCC '25* Lemma 32 (p. 8:16) is strictly false and must be `≤`. -/
theorem ei25_lemma32_strict_ineq_witness :
    let e1 : Fin 2 → ZMod 2 := ![1, 0]
    let e2 : Fin 2 → ZMod 2 := ![0, 1]
    let e12 : Fin 2 → ZMod 2 := ![1, 1]
    let W : Fin 3 → Set (Fin 2 → ZMod 2) := ![{e1}, {e2}, {e12}]
    let A' : Finset (Fin 3) := {0}
    let B' : Finset (Fin 3) := {1}
    let ℓ : Fin 3 := 2
    Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∪ B'))) = 2 ∧
    Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ A')) = 2 ∧
    Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ B')) = 2 ∧
    Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∩ B'))) = 1 ∧
    Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∪ B'))) <
      Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ A')) +
      Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ B')) -
      Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∩ B'))) := by
  intro e1 e2 e12 W A' B' ℓ
  have hz2_add : ∀ a : ZMod 2, a + a = 0 := by decide
  have htop_dim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := by simp
  have h12_span : Submodule.span (ZMod 2) ({e1, e12} : Set (Fin 2 → ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • e1 + v 1 • (e1 + e12) := by
      ext i
      rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · change v 0 = v 0 * 1 + v 1 * (1 + 1)
        rw [hz2_add 1]; simp
      · change v 1 = v 0 * 0 + v 1 * (0 + 1)
        simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)))
  have h23_span : Submodule.span (ZMod 2) ({e2, e12} : Set (Fin 2 → ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 1 • e2 + v 0 • (e2 + e12) := by
      ext i
      rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · change v 0 = v 1 * 0 + v 0 * (0 + 1)
        simp
      · change v 1 = v 1 * 1 + v 0 * (1 + 1)
        rw [hz2_add 1]; simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)))
  have hA' : spanBlocks (ZMod 2) W (insert ℓ A') = ⊤ := by
    rw [eq_top_iff, ← h12_span, Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact mem_spanBlocks_of_mem (by decide : (0 : Fin 3) ∈ insert ℓ A') (by simp [W])
    · exact mem_spanBlocks_of_mem (by decide : (2 : Fin 3) ∈ insert ℓ A') (by simp [W])
  have hB' : spanBlocks (ZMod 2) W (insert ℓ B') = ⊤ := by
    rw [eq_top_iff, ← h23_span, Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact mem_spanBlocks_of_mem (by decide : (1 : Fin 3) ∈ insert ℓ B') (by simp [W])
    · exact mem_spanBlocks_of_mem (by decide : (2 : Fin 3) ∈ insert ℓ B') (by simp [W])
  have hAB : spanBlocks (ZMod 2) W (insert ℓ (A' ∪ B')) = ⊤ := by
    rw [eq_top_iff, ← hA']
    exact spanBlocks_mono W (Finset.insert_subset_insert ℓ Finset.subset_union_left)
  have hinter_set : insert ℓ (A' ∩ B') = {ℓ} := by decide
  have hI : spanBlocks (ZMod 2) W (insert ℓ (A' ∩ B')) = Submodule.span (ZMod 2) {e12} := by
    rw [hinter_set, spanBlocks_eq_span_biUnion]
    congr 1; ext x; simp [W, ℓ]
  have he12_ne : e12 ≠ 0 := by
    intro h
    have h0 : e12 0 = 0 := congrFun h 0
    simp [e12] at h0
  have hdA' : Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ A')) = 2 := by
    rw [hA', finrank_top, htop_dim]
  have hdB' : Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ B')) = 2 := by
    rw [hB', finrank_top, htop_dim]
  have hdAB : Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∪ B'))) = 2 := by
    rw [hAB, finrank_top, htop_dim]
  have hdI : Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W (insert ℓ (A' ∩ B'))) = 1 := by
    rw [hI, finrank_span_singleton he12_ne]
  refine ⟨hdAB, hdA', hdB', hdI, by omega⟩

private theorem linearIndependent_of_span_finrank_ge {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι] (f : ι → V)
    (h : Fintype.card ι ≤ Module.finrank K (Submodule.span K (Set.range f))) :
    LinearIndependent K f :=
  linearIndependent_iff_card_le_finrank_span.mpr h

private theorem claim29_step {L' L : Type*} [AddCommGroup L'] [Module K L'] [FiniteDimensional K L']
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    (π : L' →ₗ[K] L) {m : Nat} (W' : Fin m → Set L')
    (S T : Finset (Fin m))
    (hSmax : ∀ A : Finset (Fin m), Coverable K (fun i => π '' W' i) A → subsetLe A S)
    (u' : T → L') (hu'W : ∀ i : T, u' i ∈ W' i.1) (hu'li : LinearIndependent K u')
    (v' : S → L') (hv'W : ∀ i : S, v' i ∈ W' i.1) (hvli : LinearIndependent K (π ∘ v'))
    (t : Fin m) (htT : t ∈ T) (htS : t ∉ S)
    (hdom : ∀ j : Fin m, t < j → (j ∈ S ↔ j ∈ T)) :
    Coverable K W' (insert t S) := by
  classical
  let A : Finset (Fin m) := insert t S
  have hcardA : A.card = S.card + 1 := Finset.card_insert_of_notMem htS
  have hgt_in_T : ∀ i : Fin m, i ∈ S → t < i → i ∈ T := fun i hiS hti => (hdom i hti).mp hiS
  have hdep_find : ∀ (w' : A → L'),
      (∀ i : A, w' i ∈ W' i.1) →
      (∀ i : A, i.1 = t → w' i = u' ⟨t, htT⟩) →
      S.card ≤ Module.finrank K (Submodule.span K (Set.range (π ∘ w'))) →
      ¬ LinearIndependent K w' →
      ∃ k : A, ∃ hkS : k.1 ∈ S, ∃ htk : t < k.1,
        w' k ≠ u' ⟨k.1, hgt_in_T k.1 hkS htk⟩ ∧
        S.card ≤ Module.finrank K (Submodule.span K (Set.range
          (fun j : (A.erase k.1) => π (w' ⟨j.1, Finset.erase_subset _ _ j.2⟩)))) := by
    intro w' hw'W hw't hrank hdep
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hsum0, i_nz, hi_nz⟩ := hdep
    let I : Finset A := Finset.univ.filter (fun i => c i ≠ 0)
    have hsumI : ∑ i ∈ I, c i • w' i = 0 := by
      rw [← hsum0]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      simp [hx]
    have hspan_drop : ∀ i ∈ I, S.card ≤ Module.finrank K (Submodule.span K (Set.range
        (fun j : (A.erase i.1) => π (w' ⟨j.1, Finset.erase_subset _ _ j.2⟩)))) := by
      intro i hiI
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hiI).2
      have hpi_sum : ∑ j ∈ I, c j • π (w' j) = 0 := by
        have hmap := congrArg π hsumI
        rw [map_sum, map_zero] at hmap
        simpa only [map_smul] using hmap
      have hspan_le : Submodule.span K (Set.range (π ∘ w')) ≤
          Submodule.span K (Set.range (fun j : (A.erase i.1) =>
            π (w' ⟨j.1, Finset.erase_subset _ _ j.2⟩))) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji
          have hadd := Finset.add_sum_erase I (fun j => c j • π (w' j)) hiI
          rw [hpi_sum] at hadd
          have hci_eq : π (w' j) = -(c j)⁻¹ • ∑ k ∈ I.erase j, c k • π (w' k) := by
            have h1 : c j • π (w' j) = - ∑ k ∈ I.erase j, c k • π (w' k) :=
              eq_neg_of_add_eq_zero_left hadd
            calc
              π (w' j) = (c j)⁻¹ • (c j • π (w' j)) := by
                rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
              _ = -(c j)⁻¹ • ∑ k ∈ I.erase j, c k • π (w' k) := by
                rw [h1, smul_neg, neg_smul]
          rw [Function.comp_apply, hci_eq]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          have hne : k.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
          exact ⟨⟨k.1, Finset.mem_erase.mpr ⟨hne, k.2⟩⟩, rfl⟩
        · refine Submodule.subset_span ?_
          have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨hne, j.2⟩⟩, rfl⟩
      exact hrank.trans (Submodule.finrank_mono hspan_le)
    have hall_ge_t : ∀ i ∈ I, t ≤ i.1 := by
      intro i hiI
      by_contra hlt
      push Not at hlt
      have hcard_er : Fintype.card (A.erase i.1) = S.card := by
        rw [Fintype.card_coe]; have := Finset.card_erase_add_one i.2; omega
      have hli_er := linearIndependent_of_span_finrank_ge
        (fun j : (A.erase i.1) => π (w' ⟨j.1, Finset.erase_subset _ _ j.2⟩))
        (by rw [hcard_er]; exact hspan_drop i hiI)
      have hcov_er : Coverable K (fun j => π '' W' j) (A.erase i.1) :=
        ⟨_, fun j => ⟨w' ⟨j.1, Finset.erase_subset _ _ j.2⟩,
          hw'W ⟨j.1, Finset.erase_subset _ _ j.2⟩, rfl⟩, hli_er⟩
      have hleS := hSmax (A.erase i.1) hcov_er
      have hA_er : A.erase i.1 = insert t (S.erase i.1) := by
        ext x
        simp only [A, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxne, rfl | hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxne, hxS⟩
        · rintro (rfl | ⟨hxne, hxS⟩)
          · exact ⟨ne_of_gt hlt, Or.inl rfl⟩
          · exact ⟨hxne, Or.inr hxS⟩
      rw [hA_er] at hleS
      have hlt_strict := subsetLt_insert_erase (A := S) htS hlt
      unfold subsetLe at hleS
      unfold subsetLt at hlt_strict
      omega
    have hex_ne : ∃ k ∈ I, ∃ hkS : k.1 ∈ S, ∃ htk : t < k.1,
        w' k ≠ u' ⟨k.1, hgt_in_T k.1 hkS htk⟩ := by
      by_contra hall_eq
      push Not at hall_eq
      have hmemT : ∀ i ∈ I, i.1 ∈ T := fun i hiI => by
        have hge := hall_ge_t i hiI
        by_cases hit : i.1 = t
        · exact hit ▸ htT
        · have hiS : i.1 ∈ S := (Finset.mem_insert.mp i.2).resolve_left hit
          exact hgt_in_T i.1 hiS (lt_of_le_of_ne hge (Ne.symm hit))
      have heq_u' : ∀ i (hiI : i ∈ I), w' i = u' ⟨i.1, hmemT i hiI⟩ := fun i hiI => by
        have hge := hall_ge_t i hiI
        by_cases hit : i.1 = t
        · rw [hw't i hit]; congr 1; exact Subtype.ext hit.symm
        · have hiS : i.1 ∈ S := (Finset.mem_insert.mp i.2).resolve_left hit
          exact hall_eq i hiI hiS (lt_of_le_of_ne hge (Ne.symm hit))
      let d : T → K := fun j => if h : j.1 ∈ A then c ⟨j.1, h⟩ else 0
      let JT : Finset T := Finset.univ.filter (fun j : T => ∃ h : j.1 ∈ A, (⟨j.1, h⟩ : A) ∈ I)
      have hsum_JT : ∑ j : T, d j • u' j = ∑ j ∈ JT, d j • u' j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ JT) fun j _ hj => ?_
        simp only [JT, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hj
        by_cases hA : j.1 ∈ A
        · have hnotI := hj hA
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotI
          simp [d, hA, hnotI]
        · simp [d, hA]
      have hsum_eq : ∑ j ∈ JT, d j • u' j = ∑ i ∈ I, c i • w' i := by
        refine Finset.sum_nbij'
          (fun j : T => if h : j.1 ∈ A then (⟨j.1, h⟩ : A) else ⟨t, Finset.mem_insert_self t S⟩)
          (fun i : A => if h : i.1 ∈ T then (⟨i.1, h⟩ : T) else ⟨t, htT⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨hA, hI⟩ := (Finset.mem_filter.mp hj).2
          simpa [hA] using hI
        · intro i hi
          have hiT := hmemT i hi
          simp only [JT, hiT, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i.2, hi⟩
        · intro j hj
          obtain ⟨hA, _⟩ := (Finset.mem_filter.mp hj).2
          simp [hA, j.2]
        · intro i hi
          have hiT := hmemT i hi
          simp [hiT, i.2]
        · intro j hj
          obtain ⟨hA, hI⟩ := (Finset.mem_filter.mp hj).2
          simp only [d, hA, ↓reduceDIte]
          congr 1
          exact (heq_u' ⟨j.1, hA⟩ hI).symm
      have hsum_d : ∑ j : T, d j • u' j = 0 := by rw [hsum_JT, hsum_eq, hsumI]
      have hi_in_I : i_nz ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nz⟩
      have hd_zero := Fintype.linearIndependent_iff.mp hu'li d hsum_d ⟨i_nz.1, hmemT i_nz hi_in_I⟩
      simp only [d, i_nz.2, ↓reduceDIte] at hd_zero
      exact hi_nz hd_zero
    obtain ⟨k, hkI, hkS, htk, hkne⟩ := hex_ne
    exact ⟨k, hkS, htk, hkne, hspan_drop k hkI⟩
  -- Induction on mismatch count `cnt`
  have hind : ∀ (cnt : Nat) (w' : A → L'),
      (∀ i : A, w' i ∈ W' i.1) →
      (∀ i : A, i.1 = t → w' i = u' ⟨t, htT⟩) →
      S.card ≤ Module.finrank K (Submodule.span K (Set.range (π ∘ w'))) →
      (A.filter (fun j => ∃ h : j ∈ S, ∃ hti : t < j,
        w' ⟨j, Finset.mem_insert_of_mem h⟩ ≠ u' ⟨j, hgt_in_T j h hti⟩)).card ≤ cnt →
      Coverable K W' A := by
    intro cnt
    induction cnt with
    | zero =>
        intro w' hw'W hw't hrank hcnt
        by_cases hli : LinearIndependent K w'
        · exact ⟨w', hw'W, hli⟩
        · obtain ⟨k, hkS, htk, hkne, _⟩ := hdep_find w' hw'W hw't hrank hli
          have hmem : k.1 ∈ A.filter (fun j => ∃ h : j ∈ S, ∃ hti : t < j,
              w' ⟨j, Finset.mem_insert_of_mem h⟩ ≠ u' ⟨j, hgt_in_T j h hti⟩) :=
            Finset.mem_filter.mpr ⟨k.2, hkS, htk, hkne⟩
          have hpos : 0 < (A.filter _).card := Finset.card_pos.mpr ⟨k.1, hmem⟩
          omega
    | succ cnt ih_cnt =>
        intro w' hw'W hw't hrank hcnt
        by_cases hli : LinearIndependent K w'
        · exact ⟨w', hw'W, hli⟩
        · obtain ⟨k, hkS, htk, hkne, hdrop⟩ := hdep_find w' hw'W hw't hrank hli
          let w'' : A → L' := Function.update w' k (u' ⟨k.1, hgt_in_T k.1 hkS htk⟩)
          have hw''W : ∀ i : A, w'' i ∈ W' i.1 := fun i => by
            dsimp only [w'']
            by_cases hik : i = k
            · subst hik; rw [Function.update_self]; exact hu'W ⟨i.1, hgt_in_T i.1 hkS htk⟩
            · simp [Function.update_of_ne hik, hw'W]
          have hw''t : ∀ i : A, i.1 = t → w'' i = u' ⟨t, htT⟩ := fun i hit => by
            have hik : i ≠ k := fun h => ne_of_lt htk (hit ▸ congrArg Subtype.val h)
            simp [w'', Function.update_of_ne hik, hw't i hit]
          have hrank'' : S.card ≤ Module.finrank K (Submodule.span K (Set.range (π ∘ w''))) := by
            refine hdrop.trans (Submodule.finrank_mono ?_)
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            have hjk : (⟨j.1, Finset.erase_subset _ _ j.2⟩ : A) ≠ k := fun h =>
              (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h)
            refine Submodule.subset_span ⟨⟨j.1, Finset.erase_subset _ _ j.2⟩, ?_⟩
            simp [w'', Function.update_of_ne hjk]
          have hssub : (A.filter (fun j => ∃ h : j ∈ S, ∃ hti : t < j,
              w'' ⟨j, Finset.mem_insert_of_mem h⟩ ≠ u' ⟨j, hgt_in_T j h hti⟩)) ⊂
              (A.filter (fun j => ∃ h : j ∈ S, ∃ hti : t < j,
              w' ⟨j, Finset.mem_insert_of_mem h⟩ ≠ u' ⟨j, hgt_in_T j h hti⟩)) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨k.1, Finset.mem_filter.mpr ⟨k.2, hkS, htk, hkne⟩, ?_⟩
              simp [w'']
            · intro j hj
              obtain ⟨hjA, hjS, htj, hne''⟩ := Finset.mem_filter.mp hj
              refine Finset.mem_filter.mpr ⟨hjA, hjS, htj, ?_⟩
              have hjk : (⟨j, Finset.mem_insert_of_mem hjS⟩ : A) ≠ k := by
                intro heq; apply hne''
                have heq' : j = k.1 := congrArg Subtype.val heq
                subst heq'; simp [w'']
              simpa [w'', Function.update_of_ne hjk] using hne''
          have hlt_card := Finset.card_lt_card hssub
          exact ih_cnt w'' hw''W hw''t hrank'' (by omega)
  let w0 : A → L' := fun i =>
    if h : i.1 = t then u' ⟨t, htT⟩ else v' ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  have hw0W : ∀ i : A, w0 i ∈ W' i.1 := fun i => by
    dsimp only [w0]
    by_cases h : i.1 = t
    · simp only [h, ↓reduceDIte]; exact hu'W ⟨t, htT⟩
    · simp only [h, ↓reduceDIte]; exact hv'W ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  have hw0t : ∀ i : A, i.1 = t → w0 i = u' ⟨t, htT⟩ := fun i h => by simp [w0, h]
  have hrank0 : S.card ≤ Module.finrank K (Submodule.span K (Set.range (π ∘ w0))) := by
    have hsub : Submodule.span K (Set.range (π ∘ v')) ≤
        Submodule.span K (Set.range (π ∘ w0)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hit : i.1 ≠ t := fun h => htS (h ▸ i.2)
      refine Submodule.subset_span ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_⟩
      simp [w0, hit]
    have hcardS : Module.finrank K (Submodule.span K (Set.range (π ∘ v'))) = S.card := by
      rw [finrank_span_eq_card hvli, Fintype.card_coe]
    exact hcardS ▸ Submodule.finrank_mono hsub
  exact hind A.card w0 hw0W hw0t hrank0 (Finset.card_filter_le _ _)

/-- **Theorem 18 (*CCC '25* §2.3 & §2.5 — 1-Codimension Projection Continuity):**
Let `π : L' →ₗ[K] L` be a linear map between finite-dimensional vector spaces with
`finrank K (ker π) ≤ 1`, and let `W' : Fin m → Set L'`, `W i := π '' W' i`.
If `T` is the `⪯`-maximal coverable subset for `W'` and `S` is the `⪯`-maximal coverable subset
for `W`, then `S ⊆ T` and `(T \ S).card ≤ 1`. -/
theorem ei25_theorem18_projection_continuity
    {L' L : Type*} [AddCommGroup L'] [Module K L'] [FiniteDimensional K L']
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    (π : L' →ₗ[K] L) (hker : Module.finrank K (LinearMap.ker π) ≤ 1)
    {m : Nat} (W' : Fin m → Set L')
    (S T : Finset (Fin m))
    (hScov : Coverable K (fun i => π '' W' i) S)
    (hSmax : ∀ A : Finset (Fin m), Coverable K (fun i => π '' W' i) A → subsetLe A S)
    (hTcov : Coverable K W' T)
    (hTmax : ∀ A : Finset (Fin m), Coverable K W' A → subsetLe A T) :
    S ⊆ T ∧ (T \ S).card ≤ 1 := by
  classical
  obtain ⟨v, hvW, hvli⟩ := hScov
  have hv_lift : ∀ i : S, ∃ x ∈ W' i.1, π x = v i := fun i => hvW i
  choose v' hv'W hv'eq using hv_lift
  have hv'comp : (π ∘ v') = v := funext hv'eq
  have hv'li : LinearIndependent K v' := LinearIndependent.of_comp π (by rwa [hv'comp])
  have hScov' : Coverable K W' S := ⟨v', hv'W, hv'li⟩
  have hST_le : subsetLe S T := hTmax S hScov'
  by_cases hST_eq : S = T
  · subst hST_eq; simp
  have hST_lt : subsetLt S T := Nat.lt_of_le_of_ne hST_le (fun h => hST_eq (subsetWeight_injective h))
  obtain ⟨t, htT, htS, hdom⟩ := (subsetLt_iff_max_symmDiff S T).mp hST_lt
  by_cases hT_step : insert t S = T
  · rw [← hT_step]
    refine ⟨Finset.subset_insert t S, ?_⟩
    have hsdiff : insert t S \ S = {t} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxS, hxnot⟩
        · rfl
        · exact absurd hxS hxnot
      · rintro rfl; exact ⟨Or.inl rfl, htS⟩
    rw [hsdiff]; simp
  exfalso
  obtain ⟨u', hu'W, hu'li⟩ := hTcov
  have hcov_tS : Coverable K W' (insert t S) :=
    claim29_step π W' S T hSmax u' hu'W hu'li v' hv'W (by rwa [hv'comp]) t htT htS hdom
  have htS_le : subsetLe (insert t S) T := hTmax (insert t S) hcov_tS
  have htS_lt : subsetLt (insert t S) T :=
    Nat.lt_of_le_of_ne htS_le (fun h => hT_step (subsetWeight_injective h))
  let u : T → L := π ∘ u'
  have hu_dep : ¬ LinearIndependent K u := by
    intro huli
    have hcovT : Coverable K (fun i => π '' W' i) T := ⟨u, fun i => ⟨u' i, hu'W i, rfl⟩, huli⟩
    have hle := hSmax T hcovT
    unfold subsetLe at hle
    unfold subsetLt at hST_lt
    omega
  have hrank_u : Module.finrank K (Submodule.span K (Set.range u)) = T.card - 1 := by
    let U' := Submodule.span K (Set.range u')
    have hdimU' : Module.finrank K U' = T.card := by
      rw [finrank_span_eq_card hu'li, Fintype.card_coe]
    let f : U' →ₗ[K] L := π.comp U'.subtype
    have hrange : LinearMap.range f = Submodule.span K (Set.range u) := by
      apply le_antisymm
      · rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        obtain ⟨c, rfl⟩ := hx
        simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, map_sum, map_smul]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨u' i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
    have hker_f : Module.finrank K (LinearMap.ker f) ≤ 1 := by
      have hinj : Function.Injective (U'.subtype.domRestrict (LinearMap.ker f)) := by
        intro a b hab
        exact Subtype.ext (by simpa using hab)
      have hsub : LinearMap.range (U'.subtype.domRestrict (LinearMap.ker f)) ≤ LinearMap.ker π := by
        rintro _ ⟨⟨⟨x, hx⟩, hfx⟩, rfl⟩
        exact hfx
      have h1 := LinearMap.finrank_range_of_inj hinj
      exact h1.symm.le.trans ((Submodule.finrank_mono hsub).trans hker)
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hdimU'] at hrn
    have hlt : Module.finrank K (Submodule.span K (Set.range u)) < T.card := by
      by_contra hge
      push Not at hge
      exact hu_dep (linearIndependent_of_span_finrank_ge u (by rw [Fintype.card_coe]; exact hge))
    omega
  have hex_ℓ : ∃ ℓ : T, LinearIndependent K
      (fun j : (T.erase ℓ.1) => u ⟨j.1, Finset.erase_subset _ _ j.2⟩) := by
    rw [Fintype.linearIndependent_iff] at hu_dep
    push Not at hu_dep
    obtain ⟨c, hsum0, ℓ, hcℓ⟩ := hu_dep
    refine ⟨ℓ, linearIndependent_of_span_finrank_ge _ ?_⟩
    have hspan_eq : Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range
        (fun j : (T.erase ℓ.1) => u ⟨j.1, Finset.erase_subset _ _ j.2⟩)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hjℓ : j = ℓ
      · subst hjℓ
        have hadd := Finset.add_sum_erase Finset.univ (fun k : T => c k • u k) (Finset.mem_univ j)
        rw [hsum0] at hadd
        have h1 : c j • u j = - ∑ k ∈ Finset.univ.erase j, c k • u k :=
          eq_neg_of_add_eq_zero_left hadd
        have heq : u j = -(c j)⁻¹ • ∑ k ∈ Finset.univ.erase j, c k • u k := by
          calc
            u j = (c j)⁻¹ • (c j • u j) := by rw [smul_smul, inv_mul_cancel₀ hcℓ, one_smul]
            _ = -(c j)⁻¹ • ∑ k ∈ Finset.univ.erase j, c k • u k := by rw [h1, smul_neg, neg_smul]
        rw [heq]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hne : k.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
        exact ⟨⟨k.1, Finset.mem_erase.mpr ⟨hne, k.2⟩⟩, rfl⟩
      · refine Submodule.subset_span ?_
        have hne : j.1 ≠ ℓ.1 := fun h => hjℓ (Subtype.ext h)
        exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨hne, j.2⟩⟩, rfl⟩
    have hcard_er : Fintype.card (T.erase ℓ.1) = T.card - 1 := by
      rw [Fintype.card_coe]; have := Finset.card_erase_add_one ℓ.2; omega
    rw [hcard_er, ← hrank_u]
    exact Submodule.finrank_mono hspan_eq
  obtain ⟨⟨ℓ, hℓT⟩, hli_Tℓ⟩ := hex_ℓ
  have hcov_Tℓ : Coverable K (fun i => π '' W' i) (T.erase ℓ) :=
    ⟨_, fun j => ⟨u' ⟨j.1, Finset.erase_subset _ _ j.2⟩, hu'W ⟨j.1, Finset.erase_subset _ _ j.2⟩, rfl⟩, hli_Tℓ⟩
  have ht_le_ℓ : t ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    have ht_in_er : t ∈ T.erase ℓ := Finset.mem_erase.mpr ⟨ne_of_gt hlt, htT⟩
    have hgt : subsetLt S (T.erase ℓ) := by
      refine subsetLt_of_max_diff t ht_in_er htS fun j hjt => ?_
      have hjℓ : j ≠ ℓ := ne_of_gt (lt_trans hlt hjt)
      simp only [Finset.mem_erase, hjℓ, ne_eq, not_false_eq_true, true_and]
      exact hdom j hjt
    have hle := hSmax (T.erase ℓ) hcov_Tℓ
    unfold subsetLe at hle
    unfold subsetLt at hgt
    omega
  obtain ⟨t', ht'T, ht'_not_tS, hdom'⟩ := (subsetLt_iff_max_symmDiff (insert t S) T).mp htS_lt
  have ht'_ne_t : t' ≠ t := fun h => ht'_not_tS (h ▸ Finset.mem_insert_self t S)
  have ht'_not_S : t' ∉ S := fun h => ht'_not_tS (Finset.mem_insert_of_mem h)
  have ht'_lt_t : t' < t := by
    by_contra hge
    push Not at hge
    have hgt : t < t' := lt_of_le_of_ne hge (Ne.symm ht'_ne_t)
    exact ht'_not_S ((hdom t' hgt).mpr ht'T)
  have ht_ne_ℓ : t ≠ ℓ := by
    intro hEq
    subst hEq
    let H : Finset (Fin m) := (T.erase t).filter (fun i => t' ≤ i)
    have hcovH : Coverable K (fun i => π '' W' i) H :=
      coverable_mono (Finset.filter_subset _ _) hcov_Tℓ
    have hS_lt_H : subsetLt S H := by
      refine subsetLt_of_max_diff t' ?_ ht'_not_S fun j hjt' => ?_
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht'_ne_t, ht'T⟩, le_rfl⟩
      · have hdom_j := hdom' j hjt'
        by_cases hjt : j = t
        · subst hjt; simp [H, htS]
        · simp only [Finset.mem_insert, hjt, false_or] at hdom_j
          simp only [H, Finset.mem_filter, Finset.mem_erase, hjt, ne_eq, not_false_eq_true,
            true_and, le_of_lt hjt', and_true]
          exact hdom_j
    have hle := hSmax H hcovH
    unfold subsetLe at hle
    unfold subsetLt at hS_lt_H
    omega
  have ht_lt_ℓ : t < ℓ := lt_of_le_of_ne ht_le_ℓ ht_ne_ℓ
  have ht'_lt_ℓ : t' < ℓ := lt_trans ht'_lt_t ht_lt_ℓ
  have hℓS : ℓ ∈ S := (hdom ℓ ht_lt_ℓ).mpr hℓT
  let J : Finset (Fin m) := T.filter (fun j => t' < j ∧ j ≠ t ∧ j ≠ ℓ)
  have htJ : t ∉ J := by simp [J]
  have ht'J : t' ∉ J := by simp [J]
  have hℓJ : ℓ ∉ J := by simp [J]
  have hJ_sub_S : J ⊆ S := fun j hj => by
    obtain ⟨hjT, ht'j, hjt, _⟩ := Finset.mem_filter.mp hj
    have := (hdom' j ht'j).mpr hjT
    exact (Finset.mem_insert.mp this).resolve_left hjt
  have hcov_Jℓ : Coverable K (fun i => π '' W' i) (insert ℓ J) :=
    coverable_mono (Finset.insert_subset hℓS hJ_sub_S) ⟨v, hvW, hvli⟩
  have hcov_Jtt' : Coverable K (fun i => π '' W' i) (insert t (insert t' J)) := by
    refine coverable_mono ?_ hcov_Tℓ
    intro j hj
    simp only [Finset.mem_insert] at hj
    rcases hj with rfl | rfl | hjJ
    · exact Finset.mem_erase.mpr ⟨ht_ne_ℓ, htT⟩
    · exact Finset.mem_erase.mpr ⟨ne_of_lt ht'_lt_ℓ, ht'T⟩
    · obtain ⟨hjT, _, _, hjℓ⟩ := Finset.mem_filter.mp hjJ
      exact Finset.mem_erase.mpr ⟨hjℓ, hjT⟩
  have hnot_Jℓt : ¬ Coverable K (fun i => π '' W' i) (insert ℓ (insert t J)) := by
    intro hcov
    have hlt : subsetLt S (insert ℓ (insert t J)) := by
      refine subsetLt_of_max_diff t (Finset.mem_insert_of_mem (Finset.mem_insert_self t J))
        htS fun j hjt => ?_
      have hj_gt_t' : t' < j := lt_trans ht'_lt_t hjt
      have hj_ne_t : j ≠ t := ne_of_gt hjt
      by_cases hjℓ : j = ℓ
      · subst hjℓ; simp [hℓS]
      · simp only [Finset.mem_insert, hjℓ, hj_ne_t, false_or, J, Finset.mem_filter, hj_gt_t',
          ne_eq, not_false_eq_true, and_self, and_true]
        exact hdom j hjt
    have hle := hSmax _ hcov
    unfold subsetLe at hle
    unfold subsetLt at hlt
    omega
  have hnot_Jℓt' : ¬ Coverable K (fun i => π '' W' i) (insert ℓ (insert t' J)) := by
    intro hcov
    have hlt : subsetLt S (insert ℓ (insert t' J)) := by
      refine subsetLt_of_max_diff t' (Finset.mem_insert_of_mem (Finset.mem_insert_self t' J))
        ht'_not_S fun j hjt' => ?_
      have hj_ne_t' : j ≠ t' := ne_of_gt hjt'
      by_cases hjℓ : j = ℓ
      · subst hjℓ; simp [hℓS]
      · by_cases hjt : j = t
        · subst hjt; simp [htS, J, hjℓ, ht'_ne_t.symm]
        · have hd := hdom' j hjt'
          simp only [Finset.mem_insert, hjt, false_or] at hd
          simp only [Finset.mem_insert, hjℓ, hj_ne_t', false_or, J, Finset.mem_filter, hjt', hjt,
            ne_eq, not_false_eq_true, and_self, and_true]
          exact hd
    have hle := hSmax _ hcov
    unfold subsetLe at hle
    unfold subsetLt at hlt
    omega
  exact ei25_lemma32_coverable_exclusion (fun i => π '' W' i) J t t' ℓ
    htJ ht'J hℓJ (Ne.symm ht'_ne_t) ht_ne_ℓ (ne_of_lt ht'_lt_ℓ)
    hcov_Jℓ hnot_Jℓt hnot_Jℓt' hcov_Jtt'

end CoverableTheory

/-! ## Section 3: Block Linear Forms over `𝔽₂`, Safe Sets (Thm 9), and Plain Closure -/

section BlockLinearFormsAndPlainClosure

/-- Lifted coordinate index `ℓ * i + j : Fin (m * ℓ)` for block `i : Fin m` and offset `j : Fin ℓ`
(aligning with `maj5Var` at `ℓ = 5`). -/
def blockVar (m ℓ : Nat) (i : Fin m) (j : Fin ℓ) : Fin (m * ℓ) :=
  ⟨ℓ * i.val + j.val, by
    have h1 : ℓ * i.val + j.val < ℓ * (i.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : ℓ * (i.val + 1) ≤ ℓ * m := Nat.mul_le_mul_left ℓ i.isLt
    rw [Nat.mul_comm ℓ m] at h2
    omega⟩

/-- Positive block width derived automatically from any coordinate `x : Fin (m * ℓ)`. -/
theorem blockLen_pos_of_var {m ℓ : Nat} (x : Fin (m * ℓ)) : 0 < ℓ := by
  by_contra h
  have h0 : ℓ = 0 := by omega
  subst h0
  exact (Nat.not_lt_zero x.val) (by simpa using x.isLt)

/-- Block index `x.val / ℓ : Fin m` of a lifted variable `x : Fin (m * ℓ)`. -/
def blockOfVar {m ℓ : Nat} (x : Fin (m * ℓ)) : Fin m :=
  ⟨x.val / ℓ, by
    have hℓ : 0 < ℓ := blockLen_pos_of_var x
    rw [Nat.div_lt_iff_lt_mul hℓ]
    exact x.isLt⟩

/-- Within-block coordinate offset `x.val % ℓ : Fin ℓ` of a lifted variable `x : Fin (m * ℓ)`. -/
def coordOfVar {m ℓ : Nat} (x : Fin (m * ℓ)) : Fin ℓ :=
  ⟨x.val % ℓ, Nat.mod_lt x.val (blockLen_pos_of_var x)⟩

/-- Roundtrip recovery `blockOfVar (blockVar m ℓ i j) = i`. -/
theorem blockOfVar_blockVar {m ℓ : Nat} (i : Fin m) (j : Fin ℓ) :
    blockOfVar (blockVar m ℓ i j) = i := by
  apply Fin.ext
  dsimp only [blockOfVar, blockVar]
  have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- Roundtrip recovery `coordOfVar (blockVar m ℓ i j) = j`. -/
theorem coordOfVar_blockVar {m ℓ : Nat} (i : Fin m) (j : Fin ℓ) :
    coordOfVar (blockVar m ℓ i j) = j := by
  apply Fin.ext
  dsimp only [coordOfVar, blockVar]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Roundtrip reconstruction `blockVar m ℓ (blockOfVar x) (coordOfVar x) = x`. -/
theorem blockVar_blockOfVar_coordOfVar {m ℓ : Nat} (x : Fin (m * ℓ)) :
    blockVar m ℓ (blockOfVar x) (coordOfVar x) = x := by
  apply Fin.ext
  dsimp only [blockVar, blockOfVar, coordOfVar]
  exact Nat.div_add_mod x.val ℓ

/-- Injectivity of `blockVar m ℓ` on pairs `(i, j)`. -/
theorem blockVar_injective {m ℓ : Nat} {i₁ i₂ : Fin m} {j₁ j₂ : Fin ℓ}
    (h : blockVar m ℓ i₁ j₁ = blockVar m ℓ i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg blockOfVar h; rwa [blockOfVar_blockVar, blockOfVar_blockVar] at this
  · have := congrArg coordOfVar h; rwa [coordOfVar_blockVar, coordOfVar_blockVar] at this

/-- Convert a Boolean bit to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert an element of `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x ≠ 0)

/-- Roundtrip `zmod2ToBool (boolToZMod2 b) = b`. -/
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- Roundtrip `boolToZMod2 (zmod2ToBool x) = x`. -/
theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- `boolToZMod2` sends `xor` to addition in `ZMod 2`. -/
theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2` sends `&&` to multiplication in `ZMod 2`. -/
theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Convert `F2Vec n` (`Fin n → Bool`) to `Fin n → ZMod 2`. -/
def f2VecToZMod2 {n : Nat} (v : F2Vec n) : Fin n → ZMod 2 := fun i => boolToZMod2 (v i)

/-- Convert `Fin n → ZMod 2` to `F2Vec n` (`Fin n → Bool`). -/
def zmod2ToF2Vec {n : Nat} (v : Fin n → ZMod 2) : F2Vec n := fun i => zmod2ToBool (v i)

/-- Left inverse `zmod2ToF2Vec (f2VecToZMod2 v) = v`. -/
theorem zmod2ToF2Vec_f2VecToZMod2 {n : Nat} (v : F2Vec n) :
    zmod2ToF2Vec (f2VecToZMod2 v) = v :=
  funext fun i => zmod2ToBool_boolToZMod2 (v i)

/-- Right inverse `f2VecToZMod2 (zmod2ToF2Vec v) = v`. -/
theorem f2VecToZMod2_zmod2ToF2Vec {n : Nat} (v : Fin n → ZMod 2) :
    f2VecToZMod2 (zmod2ToF2Vec v) = v :=
  funext fun i => boolToZMod2_zmod2ToBool (v i)

/-- `f2VecToZMod2` preserves vector addition. -/
theorem f2VecToZMod2_add {n : Nat} (u v : F2Vec n) :
    f2VecToZMod2 (f2Add u v) = f2VecToZMod2 u + f2VecToZMod2 v :=
  funext fun i => boolToZMod2_xor (u i) (v i)

/-- `f2Dot` agrees exactly with the `ZMod 2` dot product `∑ i, f2VecToZMod2 u i * f2VecToZMod2 a i`. -/
theorem boolToZMod2_f2Dot {n : Nat} (u a : F2Vec n) :
    boolToZMod2 (f2Dot u a) = ∑ i : Fin n, f2VecToZMod2 u i * f2VecToZMod2 a i := by
  unfold f2Dot f2VecToZMod2
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      boolToZMod2 (l.foldr (fun i acc => xor (u i && a i) acc) false) =
      ∑ i ∈ l.toFinset, boolToZMod2 (u i) * boolToZMod2 (a i) := by
    intro l hnd
    induction l with
    | nil => simp [boolToZMod2]
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.foldr_cons, boolToZMod2_xor, boolToZMod2_and, ih hxs_nd, List.toFinset_cons,
          Finset.sum_insert (by simpa using hx_not)]
  rw [haux (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext i
  simp

/-- A homogeneous `𝔽₂`-linear form on `m` blocks of `ℓ` variables (`Fin (m * ℓ) → ZMod 2`). -/
abbrev LinForm (m ℓ : Nat) := Fin (m * ℓ) → ZMod 2

/-- Block support `supp(f) ⊆ Fin m` of a linear form `f : LinForm m ℓ` (*CCC '25* §2.1). -/
def formSupp {m ℓ : Nat} (f : LinForm m ℓ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∃ j : Fin ℓ, f (blockVar m ℓ i j) ≠ 0)

/-- Combined block support of a subspace `U ≤ LinForm m ℓ`. -/
noncomputable def subspaceSupp {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) : Finset (Fin m) :=
  by classical exact Finset.univ.filter (fun i => ∃ f ∈ U, i ∈ formSupp f)

/-- `i ∈ formSupp f` iff some coordinate in block `i` has nonzero coefficient. -/
theorem mem_formSupp_iff {m ℓ : Nat} {f : LinForm m ℓ} {i : Fin m} :
    i ∈ formSupp f ↔ ∃ j : Fin ℓ, f (blockVar m ℓ i j) ≠ 0 := by
  simp [formSupp]

/-- `i ∈ subspaceSupp U` iff some `f ∈ U` has `i ∈ formSupp f`. -/
theorem mem_subspaceSupp_iff {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)} {i : Fin m} :
    i ∈ subspaceSupp U ↔ ∃ f ∈ U, i ∈ formSupp f := by
  classical simp [subspaceSupp]

/-- Monotonicity of `subspaceSupp`. -/
theorem subspaceSupp_mono {m ℓ : Nat} {U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)} (h : U₁ ≤ U₂) :
    subspaceSupp U₁ ⊆ subspaceSupp U₂ := by
  intro i hi
  obtain ⟨f, hf, hfi⟩ := mem_subspaceSupp_iff.mp hi
  exact mem_subspaceSupp_iff.mpr ⟨f, h hf, hfi⟩

/-- Support of `span (ZMod 2) (F : Set _)` equals the biUnion of `formSupp` over `F`. -/
theorem subspaceSupp_span_finset {m ℓ : Nat} (F : Finset (LinForm m ℓ)) :
    subspaceSupp (Submodule.span (ZMod 2) (F : Set (LinForm m ℓ))) = F.biUnion formSupp := by
  classical
  ext i
  rw [mem_subspaceSupp_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨f, hf, hfi⟩
    obtain ⟨j, hfj⟩ := mem_formSupp_iff.mp hfi
    by_contra hall
    push Not at hall
    have hzero : f (blockVar m ℓ i j) = 0 := by
      refine Submodule.span_induction (p := fun g _ => g (blockVar m ℓ i j) = 0) ?_ ?_ ?_ ?_ hf
      · intro g hg
        by_contra hnz
        exact hall g (Finset.mem_coe.mp hg) (mem_formSupp_iff.mpr ⟨j, hnz⟩)
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    exact hfj hzero
  · rintro ⟨f, hfF, hfi⟩
    exact ⟨f, Submodule.subset_span (Finset.mem_coe.mpr hfF), hfi⟩

/-- Block restriction `f[\S]` setting all variables in blocks `S` to `0` (*CCC '25* §2.2), as a
linear map on `LinForm m ℓ`. -/
def restrictFormLM {m ℓ : Nat} (S : Finset (Fin m)) :
    LinForm m ℓ →ₗ[ZMod 2] LinForm m ℓ where
  toFun f x := if blockOfVar x ∈ S then 0 else f x
  map_add' f g := by
    ext x; by_cases h : blockOfVar x ∈ S <;> simp [h]
  map_smul' a f := by
    ext x; by_cases h : blockOfVar x ∈ S <;> simp [h]

/-- Restriction of a subspace `U[\S] = {f[\S] | f ∈ U}`. -/
def restrictSubspace {m ℓ : Nat} (S : Finset (Fin m))
    (U : Submodule (ZMod 2) (LinForm m ℓ)) : Submodule (ZMod 2) (LinForm m ℓ) :=
  U.map (restrictFormLM S)

/-- Evaluating `restrictFormLM S f` at `blockVar m ℓ i j`. -/
theorem restrictFormLM_blockVar {m ℓ : Nat} (S : Finset (Fin m)) (f : LinForm m ℓ)
    (i : Fin m) (j : Fin ℓ) :
    restrictFormLM S f (blockVar m ℓ i j) = if i ∈ S then 0 else f (blockVar m ℓ i j) := by
  simp [restrictFormLM, blockOfVar_blockVar]

/-- Support of `restrictFormLM S f` is `formSupp f \ S`. -/
theorem formSupp_restrictFormLM {m ℓ : Nat} (S : Finset (Fin m)) (f : LinForm m ℓ) :
    formSupp (restrictFormLM S f) = formSupp f \ S := by
  ext i
  simp only [mem_formSupp_iff, Finset.mem_sdiff, restrictFormLM_blockVar]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi]

/-- Support of `restrictSubspace S U` is disjoint from `S` (in fact `subspaceSupp U \ S`). -/
theorem subspaceSupp_restrictSubspace {m ℓ : Nat} (S : Finset (Fin m))
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    subspaceSupp (restrictSubspace S U) = subspaceSupp U \ S := by
  ext i
  simp only [mem_subspaceSupp_iff, Finset.mem_sdiff, restrictSubspace, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hfi⟩
    rw [formSupp_restrictFormLM] at hfi
    obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.mp hfi
    exact ⟨⟨f, hf, hf1⟩, hf2⟩
  · rintro ⟨⟨f, hf, hfi⟩, hiS⟩
    exact ⟨restrictFormLM S f, ⟨f, hf, rfl⟩, by rw [formSupp_restrictFormLM]; exact Finset.mem_sdiff.mpr ⟨hfi, hiS⟩⟩

/-- Composition of block restrictions: `(f[\S])[\T] = f[\(S ∪ T)]`. -/
theorem restrictFormLM_comp {m ℓ : Nat} (S T : Finset (Fin m)) :
    (restrictFormLM (m := m) (ℓ := ℓ) T).comp (restrictFormLM S) = restrictFormLM (S ∪ T) := by
  ext f x
  simp only [LinearMap.comp_apply, restrictFormLM, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_union]
  by_cases hT : blockOfVar x ∈ T <;> by_cases hS : blockOfVar x ∈ S <;> simp [hT, hS]

/-- Composition of subspace restrictions: `(U[\S])[\T] = U[\(S ∪ T)]`. -/
theorem restrictSubspace_comp {m ℓ : Nat} (S T : Finset (Fin m))
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    restrictSubspace T (restrictSubspace S U) = restrictSubspace (S ∪ T) U := by
  unfold restrictSubspace
  rw [← Submodule.map_comp, restrictFormLM_comp]

/-- Restricting by `∅` is the identity. -/
theorem restrictSubspace_empty {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    restrictSubspace ∅ U = U := by
  have hid : restrictFormLM (m := m) (ℓ := ℓ) ∅ = LinearMap.id := by
    ext f x; simp [restrictFormLM]
  unfold restrictSubspace
  rw [hid, Submodule.map_id]

/-- Monotonicity of `restrictSubspace` in the subspace. -/
theorem restrictSubspace_mono {m ℓ : Nat} (S : Finset (Fin m))
    {U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)} (h : U₁ ≤ U₂) :
    restrictSubspace S U₁ ≤ restrictSubspace S U₂ :=
  Submodule.map_mono h

/-- `restrictSubspace` distributes over `⊔`. -/
theorem restrictSubspace_sup {m ℓ : Nat} (S : Finset (Fin m))
    (U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)) :
    restrictSubspace S (U₁ ⊔ U₂) = restrictSubspace S U₁ ⊔ restrictSubspace S U₂ :=
  Submodule.map_sup _ _ _

/-- Kernel of `restrictFormLM S` restricted to `U` consists of all `f ∈ U` with `formSupp f ⊆ S`. -/
def suppSubspace {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (S : Finset (Fin m)) :
    Submodule (ZMod 2) (LinForm m ℓ) :=
  U ⊓ LinearMap.ker (restrictFormLM S)

/-- Membership in `suppSubspace U S`: `f ∈ U` and `formSupp f ⊆ S`. -/
theorem mem_suppSubspace_iff {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)}
    {S : Finset (Fin m)} {f : LinForm m ℓ} :
    f ∈ suppSubspace U S ↔ f ∈ U ∧ formSupp f ⊆ S := by
  simp only [suppSubspace, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h0 i hi
    obtain ⟨j, hfj⟩ := mem_formSupp_iff.mp hi
    by_contra hnot
    have := congrFun h0 (blockVar m ℓ i j)
    rw [restrictFormLM_blockVar] at this
    simp only [hnot, ↓reduceIte] at this
    exact hfj this
  · intro hsub
    ext x
    simp only [restrictFormLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases h : blockOfVar x ∈ S
    · simp [h]
    · simp only [h, ↓reduceIte]
      by_contra hnz
      have hin : blockOfVar x ∈ formSupp f :=
        mem_formSupp_iff.mpr ⟨coordOfVar x, by rwa [blockVar_blockOfVar_coordOfVar]⟩
      exact h (hsub hin)

/-- Support of `suppSubspace U S` is contained in `S`. -/
theorem subspaceSupp_suppSubspace_le {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ))
    (S : Finset (Fin m)) : subspaceSupp (suppSubspace U S) ⊆ S := by
  intro i hi
  obtain ⟨f, hf, hfi⟩ := mem_subspaceSupp_iff.mp hi
  exact (mem_suppSubspace_iff.mp hf).2 hfi

/-- Rank-nullity for block restriction:
`finrank (U[\S]) + finrank (suppSubspace U S) = finrank U`. -/
theorem finrank_restrictSubspace_add_suppSubspace {m ℓ : Nat} (S : Finset (Fin m))
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    Module.finrank (ZMod 2) (restrictSubspace S U) +
      Module.finrank (ZMod 2) (suppSubspace U S) = Module.finrank (ZMod 2) U := by
  let φ : U →ₗ[ZMod 2] LinForm m ℓ := (restrictFormLM S).comp U.subtype
  have hrange : LinearMap.range φ = restrictSubspace S U := by
    ext y
    simp [φ, restrictSubspace, Submodule.mem_map]
  have hker_eq : (LinearMap.ker φ).map U.subtype = suppSubspace U S := by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_ker, φ, LinearMap.comp_apply,
      Submodule.coe_subtype, suppSubspace, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨x, hx⟩, hx0, rfl⟩; exact ⟨hx, hx0⟩
    · rintro ⟨hx, hx0⟩; exact ⟨⟨f, hx⟩, hx0, rfl⟩
  have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker φ) =
      Module.finrank (ZMod 2) (suppSubspace U S) := by
    rw [← hker_eq]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype
      (Submodule.injective_subtype U) (LinearMap.ker φ))
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker_fin] at hrn
  exact hrn

/-- Basis-independent column functional `colVec U x ∈ Dual U` evaluating a form `f ∈ U` at
coordinate `x : Fin (m * ℓ)`. -/
def colVec {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (x : Fin (m * ℓ)) :
    Module.Dual (ZMod 2) U where
  toFun f := f.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Set of column functionals of `U` belonging to block `i : Fin m`. -/
def colSet {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (i : Fin m) :
    Set (Module.Dual (ZMod 2) U) :=
  Set.range (fun j : Fin ℓ => colVec U (blockVar m ℓ i j))

/-- Column-block rank duality:
`finrank (spanBlocks (colSet U) B) + finrank (suppSubspace U Bᶜ) = finrank U`. -/
theorem finrank_spanBlocks_colSet_add_suppSubspace {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) (B : Finset (Fin m)) :
    Module.finrank (ZMod 2) (spanBlocks (ZMod 2) (colSet U) B) +
      Module.finrank (ZMod 2) (suppSubspace U Bᶜ) = Module.finrank (ZMod 2) U := by
  classical
  let W := B × Fin ℓ → ZMod 2
  let resB : U →ₗ[ZMod 2] W := {
    toFun := fun f p => f.1 (blockVar m ℓ p.1.1 p.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  -- Bilinear non-degenerate identification `W ≃ₗ Dual W`
  let dotMap : W →ₗ[ZMod 2] Module.Dual (ZMod 2) W := {
    toFun := fun w => {
      toFun := fun v => ∑ p : B × Fin ℓ, w p * v p
      map_add' := fun v₁ v₂ => by
        change ∑ p : B × Fin ℓ, w p * (v₁ p + v₂ p) = _
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        change ∑ p : B × Fin ℓ, w p * (a * v p) = a * ∑ p : B × Fin ℓ, w p * v p
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    }
    map_add' := fun w₁ w₂ => LinearMap.ext fun v => by
      change ∑ p : B × Fin ℓ, (w₁ p + w₂ p) * v p =
        (∑ p : B × Fin ℓ, w₁ p * v p) + ∑ p : B × Fin ℓ, w₂ p * v p
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun a w => LinearMap.ext fun v => by
      change ∑ p : B × Fin ℓ, (a * w p) * v p = a * ∑ p : B × Fin ℓ, w p * v p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
  }
  have hdot_inj : Function.Injective dotMap := by
    intro w₁ w₂ h
    ext p
    let ep : W := fun q => if q = p then 1 else 0
    have hp := LinearMap.congr_fun h ep
    change (∑ q : B × Fin ℓ, w₁ q * ep q) = ∑ q : B × Fin ℓ, w₂ q * ep q at hp
    have hsum : ∀ w : W, ∑ q : B × Fin ℓ, w q * ep q = w p := fun w => by
      rw [Finset.sum_eq_single p]
      · simp [ep]
      · intro q _ hqp; simp [ep, hqp]
      · intro hp'; exact absurd (Finset.mem_univ p) hp'
    rwa [hsum w₁, hsum w₂] at hp
  have hdot_surj : Function.Surjective dotMap := by
    have hcard : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) :=
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := W)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp hdot_inj
  let φ : W →ₗ[ZMod 2] Module.Dual (ZMod 2) U := resB.dualMap.comp dotMap
  have hrange_φ : LinearMap.range φ = spanBlocks (ZMod 2) (colSet U) B := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hdecomp : φ w = ∑ p : B × Fin ℓ, w p • colVec U (blockVar m ℓ p.1.1 p.2) := by
        ext f
        simp only [φ, LinearMap.comp_apply, LinearMap.dualMap_apply, dotMap, resB,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, colVec]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      exact mem_spanBlocks_of_mem p.1.2 ⟨p.2, rfl⟩
    · refine iSup₂_le fun i hi => ?_
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨fun q : B × Fin ℓ => if q = (⟨i, hi⟩, j) then 1 else 0, ?_⟩
      ext f
      simp only [φ, LinearMap.comp_apply, LinearMap.dualMap_apply, dotMap, resB,
        LinearMap.coe_mk, AddHom.coe_mk, colVec]
      rw [Finset.sum_eq_single (⟨i, hi⟩, j)]
      · simp
      · intro q _ hq; simp [hq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hrange_eq_dual : LinearMap.range φ = LinearMap.range resB.dualMap := by
    ext y
    simp only [φ, LinearMap.mem_range, LinearMap.comp_apply]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨dotMap w, rfl⟩
    · rintro ⟨ψ, rfl⟩; obtain ⟨w, rfl⟩ := hdot_surj ψ; exact ⟨w, rfl⟩
  have hfin_dual : Module.finrank (ZMod 2) (LinearMap.range resB.dualMap) =
      Module.finrank (ZMod 2) (LinearMap.range resB) := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker resB.dualMap
    have hker_dual : LinearMap.ker resB.dualMap = (LinearMap.range resB).dualAnnihilator := by
      ext ψ
      simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range]
      constructor
      · intro h w hw; obtain ⟨u, rfl⟩ := hw; exact LinearMap.congr_fun h u
      · intro h; ext u; exact h (resB u) ⟨u, rfl⟩
    have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range resB)
    rw [hker_dual, Subspace.dual_finrank_eq] at hrn1
    omega
  have hker_resB : (LinearMap.ker resB).map U.subtype = suppSubspace U Bᶜ := by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_ker, resB, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_subtype, mem_suppSubspace_iff]
    constructor
    · rintro ⟨⟨g, hg⟩, hg0, rfl⟩
      refine ⟨hg, fun i hi => ?_⟩
      obtain ⟨j, hgj⟩ := mem_formSupp_iff.mp hi
      rw [Finset.mem_compl]
      intro hiB
      exact hgj (congrFun hg0 (⟨i, hiB⟩, j))
    · rintro ⟨hfU, hsub⟩
      refine ⟨⟨f, hfU⟩, ?_, rfl⟩
      ext ⟨⟨i, hiB⟩, j⟩
      by_contra hnz
      have hi : i ∈ formSupp f := mem_formSupp_iff.mpr ⟨j, hnz⟩
      exact (Finset.mem_compl.mp (hsub hi)) hiB
  have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker resB) =
      Module.finrank (ZMod 2) (suppSubspace U Bᶜ) := by
    rw [← hker_resB]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype
      (Submodule.injective_subtype U) (LinearMap.ker resB))
  have hrn_resB := LinearMap.finrank_range_add_finrank_ker resB
  rw [← hrange_φ, hrange_eq_dual, hfin_dual, ← hker_fin]
  exact hrn_resB

/-- A subspace `U'` is *dangerous* if `|supp(U')| < dim(U')` (*CCC '25* §2.1). -/
def IsDangerousSubspace {m ℓ : Nat} (U' : Submodule (ZMod 2) (LinForm m ℓ)) : Prop :=
  (subspaceSupp U').card < Module.finrank (ZMod 2) U'

/-- A subspace `U` is *safe* if it contains no dangerous subspace (*CCC '25* §2.1). -/
def IsSafe {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) : Prop :=
  ∀ U' ≤ U, Module.finrank (ZMod 2) U' ≤ (subspaceSupp U').card

/-- Equivalence between `IsSafe U` and the paper's linearly-independent-set definition:
`U` is safe iff every linearly independent finite set `H ⊆ U` satisfies `|H| ≤ |supp(H)|`. -/
theorem isSafe_iff_no_dangerous_finset {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    IsSafe U ↔ ∀ H : Finset (LinForm m ℓ), (∀ h ∈ H, h ∈ U) →
      LinearIndependent (ZMod 2) (fun h : H => h.1) → H.card ≤ (H.biUnion formSupp).card := by
  constructor
  · intro hsafe H hHU hli
    let U' := Submodule.span (ZMod 2) (H : Set (LinForm m ℓ))
    have hU'le : U' ≤ U := Submodule.span_le.mpr (fun x hx => hHU x (Finset.mem_coe.mp hx))
    have hdim : Module.finrank (ZMod 2) U' = H.card := by
      have hspan : U' = Submodule.span (ZMod 2) (Set.range (fun h : H => h.1)) := by
        dsimp only [U']
        congr 1; ext x; simp
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hsupp : subspaceSupp U' = H.biUnion formSupp := subspaceSupp_span_finset H
    have hle := hsafe U' hU'le
    rwa [hdim, hsupp] at hle
  · intro hno U' hU'le
    classical
    let b := Module.finBasis (ZMod 2) U'
    let H : Finset (LinForm m ℓ) := Finset.univ.image (fun i => (b i).1)
    have hinj : Function.Injective (fun i => (b i).1) :=
      (Submodule.injective_subtype U').comp b.injective
    have hHcard : H.card = Module.finrank (ZMod 2) U' := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hHU : ∀ h ∈ H, h ∈ U := by
      intro h hh
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
      exact hU'le (b i).2
    have hli_b : LinearIndependent (ZMod 2) (fun i => (b i).1) :=
      b.linearIndependent.map' U'.subtype (Submodule.ker_subtype U')
    have hli_H : LinearIndependent (ZMod 2) (fun h : H => h.1) := by
      let e : H ≃ Fin (Module.finrank (ZMod 2) U') :=
        (Equiv.ofBijective (fun i => (⟨(b i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : H))
          ⟨fun i₁ i₂ h => hinj (congrArg (fun x : H => x.1) h),
           fun ⟨x, hx⟩ => by
             obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
             exact ⟨i, rfl⟩⟩).symm
      have hcomp : (fun h : H => h.1) = (fun i => (b i).1) ∘ e := by
        ext ⟨x, hx⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have he : e ⟨(b i).1, hx⟩ = i := (Equiv.symm_apply_eq _).mpr rfl
        simp [he]
      rw [hcomp]
      exact hli_b.comp e e.injective
    have hle := hno H hHU hli_H
    have hsupp : H.biUnion formSupp ⊆ subspaceSupp U' := by
      intro i hi
      obtain ⟨h, hhH, hhi⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hhH
      exact mem_subspaceSupp_iff.mpr ⟨(b k).1, (b k).2, hhi⟩
    exact hHcard ▸ hle.trans (Finset.card_le_card hsupp)

/-- **Theorem 9 (*CCC '25* §2.1; Efremenko–Garlík–Itsykson):**
A subspace `U ≤ LinForm m ℓ` is safe if and only if there exists a block subset `A : Finset (Fin m)`
of size `finrank U` that is coverable with respect to `colSet U` (i.e., one can pick a basis of
columns of the coefficient matrix of `U` with at most one column per block). -/
theorem ei25_theorem9_safe_iff_coverable_basis {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    IsSafe U ↔ ∃ A : Finset (Fin m),
      A.card = Module.finrank (ZMod 2) U ∧ Coverable (ZMod 2) (colSet U) A := by
  classical
  constructor
  · intro hsafe
    have hfin_le_m : Module.finrank (ZMod 2) U ≤ m := by
      have h1 := hsafe U le_rfl
      have h2 : (subspaceSupp U).card ≤ m := by
        simpa using Finset.card_le_univ (subspaceSupp U)
      omega
    let d : Nat := m - Module.finrank (ZMod 2) U
    let E := Module.Dual (ZMod 2) U × (Fin d → ZMod 2)
    let W : Fin m → Set E := fun i =>
      { p : E | (p.1 ∈ colSet U i ∧ p.2 = 0) ∨ p.1 = 0 }
    have hWR : ∀ B : Finset (Fin m), B ⊆ Finset.univ →
        B.card ≤ Module.finrank (ZMod 2) (spanBlocks (ZMod 2) W B) := by
      intro B _
      by_cases hB : B = ∅
      · subst hB; simp
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB
      let P1 : Submodule (ZMod 2) E :=
        (spanBlocks (ZMod 2) (colSet U) B).map (LinearMap.inl (ZMod 2) (Module.Dual (ZMod 2) U)
          (Fin d → ZMod 2))
      let P2 : Submodule (ZMod 2) E :=
        (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)).map
          (LinearMap.inr (ZMod 2) (Module.Dual (ZMod 2) U) (Fin d → ZMod 2))
      have hP1 : P1 ≤ spanBlocks (ZMod 2) W B := by
        rintro _ ⟨ψ, hψ, rfl⟩
        have hmem : ∀ x ∈ spanBlocks (ZMod 2) (colSet U) B,
            (x, (0 : Fin d → ZMod 2)) ∈ spanBlocks (ZMod 2) W B := by
          intro x hx
          rw [spanBlocks_eq_span_biUnion] at hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · intro y hy
            obtain ⟨i, hiB, hyi⟩ := Set.mem_iUnion₂.mp hy
            exact mem_spanBlocks_of_mem hiB (Or.inl ⟨hyi, rfl⟩)
          · exact Submodule.zero_mem _
          · intro a b _ _ ha hb; simpa using Submodule.add_mem _ ha hb
          · intro c a _ ha; simpa using Submodule.smul_mem _ c ha
        exact hmem ψ hψ
      have hP2 : P2 ≤ spanBlocks (ZMod 2) W B := by
        rintro _ ⟨w, _, rfl⟩
        exact mem_spanBlocks_of_mem hi₀ (Or.inr rfl)
      have hdisj : P1 ⊓ P2 = ⊥ := by
        ext ⟨a, b⟩
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
          have ha : a = 0 := (Prod.mk.inj h2).1.symm
          have hb : b = 0 := (Prod.mk.inj h1).2.symm
          exact Prod.ext ha hb
        · intro h
          have ha : a = 0 := congrArg Prod.fst h
          have hb : b = 0 := congrArg Prod.snd h
          subst ha; subst hb
          exact ⟨⟨0, Submodule.zero_mem _, rfl⟩, ⟨0, trivial, rfl⟩⟩
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P1 P2
      rw [hdisj, finrank_bot, add_zero] at hgrass
      have hfinP1 : Module.finrank (ZMod 2) P1 =
          Module.finrank (ZMod 2) (spanBlocks (ZMod 2) (colSet U) B) :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
          (fun a b h => (Prod.mk.inj h).1) _).symm
      have hfinP2 : Module.finrank (ZMod 2) P2 = d := by
        have h1 : Module.finrank (ZMod 2) P2 =
            Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
            (fun a b h => (Prod.mk.inj h).2) _).symm
        rw [h1, finrank_top]
        simp
      have hdual := finrank_spanBlocks_colSet_add_suppSubspace U B
      have hsupp_le : Module.finrank (ZMod 2) (suppSubspace U Bᶜ) ≤ Bᶜ.card := by
        have h1 := hsafe (suppSubspace U Bᶜ) inf_le_left
        exact h1.trans (Finset.card_le_card (subspaceSupp_suppSubspace_le U Bᶜ))
      have hcompl : B.card + Bᶜ.card = m :=
        (Finset.card_add_card_compl B).trans (Fintype.card_fin m)
      have hsup_le : P1 ⊔ P2 ≤ spanBlocks (ZMod 2) W B := sup_le hP1 hP2
      have hmono := Submodule.finrank_mono hsup_le
      dsimp only [d] at hfinP2
      omega
    obtain ⟨z, hzW, hzli⟩ := (welsh_rado_coverable_iff W Finset.univ).mpr hWR
    let Uv : Finset (Fin m) := Finset.univ
    let A : Finset (Fin m) := Finset.univ.filter (fun i => (z ⟨i, Finset.mem_univ i⟩).1 ≠ 0)
    let Ac : Finset (Fin m) := Aᶜ
    have hA_col : ∀ i : A, (z ⟨i.1, Finset.mem_univ i.1⟩).1 ∈ colSet U i.1 ∧
        (z ⟨i.1, Finset.mem_univ i.1⟩).2 = 0 := fun i => by
      have hne : (z ⟨i.1, Finset.mem_univ i.1⟩).1 ≠ 0 := (Finset.mem_filter.mp i.2).2
      rcases hzW ⟨i.1, Finset.mem_univ i.1⟩ with h1 | h2
      · exact h1
      · exact absurd h2 hne
    have hAc_zero : ∀ i : Ac, (z ⟨i.1, Finset.mem_univ i.1⟩).1 = 0 := fun i => by
      have hmem := Finset.mem_compl.mp i.2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
      exact hmem
    have hliA : LinearIndependent (ZMod 2) (fun i : A => (z ⟨i.1, Finset.mem_univ i.1⟩).1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      let c' : Uv → ZMod 2 := fun k =>
        if h : k.1 ∈ A then c ⟨k.1, h⟩ else 0
      have hsum' : ∑ k : Uv, c' k • z k = 0 := by
        have hfst : (∑ k : Uv, c' k • z k).1 = ∑ k : Uv, c' k • (z k).1 :=
          map_sum (AddMonoidHom.fst (Module.Dual (ZMod 2) U) (Fin d → ZMod 2))
            (fun k : Uv => c' k • z k) Finset.univ
        have hsnd : (∑ k : Uv, c' k • z k).2 = ∑ k : Uv, c' k • (z k).2 :=
          map_sum (AddMonoidHom.snd (Module.Dual (ZMod 2) U) (Fin d → ZMod 2))
            (fun k : Uv => c' k • z k) Finset.univ
        apply Prod.ext
        · rw [hfst, Prod.fst_zero, ← hc]
          have hfilter : ∑ k : Uv, c' k • (z k).1 =
              ∑ k ∈ Finset.univ.filter (fun k : Uv => k.1 ∈ A),
                c' k • (z k).1 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [c', hk]
          rw [hfilter]
          refine Finset.sum_nbij'
            (fun k => if h : k.1 ∈ A then (⟨k.1, h⟩ : A) else i)
            (fun j => ⟨j.1, Finset.mem_univ j.1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun k hk => by
              have hk' : k.1 ∈ A := (Finset.mem_filter.mp hk).2
              simp [hk'])
            (fun j _ => by simp [j.2])
            (fun k hk => by
              have hk' : k.1 ∈ A := (Finset.mem_filter.mp hk).2
              simp [c', hk'])
        · rw [hsnd, Prod.snd_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k.1 ∈ A
          · have hk2 : (z k).2 = 0 := (hA_col ⟨k.1, hk⟩).2
            rw [hk2, smul_zero]
          · simp [c', hk]
      have hcz := Fintype.linearIndependent_iff.mp hzli c' hsum' ⟨i.1, Finset.mem_univ i.1⟩
      simpa [c', i.2] using hcz
    have hliAc : LinearIndependent (ZMod 2) (fun i : Ac => (z ⟨i.1, Finset.mem_univ i.1⟩).2) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      let c' : Uv → ZMod 2 := fun k =>
        if h : k.1 ∈ Ac then c ⟨k.1, h⟩ else 0
      have hsum' : ∑ k : Uv, c' k • z k = 0 := by
        have hfst : (∑ k : Uv, c' k • z k).1 = ∑ k : Uv, c' k • (z k).1 :=
          map_sum (AddMonoidHom.fst (Module.Dual (ZMod 2) U) (Fin d → ZMod 2))
            (fun k : Uv => c' k • z k) Finset.univ
        have hsnd : (∑ k : Uv, c' k • z k).2 = ∑ k : Uv, c' k • (z k).2 :=
          map_sum (AddMonoidHom.snd (Module.Dual (ZMod 2) U) (Fin d → ZMod 2))
            (fun k : Uv => c' k • z k) Finset.univ
        apply Prod.ext
        · rw [hfst, Prod.fst_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k.1 ∈ Ac
          · have hk1 : (z k).1 = 0 := hAc_zero ⟨k.1, hk⟩
            rw [hk1, smul_zero]
          · simp [c', hk]
        · rw [hsnd, Prod.snd_zero, ← hc]
          have hfilter : ∑ k : Uv, c' k • (z k).2 =
              ∑ k ∈ Finset.univ.filter (fun k : Uv => k.1 ∈ Ac),
                c' k • (z k).2 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [c', hk]
          rw [hfilter]
          refine Finset.sum_nbij'
            (fun k => if h : k.1 ∈ Ac then (⟨k.1, h⟩ : Ac) else i)
            (fun j => ⟨j.1, Finset.mem_univ j.1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun k hk => by
              have hk' : k.1 ∈ Ac := (Finset.mem_filter.mp hk).2
              simp [hk'])
            (fun j _ => by simp [j.2])
            (fun k hk => by
              have hk' : k.1 ∈ Ac := (Finset.mem_filter.mp hk).2
              simp [c', hk'])
      have hcz := Fintype.linearIndependent_iff.mp hzli c' hsum' ⟨i.1, Finset.mem_univ i.1⟩
      simpa [c', i.2] using hcz
    have hA_le : A.card ≤ Module.finrank (ZMod 2) U := by
      have h1 := hliA.fintype_card_le_finrank
      rw [Fintype.card_coe, Subspace.dual_finrank_eq] at h1
      exact h1
    have hAc_le : Ac.card ≤ d := by
      have h1 := hliAc.fintype_card_le_finrank
      rw [Fintype.card_coe] at h1
      simpa using h1
    have hsum_card : A.card + Ac.card = m :=
      (Finset.card_add_card_compl A).trans (Fintype.card_fin m)
    dsimp only [d] at hAc_le
    exact ⟨A, by omega, ⟨fun i => (z ⟨i.1, Finset.mem_univ i.1⟩).1, fun i => (hA_col i).1, hliA⟩⟩
  · rintro ⟨A, hAcard, hAcov⟩
    intro U' hU'le
    let T := subspaceSupp U'
    have hU'sub : U' ≤ suppSubspace U T := by
      intro f hf
      refine mem_suppSubspace_iff.mpr ⟨hU'le hf, fun i hi => mem_subspaceSupp_iff.mpr ⟨f, hf, hi⟩⟩
    have hfin1 := Submodule.finrank_mono hU'sub
    have hdual := finrank_spanBlocks_colSet_add_suppSubspace U Tᶜ
    rw [compl_compl] at hdual
    have hAT : (A \ T).card ≤ Module.finrank (ZMod 2) (spanBlocks (ZMod 2) (colSet U) Tᶜ) := by
      have hsub : A \ T ⊆ Tᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      have h1 := coverable_card_le_finrank_spanBlocks hAcov (A \ T) Finset.sdiff_subset
      exact h1.trans (Submodule.finrank_mono (spanBlocks_mono (colSet U) hsub))
    have hsdiff : A.card ≤ (A \ T).card + T.card := by
      have h1 : A ⊆ (A \ T) ∪ T := fun x hx => by
        by_cases hxT : x ∈ T
        · exact Finset.mem_union_right _ hxT
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    dsimp only [T] at hfin1 hdual hAT hsdiff
    omega

/-- A subspace `U'` is *minimally dangerous* in `U` if `U' ≤ U`, `U'` is dangerous, and no
dangerous subspace `W ≤ U` has strictly smaller support (*CCC '25* §2.2). -/
def IsMinimallyDangerous {m ℓ : Nat}
    (U U' : Submodule (ZMod 2) (LinForm m ℓ)) : Prop :=
  U' ≤ U ∧ IsDangerousSubspace U' ∧
    ∀ W ≤ U, IsDangerousSubspace W → ¬ (subspaceSupp W ⊂ subspaceSupp U')

/-- Every unsafe subspace `U` contains a minimally dangerous subspace `U' ≤ U`. -/
theorem exists_minimallyDangerous_of_not_safe {m ℓ : Nat}
    {U : Submodule (ZMod 2) (LinForm m ℓ)} (hns : ¬ IsSafe U) :
    ∃ U', IsMinimallyDangerous U U' := by
  classical
  have hex : ∃ U' ≤ U, IsDangerousSubspace U' := by
    unfold IsSafe at hns; push Not at hns; exact hns
  have hind : ∀ (k : Nat), (∃ U' ≤ U, IsDangerousSubspace U' ∧ (subspaceSupp U').card ≤ k) →
      ∃ U', IsMinimallyDangerous U U' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        rintro ⟨U', hU'le, hU'd, hcard⟩
        by_cases hmin : ∀ W ≤ U, IsDangerousSubspace W → ¬ (subspaceSupp W ⊂ subspaceSupp U')
        · exact ⟨U', hU'le, hU'd, hmin⟩
        · push Not at hmin
          obtain ⟨W, hWle, hWd, hWss⟩ := hmin
          have hlt := Finset.card_lt_card hWss
          exact ih (subspaceSupp W).card (by omega) ⟨W, hWle, hWd, le_rfl⟩
  obtain ⟨U', hU'le, hU'd⟩ := hex
  exact hind (subspaceSupp U').card ⟨U', hU'le, hU'd, le_rfl⟩

/-- **Key Closure-Inclusion Invariant:**
If `U'` is minimally dangerous in `U` with support `T = subspaceSupp U'`, and `S` is ANY block set
such that `U[\S]` is safe, then `T ⊆ S`. -/
theorem minimallyDangerous_supp_subset_of_safe_restrict {m ℓ : Nat}
    {U U' : Submodule (ZMod 2) (LinForm m ℓ)}
    (hmin : IsMinimallyDangerous U U')
    {S : Finset (Fin m)} (hsafe : IsSafe (restrictSubspace S U)) :
    subspaceSupp U' ⊆ S := by
  by_contra hnot
  let T := subspaceSupp U'
  have hss : T ∩ S ⊂ T := by
    rw [Finset.ssubset_iff_of_subset Finset.inter_subset_left]
    have hex : ∃ x ∈ T, x ∉ S := by
      by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨x, hxT, hxS⟩ := hex
    exact ⟨x, hxT, fun h => hxS (Finset.mem_inter.mp h).2⟩
  let K := suppSubspace U' S
  have hKsupp : subspaceSupp K ⊆ T ∩ S := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨subspaceSupp_mono inf_le_left hi,
      subspaceSupp_suppSubspace_le U' S hi⟩
  have hK_not_dang : ¬ IsDangerousSubspace K := by
    intro hKd
    have hKss : subspaceSupp K ⊂ T := lt_of_le_of_lt hKsupp hss
    exact hmin.2.2 K (inf_le_left.trans hmin.1) hKd hKss
  have hK_le : Module.finrank (ZMod 2) K ≤ (T ∩ S).card := by
    unfold IsDangerousSubspace at hK_not_dang; push Not at hK_not_dang
    exact hK_not_dang.trans (Finset.card_le_card hKsupp)
  have hrn := finrank_restrictSubspace_add_suppSubspace S U'
  have hR_le_safe : Module.finrank (ZMod 2) (restrictSubspace S U') ≤
      (subspaceSupp (restrictSubspace S U')).card :=
    hsafe (restrictSubspace S U') (restrictSubspace_mono S hmin.1)
  rw [subspaceSupp_restrictSubspace] at hR_le_safe
  have hT_split : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  have hU'd : T.card < Module.finrank (ZMod 2) U' := hmin.2.1
  dsimp only [T, K] at hK_le hT_split hU'd
  omega

/-- Valid execution trace of Algorithm 14 (*CCC '25* §2.2) starting from subspace `U` and
accumulating minimally dangerous supports `Ts` into `S`. -/
inductive Alg14Run {m ℓ : Nat} :
    Submodule (ZMod 2) (LinForm m ℓ) → Finset (Fin m) → Prop where
  | done (U : Submodule (ZMod 2) (LinForm m ℓ)) (hsafe : IsSafe U) : Alg14Run U ∅
  | step (U U' : Submodule (ZMod 2) (LinForm m ℓ)) (S' : Finset (Fin m))
      (hmin : IsMinimallyDangerous U U')
      (hrest : Alg14Run (restrictSubspace (subspaceSupp U') U) S') :
      Alg14Run U (subspaceSupp U' ∪ S')

/-- Every `Alg14Run U S` produces a set `S` such that `U[\S]` is safe, `S` is contained in EVERY
safe-inducing set `R`, and `|S| + finrank (U[\S]) ≤ finrank U`. -/
theorem alg14Run_spec {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)} {S : Finset (Fin m)}
    (hrun : Alg14Run U S) :
    IsSafe (restrictSubspace S U) ∧
    (∀ R : Finset (Fin m), IsSafe (restrictSubspace R U) → S ⊆ R) ∧
    S.card + Module.finrank (ZMod 2) (restrictSubspace S U) ≤ Module.finrank (ZMod 2) U := by
  induction hrun with
  | done U hsafe =>
      refine ⟨by rwa [restrictSubspace_empty], fun _ _ => Finset.empty_subset _, ?_⟩
      rw [Finset.card_empty, zero_add, restrictSubspace_empty]
  | step U U' S' hmin hrest ih =>
      obtain ⟨hsafe', hmin', hdim'⟩ := ih
      let T := subspaceSupp U'
      have hcomp : restrictSubspace (T ∪ S') U = restrictSubspace S' (restrictSubspace T U) :=
        (restrictSubspace_comp T S' U).symm
      refine ⟨hcomp ▸ hsafe', fun R hRsafe => ?_, ?_⟩
      · have hTR : T ⊆ R := minimallyDangerous_supp_subset_of_safe_restrict hmin hRsafe
        have hS'R : S' ⊆ R := by
          refine hmin' R ?_
          rw [restrictSubspace_comp, Finset.union_eq_right.mpr hTR]
          exact hRsafe
        exact Finset.union_subset hTR hS'R
      · have hrn := finrank_restrictSubspace_add_suppSubspace T U
        have hU'sub : U' ≤ suppSubspace U T := fun f hf =>
          mem_suppSubspace_iff.mpr ⟨hmin.1 hf, fun i hi => mem_subspaceSupp_iff.mpr ⟨f, hf, hi⟩⟩
        have hfin_supp : T.card < Module.finrank (ZMod 2) (suppSubspace U T) :=
          lt_of_lt_of_le hmin.2.1 (Submodule.finrank_mono hU'sub)
        have hcard_u : (T ∪ S').card ≤ T.card + S'.card := Finset.card_union_le T S'
        rw [hcomp]
        dsimp only [T] at hrn hfin_supp hcard_u ⊢
        omega

/-- Every subspace `U ≤ LinForm m ℓ` admits an `Alg14Run U S`. -/
theorem exists_alg14Run {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    ∃ S : Finset (Fin m), Alg14Run U S := by
  have hind : ∀ (k : Nat) (U : Submodule (ZMod 2) (LinForm m ℓ)),
      (subspaceSupp U).card ≤ k → ∃ S : Finset (Fin m), Alg14Run U S := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro U hcard
        by_cases hsafe : IsSafe U
        · exact ⟨∅, Alg14Run.done U hsafe⟩
        · obtain ⟨U', hmin⟩ := exists_minimallyDangerous_of_not_safe hsafe
          let T := subspaceSupp U'
          have hTne : T.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have h0 : U' = ⊥ := by
              rw [eq_bot_iff]
              intro f hf
              ext x
              by_contra hnz
              have hin : blockOfVar x ∈ T :=
                mem_subspaceSupp_iff.mpr ⟨f, hf, mem_formSupp_iff.mpr ⟨coordOfVar x,
                  by rwa [blockVar_blockOfVar_coordOfVar]⟩⟩
              rw [hempty] at hin
              exact Finset.notMem_empty _ hin
            have hd := hmin.2.1
            unfold IsDangerousSubspace at hd
            rw [h0, finrank_bot] at hd
            omega
          have hTsub : T ⊆ subspaceSupp U := subspaceSupp_mono hmin.1
          have hss : subspaceSupp (restrictSubspace T U) ⊂ subspaceSupp U := by
            rw [subspaceSupp_restrictSubspace, Finset.ssubset_iff_of_subset Finset.sdiff_subset]
            obtain ⟨x, hxT⟩ := hTne
            exact ⟨x, hTsub hxT, fun h => (Finset.mem_sdiff.mp h).2 hxT⟩
          have hlt := Finset.card_lt_card hss
          obtain ⟨S', hrun'⟩ := ih (subspaceSupp (restrictSubspace T U)).card (by omega)
            (restrictSubspace T U) le_rfl
          exact ⟨T ∪ S', Alg14Run.step U U' S' hmin hrun'⟩
  exact hind (subspaceSupp U).card U le_rfl

/-- **Plain Closure `Cl(U)` (*CCC '25* §2.2):** the unique inclusion-minimum block set `S` such
that `U[\S]` is safe, computed by Algorithm 14. -/
noncomputable def plainClosure {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) : Finset (Fin m) :=
  Classical.choose (exists_alg14Run U)

/-- `plainClosure U` is produced by Algorithm 14. -/
theorem plainClosure_alg14Run {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    Alg14Run U (plainClosure U) :=
  Classical.choose_spec (exists_alg14Run U)

/-- `U[\Cl(U)]` is safe. -/
theorem plainClosure_safe {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    IsSafe (restrictSubspace (plainClosure U) U) :=
  (alg14Run_spec (plainClosure_alg14Run U)).1

/-- `plainClosure U` is contained in every `R` making `U[\R]` safe. -/
theorem plainClosure_subset_of_safe {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)}
    {R : Finset (Fin m)} (hR : IsSafe (restrictSubspace R U)) :
    plainClosure U ⊆ R :=
  (alg14Run_spec (plainClosure_alg14Run U)).2.1 R hR

/-- **Lemma 10 (Uniqueness of Plain Closure, *CCC '25* §2.2):**
Any inclusion-minimal set `S` with `U[\S]` safe equals `plainClosure U`. -/
theorem ei25_lemma10_plainClosure_unique {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ))
    (S : Finset (Fin m)) (hsafe : IsSafe (restrictSubspace S U))
    (hmin : ∀ S' : Finset (Fin m), S' ⊆ S → IsSafe (restrictSubspace S' U) → S' = S) :
    S = plainClosure U :=
  (hmin (plainClosure U) (plainClosure_subset_of_safe hsafe) (plainClosure_safe U)).symm

/-- **Lemma 11 (Monotonicity of Plain Closure, *CCC '25* §2.2):**
If `U₁ ≤ U₂`, then `Cl(U₁) ⊆ Cl(U₂)`. -/
theorem ei25_lemma11_plainClosure_mono {m ℓ : Nat}
    {U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)} (h : U₁ ≤ U₂) :
    plainClosure U₁ ⊆ plainClosure U₂ := by
  refine plainClosure_subset_of_safe fun W hW => ?_
  exact plainClosure_safe U₂ W (hW.trans (restrictSubspace_mono (plainClosure U₂) h))

/-- **Lemma 12 (Span Invariance of Plain Closure, *CCC '25* §2.2):**
Sets of linear forms with the same `𝔽₂`-span have identical plain closures. -/
theorem ei25_lemma12_plainClosure_span_invariant {m ℓ : Nat}
    {F₁ F₂ : Set (LinForm m ℓ)}
    (h : Submodule.span (ZMod 2) F₁ = Submodule.span (ZMod 2) F₂) :
    plainClosure (Submodule.span (ZMod 2) F₁) = plainClosure (Submodule.span (ZMod 2) F₂) := by
  rw [h]

/-- **Lemma 13 (Size Bound for Plain Closure, *CCC '25* §2.2):**
`|Cl(U)| + finrank (U[\Cl(U)]) ≤ finrank U`, and hence `|Cl(U)| ≤ finrank U`. -/
theorem ei25_lemma13_plainClosure_size_bound {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    (plainClosure U).card + Module.finrank (ZMod 2) (restrictSubspace (plainClosure U) U) ≤
      Module.finrank (ZMod 2) U :=
  (alg14Run_spec (plainClosure_alg14Run U)).2.2

/-- **Lemma 15 (Algorithm 14 Choice-Invariance, *CCC '25* §2.2):**
Every valid execution trace `Alg14Run U S` returns `S = plainClosure U` regardless of which
minimally dangerous subspace is chosen at each iteration. -/
theorem ei25_lemma15_alg14_invariant {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)}
    {S : Finset (Fin m)} (hrun : Alg14Run U S) :
    S = plainClosure U := by
  obtain ⟨hsafe, hsub, _⟩ := alg14Run_spec hrun
  exact Finset.Subset.antisymm (hsub (plainClosure U) (plainClosure_safe U))
    (plainClosure_subset_of_safe hsafe)

/-- **Corollary 16 (*CCC '25* §2.2):**
If `U'` is minimally dangerous in `U` with support `T = subspaceSupp U'`, then
`Cl(U) = T ∪ Cl(U[\T])`. -/
theorem ei25_cor16_plainClosure_step {m ℓ : Nat}
    {U U' : Submodule (ZMod 2) (LinForm m ℓ)} (hmin : IsMinimallyDangerous U U') :
    plainClosure U = subspaceSupp U' ∪ plainClosure (restrictSubspace (subspaceSupp U') U) :=
  (ei25_lemma15_alg14_invariant
    (Alg14Run.step U U' _ hmin (plainClosure_alg14Run _))).symm

/-- Iterated Corollary 16 across `U₁ ≤ U₂`: `Cl(U₂) = Cl(U₁) ∪ Cl(U₂[\Cl(U₁)])`. -/
theorem plainClosure_sup_split {m ℓ : Nat}
    {U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)} (h : U₁ ≤ U₂) :
    plainClosure U₂ = plainClosure U₁ ∪ plainClosure (restrictSubspace (plainClosure U₁) U₂) := by
  apply Finset.Subset.antisymm
  · refine plainClosure_subset_of_safe ?_
    rw [← restrictSubspace_comp]
    exact plainClosure_safe (restrictSubspace (plainClosure U₁) U₂)
  · refine Finset.union_subset (ei25_lemma11_plainClosure_mono h) ?_
    refine plainClosure_subset_of_safe ?_
    rw [restrictSubspace_comp, Finset.union_eq_right.mpr (ei25_lemma11_plainClosure_mono h)]
    exact plainClosure_safe U₂

/-- Plain closure of a safe subspace is `∅`. -/
theorem plainClosure_eq_empty_iff_safe {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    plainClosure U = ∅ ↔ IsSafe U := by
  constructor
  · intro h
    have hs := plainClosure_safe U
    rwa [h, restrictSubspace_empty] at hs
  · intro hs
    exact Finset.subset_empty.mp (plainClosure_subset_of_safe (by rwa [restrictSubspace_empty]))

end BlockLinearFormsAndPlainClosure

/-! ## Section 4: Amortized Closure (`Theorem 7`, `Lemmas 19–28`, & Example 6) -/

section AmortizedClosureEngine

private theorem finrank_span_singleton_le' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : V) : Module.finrank K (Submodule.span K ({v} : Set V)) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

private theorem exists_amortizedClosure_max {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    ∃ M : Finset (Fin m), Coverable (ZMod 2) (colSet U) M ∧
      ∀ A : Finset (Fin m), Coverable (ZMod 2) (colSet U) A → subsetLe A M :=
  (exists_unique_subsetLe_max (Coverable (ZMod 2) (colSet U)) ⟨∅, coverable_empty _⟩).exists

/-- **Amortized Closure `Cl~(U)` (*CCC '25* §2.4):** the unique `⪯`-maximal subset of `Fin m`
that is coverable with respect to the column family `colSet U` in `Dual U`. -/
noncomputable def amortizedClosure {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) : Finset (Fin m) :=
  Classical.choose (exists_amortizedClosure_max U)

/-- `amortizedClosure U` is coverable with respect to `colSet U`. -/
theorem amortizedClosure_coverable {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    Coverable (ZMod 2) (colSet U) (amortizedClosure U) :=
  (Classical.choose_spec (exists_amortizedClosure_max U)).1

/-- `amortizedClosure U` is `⪯`-maximal among all coverable subsets for `colSet U`. -/
theorem amortizedClosure_max {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ))
    {A : Finset (Fin m)} (hA : Coverable (ZMod 2) (colSet U) A) :
    subsetLe A (amortizedClosure U) :=
  (Classical.choose_spec (exists_amortizedClosure_max U)).2 A hA

/-- Characterization of `amortizedClosure U` as the unique `⪯`-maximal coverable set. -/
theorem amortizedClosure_eq_of_max {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ))
    {M : Finset (Fin m)} (hMcov : Coverable (ZMod 2) (colSet U) M)
    (hMmax : ∀ A : Finset (Fin m), Coverable (ZMod 2) (colSet U) A → subsetLe A M) :
    amortizedClosure U = M :=
  subsetLe_antisymm (hMmax _ (amortizedClosure_coverable U)) (amortizedClosure_max U hMcov)

/-- Every block in a coverable set for `colSet U` belongs to `subspaceSupp U`. -/
theorem coverable_subset_subspaceSupp {m ℓ : Nat} {U : Submodule (ZMod 2) (LinForm m ℓ)}
    {A : Finset (Fin m)} (hA : Coverable (ZMod 2) (colSet U) A) :
    A ⊆ subspaceSupp U := by
  intro i hi
  obtain ⟨v, hvW, hvli⟩ := hA
  have hne : v ⟨i, hi⟩ ≠ 0 := hvli.ne_zero ⟨i, hi⟩
  obtain ⟨j, hj⟩ := hvW ⟨i, hi⟩
  by_contra hnot
  apply hne
  rw [← hj]
  ext f
  simp only [colVec, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
  by_contra hnz
  exact hnot (mem_subspaceSupp_iff.mpr ⟨f.1, f.2, mem_formSupp_iff.mpr ⟨j, hnz⟩⟩)

/-- **Lemma 19 (Size Bound, *CCC '25* §2.4):** `|Cl~(U)| ≤ finrank U`. -/
theorem ei25_lemma19_amortizedClosure_size_bound {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    (amortizedClosure U).card ≤ Module.finrank (ZMod 2) U := by
  have h := coverable_card_le_finrank (amortizedClosure_coverable U)
  rwa [Subspace.dual_finrank_eq] at h

/-- **Lemma 20 (Span Invariance, *CCC '25* §2.4):**
Sets of linear forms with identical `𝔽₂`-span have identical amortized closures. -/
theorem ei25_lemma20_amortizedClosure_span_invariant {m ℓ : Nat}
    {F₁ F₂ : Set (LinForm m ℓ)}
    (h : Submodule.span (ZMod 2) F₁ = Submodule.span (ZMod 2) F₂) :
    amortizedClosure (Submodule.span (ZMod 2) F₁) =
      amortizedClosure (Submodule.span (ZMod 2) F₂) := by
  rw [h]

/-- **Theorem 21 (Lipschitz Continuity of Amortized Closure, *CCC '25* §2.4):**
Adding a single linear form `f` to `U` preserves `Cl~(U) ⊆ Cl~(U ⊔ span {f})` and increases its
cardinality by at most `1`. -/
theorem ei25_theorem21_amortizedClosure_lipschitz {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) (f : LinForm m ℓ) :
    amortizedClosure U ⊆ amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ∧
    (amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) \ amortizedClosure U).card ≤ 1 := by
  let U' := U ⊔ Submodule.span (ZMod 2) {f}
  let incl : U →ₗ[ZMod 2] U' := Submodule.inclusion le_sup_left
  let π : Module.Dual (ZMod 2) U' →ₗ[ZMod 2] Module.Dual (ZMod 2) U := incl.dualMap
  have hker : Module.finrank (ZMod 2) (LinearMap.ker π) ≤ 1 := by
    have hker_eq : LinearMap.ker π = (LinearMap.range incl).dualAnnihilator := by
      ext ψ
      simp only [π, LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range]
      constructor
      · intro h w hw; obtain ⟨u, rfl⟩ := hw; exact LinearMap.congr_fun h u
      · intro h; ext u; exact h (incl u) ⟨u, rfl⟩
    have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range incl)
    have hinj : Function.Injective incl := Submodule.inclusion_injective le_sup_left
    have hrg : Module.finrank (ZMod 2) (LinearMap.range incl) = Module.finrank (ZMod 2) U :=
      LinearMap.finrank_range_of_inj hinj
    have hsup_le : Module.finrank (ZMod 2) U' ≤ Module.finrank (ZMod 2) U + 1 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {f})
      have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({f} : Set (LinForm m ℓ))) ≤ 1 :=
        finrank_span_singleton_le' f
      dsimp only [U']
      omega
    rw [hker_eq]
    omega
  have himg : (fun i => π '' colSet U' i) = colSet U := by
    funext i
    ext ψ
    simp only [Set.mem_image, colSet, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨colVec U' (blockVar m ℓ i j), ⟨j, rfl⟩, rfl⟩
  refine ei25_theorem18_projection_continuity π hker (colSet U')
    (amortizedClosure U) (amortizedClosure U') ?_ ?_
    (amortizedClosure_coverable U') (fun A hA => amortizedClosure_max U' hA)
  · rw [himg]; exact amortizedClosure_coverable U
  · intro A hA; rw [himg] at hA; exact amortizedClosure_max U hA

/-- **Corollary 22 (Monotonicity, *CCC '25* §2.4):** If `U₁ ≤ U₂`, then `Cl~(U₁) ⊆ Cl~(U₂)`. -/
theorem ei25_cor22_amortizedClosure_mono {m ℓ : Nat}
    {U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)} (h : U₁ ≤ U₂) :
    amortizedClosure U₁ ⊆ amortizedClosure U₂ := by
  have hind : ∀ (k : Nat) (U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)),
      U₁ ≤ U₂ → Module.finrank (ZMod 2) U₂ - Module.finrank (ZMod 2) U₁ ≤ k →
      amortizedClosure U₁ ⊆ amortizedClosure U₂ := by
    intro k
    induction k with
    | zero =>
        intro U₁ U₂ hle hdiff
        have hfin_le := Submodule.finrank_mono hle
        have heq : U₁ = U₂ := Submodule.eq_of_le_of_finrank_eq hle (by omega)
        rw [heq]
    | succ k ih =>
        intro U₁ U₂ hle hdiff
        by_cases heq : U₁ = U₂
        · rw [heq]
        · have hex : ∃ f ∈ U₂, f ∉ U₁ := by
            by_contra hall; push Not at hall
            exact heq (le_antisymm hle hall)
          obtain ⟨f, hfU₂, hfU₁⟩ := hex
          let U₁' := U₁ ⊔ Submodule.span (ZMod 2) {f}
          have hle' : U₁' ≤ U₂ := sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfU₂))
          have hlt : Module.finrank (ZMod 2) U₁ < Module.finrank (ZMod 2) U₁' := by
            refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun hEq => ?_)
            have : f ∈ U₁' := Submodule.mem_sup_right (Submodule.subset_span rfl)
            rw [← hEq] at this
            exact hfU₁ this
          have hstep := (ei25_theorem21_amortizedClosure_lipschitz U₁ f).1
          exact hstep.trans (ih U₁' U₂ hle' (by omega))
  exact hind (Module.finrank (ZMod 2) U₂ - Module.finrank (ZMod 2) U₁) U₁ U₂ h le_rfl

/-- Iterated Lipschitz continuity: adding a subspace `V` increases `|Cl~|` by at most `finrank V`
(used directly in `Lemma 38`). -/
theorem ei25_amortizedClosure_sup_card_le {m ℓ : Nat}
    (U V : Submodule (ZMod 2) (LinForm m ℓ)) :
    (amortizedClosure (U ⊔ V)).card ≤ (amortizedClosure U).card + Module.finrank (ZMod 2) V := by
  have hind : ∀ (k : Nat) (U V : Submodule (ZMod 2) (LinForm m ℓ)),
      Module.finrank (ZMod 2) V ≤ k →
      (amortizedClosure (U ⊔ V)).card ≤ (amortizedClosure U).card + k := by
    intro k
    induction k with
    | zero =>
        intro U V hV
        have hV0 : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
        rw [hV0, sup_bot_eq, add_zero]
    | succ k ih =>
        intro U V hV
        by_cases hV0 : V = ⊥
        · rw [hV0, sup_bot_eq]; omega
        · obtain ⟨f, hfV, hf0⟩ : ∃ f ∈ V, f ≠ 0 := by
            by_contra hall; push Not at hall
            exact hV0 (eq_bot_iff.mpr hall)
          obtain ⟨W, hWcomp⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) ({f} : Set _))
          let V' := V ⊓ W
          have hVeq : V = Submodule.span (ZMod 2) {f} ⊔ V' := by
            apply le_antisymm
            · intro v hv
              have htop : v ∈ Submodule.span (ZMod 2) ({f} : Set _) ⊔ W := by
                rw [hWcomp.codisjoint.eq_top]; trivial
              obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp htop
              have haV : a ∈ V :=
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfV)) ha
              have hbV : b ∈ V := by
                have := Submodule.sub_mem V hv haV
                simpa using this
              exact Submodule.add_mem _ (Submodule.mem_sup_left ha)
                (Submodule.mem_sup_right ⟨hbV, hb⟩)
            · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfV)) inf_le_left
          have hdisj : Submodule.span (ZMod 2) ({f} : Set _) ⊓ V' = ⊥ := by
            rw [eq_bot_iff]
            intro x ⟨hx1, _, hxW⟩
            have : x ∈ Submodule.span (ZMod 2) ({f} : Set _) ⊓ W := ⟨hx1, hxW⟩
            rwa [hWcomp.disjoint.eq_bot] at this
          have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) {f}) V'
          rw [← hVeq, hdisj, finrank_bot, add_zero, finrank_span_singleton hf0] at hgrass
          have hstep := ei25_theorem21_amortizedClosure_lipschitz U f
          have hcard_step : (amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f})).card ≤
              (amortizedClosure U).card + 1 := by
            have := Finset.card_sdiff_add_card_eq_card hstep.1
            omega
          have hih := ih (U ⊔ Submodule.span (ZMod 2) {f}) V' (by omega)
          rw [hVeq, ← sup_assoc]
          omega
  exact hind (Module.finrank (ZMod 2) V) U V le_rfl

/-- A block subset `T : Finset (Fin m)` is *important* for `U` if `U` contains a safe subspace
`H ≤ U` with `subspaceSupp H = T` and `finrank H = T.card` (*CCC '25* §2.4.1). -/
def IsImportant {m ℓ : Nat} (U : Submodule (ZMod 2) (LinForm m ℓ)) (T : Finset (Fin m)) : Prop :=
  ∃ H ≤ U, IsSafe H ∧ subspaceSupp H = T ∧ Module.finrank (ZMod 2) H = T.card

/-- **Proposition 23 (*CCC '25* §2.4.1):**
If `U'` is minimally dangerous in `U`, then `subspaceSupp U'` is important for `U`. -/
theorem ei25_prop23_minDangerous_important {m ℓ : Nat}
    {U U' : Submodule (ZMod 2) (LinForm m ℓ)} (hmin : IsMinimallyDangerous U U') :
    IsImportant U (subspaceSupp U') := by
  classical
  let T := subspaceSupp U'
  have hlt : T.card < Module.finrank (ZMod 2) U' := hmin.2.1
  let b := Module.finBasis (ZMod 2) U'
  let emb : Fin T.card → Fin (Module.finrank (ZMod 2) U') :=
    fun i => ⟨i.val, lt_trans i.isLt hlt⟩
  have hemb_inj : Function.Injective emb := fun i j h =>
    Fin.ext (congrArg (fun x : Fin (Module.finrank (ZMod 2) U') => x.val) h)
  let v : Fin T.card → LinForm m ℓ := fun i => (b (emb i)).1
  have hv_li : LinearIndependent (ZMod 2) v :=
    (b.linearIndependent.comp emb hemb_inj).map' U'.subtype (Submodule.ker_subtype U')
  let H := Submodule.span (ZMod 2) (Set.range v)
  have hH_le_U' : H ≤ U' := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b (emb i)).2)
  have hH_dim : Module.finrank (ZMod 2) H = T.card := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hH_supp_le : subspaceSupp H ⊆ T := subspaceSupp_mono hH_le_U'
  have hH_safe : IsSafe H := by
    intro W hWH
    by_contra hltW
    push Not at hltW
    have hW_dim : Module.finrank (ZMod 2) W ≤ T.card :=
      (Submodule.finrank_mono hWH).trans hH_dim.le
    have hW_ss : subspaceSupp W ⊂ T :=
      Finset.ssubset_iff_subset_ne.mpr ⟨(subspaceSupp_mono hWH).trans hH_supp_le,
        fun heq => by rw [heq] at hltW; omega⟩
    exact hmin.2.2 W (hWH.trans (hH_le_U'.trans hmin.1)) hltW hW_ss
  have hH_supp_eq : subspaceSupp H = T := by
    have hle := hH_safe H le_rfl
    rw [hH_dim] at hle
    exact Finset.eq_of_subset_of_card_le hH_supp_le hle
  exact ⟨H, hH_le_U'.trans hmin.1, hH_safe, hH_supp_eq, hH_dim⟩

/-- **Lemma 24 (*CCC '25* §2.4.1):**
If `T` is important for `U`, then `Cl~(U) = T ∪ Cl~(U[\T])`. -/
theorem ei25_lemma24_important_split {m ℓ : Nat}
    {U : Submodule (ZMod 2) (LinForm m ℓ)} {T : Finset (Fin m)} (himp : IsImportant U T) :
    amortizedClosure U = T ∪ amortizedClosure (restrictSubspace T U) := by
  classical
  let R := amortizedClosure (restrictSubspace T U)
  have hR_disj : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro i hiT hiR
    have hsub := coverable_subset_subspaceSupp (amortizedClosure_coverable (restrictSubspace T U)) hiR
    rw [subspaceSupp_restrictSubspace] at hsub
    exact (Finset.mem_sdiff.mp hsub).2 hiT
  -- Step 1: `T ∪ R` is coverable with respect to `colSet U`.
  obtain ⟨H, hHU, hHsafe, hHsupp, hHdim⟩ := himp
  obtain ⟨A, hAcard, ⟨vH, hvHW, hvHli⟩⟩ := (ei25_theorem9_safe_iff_coverable_basis H).mp hHsafe
  have hA_eq_T : A = T := by
    have hsub : A ⊆ T := hHsupp ▸ coverable_subset_subspaceSupp ⟨vH, hvHW, hvHli⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  subst A
  have hjT_ex : ∀ i : T, ∃ j : Fin ℓ, colVec H (blockVar m ℓ i.1 j) = vH i := fun i => hvHW i
  choose jT hjT using hjT_ex
  obtain ⟨vR, hvRW, hvRli⟩ := amortizedClosure_coverable (restrictSubspace T U)
  have hjR_ex : ∀ i : R, ∃ j : Fin ℓ, colVec (restrictSubspace T U) (blockVar m ℓ i.1 j) = vR i :=
    fun i => hvRW i
  choose jR hjR using hjR_ex
  let w : (T ∪ R : Finset (Fin m)) → Module.Dual (ZMod 2) U := fun i =>
    if h : i.1 ∈ T then colVec U (blockVar m ℓ i.1 (jT ⟨i.1, h⟩))
    else colVec U (blockVar m ℓ i.1 (jR ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩))
  have hw_mem : ∀ i : (T ∪ R : Finset (Fin m)), w i ∈ colSet U i.1 := fun i => by
    dsimp only [w]
    by_cases h : i.1 ∈ T
    · simp only [h, ↓reduceDIte]; exact ⟨jT ⟨i.1, h⟩, rfl⟩
    · simp only [h, ↓reduceDIte]; exact ⟨jR ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩, rfl⟩
  have hw_li : LinearIndependent (ZMod 2) w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- First show `c i = 0` for all `i ∈ T` by evaluating on `H`.
    have hcT : ∀ i : T, c ⟨i.1, Finset.mem_union_left R i.2⟩ = 0 := by
      have hsumH : ∑ i : T, c ⟨i.1, Finset.mem_union_left R i.2⟩ • vH i = 0 := by
        ext h
        have h0 := LinearMap.congr_fun hc ⟨h.1, hHU h.2⟩
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h0 ⊢
        rw [← h0]
        symm
        have hfilt : ∑ i : (T ∪ R : Finset (Fin m)), c i * w i ⟨h.1, hHU h.2⟩ =
            ∑ i ∈ Finset.univ.filter (fun i : (T ∪ R : Finset (Fin m)) => i.1 ∈ T),
              c i * w i ⟨h.1, hHU h.2⟩ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hwi0 : w i ⟨h.1, hHU h.2⟩ = 0 := by
            simp only [w, hi, ↓reduceDIte, colVec, LinearMap.coe_mk, AddHom.coe_mk]
            by_contra hnz
            have : i.1 ∈ subspaceSupp H :=
              mem_subspaceSupp_iff.mpr ⟨h.1, h.2, mem_formSupp_iff.mpr ⟨_, hnz⟩⟩
            rw [hHsupp] at this
            exact hi this
          simp [hwi0]
        rw [hfilt]
        refine Finset.sum_bij
          (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : T))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Subtype.ext (congrArg (fun x : T => x.1) hab))
          (fun j _ => ⟨⟨j.1, Finset.mem_union_left R j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun i hi => by
            have hiT : i.1 ∈ T := (Finset.mem_filter.mp hi).2
            simp [w, hiT, ← hjT ⟨i.1, hiT⟩, colVec])
      exact Fintype.linearIndependent_iff.mp hvHli _ hsumH
    -- Next show `c i = 0` for all `i ∈ R` by evaluating on `U[\T]`.
    have hcR : ∀ i : R, c ⟨i.1, Finset.mem_union_right T i.2⟩ = 0 := by
      have hsumR : ∑ i : R, c ⟨i.1, Finset.mem_union_right T i.2⟩ • vR i = 0 := by
        ext ⟨g, hg⟩
        obtain ⟨f, hfU, rfl⟩ := hg
        have h0 := LinearMap.congr_fun hc ⟨f, hfU⟩
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h0 ⊢
        rw [← h0]
        symm
        have hfilt : ∑ i : (T ∪ R : Finset (Fin m)), c i * w i ⟨f, hfU⟩ =
            ∑ i ∈ Finset.univ.filter (fun i : (T ∪ R : Finset (Fin m)) => i.1 ∉ T),
              c i * w i ⟨f, hfU⟩ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          have hci := hcT ⟨i.1, hi⟩
          have : c i = 0 := by simpa using hci
          simp [this]
        rw [hfilt]
        refine Finset.sum_bij
          (fun i hi => (⟨i.1, (Finset.mem_union.mp i.2).resolve_left
            (Finset.mem_filter.mp hi).2⟩ : R))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Subtype.ext (congrArg (fun x : R => x.1) hab))
          (fun j _ => ⟨⟨j.1, Finset.mem_union_right T j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hR_disj j.2⟩, rfl⟩)
          (fun i hi => by
            have hiT : i.1 ∉ T := (Finset.mem_filter.mp hi).2
            simp [w, hiT, ← hjR ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hiT⟩,
              colVec, restrictFormLM_blockVar])
      exact Fintype.linearIndependent_iff.mp hvRli _ hsumR
    intro i
    by_cases hT : i.1 ∈ T
    · exact hcT ⟨i.1, hT⟩
    · exact hcR ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hT⟩
  have hcov_TR : Coverable (ZMod 2) (colSet U) (T ∪ R) := ⟨w, hw_mem, hw_li⟩
  -- Step 2: `amortizedClosure U \ T` is coverable for `colSet (U[\T])`, hence `⪯ R`.
  have hcov_sdiff : Coverable (ZMod 2) (colSet (restrictSubspace T U)) (amortizedClosure U \ T) := by
    obtain ⟨vU, hvUW, hvUli⟩ := coverable_mono Finset.sdiff_subset (amortizedClosure_coverable U)
    have hj_ex : ∀ i : (amortizedClosure U \ T : Finset (Fin m)),
        ∃ j : Fin ℓ, colVec U (blockVar m ℓ i.1 j) = vU i := fun i => hvUW i
    choose jU hjU using hj_ex
    refine ⟨fun i => colVec (restrictSubspace T U) (blockVar m ℓ i.1 (jU i)),
      fun i => ⟨jU i, rfl⟩, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsumU : ∑ i : (amortizedClosure U \ T : Finset (Fin m)), c i • vU i = 0 := by
      ext ⟨f, hfU⟩
      have h0 := LinearMap.congr_fun hc ⟨restrictFormLM T f, ⟨f, hfU, rfl⟩⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h0 ⊢
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hjU i]
      have hiT : i.1 ∉ T := (Finset.mem_sdiff.mp i.2).2
      simp [colVec, restrictFormLM_blockVar, hiT]
    exact Fintype.linearIndependent_iff.mp hvUli c hsumU
  have hle_R : subsetLe (amortizedClosure U \ T) R := amortizedClosure_max _ hcov_sdiff
  have hle_TR : subsetLe (amortizedClosure U) (T ∪ R) := by
    have h1 : subsetLe (amortizedClosure U) (T ∪ (amortizedClosure U \ T)) :=
      subsetLe_of_subset (fun x hx => by
        by_cases hxT : x ∈ T
        · exact Finset.mem_union_left _ hxT
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩))
    have h2 : subsetLe (T ∪ (amortizedClosure U \ T)) (T ∪ R) :=
      subsetLe_union_left T Finset.disjoint_sdiff hR_disj hle_R
    unfold subsetLe at h1 h2 ⊢
    omega
  exact subsetLe_antisymm hle_TR (amortizedClosure_max U hcov_TR)

/-- **Lemma 25 (*CCC '25* §2.4.1):**
If `U₁ ≤ U₂`, then `Cl~(U₂) = Cl(U₁) ∪ Cl~(U₂[\Cl(U₁)])`. -/
theorem ei25_lemma25_plain_split {m ℓ : Nat}
    {U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ)} (h : U₁ ≤ U₂) :
    amortizedClosure U₂ =
      plainClosure U₁ ∪ amortizedClosure (restrictSubspace (plainClosure U₁) U₂) := by
  have hind : ∀ {U₁ : Submodule (ZMod 2) (LinForm m ℓ)} {S : Finset (Fin m)},
      Alg14Run U₁ S → ∀ U₂ : Submodule (ZMod 2) (LinForm m ℓ), U₁ ≤ U₂ →
      amortizedClosure U₂ = S ∪ amortizedClosure (restrictSubspace S U₂) := by
    intro U₁ S hrun
    induction hrun with
    | done U hsafe =>
        intro U₂ _
        rw [Finset.empty_union, restrictSubspace_empty]
    | step U U' S' hmin hrest ih =>
        intro U₂ hle
        let T := subspaceSupp U'
        have himpU : IsImportant U T := ei25_prop23_minDangerous_important hmin
        have himpU₂ : IsImportant U₂ T := by
          obtain ⟨H, hHU, hHs, hHsupp, hHdim⟩ := himpU
          exact ⟨H, hHU.trans hle, hHs, hHsupp, hHdim⟩
        have hstep1 := ei25_lemma24_important_split himpU₂
        have hstep2 := ih (restrictSubspace T U₂) (restrictSubspace_mono T hle)
        rw [hstep1, hstep2, restrictSubspace_comp, Finset.union_assoc]
  exact hind (plainClosure_alg14Run U₁) U₂ h

/-- **Lemma 26 (*CCC '25* §2.4.1):** `Cl(U) ⊆ Cl~(U)`. -/
theorem ei25_lemma26_plain_subset_amortized {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    plainClosure U ⊆ amortizedClosure U := by
  rw [ei25_lemma25_plain_split (le_refl U)]
  exact Finset.subset_union_left

/-- **Lemma 27 (*CCC '25* §2.4.1):**
If `U` is safe and `U ⊔ span {f}` is not safe, then `Cl~(U ⊔ span {f}) = Cl~(U)`. -/
theorem ei25_lemma27_safe_becomes_unsafe {m ℓ : Nat}
    {U : Submodule (ZMod 2) (LinForm m ℓ)} {f : LinForm m ℓ}
    (hsafe : IsSafe U) (hns : ¬ IsSafe (U ⊔ Submodule.span (ZMod 2) {f})) :
    amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) = amortizedClosure U := by
  obtain ⟨H, hmin⟩ := exists_minimallyDangerous_of_not_safe hns
  let T := subspaceSupp H
  let H₀ := H ⊓ U
  have hH₀_le_H : H₀ ≤ H := inf_le_left
  have hH₀_le_U : H₀ ≤ U := inf_le_right
  have hdim_gap : Module.finrank (ZMod 2) H ≤ Module.finrank (ZMod 2) H₀ + 1 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H U
    have hsup_le : H ⊔ U ≤ U ⊔ Submodule.span (ZMod 2) {f} := sup_le hmin.1 le_sup_left
    have hsup_fin := Submodule.finrank_mono hsup_le
    have hU_plus := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {f})
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({f} : Set (LinForm m ℓ))) ≤ 1 :=
      finrank_span_singleton_le' f
    dsimp only [H₀]
    omega
  have hH₀_safe : IsSafe H₀ := fun W hW => hsafe W (hW.trans hH₀_le_U)
  have hH₀_supp_le : subspaceSupp H₀ ⊆ T := subspaceSupp_mono hH₀_le_H
  have hH₀_fin_le : Module.finrank (ZMod 2) H₀ ≤ (subspaceSupp H₀).card := hH₀_safe H₀ le_rfl
  have hcard_le : (subspaceSupp H₀).card ≤ T.card := Finset.card_le_card hH₀_supp_le
  have hHd : T.card < Module.finrank (ZMod 2) H := hmin.2.1
  have hH₀_fin_eq : Module.finrank (ZMod 2) H₀ = T.card := by omega
  have hH₀_supp_eq : subspaceSupp H₀ = T :=
    Finset.eq_of_subset_of_card_le hH₀_supp_le (by omega)
  have himpU : IsImportant U T := ⟨H₀, hH₀_le_U, hH₀_safe, hH₀_supp_eq, hH₀_fin_eq⟩
  have himpUf : IsImportant (U ⊔ Submodule.span (ZMod 2) {f}) T :=
    ⟨H₀, hH₀_le_U.trans le_sup_left, hH₀_safe, hH₀_supp_eq, hH₀_fin_eq⟩
  -- Pick `h ∈ H \ U`; since `H ≤ U ⊔ span {f}` over `ZMod 2`, `h = u + f` with `supp(h) ⊆ T`.
  have hH_ne : H₀ ≠ H := fun heq => by rw [heq] at hH₀_fin_eq; omega
  have hex_h : ∃ h ∈ H, h ∉ U := by
    by_contra hall; push Not at hall
    exact hH_ne (le_antisymm hH₀_le_H (le_inf le_rfl hall))
  obtain ⟨h, hhH, hhU⟩ := hex_h
  have hh_sup : h ∈ U ⊔ Submodule.span (ZMod 2) {f} := hmin.1 hhH
  obtain ⟨u, huU, v, hvSpan, huv⟩ := Submodule.mem_sup.mp hh_sup
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hvSpan
  have ha1 : a = 1 := by
    have hcases : a = 0 ∨ a = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a
    rcases hcases with rfl | rfl
    · exfalso; simp only [zero_smul, add_zero] at huv; rw [huv] at huU; exact hhU huU
    · rfl
  subst ha1
  rw [one_smul] at huv
  have hh_res0 : restrictFormLM T h = 0 := by
    have hmem : h ∈ suppSubspace H T :=
      mem_suppSubspace_iff.mpr ⟨hhH, fun i hi => mem_subspaceSupp_iff.mpr ⟨h, hhH, hi⟩⟩
    exact (Submodule.mem_inf.mp hmem).2
  have hf_res : restrictFormLM T f = restrictFormLM T u := by
    have hsum : restrictFormLM T u + restrictFormLM T f = 0 := by
      rw [← map_add, huv, hh_res0]
    have hadd2 : ∀ x : LinForm m ℓ, x + x = 0 := fun x => by
      ext i; exact (by decide : ∀ c : ZMod 2, c + c = 0) (x i)
    calc
      restrictFormLM T f = restrictFormLM T u + (restrictFormLM T u + restrictFormLM T f) := by
        rw [← add_assoc, hadd2, zero_add]
      _ = restrictFormLM T u := by rw [hsum, add_zero]
  have hres_eq : restrictSubspace T (U ⊔ Submodule.span (ZMod 2) {f}) = restrictSubspace T U := by
    rw [restrictSubspace_sup]
    refine sup_eq_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hf_res]
    exact Submodule.smul_mem _ c ⟨u, huU, rfl⟩
  rw [ei25_lemma24_important_split himpUf, hres_eq, ← ei25_lemma24_important_split himpU]

/-- **Lemma 28 (*CCC '25* §2.4.1; fixes reversed inclusion typo in `TR25-039` Lemma 2.17):**
If adding `f` strictly increases the plain closure (`Cl(U) ⊊ Cl(U ⊔ span {f})`), then the
amortized closure does NOT change (`Cl~(U ⊔ span {f}) = Cl~(U)`). -/
theorem ei25_lemma28_plain_growth_freezes_amortized {m ℓ : Nat}
    {U : Submodule (ZMod 2) (LinForm m ℓ)} {f : LinForm m ℓ}
    (hgrow : plainClosure U ⊂ plainClosure (U ⊔ Submodule.span (ZMod 2) {f})) :
    amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) = amortizedClosure U := by
  let C := plainClosure U
  have hsafe : IsSafe (restrictSubspace C U) := plainClosure_safe U
  have hns : ¬ IsSafe (restrictSubspace C U ⊔ Submodule.span (ZMod 2) {restrictFormLM C f}) := by
    intro hsafe'
    have hEq : restrictSubspace C (U ⊔ Submodule.span (ZMod 2) {f}) =
        restrictSubspace C U ⊔ Submodule.span (ZMod 2) {restrictFormLM C f} := by
      rw [restrictSubspace_sup]; congr 1
      unfold restrictSubspace
      rw [Submodule.map_span, Set.image_singleton]
    have hsub := plainClosure_subset_of_safe (R := C) (hEq.symm ▸ hsafe')
    exact not_lt_of_ge (Finset.card_le_card hsub) (Finset.card_lt_card hgrow)
  have hlem27 := ei25_lemma27_safe_becomes_unsafe hsafe hns
  have hEq : restrictSubspace C (U ⊔ Submodule.span (ZMod 2) {f}) =
      restrictSubspace C U ⊔ Submodule.span (ZMod 2) {restrictFormLM C f} := by
    rw [restrictSubspace_sup]; congr 1
    unfold restrictSubspace
    rw [Submodule.map_span, Set.image_singleton]
  rw [ei25_lemma25_plain_split (le_sup_left : U ≤ U ⊔ Submodule.span (ZMod 2) {f}),
    hEq, hlem27, ← ei25_lemma25_plain_split (le_refl U)]

/-- **Erratum `[EI25-E2]` Foundation (Case-2 Non-Membership Witness for Theorem 37):**
Whenever `Cl~(U ⊔ span {f}) ≠ Cl~(U)`, we simultaneously obtain:
1. `Cl(U ⊔ span {f}) = Cl(U)` (contrapositive of `Lemma 28`), AND
2. `f[\Cl(U)] ∉ U[\Cl(U)]` (by `Lemma 25`), guaranteeing that `Ψ ∧ (f = a)` has a solution
   agreeing with `π` on `Cl(U)` for BOTH choices of `a ∈ {0, 1}`. -/
theorem ei25_amortizedClosure_growth_witness {m ℓ : Nat}
    {U : Submodule (ZMod 2) (LinForm m ℓ)} {f : LinForm m ℓ}
    (hne : amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ≠ amortizedClosure U) :
    plainClosure (U ⊔ Submodule.span (ZMod 2) {f}) = plainClosure U ∧
    restrictFormLM (plainClosure U) f ∉ restrictSubspace (plainClosure U) U := by
  have hplain : plainClosure (U ⊔ Submodule.span (ZMod 2) {f}) = plainClosure U := by
    have hsub := ei25_lemma11_plainClosure_mono (le_sup_left : U ≤ U ⊔ Submodule.span (ZMod 2) {f})
    by_contra hne_cl
    have hss : plainClosure U ⊂ plainClosure (U ⊔ Submodule.span (ZMod 2) {f}) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne_cl⟩
    exact hne (ei25_lemma28_plain_growth_freezes_amortized hss)
  refine ⟨hplain, fun hmem => hne ?_⟩
  have hres_eq : restrictSubspace (plainClosure U) (U ⊔ Submodule.span (ZMod 2) {f}) =
      restrictSubspace (plainClosure U) U := by
    rw [restrictSubspace_sup]
    refine sup_eq_left.mpr ?_
    unfold restrictSubspace
    rw [Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff]
    exact hmem
  rw [ei25_lemma25_plain_split (le_sup_left : U ≤ U ⊔ Submodule.span (ZMod 2) {f}),
    hres_eq, ← ei25_lemma25_plain_split (le_refl U)]

/-- **Theorem 7 (*CCC '25* §1.2.2 — Master Amortized Closure Engine):**
Bundles all five headline properties of amortized closure:
(1) Size bound `|Cl~(U)| ≤ dim U`, (2) Span invariance, (3) Lipschitz continuity,
(4) Monotonicity, and (5a–5b) Plain-closure containment & freeze-on-plain-growth. -/
theorem ei25_theorem7_summary {m ℓ : Nat} :
    (∀ U : Submodule (ZMod 2) (LinForm m ℓ), (amortizedClosure U).card ≤ Module.finrank (ZMod 2) U) ∧
    (∀ F₁ F₂ : Set (LinForm m ℓ), Submodule.span (ZMod 2) F₁ = Submodule.span (ZMod 2) F₂ →
      amortizedClosure (Submodule.span (ZMod 2) F₁) =
        amortizedClosure (Submodule.span (ZMod 2) F₂)) ∧
    (∀ (U : Submodule (ZMod 2) (LinForm m ℓ)) (f : LinForm m ℓ),
      amortizedClosure U ⊆ amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) ∧
      (amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) \ amortizedClosure U).card ≤ 1) ∧
    (∀ U₁ U₂ : Submodule (ZMod 2) (LinForm m ℓ), U₁ ≤ U₂ →
      amortizedClosure U₁ ⊆ amortizedClosure U₂) ∧
    (∀ U : Submodule (ZMod 2) (LinForm m ℓ), plainClosure U ⊆ amortizedClosure U) ∧
    (∀ (U : Submodule (ZMod 2) (LinForm m ℓ)) (f : LinForm m ℓ),
      plainClosure U ⊂ plainClosure (U ⊔ Submodule.span (ZMod 2) {f}) →
      amortizedClosure (U ⊔ Submodule.span (ZMod 2) {f}) = amortizedClosure U) :=
  ⟨ei25_lemma19_amortizedClosure_size_bound,
   fun _ _ h => ei25_lemma20_amortizedClosure_span_invariant h,
   ei25_theorem21_amortizedClosure_lipschitz,
   fun _ _ h => ei25_cor22_amortizedClosure_mono h,
   ei25_lemma26_plain_subset_amortized,
   fun _ _ h => ei25_lemma28_plain_growth_freezes_amortized h⟩

/-- **Concrete Example 6 Witness (*CCC '25* §1.2.2, `m = 3, ℓ = 2`):**
On `f₁ = x_{2,1}`, `f₂ = x_{0,1}`, `f₃ = x_{1,1} + x_{2,0}`, `f₄ = x_{1,0}` (0-indexed blocks
`{0, 1, 2}`), plain closure jumps by `2` in a single step (`Cl({f₁,f₂,f₃}) = ∅` while
`Cl({f₁,f₂,f₃,f₄}) = {1, 2}`), whereas amortized closure advances smoothly by at most `1`:
`Cl~({f₁}) = {2}`, `Cl~({f₁,f₂}) = {0, 2}`, `Cl~({f₁,f₂,f₃}) = {0, 1, 2}`,
`Cl~({f₁,f₂,f₃,f₄}) = {0, 1, 2}`. -/
theorem ei25_example6_plain_jump_vs_amortized_lipschitz :
    let f1 : LinForm 3 2 := ![0, 0, 0, 0, 0, 1]
    let f2 : LinForm 3 2 := ![0, 1, 0, 0, 0, 0]
    let f3 : LinForm 3 2 := ![0, 0, 0, 1, 1, 0]
    let f4 : LinForm 3 2 := ![0, 0, 1, 0, 0, 0]
    let U1 := Submodule.span (ZMod 2) ({f1} : Set (LinForm 3 2))
    let U2 := Submodule.span (ZMod 2) ({f1, f2} : Set (LinForm 3 2))
    let U3 := Submodule.span (ZMod 2) ({f1, f2, f3} : Set (LinForm 3 2))
    let U4 := Submodule.span (ZMod 2) ({f1, f2, f3, f4} : Set (LinForm 3 2))
    plainClosure U3 = ∅ ∧
    plainClosure U4 = ({1, 2} : Finset (Fin 3)) ∧
    amortizedClosure U1 = ({2} : Finset (Fin 3)) ∧
    amortizedClosure U2 = ({0, 2} : Finset (Fin 3)) ∧
    amortizedClosure U3 = ({0, 1, 2} : Finset (Fin 3)) ∧
    amortizedClosure U4 = ({0, 1, 2} : Finset (Fin 3)) := by
  intro f1 f2 f3 f4 U1 U2 U3 U4
  have h1_mem : f1 ∈ U3 := Submodule.subset_span (by simp)
  have h2_mem : f2 ∈ U3 := Submodule.subset_span (by simp)
  have h3_mem : f3 ∈ U3 := Submodule.subset_span (by simp)
  -- Helper: `colVec U x` for `x = 1, 3, 5` are independent on `U3` (and hence on `U4`).
  have hU3_cov : Coverable (ZMod 2) (colSet U3) ({0, 1, 2} : Finset (Fin 3)) := by
    refine ⟨fun i => colVec U3 (blockVar 3 2 i.1 1), fun i => ⟨1, rfl⟩, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := LinearMap.congr_fun hc ⟨f2, h2_mem⟩
    have h1 := LinearMap.congr_fun hc ⟨f3, h3_mem⟩
    have h2 := LinearMap.congr_fun hc ⟨f1, h1_mem⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      colVec, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1 h2
    have hsum : ∀ (g : LinForm 3 2),
        ∑ k : ({0, 1, 2} : Finset (Fin 3)), c k * g (blockVar 3 2 k.1 1) =
        c ⟨0, by decide⟩ * g 1 + c ⟨1, by decide⟩ * g 3 + c ⟨2, by decide⟩ * g 5 := fun g => by
      have hcard : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      have hfin := Fin.sum_univ_three (fun k : Fin 3 =>
        c ⟨k, by rw [hcard]; exact Finset.mem_univ k⟩ * g (blockVar 3 2 k 1))
      have heq : ∑ k : ({0, 1, 2} : Finset (Fin 3)), c k * g (blockVar 3 2 k.1 1) =
          ∑ k : Fin 3, c ⟨k, by rw [hcard]; exact Finset.mem_univ k⟩ * g (blockVar 3 2 k 1) := by
        refine Finset.sum_nbij' (fun k => k.1) (fun k => ⟨k, by rw [hcard]; exact Finset.mem_univ k⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      rw [heq, hfin]
      rfl
    rw [hsum f2] at h0; rw [hsum f3] at h1; rw [hsum f1] at h2
    simp only [f1, f2, f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hc0 : c ⟨0, by decide⟩ = 0 := by simpa using h0
    have hc1 : c ⟨1, by decide⟩ = 0 := by simpa using h1
    have hc2 : c ⟨2, by decide⟩ = 0 := by simpa using h2
    rcases i with ⟨⟨iv, hiv⟩, hi⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hc2
  have hU3_dim : Module.finrank (ZMod 2) U3 = 3 := by
    have hge : 3 ≤ Module.finrank (ZMod 2) U3 := by
      have := coverable_card_le_finrank hU3_cov
      rw [Subspace.dual_finrank_eq] at this
      exact this
    have hle : Module.finrank (ZMod 2) U3 ≤ 3 := by
      have hrg : U3 = Submodule.span (ZMod 2) (Set.range (![f1, f2, f3] : Fin 3 → LinForm 3 2)) := by
        dsimp only [U3]; congr 1; ext y
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp
      rw [hrg]
      exact (finrank_span_le_card (R := ZMod 2) (Set.range (![f1, f2, f3] : Fin 3 → LinForm 3 2))).trans
        (by simpa using Fintype.card_range_le (![f1, f2, f3] : Fin 3 → LinForm 3 2))
    omega
  have hU3_safe : IsSafe U3 :=
    (ei25_theorem9_safe_iff_coverable_basis U3).mpr ⟨{0, 1, 2}, by rw [hU3_dim]; decide, hU3_cov⟩
  have hCl3 : plainClosure U3 = ∅ := (plainClosure_eq_empty_iff_safe U3).mpr hU3_safe
  have hClTilde3 : amortizedClosure U3 = {0, 1, 2} :=
    amortizedClosure_eq_of_max U3 hU3_cov fun A _ => subsetLe_of_subset (fun x _ => by
      fin_cases x <;> decide)
  have hU3_le_U4 : U3 ≤ U4 := Submodule.span_mono (fun x hx => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> tauto)
  have hClTilde4 : amortizedClosure U4 = {0, 1, 2} := by
    have hsub := ei25_cor22_amortizedClosure_mono hU3_le_U4
    rw [hClTilde3] at hsub
    exact Finset.Subset.antisymm (fun x _ => by fin_cases x <;> decide) hsub
  have hU1_supp : subspaceSupp U1 = {2} := by
    have hcoe : (({f1} : Finset (LinForm 3 2)) : Set (LinForm 3 2)) = {f1} := by simp
    dsimp only [U1]; rw [← hcoe, subspaceSupp_span_finset]
    ext i; fin_cases i <;> simp [f1, formSupp, blockVar]
  have hClTilde1 : amortizedClosure U1 = {2} := by
    have hcov1 : Coverable (ZMod 2) (colSet U1) {2} := by
      refine ⟨fun _ => colVec U1 (blockVar 3 2 2 1), fun i => ⟨1, by
        have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; rw [hi]⟩, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := LinearMap.congr_fun hc ⟨f1, Submodule.subset_span rfl⟩
      have hi : i = ⟨2, Finset.mem_singleton_self 2⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
      subst hi
      simp only [Finset.univ_unique, Finset.sum_singleton, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, colVec, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have hdef : (default : ({2} : Finset (Fin 3))) = ⟨2, Finset.mem_singleton_self 2⟩ := rfl
      rw [hdef] at h0
      simpa [f1, blockVar] using h0
    exact amortizedClosure_eq_of_max U1 hcov1 fun A hA =>
      subsetLe_of_subset ((coverable_subset_subspaceSupp hA).trans (by rw [hU1_supp]))
  have hU2_supp : subspaceSupp U2 = {0, 2} := by
    have hcoe : (({f1, f2} : Finset (LinForm 3 2)) : Set (LinForm 3 2)) = {f1, f2} := by simp
    dsimp only [U2]; rw [← hcoe, subspaceSupp_span_finset]
    ext i; fin_cases i <;> simp [f1, f2, formSupp, blockVar]
  have hClTilde2 : amortizedClosure U2 = {0, 2} := by
    have hcov2 : Coverable (ZMod 2) (colSet U2) ({0, 2} : Finset (Fin 3)) := by
      refine ⟨fun i => colVec U2 (blockVar 3 2 i.1 1), fun i => ⟨1, rfl⟩, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := LinearMap.congr_fun hc ⟨f2, Submodule.subset_span (by simp)⟩
      have h2 := LinearMap.congr_fun hc ⟨f1, Submodule.subset_span (by simp)⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
        colVec, LinearMap.coe_mk, AddHom.coe_mk] at h0 h2
      have hsum : ∀ g : LinForm 3 2,
          ∑ k : ({0, 2} : Finset (Fin 3)), c k * g (blockVar 3 2 k.1 1) =
          c ⟨0, by decide⟩ * g 1 + c ⟨2, by decide⟩ * g 5 := fun g => by
        have hpair : (Finset.univ : Finset ({0, 2} : Finset (Fin 3))) =
            {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
        rw [hpair, Finset.sum_pair (by decide)]
        rfl
      rw [hsum f2] at h0; rw [hsum f1] at h2
      simp only [f1, f2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h2
      rcases Finset.mem_insert.mp i.2 with h | h
      · have hi : i = ⟨0, by decide⟩ := Subtype.ext h; subst hi; simpa using h0
      · have hi : i = ⟨2, by decide⟩ := Subtype.ext (Finset.mem_singleton.mp h)
        subst hi; simpa using h2
    exact amortizedClosure_eq_of_max U2 hcov2 fun A hA =>
      subsetLe_of_subset ((coverable_subset_subspaceSupp hA).trans (by rw [hU2_supp]))
  -- Show `plainClosure U4 = {1, 2}`: `{f1, f3, f4}` has dimension 3 and support `{1, 2}` (size 2).
  have hCl4 : plainClosure U4 = ({1, 2} : Finset (Fin 3)) := by
    let D := Submodule.span (ZMod 2) ({f1, f3, f4} : Set (LinForm 3 2))
    have hD_le : D ≤ U4 := Submodule.span_mono (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> tauto)
    have hD_supp : subspaceSupp D = ({1, 2} : Finset (Fin 3)) := by
      have hcoe : (({f1, f3, f4} : Finset (LinForm 3 2)) : Set (LinForm 3 2)) = {f1, f3, f4} := by
        simp
      dsimp only [D]; rw [← hcoe, subspaceSupp_span_finset]
      ext i; fin_cases i <;> simp [f1, f3, f4, formSupp, blockVar]
    have hD_dim : Module.finrank (ZMod 2) D = 3 := by
      have hli : LinearIndependent (ZMod 2) (![f1, f3, f4] : Fin 3 → LinForm 3 2) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have e5 := congrFun hc 5
        have e3 := congrFun hc 3
        have e2 := congrFun hc 2
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          f1, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e5 e3 e2
        fin_cases i
        · simpa using e5
        · simpa using e3
        · simpa using e2
      have hrg : Set.range (![f1, f3, f4] : Fin 3 → LinForm 3 2) = {f1, f3, f4} := by
        ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      have hD_eq : D = Submodule.span (ZMod 2) (Set.range (![f1, f3, f4] : Fin 3 → LinForm 3 2)) := by
        dsimp only [D]; rw [hrg]
      rw [hD_eq, finrank_span_eq_card hli, Fintype.card_fin]
    have hsafe_12 : IsSafe (restrictSubspace ({1, 2} : Finset (Fin 3)) U4) := by
      have hres_eq : restrictSubspace ({1, 2} : Finset (Fin 3)) U4 =
          Submodule.span (ZMod 2) ({f2} : Set (LinForm 3 2)) := by
        apply le_antisymm
        · rintro _ ⟨g, hg, rfl⟩
          have hf10 : restrictFormLM ({1, 2} : Finset (Fin 3)) f1 = 0 := by
            ext x; fin_cases x <;> decide
          have hf30 : restrictFormLM ({1, 2} : Finset (Fin 3)) f3 = 0 := by
            ext x; fin_cases x <;> decide
          have hf40 : restrictFormLM ({1, 2} : Finset (Fin 3)) f4 = 0 := by
            ext x; fin_cases x <;> decide
          have hf2id : restrictFormLM ({1, 2} : Finset (Fin 3)) f2 = f2 := by
            ext x; fin_cases x <;> decide
          refine Submodule.span_induction (p := fun y _ =>
              restrictFormLM ({1, 2} : Finset (Fin 3)) y ∈ Submodule.span (ZMod 2) {f2})
            ?_ ?_ ?_ ?_ hg
          · rintro y (rfl | rfl | rfl | rfl)
            · rw [hf10]; exact Submodule.zero_mem _
            · rw [hf2id]; exact Submodule.subset_span rfl
            · rw [hf30]; exact Submodule.zero_mem _
            · rw [hf40]; exact Submodule.zero_mem _
          · simp
          · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          refine ⟨f2, Submodule.subset_span (by simp), ?_⟩
          ext x; fin_cases x <;> decide
      rw [hres_eq]
      intro W hW
      by_cases hW0 : W = ⊥
      · rw [hW0, finrank_bot]; exact Nat.zero_le _
      · have hle1 : Module.finrank (ZMod 2) W ≤ 1 :=
          (Submodule.finrank_mono hW).trans (finrank_span_singleton_le' f2)
        have hpos : 0 < (subspaceSupp W).card := by
          obtain ⟨g, hgW, hg0⟩ : ∃ g ∈ W, g ≠ 0 := by
            by_contra hall; push Not at hall; exact hW0 (eq_bot_iff.mpr hall)
          obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
            by_contra hall; push Not at hall; exact hg0 (funext hall)
          exact Finset.card_pos.mpr ⟨blockOfVar x, mem_subspaceSupp_iff.mpr ⟨g, hgW,
            mem_formSupp_iff.mpr ⟨coordOfVar x, by rwa [blockVar_blockOfVar_coordOfVar]⟩⟩⟩
        omega
    have hsub_12 : plainClosure U4 ⊆ {1, 2} := plainClosure_subset_of_safe hsafe_12
    have h12_sub : ({1, 2} : Finset (Fin 3)) ⊆ plainClosure U4 := by
      have hminD : IsMinimallyDangerous U4 D := by
        refine ⟨hD_le, by unfold IsDangerousSubspace; rw [hD_supp, hD_dim]; decide, ?_⟩
        intro W hWU4 hWd hWss
        have hWcard : (subspaceSupp W).card ≤ 1 := by
          have := Finset.card_lt_card hWss; rw [hD_supp] at this
          have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
          omega
        -- `suppSubspace U4 {1}` is `span {f4}` (dim 1) and `suppSubspace U4 {2}` is `span {f1}` (dim 1).
        have hWsub : subspaceSupp W ⊆ ({1, 2} : Finset (Fin 3)) := hD_supp ▸ hWss.subset
        have hdim_le1 : Module.finrank (ZMod 2) W ≤ (subspaceSupp W).card := by
          -- Every `w ∈ W` has `w ∈ suppSubspace U4 (subspaceSupp W)`
          have hsub_sp : W ≤ suppSubspace U4 (subspaceSupp W) := fun g hg =>
            mem_suppSubspace_iff.mpr ⟨hWU4 hg, fun i hi => mem_subspaceSupp_iff.mpr ⟨g, hg, hi⟩⟩
          -- Check the 3 proper subsets of `{1, 2}`: `∅`, `{1}`, `{2}`
          have hcases : subspaceSupp W = ∅ ∨ subspaceSupp W = {1} ∨ subspaceSupp W = {2} := by
            by_cases h1 : (1 : Fin 3) ∈ subspaceSupp W <;> by_cases h2 : (2 : Fin 3) ∈ subspaceSupp W
            · exfalso
              have heq : subspaceSupp W = {1, 2} := by
                refine Finset.Subset.antisymm hWsub fun x hx => ?_
                rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact h1
                · rw [Finset.mem_singleton.mp hx2]; exact h2
              rw [heq] at hWcard; simp at hWcard
            · right; left
              refine Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr h1)
              rcases Finset.mem_insert.mp (hWsub hx) with rfl | hx2
              · exact Finset.mem_singleton_self 1
              · exact absurd (Finset.mem_singleton.mp hx2 ▸ hx) h2
            · right; right
              refine Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr h2)
              rcases Finset.mem_insert.mp (hWsub hx) with rfl | hx2
              · exact absurd hx h1
              · exact hx2
            · left
              refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
              rcases Finset.mem_insert.mp (hWsub hx) with rfl | hx2
              · exact h1 hx
              · exact h2 (Finset.mem_singleton.mp hx2 ▸ hx)
          rcases hcases with hE | hS1 | hS2
          · have hbot : suppSubspace U4 ∅ = ⊥ := by
              rw [eq_bot_iff]; intro g hg; ext x
              by_contra hnz
              exact Finset.notMem_empty (blockOfVar x) ((mem_suppSubspace_iff.mp hg).2
                (mem_formSupp_iff.mpr ⟨coordOfVar x, by rwa [blockVar_blockOfVar_coordOfVar]⟩))
            rw [hE] at hsub_sp ⊢; rw [hbot] at hsub_sp
            rw [le_bot_iff.mp hsub_sp, finrank_bot]; exact Nat.zero_le _
          · have hle_f4 : suppSubspace U4 {1} ≤ Submodule.span (ZMod 2) {f4} := by
              intro g hg
              obtain ⟨hgU4, hgsupp⟩ := mem_suppSubspace_iff.mp hg
              -- Every `g ∈ U4` has `g = a1 f1 + a2 f2 + a3 f3 + a4 f4`, and `g 1 = a2, g 5 = a1, g 4 = a3`
              have hrg4 : U4 = Submodule.span (ZMod 2) (Set.range (![f1, f2, f3, f4] : Fin 4 → LinForm 3 2)) := by
                dsimp only [U4]; congr 1; ext y; simp only [Set.mem_range, Set.mem_insert_iff,
                  Set.mem_singleton_iff]
                constructor
                · rintro (rfl | rfl | rfl | rfl)
                  · exact ⟨0, rfl⟩
                  · exact ⟨1, rfl⟩
                  · exact ⟨2, rfl⟩
                  · exact ⟨3, rfl⟩
                · rintro ⟨k, rfl⟩; fin_cases k <;> simp
              rw [hrg4, Submodule.mem_span_range_iff_exists_fun] at hgU4
              obtain ⟨a, ha⟩ := hgU4
              have hg_eval : ∀ idx : Fin 6, g idx =
                  a 0 * f1 idx + a 1 * f2 idx + a 2 * f3 idx + a 3 * f4 idx := fun idx => by
                rw [← ha]; simp [Fin.sum_univ_four]
              have ha0 : a 0 = 0 := by
                have h5 : g 5 = 0 := by
                  by_contra hnz
                  have : (2 : Fin 3) ∈ formSupp g := mem_formSupp_iff.mpr ⟨1, hnz⟩
                  have := hgsupp this; simp at this
                have := hg_eval 5; simp [f1, f2, f3, f4, h5] at this; exact this.symm
              have ha1 : a 1 = 0 := by
                have h1 : g 1 = 0 := by
                  by_contra hnz
                  have : (0 : Fin 3) ∈ formSupp g := mem_formSupp_iff.mpr ⟨1, hnz⟩
                  have := hgsupp this; simp at this
                have := hg_eval 1; simp [f1, f2, f3, f4, h1] at this; exact this.symm
              have ha2 : a 2 = 0 := by
                have h4 : g 4 = 0 := by
                  by_contra hnz
                  have : (2 : Fin 3) ∈ formSupp g := mem_formSupp_iff.mpr ⟨0, hnz⟩
                  have := hgsupp this; simp at this
                have := hg_eval 4; simp [f1, f2, f3, f4, h4] at this; exact this.symm
              rw [← ha, Fin.sum_univ_four, ha0, ha1, ha2]
              simp only [zero_smul, zero_add]
              exact Submodule.smul_mem _ (a 3) (Submodule.subset_span rfl)
            rw [hS1] at hsub_sp ⊢
            exact (Submodule.finrank_mono (hsub_sp.trans hle_f4)).trans (finrank_span_singleton_le' f4)
          · have hle_f1 : suppSubspace U4 {2} ≤ Submodule.span (ZMod 2) {f1} := by
              intro g hg
              obtain ⟨hgU4, hgsupp⟩ := mem_suppSubspace_iff.mp hg
              have hrg4 : U4 = Submodule.span (ZMod 2) (Set.range (![f1, f2, f3, f4] : Fin 4 → LinForm 3 2)) := by
                dsimp only [U4]; congr 1; ext y; simp only [Set.mem_range, Set.mem_insert_iff,
                  Set.mem_singleton_iff]
                constructor
                · rintro (rfl | rfl | rfl | rfl)
                  · exact ⟨0, rfl⟩
                  · exact ⟨1, rfl⟩
                  · exact ⟨2, rfl⟩
                  · exact ⟨3, rfl⟩
                · rintro ⟨k, rfl⟩; fin_cases k <;> simp
              rw [hrg4, Submodule.mem_span_range_iff_exists_fun] at hgU4
              obtain ⟨a, ha⟩ := hgU4
              have hg_eval : ∀ idx : Fin 6, g idx =
                  a 0 * f1 idx + a 1 * f2 idx + a 2 * f3 idx + a 3 * f4 idx := fun idx => by
                rw [← ha]; simp [Fin.sum_univ_four]
              have ha1 : a 1 = 0 := by
                have h1 : g 1 = 0 := by
                  by_contra hnz
                  have : (0 : Fin 3) ∈ formSupp g := mem_formSupp_iff.mpr ⟨1, hnz⟩
                  have := hgsupp this; simp at this
                have := hg_eval 1; simp [f1, f2, f3, f4, h1] at this; exact this.symm
              have ha2 : a 2 = 0 := by
                have h3 : g 3 = 0 := by
                  by_contra hnz
                  have : (1 : Fin 3) ∈ formSupp g := mem_formSupp_iff.mpr ⟨1, hnz⟩
                  have := hgsupp this; simp at this
                have := hg_eval 3; simp [f1, f2, f3, f4, h3] at this; exact this.symm
              have ha3 : a 3 = 0 := by
                have h2 : g 2 = 0 := by
                  by_contra hnz
                  have : (1 : Fin 3) ∈ formSupp g := mem_formSupp_iff.mpr ⟨0, hnz⟩
                  have := hgsupp this; simp at this
                have := hg_eval 2; simp [f1, f2, f3, f4, h2] at this; exact this.symm
              rw [← ha, Fin.sum_univ_four, ha1, ha2, ha3]
              simp only [zero_smul, add_zero]
              exact Submodule.smul_mem _ (a 0) (Submodule.subset_span rfl)
            rw [hS2] at hsub_sp ⊢
            exact (Submodule.finrank_mono (hsub_sp.trans hle_f1)).trans (finrank_span_singleton_le' f1)
        unfold IsDangerousSubspace at hWd
        omega
      have := minimallyDangerous_supp_subset_of_safe_restrict hminD (plainClosure_safe U4)
      rwa [hD_supp] at this
    exact Finset.Subset.antisymm hsub_12 h12_sub
  exact ⟨hCl3, hCl4, hClTilde1, hClTilde2, hClTilde3, hClTilde4⟩

end AmortizedClosureEngine

end PNP.EI25ClosureAndAmortizedClosureCore
