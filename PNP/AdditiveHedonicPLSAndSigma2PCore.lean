/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HedonicStabilityLatticeAndPotentialCore
import PNP.T12PLSCore
import PNP.Wrathall76QBFkCompletenessCore
import PNP.Stockmeyer76CollapseAndPSpaceCore
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Additive Hedonic Games: Gairing–Savani `PLS` & Woeginger `Σ₂ᵖ` Completeness

Establishes the higher-complexity classification pillars for Additively Separable Hedonic Games (ASHGs), bridging
into `PNP.T12PLSCore`, `PNP.Wrathall76QBFkCompletenessCore`, and `PNP.Stockmeyer76CollapseAndPSpaceCore`:

1. **Gairing–Savani (2019) Tight `PLS` Reduction & `T¹₂` Bridge (Section 1):** formalizes M. Gairing & R. Savani,
   *"Computing Stable Outcomes in Symmetric Additively Separable Hedonic Games"*, *Math. Oper. Res.*
   **44**(3):1101–1121 (2019), `doi:10.1287/moor.2018.0960`. Builds `maxCutToSymASHG` (`LocalMaxCut → (n + 2)`-player
   symmetric ASHG with repelling anchors `{a₀, a₁}`), proves affine potential preservation
   (`doublePotential_cutToPartition`), exact bijection and sound projection (`gs19_maxCut_iff_symASHG_nashStable`,
   `gs19_nashStable_proj_localMaxCut`), negative-weight necessity (`gs19_nonneg_weights_trivial_o1_ns`), and a live
   `T¹₂`/`BinaryMachine` bridge via `symASHGCutFlipPLS` (`gs19_symASHG_t12_pls_bridge`).
2. **Fixed-Width Signed ASHG Codec & `Σ₂ᵖ` Membership (Section 2):** defines `ASHGTable`, `encodeASHGTable`,
   `decodeASHGTable`, and `ASHGCoreExistLang`, proving `ashgCoreExist_in_sigma2 : InQuantSigma 2 ASHGCoreExistLang`
   via the concrete `BoolProg` ripple-carry prefix-sum verifier `ashgSigma2VerifierProg`.
3. **Woeginger (2013) `Σ₂ᵖ`-Completeness & `Stockmeyer76` Bridge (Section 3):** formalizes G. J. Woeginger, *"Core
   stability in hedonic coalition formation"*, *Math. Soc. Sci.* **65**(2):101–104 (2013),
   `doi:10.1016/j.mathsocsci.2012.10.001`. Builds the polytime `WordProg` transducer `woegingerReduceProg` reducing
   `QBFkLang 2` (`∃ X ∀ Y, 3-DNF`) to `ASHGCoreExistLang` via a `C₅` guardian (`c5_asymmetric_ashg_empty_core`),
   trigger `z`, `X`/`Y` gadgets, and cube players, proving `woeginger13_ashg_core_sigma2_complete` via
   `wrathall76_qbfk_complete_for_all_k 2` and bridging into `PNP.Stockmeyer76CollapseAndPSpaceCore`.

## Prior Art Attribution
- Gairing & Savani (2019), `doi:10.1287/moor.2018.0960`; Woeginger (2013), `doi:10.1016/j.mathsocsci.2012.10.001`.
- Distinct from two-person stable roommates (`Even n` pairs) in `https://github.com/cslib-community/complexitylib`
  (`Roommates.lean`, commit `6992f3ef`) and definitions-only hedonic core specifications in
  `https://github.com/facebookresearch/atlas-lean` (`HedonicCoreStablePartitionDefs.lean`, commit `ecdb4691`).
-/

set_option autoImplicit false
namespace PNP.AdditiveHedonicPLSAndSigma2PCore
open Finset
open PNP.HedonicStabilityLatticeAndPotentialCore
open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Wrathall76QBFkCompletenessCore
/-! ## Section 1: Gairing–Savani (2019) `LocalMaxCut → Symmetric ASHG` Tight `PLS` Reduction -/
/-- Undirected weighted graph on `Fin n` with nonnegative weights and zero self-loops (`LocalMaxCut` input). -/
structure WeightedGraph (n : ℕ) where
  w : Fin n → Fin n → ℕ
  w_self : ∀ u, w u u = 0
  w_symm : ∀ u v, w u v = w v u
/-- Twice the undirected cut weight of a 2-partition `c : Fin n → Bool` in `G`. -/
def doubleCutWeight {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if c u ≠ c v then G.w u v else 0
/-- Total directed edge weight `∑_u ∑_v G.w u v` of `G`. -/
def totalDirectedWeight {n : ℕ} (G : WeightedGraph n) : ℕ := ∑ u : Fin n, ∑ v : Fin n, G.w u v
/-- Single-vertex flip `flipVertex c u` moving vertex `u` to the opposite side of cut `c`. -/
def flipVertex {n : ℕ} (c : Fin n → Bool) (u : Fin n) : Fin n → Bool := fun v => if v = u then !(c u) else c v
/-- Sum of edge weights from `u` to vertices on the same side of cut `c`. -/
def sameSideWeight {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) (u : Fin n) : ℕ :=
  ∑ v : Fin n, if c v = c u then G.w u v else 0
/-- Sum of edge weights from `u` to vertices on the opposite side of cut `c`. -/
def oppSideWeight {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) (u : Fin n) : ℕ :=
  ∑ v : Fin n, if c v ≠ c u then G.w u v else 0
/-- A cut `c` is a `LocalMaxCut` of `G` iff no single-vertex flip strictly increases the cut weight. -/
def IsLocalMaxCut {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) : Prop :=
  ∀ u : Fin n, doubleCutWeight G (flipVertex c u) ≤ doubleCutWeight G c
/-- Single-flip identity: flipping `u` changes `doubleCutWeight` by `2 * (sameSideWeight - oppSideWeight)`. -/
theorem doubleCutWeight_flipVertex {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) (u : Fin n) :
    (doubleCutWeight G (flipVertex c u) : ℤ) - (doubleCutWeight G c : ℤ) =
      2 * ((sameSideWeight G c u : ℤ) - (oppSideWeight G c u : ℤ)) := by
  unfold doubleCutWeight sameSideWeight oppSideWeight; push_cast; rw [← Finset.sum_sub_distrib]
  let d : Fin n → ℤ := fun x => (if c x = c u then (G.w u x : ℤ) else 0) - (if c x ≠ c u then (G.w u x : ℤ) else 0)
  have hterm : ∀ x : Fin n, ((∑ y : Fin n, if flipVertex c u x ≠ flipVertex c u y then (G.w x y : ℤ) else 0) -
       (∑ y : Fin n, if c x ≠ c y then (G.w x y : ℤ) else 0)) = if x = u then ∑ y, d y else d x := fun x => by
    rw [← Finset.sum_sub_distrib]; by_cases hxu : x = u
    · subst hxu; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun y _ => ?_; by_cases hyu : y = x
      · subst hyu; simp [d, G.w_self]
      · simp only [d, flipVertex, ↓reduceIte, hyu]; cases hx : c x <;> cases hy : c y <;> simp
    · simp only [hxu, ↓reduceIte]; rw [Finset.sum_eq_single u]
      { simp only [d, flipVertex, hxu, ↓reduceIte, G.w_symm x u]; cases hx : c x <;> cases hu : c u <;> simp }
      { intro y _ hyu; simp [flipVertex, hxu, hyu] }; { intro hu; exact absurd (Finset.mem_univ u) hu }
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; simp only [↓reduceIte]
  have hrest : ∑ x ∈ Finset.univ.erase u, (if x = u then ∑ y, d y else d x) = ∑ y, d y := by
    rw [Finset.sum_congr rfl fun x hx => ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hx).1]
    have hadd := Finset.add_sum_erase Finset.univ d (Finset.mem_univ u)
    rw [show d u = 0 by simp [d, G.w_self], zero_add] at hadd; exact hadd
  rw [hrest, Finset.sum_sub_distrib]; ring
/-- Equivalent `LocalMaxCut` criterion: every vertex has `sameSideWeight ≤ oppSideWeight`. -/
theorem isLocalMaxCut_iff_sum_le {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) :
    IsLocalMaxCut G c ↔ ∀ u : Fin n, sameSideWeight G c u ≤ oppSideWeight G c u := by
  refine forall_congr' fun u => ?_; have h := doubleCutWeight_flipVertex G c u; omega
/-- Big anchor attraction weight `M(G) = 1 + totalDirectedWeight G` in the Gairing–Savani
reduction. -/
def maxCutBigM {n : ℕ} (G : WeightedGraph n) : ℕ := 1 + totalDirectedWeight G
/-- Graph vertex `u : Fin n` embedded into `Fin (n + 2)`. -/
def mcVert {n : ℕ} (u : Fin n) : Fin (n + 2) := ⟨u.1, by omega⟩
/-- First anchor player `a₀ = n` in `Fin (n + 2)`. -/
def mcA0 (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩
/-- Second anchor player `a₁ = n + 1` in `Fin (n + 2)`. -/
def mcA1 (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩
/-- **Gairing–Savani (2019) `LocalMaxCut → SymASHG` (`maxCutToSymASHG`):** repelling anchors `a₀, a₁`,
`+M` anchor-vertex edges, and `-w(u, v)` between graph vertices. -/
def maxCutToSymASHG {n : ℕ} (G : WeightedGraph n) : ASHG (n + 2) where
  val i j :=
    let M : ℤ := (maxCutBigM G : ℤ)
    if i = j then 0 else if hi : i.1 < n then if hj : j.1 < n then -(G.w ⟨i.1, hi⟩ ⟨j.1, hj⟩ : ℤ) else M
    else if j.1 < n then M else -(2 * (n : ℤ) * M + 1)
  val_self i := by simp
/-- `maxCutToSymASHG G` is a **symmetric** additively separable hedonic game. -/
theorem maxCutToSymASHG_isSymmetric {n : ℕ} (G : WeightedGraph n) : (maxCutToSymASHG G).IsSymmetric := by
  intro i j; unfold maxCutToSymASHG; dsimp only; by_cases hij : i = j; · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp [hi, hj, G.w_symm]
/-- Maps a cut `c : Fin n → Bool` to the 2-coalition partition `{a₀} ∪ c⁻¹(false)`,
`{a₁} ∪ c⁻¹(true)`. -/
def cutToPartition {n : ℕ} (c : Fin n → Bool) : CoalitionPartition (n + 2) := partitionOfFn fun i : Fin (n + 2) =>
    if hi : i.1 < n then c ⟨i.1, hi⟩ else decide (i.1 = n + 1)
/-- Projects any partition `P : CoalitionPartition (n + 2)` to the cut `u ↦ (mcVert u ∈ P.part a₁)`. -/
def partitionToCut {n : ℕ} (P : CoalitionPartition (n + 2)) : Fin n → Bool :=
  fun u => decide (mcVert u ∈ P.part (mcA1 n))
private def mcEmb (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨mcVert, fun _ _ h => Fin.ext (by simpa [mcVert] using congrArg Fin.val h)⟩
@[simp] private theorem mcEmb_apply {n : ℕ} (v : Fin n) : mcEmb n v = mcVert v := rfl
@[simp] private theorem mcVert_val {n : ℕ} (v : Fin n) : (mcVert v).1 = v.1 := rfl
@[simp] private theorem mcA0_val (n : ℕ) : (mcA0 n).1 = n := rfl
@[simp] private theorem mcA1_val (n : ℕ) : (mcA1 n).1 = n + 1 := rfl
private theorem mc_not_lt_cases {n : ℕ} (j : Fin (n + 2)) (h : ¬ j.1 < n) : j = mcA0 n ∨ j = mcA1 n := by
  have hj := j.2; by_cases h0 : j.1 = n
  { exact Or.inl (Fin.ext h0) }; { exact Or.inr (Fin.ext (by simp only [mcA1_val]; omega)) }
private theorem mcVert_ne_a0 {n : ℕ} (u : Fin n) : mcVert u ≠ mcA0 n :=
  fun h => by have hv := congrArg Fin.val h; simp at hv; omega
private theorem mcVert_ne_a1 {n : ℕ} (u : Fin n) : mcVert u ≠ mcA1 n :=
  fun h => by have hv := congrArg Fin.val h; simp at hv; omega
private theorem mcA0_ne_a1 (n : ℕ) : mcA0 n ≠ mcA1 n := fun h => by have hv := congrArg Fin.val h; simp at hv
private theorem mcVal_vert_a0 {n : ℕ} (G : WeightedGraph n) (u : Fin n) :
    (maxCutToSymASHG G).val (mcVert u) (mcA0 n) = (maxCutBigM G : ℤ) := by
  have hne := mcVert_ne_a0 u; simp [maxCutToSymASHG, hne, u.2]
private theorem mcVal_vert_a1 {n : ℕ} (G : WeightedGraph n) (u : Fin n) :
    (maxCutToSymASHG G).val (mcVert u) (mcA1 n) = (maxCutBigM G : ℤ) := by
  have hne := mcVert_ne_a1 u; simp [maxCutToSymASHG, hne, u.2]
private theorem mcVal_a0_vert {n : ℕ} (G : WeightedGraph n) (u : Fin n) :
    (maxCutToSymASHG G).val (mcA0 n) (mcVert u) = (maxCutBigM G : ℤ) := by
  rw [maxCutToSymASHG_isSymmetric G, mcVal_vert_a0]
private theorem mcVal_a1_vert {n : ℕ} (G : WeightedGraph n) (u : Fin n) :
    (maxCutToSymASHG G).val (mcA1 n) (mcVert u) = (maxCutBigM G : ℤ) := by
  rw [maxCutToSymASHG_isSymmetric G, mcVal_vert_a1]
private theorem mcVal_a0_a1 {n : ℕ} (G : WeightedGraph n) :
    (maxCutToSymASHG G).val (mcA0 n) (mcA1 n) = -(2 * (n : ℤ) * (maxCutBigM G : ℤ) + 1) := by
  have hne := mcA0_ne_a1 n; simp [maxCutToSymASHG, hne]
private theorem mcVal_a1_a0 {n : ℕ} (G : WeightedGraph n) :
    (maxCutToSymASHG G).val (mcA1 n) (mcA0 n) = -(2 * (n : ℤ) * (maxCutBigM G : ℤ) + 1) := by
  rw [maxCutToSymASHG_isSymmetric G, mcVal_a0_a1]
private theorem mcVal_vert_vert {n : ℕ} (G : WeightedGraph n) (u v : Fin n) :
    (maxCutToSymASHG G).val (mcVert u) (mcVert v) = -(G.w u v : ℤ) := by
  by_cases huv : u = v; · subst huv; simp [ASHG.val_self, G.w_self]
  · have hne : mcVert u ≠ mcVert v := fun h => huv (Fin.ext (by simpa [mcVert] using congrArg Fin.val h))
    simp [maxCutToSymASHG, hne, u.2, v.2]
private theorem mcSumDecomp {n : ℕ} (f : Fin (n + 2) → ℤ) :
    (∑ j : Fin (n + 2), f j) = f (mcA0 n) + f (mcA1 n) + ∑ v : Fin n, f (mcVert v) := by
  have hdisj : Disjoint ({mcA0 n, mcA1 n} : Finset (Fin (n + 2))) (Finset.univ.map (mcEmb n)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hj2; rcases hj1 with h | h
    { exact mcVert_ne_a0 v h }; { exact mcVert_ne_a1 v h }
  have hunion : ({mcA0 n, mcA1 n} : Finset (Fin (n + 2))) ∪ Finset.univ.map (mcEmb n) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
      Finset.mem_univ, true_and, iff_true]
    by_cases hj : j.1 < n; { exact Or.inr ⟨⟨j.1, hj⟩, Fin.ext rfl⟩ }; { exact Or.inl (mc_not_lt_cases j hj) }
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair (mcA0_ne_a1 n), Finset.sum_map]; rfl
private theorem mc_sum_vert_bound {n : ℕ} (G : WeightedGraph n) (u : Fin n) (S : Finset (Fin (n + 2))) :
    ∑ v ∈ S.filter (fun j : Fin (n + 2) => j.1 < n),
      (if h : v.1 < n then (G.w u ⟨v.1, h⟩ : ℤ) else 0) ≤ (totalDirectedWeight G : ℤ) := by
  have h1 : ∀ u' : Fin n, (∑ v : Fin n, (G.w u' v : ℤ)) ≤ (totalDirectedWeight G : ℤ) := by
    intro u'; unfold totalDirectedWeight; push_cast
    exact Finset.single_le_sum (f := fun a : Fin n => ∑ b : Fin n, (G.w a b : ℤ))
      (fun a _ => Finset.sum_nonneg fun b _ => Int.natCast_nonneg _) (Finset.mem_univ u')
  refine le_trans ?_ (h1 u); have hsub : S.filter (fun j : Fin (n + 2) => j.1 < n) ⊆ Finset.univ.map (mcEmb n) := by
    intro j hj; simp only [Finset.mem_filter] at hj
    exact Finset.mem_map.mpr ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  calc ∑ v ∈ S.filter (fun j : Fin (n + 2) => j.1 < n), (if h : v.1 < n then (G.w u ⟨v.1, h⟩ : ℤ) else 0)
      ≤ ∑ v ∈ Finset.univ.map (mcEmb n), (if h : v.1 < n then (G.w u ⟨v.1, h⟩ : ℤ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by split_ifs <;> omega
    _ = ∑ v : Fin n, (G.w u v : ℤ) := by rw [Finset.sum_map]; refine Finset.sum_congr rfl fun v _ => ?_; simp [v.2]
private theorem util_cutToPartition_vert {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) (u : Fin n) :
    (maxCutToSymASHG G).util (mcVert u) ((cutToPartition c).part (mcVert u)) =
      (maxCutBigM G : ℤ) - (sameSideWeight G c u : ℤ) := by
  unfold ASHG.util sameSideWeight; push_cast; let S := (cutToPartition c).part (mcVert u)
  have hmem : ∀ j : Fin (n + 2), j ∈ S ↔ (if hj : j.1 < n then c ⟨j.1, hj⟩ else decide (j.1 = n + 1)) = c u := by
    intro j; simp [S, cutToPartition, u.2, eq_comm]
  have ha0 : mcA0 n ∈ S ↔ c u = false := (by simp [hmem]); have ha1 : mcA1 n ∈ S ↔ c u = true := by simp [hmem]
  have hsum_all : ∑ j ∈ S, (maxCutToSymASHG G).val (mcVert u) j =
      ∑ j : Fin (n + 2), if j ∈ S then (maxCutToSymASHG G).val (mcVert u) j else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_all, mcSumDecomp]; have hanc : (if mcA0 n ∈ S then (maxCutToSymASHG G).val (mcVert u) (mcA0 n) else 0) +
      (if mcA1 n ∈ S then (maxCutToSymASHG G).val (mcVert u) (mcA1 n) else 0) = (maxCutBigM G : ℤ) := by
    rw [mcVal_vert_a0, mcVal_vert_a1]; cases hcu : c u <;> simp [ha0, ha1, hcu]
  rw [hanc]; have hvsum : (∑ v : Fin n, if mcVert v ∈ S then (maxCutToSymASHG G).val (mcVert u) (mcVert v) else 0) =
      -(∑ v : Fin n, if c v = c u then (G.w u v : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
    have hmv : mcVert v ∈ S ↔ c v = c u := (by simp [hmem, v.2]); rw [mcVal_vert_vert]
    by_cases hcv : c v = c u <;> simp [hmv, hcv]
  rw [hvsum]; ring
private theorem util_cutToPartition_anchors {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) :
    (maxCutToSymASHG G).util (mcA0 n) ((cutToPartition c).part (mcA0 n)) +
    (maxCutToSymASHG G).util (mcA1 n) ((cutToPartition c).part (mcA1 n)) = (n : ℤ) * (maxCutBigM G : ℤ) := by
  have hOne : ∀ (b : Bool) (a : Fin (n + 2)), (a = if b then mcA1 n else mcA0 n) →
      (maxCutToSymASHG G).util a ((cutToPartition c).part a) =
        ∑ v : Fin n, if c v = b then (maxCutBigM G : ℤ) else 0 := by
    intro b a ha; subst ha; unfold ASHG.util; let S := (cutToPartition c).part (if b then mcA1 n else mcA0 n)
    have hmem : ∀ j : Fin (n + 2), j ∈ S ↔ (if hj : j.1 < n then c ⟨j.1, hj⟩ else decide (j.1 = n + 1)) = b := by
      intro j; have h1 : ¬ (n + 1 < n) := (by omega); cases b <;> simp [S, cutToPartition, h1]
    have hsum_all : ∑ j ∈ S, (maxCutToSymASHG G).val (if b then mcA1 n else mcA0 n) j =
        ∑ j : Fin (n + 2), if j ∈ S then (maxCutToSymASHG G).val (if b then mcA1 n else mcA0 n) j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_all, mcSumDecomp]
    have ha01 : (if mcA0 n ∈ S then (maxCutToSymASHG G).val (if b then mcA1 n else mcA0 n) (mcA0 n) else 0) +
        (if mcA1 n ∈ S then (maxCutToSymASHG G).val (if b then mcA1 n else mcA0 n) (mcA1 n) else 0) = 0 := by
      cases b <;> simp [hmem, ASHG.val_self]
    rw [ha01, zero_add]; refine Finset.sum_congr rfl fun v _ => ?_
    have hmv : mcVert v ∈ S ↔ c v = b := by simp [hmem, v.2]
    have hval : (maxCutToSymASHG G).val (if b then mcA1 n else mcA0 n) (mcVert v) = (maxCutBigM G : ℤ) := by
      cases b; { exact mcVal_a0_vert G v }; { exact mcVal_a1_vert G v }
    by_cases hcv : c v = b <;> simp [hmv, hcv, hval]
  rw [hOne false (mcA0 n) rfl, hOne true (mcA1 n) rfl, ← Finset.sum_add_distrib]
  have hconst : ∀ v : Fin n, (if c v = false then (maxCutBigM G : ℤ) else 0) +
      (if c v = true then (maxCutBigM G : ℤ) else 0) = (maxCutBigM G : ℤ) := fun v => by
    cases c v <;> simp
  rw [Finset.sum_congr rfl fun v _ => hconst v, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
/-- **Affine Potential Identity (`doublePotential_cutToPartition`):** `doublePotential` equals
`2 n M - totalDirectedWeight G + doubleCutWeight G c` (tight `PLS` potential preservation). -/
theorem doublePotential_cutToPartition {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) :
    (maxCutToSymASHG G).doublePotential (cutToPartition c) =
      2 * (n : ℤ) * (maxCutBigM G : ℤ) - (totalDirectedWeight G : ℤ) + (doubleCutWeight G c : ℤ) := by
  unfold ASHG.doublePotential; rw [mcSumDecomp, util_cutToPartition_anchors]
  have hvsum : ∑ u : Fin n, (maxCutToSymASHG G).util (mcVert u) ((cutToPartition c).part (mcVert u)) =
      (n : ℤ) * (maxCutBigM G : ℤ) - ∑ u : Fin n, (sameSideWeight G c u : ℤ) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun u _ => util_cutToPartition_vert G c u
    rw [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
  rw [hvsum]
  have htot : (∑ u : Fin n, (sameSideWeight G c u : ℤ)) + (doubleCutWeight G c : ℤ) = (totalDirectedWeight G : ℤ) := by
    unfold sameSideWeight doubleCutWeight totalDirectedWeight; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_; by_cases h : c v = c u; { simp [h] }; { simp [h, Ne.symm h] }
  linarith
/-- In any Nash-stable partition of `maxCutToSymASHG G`, anchors `a₀` and `a₁` are separated. -/
theorem maxCutToSymASHG_ns_anchors_sep {n : ℕ} (G : WeightedGraph n) (P : CoalitionPartition (n + 2))
    (hNS : IsNashStable (maxCutToSymASHG G).toHedonicGame P) : mcA0 n ∉ P.part (mcA1 n) := by
  intro hmem; have hIR := isIndividuallyStable_imp_isIR (isNashStable_imp_isIndividuallyStable hNS) (mcA0 n)
  rw [(maxCutToSymASHG G).weakPref_iff, (maxCutToSymASHG G).util_singleton] at hIR
  have hpart : P.part (mcA0 n) = P.part (mcA1 n) := (part_eq_iff_mem_part P (mcA0 n) (mcA1 n)).mpr hmem
  have ha1 : mcA1 n ∈ P.part (mcA0 n) := hpart ▸ mem_part_self P (mcA1 n)
  have hsum : (maxCutToSymASHG G).util (mcA0 n) (P.part (mcA0 n)) ≤
      -(2 * (n : ℤ) * (maxCutBigM G : ℤ) + 1) + (n : ℤ) * (maxCutBigM G : ℤ) := by
    unfold ASHG.util
    have hsp := Finset.add_sum_erase (P.part (mcA0 n)) (fun j => (maxCutToSymASHG G).val (mcA0 n) j) ha1
    rw [mcVal_a0_a1] at hsp; have hrest : ∑ j ∈ (P.part (mcA0 n)).erase (mcA1 n), (maxCutToSymASHG G).val (mcA0 n) j ≤
        ∑ j ∈ Finset.univ.map (mcEmb n), (maxCutBigM G : ℤ) := by
      have hsub : ((P.part (mcA0 n)).erase (mcA1 n)).erase (mcA0 n) ⊆ Finset.univ.map (mcEmb n) := by
        intro j hj; simp only [Finset.mem_erase] at hj; have hlt : j.1 < n := by
          by_contra hge; rcases mc_not_lt_cases j hge with rfl | rfl; { exact hj.1 rfl }; { exact hj.2.1 rfl }
        exact Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have h0 : ∑ j ∈ (P.part (mcA0 n)).erase (mcA1 n), (maxCutToSymASHG G).val (mcA0 n) j =
          ∑ j ∈ ((P.part (mcA0 n)).erase (mcA1 n)).erase (mcA0 n), (maxCutToSymASHG G).val (mcA0 n) j := by
        by_cases hm0 : mcA0 n ∈ (P.part (mcA0 n)).erase (mcA1 n)
        · rw [← Finset.add_sum_erase _ _ hm0, (maxCutToSymASHG G).val_self, zero_add]
        · rw [Finset.erase_eq_of_notMem hm0]
      rw [h0]
      calc ∑ j ∈ ((P.part (mcA0 n)).erase (mcA1 n)).erase (mcA0 n), (maxCutToSymASHG G).val (mcA0 n) j
          = ∑ j ∈ ((P.part (mcA0 n)).erase (mcA1 n)).erase (mcA0 n), (maxCutBigM G : ℤ) := by
            refine Finset.sum_congr rfl fun j hj => ?_; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (hsub hj)
            exact mcVal_a0_vert G v
        _ ≤ ∑ j ∈ Finset.univ.map (mcEmb n), (maxCutBigM G : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Int.natCast_nonneg _
    rw [Finset.sum_map, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hrest
    simp only [nsmul_eq_mul] at hrest; linarith
  have hnm : (0 : ℤ) ≤ (n : ℤ) * (maxCutBigM G : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  linarith
private theorem finpartition_ext_of_part_eq {n : ℕ} {P Q : CoalitionPartition n}
    (h : ∀ i : Fin n, P.part i = Q.part i) : P = Q :=
  Finpartition.ext (by
    ext S; constructor <;> intro hS
    · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hS; rw [← part_eq_of_mem_parts P hS hx, h x]; exact part_mem_parts Q x
    · obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hS; rw [← part_eq_of_mem_parts Q hS hx, ← h x]
      exact part_mem_parts P x)
/-- Every Nash-stable partition of `maxCutToSymASHG G` has two anchor parts: `P = cutToPartition (partitionToCut P)`. -/
theorem maxCutToSymASHG_ns_two_parts {n : ℕ} (G : WeightedGraph n) (P : CoalitionPartition (n + 2))
    (hNS : IsNashStable (maxCutToSymASHG G).toHedonicGame P) : P = cutToPartition (partitionToCut P) := by
  have hsep := maxCutToSymASHG_ns_anchors_sep G P hNS
  have hMem : ∀ u : Fin n, mcVert u ∈ P.part (mcA0 n) ∨ mcVert u ∈ P.part (mcA1 n) := by
    intro u; by_contra hno; push Not at hno; obtain ⟨hn0, hn1⟩ := hno
    have ha0_not : mcA0 n ∉ P.part (mcVert u) := fun h =>
      hn0 ((part_eq_iff_mem_part P (mcA0 n) (mcVert u)).mpr h ▸ mem_part_self P (mcVert u))
    have ha1_not : mcA1 n ∉ P.part (mcVert u) := fun h =>
      hn1 ((part_eq_iff_mem_part P (mcA1 n) (mcVert u)).mpr h ▸ mem_part_self P (mcVert u))
    have hcur_le : (maxCutToSymASHG G).util (mcVert u) (P.part (mcVert u)) ≤ 0 := Finset.sum_nonpos fun j hj => by
      by_cases hjlt : j.1 < n; · rw [show j = mcVert ⟨j.1, hjlt⟩ from Fin.ext rfl, mcVal_vert_vert]; omega
      · exfalso; rcases mc_not_lt_cases j hjlt with rfl | rfl <;> [exact ha0_not hj; exact ha1_not hj]
    have hdev := hNS (mcVert u) (P.part (mcA0 n)) (Or.inl (part_mem_parts P (mcA0 n)))
    rw [(maxCutToSymASHG G).strictPref_iff] at hdev
    have hjoin_pos : 1 ≤ (maxCutToSymASHG G).util (mcVert u) (insert (mcVert u) (P.part (mcA0 n))) := by
      unfold ASHG.util; rw [Finset.sum_insert hn0, (maxCutToSymASHG G).val_self, zero_add]
      have hsp :=
        Finset.add_sum_erase (P.part (mcA0 n)) (fun j =>
          (maxCutToSymASHG G).val (mcVert u) j) (mem_part_self P (mcA0 n))
      rw [mcVal_vert_a0] at hsp; have hha1 : mcA1 n ∉ (P.part (mcA0 n)).erase (mcA0 n) := fun h =>
        hsep ((part_eq_iff_mem_part P (mcA1 n) (mcA0 n)).mpr (Finset.mem_erase.mp h).2 ▸ mem_part_self P (mcA0 n))
      have hfilt : (P.part (mcA0 n)).erase (mcA0 n) =
          ((P.part (mcA0 n)).erase (mcA0 n)).filter (fun j : Fin (n + 2) => j.1 < n) := by
        ext j; simp only [Finset.mem_filter, iff_self_and]; intro hj; by_contra hge
        rcases mc_not_lt_cases j hge with rfl | rfl <;> [exact (Finset.mem_erase.mp hj).1 rfl; exact hha1 hj]
      have hneg : -(totalDirectedWeight G : ℤ) ≤
          ∑ j ∈ (P.part (mcA0 n)).erase (mcA0 n), (maxCutToSymASHG G).val (mcVert u) j := by
        rw [hfilt]; have hbd := mc_sum_vert_bound G u ((P.part (mcA0 n)).erase (mcA0 n))
        have heq : ∑ j ∈ ((P.part (mcA0 n)).erase (mcA0 n)).filter (fun j : Fin (n + 2) => j.1 < n),
            (maxCutToSymASHG G).val (mcVert u) j =
            -(∑ j ∈ ((P.part (mcA0 n)).erase (mcA0 n)).filter (fun j : Fin (n + 2) => j.1 < n),
              if h : j.1 < n then (G.w u ⟨j.1, h⟩ : ℤ) else 0) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j.1 < n := (Finset.mem_filter.mp hj).2
          rw [show j = mcVert ⟨j.1, hjlt⟩ from Fin.ext rfl, mcVal_vert_vert]; simp [hjlt]
        rw [heq]; linarith
      unfold maxCutBigM at hsp; push_cast at hsp; linarith
    omega
  refine finpartition_ext_of_part_eq fun i => by
    ext j; simp only [cutToPartition, mem_part_partitionOfFn, partitionToCut]; have hkey : ∀ x : Fin (n + 2),
        (if hx : x.1 < n then decide (mcVert ⟨x.1, hx⟩ ∈ P.part (mcA1 n)) else decide (x.1 = n + 1)) =
        decide (x ∈ P.part (mcA1 n)) := fun x => by
      by_cases hx : x.1 < n; · simp only [hx, ↓reduceDIte]; rfl
      · simp only [hx, ↓reduceDIte]; rcases mc_not_lt_cases x hx with rfl | rfl <;> simp [hsep]
    rw [hkey i, hkey j, decide_eq_decide]
    have hxMem : ∀ x : Fin (n + 2), x ∈ P.part (mcA0 n) ∨ x ∈ P.part (mcA1 n) := fun x => by
      by_cases hx : x.1 < n; · exact hMem ⟨x.1, hx⟩
      · rcases mc_not_lt_cases x hx with rfl | rfl
        { exact Or.inl (mem_part_self P (mcA0 n)) }; { exact Or.inr (mem_part_self P (mcA1 n)) }
    have hdisj01 : ∀ x : Fin (n + 2), x ∈ P.part (mcA0 n) → x ∉ P.part (mcA1 n) := fun x h0 h1 =>
      hsep (((part_eq_iff_mem_part P x (mcA0 n)).mpr h0).symm.trans
        ((part_eq_iff_mem_part P x (mcA1 n)).mpr h1) ▸ mem_part_self P (mcA0 n))
    constructor
    · intro hji; have hp : P.part j = P.part i := (part_eq_iff_mem_part P j i).mpr hji
      exact ⟨fun h => (hp ▸ (part_eq_iff_mem_part P i (mcA1 n)).mpr h) ▸ mem_part_self P j,
        fun h => (hp.symm ▸ (part_eq_iff_mem_part P j (mcA1 n)).mpr h) ▸ mem_part_self P i⟩
    · intro hiff; rcases hxMem i with hi0 | hi1
      · rw [(part_eq_iff_mem_part P i (mcA0 n)).mpr hi0]
        exact (hxMem j).resolve_right fun h => hdisj01 i hi0 (hiff.mpr h)
      · rw [(part_eq_iff_mem_part P i (mcA1 n)).mpr hi1]; exact hiff.mp hi1
/-- **Gairing–Savani (2019) Bijection:** `c` is a `LocalMaxCut` of `G` iff `cutToPartition c` is Nash-stable. -/
theorem gs19_maxCut_iff_symASHG_nashStable {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool) :
    IsLocalMaxCut G c ↔ IsNashStable (maxCutToSymASHG G).toHedonicGame (cutToPartition c) := by
  have hmove_flip : ∀ u : Fin n, movePlayer (cutToPartition c) (mcVert u)
        ((cutToPartition c).part (if c u then mcA0 n else mcA1 n)) =
      cutToPartition (flipVertex c u) := by
    intro u; have hTmem : (cutToPartition c).part (if c u then mcA0 n else mcA1 n) ∈ (cutToPartition c).parts :=
      part_mem_parts _ _
    have hpartEq : ∀ x : Fin (n + 2), (movePlayer (cutToPartition c) (mcVert u)
          ((cutToPartition c).part (if c u then mcA0 n else mcA1 n))).part x =
        (cutToPartition (flipVertex c u)).part x := by
      intro x; ext j; have hneE : (cutToPartition c).part (if c u then mcA0 n else mcA1 n) ≠ ∅ :=
        ((cutToPartition c).nonempty_of_mem_parts hTmem).ne_empty
      have hpTarget : ∀ y : Fin (n + 2),
          (cutToPartition c).part y = (cutToPartition c).part (if c u then mcA0 n else mcA1 n) ↔
          (if hy : y.1 < n then c ⟨y.1, hy⟩ else decide (y.1 = n + 1)) = !(c u) := by
        intro y; have h1 : ¬ (n + 1 < n) := (by omega); rw [part_eq_iff_mem_part]; cases hcu : c u
        { simp [cutToPartition, h1] }; { simp [cutToPartition] }
      have hkeyFlip : ∀ y : Fin (n + 2), (if hy : y.1 < n then flipVertex c u ⟨y.1, hy⟩ else decide (y.1 = n + 1)) =
          if y = mcVert u then !(c u) else (if hy : y.1 < n then c ⟨y.1, hy⟩ else decide (y.1 = n + 1)) := by
        intro y; by_cases hy : y.1 < n
        · simp only [hy, ↓reduceDIte, flipVertex]; by_cases heq : (⟨y.1, hy⟩ : Fin n) = u
          · have hyu : y = mcVert u := Fin.ext (by simpa using congrArg Fin.val heq); simp [hyu]
          · have hyu : y ≠ mcVert u := fun h => heq (Fin.ext (by simpa [mcVert] using congrArg Fin.val h))
            simp [heq, hyu]
        · have hyu : y ≠ mcVert u := fun h => hy (by rw [h]; exact u.2); simp [hy, hyu]
      simp only [movePlayer, mem_part_partitionOfFn, moveKey]
      conv_rhs => simp only [cutToPartition, mem_part_partitionOfFn]
      rw [hkeyFlip x, hkeyFlip j]; by_cases hxu : x = mcVert u <;> by_cases hju : j = mcVert u; · simp [hxu, hju]
      · simp only [hxu, hju, hneE, ↓reduceIte, Option.some.injEq]; rw [eq_comm, hpTarget j]; exact eq_comm
      · simp only [hxu, hju, hneE, ↓reduceIte, Option.some.injEq]; exact hpTarget x
      · simp only [hxu, hju, ↓reduceIte, Option.some.injEq]
        rw [part_eq_iff_mem_part]; simp only [cutToPartition, mem_part_partitionOfFn]; exact eq_comm
    exact finpartition_ext_of_part_eq hpartEq
  constructor
  · intro hLMC i T hT; rw [(maxCutToSymASHG G).strictPref_iff]; push Not; by_cases hTeq : T = (cutToPartition c).part i
    · subst hTeq; rw [Finset.insert_eq_of_mem (mem_part_self _ i)]
    · by_cases hi : i.1 < n
      · have hiu : i = mcVert ⟨i.1, hi⟩ := Fin.ext rfl; generalize (⟨i.1, hi⟩ : Fin n) = u at hiu
        subst hiu; rcases hT with hTp | rfl
        · obtain ⟨x, hx⟩ := (cutToPartition c).nonempty_of_mem_parts hTp
          have hTeqX : T = (cutToPartition c).part x := (part_eq_of_mem_parts _ hTp hx).symm
          have hTother : T = (cutToPartition c).part (if c u then mcA0 n else mcA1 n) := by
            rw [hTeqX, part_eq_iff_mem_part]; simp only [cutToPartition, mem_part_partitionOfFn]
            have hnePart : (cutToPartition c).part x ≠ (cutToPartition c).part (mcVert u) := hTeqX ▸ hTeq
            have hneKey : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) ≠ c u := by
              intro h; apply hnePart; rw [part_eq_iff_mem_part]; simp [cutToPartition, u.2, h]
            cases hcu : c u <;> cases hk : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) <;>
              (simp [hcu, hk] at hneKey ⊢)
          rw [hTother]; have hpot := (maxCutToSymASHG G).bj02_symmetric_ashg_doublePotential_move
            (maxCutToSymASHG_isSymmetric G) (cutToPartition c) (i := mcVert u)
            (Or.inl (part_mem_parts _ _)) (hTother ▸ hTeq)
          rw [hmove_flip u, doublePotential_cutToPartition, doublePotential_cutToPartition] at hpot
          have hcast : (doubleCutWeight G (flipVertex c u) : ℤ) ≤ (doubleCutWeight G c : ℤ) := Int.ofNat_le.mpr (hLMC u)
          linarith
        · change (maxCutToSymASHG G).util (mcVert u) {mcVert u} ≤ _
          rw [(maxCutToSymASHG G).util_singleton, util_cutToPartition_vert]; unfold maxCutBigM; push_cast
          have hsw : sameSideWeight G c u ≤ totalDirectedWeight G := by
            unfold sameSideWeight totalDirectedWeight
            calc ∑ v : Fin n, (if c v = c u then G.w u v else 0)
                ≤ ∑ v : Fin n, G.w u v := Finset.sum_le_sum fun v _ => by split_ifs <;> omega
              _ ≤ ∑ a : Fin n, ∑ v : Fin n, G.w a v := Finset.single_le_sum (f := fun a : Fin n => ∑ v : Fin n, G.w a v)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          omega
      · have ha := mc_not_lt_cases i hi
        have hcur_nonneg : 0 ≤ (maxCutToSymASHG G).util i ((cutToPartition c).part i) := by
          apply Finset.sum_nonneg; intro j hj; by_cases hjlt : j.1 < n
          · have hjv : j = mcVert ⟨j.1, hjlt⟩ := Fin.ext rfl; rw [hjv]; rcases ha with rfl | rfl
            { rw [mcVal_a0_vert]; exact Int.natCast_nonneg _ }; { rw [mcVal_a1_vert]; exact Int.natCast_nonneg _ }
          · rcases ha with rfl | rfl <;> rcases mc_not_lt_cases j hjlt with rfl | rfl
            { simp [ASHG.val_self] }; { simp [cutToPartition] at hj }; { simp [cutToPartition] at hj }
            { simp [ASHG.val_self] }
        rcases hT with hTp | rfl
        · obtain ⟨x, hx⟩ := (cutToPartition c).nonempty_of_mem_parts hTp
          have hTeqX : T = (cutToPartition c).part x := (part_eq_of_mem_parts _ hTp hx).symm
          have hOtherA : (if i = mcA0 n then mcA1 n else mcA0 n) ∈ T := by
            rw [hTeqX]; simp only [cutToPartition, mem_part_partitionOfFn]
            have hnePart : (cutToPartition c).part x ≠ (cutToPartition c).part i := hTeqX ▸ hTeq
            rcases ha with rfl | rfl
            · have hne : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) ≠ false := by
                intro h; apply hnePart; rw [part_eq_iff_mem_part]; simp [cutToPartition, h]
              have htr : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) = true := by
                cases hk : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) <;>
                  simp [hk] at hne ⊢
              simp [htr]
            · have hne : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) ≠ true := by
                intro h; apply hnePart; rw [part_eq_iff_mem_part]; simp [cutToPartition, h]
              have hfl : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) = false := by
                cases hk : (if hx : x.1 < n then c ⟨x.1, hx⟩ else decide (x.1 = n + 1)) <;>
                  simp [hk] at hne ⊢
              simp [Ne.symm (mcA0_ne_a1 n), hfl]
          have hutil_neg : (maxCutToSymASHG G).util i (insert i T) ≤ 0 := by
            unfold ASHG.util; have hnotIn : i ∉ T := not_mem_of_target_ne_part _ (Or.inl hTp) hTeq
            rw [Finset.sum_insert hnotIn, (maxCutToSymASHG G).val_self, zero_add]
            set oth := if i = mcA0 n then mcA1 n else mcA0 n
            have hsp := Finset.add_sum_erase T (fun j => (maxCutToSymASHG G).val i j) hOtherA
            have hvoth : (maxCutToSymASHG G).val i oth = -(2 * (n : ℤ) * (maxCutBigM G : ℤ) + 1) := by
              rcases ha with rfl | rfl; · simp only [oth, ↓reduceIte]; exact mcVal_a0_a1 G
              · simp only [oth, Ne.symm (mcA0_ne_a1 n), ↓reduceIte]; exact mcVal_a1_a0 G
            rw [hvoth] at hsp
            have hrest : ∑ j ∈ T.erase oth, (maxCutToSymASHG G).val i j ≤ (n : ℤ) * (maxCutBigM G : ℤ) := by
              have hsub : T.erase oth ⊆ Finset.univ.map (mcEmb n) := by
                intro j hj; simp only [Finset.mem_erase] at hj; have hlt : j.1 < n := by
                  by_contra hge; rcases ha with rfl | rfl <;> rcases mc_not_lt_cases j hge with rfl | rfl
                  { exact hnotIn hj.2 }; { exact hj.1 (by simp [oth]) }
                  { exact hj.1 (by simp [oth, Ne.symm (mcA0_ne_a1 n)]) }; { exact hnotIn hj.2 }
                exact Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
              calc ∑ j ∈ T.erase oth, (maxCutToSymASHG G).val i j = ∑ j ∈ T.erase oth, (maxCutBigM G : ℤ) := by
                    refine Finset.sum_congr rfl fun j hj => ?_; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (hsub hj)
                    rcases ha with rfl | rfl; { exact mcVal_a0_vert G v }; { exact mcVal_a1_vert G v }
                _ ≤ ∑ j ∈ Finset.univ.map (mcEmb n), (maxCutBigM G : ℤ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Int.natCast_nonneg _
                _ = (n : ℤ) * (maxCutBigM G : ℤ) := by
                    rw [Finset.sum_map, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
            have hnm : (0 : ℤ) ≤ (n : ℤ) * (maxCutBigM G : ℤ) :=
              mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            linarith
          linarith
        · change (maxCutToSymASHG G).util i {i} ≤ _; rw [(maxCutToSymASHG G).util_singleton]; exact hcur_nonneg
  · intro hNS u; let T := (cutToPartition c).part (if c u then mcA0 n else mcA1 n)
    have hTne : T ≠ (cutToPartition c).part (mcVert u) := by
      intro h; have hm := mem_part_self (cutToPartition c) (mcVert u)
      rw [← h] at hm; cases hcu : c u <;> simp [T, hcu, cutToPartition, u.2] at hm
    have hdev := hNS (mcVert u) T (Or.inl (part_mem_parts _ _)); rw [(maxCutToSymASHG G).strictPref_iff] at hdev
    have hpot := (maxCutToSymASHG G).bj02_symmetric_ashg_doublePotential_move
      (maxCutToSymASHG_isSymmetric G) (cutToPartition c) (i := mcVert u)
      (Or.inl (part_mem_parts _ _)) hTne
    rw [hmove_flip u, doublePotential_cutToPartition, doublePotential_cutToPartition] at hpot
    exact Int.ofNat_le.mp (by linarith)
/-- **Gairing–Savani (2019) Projection:** every Nash-stable `P` projects via `partitionToCut P` to a `LocalMaxCut`. -/
theorem gs19_nashStable_proj_localMaxCut {n : ℕ} (G : WeightedGraph n) (P : CoalitionPartition (n + 2))
    (hNS : IsNashStable (maxCutToSymASHG G).toHedonicGame P) : IsLocalMaxCut G (partitionToCut P) :=
  (gs19_maxCut_iff_symASHG_nashStable G (partitionToCut P)).mpr (maxCutToSymASHG_ns_two_parts G P hNS ▸ hNS)
/-- Parameterized `K₂` weighted graph with single edge `{0, 1}` of weight `w`. -/
def k2WeightedGraph (w : ℕ) : WeightedGraph 2 where
  w i j := if i = j then 0 else w
  w_self i := by simp
  w_symm i j := by by_cases h : i = j <;> simp [h, eq_comm]
/-- **Negative-Weight Necessity (`gs19_nonneg_weights_trivial_o1_ns`):** nonnegative symmetric ASHGs have a
trivially Nash- & core-stable grand coalition, whereas `maxCutToSymASHG (k2WeightedGraph 1)` does not. -/
theorem gs19_nonneg_weights_trivial_o1_ns : (∀ {n : ℕ} (hn : 0 < n) (G : ASHG n), (∀ i j, 0 ≤ G.val i j) →
      IsNashStable G.toHedonicGame (grandPartition hn) ∧ IsCoreStable G.toHedonicGame (grandPartition hn)) ∧
    (∃ i j : Fin 4, (maxCutToSymASHG (k2WeightedGraph 1)).val i j < 0) ∧
    ¬ IsNashStable (maxCutToSymASHG (k2WeightedGraph 1)).toHedonicGame (grandPartition (by omega)) ∧
    IsNashStable (maxCutToSymASHG (k2WeightedGraph 1)).toHedonicGame
      (cutToPartition (fun u : Fin 2 => decide (u.1 = 1))) := by
  refine ⟨fun hn G hnn => let h := G.nonneg_ashg_grandCoalition_stable hn hnn; ⟨h.1, h.2.1⟩,
    ⟨mcVert ⟨0, by omega⟩, mcVert ⟨1, by omega⟩, by decide⟩, ?_, ?_⟩
  · intro hNS; have hsep := maxCutToSymASHG_ns_anchors_sep (k2WeightedGraph 1) (grandPartition (by omega)) hNS
    simp at hsep
  · exact (gs19_maxCut_iff_symASHG_nashStable (k2WeightedGraph 1) _).mp (by
      rw [isLocalMaxCut_iff_sum_le]; intro u; fin_cases u <;> decide)
/-! ### Live `PNP.T12PLSCore` `PV1PLSInstance` & `T¹₂` Totality Bridge -/
open PNP.PV1BoundedArithmetic PNP.KPTStudentTeacherAndT12PLS in
/-- Concrete `PV1PLSInstance 1` for unilateral potential descent on `maxCutToSymASHG (k2WeightedGraph w)`:
`s = 0` is unsplit `(false, false)` (deficit `w`), `s = 1` is split `(false, true)` (deficit `0`). -/
def symASHGCutFlipPLS : PV1PLSInstance 1 where
  bound := oneTerm
  initRaw := zeroTerm
  cost := condTerm (.var 0) zeroTerm (.var 1)
  nextRaw := condTerm (.var 0) oneTerm (condTerm (.var 1) oneTerm zeroTerm)
  proj := .var 0
open PNP.PV1BoundedArithmetic PNP.KPTStudentTeacherAndT12PLS in
/-- `s ≤ 1` is a local optimum of `symASHGCutFlipPLS` at `w` iff the induced partition of `maxCutToSymASHG` is NS. -/
theorem symASHGCutFlipPLS_localOpt_iff_nashStable (w s : ℕ) (hs : s ≤ 1) : symASHGCutFlipPLS.IsLocalOpt (fun _ => w) s ↔
      IsNashStable (maxCutToSymASHG (k2WeightedGraph w)).toHedonicGame
        (cutToPartition (fun u : Fin 2 => if u.1 = 1 then decide (s = 1) else false)) := by
  have hone : ∀ {ctx : ℕ} (ρ : Fin ctx → ℕ), evalTermPure ρ (oneTerm (b := false)) = 1 := fun ρ => by
    simp [evalTermPure, oneTerm, zeroTerm, evalTerm, evalPV1]
  have hzero : ∀ {ctx : ℕ} (ρ : Fin ctx → ℕ), evalTermPure ρ (zeroTerm (b := false)) = 0 := fun ρ => by
    simp [evalTermPure, zeroTerm, evalTerm, evalPV1]
  have hcond : ∀ (c t e : PV1Term false 2) (ρ : Fin 2 → ℕ), evalTermPure ρ (condTerm c t e) =
        if evalTermPure ρ c ≠ 0 then evalTermPure ρ t else evalTermPure ρ e := by
    intro c t e ρ; simp only [condTerm, evalTermPure, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one,
      Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
    by_cases h0 : evalTermPure ρ c = 0
    { simp [evalTermPure] at h0; simp [h0] }; { simp [evalTermPure] at h0; simp [h0] }
  rw [← gs19_maxCut_iff_symASHG_nashStable, isLocalMaxCut_iff_sum_le]; have hs01 : s = 0 ∨ s = 1 := by omega
  rcases hs01 with rfl | rfl
  · simp only [PV1PLSInstance.IsLocalOpt, PV1PLSInstance.next, symASHGCutFlipPLS,
      PV1BoundedArithmetic.evalTerm_minTerm, evalTermPure]
    have hb : evalTerm defaultOracleFamily (fun _ : Fin 1 => w) oneTerm = 1 := hone _
    have hbw : evalTerm defaultOracleFamily (consEnv 0 (fun _ : Fin 1 => w))
        ((oneTerm (b := false)).rename Fin.succ) = 1 := by
      simp [PV1Term.rename, oneTerm, zeroTerm, evalTerm, evalPV1]
    have hcost0 : evalTerm defaultOracleFamily (consEnv 0 (fun _ : Fin 1 => w))
        (condTerm (.var 0) (zeroTerm (b := false)) (.var 1)) = w := by
      change evalTermPure _ _ = w; rw [hcond]; simp [evalTermPure, evalTerm, consEnv]; rfl
    have hnext0 : evalTerm defaultOracleFamily (consEnv 0 (fun _ : Fin 1 => w))
        (condTerm (.var 0) (oneTerm (b := false)) (condTerm (.var 1) (oneTerm (b := false)) (zeroTerm (b := false)))) =
        if w ≠ 0 then 1 else 0 := by
      change evalTermPure _ _ = _; rw [hcond]; simp only [evalTermPure, evalTerm, consEnv,
        Fin.cases_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      change evalTermPure _ _ = _; rw [hcond]; simp [evalTermPure, evalTerm, consEnv, oneTerm, zeroTerm, evalPV1]; rfl
    rw [hb, hbw, hcost0, hnext0]; have hU2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hns : (∀ u : Fin 2, sameSideWeight (k2WeightedGraph w) (fun _ => false) u ≤
        oppSideWeight (k2WeightedGraph w) (fun _ => false) u) ↔ w = 0 := by
      constructor; · intro h; have h0 := h 0; simp [sameSideWeight, oppSideWeight, k2WeightedGraph, hU2] at h0; omega
      · rintro rfl u; fin_cases u <;> simp [sameSideWeight, oppSideWeight, k2WeightedGraph, hU2]
    have hfn : (fun u : Fin 2 => if u.1 = 1 then decide (0 = 1) else false) = (fun _ => false) := by
      funext u; fin_cases u <;> rfl
    rw [hfn, hns]; by_cases hw : w = 0; · subst hw; simp
    · simp only [ne_eq, hw, not_false_eq_true, ↓reduceIte, Nat.min_self, Nat.zero_le, true_and, iff_false]
      have hcost1 : evalTerm defaultOracleFamily (consEnv 1 (fun _ : Fin 1 => w))
          (condTerm (.var 0) (zeroTerm (b := false)) (.var 1)) = 0 := by
        change evalTermPure _ _ = 0; rw [hcond]; simp [evalTermPure, evalTerm, consEnv, zeroTerm, evalPV1]
      rw [hcost1]; omega
  · simp only [PV1PLSInstance.IsLocalOpt, PV1PLSInstance.next, symASHGCutFlipPLS,
      PV1BoundedArithmetic.evalTerm_minTerm, evalTermPure]
    have hb : evalTerm defaultOracleFamily (fun _ : Fin 1 => w) oneTerm = 1 := hone _
    have hbw : evalTerm defaultOracleFamily (consEnv 1 (fun _ : Fin 1 => w))
        ((oneTerm (b := false)).rename Fin.succ) = 1 := by
      simp [PV1Term.rename, oneTerm, zeroTerm, evalTerm, evalPV1]
    have hcost1 : evalTerm defaultOracleFamily (consEnv 1 (fun _ : Fin 1 => w))
        (condTerm (.var 0) (zeroTerm (b := false)) (.var 1)) = 0 := by
      change evalTermPure _ _ = 0; rw [hcond]; simp [evalTermPure, evalTerm, consEnv, zeroTerm, evalPV1]
    have hnext1 : evalTerm defaultOracleFamily (consEnv 1 (fun _ : Fin 1 => w))
        (condTerm (.var 0) (oneTerm (b := false))
          (condTerm (.var 1) (oneTerm (b := false)) (zeroTerm (b := false)))) = 1 := by
      change evalTermPure _ _ = 1; rw [hcond]; simp [evalTermPure, evalTerm, consEnv, oneTerm, zeroTerm, evalPV1]
    rw [hb, hbw, hcost1, hnext1]; simp only [Nat.min_self, Nat.le_refl, true_and, true_iff, hcost1]
    have hU2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    intro u; fin_cases u <;> simp [sameSideWeight, oppSideWeight, k2WeightedGraph, hU2]
open PNP.PV1BoundedArithmetic PNP.KPTStudentTeacherAndT12PLS in
/-- **Live `T¹₂`/`BinaryMachine` Bridge (`gs19_symASHG_t12_pls_bridge`):** bundles `pls_has_local_opt`, exact NS
correspondence, clocked `BinaryMachine` compilation (`pls_compiles_to_bm`), and `pls_totality_provable_in_t12`. -/
theorem gs19_symASHG_t12_pls_bridge : (∀ w : ℕ, ∃ s : ℕ, symASHGCutFlipPLS.IsLocalOpt (fun _ => w) s ∧
      IsNashStable (maxCutToSymASHG (k2WeightedGraph w)).toHedonicGame
        (cutToPartition (fun u : Fin 2 => if u.1 = 1 then decide (s = 1) else false))) ∧
    (type_of% (pls_compiles_to_bm symASHGCutFlipPLS)) ∧ Nonempty (T12Proof [] [symASHGCutFlipPLS.totalityFormula]) := by
  refine ⟨fun w => ?_, pls_compiles_to_bm symASHGCutFlipPLS, ⟨pls_totality_provable_in_t12 symASHGCutFlipPLS⟩⟩
  obtain ⟨s, hs⟩ := pls_has_local_opt symASHGCutFlipPLS (fun _ => w); have hsLe : s ≤ 1 := by
    have h1 := hs.1; simp only [symASHGCutFlipPLS, evalTermPure, oneTerm, zeroTerm, evalTerm, evalPV1] at h1; exact h1
  exact ⟨s, hs, (symASHGCutFlipPLS_localOpt_iff_nashStable w s hsLe).mp hs⟩
/-! ## Section 2: Fixed-Width Signed ASHG Codec & Exact `Σ₂ᵖ` Membership -/
/-- Fixed-width signed ASHG table: `n` players, width `W`, `n * n` pairs `(pos, neg)` for `v⁺ - v⁻` (`0` diag). -/
structure ASHGTable where
  numPlayers : ℕ
  weightWidth : ℕ
  entries : List (Word × Word)
deriving DecidableEq
/-- Converts a fixed-width signed `ASHGTable` into an `ASHG t.numPlayers`. -/
def ASHGTable.toASHG (t : ASHGTable) : ASHG t.numPlayers where
  val i j := if i = j then 0
    else
      let e := t.entries.getD (i.1 * t.numPlayers + j.1) ([], []); (bitsToNat e.1 : ℤ) - (bitsToNat e.2 : ℤ)
  val_self i := by simp
/-- Canonical structural well-encodedness predicate for `ASHGTable`. -/
def ASHGTable.WellEncoded (t : ASHGTable) : Prop := t.entries.length = t.numPlayers * t.numPlayers ∧
  ∀ e ∈ t.entries, e.1.length = t.weightWidth ∧ e.2.length = t.weightWidth
/-- Encodes an `ASHGTable` as a self-delimiting binary word:
`⟨⟨1ⁿ, 1^W⟩, flatMap (e ↦ e.1 ++ e.2) entries⟩`. -/
def encodeASHGTable (t : ASHGTable) : Word :=
  pairWord (pairWord (List.replicate t.numPlayers true) (List.replicate t.weightWidth true))
    (t.entries.flatMap fun e => e.1 ++ e.2)
/-- Decodes `cnt` fixed-width `(posBits, negBits)` pairs of bit-width `W` from `body`. -/
def decodeASHGEntries (W cnt : ℕ) (body : Word) : List (Word × Word) := (List.range cnt).map fun idx =>
    let chunk := (body.drop (idx * (2 * W))).take (2 * W); (chunk.take W, chunk.drop W)
/-- Decodes a binary word into an `ASHGTable` if its header and body length are well-formed. -/
def decodeASHGTable (w : Word) : Option ASHGTable := match unpairWord w with
  | none => none
  | some (hdr, body) =>
    match unpairWord hdr with
    | none => none
    | some (nU, wU) =>
      if nU.all (· == true) && wU.all (· == true) && decide (body.length = nU.length * nU.length * (2 * wU.length)) then
        some ⟨nU.length, wU.length, decodeASHGEntries wU.length (nU.length * nU.length) body⟩
      else none
private def sliceAt (w : Word) (idx width : ℕ) : Word := (w.drop (idx * width)).take width
private theorem sliceAt_length {w : Word} {idx width cnt : ℕ}
    (hlen : w.length = cnt * width) (hidx : idx < cnt) : (sliceAt w idx width).length = width := by
  unfold sliceAt; rw [List.length_take, List.length_drop, hlen]
  have hmul : (idx + 1) * width ≤ cnt * width := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega
private theorem flatMap_length_const {α β : Type} : ∀ (xs : List α) (f : α → List β) (k : ℕ),
    (∀ a ∈ xs, (f a).length = k) → (xs.flatMap f).length = xs.length * k
  | [], _, _, _ => by simp
  | a :: as, f, k, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, h a (by simp),
      flatMap_length_const as f k fun b hb => h b (by simp [hb])]; ring
private theorem sliceAt_flatMap {α : Type} {f : α → Word} {width : ℕ} :
    ∀ (xs : List α), (∀ a ∈ xs, (f a).length = width) →
    ∀ idx (hidx : idx < xs.length), sliceAt (xs.flatMap f) idx width = f xs[idx]
  | [], _, _, h => by simp at h
  | a :: as, h, 0, _ => by
    have ha := h a (by simp)
    simp only [sliceAt, Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  | a :: as, h, idx + 1, hlt => by
    have ha := h a (by simp); simp only [sliceAt, List.flatMap_cons, List.getElem_cons_succ]
    have hmul : (idx + 1) * width = (f a).length + idx * width := (by rw [ha]; ring); rw [hmul, List.drop_append]
    simp only [Nat.le_add_right, List.drop_eq_nil_of_le, List.nil_append, Nat.add_sub_cancel_left]
    exact sliceAt_flatMap as (fun b hb => h b (by simp [hb])) idx (by simpa using hlt)
private theorem flatMap_getD_const {α β : Type} (d : β) : ∀ (xs : List α) (f : α → List β) (k : ℕ),
    (∀ a ∈ xs, (f a).length = k) →
    ∀ i (hi : i < xs.length), ∀ j < k, (xs.flatMap f).getD (i * k + j) d = (f xs[i]).getD j d
  | [], _, _, _, _, hi, _, _ => by simp at hi
  | a :: as, f, k, hlen, 0, _, j, hj => by
    have ha := hlen a (by simp); simp only [Nat.zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < (f a).length)]
  | a :: as, f, k, hlen, i + 1, hi, j, hj => by
    have ha := hlen a (by simp); simp only [List.flatMap_cons, List.getElem_cons_succ]
    have hidx : (i + 1) * k + j = (f a).length + (i * k + j) := by rw [ha]; ring
    rw [hidx]; simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simpa [List.getD_eq_getElem?_getD] using
      flatMap_getD_const d as f k (fun b hb => hlen b (by simp [hb])) i (by simpa using hi) j hj
/-- Exact codec round-trip: `decodeASHGTable (encodeASHGTable t) = some t` for every
well-encoded `ASHGTable`. -/
theorem decodeASHGTable_encodeASHGTable {t : ASHGTable} (hw : t.WellEncoded) :
    decodeASHGTable (encodeASHGTable t) = some t := by
  unfold decodeASHGTable encodeASHGTable; simp only [unpairWord_pairWord]
  have hrep : ∀ k : ℕ, (List.replicate k true).all (· == true) = true := fun k => by simp
  have hfe : ∀ e ∈ t.entries, (e.1 ++ e.2).length = 2 * t.weightWidth := fun e he => by
    have h := hw.2 e he; simp [h.1, h.2]; omega
  have hblen : (t.entries.flatMap fun e => e.1 ++ e.2).length = t.numPlayers * t.numPlayers * (2 * t.weightWidth) := by
    rw [flatMap_length_const t.entries _ (2 * t.weightWidth) hfe, hw.1]
  simp only [hrep, List.length_replicate, hblen, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq]
  cases t with | mk n W es =>
  simp only [ASHGTable.mk.injEq, true_and]; have hw1 : es.length = n * n := hw.1
  have hw2 : ∀ e ∈ es, e.1.length = W ∧ e.2.length = W := hw.2; apply List.ext_getElem; · simp [decodeASHGEntries, hw1]
  · intro idx h1 h2; simp only [decodeASHGEntries, List.getElem_map, List.getElem_range]
    have hch := sliceAt_flatMap (f := fun e : Word × Word => e.1 ++ e.2) (width := 2 * W) es
      (fun e he => by have h := hw2 e he; simp only [List.length_append, h.1, h.2]; omega) idx h2
    unfold sliceAt at hch; rw [hch]; have he := hw2 es[idx] (List.getElem_mem h2)
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
/-- Any successfully decoded `ASHGTable` is well-encoded with `numPlayers ≤ w.length` and
`weightWidth ≤ w.length`. -/
theorem decodeASHGTable_wellEncoded {w : Word} {t : ASHGTable} (h : decodeASHGTable w = some t) :
    t.WellEncoded ∧ t.numPlayers ≤ w.length ∧ t.weightWidth ≤ w.length := by
  unfold decodeASHGTable at h
  cases hu : unpairWord w with
  | none => simp [hu] at h
  | some p =>
    rcases p with ⟨hdr, body⟩; simp only [hu] at h
    cases hu1 : unpairWord hdr with
    | none => simp [hu1] at h
    | some p1 =>
      rcases p1 with ⟨nU, wU⟩; simp only [hu1] at h; split_ifs at h with hc
      simp only [Option.some.injEq] at h; subst h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hw0 := congrArg List.length (unpairWord_sound hu); have hw1 := congrArg List.length (unpairWord_sound hu1)
      simp only [pairWord_length] at hw0 hw1
      refine ⟨⟨by simp [decodeASHGEntries], fun e he => ?_⟩, by dsimp; omega, by dsimp; omega⟩
      simp only [decodeASHGEntries, List.mem_map, List.mem_range] at he; obtain ⟨idx, hidx, rfl⟩ := he
      have hch := sliceAt_length (w := body) (idx := idx) (width := 2 * wU.length)
        (cnt := nU.length * nU.length) hc.2 hidx
      unfold sliceAt at hch; simp only [List.length_take, List.length_drop, hch]; omega
/-- **ASHG Core-Stability Language (`ASHGCoreExistLang`):** `w` decodes to an `ASHGTable` with a nonempty core. -/
noncomputable def ASHGCoreExistLang : Lang := fun w =>
  match decodeASHGTable w with
  | none => false
  | some t => @decide (∃ P : CoalitionPartition t.numPlayers,
      IsCoreStable t.toASHG.toHedonicGame P) (Classical.propDecidable _)
/-- Semantic characterization of `ASHGCoreExistLang`. -/
theorem ashgCoreExistLang_iff (w : Word) : ASHGCoreExistLang w = true ↔ ∃ t : ASHGTable, decodeASHGTable w = some t ∧
        ∃ P : CoalitionPartition t.numPlayers, IsCoreStable t.toASHG.toHedonicGame P := by
  unfold ASHGCoreExistLang; cases decodeASHGTable w <;> simp
/-! ### Ripple-Carry Binary Addition & Bitwise Comparison -/
private def boolMaj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
/-- Bitwise specification of `D`-bit LSB-first ripple-carry addition `a + b = c` with carry chain `k`. -/
def ValidAdd (D : ℕ) (a b c k : Word) : Prop := k.getD 0 false = false ∧ k.getD D false = false ∧
  ∀ t < D, c.getD t false = (xor (xor (a.getD t false) (b.getD t false)) (k.getD t false)) ∧
    k.getD (t + 1) false = boolMaj (a.getD t false) (b.getD t false) (k.getD t false)
private theorem validAdd_aux : ∀ (D : ℕ) (a b c k : Word), a.length ≤ D → b.length ≤ D → c.length = D →
    (∀ t < D, c.getD t false = (xor (xor (a.getD t false) (b.getD t false)) (k.getD t false)) ∧
      k.getD (t + 1) false = boolMaj (a.getD t false) (b.getD t false) (k.getD t false)) →
    bitsToNat a + bitsToNat b + (if k.getD 0 false then 1 else 0) = bitsToNat c + (if k.getD D false then 2 ^ D else 0)
  | 0, a, b, c, k, ha, hb, hc, _ => by
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega); have hc0 : c = [] := List.eq_nil_of_length_eq_zero hc
    subst ha0; subst hb0; subst hc0; simp [bitsToNat]
  | D + 1, a, b, c, k, ha, hb, hc, hstep => by
    cases c with
    | nil => simp at hc
    | cons c0 cs =>
      have h0 := hstep 0 (Nat.zero_lt_succ D)
      have hdrop : ∀ (w : Word) (t : ℕ), (w.drop 1).getD t false = w.getD (t + 1) false := fun w t => by
        cases w <;> simp
      have ih := validAdd_aux D (a.drop 1) (b.drop 1) cs (k.drop 1)
        (by simp; omega) (by simp; omega) (by simpa using hc) (fun t ht => by
          simpa [hdrop] using hstep (t + 1) (by omega))
      rw [hdrop k 0, hdrop k D] at ih
      have hbit : ∀ w : Word, bitsToNat w = (if w.getD 0 false then 1 else 0) + 2 * bitsToNat (w.drop 1) := by
        intro w; cases w <;> simp [bitsToNat]
      rw [hbit a, hbit b, bitsToNat]
      have hc0 : c0 = xor (xor (a.getD 0 false) (b.getD 0 false)) (k.getD 0 false) := by simpa using h0.1
      have hk1 : k.getD 1 false = boolMaj (a.getD 0 false) (b.getD 0 false) (k.getD 0 false) := h0.2
      rw [hc0]; rw [hk1] at ih
      have hfa : ∀ x y z : Bool, (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) =
          (if xor (xor x y) z then 1 else 0) + 2 * (if boolMaj x y z then 1 else 0) := by
        intro x y z; cases x <;> cases y <;> cases z <;> decide
      have hf := hfa (a.getD 0 false) (b.getD 0 false) (k.getD 0 false); have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
      rw [hpow]
      cases hkD : k.getD (D + 1) false <;>
        simp only [hkD, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> omega
/-- Soundness of ripple-carry verification: `ValidAdd D a b c k` implies `bitsToNat a + bitsToNat b = bitsToNat c`. -/
theorem validAdd_sound {D : ℕ} {a b c k : Word} (ha : a.length ≤ D) (hb : b.length ≤ D)
    (hc : c.length = D) (hv : ValidAdd D a b c k) : bitsToNat a + bitsToNat b = bitsToNat c := by
  have h := validAdd_aux D a b c k ha hb hc hv.2.2; rw [hv.1, hv.2.1] at h; simpa using h
/-- Constructive ripple-carry adder producing `(sumWord, carryWord)` of widths `(D, D + 1)`. -/
def rippleAdd : ℕ → Word → Word → Bool → Word × Word
  | 0, _, _, cin => ([], [cin])
  | D + 1, a, b, cin =>
    let a0 := a.getD 0 false; let b0 := b.getD 0 false; let res := rippleAdd D (a.drop 1) (b.drop 1) (boolMaj a0 b0 cin)
    (xor (xor a0 b0) cin :: res.1, cin :: res.2)
private theorem rippleAdd_spec : ∀ (D : ℕ) (a b : Word) (cin : Bool),
    (rippleAdd D a b cin).1.length = D ∧ (rippleAdd D a b cin).2.length = D + 1 ∧
    (rippleAdd D a b cin).2.getD 0 false = cin ∧ (∀ t < D, (rippleAdd D a b cin).1.getD t false =
        xor (xor (a.getD t false) (b.getD t false)) ((rippleAdd D a b cin).2.getD t false) ∧
      (rippleAdd D a b cin).2.getD (t + 1) false =
        boolMaj (a.getD t false) (b.getD t false) ((rippleAdd D a b cin).2.getD t false))
  | 0, _, _, cin => by simp [rippleAdd]
  | D + 1, a, b, cin => by
    have ih := rippleAdd_spec D (a.drop 1) (b.drop 1) (boolMaj (a.getD 0 false) (b.getD 0 false) cin)
    have hdrop : ∀ (w : Word) (t : ℕ), (w.drop 1).getD t false = w.getD (t + 1) false := fun w t => by cases w <;> simp
    have h1 : (rippleAdd (D + 1) a b cin).1 =
        xor (xor (a.getD 0 false) (b.getD 0 false)) cin ::
          (rippleAdd D (a.drop 1) (b.drop 1) (boolMaj (a.getD 0 false) (b.getD 0 false) cin)).1 := rfl
    have h2 : (rippleAdd (D + 1) a b cin).2 =
        cin :: (rippleAdd D (a.drop 1) (b.drop 1) (boolMaj (a.getD 0 false) (b.getD 0 false) cin)).2 := rfl
    refine ⟨by rw [h1, List.length_cons, ih.1], by rw [h2, List.length_cons, ih.2.1],
      by rw [h2]; rfl, fun t ht => ?_⟩
    cases t with
    | zero => rw [h1, h2]; exact ⟨rfl, ih.2.2.1⟩
    | succ t' => rw [h1, h2]; simpa [hdrop] using ih.2.2.2 t' (by omega)
/-- Completeness of ripple-carry verification: if `bitsToNat a + bitsToNat b < 2 ^ D`,
  `rippleAdd` satisfies `ValidAdd`. -/
theorem rippleAdd_validAdd {D : ℕ} {a b : Word} (ha : a.length ≤ D) (hb : b.length ≤ D)
    (hlt : bitsToNat a + bitsToNat b < 2 ^ D) : let res := rippleAdd D a b false
    res.1.length = D ∧ res.2.length = D + 1 ∧ ValidAdd D a b res.1 res.2 ∧
      bitsToNat res.1 = bitsToNat a + bitsToNat b := by
  have hsp := rippleAdd_spec D a b false
  have hval := validAdd_aux D a b (rippleAdd D a b false).1 (rippleAdd D a b false).2 ha hb hsp.1 hsp.2.2.2
  rw [hsp.2.2.1] at hval; have hkD : (rippleAdd D a b false).2.getD D false = false := by
    cases hk : (rippleAdd D a b false).2.getD D false
    { rfl }; { simp only [hk, ↓reduceIte, Bool.false_eq_true, add_zero] at hval; omega }
  have hv : ValidAdd D a b (rippleAdd D a b false).1 (rippleAdd D a b false).2 := ⟨hsp.2.2.1, hkD, hsp.2.2.2⟩
  exact ⟨hsp.1, hsp.2.1, hv, (validAdd_sound ha hb hsp.1 hv).symm⟩
/-- Bitwise strict less-than predicate on `D`-bit LSB-first words. -/
def BitLt (D : ℕ) (a b : Word) : Prop := ∃ t < D, a.getD t false = false ∧ b.getD t false = true ∧
    ∀ s < D, t < s → a.getD s false = b.getD s false
/-- Exact equivalence between `BitLt D a b` and `bitsToNat a < bitsToNat b` for `D`-bit words. -/
theorem bitLt_iff_bitsToNat_lt : ∀ (D : ℕ) (a b : Word),
    a.length = D → b.length = D → (BitLt D a b ↔ bitsToNat a < bitsToNat b)
  | 0, a, b, ha, hb => by
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero ha; have hb0 : b = [] := List.eq_nil_of_length_eq_zero hb
    subst ha0; subst hb0; simp [BitLt, bitsToNat]
  | D + 1, a, b, ha, hb => by
    cases a with
    | nil => simp at ha
    | cons a0 as =>
      cases b with
      | nil => simp at hb
      | cons b0 bs =>
        have hasLen : as.length = D := (by simpa using ha); have hbsLen : bs.length = D := by simpa using hb
        have ih := bitLt_iff_bitsToNat_lt D as bs hasLen hbsLen
        have hEq : (∀ s < D, as.getD s false = bs.getD s false) ↔ bitsToNat as = bitsToNat bs := by
          constructor
          · intro h; have hlist : as = bs := List.ext_getElem (by omega) fun i h1 h2 => by
              simpa [List.getD_eq_getElem?_getD, h1, h2] using h i (by omega)
            rw [hlist]
          · intro h s hs; have hlt : ¬ BitLt D as bs ∧ ¬ BitLt D bs as :=
              ⟨by rw [ih]; omega, by rw [bitLt_iff_bitsToNat_lt D bs as hbsLen hasLen]; omega⟩
            by_contra hne; classical
            let S := (Finset.range D).filter fun r => as.getD r false ≠ bs.getD r false
            have hneS : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hne⟩⟩; let t := S.max' hneS
            have htMem := Finset.mem_filter.mp (Finset.max'_mem S hneS)
            have hhi : ∀ r < D, t < r → as.getD r false = bs.getD r false := fun r hr htr => by
              by_contra hne'; have hle := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hne'⟩)
              omega
            cases ha' : as.getD t false <;> cases hb' : bs.getD t false
            { exact htMem.2 (ha'.trans hb'.symm) }; { exact hlt.1 ⟨t, Finset.mem_range.mp htMem.1, ha', hb', hhi⟩ }
            { exact hlt.2 ⟨t, Finset.mem_range.mp htMem.1, hb', ha', fun r hr htr => (hhi r hr htr).symm⟩ }
            { exact htMem.2 (ha'.trans hb'.symm) }
        simp only [bitsToNat]; constructor
        · rintro ⟨t, ht, hat, hbt, hhi⟩
          cases t with
          | zero =>
            have heq := hEq.mp fun s hs => by simpa using hhi (s + 1) (by omega) (Nat.zero_lt_succ s)
            simp only [List.getD_cons_zero] at hat hbt; simp only [hat, hbt, heq, Bool.false_eq_true, ↓reduceIte]; omega
          | succ t' =>
            have hlt := ih.mp ⟨t', by omega, by simpa using hat, by simpa using hbt,
              fun s hs hts => by simpa using hhi (s + 1) (by omega) (by omega)⟩
            cases a0 <;> cases b0 <;> simp <;> omega
        · intro hlt; by_cases heq : bitsToNat as = bitsToNat bs
          · have hhi := hEq.mpr heq
            have ha0b0 : a0 = false ∧ b0 = true := by cases a0 <;> cases b0 <;> simp at hlt ⊢ <;> omega
            refine ⟨0, Nat.zero_lt_succ D, by simp [ha0b0.1], by simp [ha0b0.2], fun s hs hs0 => ?_⟩
            cases s with | zero => omega | succ s' => simpa using hhi s' (by omega)
          · have hlt' : bitsToNat as < bitsToNat bs := by cases a0 <;> cases b0 <;> simp at hlt <;> omega
            obtain ⟨t', ht', hat', hbt', hhi'⟩ := ih.mpr hlt'
            refine ⟨t' + 1, by omega, by simpa using hat', by simpa using hbt', fun s hs hts => ?_⟩
            cases s with | zero => omega | succ s' => simpa using hhi' s' (by omega) (by omega)
private theorem bitsToNat_lt_two_pow : ∀ (w : Word), bitsToNat w < 2 ^ w.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs; simp only [bitsToNat, List.length_cons, pow_succ]; cases b <;> simp <;> omega
private theorem bitsToNat_replicate_false : ∀ B : ℕ, bitsToNat (List.replicate B false) = 0
  | 0 => rfl
  | B + 1 => by simp [List.replicate_succ, bitsToNat, bitsToNat_replicate_false B]
/-! ### Factored `BoolProg` Verifier & Exact `Σ₂ᵖ` Membership -/
private def ltLenP (u v : WordProg) : BoolProg := .leLen (.cons true u) v
private def eqLenP (u v : WordProg) : BoolProg := .and (.leLen u v) (.leLen v u)
private def impB (p q : BoolProg) : BoolProg := .or (.not p) q
private def iffB (p q : BoolProg) : BoolProg := .and (impB p q) (impB q p)
private def xorB (p q : BoolProg) : BoolProg := .not (iffB p q)
private def majB (a b c : BoolProg) : BoolProg := .or (.or (.and a b) (.and a c)) (.and b c)
private def isPairP (w : WordProg) : BoolProg := .isPair w
private def allTrueP (w : WordProg) : BoolProg :=
  .forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) w) (.bitAt w (.unaryExpr (.loopVar 0))))
private theorem evalB_ltLenP (u v : WordProg) (x : Word) (env : List ℕ) :
    evalB (ltLenP u v) x env = decide ((evalW u x env).length < (evalW v x env).length) := by
  unfold ltLenP; simp only [evalB]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, evalW_cons, List.length_cons]; exact Nat.succ_le_iff
private theorem evalB_eqLenP (u v : WordProg) (x : Word) (env : List ℕ) :
    evalB (eqLenP u v) x env = decide ((evalW u x env).length = (evalW v x env).length) := by
  rw [Bool.eq_iff_iff]; simp only [eqLenP, evalB, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega
private theorem evalB_impB (p q : BoolProg) (x : Word) (env : List ℕ) :
    evalB (impB p q) x env = (!(evalB p x env) || evalB q x env) := by simp [impB, evalB]
private theorem evalB_iffB (p q : BoolProg) (x : Word) (env : List ℕ) :
    evalB (iffB p q) x env = (evalB p x env == evalB q x env) := by
  cases hp : evalB p x env <;> cases hq : evalB q x env <;> simp [iffB, evalB_impB, evalB, hp, hq]
private theorem evalB_xorB (p q : BoolProg) (x : Word) (env : List ℕ) :
    evalB (xorB p q) x env = xor (evalB p x env) (evalB q x env) := by
  cases hp : evalB p x env <;> cases hq : evalB q x env <;> simp [xorB, evalB_iffB, evalB, hp, hq]
private theorem evalB_majB (a b c : BoolProg) (x : Word) (env : List ℕ) :
    evalB (majB a b c) x env = boolMaj (evalB a x env) (evalB b x env) (evalB c x env) := by
  simp [majB, boolMaj, evalB]
private theorem evalB_forAllIdx_iff (bnd : PolyNatExpr) (body : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.forAllIdx bnd body) z env = true ↔ ∀ i < bnd.eval z.length env, evalB body z (i :: env) = true := by
  simp only [evalB, List.all_eq_true, List.mem_range]
private theorem evalB_existsIdx_iff (bnd : PolyNatExpr) (body : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.existsIdx bnd body) z env = true ↔ ∃ i < bnd.eval z.length env, evalB body z (i :: env) = true := by
  simp only [BoolProg.existsIdx, evalB, Bool.not_eq_true', List.all_eq_false, List.mem_range]
  exact exists_congr fun i => and_congr_right fun _ => by cases evalB body z (i :: env) <;> simp
private theorem evalB_and_iff (p q : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.and p q) z env = true ↔ evalB p z env = true ∧ evalB q z env = true := by simp [evalB]
private theorem evalB_impB_iff (p q : BoolProg) (z : Word) (env : List ℕ) :
    evalB (impB p q) z env = true ↔ (evalB p z env = true → evalB q z env = true) := by
  rw [evalB_impB]; cases evalB p z env <;> cases evalB q z env <;> simp
private theorem evalB_not_iff (p : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.not p) z env = true ↔ evalB p z env = false := by
  cases h : evalB p z env <;> simp [evalB, h]
private theorem evalB_iffB_iff (p q : BoolProg) (z : Word) (env : List ℕ) :
    evalB (iffB p q) z env = true ↔ evalB p z env = evalB q z env := by
  rw [evalB_iffB, beq_iff_eq]
private theorem evalB_natCmp_iff (p : PolyNatBool) (z : Word) (env : List ℕ) :
    evalB (.natCmp p) z env = true ↔ p.eval z.length env = true := Iff.rfl
private theorem evalB_isPairP (w : WordProg) (z : Word) (env : List ℕ) :
    evalB (isPairP w) z env = true ↔ ∃ a b, unpairWord (evalW w z env) = some (a, b) := by
  simp only [isPairP, evalB, Option.isSome_iff_exists, Prod.exists]
private theorem evalB_allTrueP (w : WordProg) (z : Word) (env : List ℕ) (hlen : (evalW w z env).length ≤ z.length)
    (hclosed : ∀ i : ℕ, evalW w z (i :: env) = evalW w z env) :
    evalB (allTrueP w) z env = true ↔ (evalW w z env).all (· == true) = true := by
  unfold allTrueP; rw [evalB_forAllIdx_iff]
  simp only [PolyNatExpr.eval, evalB_impB_iff, evalB_ltLenP, evalB_bitAt, decide_eq_true_eq,
    evalW, List.length_replicate, List.getD_cons_zero]
  constructor
  · intro h; rw [List.all_eq_true]; intro b hb; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have h1 := h i (by omega); rw [hclosed i] at h1
    have ht := h1 hi; simp [List.getD_eq_getElem?_getD, hi] at ht; exact beq_iff_eq.mpr ht
  · intro h i hi; rw [hclosed i]; intro hlt; rw [List.all_eq_true] at h
    have hb := beq_iff_eq.mp (h _ (List.getElem_mem hlt)); simp [List.getD_eq_getElem?_getD, hlt, hb]
private def validAddP (dU : WordProg) (a b c k : ℕ → WordProg) : BoolProg :=
  .and (.and (.not (.bitAt (k 0) (.const []))) (.not (.bitAt (k 0) dU)))
    (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) dU)
      (.and (iffB (.bitAt (c 1) (.unaryExpr (.loopVar 0)))
          (xorB (xorB (.bitAt (a 1) (.unaryExpr (.loopVar 0))) (.bitAt (b 1) (.unaryExpr (.loopVar 0))))
            (.bitAt (k 1) (.unaryExpr (.loopVar 0)))))
        (iffB (.bitAt (k 1) (.cons true (.unaryExpr (.loopVar 0))))
          (majB (.bitAt (a 1) (.unaryExpr (.loopVar 0))) (.bitAt (b 1) (.unaryExpr (.loopVar 0)))
            (.bitAt (k 1) (.unaryExpr (.loopVar 0))))))))
private theorem evalB_validAddP (dU : WordProg) (a b c k : ℕ → WordProg) (z : Word) (env : List ℕ)
    (hd : (evalW dU z env).length ≤ z.length)
    (hshift : ∀ t : ℕ, evalW dU z (t :: env) = evalW dU z env ∧
      evalW (a 1) z (t :: env) = evalW (a 0) z env ∧ evalW (b 1) z (t :: env) = evalW (b 0) z env ∧
      evalW (c 1) z (t :: env) = evalW (c 0) z env ∧ evalW (k 1) z (t :: env) = evalW (k 0) z env) :
    evalB (validAddP dU a b c k) z env = true ↔ ValidAdd (evalW dU z env).length (evalW (a 0) z env) (evalW (b 0) z env)
        (evalW (c 0) z env) (evalW (k 0) z env) := by
  unfold validAddP ValidAdd; simp only [evalB_and_iff, evalB_not_iff, evalB_bitAt, evalW_cons, evalW, List.length_nil,
    evalB_forAllIdx_iff, evalB_impB_iff, evalB_ltLenP, evalB_iffB_iff, evalB_xorB, evalB_majB,
    decide_eq_true_eq, PolyNatExpr.eval, List.getD_cons_zero, List.length_replicate, List.length_cons]
  constructor
  · rintro ⟨⟨hk0, hkD⟩, hall⟩; refine ⟨hk0, hkD, fun t ht => ?_⟩; have hc := hshift t; have h1 := hall t (by omega)
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at h1; exact h1 ht
  · rintro ⟨hk0, hkD, hall⟩; refine ⟨⟨hk0, hkD⟩, fun t _ hlt => ?_⟩; have hc := hshift t
    rw [hc.1] at hlt; rw [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]; exact hall t hlt
private def bitLtP (dU : WordProg) (a b : ℕ → WordProg) : BoolProg :=
  .existsIdx .inputLen (.and (.and (ltLenP (.unaryExpr (.loopVar 0)) dU)
      (.and (.not (.bitAt (a 1) (.unaryExpr (.loopVar 0)))) (.bitAt (b 1) (.unaryExpr (.loopVar 0)))))
    (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) dU) (.natCmp (.lt (.loopVar 1) (.loopVar 0))))
      (iffB (.bitAt (a 2) (.unaryExpr (.loopVar 0))) (.bitAt (b 2) (.unaryExpr (.loopVar 0)))))))
private theorem evalB_bitLtP (dU : WordProg) (a b : ℕ → WordProg) (z : Word) (env : List ℕ)
    (hd : (evalW dU z env).length ≤ z.length)
    (h1 : ∀ t : ℕ, evalW dU z (t :: env) = evalW dU z env ∧
      evalW (a 1) z (t :: env) = evalW (a 0) z env ∧ evalW (b 1) z (t :: env) = evalW (b 0) z env)
    (h2 : ∀ s t : ℕ, evalW dU z (s :: t :: env) = evalW dU z env ∧
      evalW (a 2) z (s :: t :: env) = evalW (a 0) z env ∧ evalW (b 2) z (s :: t :: env) = evalW (b 0) z env) :
    evalB (bitLtP dU a b) z env = true ↔ BitLt (evalW dU z env).length (evalW (a 0) z env) (evalW (b 0) z env) := by
  unfold bitLtP BitLt; simp only [evalB_existsIdx_iff, evalB_forAllIdx_iff, evalB_and_iff, evalB_impB_iff,
    evalB_not_iff, evalB_iffB_iff, evalB_ltLenP, evalB_bitAt, evalB_natCmp_iff, PolyNatBool.eval,
    PolyNatExpr.eval, evalW, List.getD_cons_zero, List.getD_cons_succ, List.length_replicate, decide_eq_true_eq]
  constructor
  · rintro ⟨t, _, ⟨⟨hlt, hat, hbt⟩, hhi⟩⟩; have hc1 := h1 t; rw [hc1.1] at hlt; rw [hc1.2.1] at hat; rw [hc1.2.2] at hbt
    refine ⟨t, hlt, hat, hbt, fun s hs hts => ?_⟩; have hc2 := h2 s t; have hs1 := hhi s (by omega)
    rw [hc2.1, hc2.2.1, hc2.2.2] at hs1; exact hs1 ⟨hs, hts⟩
  · rintro ⟨t, hlt, hat, hbt, hhi⟩; have hc1 := h1 t
    refine ⟨t, by omega, ⟨⟨by rw [hc1.1]; exact hlt, by rw [hc1.2.1]; exact hat,
      by rw [hc1.2.2]; exact hbt⟩, fun s _ ⟨hs, hts⟩ => ?_⟩⟩
    have hc2 := h2 s t; rw [hc2.1] at hs; rw [hc2.2.1, hc2.2.2]; exact hhi s hs hts
private def validPrefixSumP (nU wU bU body sumA carryA : WordProg) (isNeg : Bool)
    (maskBit : ℕ → BoolProg) : BoolProg :=
  let n1U := WordProg.cons true nU; let b1U := WordProg.cons true bU; let w2U := WordProg.append wU wU
  let i0 := WordProg.unaryExpr (.loopVar 0); let j0 := WordProg.unaryExpr (.loopVar 0)
  let sumAt := fun iE jE => WordProg.slice sumA (WordProg.mulUnary (.append (.mulUnary iE n1U) jE) bU) bU
  let carryAt := fun iE jE => WordProg.slice carryA (WordProg.mulUnary (.append (.mulUnary iE nU) jE) b1U) b1U
  let iD := fun d => WordProg.unaryExpr (.loopVar (1 + d)); let jD := fun d => WordProg.unaryExpr (.loopVar d)
  let entWord := fun d =>
    let entBase := WordProg.mulUnary (.append (.mulUnary (iD d) nU) (jD d)) w2U
    WordProg.ite (.and (.not (.natCmp (.eq (.loopVar (1 + d)) (.loopVar d)))) (maskBit d))
      (.slice body (if isNeg then WordProg.append entBase wU else entBase) wU) (.const [])
  let zeroCheck := BoolProg.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) bU)
    (.not (.bitAt (sumAt (.unaryExpr (.loopVar 1)) (.const [])) (.unaryExpr (.loopVar 0)))))
  let stepCheck := BoolProg.forAllIdx .inputLen (impB (ltLenP j0 nU)
    (validAddP bU (fun d => sumAt (iD d) (jD d)) entWord
      (fun d => sumAt (iD d) (.cons true (jD d))) (fun d => carryAt (iD d) (jD d))))
  .and (.and (eqLenP sumA (.mulUnary (.mulUnary nU n1U) bU)) (eqLenP carryA (.mulUnary (.mulUnary nU nU) b1U)))
    (.forAllIdx .inputLen (impB (ltLenP i0 nU) (.and zeroCheck stepCheck)))
private def s2X : WordProg := .fst (.fst .id)
private def s2Y1 : WordProg := .snd (.fst .id)
private def s2Y2 : WordProg := .snd .id
private def s2NU : WordProg := .fst (.fst s2X)
private def s2WU : WordProg := .snd (.fst s2X)
private def s2Body : WordProg := .snd s2X
private def s2BU : WordProg := .append s2WU s2NU
private def s2B1U : WordProg := .cons true s2BU
private def s2B2U : WordProg := .cons true s2B1U
private def s2N1U : WordProg := .cons true s2NU
private def ashgValidXProg : BoolProg :=
  .and (.and (.and (isPairP s2X) (isPairP (.fst s2X))) (.and (allTrueP s2NU) (allTrueP s2WU)))
    (eqLenP s2Body (.mulUnary (.mulUnary s2NU s2NU) (.append s2WU s2WU)))
private def ashgValidY1Prog : BoolProg :=
  let matP := WordProg.fst s2Y1; let y1a := WordProg.snd s2Y1; let posP := WordProg.fst y1a; let y1b := WordProg.snd y1a
  let negP := WordProg.fst y1b; let y1c := WordProg.snd y1b
  let cPosP := WordProg.fst y1c; let cNegP := WordProg.snd y1c
  let matBit := fun iE jE => BoolProg.bitAt matP (.append (.mulUnary iE s2NU) jE)
  let validMat := BoolProg.and (eqLenP matP (.mulUnary s2NU s2NU))
    (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) s2NU)
      (.and (matBit (.unaryExpr (.loopVar 0)) (.unaryExpr (.loopVar 0)))
        (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) s2NU)
          (.and (iffB (matBit (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0)))
              (matBit (.unaryExpr (.loopVar 0)) (.unaryExpr (.loopVar 1))))
            (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) s2NU)
              (impB (.and (matBit (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 1)))
                (matBit (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))))
                (matBit (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0))))))))))))
  let matMask := fun d => matBit (.unaryExpr (.loopVar (1 + d))) (.unaryExpr (.loopVar d))
  .and (.and (.and (.and (isPairP s2Y1) (isPairP y1a)) (.and (isPairP y1b) (isPairP y1c))) validMat)
    (.and (validPrefixSumP s2NU s2WU s2BU s2Body posP cPosP false matMask)
      (validPrefixSumP s2NU s2WU s2BU s2Body negP cNegP true matMask))
private def ashgValidY2Prog : BoolProg :=
  let posP := WordProg.fst (.snd s2Y1); let negP := WordProg.fst (.snd (.snd s2Y1))
  let maskS := WordProg.fst s2Y2; let y2a := WordProg.snd s2Y2
  let posS := WordProg.fst y2a; let y2b := WordProg.snd y2a; let negS := WordProg.fst y2b; let y2c := WordProg.snd y2b
  let cPosS := WordProg.fst y2c; let y2d := WordProg.snd y2c; let cNegS := WordProg.fst y2d; let y2e := WordProg.snd y2d
  let sumL := WordProg.fst y2e; let y2f := WordProg.snd y2e; let sumR := WordProg.fst y2f; let y2g := WordProg.snd y2f
  let cL := WordProg.fst y2g; let cR := WordProg.snd y2g
  let validPairs := BoolProg.and
    (.and (.and (isPairP s2Y2) (isPairP y2a)) (.and (isPairP y2b) (isPairP y2c)))
    (.and (.and (isPairP y2d) (isPairP y2e)) (.and (isPairP y2f) (isPairP y2g)))
  let sumAtN := fun arr d => WordProg.slice arr
    (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar d)) s2N1U) s2NU) s2BU) s2BU
  let totAt := fun arr d => WordProg.slice arr (.mulUnary (.unaryExpr (.loopVar d)) s2B1U) s2B1U
  let totCAt := fun arr d => WordProg.slice arr (.mulUnary (.unaryExpr (.loopVar d)) s2B2U) s2B2U
  let validTotals := BoolProg.and
    (.and (.and (eqLenP sumL (.mulUnary s2NU s2B1U)) (eqLenP sumR (.mulUnary s2NU s2B1U)))
      (.and (eqLenP cL (.mulUnary s2NU s2B2U)) (eqLenP cR (.mulUnary s2NU s2B2U))))
    (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) s2NU)
      (.and (validAddP s2B1U (sumAtN posS) (sumAtN negP) (totAt sumL) (totCAt cL))
        (validAddP s2B1U (sumAtN posP) (sumAtN negS) (totAt sumR) (totCAt cR)))))
  let sMask := fun d => BoolProg.bitAt maskS (.unaryExpr (.loopVar d))
  .and (.and (.and validPairs (eqLenP maskS s2NU))
      (.existsIdx .inputLen (.and (ltLenP (.unaryExpr (.loopVar 0)) s2NU) (sMask 0))))
    (.and (.and (validPrefixSumP s2NU s2WU s2BU s2Body posS cPosS false sMask)
        (validPrefixSumP s2NU s2WU s2BU s2Body negS cNegS true sMask))
      validTotals)
private def ashgNoBlockProg : BoolProg :=
  let maskS := WordProg.fst s2Y2; let sumL := WordProg.fst (.snd (.snd (.snd (.snd (.snd s2Y2)))))
  let sumR := WordProg.fst (.snd (.snd (.snd (.snd (.snd (.snd s2Y2))))))
  let totAt := fun arr d => WordProg.slice arr (.mulUnary (.unaryExpr (.loopVar d)) s2B1U) s2B1U
  .existsIdx .inputLen (.and (.and (ltLenP (.unaryExpr (.loopVar 0)) s2NU) (.bitAt maskS (.unaryExpr (.loopVar 0))))
    (.not (bitLtP s2B1U (totAt sumR) (totAt sumL))))
private def ashgSigma2VerifierProg : BoolProg :=
  .and (.and ashgValidXProg ashgValidY1Prog) (impB ashgValidY2Prog ashgNoBlockProg)
private def ValidPrefix (t : ASHGTable) (isNeg : Bool) (inc : ℕ → ℕ → Bool)
    (sumA carryA : Word) : Prop :=
  let n := t.numPlayers; let B := t.weightWidth + n
  sumA.length = n * (n + 1) * B ∧ carryA.length = n * n * (B + 1) ∧
  (∀ i < n, ∀ bit < B, (sliceAt sumA (i * (n + 1)) B).getD bit false = false) ∧ (∀ i < n, ∀ j < n,
    let e := t.entries.getD (i * n + j) ([], [])
    ValidAdd B (sliceAt sumA (i * (n + 1) + j) B)
      (if i ≠ j ∧ inc i j = true then (if isNeg then e.2 else e.1) else [])
      (sliceAt sumA (i * (n + 1) + (j + 1)) B) (sliceAt carryA (i * n + j) (B + 1)))
private theorem validPrefix_eval {t : ASHGTable} (hw : t.WellEncoded) {isNeg : Bool}
    {inc : ℕ → ℕ → Bool} {sumA carryA : Word} (hvp : ValidPrefix t isNeg inc sumA carryA) :
    ∀ i < t.numPlayers, ∀ j ≤ t.numPlayers,
      bitsToNat (sliceAt sumA (i * (t.numPlayers + 1) + j) (t.weightWidth + t.numPlayers)) = ∑ k ∈ Finset.range j,
          if i ≠ k ∧ inc i k = true then bitsToNat (if isNeg then (t.entries.getD (i * t.numPlayers + k) ([], [])).2
              else (t.entries.getD (i * t.numPlayers + k) ([], [])).1)
          else 0 := by
  intro i hi j hj
  induction j with
  | zero =>
    simp only [add_zero, Finset.range_zero, Finset.sum_empty]
    have hidx : i * (t.numPlayers + 1) < t.numPlayers * (t.numPlayers + 1) := by
      have hm : (i + 1) * (t.numPlayers + 1) ≤ t.numPlayers * (t.numPlayers + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hlen := sliceAt_length hvp.1 hidx
    have hnil : ∀ (w : Word), (∀ b < w.length, w.getD b false = false) → bitsToNat w = 0 := by
      intro w; induction w with
      | nil => intro _; rfl
      | cons hd tl ih =>
        intro h; have h0 : hd = false := by simpa using h 0 (Nat.zero_lt_succ _)
        subst h0; simp [bitsToNat, ih fun b hb => by simpa using h (b + 1) (by simp; omega)]
    exact hnil _ fun b hb => hvp.2.2.1 i hi b (hlen ▸ hb)
  | succ j ih =>
    have hjlt : j < t.numPlayers := by omega
    have hm : (i + 1) * (t.numPlayers + 1) ≤ t.numPlayers * (t.numPlayers + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; have hlen1 := sliceAt_length hvp.1 (by omega : i * (t.numPlayers + 1) + j < _)
    have hlen2 := sliceAt_length hvp.1 (by omega : i * (t.numPlayers + 1) + (j + 1) < _)
    have heIdx : i * t.numPlayers + j < t.entries.length := by
      rw [hw.1]; have hm2 : (i + 1) * t.numPlayers ≤ t.numPlayers * t.numPlayers := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm2; omega
    have heGet : t.entries.getD (i * t.numPlayers + j) ([], []) = t.entries[i * t.numPlayers + j] := by
      simp [List.getD_eq_getElem?_getD, heIdx]
    have heW := hw.2 _ (heGet ▸ List.getElem_mem heIdx)
    have hwLen : (if i ≠ j ∧ inc i j = true then (if isNeg then (t.entries.getD (i * t.numPlayers + j) ([], [])).2
          else (t.entries.getD (i * t.numPlayers + j) ([], [])).1) else []).length ≤
        t.weightWidth + t.numPlayers := by
      rw [heGet] at heW ⊢; split_ifs <;> simp only [heW.1, heW.2, List.length_nil] <;> omega
    rw [← validAdd_sound (by omega : (sliceAt sumA _ _).length ≤ _) hwLen hlen2 (hvp.2.2.2 i hi j hjlt),
      ih (by omega), Finset.sum_range_succ]
    congr 1; split_ifs <;> rfl
private def buildRowPrefix (n B : ℕ) (mag : ℕ → Word) : List Word × List Word :=
  let rec go : ℕ → Word → List Word × List Word
    | 0, acc => ([acc], [])
    | k + 1, acc =>
      let res := rippleAdd B acc (mag (n - (k + 1))) false; let tl := go k res.1; (acc :: tl.1, res.2 :: tl.2)
  go n (List.replicate B false)
private theorem buildRowPrefix_go_spec (n B : ℕ) (mag : ℕ → Word) (hmagLen : ∀ j < n, (mag j).length ≤ B) :
    ∀ (k : ℕ), k ≤ n → ∀ (acc : Word), acc.length = B →
      bitsToNat acc + (∑ j ∈ (Finset.range n).filter (fun j => n - k ≤ j), bitsToNat (mag j)) < 2 ^ B →
      let r := buildRowPrefix.go n B mag k acc
      r.1.length = k + 1 ∧ r.2.length = k ∧ (∀ w ∈ r.1, w.length = B) ∧ (∀ w ∈ r.2, w.length = B + 1) ∧
      (∀ t < k, ValidAdd B (r.1.getD t []) (mag (n - k + t)) (r.1.getD (t + 1) []) (r.2.getD t []))
  | 0, _, acc, haccLen, _ => by simp [buildRowPrefix.go, haccLen]
  | k + 1, hk, acc, haccLen, hbound => by
    let j0 := n - (k + 1); have hsplit : (Finset.range n).filter (fun j => j0 ≤ j) =
        insert j0 ((Finset.range n).filter (fun j => n - k ≤ j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    have hnm : j0 ∉ (Finset.range n).filter (fun j => n - k ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le]; intro _; omega
    rw [hsplit, Finset.sum_insert hnm] at hbound
    have hrip := rippleAdd_validAdd (by omega : acc.length ≤ B) (hmagLen j0 (by omega)) (by omega)
    let res := rippleAdd B acc (mag j0) false
    have ih := buildRowPrefix_go_spec n B mag hmagLen k (by omega) res.1 hrip.1 (by rw [hrip.2.2.2]; omega)
    have h1 : (buildRowPrefix.go n B mag (k + 1) acc).1 = acc :: (buildRowPrefix.go n B mag k res.1).1 := rfl
    have h2 : (buildRowPrefix.go n B mag (k + 1) acc).2 = res.2 :: (buildRowPrefix.go n B mag k res.1).2 := rfl
    refine ⟨by rw [h1, List.length_cons, ih.1], by rw [h2, List.length_cons, ih.2.1],
      fun w hw => by rw [h1] at hw; rcases List.mem_cons.mp hw with rfl | hw; exact haccLen; exact ih.2.2.1 w hw,
      fun w hw => by rw [h2] at hw; rcases List.mem_cons.mp hw with rfl | hw; exact hrip.2.1; exact ih.2.2.2.1 w hw,
      fun t ht => ?_⟩
    cases t with
    | zero =>
      rw [h1, h2]; simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
      have h0 : (buildRowPrefix.go n B mag k res.1).1.getD 0 [] = res.1 := by cases k <;> rfl
      rw [h0]; exact hrip.2.2.1
    | succ t' =>
      rw [h1, h2]; simp only [List.getD_cons_succ]; have heq : n - (k + 1) + (t' + 1) = n - k + t' := by omega
      rw [heq]; exact ih.2.2.2.2 t' (by omega)
private def buildAllPrefix (t : ASHGTable) (isNeg : Bool) (inc : ℕ → ℕ → Bool) : Word × Word :=
  let n := t.numPlayers; let B := t.weightWidth + n
  let rows := (List.range n).map fun i => buildRowPrefix n B fun j => if i ≠ j ∧ inc i j = true then
      let e := t.entries.getD (i * n + j) ([], []); if isNeg then e.2 else e.1
    else []
  (rows.flatMap fun r => r.1.flatMap id, rows.flatMap fun r => r.2.flatMap id)
private theorem buildAllPrefix_valid (t : ASHGTable) (hw : t.WellEncoded) (isNeg : Bool) (inc : ℕ → ℕ → Bool) :
    ValidPrefix t isNeg inc (buildAllPrefix t isNeg inc).1 (buildAllPrefix t isNeg inc).2 := by
  set n := t.numPlayers; set B := t.weightWidth + n
  let mag : ℕ → ℕ → Word := fun i j => if i ≠ j ∧ inc i j = true then
      let e := t.entries.getD (i * n + j) ([], []); if isNeg then e.2 else e.1
    else []
  have hmagW : ∀ i < n, ∀ j < n, (mag i j).length ≤ t.weightWidth := fun i hi j hj => by
    dsimp only [mag]; by_cases hcond : i ≠ j ∧ inc i j = true
    · simp only [hcond.1, hcond.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hw1 : t.entries.length = n * n := hw.1; have heIdx : i * n + j < t.entries.length := by
        rw [hw1]; have hm : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      have heGet : t.entries.getD (i * n + j) ([], []) = t.entries[i * n + j] := by
        simp [List.getD_eq_getElem?_getD, heIdx]
      have heW := hw.2 _ (heGet ▸ List.getElem_mem heIdx); rw [heGet] at heW ⊢; cases isNeg
      { simp [heW.1] }; { simp [heW.2] }
    · simp only [hcond, ↓reduceIte, List.length_nil, Nat.zero_le]
  have hrowSpec : ∀ i < n, let r := buildRowPrefix n B (mag i)
      r.1.length = n + 1 ∧ r.2.length = n ∧ (∀ w ∈ r.1, w.length = B) ∧ (∀ w ∈ r.2, w.length = B + 1) ∧
      r.1.getD 0 [] = List.replicate B false ∧
      (∀ j < n, ValidAdd B (r.1.getD j []) (mag i j) (r.1.getD (j + 1) []) (r.2.getD j [])) := by
    intro i hi; have hsumLt : (∑ j ∈ Finset.range n, bitsToNat (mag i j)) < 2 ^ B := by
      have h1 : (∑ j ∈ Finset.range n, bitsToNat (mag i j)) ≤ ∑ _j ∈ Finset.range n, 2 ^ t.weightWidth :=
        Finset.sum_le_sum fun j hj => by
          have hlt := bitsToNat_lt_two_pow (mag i j); have hp : 2 ^ (mag i j).length ≤ 2 ^ t.weightWidth :=
            Nat.pow_le_pow_right (by omega) (hmagW i hi j (Finset.mem_range.mp hj))
          omega
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have h2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := n)) (Nat.two_pow_pos t.weightWidth)
      have h3 : 2 ^ n * 2 ^ t.weightWidth = 2 ^ B := by
        change 2 ^ n * 2 ^ t.weightWidth = 2 ^ (t.weightWidth + n); rw [← Nat.pow_add, Nat.add_comm]
      exact lt_of_le_of_lt h1 (h3 ▸ h2)
    have hgo := buildRowPrefix_go_spec n B (mag i) (fun j hj => by have := hmagW i hi j hj; omega)
      n le_rfl (List.replicate B false) (by simp) (by
        rw [bitsToNat_replicate_false, zero_add, Nat.sub_self]
        have hf : (Finset.range n).filter (fun j => 0 ≤ j) = Finset.range n := by ext j; simp
        rwa [hf])
    refine ⟨hgo.1, hgo.2.1, hgo.2.2.1, hgo.2.2.2.1, by unfold buildRowPrefix; cases n <;> rfl, fun j hj => by
        have hstep := hgo.2.2.2.2 j hj; have h0 : n - n + j = j := by omega
        rwa [h0] at hstep⟩
  let rows := (List.range n).map fun i => buildRowPrefix n B (mag i)
  let sw := rows.flatMap Prod.fst; let cw := rows.flatMap Prod.snd; have hswLen : sw.length = n * (n + 1) := by
    simpa [sw, rows] using flatMap_length_const rows Prod.fst (n + 1) fun r hr => by
      simp only [rows, List.mem_map, List.mem_range] at hr; obtain ⟨i, hi, rfl⟩ := hr; exact (hrowSpec i hi).1
  have hcwLen : cw.length = n * n := by
    simpa [cw, rows] using flatMap_length_const rows Prod.snd n fun r hr => by
      simp only [rows, List.mem_map, List.mem_range] at hr; obtain ⟨i, hi, rfl⟩ := hr; exact (hrowSpec i hi).2.1
  have hswEach : ∀ w ∈ sw, w.length = B := fun w hw => by
    simp only [sw, rows, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨_, ⟨i, hi, rfl⟩, hw'⟩ := hw; exact (hrowSpec i hi).2.2.1 w hw'
  have hcwEach : ∀ w ∈ cw, w.length = B + 1 := fun w hw => by
    simp only [cw, rows, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨_, ⟨i, hi, rfl⟩, hw'⟩ := hw; exact (hrowSpec i hi).2.2.2.1 w hw'
  have hswGet : ∀ i < n, ∀ j ≤ n, sw.getD (i * (n + 1) + j) [] = (buildRowPrefix n B (mag i)).1.getD j [] := by
    intro i hi j hj; have h1 := flatMap_getD_const [] rows Prod.fst (n + 1) (fun r hr => by
      simp only [rows, List.mem_map, List.mem_range] at hr; obtain ⟨i', hi', rfl⟩ := hr; exact (hrowSpec i' hi').1)
      i (by simp [rows, hi]) j (by omega)
    simpa [sw, rows] using h1
  have hcwGet : ∀ i < n, ∀ j < n, cw.getD (i * n + j) [] = (buildRowPrefix n B (mag i)).2.getD j [] := by
    intro i hi j hj; have h1 := flatMap_getD_const [] rows Prod.snd n (fun r hr => by
      simp only [rows, List.mem_map, List.mem_range] at hr; obtain ⟨i', hi', rfl⟩ := hr; exact (hrowSpec i' hi').2.1)
      i (by simp [rows, hi]) j hj
    simpa [cw, rows] using h1
  have hsf : (buildAllPrefix t isNeg inc).1 = sw.flatMap id := by
    unfold buildAllPrefix; dsimp only [sw, rows, mag]; rw [List.flatMap_assoc]
  have hcf : (buildAllPrefix t isNeg inc).2 = cw.flatMap id := by
    unfold buildAllPrefix; dsimp only [cw, rows, mag]; rw [List.flatMap_assoc]
  unfold ValidPrefix; rw [hsf, hcf]; refine ⟨by rw [flatMap_length_const sw id B hswEach, hswLen],
    by rw [flatMap_length_const cw id (B + 1) hcwEach, hcwLen], ?_, ?_⟩
  · intro i hi bit hbit; have hm : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; have hidx : i * (n + 1) < sw.length := by omega
    rw [sliceAt_flatMap (f := id) sw hswEach _ hidx]
    have hg : sw[i * (n + 1)] = (buildRowPrefix n B (mag i)).1.getD 0 [] := by
      rw [← hswGet i hi 0 (Nat.zero_le _)]; simp [List.getD_eq_getElem?_getD, hidx]
    rw [id_eq, hg, (hrowSpec i hi).2.2.2.2.1]; simp [List.getD_eq_getElem?_getD]
  · intro i hi j hj; have hm1 : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hm2 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at hm1 hm2
    have h1 : i * (n + 1) + j < sw.length := (by omega); have h2 : i * (n + 1) + (j + 1) < sw.length := by omega
    have h3 : i * n + j < cw.length := by omega
    rw [sliceAt_flatMap (f := id) sw hswEach _ h1, sliceAt_flatMap (f := id) sw hswEach _ h2,
      sliceAt_flatMap (f := id) cw hcwEach _ h3]
    have hg1 : sw[i * (n + 1) + j] = (buildRowPrefix n B (mag i)).1.getD j [] := by
      rw [← hswGet i hi j (by omega)]; simp [List.getD_eq_getElem?_getD, h1]
    have hg2 : sw[i * (n + 1) + (j + 1)] = (buildRowPrefix n B (mag i)).1.getD (j + 1) [] := by
      rw [← hswGet i hi (j + 1) (by omega)]; simp [List.getD_eq_getElem?_getD, h2]
    have hgc : cw[i * n + j] = (buildRowPrefix n B (mag i)).2.getD j [] := by
      rw [← hcwGet i hi j hj]; simp [List.getD_eq_getElem?_getD, h3]
    simp only [id_eq]; rw [hg1, hg2, hgc]; exact (hrowSpec i hi).2.2.2.2.2 j hj
private theorem evalW_s2_basic (x y₁ y₂ : Word) (env : List ℕ) : evalW s2X (pairWord (pairWord x y₁) y₂) env = x ∧
    evalW s2Y1 (pairWord (pairWord x y₁) y₂) env = y₁ ∧ evalW s2Y2 (pairWord (pairWord x y₁) y₂) env = y₂ := by
  simp [s2X, s2Y1, s2Y2, evalW]
private theorem evalW_s2_x {x y₁ y₂ nU wU body : Word}
    (hux : unpairWord x = some (pairWord nU wU, body)) (env : List ℕ) :
    evalW s2NU (pairWord (pairWord x y₁) y₂) env = nU ∧ evalW s2WU (pairWord (pairWord x y₁) y₂) env = wU ∧
    evalW s2Body (pairWord (pairWord x y₁) y₂) env = body ∧ evalW s2BU (pairWord (pairWord x y₁) y₂) env = wU ++ nU ∧
    evalW s2B1U (pairWord (pairWord x y₁) y₂) env = true :: (wU ++ nU) ∧
    evalW s2B2U (pairWord (pairWord x y₁) y₂) env = true :: true :: (wU ++ nU) ∧
    evalW s2N1U (pairWord (pairWord x y₁) y₂) env = true :: nU := by
  simp [s2NU, s2WU, s2Body, s2BU, s2B1U, s2B2U, s2N1U, s2X, evalW, fstWord, sndWord, hux]
private theorem evalB_validPrefixSumP {z : Word} {t : ASHGTable} {nU wU body sumA carryA : Word}
    {sumAP carryAP : WordProg} {isNeg : Bool} {maskP : ℕ → BoolProg} {inc : ℕ → ℕ → Bool}
    (hzLen : t.weightWidth + t.numPlayers ≤ z.length)
    (hnEq : t.numPlayers = nU.length) (hwEq : t.weightWidth = wU.length)
    (hentEq : t.entries = decodeASHGEntries wU.length (nU.length * nU.length) body)
    (hevX : ∀ env, evalW s2NU z env = nU ∧ evalW s2WU z env = wU ∧ evalW s2Body z env = body ∧
      evalW s2BU z env = wU ++ nU)
    (hev : ∀ env, evalW sumAP z env = sumA ∧ evalW carryAP z env = carryA)
    (hmask : ∀ i < t.numPlayers, ∀ j < t.numPlayers,
      evalB (maskP 0) z [j, i] = inc i j ∧ ∀ t' : ℕ, evalB (maskP 1) z [t', j, i] = inc i j) :
    evalB (validPrefixSumP s2NU s2WU s2BU s2Body sumAP carryAP isNeg maskP) z [] = true ↔
      ValidPrefix t isNeg inc sumA carryA := by
  have hsliceEnt : ∀ i < t.numPlayers, ∀ j < t.numPlayers,
      (body.drop ((i * t.numPlayers + j) * (t.weightWidth + t.weightWidth) +
        if isNeg then t.weightWidth else 0)).take t.weightWidth =
      if isNeg then (t.entries.getD (i * t.numPlayers + j) ([], [])).2
      else (t.entries.getD (i * t.numPlayers + j) ([], [])).1 := by
    intro i hi j hj; have hm : (i + 1) * t.numPlayers ≤ t.numPlayers * t.numPlayers := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; have hidx : i * t.numPlayers + j < t.numPlayers * t.numPlayers := by omega
    have hget : t.entries.getD (i * t.numPlayers + j) ([], []) =
        let ch := (body.drop ((i * t.numPlayers + j) * (2 * t.weightWidth))).take (2 * t.weightWidth)
        (ch.take t.weightWidth, ch.drop t.weightWidth) := by
      rw [hentEq, ← hnEq, ← hwEq]; simp [decodeASHGEntries, List.getD_eq_getElem?_getD, hidx]
    rw [hget]; have h2w : t.weightWidth + t.weightWidth = 2 * t.weightWidth := (by omega); rw [h2w]; cases isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, List.take_take]; rw [Nat.min_eq_left (by omega)]
    · simp only [↓reduceIte, List.drop_take, List.drop_drop]
      have hs : 2 * t.weightWidth - t.weightWidth = t.weightWidth := (by omega); rw [hs]
  have hstepIff : ∀ i < t.numPlayers, ∀ j < t.numPlayers, evalB (validAddP s2BU
        (fun d => WordProg.slice sumAP (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar (1 + d))) (.cons true s2NU))
          (.unaryExpr (.loopVar d))) s2BU) s2BU)
        (fun d => WordProg.ite (.and (.not (.natCmp (.eq (.loopVar (1 + d)) (.loopVar d)))) (maskP d))
          (.slice s2Body (if isNeg then .append (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar (1 + d))) s2NU)
              (.unaryExpr (.loopVar d))) (.append s2WU s2WU)) s2WU
            else .mulUnary (.append (.mulUnary (.unaryExpr (.loopVar (1 + d))) s2NU)
              (.unaryExpr (.loopVar d))) (.append s2WU s2WU)) s2WU) (.const []))
        (fun d => WordProg.slice sumAP (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar (1 + d))) (.cons true s2NU))
          (.cons true (.unaryExpr (.loopVar d)))) s2BU) s2BU)
        (fun d => WordProg.slice carryAP (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar (1 + d))) s2NU)
          (.unaryExpr (.loopVar d))) (.cons true s2BU)) (.cons true s2BU))) z [j, i] = true ↔
      let e := t.entries.getD (i * t.numPlayers + j) ([], [])
      ValidAdd (t.weightWidth + t.numPlayers)
        (sliceAt sumA (i * (t.numPlayers + 1) + j) (t.weightWidth + t.numPlayers))
        (if i ≠ j ∧ inc i j = true then (if isNeg then e.2 else e.1) else [])
        (sliceAt sumA (i * (t.numPlayers + 1) + (j + 1)) (t.weightWidth + t.numPlayers))
        (sliceAt carryA (i * t.numPlayers + j) (t.weightWidth + t.numPlayers + 1)) := by
    intro i hi j hj
    rw [evalB_validAddP _ _ _ _ _ z [j, i] (by rw [(hevX _).2.2.2, List.length_append, ← hnEq, ← hwEq]; exact hzLen)
      (fun t' => ⟨by rw [(hevX _).2.2.2, (hevX _).2.2.2],
        by simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hev _).1],
        by simp only [evalW, evalB, PolyNatExpr.eval, PolyNatBool.eval, List.getD_cons_zero,
            List.getD_cons_succ, (hmask i hi j hj).1, (hmask i hi j hj).2 t', (hevX _).2.1, (hevX _).2.2.1]
           cases isNeg <;> simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.1],
        by simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hev _).1],
        by simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hev _).2]⟩)]
    have hcond : evalB (.and (.not (.natCmp (.eq (.loopVar 1) (.loopVar 0)))) (maskP 0)) z [j, i] =
        decide (i ≠ j ∧ inc i j = true) := by
      simp only [evalB, PolyNatBool.eval, PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        (hmask i hi j hj).1]; by_cases hij : i = j <;> cases hinc : inc i j <;> simp [hij]
    have hent : evalW (WordProg.ite (.and (.not (.natCmp (.eq (.loopVar 1) (.loopVar 0)))) (maskP 0))
        (.slice s2Body (if isNeg then .append (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar 1)) s2NU)
            (.unaryExpr (.loopVar 0))) (.append s2WU s2WU)) s2WU
          else .mulUnary (.append (.mulUnary (.unaryExpr (.loopVar 1)) s2NU)
            (.unaryExpr (.loopVar 0))) (.append s2WU s2WU)) s2WU) (.const [])) z [j, i] =
        if i ≠ j ∧ inc i j = true then (if isNeg then (t.entries.getD (i * t.numPlayers + j) ([], [])).2
            else (t.entries.getD (i * t.numPlayers + j) ([], [])).1) else [] := by
      simp only [evalW, hcond]; by_cases h : i ≠ j ∧ inc i j = true
      · simp only [h]; have hse := hsliceEnt i hi j hj
        cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hse ⊢ <;>
          simpa [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.1, (hevX _).2.2.1, ← hnEq, ← hwEq, h.1, h.2] using hse
      · simp [h]
    rw [hent]
    simp only [evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, List.length_append,
      List.length_cons, List.length_replicate, (hevX _).1, (hevX _).2.2.2, (hev _).1, (hev _).2,
      ← hnEq, ← hwEq, sliceAt]
  unfold validPrefixSumP ValidPrefix
  simp only [evalB_and_iff, evalB_eqLenP, evalB_forAllIdx_iff, evalB_impB_iff, evalB_ltLenP,
    evalB_not_iff, evalB_bitAt, decide_eq_true_eq, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hev _).1, (hev _).2]
  have hL1 : (evalW (.mulUnary (.mulUnary s2NU (.cons true s2NU)) s2BU) z []).length =
      t.numPlayers * (t.numPlayers + 1) * (t.weightWidth + t.numPlayers) := by
    simp [evalW, evalW_cons, (hevX _).1, (hevX _).2.2.2, ← hnEq, ← hwEq]
  have hL2 : (evalW (.mulUnary (.mulUnary s2NU s2NU) (.cons true s2BU)) z []).length =
      t.numPlayers * t.numPlayers * (t.weightWidth + t.numPlayers + 1) := by
    simp [evalW, evalW_cons, (hevX _).1, (hevX _).2.2.2, ← hnEq, ← hwEq]
  rw [hL1, hL2]; have hzeroIff : ∀ i < t.numPlayers,
      (∀ bit < z.length, (evalW (.unaryExpr (.loopVar 0)) z [bit, i]).length < (wU ++ nU).length →
        (evalW (WordProg.slice sumAP (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar 1)) (.cons true s2NU)) (.const
          [])) s2BU) s2BU) z [bit, i]).getD
          (evalW (.unaryExpr (.loopVar 0)) z [bit, i]).length false = false) ↔
      (∀ bit < t.weightWidth + t.numPlayers,
        (sliceAt sumA (i * (t.numPlayers + 1)) (t.weightWidth + t.numPlayers)).getD bit false = false) := by
    intro i hi; have hsimp : ∀ bit : ℕ, ((evalW (.unaryExpr (.loopVar 0)) z [bit, i]).length < (wU ++ nU).length →
          (evalW (WordProg.slice sumAP (.mulUnary (.append (.mulUnary (.unaryExpr (.loopVar 1)) (.cons true s2NU))
            (.const [])) s2BU) s2BU) z [bit, i]).getD
            (evalW (.unaryExpr (.loopVar 0)) z [bit, i]).length false = false) ↔
        (bit < t.weightWidth + t.numPlayers →
          (sliceAt sumA (i * (t.numPlayers + 1)) (t.weightWidth + t.numPlayers)).getD bit false = false) :=
            fun bit => by
      simp [evalW, evalW_cons, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hev _).1, ← hnEq, ← hwEq, sliceAt]
    exact ⟨fun h bit hbit => (hsimp bit).mp (h bit (by omega)) hbit, fun h bit _ => (hsimp bit).mpr (h bit)⟩
  constructor
  · rintro ⟨⟨hsl, hcl⟩, hall⟩
    refine ⟨hsl, hcl, fun i hi => (hzeroIff i hi).mp ?_, fun i hi j hj => (hstepIff i hi j hj).mp ?_⟩
    · have hi1 := hall i (by omega) (by simp [evalW, PolyNatExpr.eval, ← hnEq, hi]); exact hi1.1
    · have hi1 := hall i (by omega) (by simp [evalW, PolyNatExpr.eval, ← hnEq, hi])
      exact hi1.2 j (by omega) (by simp [evalW, PolyNatExpr.eval, ← hnEq, hj])
  · rintro ⟨hsl, hcl, hzero, hstep⟩; refine ⟨⟨hsl, hcl⟩, fun i _ hilt => ?_⟩
    have hi : i < t.numPlayers := by simpa [evalW, PolyNatExpr.eval, ← hnEq] using hilt
    refine ⟨(hzeroIff i hi).mpr (hzero i hi), fun j _ hjlt => ?_⟩
    have hj : j < t.numPlayers := by simpa [evalW, PolyNatExpr.eval, ← hnEq] using hjlt
    exact (hstepIff i hi j hj).mpr (hstep i hi j hj)
private theorem decodeASHGTable_unpack {x : Word} {t : ASHGTable} (hdec : decodeASHGTable x = some t) :
    ∃ nU wU body, unpairWord x = some (pairWord nU wU, body) ∧ t.numPlayers = nU.length ∧ t.weightWidth = wU.length ∧
      t.entries = decodeASHGEntries wU.length (nU.length * nU.length) body ∧
      nU.all (· == true) = true ∧ wU.all (· == true) = true ∧
      body.length = nU.length * nU.length * (2 * wU.length) := by
  unfold decodeASHGTable at hdec
  cases hu : unpairWord x with
  | none => simp [hu] at hdec
  | some p =>
    rcases p with ⟨hdr, body⟩; simp only [hu] at hdec
    cases hu1 : unpairWord hdr with
    | none => simp [hu1] at hdec
    | some p1 =>
      rcases p1 with ⟨nU, wU⟩; simp only [hu1] at hdec
      split_ifs at hdec with hc; simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq] at hc hdec
      subst hdec; exact ⟨nU, wU, body, by rw [unpairWord_sound hu1], rfl, rfl, rfl, hc.1.1, hc.1.2, hc.2⟩
private theorem evalB_ashgValidX (x y₁ y₂ : Word) : evalB ashgValidXProg (pairWord (pairWord x y₁) y₂) [] = true ↔
      ∃ t : ASHGTable, decodeASHGTable x = some t := by
  set z := pairWord (pairWord x y₁) y₂
  have hzLen : 4 * x.length + 3 ≤ z.length := by simp only [z, pairWord_length]; omega
  unfold ashgValidXProg; simp only [evalB_and_iff, evalB_isPairP, evalB_eqLenP, decide_eq_true_eq]
  have hxEq : ∀ env, evalW s2X z env = x := fun env => (evalW_s2_basic x y₁ y₂ env).1; rw [hxEq]; constructor
  · rintro ⟨⟨⟨⟨hdr, body, hu⟩, ⟨nU, wU, hu1⟩⟩, ⟨hnT, hwT⟩⟩, hblen⟩
    have hh : evalW (.fst s2X) z [] = hdr := (by simp [evalW, fstWord, hxEq, hu]); rw [hh] at hu1
    have hn : ∀ env, evalW s2NU z env = nU := fun env => by simp [s2NU, evalW, fstWord, hxEq, hu, hu1]
    have hw' : ∀ env, evalW s2WU z env = wU := fun env => by simp [s2WU, evalW, fstWord, sndWord, hxEq, hu, hu1]
    have hb : evalW s2Body z [] = body := by simp [s2Body, evalW, sndWord, hxEq, hu]
    have hx1 := congrArg List.length (unpairWord_sound hu); have hx2 := congrArg List.length (unpairWord_sound hu1)
    simp only [pairWord_length] at hx1 hx2
    rw [evalB_allTrueP _ _ _ (by rw [hn]; omega) (fun i => by rw [hn, hn]), hn] at hnT
    rw [evalB_allTrueP _ _ _ (by rw [hw']; omega) (fun i => by rw [hw', hw']), hw'] at hwT
    simp only [evalW, hn, hw', hb, List.length_append, List.length_replicate] at hblen
    have hblen' : body.length = nU.length * nU.length * (2 * wU.length) := by
      rwa [show wU.length + wU.length = 2 * wU.length by omega] at hblen
    exact ⟨_, by unfold decodeASHGTable; simp only [hu, hu1, hnT, hwT, hblen', decide_true, Bool.and_self,
      ↓reduceIte]; rfl⟩
  · rintro ⟨t, hdec⟩; obtain ⟨nU, wU, body, hux, _, _, _, hnA, hwA, hbl⟩ := decodeASHGTable_unpack hdec
    have hev := evalW_s2_x (y₁ := y₁) (y₂ := y₂) hux; have hx1 := congrArg List.length (unpairWord_sound hux)
    simp only [pairWord_length] at hx1
    refine ⟨⟨⟨⟨pairWord nU wU, body, hux⟩, ⟨nU, wU, by simp [evalW, fstWord, hxEq, hux]⟩⟩,
      ⟨(evalB_allTrueP _ _ _ (by rw [(hev _).1]; omega) (fun _ => by rw [(hev _).1, (hev _).1])).mpr
        (by rw [(hev _).1]; exact hnA),
       (evalB_allTrueP _ _ _ (by rw [(hev _).2.1]; omega) (fun _ => by rw [(hev _).2.1, (hev _).2.1])).mpr
         (by rw [(hev _).2.1]; exact hwA)⟩⟩, ?_⟩
    simp only [evalW]; rw [(hev []).1, (hev []).2.1, (hev []).2.2.1]
    simp only [List.length_append, List.length_replicate, show wU.length + wU.length = 2 * wU.length by omega]
    exact hbl
private theorem evalB_ashgValidY1 {x y₁ y₂ : Word} {t : ASHGTable} (hdec : decodeASHGTable x = some t) :
    evalB ashgValidY1Prog (pairWord (pairWord x y₁) y₂) [] = true ↔ ∃ matP posP negP cPosP cNegP : Word,
        y₁ = pairWord matP (pairWord posP (pairWord negP (pairWord cPosP cNegP))) ∧
        matP.length = t.numPlayers * t.numPlayers ∧
        (∀ i < t.numPlayers, matP.getD (i * t.numPlayers + i) false = true) ∧ (∀ i < t.numPlayers, ∀ j < t.numPlayers,
          matP.getD (i * t.numPlayers + j) false = matP.getD (j * t.numPlayers + i) false) ∧
        (∀ i < t.numPlayers, ∀ j < t.numPlayers, ∀ k < t.numPlayers, matP.getD (i * t.numPlayers + j) false = true →
          matP.getD (j * t.numPlayers + k) false = true → matP.getD (i * t.numPlayers + k) false = true) ∧
        ValidPrefix t false (fun i j => matP.getD (i * t.numPlayers + j) false) posP cPosP ∧
        ValidPrefix t true (fun i j => matP.getD (i * t.numPlayers + j) false) negP cNegP := by
  set z := pairWord (pairWord x y₁) y₂; have htw := decodeASHGTable_wellEncoded hdec
  have hzLen : t.weightWidth + t.numPlayers ≤ z.length := by simp [z, pairWord_length]; omega
  obtain ⟨nU, wU, body, hux, hnEq, hwEq, hentEq, _, _, _⟩ := decodeASHGTable_unpack hdec
  have hevX : ∀ env, evalW s2NU z env = nU ∧ evalW s2WU z env = wU ∧ evalW s2Body z env = body ∧
      evalW s2BU z env = wU ++ nU := fun env =>
    let h := evalW_s2_x (y₁ := y₁) (y₂ := y₂) hux env; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hy1B : ∀ env, evalW s2Y1 z env = y₁ := fun env => (evalW_s2_basic x y₁ y₂ env).2.1
  unfold ashgValidY1Prog; simp only [evalB_and_iff]; constructor
  · rintro ⟨⟨⟨⟨hp0, hp1⟩, ⟨hp2, hp3⟩⟩, hmat⟩, ⟨hposP, hnegP⟩⟩
    obtain ⟨matP, y1a, hy1⟩ := (evalB_isPairP _ _ _).mp hp0; rw [hy1B] at hy1
    obtain ⟨posP, y1b, hy1a⟩ := (evalB_isPairP _ _ _).mp hp1; simp [evalW, sndWord, hy1B, hy1] at hy1a
    obtain ⟨negP, y1c, hy1b⟩ := (evalB_isPairP _ _ _).mp hp2; simp [evalW, sndWord, hy1B, hy1, hy1a] at hy1b
    obtain ⟨cPosP, cNegP, hy1c⟩ := (evalB_isPairP _ _ _).mp hp3; simp [evalW, sndWord, hy1B, hy1, hy1a, hy1b] at hy1c
    have hy1Eq : y₁ = pairWord matP (pairWord posP (pairWord negP (pairWord cPosP cNegP))) := by
      rw [unpairWord_sound hy1, unpairWord_sound hy1a, unpairWord_sound hy1b, unpairWord_sound hy1c]
    have hmatEv : ∀ env, fstWord (evalW s2Y1 z env) = matP := fun env => by simp [hy1B, hy1Eq]
    simp only [evalB_and_iff, evalB_eqLenP, evalB_forAllIdx_iff, evalB_impB_iff, evalB_ltLenP,
      evalB_iffB_iff, evalB_bitAt, decide_eq_true_eq, evalW, PolyNatExpr.eval, List.getD_cons_zero,
      List.getD_cons_succ, List.length_replicate, List.length_append, (hevX _).1, hmatEv, ← hnEq] at hmat
    let mP : ℕ → BoolProg := fun d => .bitAt (.fst s2Y1)
      (.append (.mulUnary (.unaryExpr (.loopVar (1 + d))) s2NU) (.unaryExpr (.loopVar d)))
    have hmMask : ∀ i < t.numPlayers, ∀ j < t.numPlayers,
        evalB (mP 0) z [j, i] = matP.getD (i * t.numPlayers + j) false ∧
        ∀ t' : ℕ, evalB (mP 1) z [t', j, i] = matP.getD (i * t.numPlayers + j) false := fun _ _ _ _ =>
      ⟨by simp [mP, evalB_bitAt, evalW, PolyNatExpr.eval, (hevX _).1, hmatEv, ← hnEq],
       fun _ => by simp [mP, evalB_bitAt, evalW, PolyNatExpr.eval, (hevX _).1, hmatEv, ← hnEq]⟩
    have hposV : ValidPrefix t false (fun i j => matP.getD (i * t.numPlayers + j) false) posP cPosP :=
      (evalB_validPrefixSumP (sumA := posP) (carryA := cPosP) (maskP := mP) hzLen hnEq hwEq hentEq hevX
        (fun env => by simp [evalW, fstWord, sndWord, hy1B, hy1Eq]) hmMask).mp hposP
    have hnegV : ValidPrefix t true (fun i j => matP.getD (i * t.numPlayers + j) false) negP cNegP :=
      (evalB_validPrefixSumP (sumA := negP) (carryA := cNegP) (maskP := mP) hzLen hnEq hwEq hentEq hevX
        (fun env => by simp [evalW, fstWord, sndWord, hy1B, hy1Eq]) hmMask).mp hnegP
    refine ⟨matP, posP, negP, cPosP, cNegP, hy1Eq, hmat.1, fun i hi => (hmat.2 i (by omega) hi).1,
      fun i hi j hj => ((hmat.2 i (by omega) hi).2 j (by omega) hj).1,
      fun i hi j hj k hk h1 h2 => ((hmat.2 i (by omega) hi).2 j (by omega) hj).2 k (by omega) hk ⟨h1, h2⟩, hposV, hnegV⟩
  · rintro ⟨matP, posP, negP, cPosP, cNegP, hy1Eq, hmatLen, hRefl, hSymm, hTrans, hpP, hnP⟩
    have hmatEv : ∀ env, fstWord (evalW s2Y1 z env) = matP := fun env => by simp [hy1B, hy1Eq]
    let mP : ℕ → BoolProg := fun d => .bitAt (.fst s2Y1)
      (.append (.mulUnary (.unaryExpr (.loopVar (1 + d))) s2NU) (.unaryExpr (.loopVar d)))
    have hmMask : ∀ i < t.numPlayers, ∀ j < t.numPlayers,
        evalB (mP 0) z [j, i] = matP.getD (i * t.numPlayers + j) false ∧
        ∀ t' : ℕ, evalB (mP 1) z [t', j, i] = matP.getD (i * t.numPlayers + j) false := fun _ _ _ _ =>
      ⟨by simp [mP, evalB_bitAt, evalW, PolyNatExpr.eval, (hevX _).1, hmatEv, ← hnEq],
       fun _ => by simp [mP, evalB_bitAt, evalW, PolyNatExpr.eval, (hevX _).1, hmatEv, ← hnEq]⟩
    have hp0 : evalB (isPairP s2Y1) z [] = true :=
      (evalB_isPairP _ _ _).mpr ⟨matP, _, by simp only [hy1B, hy1Eq, unpairWord_pairWord]; rfl⟩
    have hp1 : evalB (isPairP (.snd s2Y1)) z [] = true :=
      (evalB_isPairP _ _ _).mpr ⟨posP, _, by simp only [evalW, sndWord, hy1B, hy1Eq, unpairWord_pairWord]; rfl⟩
    have hp2 : evalB (isPairP (.snd (.snd s2Y1))) z [] = true :=
      (evalB_isPairP _ _ _).mpr ⟨negP, _, by simp only [evalW, sndWord, hy1B, hy1Eq, unpairWord_pairWord]; rfl⟩
    have hp3 : evalB (isPairP (.snd (.snd (.snd s2Y1)))) z [] = true :=
      (evalB_isPairP _ _ _).mpr ⟨cPosP, cNegP, by simp only [evalW, sndWord, hy1B, hy1Eq, unpairWord_pairWord]⟩
    have hposP : evalB (validPrefixSumP s2NU s2WU s2BU s2Body (.fst (.snd s2Y1))
        (.fst (.snd (.snd (.snd s2Y1)))) false mP) z [] = true :=
      (evalB_validPrefixSumP (sumA := posP) (carryA := cPosP) (maskP := mP) hzLen hnEq hwEq hentEq hevX
        (fun env => by simp [evalW, fstWord, sndWord, hy1B, hy1Eq]) hmMask).mpr hpP
    have hnegP : evalB (validPrefixSumP s2NU s2WU s2BU s2Body (.fst (.snd (.snd s2Y1)))
        (.snd (.snd (.snd (.snd s2Y1)))) true mP) z [] = true :=
      (evalB_validPrefixSumP (sumA := negP) (carryA := cNegP) (maskP := mP) hzLen hnEq hwEq hentEq hevX
        (fun env => by simp [evalW, fstWord, sndWord, hy1B, hy1Eq]) hmMask).mpr hnP
    refine ⟨⟨⟨⟨hp0, hp1⟩, ⟨hp2, hp3⟩⟩, ?_⟩, ⟨hposP, hnegP⟩⟩
    simp only [evalB_and_iff, evalB_eqLenP, evalB_forAllIdx_iff, evalB_impB_iff, evalB_ltLenP,
      evalB_iffB_iff, evalB_bitAt, decide_eq_true_eq, evalW, PolyNatExpr.eval, List.getD_cons_zero,
      List.getD_cons_succ, List.length_replicate, List.length_append, (hevX _).1, hmatEv, ← hnEq]
    exact ⟨hmatLen, fun i _ hi => ⟨hRefl i hi, fun j _ hj => ⟨hSymm i hi j hj,
      fun k _ hk h12 => hTrans i hi j hj k hk h12.1 h12.2⟩⟩⟩
private theorem evalB_ashgValidY2 {x y₁ y₂ : Word} {t : ASHGTable} {matP posP negP cPosP cNegP : Word}
    (hdec : decodeASHGTable x = some t)
    (hy1Eq : y₁ = pairWord matP (pairWord posP (pairWord negP (pairWord cPosP cNegP)))) :
    evalB ashgValidY2Prog (pairWord (pairWord x y₁) y₂) [] = true ↔
      ∃ maskS posS negS cPosS cNegS sumL sumR cL cR : Word,
        y₂ = pairWord maskS (pairWord posS (pairWord negS (pairWord cPosS
          (pairWord cNegS (pairWord sumL (pairWord sumR (pairWord cL cR))))))) ∧
        maskS.length = t.numPlayers ∧ (∃ i < t.numPlayers, maskS.getD i false = true) ∧
        ValidPrefix t false (fun _ j => maskS.getD j false) posS cPosS ∧
        ValidPrefix t true (fun _ j => maskS.getD j false) negS cNegS ∧
        sumL.length = t.numPlayers * (t.weightWidth + t.numPlayers + 1) ∧
        sumR.length = t.numPlayers * (t.weightWidth + t.numPlayers + 1) ∧
        cL.length = t.numPlayers * (t.weightWidth + t.numPlayers + 2) ∧
        cR.length = t.numPlayers * (t.weightWidth + t.numPlayers + 2) ∧ (∀ i < t.numPlayers,
          ValidAdd (t.weightWidth + t.numPlayers + 1)
            (sliceAt posS (i * (t.numPlayers + 1) + t.numPlayers) (t.weightWidth + t.numPlayers))
            (sliceAt negP (i * (t.numPlayers + 1) + t.numPlayers) (t.weightWidth + t.numPlayers))
            (sliceAt sumL i (t.weightWidth + t.numPlayers + 1))
            (sliceAt cL i (t.weightWidth + t.numPlayers + 2)) ∧
          ValidAdd (t.weightWidth + t.numPlayers + 1)
            (sliceAt posP (i * (t.numPlayers + 1) + t.numPlayers) (t.weightWidth + t.numPlayers))
            (sliceAt negS (i * (t.numPlayers + 1) + t.numPlayers) (t.weightWidth + t.numPlayers))
            (sliceAt sumR i (t.weightWidth + t.numPlayers + 1))
            (sliceAt cR i (t.weightWidth + t.numPlayers + 2))) := by
  set z := pairWord (pairWord x y₁) y₂; have htw := decodeASHGTable_wellEncoded hdec
  have hzLen : t.weightWidth + t.numPlayers + 2 ≤ z.length := by simp [z, pairWord_length]; omega
  obtain ⟨nU, wU, body, hux, hnEq, hwEq, hentEq, _, _, _⟩ := decodeASHGTable_unpack hdec
  have hevX : ∀ env, evalW s2NU z env = nU ∧ evalW s2WU z env = wU ∧ evalW s2Body z env = body ∧
      evalW s2BU z env = wU ++ nU := fun env =>
    let h := evalW_s2_x (y₁ := y₁) (y₂ := y₂) hux env; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hevX2 : ∀ env, evalW s2B1U z env = true :: (wU ++ nU) ∧
      evalW s2B2U z env = true :: true :: (wU ++ nU) ∧ evalW s2N1U z env = true :: nU := fun env =>
    let h := evalW_s2_x (y₁ := y₁) (y₂ := y₂) hux env; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hy1B : ∀ env, evalW s2Y1 z env = y₁ := fun env => (evalW_s2_basic x y₁ y₂ env).2.1
  have hy2B : ∀ env, evalW s2Y2 z env = y₂ := fun env => (evalW_s2_basic x y₁ y₂ env).2.2
  have hevY1 : ∀ env, fstWord (sndWord (evalW s2Y1 z env)) = posP ∧
      fstWord (sndWord (sndWord (evalW s2Y1 z env))) = negP :=
    fun env => by simp [hy1B, hy1Eq]
  have hY2Core : ∀ maskS posS negS cPosS cNegS sumL sumR cL cR : Word,
      y₂ = pairWord maskS (pairWord posS (pairWord negS (pairWord cPosS
        (pairWord cNegS (pairWord sumL (pairWord sumR (pairWord cL cR))))))) →
      (∀ env, fstWord (evalW s2Y2 z env) = maskS ∧ fstWord (sndWord (evalW s2Y2 z env)) = posS ∧
        fstWord (sndWord (sndWord (evalW s2Y2 z env))) = negS ∧
        fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env)))))) = sumL ∧
        fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env))))))) = sumR ∧
        fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env)))))))) = cL ∧
        sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env)))))))) = cR) ∧
      (∀ i < t.numPlayers, ∀ j < t.numPlayers,
        evalB (.bitAt (.fst s2Y2) (.unaryExpr (.loopVar 0))) z [j, i] = maskS.getD j false ∧
        ∀ t' : ℕ, evalB (.bitAt (.fst s2Y2) (.unaryExpr (.loopVar 1))) z [t', j, i] = maskS.getD j false) := by
    intro maskS posS negS cPosS cNegS sumL sumR cL cR hy2Eq
    have hev : ∀ env, fstWord (evalW s2Y2 z env) = maskS ∧ fstWord (sndWord (evalW s2Y2 z env)) = posS ∧
        fstWord (sndWord (sndWord (evalW s2Y2 z env))) = negS ∧
        fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env)))))) = sumL ∧
        fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env))))))) = sumR ∧
        fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env)))))))) = cL ∧
        sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env)))))))) = cR :=
      fun env => by simp [hy2B, hy2Eq]
    exact ⟨hev, fun _ _ _ _ => ⟨by simp [evalB_bitAt, evalW, PolyNatExpr.eval, (hev _).1],
      fun _ => by simp [evalB_bitAt, evalW, PolyNatExpr.eval, (hev _).1]⟩⟩
  unfold ashgValidY2Prog; simp only [evalB_and_iff]; constructor
  · rintro ⟨⟨⟨⟨⟨⟨hp0, hp1⟩, ⟨hp2, hp3⟩⟩, ⟨⟨hp4, hp5⟩, ⟨hp6, hp7⟩⟩⟩, hmsLen⟩, hmsNE⟩, ⟨⟨hposS, hnegS⟩, htot⟩⟩
    obtain ⟨maskS, y2a, hy20⟩ := (evalB_isPairP _ _ _).mp hp0; rw [hy2B] at hy20
    obtain ⟨posS, y2b, hy21⟩ := (evalB_isPairP _ _ _).mp hp1; simp [evalW, sndWord, hy2B, hy20] at hy21
    obtain ⟨negS, y2c, hy22⟩ := (evalB_isPairP _ _ _).mp hp2; simp [evalW, sndWord, hy2B, hy20, hy21] at hy22
    obtain ⟨cPosS, y2d, hy23⟩ := (evalB_isPairP _ _ _).mp hp3; simp [evalW, sndWord, hy2B, hy20, hy21, hy22] at hy23
    obtain ⟨cNegS, y2e, hy24⟩ := (evalB_isPairP _ _ _).mp hp4
    simp [evalW, sndWord, hy2B, hy20, hy21, hy22, hy23] at hy24
    obtain ⟨sumL, y2f, hy25⟩ := (evalB_isPairP _ _ _).mp hp5
    simp [evalW, sndWord, hy2B, hy20, hy21, hy22, hy23, hy24] at hy25
    obtain ⟨sumR, y2g, hy26⟩ := (evalB_isPairP _ _ _).mp hp6
    simp [evalW, sndWord, hy2B, hy20, hy21, hy22, hy23, hy24, hy25] at hy26
    obtain ⟨cL, cR, hy27⟩ := (evalB_isPairP _ _ _).mp hp7
    simp [evalW, sndWord, hy2B, hy20, hy21, hy22, hy23, hy24, hy25, hy26] at hy27
    have hy2Eq : y₂ = pairWord maskS (pairWord posS (pairWord negS (pairWord cPosS
        (pairWord cNegS (pairWord sumL (pairWord sumR (pairWord cL cR))))))) := by
      rw [unpairWord_sound hy20, unpairWord_sound hy21, unpairWord_sound hy22, unpairWord_sound hy23,
        unpairWord_sound hy24, unpairWord_sound hy25, unpairWord_sound hy26, unpairWord_sound hy27]
    obtain ⟨hevY2, hsMask⟩ := hY2Core _ _ _ _ _ _ _ _ _ hy2Eq; rw [evalB_existsIdx_iff] at hmsNE
    simp only [evalB_and_iff, evalB_ltLenP, evalB_bitAt, decide_eq_true_eq, evalW,
      PolyNatExpr.eval, List.getD_cons_zero, List.length_replicate, (hevX _).1, (hevY2 _).1, ← hnEq] at hmsNE
    obtain ⟨i0, _, hi0, him0⟩ := hmsNE
    simp only [evalB_and_iff, evalB_eqLenP, evalB_forAllIdx_iff, evalB_impB_iff, evalB_ltLenP,
      decide_eq_true_eq, evalW, PolyNatExpr.eval, List.getD_cons_zero, List.length_replicate,
      List.length_cons, List.length_append, (hevX _).1, (hevX2 _).1, (hevX2 _).2.1,
      (hevY2 _).2.2.2.1, (hevY2 _).2.2.2.2.1, (hevY2 _).2.2.2.2.2.1, (hevY2 _).2.2.2.2.2.2, ← hnEq, ← hwEq] at htot
    refine ⟨maskS, posS, negS, cPosS, cNegS, sumL, sumR, cL, cR, hy2Eq,
      by simpa [evalB_eqLenP, evalW, (hevX _).1, (hevY2 _).1, ← hnEq] using hmsLen, ⟨i0, hi0, him0⟩,
      (evalB_validPrefixSumP (by omega) hnEq hwEq hentEq hevX
        (fun env => by simp [evalW, fstWord, sndWord, hy2B, hy2Eq]) hsMask).mp hposS,
      (evalB_validPrefixSumP (by omega) hnEq hwEq hentEq hevX
        (fun env => by simp [evalW, fstWord, sndWord, hy2B, hy2Eq]) hsMask).mp hnegS,
      htot.1.1.1, htot.1.1.2, htot.1.2.1, htot.1.2.2, fun i hi => ?_⟩
    have hti := htot.2 i (by omega) hi
    exact ⟨by simpa [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
        (hevX2 _).2.2, (hevY1 _).2, (hevY2 _).2.1, (hevY2 _).2.2.2.1, (hevY2 _).2.2.2.2.2.1, ← hnEq, ← hwEq, sliceAt]
        using (evalB_validAddP _ _ _ _ _ z [i] (by rw [(hevX2 _).1]; simp [← hnEq, ← hwEq]; omega)
          (fun _ => by simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
            (hevX2 _).2.2, (hevY1 _).2, (hevY2 _).2.1, (hevY2 _).2.2.2.1, (hevY2 _).2.2.2.2.2.1])).mp hti.1,
      by simpa [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
        (hevX2 _).2.2, (hevY1 _).1, (hevY2 _).2.2.1, (hevY2 _).2.2.2.2.1, (hevY2 _).2.2.2.2.2.2, ← hnEq, ← hwEq,
          sliceAt]
        using (evalB_validAddP _ _ _ _ _ z [i] (by rw [(hevX2 _).1]; simp [← hnEq, ← hwEq]; omega)
          (fun _ => by simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
            (hevX2 _).2.2, (hevY1 _).1, (hevY2 _).2.2.1, (hevY2 _).2.2.2.2.1, (hevY2 _).2.2.2.2.2.2])).mp hti.2⟩
  · rintro ⟨maskS, posS, negS, cPosS, cNegS, sumL, sumR, cL, cR, hy2Eq, hmsLen, ⟨i0, hi0, him0⟩,
      hpS, hnS, hslLen, hsrLen, hclLen, hcrLen, htotS⟩
    obtain ⟨hevY2, hsMask⟩ := hY2Core _ _ _ _ _ _ _ _ _ hy2Eq
    refine ⟨⟨⟨⟨⟨⟨(evalB_isPairP _ _ _).mpr ⟨maskS, _, by simp only [hy2B, hy2Eq, unpairWord_pairWord]; rfl⟩,
      (evalB_isPairP _ _ _).mpr ⟨posS, _, by simp only [evalW, sndWord, hy2B, hy2Eq, unpairWord_pairWord]; rfl⟩⟩,
      ⟨(evalB_isPairP _ _ _).mpr ⟨negS, _, by simp only [evalW, sndWord, hy2B, hy2Eq, unpairWord_pairWord]; rfl⟩,
      (evalB_isPairP _ _ _).mpr ⟨cPosS, _, by simp only [evalW, sndWord, hy2B, hy2Eq, unpairWord_pairWord]; rfl⟩⟩⟩,
      ⟨⟨(evalB_isPairP _ _ _).mpr ⟨cNegS, _, by simp only [evalW, sndWord, hy2B, hy2Eq, unpairWord_pairWord]; rfl⟩,
      (evalB_isPairP _ _ _).mpr ⟨sumL, _, by simp only [evalW, sndWord, hy2B, hy2Eq, unpairWord_pairWord]; rfl⟩⟩,
      ⟨(evalB_isPairP _ _ _).mpr ⟨sumR, _, by simp only [evalW, sndWord, hy2B, hy2Eq, unpairWord_pairWord]; rfl⟩,
      (evalB_isPairP _ _ _).mpr ⟨cL, cR, by simp only [evalW, sndWord, hy2B, hy2Eq, unpairWord_pairWord]⟩⟩⟩⟩,
      by simp [evalB_eqLenP, evalW, (hevX _).1, (hevY2 _).1, ← hnEq, hmsLen]⟩, ?_⟩,
      ⟨⟨(evalB_validPrefixSumP (by omega) hnEq hwEq hentEq hevX
          (fun env => by simp [evalW, fstWord, sndWord, hy2B, hy2Eq]) hsMask).mpr hpS,
        (evalB_validPrefixSumP (by omega) hnEq hwEq hentEq hevX
          (fun env => by simp [evalW, fstWord, sndWord, hy2B, hy2Eq]) hsMask).mpr hnS⟩, ?_⟩⟩
    · rw [evalB_existsIdx_iff]; simp only [evalB_and_iff, evalB_ltLenP, evalB_bitAt, decide_eq_true_eq, evalW,
        PolyNatExpr.eval, List.getD_cons_zero, List.length_replicate, (hevX _).1, (hevY2 _).1, ← hnEq]
      exact ⟨i0, by omega, hi0, him0⟩
    · simp only [evalB_and_iff, evalB_eqLenP, evalB_forAllIdx_iff, evalB_impB_iff, evalB_ltLenP,
        decide_eq_true_eq, evalW, PolyNatExpr.eval, List.getD_cons_zero, List.length_replicate,
        List.length_cons, List.length_append, (hevX _).1, (hevX2 _).1, (hevX2 _).2.1,
        (hevY2 _).2.2.2.1, (hevY2 _).2.2.2.2.1, (hevY2 _).2.2.2.2.2.1, (hevY2 _).2.2.2.2.2.2, ← hnEq, ← hwEq]
      refine ⟨⟨⟨hslLen, hsrLen⟩, ⟨hclLen, hcrLen⟩⟩, fun i _ hilt => ⟨?_, ?_⟩⟩
      · rw [evalB_validAddP _ _ _ _ _ z [i] (by rw [(hevX2 _).1]; simp [← hnEq, ← hwEq]; omega)
          (fun _ => by simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
            (hevX2 _).2.2, (hevY1 _).2, (hevY2 _).2.1, (hevY2 _).2.2.2.1, (hevY2 _).2.2.2.2.2.1])]
        simpa [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
          (hevX2 _).2.2, (hevY1 _).2, (hevY2 _).2.1, (hevY2 _).2.2.2.1, (hevY2 _).2.2.2.2.2.1,
          ← hnEq, ← hwEq, sliceAt] using (htotS i hilt).1
      · rw [evalB_validAddP _ _ _ _ _ z [i] (by rw [(hevX2 _).1]; simp [← hnEq, ← hwEq]; omega)
          (fun _ => by simp [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
            (hevX2 _).2.2, (hevY1 _).1, (hevY2 _).2.2.1, (hevY2 _).2.2.2.2.1, (hevY2 _).2.2.2.2.2.2])]
        simpa [evalW, PolyNatExpr.eval, (hevX _).1, (hevX _).2.2.2, (hevX2 _).1, (hevX2 _).2.1,
          (hevX2 _).2.2, (hevY1 _).1, (hevY2 _).2.2.1, (hevY2 _).2.2.2.2.1, (hevY2 _).2.2.2.2.2.2,
          ← hnEq, ← hwEq, sliceAt] using (htotS i hilt).2
private theorem evalB_ashgNoBlock {x y₁ y₂ : Word} {t : ASHGTable} {maskS posS negS cPosS cNegS sumL sumR cL cR : Word}
    (hdec : decodeASHGTable x = some t)
    (hy2Eq : y₂ = pairWord maskS (pairWord posS (pairWord negS (pairWord cPosS
      (pairWord cNegS (pairWord sumL (pairWord sumR (pairWord cL cR)))))))) :
    evalB ashgNoBlockProg (pairWord (pairWord x y₁) y₂) [] = true ↔ ∃ i < t.numPlayers, maskS.getD i false = true ∧
        ¬ BitLt (t.weightWidth + t.numPlayers + 1)
          (sliceAt sumR i (t.weightWidth + t.numPlayers + 1))
          (sliceAt sumL i (t.weightWidth + t.numPlayers + 1)) := by
  set z := pairWord (pairWord x y₁) y₂; have htw := decodeASHGTable_wellEncoded hdec
  have hzLen : t.weightWidth + t.numPlayers + 2 ≤ z.length := by simp [z, pairWord_length]; omega
  obtain ⟨nU, wU, body, hux, hnEq, hwEq, _, _, _, _⟩ := decodeASHGTable_unpack hdec
  have hevX : ∀ env, evalW s2NU z env = nU ∧ evalW s2B1U z env = true :: (wU ++ nU) := fun env =>
    let h := evalW_s2_x (y₁ := y₁) (y₂ := y₂) hux env; ⟨h.1, h.2.2.2.2.1⟩
  have hy2B : ∀ env, evalW s2Y2 z env = y₂ := fun env => (evalW_s2_basic x y₁ y₂ env).2.2
  have hevY2 : ∀ env, fstWord (evalW s2Y2 z env) = maskS ∧
      fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env)))))) = sumL ∧
      fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (evalW s2Y2 z env))))))) = sumR :=
    fun env => by simp [hy2B, hy2Eq]
  unfold ashgNoBlockProg; rw [evalB_existsIdx_iff]
  simp only [evalB_and_iff, evalB_ltLenP, evalB_bitAt, evalB_not_iff, decide_eq_true_eq,
    evalW, PolyNatExpr.eval, List.getD_cons_zero, List.length_replicate, (hevX _).1, (hevY2 _).1, ← hnEq]
  have hltIff : ∀ i < t.numPlayers,
      evalB (bitLtP s2B1U (fun d => WordProg.slice (.fst (.snd (.snd (.snd (.snd (.snd (.snd s2Y2)))))))
          (.mulUnary (.unaryExpr (.loopVar d)) s2B1U) s2B1U)
        (fun d => WordProg.slice (.fst (.snd (.snd (.snd (.snd (.snd s2Y2))))))
          (.mulUnary (.unaryExpr (.loopVar d)) s2B1U) s2B1U)) z [i] = true ↔
      BitLt (t.weightWidth + t.numPlayers + 1)
        (sliceAt sumR i (t.weightWidth + t.numPlayers + 1))
        (sliceAt sumL i (t.weightWidth + t.numPlayers + 1)) := fun i _ => by
    rw [evalB_bitLtP _ _ _ z [i] (by rw [(hevX _).2]; simp [← hnEq, ← hwEq]; omega)
      (fun _ => by simp [evalW, PolyNatExpr.eval, (hevX _).2, (hevY2 _).2.1, (hevY2 _).2.2])
      (fun _ _ => by simp [evalW, PolyNatExpr.eval, (hevX _).2, (hevY2 _).2.1, (hevY2 _).2.2])]
    simp [evalW, PolyNatExpr.eval, (hevX _).2, (hevY2 _).2.1, (hevY2 _).2.2, ← hnEq, ← hwEq, sliceAt]
  constructor
  · rintro ⟨i, _, ⟨hi, him⟩, hnf⟩; refine ⟨i, hi, him, fun hlt => ?_⟩
    have ht := (hltIff i hi).mpr hlt; rw [ht] at hnf; exact Bool.noConfusion hnf
  · rintro ⟨i, hi, him, hnot⟩
    refine ⟨i, by omega, ⟨hi, him⟩, Bool.eq_false_iff.mpr fun ht => hnot ((hltIff i hi).mp ht)⟩
private theorem ashgTable_util_eq_prefix_diff {t : ASHGTable} (hw : t.WellEncoded)
    {inc : ℕ → ℕ → Bool} {posA cPosA negA cNegA : Word}
    (hp : ValidPrefix t false inc posA cPosA) (hn : ValidPrefix t true inc negA cNegA)
    (i : Fin t.numPlayers) (S : Finset (Fin t.numPlayers)) (hS : ∀ k : Fin t.numPlayers, k ∈ S ↔ inc i.1 k.1 = true) :
    t.toASHG.util i S =
      (bitsToNat (sliceAt posA (i.1 * (t.numPlayers + 1) + t.numPlayers) (t.weightWidth + t.numPlayers)) : ℤ) -
      (bitsToNat (sliceAt negA (i.1 * (t.numPlayers + 1) + t.numPlayers) (t.weightWidth + t.numPlayers)) : ℤ) := by
  rw [validPrefix_eval hw hp i.1 i.2 t.numPlayers le_rfl, validPrefix_eval hw hn i.1 i.2 t.numPlayers le_rfl]
  unfold ASHG.util ASHGTable.toASHG; dsimp only; push_cast; rw [← Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ S, (if i = j then (0 : ℤ)
      else (bitsToNat (t.entries.getD (i.1 * t.numPlayers + j.1) ([], [])).1 : ℤ) -
        (bitsToNat (t.entries.getD (i.1 * t.numPlayers + j.1) ([], [])).2 : ℤ)) =
      ∑ j : Fin t.numPlayers, if j ∈ S then (if i = j then (0 : ℤ)
        else (bitsToNat (t.entries.getD (i.1 * t.numPlayers + j.1) ([], [])).1 : ℤ) -
          (bitsToNat (t.entries.getD (i.1 * t.numPlayers + j.1) ([], [])).2 : ℤ)) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1]; refine Finset.sum_bij (fun (j : Fin t.numPlayers) _ => j.1) (fun j _ => Finset.mem_range.mpr j.2)
    (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun j _ => ?_)
  by_cases hjS : j ∈ S
  · have hinc : inc i.1 j.1 = true := (hS j).mp hjS; by_cases hij : i = j
    { subst hij; simp [hjS] }; { have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h); simp [hjS, hij, hne, hinc] }
  · have hinc : inc i.1 j.1 ≠ true := fun h => hjS ((hS j).mpr h); simp [hjS, hinc]
/-- **`Σ₂ᵖ` Membership (`ashgCoreExist_in_sigma2`):** `InQuantSigma 2 ASHGCoreExistLang` via `ashgSigma2VerifierProg`.
  -/
theorem ashgCoreExist_in_sigma2 : InQuantSigma 2 ASHGCoreExistLang := by
  let R₂ : Lang := fun z => evalB ashgSigma2VerifierProg z []
  have hR₂_inP : InP R₂ := ⟨⟨ashgSigma2VerifierProg⟩, fun _ => rfl⟩
  let p₁ : PolyBound := ⟨40, 3⟩; let p₂ : PolyBound := ⟨80, 3⟩
  let R₁ : Lang := fun x₁ => @decide (∀ y₂ : Word, y₂.length ≤ p₂.eval x₁.length →
    R₂ (pairWord x₁ y₂) = true) (Classical.propDecidable _)
  have hR₁_pi1 : InQuantPi 1 R₁ := by rw [inQuantPi_succ_iff]; exact ⟨p₂, R₂, hR₂_inP, fun x₁ => by simp [R₁]⟩
  rw [inQuantSigma_succ_iff]; refine ⟨p₁, R₁, hR₁_pi1, fun x => ?_⟩; rw [ashgCoreExistLang_iff]; constructor
  · rintro ⟨t, hdec, P, hCore⟩; have htw := decodeASHGTable_wellEncoded hdec
    let n := t.numPlayers; let W := t.weightWidth; let B := W + n
    let incP : ℕ → ℕ → Bool := fun i j =>
      if hi : i < n then if hj : j < n then decide ((⟨j, hj⟩ : Fin n) ∈ P.part ⟨i, hi⟩) else false else false
    let matP : Word := (List.range n).flatMap fun i => (List.range n).map fun j => incP i j
    have hmatLen : matP.length = n * n := by
      simp [matP, flatMap_length_const (List.range n) (fun i => (List.range n).map fun j => incP i j) n (by simp)]
    have hmatGet : ∀ i < t.numPlayers, ∀ j < t.numPlayers, matP.getD (i * t.numPlayers + j) false = incP i j :=
      fun i hi j hj => by
      have h1 := flatMap_getD_const false (List.range n) (fun a => (List.range n).map fun b => incP a b) n
        (by simp) i (by simp [n, hi]) j hj
      simpa [matP, n, List.getD_eq_getElem?_getD, hj] using h1
    let posPair := buildAllPrefix t false incP; let negPair := buildAllPrefix t true incP
    have hpV := buildAllPrefix_valid t htw.1 false incP; have hnV := buildAllPrefix_valid t htw.1 true incP
    let y₁ := pairWord matP (pairWord posPair.1 (pairWord negPair.1 (pairWord posPair.2 negPair.2)))
    have hy1Len : y₁.length ≤ p₁.eval x.length := by
      have hnX := htw.2.1; have hWX := htw.2.2; have hp1 : posPair.1.length = n * (n + 1) * (W + n) := hpV.1
      have hp2 : posPair.2.length = n * n * (W + n + 1) := hpV.2.1
      have hn1 : negPair.1.length = n * (n + 1) * (W + n) := hnV.1
      have hn2 : negPair.2.length = n * n * (W + n + 1) := hnV.2.1
      simp only [y₁, pairWord_length, hmatLen, hp1, hp2, hn1, hn2, p₁, PolyBound.eval]
      have hM : ∀ a b c k : ℕ, a ≤ x.length + 1 → b ≤ x.length + 1 → c ≤ k * (x.length + 1) →
          a * b * c ≤ k * (x.length + 1) ^ 3 := fun a b c k ha hb hc => by
        calc a * b * c ≤ (x.length + 1) * (x.length + 1) * (k * (x.length + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
          _ = k * (x.length + 1) ^ 3 := by ring
      have h1 := hM n n 1 1 (by omega) (by omega) (by omega)
      have h2 := hM n (n + 1) (W + n) 2 (by omega) (by omega) (by omega)
      have h3 := hM n n (W + n + 1) 3 (by omega) (by omega) (by omega)
      have h4 := Nat.one_le_pow 3 (x.length + 1) (by omega); simp only [Nat.mul_one] at h1; omega
    refine ⟨y₁, hy1Len, ?_⟩; simp only [R₁, decide_eq_true_eq]; intro y₂ _
    change evalB ashgSigma2VerifierProg (pairWord (pairWord x y₁) y₂) [] = true
    unfold ashgSigma2VerifierProg; rw [evalB_and_iff, evalB_and_iff, evalB_impB_iff]
    refine ⟨⟨(evalB_ashgValidX x y₁ y₂).mpr ⟨t, hdec⟩, (evalB_ashgValidY1 hdec).mpr
      ⟨matP, posPair.1, negPair.1, posPair.2, negPair.2, rfl, hmatLen,
        fun i hi => by rw [hmatGet i hi i hi]; simp [incP, n, hi], fun i hi j hj => by
          rw [hmatGet i hi j hj, hmatGet j hj i hi]; simp only [incP, n, hi, hj, ↓reduceDIte, decide_eq_decide]
          exact ⟨fun h => ((part_eq_iff_mem_part P ⟨j, hj⟩ ⟨i, hi⟩).mpr h).symm ▸ mem_part_self P ⟨i, hi⟩,
            fun h => ((part_eq_iff_mem_part P ⟨i, hi⟩ ⟨j, hj⟩).mpr h).symm ▸ mem_part_self P ⟨j, hj⟩⟩,
        fun i hi j hj k hk h1 h2 => by
          rw [hmatGet i hi j hj] at h1; rw [hmatGet j hj k hk] at h2; rw [hmatGet i hi k hk]
          simp only [incP, n, hi, hj, hk, ↓reduceDIte, decide_eq_true_eq] at h1 h2 ⊢
          rw [← (part_eq_iff_mem_part P ⟨j, hj⟩ ⟨i, hi⟩).mpr h1]; exact h2,
        ⟨hpV.1, hpV.2.1, hpV.2.2.1, fun i hi j hj => by simpa only [hmatGet i hi j hj] using hpV.2.2.2 i hi j hj⟩,
        ⟨hnV.1, hnV.2.1, hnV.2.2.1, fun i hi j hj => by simpa only [hmatGet i hi j hj] using hnV.2.2.2 i hi j hj⟩⟩⟩, ?_⟩
    intro hv2; obtain ⟨maskS, posS, negS, cPosS, cNegS, sumL, sumR, cL, cR, hy2Eq, hmsLen, ⟨i0, hi0, him0⟩,
      hpS, hnS, hslLen, hsrLen, hclLen, hcrLen, htotS⟩ := (evalB_ashgValidY2 hdec rfl).mp hv2
    rw [evalB_ashgNoBlock hdec hy2Eq]
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => maskS.getD j.1 false = true
    have hnb := hCore S; unfold StronglyBlocks at hnb; push Not at hnb
    obtain ⟨p, hpS', hpNot⟩ := hnb ⟨⟨i0, hi0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him0⟩⟩
    rw [t.toASHG.strictPref_iff] at hpNot; push Not at hpNot; refine ⟨p.1, p.2, (Finset.mem_filter.mp hpS').2, ?_⟩
    rw [bitLt_iff_bitsToNat_lt (B + 1) _ _ (sliceAt_length hsrLen p.2) (sliceAt_length hslLen p.2)]
    have hm : (p.1 + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; have hidxN : p.1 * (n + 1) + n < n * (n + 1) := by omega
    have hL := (validAdd_sound (by rw [sliceAt_length hpS.1 hidxN]; omega)
      (by rw [sliceAt_length hnV.1 hidxN]; omega) (sliceAt_length hslLen p.2) (htotS p.1 p.2).1).symm
    have hR := (validAdd_sound (by rw [sliceAt_length hpV.1 hidxN]; omega)
      (by rw [sliceAt_length hnS.1 hidxN]; omega) (sliceAt_length hsrLen p.2) (htotS p.1 p.2).2).symm
    have huS := ashgTable_util_eq_prefix_diff htw.1 hpS hnS p S (fun k => by simp [S])
    have huP := ashgTable_util_eq_prefix_diff htw.1 hpV hnV p (P.part p) (fun k => by simp [incP, n, p.2, k.2])
    rw [hL, hR]; intro hlt; have hltZ : (bitsToNat (sliceAt posPair.1 (p.1 * (n + 1) + n) B) : ℤ) +
        (bitsToNat (sliceAt negS (p.1 * (n + 1) + n) B) : ℤ) < (bitsToNat (sliceAt posS (p.1 * (n + 1) + n) B) : ℤ) +
        (bitsToNat (sliceAt negPair.1 (p.1 * (n + 1) + n) B) : ℤ) := by exact_mod_cast hlt
    linarith
  · rintro ⟨y₁, _, hR1⟩; simp only [R₁, decide_eq_true_eq] at hR1; have h0 := hR1 [] (Nat.zero_le _)
    change evalB ashgSigma2VerifierProg (pairWord (pairWord x y₁) []) [] = true at h0
    unfold ashgSigma2VerifierProg at h0; rw [evalB_and_iff, evalB_and_iff] at h0
    obtain ⟨t, hdec⟩ := (evalB_ashgValidX x y₁ []).mp h0.1.1
    obtain ⟨matP, posP, negP, cPosP, cNegP, hy1Eq, hmatLen, hRefl, hSymm, hTrans, hpP, hnP⟩ :=
      (evalB_ashgValidY1 hdec).mp h0.1.2
    have htw := decodeASHGTable_wellEncoded hdec; let n := t.numPlayers; let W := t.weightWidth; let B := W + n
    let P : CoalitionPartition t.numPlayers := partitionOfFn fun i : Fin t.numPlayers =>
      Finset.univ.filter fun j : Fin t.numPlayers => matP.getD (i.1 * t.numPlayers + j.1) false = true
    have hPmem : ∀ i j : Fin t.numPlayers, j ∈ P.part i ↔ matP.getD (i.1 * t.numPlayers + j.1) false = true := by
      intro i j; simp only [P, mem_part_partitionOfFn, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (h j).mpr (hRefl j.1 j.2), fun h k => ⟨fun hk =>
        hTrans j.1 j.2 i.1 i.2 k.1 k.2 ((hSymm i.1 i.2 j.1 j.2).symm.trans h) hk,
        fun hk => hTrans i.1 i.2 j.1 j.2 k.1 k.2 h hk⟩⟩
    refine ⟨t, hdec, P, fun S hblk => ?_⟩; obtain ⟨⟨p0, hp0⟩, hSall⟩ := hblk
    let maskS : Word := (List.range n).map fun j => if hj : j < n then decide ((⟨j, hj⟩ : Fin n) ∈ S) else false
    have hmsLen : maskS.length = n := by simp [maskS]
    have hmsGet : ∀ j (hj : j < n), maskS.getD j false = decide ((⟨j, hj⟩ : Fin n) ∈ S) := fun j hj => by
      simp [maskS, List.getD_eq_getElem?_getD, hj]
    let posSP := buildAllPrefix t false (fun _ j => maskS.getD j false)
    let negSP := buildAllPrefix t true (fun _ j => maskS.getD j false)
    have hpsV := buildAllPrefix_valid t htw.1 false (fun _ j => maskS.getD j false)
    have hnsV := buildAllPrefix_valid t htw.1 true (fun _ j => maskS.getD j false)
    let totL := (List.range n).map fun i => rippleAdd (B + 1) (sliceAt posSP.1 (i * (n + 1) + n) B)
      (sliceAt negP (i * (n + 1) + n) B) false
    let totR := (List.range n).map fun i => rippleAdd (B + 1) (sliceAt posP (i * (n + 1) + n) B)
      (sliceAt negSP.1 (i * (n + 1) + n) B) false
    let sumL := totL.flatMap Prod.fst; let cL := totL.flatMap Prod.snd
    let sumR := totR.flatMap Prod.fst; let cR := totR.flatMap Prod.snd; have htotSpec : ∀ i < n,
        let aL := sliceAt posSP.1 (i * (n + 1) + n) B; let bL := sliceAt negP (i * (n + 1) + n) B
        let aR := sliceAt posP (i * (n + 1) + n) B; let bR := sliceAt negSP.1 (i * (n + 1) + n) B
        (rippleAdd (B + 1) aL bL false).1.length = B + 1 ∧ (rippleAdd (B + 1) aL bL false).2.length = B + 2 ∧
        ValidAdd (B + 1) aL bL (rippleAdd (B + 1) aL bL false).1 (rippleAdd (B + 1) aL bL false).2 ∧
        (rippleAdd (B + 1) aR bR false).1.length = B + 1 ∧ (rippleAdd (B + 1) aR bR false).2.length = B + 2 ∧
        ValidAdd (B + 1) aR bR (rippleAdd (B + 1) aR bR false).1 (rippleAdd (B + 1) aR bR false).2 := fun i hi => by
      have hm : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm; have hidx : i * (n + 1) + n < n * (n + 1) := by omega
      have hBnd : ∀ u v : Word, u.length = n * (n + 1) * B → v.length = n * (n + 1) * B →
          (rippleAdd (B + 1) (sliceAt u (i * (n + 1) + n) B) (sliceAt v (i * (n + 1) + n) B) false).1.length = B + 1 ∧
          (rippleAdd (B + 1) (sliceAt u (i * (n + 1) + n) B) (sliceAt v (i * (n + 1) + n) B) false).2.length = B + 2 ∧
          ValidAdd (B + 1) (sliceAt u (i * (n + 1) + n) B) (sliceAt v (i * (n + 1) + n) B)
            (rippleAdd (B + 1) (sliceAt u (i * (n + 1) + n) B) (sliceAt v (i * (n + 1) + n) B) false).1
            (rippleAdd (B + 1) (sliceAt u (i * (n + 1) + n) B) (sliceAt v (i * (n + 1) + n) B) false).2 :=
              fun u v hu hv => by
        have h1 := bitsToNat_lt_two_pow (sliceAt u (i * (n + 1) + n) B)
        have h2 := bitsToNat_lt_two_pow (sliceAt v (i * (n + 1) + n) B)
        rw [sliceAt_length hu hidx] at h1; rw [sliceAt_length hv hidx] at h2
        have hlt : bitsToNat (sliceAt u (i * (n + 1) + n) B) + bitsToNat (sliceAt v (i * (n + 1) + n) B) <
            2 ^ (B + 1) := by rw [pow_succ]; omega
        have hr := rippleAdd_validAdd (by rw [sliceAt_length hu hidx]; exact Nat.le_succ B)
          (by rw [sliceAt_length hv hidx]; exact Nat.le_succ B) hlt
        exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
      have hL := hBnd _ _ hpsV.1 hnP.1; have hR := hBnd _ _ hpP.1 hnsV.1
      exact ⟨hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2⟩
    have hslLen : sumL.length = n * (B + 1) := by
      simpa [sumL, totL] using flatMap_length_const totL Prod.fst (B + 1) fun p hp => by
        obtain ⟨i, hi, rfl⟩ := (by simpa [totL] using hp : ∃ i < n, _ = p); exact (htotSpec i hi).1
    have hclLen : cL.length = n * (B + 2) := by
      simpa [cL, totL] using flatMap_length_const totL Prod.snd (B + 2) fun p hp => by
        obtain ⟨i, hi, rfl⟩ := (by simpa [totL] using hp : ∃ i < n, _ = p); exact (htotSpec i hi).2.1
    have hsrLen : sumR.length = n * (B + 1) := by
      simpa [sumR, totR] using flatMap_length_const totR Prod.fst (B + 1) fun p hp => by
        obtain ⟨i, hi, rfl⟩ := (by simpa [totR] using hp : ∃ i < n, _ = p); exact (htotSpec i hi).2.2.2.1
    have hcrLen : cR.length = n * (B + 2) := by
      simpa [cR, totR] using flatMap_length_const totR Prod.snd (B + 2) fun p hp => by
        obtain ⟨i, hi, rfl⟩ := (by simpa [totR] using hp : ∃ i < n, _ = p); exact (htotSpec i hi).2.2.2.2.1
    let y₂ := pairWord maskS (pairWord posSP.1 (pairWord negSP.1 (pairWord posSP.2
      (pairWord negSP.2 (pairWord sumL (pairWord sumR (pairWord cL cR)))))))
    have hy2Len : y₂.length ≤ p₂.eval (pairWord x y₁).length := by
      set L := (pairWord x y₁).length; have hxL : x.length ≤ L := by simp [L, pairWord_length]; omega
      have hps1 : posSP.1.length = n * (n + 1) * (W + n) := hpsV.1
      have hps2 : posSP.2.length = n * n * (W + n + 1) := hpsV.2.1
      have hns1 : negSP.1.length = n * (n + 1) * (W + n) := hnsV.1
      have hns2 : negSP.2.length = n * n * (W + n + 1) := hnsV.2.1
      simp only [y₂, pairWord_length, hmsLen, hps1, hps2, hns1, hns2, hslLen, hsrLen, hclLen, hcrLen,
        p₂, PolyBound.eval, B]
      have hM : ∀ a b c k : ℕ, a ≤ L + 1 → b ≤ L + 1 → c ≤ k * (L + 1) →
          a * b * c ≤ k * (L + 1) ^ 3 := fun a b c k ha hb hc => by
        calc a * b * c ≤ (L + 1) * (L + 1) * (k * (L + 1)) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
          _ = k * (L + 1) ^ 3 := by ring
      have h1 := hM n (n + 1) (W + n) 2 (by omega) (by omega) (by omega)
      have h2 := hM n n (W + n + 1) 3 (by omega) (by omega) (by omega)
      have h3 := hM n 1 (W + n + 2) 4 (by omega) (by omega) (by omega)
      have h4 := Nat.mul_le_mul_left n (show W + n + 1 ≤ W + n + 2 by omega)
      have h5 := hM (L + 1) 1 1 1 (by omega) (by omega) (by omega)
      have h6 := Nat.one_le_pow 3 (L + 1) (by omega); simp only [Nat.mul_one] at h3 h5; omega
    have htotV : ∀ i < n, ValidAdd (B + 1) (sliceAt posSP.1 (i * (n + 1) + n) B) (sliceAt negP (i * (n + 1) + n) B)
          (sliceAt sumL i (B + 1)) (sliceAt cL i (B + 2)) ∧
        ValidAdd (B + 1) (sliceAt posP (i * (n + 1) + n) B) (sliceAt negSP.1 (i * (n + 1) + n) B)
          (sliceAt sumR i (B + 1)) (sliceAt cR i (B + 2)) := fun i hi => by
      have hSL1 := sliceAt_flatMap (f := Prod.fst) totL (fun p hp => by
        simp only [totL, List.mem_map, List.mem_range] at hp; obtain ⟨k, hk, rfl⟩ := hp; exact (htotSpec k hk).1)
        i (by simp [totL, hi])
      have hSL2 := sliceAt_flatMap (f := Prod.snd) totL (fun p hp => by
        simp only [totL, List.mem_map, List.mem_range] at hp; obtain ⟨k, hk, rfl⟩ := hp; exact (htotSpec k hk).2.1)
        i (by simp [totL, hi])
      have hSR1 := sliceAt_flatMap (f := Prod.fst) totR (fun p hp => by
        simp only [totR, List.mem_map, List.mem_range] at hp; obtain ⟨k, hk, rfl⟩ := hp; exact (htotSpec k hk).2.2.2.1)
        i (by simp [totR, hi])
      have hSR2 := sliceAt_flatMap (f := Prod.snd) totR (fun p hp => by
        simp only [totR, List.mem_map, List.mem_range] at hp; obtain ⟨k, hk, rfl⟩ := hp
        exact (htotSpec k hk).2.2.2.2.1)
        i (by simp [totR, hi])
      rw [show sliceAt sumL i (B + 1) = (totL[i]'(by simp [totL, hi])).1 from hSL1,
        show sliceAt cL i (B + 2) = (totL[i]'(by simp [totL, hi])).2 from hSL2,
        show sliceAt sumR i (B + 1) = (totR[i]'(by simp [totR, hi])).1 from hSR1,
        show sliceAt cR i (B + 2) = (totR[i]'(by simp [totR, hi])).2 from hSR2]
      simpa [totL, totR] using ⟨(htotSpec i hi).2.2.1, (htotSpec i hi).2.2.2.2.2⟩
    have hv2True : evalB ashgValidY2Prog (pairWord (pairWord x y₁) y₂) [] = true :=
      (evalB_ashgValidY2 hdec hy1Eq).mpr ⟨maskS, posSP.1, negSP.1, posSP.2, negSP.2, sumL, sumR, cL, cR,
        rfl, hmsLen, ⟨p0.1, p0.2, by rw [hmsGet p0.1 p0.2]; simp [hp0]⟩, hpsV, hnsV,
        hslLen, hsrLen, hclLen, hcrLen, htotV⟩
    have hR2 := hR1 y₂ hy2Len; change evalB ashgSigma2VerifierProg (pairWord (pairWord x y₁) y₂) [] = true at hR2
    unfold ashgSigma2VerifierProg at hR2; rw [evalB_and_iff, evalB_impB_iff] at hR2
    obtain ⟨i, hi, him, hnotLt⟩ := (evalB_ashgNoBlock hdec rfl).mp (hR2.2 hv2True); let p : Fin n := ⟨i, hi⟩
    have hpS : p ∈ S := (by rw [hmsGet i hi] at him; exact of_decide_eq_true him); have hpStrict := hSall p hpS
    rw [t.toASHG.strictPref_iff] at hpStrict
    rw [bitLt_iff_bitsToNat_lt (B + 1) _ _ (sliceAt_length hsrLen hi) (sliceAt_length hslLen hi)] at hnotLt
    have hm : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at hm
    have hidxN : i * (n + 1) + n < n * (n + 1) := by omega
    have hL := (validAdd_sound (by rw [sliceAt_length hpsV.1 hidxN]; omega)
      (by rw [sliceAt_length hnP.1 hidxN]; omega) (sliceAt_length hslLen hi) (htotV i hi).1).symm
    have hR := (validAdd_sound (by rw [sliceAt_length hpP.1 hidxN]; omega)
      (by rw [sliceAt_length hnsV.1 hidxN]; omega) (sliceAt_length hsrLen hi) (htotV i hi).2).symm
    have huS := ashgTable_util_eq_prefix_diff htw.1 hpsV hnsV p S (fun k => by rw [hmsGet k.1 k.2]; simp)
    have huP := ashgTable_util_eq_prefix_diff htw.1 hpP hnP p (P.part p) (fun k => hPmem p k); rw [hL, hR] at hnotLt
    have hleZ : (bitsToNat (sliceAt posSP.1 (i * (n + 1) + n) B) : ℤ) +
        (bitsToNat (sliceAt negP (i * (n + 1) + n) B) : ℤ) ≤ (bitsToNat (sliceAt posP (i * (n + 1) + n) B) : ℤ) +
        (bitsToNat (sliceAt negSP.1 (i * (n + 1) + n) B) : ℤ) := by exact_mod_cast (not_lt.mp hnotLt)
    rw [huS, huP] at hpStrict; dsimp only [p] at hpStrict; linarith
/-! ## Section 3: Woeginger (2013) `Σ₂ᵖ`-Completeness of ASHG Core Stability & `Stockmeyer76` Bridge -/
private theorem ashg_eq {n : ℕ} {G₁ G₂ : ASHG n} (h : ∀ i j, G₁.val i j = G₂.val i j) : G₁ = G₂ := by
  cases G₁; cases G₂; congr; funext i j; exact h i j
private theorem hundred_mul_succ_lt_two_pow (X : ℕ) : 100 * (X + 1) < 2 ^ (X + 8) := by
  induction X with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 8) = 2 * 2 ^ (k + 8) := (by rw [show k + 1 + 8 = (k + 8) + 1 by omega, pow_succ']); omega
/-- Signed magnitude encoder into `(posBits, negBits)` of width `W`. -/
def encodeSignedWeight (W : ℕ) (v : ℤ) : Word × Word :=
  if 0 ≤ v then (natToBits W v.toNat, natToBits W 0) else (natToBits W 0, natToBits W (-v).toNat)
private theorem encodeSignedWeight_spec {W : ℕ} {v : ℤ} (hpos : v < (2 ^ W : ℕ)) (hneg : -v < (2 ^ W : ℕ)) :
    (encodeSignedWeight W v).1.length = W ∧ (encodeSignedWeight W v).2.length = W ∧
    (bitsToNat (encodeSignedWeight W v).1 : ℤ) - (bitsToNat (encodeSignedWeight W v).2 : ℤ) = v := by
  unfold encodeSignedWeight; split_ifs with h0
  · refine ⟨natToBits_length _ _, natToBits_length _ _, ?_⟩
    rw [bitsToNat_natToBits_of_lt (by omega), bitsToNat_natToBits_of_lt (Nat.two_pow_pos W)]; omega
  · refine ⟨natToBits_length _ _, natToBits_length _ _, ?_⟩
    rw [bitsToNat_natToBits_of_lt (Nat.two_pow_pos W), bitsToNat_natToBits_of_lt (by omega)]; omega
/-- Fixed `5`-player empty-core `ASHGTable` encoding `c5EmptyCoreASHG` (fallback for malformed/empty `QBF₂`). -/
def c5EmptyCoreASHGTable : ASHGTable where
  numPlayers := 5
  weightWidth := 4
  entries := (List.range 25).map fun idx =>
    let i := idx / 5; let j := idx % 5
    if i = j then (natToBits 4 0, natToBits 4 0) else if (i + 1) % 5 = j then (natToBits 4 3, natToBits 4 0)
    else if (j + 1) % 5 = i then (natToBits 4 1, natToBits 4 0) else (natToBits 4 0, natToBits 4 10)
/-- Concrete binary word encoding `c5EmptyCoreASHGTable` (`ASHGCoreExistLang c5EmptyCoreASHGWord = false`). -/
def c5EmptyCoreASHGWord : Word := encodeASHGTable c5EmptyCoreASHGTable
private theorem c5EmptyCoreASHGTable_wellEncoded : c5EmptyCoreASHGTable.WellEncoded := by
  refine ⟨by decide, fun e he => ?_⟩; simp only [c5EmptyCoreASHGTable, List.mem_map, List.mem_range] at he
  obtain ⟨idx, _, rfl⟩ := he; split_ifs <;> exact ⟨natToBits_length _ _, natToBits_length _ _⟩
private theorem c5EmptyCoreASHGTable_toASHG : c5EmptyCoreASHGTable.toASHG = c5EmptyCoreASHG :=
  ashg_eq fun i j => by fin_cases i <;> fin_cases j <;> decide
/-- `c5EmptyCoreASHGWord` is a well-encoded negative instance of `ASHGCoreExistLang`. -/
theorem c5EmptyCoreASHGWord_not_in_lang : ASHGCoreExistLang c5EmptyCoreASHGWord = false := by
  cases h : ASHGCoreExistLang c5EmptyCoreASHGWord; · rfl
  · exfalso; obtain ⟨t, hdec, P, hCore⟩ := (ashgCoreExistLang_iff _).mp h
    rw [c5EmptyCoreASHGWord, decodeASHGTable_encodeASHGTable c5EmptyCoreASHGTable_wellEncoded] at hdec
    injection hdec with ht; subst ht; rw [c5EmptyCoreASHGTable_toASHG] at hCore
    exact c5_asymmetric_ashg_empty_core ⟨P, hCore⟩
/-- Tests whether a 3-DNF cube `c` has an out-of-range positive literal (`varIdx ≥ m₀ + m₁ ∧ pos = true`). -/
def cubeHasOutOfRangePos (m₀ m₁ : ℕ) (c : Clause3) : Bool := (c.l₁.pos && decide (m₀ + m₁ ≤ c.l₁.varIdx)) ||
  (c.l₂.pos && decide (m₀ + m₁ ≤ c.l₂.varIdx)) || (c.l₃.pos && decide (m₀ + m₁ ≤ c.l₃.varIdx))
/-- Tests whether player index `q` is a falsifying witness for literal `l` under `(X, m₀, m₁)`. -/
def litFalsifiedByPlayer (X m₀ m₁ : ℕ) (l : Literal) (q : ℕ) : Bool := if 6 ≤ q ∧ q < 6 + 3 * X then
    let i := (q - 6) / 3; let r := (q - 6) % 3
    if r = 1 then decide (i < m₀ ∧ l.pos = true ∧ l.varIdx = i)
    else if r = 2 then decide (i < m₀ ∧ l.pos = false ∧ l.varIdx = i) else false
  else if 6 + 3 * X ≤ q ∧ q < 6 + 5 * X then
    let j := (q - (6 + 3 * X)) / 2; let r := (q - (6 + 3 * X)) % 2
    if r = 0 then decide (j < m₁ ∧ l.pos = false ∧ l.varIdx = m₀ + j)
    else decide (j < m₁ ∧ l.pos = true ∧ l.varIdx = m₀ + j)
  else false
/-- Tests whether player index `q` is a falsifying witness for any of the three literals of cube `c`. -/
def cubeFalsifiedByPlayer (X m₀ m₁ : ℕ) (c : Clause3) (q : ℕ) : Bool := litFalsifiedByPlayer X m₀ m₁ c.l₁ q ||
  litFalsifiedByPlayer X m₀ m₁ c.l₂ q || litFalsifiedByPlayer X m₀ m₁ c.l₃ q
private def isFreeXY (X q : ℕ) : Prop := (6 ≤ q ∧ q < 6 + 3 * X ∧ (q - 6) % 3 ≠ 0) ∨ (6 + 3 * X ≤ q ∧ q < 6 + 5 * X)
private instance (X q : ℕ) : Decidable (isFreeXY X q) := by unfold isFreeXY; infer_instance
private def wM (X : ℕ) : ℤ := 100 * (X + 1)
private def wValG (X p q : ℕ) : ℤ := if q < 5 then (if (p + 1) % 5 = q then 3 else if (q + 1) % 5 = p then 1 else -10)
  else if p = 0 ∧ q = 5 then 4 else -wM X
private def wValZ (X q : ℕ) : ℤ := if q = 0 then 2 * (X : ℤ) - 1
  else if 6 + 5 * X ≤ q ∧ q < 6 + 6 * X then 2 else if isFreeXY X q then 0 else -wM X
private def wValXS (X i q : ℕ) : ℤ := if q = 6 + 3 * i + 1 ∨ q = 6 + 3 * i + 2 then 2 else -wM X
private def wValXTF (X i r q : ℕ) : ℤ := if q = 6 + 3 * i then 2 * (X : ℤ) + 4
  else if q = 6 + 3 * i + (3 - r) then -wM X else if q = 5 then (X : ℤ) + 1
  else if 6 + 5 * X ≤ q ∧ q < 6 + 6 * X then -1 else if isFreeXY X q then 0 else -wM X
private def wValY (X j r q : ℕ) : ℤ := if q = 6 + 3 * X + 2 * j + (1 - r) then -wM X
  else if q = 5 then (X : ℤ) + 1 else if 6 + 5 * X ≤ q ∧ q < 6 + 6 * X then -1 else if isFreeXY X q then 0 else -wM X
private def wValCLPos (X q : ℕ) : ℤ := if q = 5 then 1
  else if isFreeXY X q ∨ (6 + 5 * X ≤ q ∧ q < 6 + 6 * X) then 0 else -wM X
private def wValCL (X : ℕ) (φ : QBFkInst 2) (c q : ℕ) : ℤ := if hc : c < φ.matrix.length then
    let cl := φ.matrix[c]'hc
    if cubeHasOutOfRangePos (φ.blockLens 0) (φ.blockLens 1) cl then wValCLPos X q else if q = 5 then -2
    else if cubeFalsifiedByPlayer X (φ.blockLens 0) (φ.blockLens 1) cl q then 3
    else if isFreeXY X q ∨ (6 + 5 * X ≤ q ∧ q < 6 + 6 * X) then 0 else -wM X
  else wValCLPos X q
/-- Raw integer valuation `v(p, q)` for Woeginger's `(6X + 6)`-player ASHG encoding a `QBF₂` instance `φ`. -/
def woegingerVal (X : ℕ) (φ : QBFkInst 2) (p q : ℕ) : ℤ := if p = q then 0
  else if p < 5 then wValG X p q else if p = 5 then wValZ X q else if 6 ≤ p ∧ p < 6 + 3 * X then
    if (p - 6) % 3 = 0 then wValXS X ((p - 6) / 3) q else wValXTF X ((p - 6) / 3) ((p - 6) % 3) q
  else if 6 + 3 * X ≤ p ∧ p < 6 + 5 * X then wValY X ((p - (6 + 3 * X)) / 2) ((p - (6 + 3 * X)) % 2) q
  else if 6 + 5 * X ≤ p ∧ p < 6 + 6 * X then wValCL X φ (p - (6 + 5 * X)) q else 0
private theorem woegingerVal_self (X : ℕ) (φ : QBFkInst 2) (p : ℕ) : woegingerVal X φ p p = 0 := by simp [woegingerVal]
private theorem woegingerVal_g {X p q : ℕ} {φ : QBFkInst 2} (hp : p < 5) (hne : p ≠ q) :
    woegingerVal X φ p q = wValG X p q := by unfold woegingerVal; simp [hne, hp]
private theorem woegingerVal_z {X q : ℕ} {φ : QBFkInst 2} (hne : 5 ≠ q) :
    woegingerVal X φ 5 q = wValZ X q := by unfold woegingerVal; simp [hne]
private theorem woegingerVal_xS {X i q : ℕ} {φ : QBFkInst 2} (hi : i < X) (hne : 6 + 3 * i ≠ q) :
    woegingerVal X φ (6 + 3 * i) q = wValXS X i q := by
  have h1 : ¬ (6 + 3 * i < 5) := (by omega); have h2 : ¬ (6 + 3 * i = 5) := by omega
  have h3 : 6 ≤ 6 + 3 * i ∧ 6 + 3 * i < 6 + 3 * X := (by omega); unfold woegingerVal; simp [hne, h1, h2, h3]
private theorem woegingerVal_xTF {X i r q : ℕ} {φ : QBFkInst 2} (hi : i < X)
    (hr : r = 1 ∨ r = 2) (hne : 6 + 3 * i + r ≠ q) : woegingerVal X φ (6 + 3 * i + r) q = wValXTF X i r q := by
  have h1 : ¬ (6 + 3 * i + r < 5) := (by omega); have h2 : ¬ (6 + 3 * i + r = 5) := by omega
  have h3 : 6 ≤ 6 + 3 * i + r ∧ 6 + 3 * i + r < 6 + 3 * X := by omega
  have h4 : (6 + 3 * i + r - 6) % 3 = r := (by omega); have h5 : (6 + 3 * i + r - 6) / 3 = i := by omega
  have h6 : r ≠ 0 := (by omega); unfold woegingerVal; simp [hne, h1, h2, h3, h4, h5, h6]
private theorem woegingerVal_y {X j r q : ℕ} {φ : QBFkInst 2} (hj : j < X)
    (hr : r = 0 ∨ r = 1) (hne : 6 + 3 * X + 2 * j + r ≠ q) :
    woegingerVal X φ (6 + 3 * X + 2 * j + r) q = wValY X j r q := by
  have h1 : ¬ (6 + 3 * X + 2 * j + r < 5) := (by omega); have h2 : ¬ (6 + 3 * X + 2 * j + r = 5) := by omega
  have h3 : ¬ (6 ≤ 6 + 3 * X + 2 * j + r ∧ 6 + 3 * X + 2 * j + r < 6 + 3 * X) := by omega
  have h4 : 6 + 3 * X ≤ 6 + 3 * X + 2 * j + r ∧ 6 + 3 * X + 2 * j + r < 6 + 5 * X := by omega
  have h5 : (6 + 3 * X + 2 * j + r - (6 + 3 * X)) / 2 = j := by omega
  have h6 : (6 + 3 * X + 2 * j + r - (6 + 3 * X)) % 2 = r := by omega
  unfold woegingerVal; simp [hne, h1, h2, h3, h4, h5, h6]
private theorem woegingerVal_cl {X c q : ℕ} {φ : QBFkInst 2} (hc : c < X) (hne : 6 + 5 * X + c ≠ q) :
    woegingerVal X φ (6 + 5 * X + c) q = wValCL X φ c q := by
  have h1 : ¬ (6 + 5 * X + c < 5) := (by omega); have h2 : ¬ (6 + 5 * X + c = 5) := by omega
  have h3 : ¬ (6 ≤ 6 + 5 * X + c ∧ 6 + 5 * X + c < 6 + 3 * X) := by omega
  have h5 : 6 + 5 * X ≤ 6 + 5 * X + c ∧ 6 + 5 * X + c < 6 + 6 * X := by omega
  have h6 : 6 + 5 * X + c - (6 + 5 * X) = c := (by omega); unfold woegingerVal; simp [hne, h1, h2, h3, h5, h6]
/-- **Woeginger (2013) `(6X + 6)`-Player ASHG (`woegingerASHG`):** encodes `QBF₂` `φ` with `X ≥ max(m₀, m₁, C, 1)`. -/
def woegingerASHG (X : ℕ) (φ : QBFkInst 2) : ASHG (6 * X + 6) where
  val p q := woegingerVal X φ p.1 q.1
  val_self p := woegingerVal_self X φ p.1
/-- `ASHGTable` representation of `woegingerASHG X φ` with bit-width `W = X + 8`. -/
def woegingerTable (X : ℕ) (φ : QBFkInst 2) : ASHGTable where
  numPlayers := 6 * X + 6
  weightWidth := X + 8
  entries := (List.range ((6 * X + 6) * (6 * X + 6))).map fun idx =>
    encodeSignedWeight (X + 8) (woegingerVal X φ (idx / (6 * X + 6)) (idx % (6 * X + 6)))
private theorem woegingerVal_abs_lt (X : ℕ) (φ : QBFkInst 2) (p q : ℕ) :
    woegingerVal X φ p q < (2 ^ (X + 8) : ℕ) ∧ -woegingerVal X φ p q < (2 ^ (X + 8) : ℕ) := by
  have hM : wM X < (2 ^ (X + 8) : ℕ) := by unfold wM; exact_mod_cast hundred_mul_succ_lt_two_pow X
  have hM0 : (100 : ℤ) ≤ wM X := (by unfold wM; omega); have hX : (X : ℤ) < wM X := by unfold wM; omega
  have h2X : 2 * (X : ℤ) + 4 < wM X := by unfold wM; omega
  have hG : ∀ a b, wValG X a b < (2 ^ (X + 8) : ℕ) ∧ -wValG X a b < (2 ^ (X + 8) : ℕ) := fun a b => by
    unfold wValG; split_ifs <;> omega
  have hZ : ∀ b, wValZ X b < (2 ^ (X + 8) : ℕ) ∧ -wValZ X b < (2 ^ (X + 8) : ℕ) := fun b => by
    unfold wValZ; split_ifs <;> omega
  have hXS : ∀ i b, wValXS X i b < (2 ^ (X + 8) : ℕ) ∧ -wValXS X i b < (2 ^ (X + 8) : ℕ) := fun i b => by
    unfold wValXS; split_ifs <;> omega
  have hXTF : ∀ i r b, wValXTF X i r b < (2 ^ (X + 8) : ℕ) ∧ -wValXTF X i r b < (2 ^ (X + 8) : ℕ) := fun i r b => by
    unfold wValXTF; split_ifs <;> omega
  have hY : ∀ j r b, wValY X j r b < (2 ^ (X + 8) : ℕ) ∧ -wValY X j r b < (2 ^ (X + 8) : ℕ) := fun j r b => by
    unfold wValY; split_ifs <;> omega
  have hCLP : ∀ b, wValCLPos X b < (2 ^ (X + 8) : ℕ) ∧ -wValCLPos X b < (2 ^ (X + 8) : ℕ) := fun b => by
    unfold wValCLPos; split_ifs <;> omega
  have hCL : ∀ c b, wValCL X φ c b < (2 ^ (X + 8) : ℕ) ∧ -wValCL X φ c b < (2 ^ (X + 8) : ℕ) := fun c b => by
    unfold wValCL; dsimp only; split_ifs <;> first | exact hCLP b | omega
  unfold woegingerVal; split_ifs
  { omega }; { exact hG p q }; { exact hZ q }; { exact hXS _ q }; { exact hXTF _ _ q }; { exact hY _ _ q }
  { exact hCL _ q }; { omega }
private theorem woegingerTable_wellEncoded (X : ℕ) (φ : QBFkInst 2) : (woegingerTable X φ).WellEncoded := by
  refine ⟨by simp [woegingerTable], fun e he => ?_⟩; simp only [woegingerTable, List.mem_map, List.mem_range] at he
  obtain ⟨idx, _, rfl⟩ := he; have hb := woegingerVal_abs_lt X φ (idx / (6 * X + 6)) (idx % (6 * X + 6))
  exact ⟨(encodeSignedWeight_spec hb.1 hb.2).1, (encodeSignedWeight_spec hb.1 hb.2).2.1⟩
private theorem woegingerTable_toASHG (X : ℕ) (φ : QBFkInst 2) :
    (woegingerTable X φ).toASHG = woegingerASHG X φ := ashg_eq fun p q => by
  change (if p = q then (0 : ℤ) else
    let e := (woegingerTable X φ).entries.getD (p.1 * (6 * X + 6) + q.1) ([], [])
    (bitsToNat e.1 : ℤ) - (bitsToNat e.2 : ℤ)) = woegingerVal X φ p.1 q.1
  by_cases hpq : p = q; · subst hpq; simp only [↓reduceIte, woegingerVal_self]
  · simp only [hpq, ↓reduceIte]; dsimp only [woegingerTable]; have hpLt : p.1 < 6 * X + 6 := p.2
    have hqLt : q.1 < 6 * X + 6 := q.2; have hN : 0 < 6 * X + 6 := by omega
    have hm : (p.1 + 1) * (6 * X + 6) ≤ (6 * X + 6) * (6 * X + 6) := Nat.mul_le_mul_right _ hpLt
    rw [Nat.add_mul, Nat.one_mul] at hm; have hidx : p.1 * (6 * X + 6) + q.1 < (6 * X + 6) * (6 * X + 6) := by omega
    have hdiv : (p.1 * (6 * X + 6) + q.1) / (6 * X + 6) = p.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hqLt, Nat.zero_add]
    have hmod : (p.1 * (6 * X + 6) + q.1) % (6 * X + 6) = q.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqLt]
    have hget : (((List.range ((6 * X + 6) * (6 * X + 6))).map fun idx =>
        encodeSignedWeight (X + 8) (woegingerVal X φ (idx / (6 * X + 6)) (idx % (6 * X + 6)))).getD
        (p.1 * (6 * X + 6) + q.1) ([], [])) = encodeSignedWeight (X + 8) (woegingerVal X φ p.1 q.1) := by
      simp [List.getD_eq_getElem?_getD, hidx, hdiv, hmod]
    rw [hget]; have hb := woegingerVal_abs_lt X φ p.1 q.1; exact (encodeSignedWeight_spec hb.1 hb.2).2.2
/-! ### Player Constructors and Structural Lemmas for `woegingerASHG` -/
private def wG (X : ℕ) (k : Fin 5) : Fin (6 * X + 6) := ⟨k.1, by omega⟩
private def wZ (X : ℕ) : Fin (6 * X + 6) := ⟨5, by omega⟩
private def wXS (X : ℕ) (i : Fin X) : Fin (6 * X + 6) := ⟨6 + 3 * i.1, by omega⟩
private def wXTF (X : ℕ) (i : Fin X) (b : Bool) : Fin (6 * X + 6) :=
  ⟨6 + 3 * i.1 + (if b then 1 else 2), by cases b <;> dsimp <;> omega⟩
private def wYTF (X : ℕ) (j : Fin X) (b : Bool) : Fin (6 * X + 6) :=
  ⟨6 + 3 * X + 2 * j.1 + (if b then 0 else 1), by cases b <;> dsimp <;> omega⟩
private def wCL (X : ℕ) (c : Fin X) : Fin (6 * X + 6) := ⟨6 + 5 * X + c.1, by omega⟩
private theorem evalQBFk_two_iff (φ : QBFkInst 2) : evalQBFk 2 φ = true ↔
      ∃ a : Word, a.length = φ.blockLens 0 ∧ ∀ b : Word, b.length = φ.blockLens 1 →
        evalDNF3 (a ++ b) φ.matrix = true := by
  rw [evalQBFk, evalQBFBlocksBool_eq_true_iff]; simp [evalQBFBlocksProp, qbfkMatrixEval]
private theorem c5_no_block_above_ref : ∀ S : Finset (Fin 5), S.Nonempty →
      ∃ k ∈ S, c5EmptyCoreASHG.util k S ≤ match k.1 with | 0 => 4 | 1 => 3 | 2 => 1 | 3 => 3 | _ => 1 := by
  decide
private theorem sum_le_of_mem_bad {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (U : ℤ) (hpos : (∑ q ∈ S, max (f q) 0) ≤ U) {b : α} (hb : b ∈ S) (hbad : f b ≤ -(U + 1)) : ∑ q ∈ S, f q < 0 := by
  have hsplit : ∑ q ∈ S, f q = f b + ∑ q ∈ S.erase b, f q := (Finset.add_sum_erase S f hb).symm
  have hrest : ∑ q ∈ S.erase b, f q ≤ ∑ q ∈ S.erase b, max (f q) 0 := Finset.sum_le_sum fun q _ => le_max_left _ _
  have hsub : ∑ q ∈ S.erase b, max (f q) 0 ≤ ∑ q ∈ S, max (f q) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => le_max_right _ _
  linarith
private theorem sum_pos_le_of_dom {α : Type*} [DecidableEq α] (S dom : Finset α) (f : α → ℤ)
    (h0 : ∀ q ∈ S, q ∉ dom → f q ≤ 0) : ∑ q ∈ S, max (f q) 0 ≤ ∑ q ∈ dom, max (f q) 0 :=
  calc ∑ q ∈ S, max (f q) 0 ≤ ∑ q ∈ S ∪ dom, max (f q) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => le_max_right _ _
    _ = ∑ q ∈ dom, max (f q) 0 := by
        symm; refine Finset.sum_subset Finset.subset_union_right fun q hqU hqn =>
          max_eq_right (h0 q ((Finset.mem_union.mp hqU).resolve_right hqn) hqn)
private theorem wVal_g_pos_sum (X : ℕ) (φ : QBFkInst 2) (k : Fin 5) (S : Finset (Fin (6 * X + 6))) :
    (∑ q ∈ S, max (woegingerVal X φ k.1 q.1) 0) ≤ 24 := by
  let dom : Finset (Fin (6 * X + 6)) := Finset.univ.filter fun q => q.1 ≤ 5
  have hsub := sum_pos_le_of_dom S dom (fun q => woegingerVal X φ k.1 q.1) fun q _ hq => by
    have h5 : ¬ q.1 ≤ 5 := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [woegingerVal_g k.2 (by omega)]; unfold wValG wM; split_ifs <;> omega
  have hcard : dom.card ≤ 6 := by
    have := Finset.card_le_card_of_injOn (s := dom) (t := Finset.range 6) Fin.val
      (fun q hq => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)) (fun _ _ _ _ h => Fin.ext h)
    simpa using this
  have hle : ∑ q ∈ dom, max (woegingerVal X φ k.1 q.1) 0 ≤ ∑ _q ∈ dom, (4 : ℤ) :=
    Finset.sum_le_sum fun q _ => max_le (by
      by_cases he : k.1 = q.1; · rw [he, woegingerVal_self]; omega
      · rw [woegingerVal_g k.2 he]; unfold wValG wM; split_ifs <;> omega) (by omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hle; omega
private theorem cubeFalsifiedByPlayer_of_not_isFreeXY {X m₀ m₁ q : ℕ} (hnot : ¬ isFreeXY X q) (cl : Clause3) :
    cubeFalsifiedByPlayer X m₀ m₁ cl q = false := by
  unfold isFreeXY at hnot; unfold cubeFalsifiedByPlayer litFalsifiedByPlayer; dsimp only; split_ifs <;> simp_all
private theorem wVal_z_pos_sum (X : ℕ) (φ : QBFkInst 2) (S : Finset (Fin (6 * X + 6))) :
    (∑ q ∈ S, max (woegingerVal X φ 5 q.1) 0) ≤ 4 * (X : ℤ) := by
  let clDom : Finset (Fin (6 * X + 6)) := Finset.univ.filter fun q => 6 + 5 * X ≤ q.1
  let dom : Finset (Fin (6 * X + 6)) := insert (wG X 0) clDom
  have hsub := sum_pos_le_of_dom S dom (fun q => woegingerVal X φ 5 q.1) fun q _ hq => by
    have hq0 : q.1 ≠ 0 := fun h => hq (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hqcl : ¬ (6 + 5 * X ≤ q.1) := fun h =>
      hq (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    by_cases h5 : 5 = q.1
    { rw [← h5, woegingerVal_self] }; { rw [woegingerVal_z h5]; unfold wValZ wM; split_ifs <;> omega }
  have h0n : wG X 0 ∉ clDom := (by simp [clDom, wG]); have hsumDom : ∑ q ∈ dom, max (woegingerVal X φ 5 q.1) 0 =
      max (woegingerVal X φ 5 0) 0 + ∑ q ∈ clDom, max (woegingerVal X φ 5 q.1) 0 :=
    Finset.sum_insert h0n
  have hclCard : clDom.card ≤ X := by
    have := Finset.card_le_card_of_injOn (s := clDom) (t := Finset.range X) (fun q => q.1 - (6 + 5 * X))
      (fun q hq => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; dsimp only; omega))
      (fun a ha b hb hab => by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        dsimp only at hab; exact Fin.ext (by omega))
    simpa using this
  have hclSum : ∑ q ∈ clDom, max (woegingerVal X φ 5 q.1) 0 ≤ ∑ _q ∈ clDom, (2 : ℤ) := Finset.sum_le_sum fun q hq => by
      have hq' := (Finset.mem_filter.mp hq).2; rw [woegingerVal_z (by omega)]; unfold wValZ
      simp [show q.1 ≠ 0 by omega, hq', show q.1 < 6 + 6 * X by omega]
  rw [Finset.sum_const, nsmul_eq_mul] at hclSum
  have hv0 : max (woegingerVal X φ 5 0) 0 ≤ 2 * (X : ℤ) := by rw [woegingerVal_z (by omega)]; unfold wValZ; simp
  omega
private theorem wVal_xS_pos_sum (X : ℕ) (φ : QBFkInst 2) (i : Fin X) (S : Finset (Fin (6 * X + 6))) :
    (∑ q ∈ S, max (woegingerVal X φ (wXS X i).1 q.1) 0) ≤ 4 := by
  let dom : Finset (Fin (6 * X + 6)) := {wXTF X i true, wXTF X i false}
  have hsub := sum_pos_le_of_dom S dom (fun q => woegingerVal X φ (wXS X i).1 q.1) fun q _ hq => by
    have h1 : q.1 ≠ 6 + 3 * i.1 + 1 := fun h => hq (by simp [dom, wXTF, Fin.ext_iff, h])
    have h2 : q.1 ≠ 6 + 3 * i.1 + 2 := fun h => hq (by simp [dom, wXTF, Fin.ext_iff, h])
    by_cases he : 6 + 3 * i.1 = q.1; · dsimp [wXS]; rw [he, woegingerVal_self]
    · dsimp [wXS]; rw [woegingerVal_xS i.2 he]; unfold wValXS wM; simp [h1, h2]; omega
  have hne : wXTF X i true ≠ wXTF X i false := (by simp [wXTF, Fin.ext_iff]); rw [Finset.sum_pair hne] at hsub
  have hv1 : woegingerVal X φ (wXS X i).1 (wXTF X i true).1 = 2 := by
    dsimp [wXS, wXTF]; rw [woegingerVal_xS i.2 (by omega)]; simp [wValXS]
  have hv2 : woegingerVal X φ (wXS X i).1 (wXTF X i false).1 = 2 := by
    dsimp [wXS, wXTF]; rw [woegingerVal_xS i.2 (by omega)]; simp [wValXS]
  rw [hv1, hv2] at hsub; omega
private theorem wVal_xTF_pos_sum (X : ℕ) (φ : QBFkInst 2) (i : Fin X) (b : Bool) (S : Finset (Fin (6 * X + 6))) :
    (∑ q ∈ S, max (woegingerVal X φ (wXTF X i b).1 q.1) 0) ≤ 3 * (X : ℤ) + 5 := by
  let dom : Finset (Fin (6 * X + 6)) := {wZ X, wXS X i}
  have hsub := sum_pos_le_of_dom S dom (fun q => woegingerVal X φ (wXTF X i b).1 q.1) fun q _ hq => by
    have hqz : q.1 ≠ 5 := fun h => hq (by simp [dom, wZ, Fin.ext_iff, h])
    have hqs : q.1 ≠ 6 + 3 * i.1 := fun h => hq (by simp [dom, wXS, Fin.ext_iff, h]); by_cases he : (wXTF X i b).1 = q.1
    · rw [he, woegingerVal_self]
    · dsimp [wXTF] at he ⊢; rw [woegingerVal_xTF i.2 (by cases b <;> simp) he]; unfold wValXTF wM; split_ifs <;> omega
  have hne : wZ X ≠ wXS X i := (by simp [wZ, wXS, Fin.ext_iff]; omega); rw [Finset.sum_pair hne] at hsub
  have hv1 : woegingerVal X φ (wXTF X i b).1 (wZ X).1 = (X : ℤ) + 1 := by
    dsimp [wXTF, wZ]; rw [woegingerVal_xTF i.2 (by cases b <;> simp) (by cases b <;> dsimp <;> omega)]
    unfold wValXTF; split_ifs <;> (cases b <;> dsimp at * <;> omega)
  have hv2 : woegingerVal X φ (wXTF X i b).1 (wXS X i).1 = 2 * (X : ℤ) + 4 := by
    dsimp [wXTF, wXS]; rw [woegingerVal_xTF i.2 (by cases b <;> simp) (by cases b <;> dsimp <;> omega)]
    unfold wValXTF; simp
  rw [hv1, hv2] at hsub; omega
private theorem wVal_y_pos_sum (X : ℕ) (φ : QBFkInst 2) (j : Fin X) (b : Bool) (S : Finset (Fin (6 * X + 6))) :
    (∑ q ∈ S, max (woegingerVal X φ (wYTF X j b).1 q.1) 0) ≤ (X : ℤ) + 1 := by
  let dom : Finset (Fin (6 * X + 6)) := {wZ X}
  have hsub := sum_pos_le_of_dom S dom (fun q => woegingerVal X φ (wYTF X j b).1 q.1) fun q _ hq => by
    have hqz : q.1 ≠ 5 := fun h => hq (by simp [dom, wZ, Fin.ext_iff, h]); by_cases he : (wYTF X j b).1 = q.1
    · rw [he, woegingerVal_self]
    · dsimp [wYTF] at he ⊢; rw [woegingerVal_y j.2 (by cases b <;> simp) he]; unfold wValY wM; split_ifs <;> omega
  rw [Finset.sum_singleton] at hsub; have hv1 : woegingerVal X φ (wYTF X j b).1 (wZ X).1 = (X : ℤ) + 1 := by
    dsimp [wYTF, wZ]; rw [woegingerVal_y j.2 (by cases b <;> simp) (by cases b <;> dsimp <;> omega)]
    unfold wValY; split_ifs <;> (cases b <;> dsimp at * <;> omega)
  rw [hv1] at hsub; omega
private def yesTag (X : ℕ) (a : Word) (p : Fin (6 * X + 6)) : ℕ := if p.1 = 0 ∨ p.1 = 5 then 0
  else if p.1 = 1 ∨ p.1 = 2 then 1 else if p.1 = 3 ∨ p.1 = 4 then 2 else if p.1 < 6 + 3 * X then
    if (p.1 - 6) % 3 = 0 ∨ (p.1 - 6) % 3 = (if a.getD ((p.1 - 6) / 3) false then 1 else 2) then
      3 + 2 * ((p.1 - 6) / 3) else 3 + 2 * ((p.1 - 6) / 3) + 1
  else 3 + 2 * X + p.1
private theorem yesTag_eq_zero {X : ℕ} {a : Word} {q : Fin (6 * X + 6)} : yesTag X a q = 0 ↔ q = wG X 0 ∨ q = wZ X := by
  unfold yesTag; constructor
  · intro h; (split_ifs at h with h1 h2 h3 h4 h5 <;> try omega); rcases h1 with hq | hq
    { exact Or.inl (Fin.ext hq) }; { exact Or.inr (Fin.ext hq) }
  · rintro (rfl | rfl) <;> simp [wG, wZ]
private theorem yesTag_eq_one {X : ℕ} {a : Word} {q : Fin (6 * X + 6)} :
    yesTag X a q = 1 ↔ q = wG X 1 ∨ q = wG X 2 := by
  unfold yesTag; constructor
  · intro h; (split_ifs at h with h1 h2 h3 h4 h5 <;> try omega); rcases h2 with hq | hq
    { exact Or.inl (Fin.ext hq) }; { exact Or.inr (Fin.ext hq) }
  · rintro (rfl | rfl) <;> simp [wG]
private theorem yesTag_eq_two {X : ℕ} {a : Word} {q : Fin (6 * X + 6)} :
    yesTag X a q = 2 ↔ q = wG X 3 ∨ q = wG X 4 := by
  unfold yesTag; constructor
  · intro h; (split_ifs at h with h1 h2 h3 h4 h5 <;> try omega); rcases h3 with hq | hq
    { exact Or.inl (Fin.ext hq) }; { exact Or.inr (Fin.ext hq) }
  · rintro (rfl | rfl) <;> simp [wG]
private theorem yesTag_xS_val {X : ℕ} {a : Word} (i : Fin X) : yesTag X a (wXS X i) = 3 + 2 * i.1 := by
  unfold yesTag wXS; dsimp only; split_ifs <;> omega
private theorem yesTag_xTF_val {X : ℕ} {a : Word} (i : Fin X) (b : Bool) :
    yesTag X a (wXTF X i b) = if b = a.getD i.1 false then 3 + 2 * i.1 else 3 + 2 * i.1 + 1 := by
  have h1 : ∀ r : ℕ, r = 1 ∨ r = 2 →
      ¬(6 + 3 * i.1 + r = 0 ∨ 6 + 3 * i.1 + r = 5) ∧ ¬(6 + 3 * i.1 + r = 1 ∨ 6 + 3 * i.1 + r = 2) ∧
      ¬(6 + 3 * i.1 + r = 3 ∨ 6 + 3 * i.1 + r = 4) ∧ 6 + 3 * i.1 + r < 6 + 3 * X ∧
      (6 + 3 * i.1 + r - 6) / 3 = i.1 ∧ (6 + 3 * i.1 + r - 6) % 3 = r := fun r hr => by omega
  cases b <;> cases h : a.getD i.1 false <;>
    (unfold yesTag wXTF; simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      h1 1 (Or.inl rfl), h1 2 (Or.inr rfl), h, or_true, show ¬(2 = 0 ∨ 2 = 1) by omega, show ¬(1 = 0 ∨ 1 = 2) by omega])
private theorem yesTag_eq_xPair {X : ℕ} {a : Word} (i : Fin X) {q : Fin (6 * X + 6)} :
    yesTag X a q = 3 + 2 * i.1 ↔ q = wXS X i ∨ q = wXTF X i (a.getD i.1 false) := by
  constructor
  · intro h; unfold yesTag at h; split_ifs at h with h1 h2 h3 h4 h5 <;> try omega
    · have hqi : (q.1 - 6) / 3 = i.1 := (by omega); rw [hqi] at h5; by_cases hm0 : (q.1 - 6) % 3 = 0
      · exact Or.inl (Fin.ext (by dsimp [wXS]; omega))
      · exact Or.inr (Fin.ext (by dsimp [wXTF]; simp only [h5, ↓reduceIte]; omega))
    · have hqi : (q.1 - 6) / 3 = i.1 := by omega
      rw [hqi] at h5; have h5f : a.getD i.1 false = false := Bool.eq_false_iff.mpr h5; by_cases hm0 : (q.1 - 6) % 3 = 0
      · exact Or.inl (Fin.ext (by dsimp [wXS]; omega))
      · exact Or.inr (Fin.ext (by dsimp [wXTF]; simp only [h5f, Bool.false_eq_true, ↓reduceIte]; omega))
  · rintro (rfl | rfl)
    { exact yesTag_xS_val i }; { simp [yesTag_xTF_val] }
private theorem yesTag_eq_xFree {X : ℕ} {a : Word} (i : Fin X) {q : Fin (6 * X + 6)} :
    yesTag X a q = 3 + 2 * i.1 + 1 ↔ q = wXTF X i (!(a.getD i.1 false)) := by
  constructor
  · intro h; unfold yesTag at h; split_ifs at h with h1 h2 h3 h4 h5 <;> try omega
    · have hqi : (q.1 - 6) / 3 = i.1 := (by omega); rw [hqi] at h5; refine Fin.ext ?_; dsimp [wXTF]
      simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    · have hqi : (q.1 - 6) / 3 = i.1 := by omega
      rw [hqi] at h5; have h5f : a.getD i.1 false = false := Bool.eq_false_iff.mpr h5; refine Fin.ext ?_; dsimp [wXTF]
      simp only [h5f, Bool.not_false, ↓reduceIte]; omega
  · rintro rfl; simp [yesTag_xTF_val]
private theorem yesTag_ge_3X_inj {X : ℕ} {a : Word} {p q : Fin (6 * X + 6)} (hp : 6 + 3 * X ≤ p.1) :
    yesTag X a p = yesTag X a q ↔ q = p := by
  have hpVal : yesTag X a p = 3 + 2 * X + p.1 := (by unfold yesTag; split_ifs <;> omega); rw [hpVal]; constructor
  { intro h; unfold yesTag at h; split_ifs at h <;> exact Fin.ext (by omega) }; { rintro rfl; exact hpVal.symm }
/-- Forward (`YES → Core-Stable`) direction of Woeginger (2013): `evalQBFk 2 φ = true` yields a core partition. -/
private theorem woegingerASHG_yes_core {X : ℕ} {φ : QBFkInst 2}
    (hX : 1 ≤ X) (hm0 : φ.blockLens 0 ≤ X) (hm1 : φ.blockLens 1 ≤ X) (hC : φ.matrix.length ≤ X)
    (heval : evalQBFk 2 φ = true) :
    ∃ P : CoalitionPartition (6 * X + 6), IsCoreStable (woegingerASHG X φ).toHedonicGame P := by
  obtain ⟨a, haLen, hForallB⟩ := (evalQBFk_two_iff φ).mp heval
  let P : CoalitionPartition (6 * X + 6) := partitionOfFn (yesTag X a); let G := woegingerASHG X φ
  have hmkP : ∀ (u v : Fin (6 * X + 6)) (t : ℕ), (∀ q, yesTag X a q = t ↔ q = u ∨ q = v) →
      P.part u = {u, v} ∧ P.part v = {u, v} := fun u v t ht => by
    have hu : P.part u = {u, v} := by
      ext q; simp only [P, mem_part_partitionOfFn, Finset.mem_insert, Finset.mem_singleton]
      rw [eq_comm, (ht u).mpr (Or.inl rfl), ht]
    exact ⟨hu, ((part_eq_iff_mem_part P v u).mpr (by rw [hu]; simp)).trans hu⟩
  obtain ⟨hpart_g0, hpart_z⟩ := hmkP (wG X 0) (wZ X) 0 fun _ => yesTag_eq_zero
  have hpart_g12 := hmkP (wG X 1) (wG X 2) 1 fun _ => yesTag_eq_one
  have hpart_g34 := hmkP (wG X 3) (wG X 4) 2 fun _ => yesTag_eq_two
  have hpart_x : ∀ i : Fin X, let b := a.getD i.1 false
      P.part (wXS X i) = {wXS X i, wXTF X i b} ∧ P.part (wXTF X i b) = {wXS X i, wXTF X i b} ∧
      P.part (wXTF X i (!b)) = {wXTF X i (!b)} := fun i => by
    obtain ⟨hS, hB⟩ := hmkP (wXS X i) (wXTF X i (a.getD i.1 false)) (3 + 2 * i.1) fun _ => yesTag_eq_xPair i
    have hF : P.part (wXTF X i (!(a.getD i.1 false))) = {wXTF X i (!(a.getD i.1 false))} := by
      ext q; simp only [P, mem_part_partitionOfFn, Finset.mem_singleton]
      rw [eq_comm, (yesTag_eq_xFree i).mpr rfl, yesTag_eq_xFree i]
    exact ⟨hS, hB, hF⟩
  have hpart_sing : ∀ p : Fin (6 * X + 6), 6 + 3 * X ≤ p.1 → P.part p = {p} := fun p hp => by
    ext q; simp only [P, mem_part_partitionOfFn, Finset.mem_singleton]; exact yesTag_ge_3X_inj hp
  have hu_g : ∀ k : Fin 5, G.util (wG X k) (P.part (wG X k)) =
      match k.1 with | 0 => 4 | 1 => 3 | 2 => 1 | 3 => 3 | _ => 1 := fun k => by
    have hpair : ∀ (a b : Fin (6 * X + 6)), a ≠ b → G.util a {a, b} = G.val a b := fun a b h => by
      rw [ASHG.util, Finset.sum_pair h, G.val_self, zero_add]
    have hpair' : ∀ (a b : Fin (6 * X + 6)), a ≠ b → G.util b {a, b} = G.val b a := fun a b h => by
      rw [ASHG.util, Finset.sum_pair h, G.val_self, add_zero]
    fin_cases k
    · change G.util (wG X 0) (P.part (wG X 0)) = 4; rw [hpart_g0, hpair _ _ (by simp [wG, wZ, Fin.ext_iff])]
      change woegingerVal X φ 0 5 = 4; rw [woegingerVal_g (by omega) (by omega)]; simp [wValG]
    · change G.util (wG X 1) (P.part (wG X 1)) = 3; rw [hpart_g12.1, hpair _ _ (by simp [wG, Fin.ext_iff])]
      change woegingerVal X φ 1 2 = 3; rw [woegingerVal_g (by omega) (by omega)]; simp [wValG]
    · change G.util (wG X 2) (P.part (wG X 2)) = 1; rw [hpart_g12.2, hpair' _ _ (by simp [wG, Fin.ext_iff])]
      change woegingerVal X φ 2 1 = 1; rw [woegingerVal_g (by omega) (by omega)]; simp [wValG]
    · change G.util (wG X 3) (P.part (wG X 3)) = 3; rw [hpart_g34.1, hpair _ _ (by simp [wG, Fin.ext_iff])]
      change woegingerVal X φ 3 4 = 3; rw [woegingerVal_g (by omega) (by omega)]; simp [wValG]
    · change G.util (wG X 4) (P.part (wG X 4)) = 1; rw [hpart_g34.2, hpair' _ _ (by simp [wG, Fin.ext_iff])]
      dsimp only [G, woegingerASHG, wG]
      rw [show (4 : Fin 5).1 = 4 from rfl, show (3 : Fin 5).1 = 3 from rfl, woegingerVal_g (by omega) (by omega)]
      simp [wValG]
  have hu_z : G.util (wZ X) (P.part (wZ X)) = 2 * (X : ℤ) - 1 := by
    rw [hpart_z, ASHG.util, Finset.sum_pair (by simp [wG, wZ, Fin.ext_iff]), G.val_self]
    dsimp [G, woegingerASHG, wG, wZ]; rw [woegingerVal_z (by omega)]; simp [wValZ]
  have hu_xS : ∀ i : Fin X, G.util (wXS X i) (P.part (wXS X i)) = 2 := fun i => by
    rw [(hpart_x i).1, ASHG.util, Finset.sum_pair
      (by cases a.getD i.1 false <;> simp [wXS, wXTF, Fin.ext_iff]), G.val_self]
    dsimp [G, woegingerASHG, wXS, wXTF]; rw [woegingerVal_xS i.2 (by cases a.getD i.1 false <;> dsimp <;> omega)]
    cases a.getD i.1 false <;> simp [wValXS]
  have hu_xPaired : ∀ i : Fin X,
      G.util (wXTF X i (a.getD i.1 false)) (P.part (wXTF X i (a.getD i.1 false))) = 2 * (X : ℤ) + 4 := fun i => by
    rw [(hpart_x i).2.1, ASHG.util, Finset.sum_pair
      (by cases a.getD i.1 false <;> simp [wXS, wXTF, Fin.ext_iff]), G.val_self]
    dsimp [G, woegingerASHG, wXS, wXTF]
    rw [woegingerVal_xTF i.2 (by cases a.getD i.1 false <;> simp) (by cases a.getD i.1 false <;> dsimp <;> omega)]
    simp [wValXTF]
  have hu_nonneg : ∀ p : Fin (6 * X + 6), 0 ≤ G.util p (P.part p) := fun p => by
    by_cases hp5 : p.1 < 5
    · have := hu_g ⟨p.1, hp5⟩; have hpEq : wG X ⟨p.1, hp5⟩ = p := Fin.ext rfl; rw [hpEq] at this; rw [this]
      rcases (by omega : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 4) with h | h | h | h | h <;> simp [h]
    · by_cases hpZ : p.1 = 5
      · rw [show p = wZ X from Fin.ext hpZ, hu_z]; omega
      · by_cases hpX : p.1 < 6 + 3 * X
        · let i : Fin X := ⟨(p.1 - 6) / 3, by omega⟩
          have hmod : (p.1 - 6) % 3 = 0 ∨ (p.1 - 6) % 3 = 1 ∨ (p.1 - 6) % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2; · rw [show p = wXS X i from Fin.ext (by dsimp [wXS, i]; omega), hu_xS i]; omega
          · have hpEq : p = wXTF X i true := Fin.ext (by dsimp [wXTF, i]; omega)
            rw [hpEq]; cases hai : a.getD i.1 false
            · have := (hpart_x i).2.2; simp only [hai, Bool.not_false] at this; rw [this, G.util_singleton]
            · have := hu_xPaired i; simp only [hai] at this; omega
          · have hpEq : p = wXTF X i false := Fin.ext (by dsimp [wXTF, i]; omega)
            rw [hpEq]; cases hai : a.getD i.1 false; · have := hu_xPaired i; simp only [hai] at this; omega
            · have := (hpart_x i).2.2; simp only [hai, Bool.not_true] at this; rw [this, G.util_singleton]
        · rw [hpart_sing p (by omega), G.util_singleton]
  refine ⟨P, fun S ⟨⟨p0, hp0⟩, hSall⟩ => ?_⟩; have hSpos : ∀ p ∈ S, G.util p (P.part p) < G.util p S := fun p hp =>
    (G.strictPref_iff p S (P.part p)).mp (hSall p hp)
  have hSnn : ∀ p ∈ S, 0 < G.util p S := fun p hp => lt_of_le_of_lt (hu_nonneg p) (hSpos p hp)
  have hnoG : ∀ k : Fin 5, wG X k ∉ S := fun k hkS => by
    have hnoGe6 : ∀ q ∈ S, q.1 < 6 := fun q hqS => by
      by_contra hge6; have hbad : G.val (wG X k) q ≤ -(24 + 1) := by
        dsimp [G, woegingerASHG, wG]; rw [woegingerVal_g k.2 (by omega)]; unfold wValG wM; split_ifs <;> omega
      exact not_lt.mpr (le_of_lt (hSnn _ hkS))
        (sum_le_of_mem_bad S (fun r => G.val (wG X k) r) 24 (wVal_g_pos_sum X φ k S) hqS hbad)
    by_cases hzS : wZ X ∈ S
    · have hno14 : ∀ k' : Fin 5, k'.1 ≠ 0 → wG X k' ∉ S := fun k' hk0 hk'S => by
        have hbad : G.val (wG X k') (wZ X) ≤ -(24 + 1) := by
          dsimp [G, woegingerASHG, wG, wZ]; rw [woegingerVal_g k'.2 (by omega)]; unfold wValG wM; split_ifs <;> omega
        exact not_lt.mpr (le_of_lt (hSnn _ hk'S))
          (sum_le_of_mem_bad S (fun r => G.val (wG X k') r) 24 (wVal_g_pos_sum X φ k' S) hzS hbad)
      have hSeq : S = {wG X 0, wZ X} := by
        ext q; constructor
        · intro hqS; have hq6 := hnoGe6 q hqS; by_cases hq5 : q.1 = 5
          · simp [wZ, Fin.ext_iff, hq5]
          · by_cases hq0 : q.1 = 0
            { simp [wG, Fin.ext_iff, hq0] }; { exact absurd (by simpa [wG] using hqS) (hno14 ⟨q.1, by omega⟩ hq0) }
        · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl
          · have hk0 : k = 0 := (by by_contra hne; exact hno14 k (fun h => hne (Fin.ext h)) hkS); rwa [← hk0]
          · exact hzS
      have hgt := hSpos (wG X 0) (by rw [hSeq]; simp); rw [hSeq, hpart_g0] at hgt; exact lt_irrefl _ hgt
    · let S5 : Finset (Fin 5) := Finset.univ.filter fun j => wG X j ∈ S
      obtain ⟨j, hj5, hjle⟩ := c5_no_block_above_ref S5 ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkS⟩⟩
      have hjS : wG X j ∈ S := (Finset.mem_filter.mp hj5).2
      have hutilEq : G.util (wG X j) S = c5EmptyCoreASHG.util j S5 := by
        unfold ASHG.util; refine Finset.sum_bij (fun q hq => ⟨q.1, by
            have := hnoGe6 q hq; have : q.1 ≠ 5 := fun h => hzS ((show q = wZ X from Fin.ext h) ▸ hq); omega⟩)
          (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [wG] using hq⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := 5)) h))
          (fun m hm => ⟨wG X m, (Finset.mem_filter.mp hm).2, Fin.ext rfl⟩)
          (fun q hq => by
            have h6 := hnoGe6 q hq; have h5 : q.1 ≠ 5 := fun h => hzS ((show q = wZ X from Fin.ext h) ▸ hq)
            by_cases he : j.1 = q.1
            · dsimp [G, woegingerASHG, c5EmptyCoreASHG, wG]
              rw [he, woegingerVal_self]; simp [show j = ⟨q.1, by omega⟩ from Fin.ext he]
            · dsimp [G, woegingerASHG, c5EmptyCoreASHG, wG]; rw [woegingerVal_g j.2 he]; unfold wValG
              simp [show q.1 < 5 by omega, show j ≠ ⟨q.1, by omega⟩ from fun h => he (congrArg Fin.val h)])
      have hgt := hSpos (wG X j) hjS; rw [hutilEq, hu_g j] at hgt; omega
  have hnoXS : ∀ i : Fin X, wXS X i ∉ S := fun i hiS => by
    have hsub : ∀ q ∈ S, q = wXS X i ∨ q = wXTF X i true ∨ q = wXTF X i false := fun q hqS => by
      by_contra hnot; have h1 : q.1 ≠ 6 + 3 * i.1 := fun h => hnot (Or.inl (Fin.ext h))
      have h2 : q.1 ≠ 6 + 3 * i.1 + 1 := fun h => hnot (Or.inr (Or.inl (Fin.ext h)))
      have h3 : q.1 ≠ 6 + 3 * i.1 + 2 := fun h => hnot (Or.inr (Or.inr (Fin.ext h)))
      have hbad : G.val (wXS X i) q ≤ -(4 + 1) := by
        dsimp [G, woegingerASHG, wXS]; rw [woegingerVal_xS i.2 h1.symm]; unfold wValXS wM; simp [h2, h3]; omega
      exact not_lt.mpr (le_of_lt (hSnn _ hiS))
        (sum_le_of_mem_bad S (fun r => G.val (wXS X i) r) 4 (wVal_xS_pos_sum X φ i S) hqS hbad)
    have hgt := hSpos (wXS X i) hiS; rw [hu_xS i] at hgt; have hle2 : ∀ q ∈ S, G.val (wXS X i) q ≤ 2 := fun q _ => by
      by_cases he : (wXS X i).1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]; omega
      · dsimp [G, woegingerASHG, wXS] at he ⊢; rw [woegingerVal_xS i.2 he]; unfold wValXS wM; split_ifs <;> omega
    have hboth : wXTF X i true ∈ S ∧ wXTF X i false ∈ S := by
      have hneed : ∀ b : Bool, wXTF X i b ∈ S := fun b => by
        by_contra hnb; have h1 : G.util (wXS X i) S = ∑ q ∈ S.erase (wXS X i), G.val (wXS X i) q := by
          rw [ASHG.util, ← Finset.add_sum_erase _ _ hiS, G.val_self, zero_add]
        have hsub1 : S.erase (wXS X i) ⊆ {wXTF X i (!b)} := fun q hq => by
          rcases hsub q (Finset.mem_of_mem_erase hq) with rfl | rfl | rfl
          · exact absurd rfl (Finset.ne_of_mem_erase hq)
          · cases b; simp; exact absurd (Finset.mem_of_mem_erase hq) hnb
          · cases b; exact absurd (Finset.mem_of_mem_erase hq) hnb; simp
        have hsum : G.util (wXS X i) S ≤ 2 := by
          rw [h1]; calc ∑ q ∈ S.erase (wXS X i), G.val (wXS X i) q ≤ ∑ _q ∈ S.erase (wXS X i), (2 : ℤ) :=
                Finset.sum_le_sum fun q hq => hle2 q (Finset.mem_of_mem_erase hq)
            _ ≤ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; have := Finset.card_le_card hsub1; simp at this; omega
        omega
      exact ⟨hneed true, hneed false⟩
    have hbadT : G.val (wXTF X i true) (wXTF X i false) ≤ -(3 * (X : ℤ) + 5 + 1) := by
      dsimp [G, woegingerASHG, wXTF]; rw [woegingerVal_xTF i.2 (Or.inl rfl) (by omega)]
      unfold wValXTF wM; split_ifs <;> omega
    exact not_lt.mpr (le_of_lt (hSnn _ hboth.1))
      (sum_le_of_mem_bad S (fun r => G.val (wXTF X i true) r) (3 * (X : ℤ) + 5)
        (wVal_xTF_pos_sum X φ i true S) hboth.2 hbadT)
  have hzS : wZ X ∈ S := by
    by_contra hnz; have hnoXY : ∀ p ∈ S, ¬ isFreeXY X p.1 := fun p hpS hxy => by
      have hle0 : G.util p S ≤ 0 := Finset.sum_nonpos fun q hqS => by
        have hqz : q.1 ≠ 5 := fun h => hnz ((show q = wZ X from Fin.ext h) ▸ hqS)
        have hqxs : ∀ i : Fin X, q.1 ≠ 6 + 3 * i.1 := fun i h => hnoXS i ((show q = wXS X i from Fin.ext h) ▸ hqS)
        by_cases he : p.1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
        · rcases hxy with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
          · let i : Fin X := ⟨(p.1 - 6) / 3, by omega⟩; let r := (p.1 - 6) % 3
            have hpE : p.1 = 6 + 3 * i.1 + r := by dsimp [i, r]; omega
            dsimp [G, woegingerASHG]; rw [hpE, woegingerVal_xTF i.2 (by omega) (by omega)]
            have hqi := hqxs i; unfold wValXTF wM; split_ifs <;> omega
          · let j : Fin X := ⟨(p.1 - (6 + 3 * X)) / 2, by omega⟩; let r := (p.1 - (6 + 3 * X)) % 2
            have hpE : p.1 = 6 + 3 * X + 2 * j.1 + r := by dsimp [j, r]; omega
            dsimp [G, woegingerASHG]; rw [hpE, woegingerVal_y j.2 (by omega) (by omega)]
            unfold wValY wM; split_ifs <;> omega
      exact not_lt.mpr hle0 (hSnn p hpS)
    have hp0CL : 6 + 5 * X ≤ p0.1 := by
      by_contra hlt; by_cases h5 : p0.1 < 5
      · exact hnoG ⟨p0.1, h5⟩ ((show p0 = wG X ⟨p0.1, h5⟩ from Fin.ext rfl) ▸ hp0)
      · by_cases hZ : p0.1 = 5
        · exact hnz ((show p0 = wZ X from Fin.ext hZ) ▸ hp0)
        · by_cases hX3 : p0.1 < 6 + 3 * X
          · by_cases hm : (p0.1 - 6) % 3 = 0
            · exact hnoXS ⟨(p0.1 - 6) / 3, by omega⟩
                ((show p0 = wXS X ⟨(p0.1 - 6) / 3, by omega⟩ from Fin.ext (by dsimp [wXS]; omega)) ▸ hp0)
            · exact hnoXY p0 hp0 (Or.inl ⟨by omega, hX3, hm⟩)
          · exact hnoXY p0 hp0 (Or.inr ⟨by omega, by omega⟩)
    have hle0 : G.util p0 S ≤ 0 := Finset.sum_nonpos fun q hqS => by
      have hqz : q.1 ≠ 5 := fun h => hnz ((show q = wZ X from Fin.ext h) ▸ hqS)
      have hqfals : ∀ c, cubeFalsifiedByPlayer X (φ.blockLens 0) (φ.blockLens 1) c q.1 = false :=
        cubeFalsifiedByPlayer_of_not_isFreeXY (hnoXY q hqS)
      by_cases he : p0.1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
      · have hpE : p0.1 = 6 + 5 * X + (p0.1 - (6 + 5 * X)) := by omega
        dsimp [G, woegingerASHG]; rw [hpE, woegingerVal_cl (by omega) (by omega)]
        unfold wValCL wValCLPos wM; dsimp only
        split_ifs with hc1 hoor1 _ hcf1 _ <;> first | omega | (rw [hqfals] at hcf1; cases hcf1)
    exact not_lt.mpr hle0 (hSnn p0 hp0)
  have hallCL : ∀ c : Fin X, wCL X c ∈ S := fun c => by
    by_contra hnc; let clIn : Finset (Fin (6 * X + 6)) := S.filter fun q => 6 + 5 * X ≤ q.1
    have hle : G.util (wZ X) S ≤ 2 * (clIn.card : ℤ) := by
      calc G.util (wZ X) S ≤ ∑ q ∈ S, max (G.val (wZ X) q) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
        _ ≤ ∑ q ∈ clIn, max (G.val (wZ X) q) 0 := sum_pos_le_of_dom S clIn _ fun q hqS hqn => by
            have hq0 : q.1 ≠ 0 := fun h => hnoG 0 ((show q = wG X 0 from Fin.ext h) ▸ hqS)
            have hqcl : ¬ (6 + 5 * X ≤ q.1) := fun h => hqn (Finset.mem_filter.mpr ⟨hqS, h⟩); by_cases he : 5 = q.1
            · dsimp [G, woegingerASHG, wZ]; rw [he, woegingerVal_self]
            · dsimp [G, woegingerASHG, wZ]; rw [woegingerVal_z he]; unfold wValZ wM; split_ifs <;> omega
        _ ≤ ∑ _q ∈ clIn, (2 : ℤ) := Finset.sum_le_sum fun q hq => by
            have hq' := (Finset.mem_filter.mp hq).2
            dsimp [G, woegingerASHG, wZ]; rw [woegingerVal_z (by omega)]; unfold wValZ
            simp [show q.1 ≠ 0 by omega, hq', show q.1 < 6 + 6 * X by omega]
        _ = 2 * (clIn.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hclLt : clIn.card < X := by
      let f : Fin (6 * X + 6) → Fin X := fun q => ⟨q.1 - (6 + 5 * X), by omega⟩
      have hcardEq : (clIn.image f).card = clIn.card := Finset.card_image_of_injOn fun a ha b hb hab => by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val hab; dsimp [f] at hv; exact Fin.ext (by omega)
      have hcNot : c ∉ clIn.image f := fun hmem => by
        obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hmem
        have hq' := (Finset.mem_filter.mp hq).2; have hv := congrArg Fin.val hEq; dsimp [f] at hv
        exact hnc ((show q = wCL X c from Fin.ext (by dsimp [wCL]; omega)) ▸ (Finset.mem_filter.mp hq).1)
      have hss : clIn.image f ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq => hcNot (hEq ▸ Finset.mem_univ c)⟩
      have hlt := Finset.card_lt_card hss; rw [hcardEq, Finset.card_univ, Fintype.card_fin] at hlt; exact hlt
    have hgt := hSpos (wZ X) hzS; rw [hu_z] at hgt; omega
  have hnoPairedX : ∀ i : Fin X, wXTF X i (a.getD i.1 false) ∉ S := fun i hS' => by
    set b := a.getD i.1 false; have huP : G.util (wXTF X i b) (P.part (wXTF X i b)) = 2 * (X : ℤ) + 4 := hu_xPaired i
    have huS : G.util (wXTF X i b) S ≤ (X : ℤ) + 1 := by
      calc G.util (wXTF X i b) S ≤ ∑ q ∈ S, max (G.val (wXTF X i b) q) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
        _ ≤ ∑ q ∈ ({wZ X} : Finset _), max (G.val (wXTF X i b) q) 0 := sum_pos_le_of_dom S {wZ X} _ fun q hqS hqn => by
              have hqz : q.1 ≠ 5 := fun h => hqn (Finset.mem_singleton.mpr (Fin.ext h))
              have hqxs : q.1 ≠ 6 + 3 * i.1 := fun h => hnoXS i ((show q = wXS X i from Fin.ext h) ▸ hqS)
              by_cases he : (wXTF X i b).1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
              · dsimp [G, woegingerASHG, wXTF] at he ⊢
                rw [woegingerVal_xTF i.2 (by cases b <;> simp) he]; unfold wValXTF wM; split_ifs <;> omega
        _ ≤ (X : ℤ) + 1 := by
            rw [Finset.sum_singleton]; dsimp [G, woegingerASHG, wXTF, wZ]
            rw [woegingerVal_xTF i.2 (by cases b <;> simp) (by cases b <;> dsimp <;> omega)]
            unfold wValXTF; split_ifs <;> (cases b <;> dsimp at * <;> omega)
    have hgt := hSpos (wXTF X i b) hS'; omega
  have hnoBothY : ∀ j : Fin X, ¬ (wYTF X j true ∈ S ∧ wYTF X j false ∈ S) := fun j ⟨hT, hF⟩ => by
    have hbad : G.val (wYTF X j true) (wYTF X j false) ≤ -((X : ℤ) + 1 + 1) := by
      dsimp [G, woegingerASHG, wYTF]
      rw [show 6 + 3 * X + 2 * j.1 = 6 + 3 * X + 2 * j.1 + 0 by omega, woegingerVal_y j.2 (Or.inl rfl) (by omega)]
      unfold wValY wM; split_ifs <;> omega
    exact not_lt.mpr (le_of_lt (hSnn _ hT))
      (sum_le_of_mem_bad S (fun r => G.val (wYTF X j true) r) ((X : ℤ) + 1) (wVal_y_pos_sum X φ j true S) hF hbad)
  let b : Word := (List.range (φ.blockLens 1)).map fun j =>
    if hj : j < X then decide (wYTF X ⟨j, hj⟩ true ∈ S) else false
  have hbLen : b.length = φ.blockLens 1 := by simp [b]
  have hsat := hForallB b hbLen; simp only [evalDNF3, List.any_eq_true] at hsat
  obtain ⟨cl, hclMem, hclSat⟩ := hsat; obtain ⟨c, hcLt, hcEq⟩ := List.getElem_of_mem hclMem
  have hcFin : c < X := (by omega); let pc : Fin (6 * X + 6) := wCL X ⟨c, hcFin⟩
  have hpcS : pc ∈ S := hallCL ⟨c, hcFin⟩; simp only [evalCube3, Bool.and_eq_true] at hclSat
  have hlitGood : ∀ l : Literal, evalLit (a ++ b) l = true →
      ¬ (l.pos = true ∧ φ.blockLens 0 + φ.blockLens 1 ≤ l.varIdx) ∧
      ∀ q ∈ S, litFalsifiedByPlayer X (φ.blockLens 0) (φ.blockLens 1) l q.1 = false := by
    intro l hl; unfold evalLit at hl; simp only [beq_iff_eq] at hl; constructor
    · rintro ⟨hpos, hge⟩; have hget : (a ++ b).getD l.varIdx false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_append, haLen, hbLen]; omega)]; rfl
      rw [hget, hpos] at hl; exact Bool.noConfusion hl
    · intro q hqS; unfold litFalsifiedByPlayer; dsimp only; split_ifs with hx hr1 hr2 hy hyr
      · simp only [decide_eq_false_iff_not]; rintro ⟨hi0, hpos, hvar⟩
        have hget : (a ++ b).getD ((q.1 - 6) / 3) false = a.getD ((q.1 - 6) / 3) false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : (q.1 - 6) / 3 < a.length)]
        rw [hvar, hget, hpos] at hl; have hnp := hnoPairedX ⟨(q.1 - 6) / 3, by omega⟩; rw [hl] at hnp
        exact hnp ((show q = wXTF X ⟨(q.1 - 6) / 3, by omega⟩ true from Fin.ext (by dsimp [wXTF]; omega)) ▸ hqS)
      · simp only [decide_eq_false_iff_not]; rintro ⟨hi0, hpos, hvar⟩
        have hget : (a ++ b).getD ((q.1 - 6) / 3) false = a.getD ((q.1 - 6) / 3) false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : (q.1 - 6) / 3 < a.length)]
        rw [hvar, hget, hpos] at hl; have hnp := hnoPairedX ⟨(q.1 - 6) / 3, by omega⟩; rw [hl] at hnp
        exact hnp ((show q = wXTF X ⟨(q.1 - 6) / 3, by omega⟩ false from Fin.ext (by dsimp [wXTF]; omega)) ▸ hqS)
      · rfl
      · simp only [decide_eq_false_iff_not]; rintro ⟨hj1, hpos, hvar⟩; let j := (q.1 - (6 + 3 * X)) / 2
        have hget : (a ++ b).getD (φ.blockLens 0 + j) false = decide (wYTF X ⟨j, by omega⟩ true ∈ S) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [haLen]; omega), haLen,
            Nat.add_sub_cancel_left]
          simp [b, show j < φ.blockLens 1 from hj1, show j < X by omega]
        rw [hvar, hget, hpos] at hl; have hyt : wYTF X ⟨j, by omega⟩ true ∈ S :=
          (show q = wYTF X ⟨j, by omega⟩ true from Fin.ext (by dsimp [wYTF, j]; omega)) ▸ hqS
        simp [hyt] at hl
      · simp only [decide_eq_false_iff_not]; rintro ⟨hj1, hpos, hvar⟩; let j := (q.1 - (6 + 3 * X)) / 2
        have hget : (a ++ b).getD (φ.blockLens 0 + j) false = decide (wYTF X ⟨j, by omega⟩ true ∈ S) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [haLen]; omega), haLen,
            Nat.add_sub_cancel_left]
          simp [b, show j < φ.blockLens 1 from hj1, show j < X by omega]
        rw [hvar, hget, hpos] at hl; exact hnoBothY ⟨j, by omega⟩ ⟨of_decide_eq_true hl,
          (show q = wYTF X ⟨j, by omega⟩ false from Fin.ext (by dsimp [wYTF, j]; omega)) ▸ hqS⟩
      · rfl
  have hl1 := hlitGood cl.l₁ hclSat.1.1; have hl2 := hlitGood cl.l₂ hclSat.1.2; have hl3 := hlitGood cl.l₃ hclSat.2
  have hnoOor : cubeHasOutOfRangePos (φ.blockLens 0) (φ.blockLens 1) cl = false := by
    have haux : ∀ {l : Literal}, ¬ (l.pos = true ∧ φ.blockLens 0 + φ.blockLens 1 ≤ l.varIdx) →
        l.pos = false ∨ ¬ (φ.blockLens 0 + φ.blockLens 1 ≤ l.varIdx) := fun {l} h =>
      if hp : l.pos = true then Or.inr (fun hg => h ⟨hp, hg⟩) else Or.inl (Bool.eq_false_iff.mpr hp)
    unfold cubeHasOutOfRangePos; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨haux hl1.1, haux hl2.1⟩, haux hl3.1⟩
  have hclNeg : G.util pc S ≤ 0 := Finset.sum_nonpos fun q hqS => by
    have hcf : cubeFalsifiedByPlayer X (φ.blockLens 0) (φ.blockLens 1) cl q.1 = false := by
      simp [cubeFalsifiedByPlayer, hl1.2 q hqS, hl2.2 q hqS, hl3.2 q hqS]
    by_cases he : pc.1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
    · dsimp [G, woegingerASHG, pc, wCL] at he ⊢; rw [woegingerVal_cl hcFin he]
      unfold wValCL wM; simp only [hcLt, ↓reduceDIte, hcEq, hnoOor, Bool.false_eq_true, ↓reduceIte, hcf]
      split_ifs <;> omega
  exact not_lt.mpr hclNeg (hSnn pc hpcS)
private theorem litFalsifiedByPlayer_xTF {X m₀ m₁ : ℕ} {l : Literal} {i : Fin X} {b : Bool}
    (hi0 : i.1 < m₀) (hvar : l.varIdx = i.1) (hpos : l.pos = b) :
    litFalsifiedByPlayer X m₀ m₁ l (wXTF X i b).1 = true := by
  cases b
  · rw [show (wXTF X i false).1 = 6 + 3 * i.1 + 2 from rfl]; unfold litFalsifiedByPlayer
    split_ifs <;> simp_all <;> omega
  · rw [show (wXTF X i true).1 = 6 + 3 * i.1 + 1 from rfl]; unfold litFalsifiedByPlayer
    split_ifs <;> simp_all <;> omega
private theorem litFalsifiedByPlayer_yTF {X m₀ m₁ : ℕ} {l : Literal} {j : Fin X} {b : Bool}
    (hj1 : j.1 < m₁) (hvar : l.varIdx = m₀ + j.1) (hpos : l.pos = !b) :
    litFalsifiedByPlayer X m₀ m₁ l (wYTF X j b).1 = true := by
  cases b
  · rw [show (wYTF X j false).1 = 6 + 3 * X + 2 * j.1 + 1 from rfl]; unfold litFalsifiedByPlayer
    split_ifs <;> simp_all <;> omega
  · rw [show (wYTF X j true).1 = 6 + 3 * X + 2 * j.1 from rfl]; unfold litFalsifiedByPlayer
    split_ifs <;> simp_all; omega
private theorem wVal_xTF_z (X : ℕ) (φ : QBFkInst 2) (i : Fin X) (b : Bool) :
    woegingerVal X φ (wXTF X i b).1 5 = (X : ℤ) + 1 := by
  cases b <;> (dsimp [wXTF]; rw [woegingerVal_xTF i.2 (by simp) (by omega)]; unfold wValXTF; split_ifs <;> omega)
private theorem wVal_xTF_cl (X : ℕ) (φ : QBFkInst 2) (i : Fin X) (b : Bool) {q : ℕ}
    (hq1 : 6 + 5 * X ≤ q) (hq2 : q < 6 + 6 * X) : woegingerVal X φ (wXTF X i b).1 q = -1 := by
  cases b <;> (dsimp [wXTF]; rw [woegingerVal_xTF i.2 (by simp) (by omega)]; unfold wValXTF; split_ifs <;> omega)
private theorem wVal_xTF_free (X : ℕ) (φ : QBFkInst 2) (i : Fin X) (b : Bool) {q : ℕ}
    (hxy : isFreeXY X q) (hntw : q ≠ 6 + 3 * i.1 + (if b then 2 else 1)) : woegingerVal X φ (wXTF X i b).1 q = 0 := by
  by_cases he : (wXTF X i b).1 = q; · rw [he, woegingerVal_self]
  · have hneS : q ≠ 6 + 3 * i.1 := by unfold isFreeXY at hxy; rcases hxy with ⟨_, _, hm⟩ | ⟨_, _⟩ <;> omega
    have hne5 : q ≠ 5 := by unfold isFreeXY at hxy; rcases hxy with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    have hneCL : ¬ (6 + 5 * X ≤ q ∧ q < 6 + 6 * X) := by
      unfold isFreeXY at hxy; rcases hxy with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    cases b
    · dsimp [wXTF] at he hntw ⊢; rw [woegingerVal_xTF i.2 (Or.inr rfl) he]; unfold wValXTF
      simp [hneS, hntw, hne5, hneCL, hxy]
    · dsimp [wXTF] at he hntw ⊢; rw [woegingerVal_xTF i.2 (Or.inl rfl) he]; unfold wValXTF
      simp [hneS, hntw, hne5, hneCL, hxy]
private theorem wVal_yTF_z (X : ℕ) (φ : QBFkInst 2) (j : Fin X) (b : Bool) :
    woegingerVal X φ (wYTF X j b).1 5 = (X : ℤ) + 1 := by
  cases b; · dsimp [wYTF]; rw [woegingerVal_y j.2 (Or.inr rfl) (by omega)]; unfold wValY; split_ifs <;> omega
  · dsimp [wYTF]; rw [show 6 + 3 * X + 2 * j.1 = 6 + 3 * X + 2 * j.1 + 0 by omega,
      woegingerVal_y j.2 (Or.inl rfl) (by omega)]; unfold wValY; split_ifs <;> omega
private theorem wVal_yTF_cl (X : ℕ) (φ : QBFkInst 2) (j : Fin X) (b : Bool) {q : ℕ}
    (hq1 : 6 + 5 * X ≤ q) (hq2 : q < 6 + 6 * X) : woegingerVal X φ (wYTF X j b).1 q = -1 := by
  cases b; · dsimp [wYTF]; rw [woegingerVal_y j.2 (Or.inr rfl) (by omega)]; unfold wValY; split_ifs <;> omega
  · dsimp [wYTF]; rw [show 6 + 3 * X + 2 * j.1 = 6 + 3 * X + 2 * j.1 + 0 by omega,
      woegingerVal_y j.2 (Or.inl rfl) (by omega)]; unfold wValY; split_ifs <;> omega
private theorem wVal_yTF_free (X : ℕ) (φ : QBFkInst 2) (j : Fin X) (b : Bool) {q : ℕ}
    (hxy : isFreeXY X q) (hntw : q ≠ 6 + 3 * X + 2 * j.1 + (if b then 1 else 0)) :
    woegingerVal X φ (wYTF X j b).1 q = 0 := by
  by_cases he : (wYTF X j b).1 = q; · rw [he, woegingerVal_self]
  · have hne5 : q ≠ 5 := by unfold isFreeXY at hxy; rcases hxy with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    have hneCL : ¬ (6 + 5 * X ≤ q ∧ q < 6 + 6 * X) := by
      unfold isFreeXY at hxy; rcases hxy with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    cases b
    · dsimp [wYTF] at he hntw ⊢; rw [woegingerVal_y j.2 (Or.inr rfl) he]; unfold wValY; simp [hntw, hne5, hneCL, hxy]
    · dsimp [wYTF] at he hntw ⊢
      rw [show 6 + 3 * X + 2 * j.1 = 6 + 3 * X + 2 * j.1 + 0 by omega, woegingerVal_y j.2 (Or.inl rfl) (by omega)]
      unfold wValY; simp [hntw, hne5, hneCL, hxy]
private theorem woegingerASHG_core_structure {X : ℕ} {φ : QBFkInst 2} (hX : 1 ≤ X) {P : CoalitionPartition (6 * X + 6)}
    (hCore : IsCoreStable (woegingerASHG X φ).toHedonicGame P) :
    (woegingerASHG X φ).util (wZ X) (P.part (wZ X)) = 2 * (X : ℤ) - 1 ∧
    (∀ i : Fin X, (woegingerASHG X φ).util (wXTF X i (!(decide (wXTF X i true ∈ P.part (wXS X i)))))
      (P.part (wXTF X i (!(decide (wXTF X i true ∈ P.part (wXS X i)))))) ≤ 0) ∧
    (∀ (j : Fin X) (b : Bool), (woegingerASHG X φ).util (wYTF X j b) (P.part (wYTF X j b)) ≤ 0) ∧
    (∀ c : Fin X, (woegingerASHG X φ).util (wCL X c) (P.part (wCL X c)) ≤ 0) := by
  let G := woegingerASHG X φ; have hIR : ∀ p : Fin (6 * X + 6), 0 ≤ G.util p (P.part p) := fun p => by
    have h := isCoreStable_imp_isIR hCore p; rwa [G.weakPref_iff, G.util_singleton] at h
  have hzInG0 : wZ X ∈ P.part (wG X 0) := by
    by_contra hnz; have hGclosed : ∀ k : Fin 5, ∀ q ∈ P.part (wG X k), q.1 < 5 := fun k q hq => by
      by_contra hge5; have hnot05 : ¬ (k.1 = 0 ∧ q.1 = 5) := fun ⟨hk0, hq5⟩ => hnz (by
        have h1 : wG X k = wG X 0 := Fin.ext hk0; have h2 : q = wZ X := Fin.ext hq5
        rw [← h2, ← h1]; exact hq)
      have hbad : G.val (wG X k) q ≤ -(24 + 1) := by
        dsimp [G, woegingerASHG, wG]; rw [woegingerVal_g k.2 (by omega)]; unfold wValG wM; split_ifs; omega
      exact not_lt.mpr (hIR (wG X k))
        (sum_le_of_mem_bad (P.part (wG X k)) (fun r => G.val (wG X k) r) 24 (wVal_g_pos_sum X φ k _) hq hbad)
    let P5 : CoalitionPartition 5 := partitionOfFn fun k : Fin 5 => P.part (wG X k)
    have hP5mem : ∀ k j : Fin 5, j ∈ P5.part k ↔ wG X j ∈ P.part (wG X k) := fun k j => by
      simp only [P5, mem_part_partitionOfFn]; rw [eq_comm]; exact part_eq_iff_mem_part P (wG X j) (wG X k)
    have hP5core : IsCoreStable c5EmptyCoreASHG.toHedonicGame P5 := fun S5 ⟨⟨k0, hk0⟩, hS5⟩ => by
      refine hCore (S5.image (wG X)) ⟨⟨wG X k0, Finset.mem_image_of_mem _ hk0⟩, fun p hp => ?_⟩
      obtain ⟨k, hkS5, rfl⟩ := Finset.mem_image.mp hp
      have hstr := (c5EmptyCoreASHG.strictPref_iff k S5 (P5.part k)).mp (hS5 k hkS5); rw [G.strictPref_iff]
      have hEqS : G.util (wG X k) (S5.image (wG X)) = c5EmptyCoreASHG.util k S5 := by
        unfold ASHG.util
        rw [Finset.sum_image (g := wG X) fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := 6 * X + 6)) h)]
        refine Finset.sum_congr rfl fun j _ => ?_; by_cases he : k = j
        · subst he; simp [G, woegingerASHG, c5EmptyCoreASHG, woegingerVal_self]
        · dsimp [G, woegingerASHG, c5EmptyCoreASHG, wG]
          rw [woegingerVal_g k.2 (fun h => he (Fin.ext h))]; unfold wValG; simp [j.2, he]
      have hEqP : G.util (wG X k) (P.part (wG X k)) = c5EmptyCoreASHG.util k (P5.part k) := by
        unfold ASHG.util; refine Finset.sum_bij (fun q hq => ⟨q.1, hGclosed k q hq⟩)
          (fun q hq => (hP5mem k _).mpr (by simpa [wG] using hq))
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := 5)) h))
          (fun j hj => ⟨wG X j, (hP5mem k j).mp hj, Fin.ext rfl⟩)
          (fun q hq => by
            have hq5 := hGclosed k q hq; by_cases he : k.1 = q.1
            · dsimp [G, woegingerASHG, c5EmptyCoreASHG, wG]
              rw [he, woegingerVal_self]; simp [show k = ⟨q.1, hq5⟩ from Fin.ext he]
            · dsimp [G, woegingerASHG, c5EmptyCoreASHG, wG]; rw [woegingerVal_g k.2 he]; unfold wValG
              simp [hq5, show k ≠ ⟨q.1, hq5⟩ from fun h => he (congrArg Fin.val h)])
      rw [hEqS, hEqP]; exact hstr
    exact c5_asymmetric_ashg_empty_core ⟨P5, hP5core⟩
  have hpartZ : P.part (wZ X) = {wG X 0, wZ X} := by
    have hEq0 : P.part (wZ X) = P.part (wG X 0) := (part_eq_iff_mem_part P (wZ X) (wG X 0)).mpr hzInG0
    ext q; constructor
    · intro hq; by_cases hq0 : q = wG X 0; · simp [hq0]
      · by_cases hq5 : q = wZ X; · simp [hq5]
        · exfalso; by_cases hqlt5 : q.1 < 5
          · have hbad : G.val (wZ X) q ≤ -(4 * (X : ℤ) + 1) := by
              have hne0 : q.1 ≠ 0 := fun h => hq0 (Fin.ext h)
              dsimp [G, woegingerASHG, wZ]; rw [woegingerVal_z (by omega)]; unfold wValZ wM isFreeXY
              split_ifs <;> omega
            exact not_lt.mpr (hIR (wZ X))
              (sum_le_of_mem_bad (P.part (wZ X)) (fun r => G.val (wZ X) r) (4 * (X : ℤ)) (wVal_z_pos_sum X φ _) hq hbad)
          · have hbad : G.val (wG X 0) q ≤ -(24 + 1) := by
              have hne5 : q.1 ≠ 5 := fun h => hq5 (Fin.ext h)
              dsimp [G, woegingerASHG, wG]; rw [woegingerVal_g (by omega) (by omega)]; unfold wValG wM
              split_ifs <;> omega
            exact not_lt.mpr (hIR (wG X 0))
              (sum_le_of_mem_bad (P.part (wG X 0)) (fun r => G.val (wG X 0) r) 24
                (wVal_g_pos_sum X φ 0 _) (hEq0 ▸ hq) hbad)
    · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl
      { rw [hEq0]; exact mem_part_self P _ }; { exact mem_part_self P _ }
  have huzP : G.util (wZ X) (P.part (wZ X)) = 2 * (X : ℤ) - 1 := by
    rw [hpartZ, ASHG.util, Finset.sum_pair (by simp [wG, wZ, Fin.ext_iff]), G.val_self]
    dsimp [G, woegingerASHG, wG, wZ]; rw [woegingerVal_z (by omega)]; simp [wValZ]
  have hnoZ : ∀ p : Fin (6 * X + 6), 6 ≤ p.1 → wZ X ∉ P.part p := fun p hp hz => by
    have hpz : p ∈ P.part (wZ X) := ((part_eq_iff_mem_part P p (wZ X)).mp
      ((part_eq_iff_mem_part P (wZ X) p).mpr hz).symm)
    rw [hpartZ, Finset.mem_insert, Finset.mem_singleton] at hpz
    rcases hpz with rfl | rfl <;> (dsimp [wG, wZ] at hp; omega)
  have hxPair : ∀ i : Fin X,
      P.part (wXS X i) = {wXS X i, wXTF X i true} ∨ P.part (wXS X i) = {wXS X i, wXTF X i false} := fun i => by
    have hsub : ∀ q ∈ P.part (wXS X i), q = wXS X i ∨ q = wXTF X i true ∨ q = wXTF X i false := fun q hq => by
      by_contra hnot; have h1 : q.1 ≠ 6 + 3 * i.1 := fun h => hnot (Or.inl (Fin.ext h))
      have h2 : q.1 ≠ 6 + 3 * i.1 + 1 := fun h => hnot (Or.inr (Or.inl (Fin.ext h)))
      have h3 : q.1 ≠ 6 + 3 * i.1 + 2 := fun h => hnot (Or.inr (Or.inr (Fin.ext h)))
      have hbad : G.val (wXS X i) q ≤ -(4 + 1) := by
        dsimp [G, woegingerASHG, wXS]; rw [woegingerVal_xS i.2 h1.symm]; unfold wValXS wM; simp [h2, h3]; omega
      exact not_lt.mpr (hIR (wXS X i))
        (sum_le_of_mem_bad (P.part (wXS X i)) (fun r => G.val (wXS X i) r) 4 (wVal_xS_pos_sum X φ i _) hq hbad)
    have hnotBoth : ¬ (wXTF X i true ∈ P.part (wXS X i) ∧ wXTF X i false ∈ P.part (wXS X i)) := fun ⟨hT, hF⟩ => by
      have hEqT : P.part (wXTF X i true) = P.part (wXS X i) := (part_eq_iff_mem_part P _ _).mpr hT
      have hbad : G.val (wXTF X i true) (wXTF X i false) ≤ -(3 * (X : ℤ) + 5 + 1) := by
        dsimp [G, woegingerASHG, wXTF]; rw [woegingerVal_xTF i.2 (Or.inl rfl) (by omega)]
        unfold wValXTF wM; split_ifs <;> omega
      exact not_lt.mpr (hIR (wXTF X i true))
        (sum_le_of_mem_bad (P.part (wXTF X i true)) (fun r => G.val (wXTF X i true) r) (3 * (X : ℤ) + 5)
          (wVal_xTF_pos_sum X φ i true _) (hEqT ▸ hF) hbad)
    by_cases hT : wXTF X i true ∈ P.part (wXS X i)
    · left; ext q; constructor
      · intro hq; rcases hsub q hq with rfl | rfl | rfl <;> [simp; simp; exact absurd ⟨hT, hq⟩ hnotBoth]
      · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> [exact mem_part_self P _; exact hT]
    · by_cases hF : wXTF X i false ∈ P.part (wXS X i)
      · right; ext q; constructor
        · intro hq; rcases hsub q hq with rfl | rfl | rfl <;> [simp; exact absurd ⟨hq, hF⟩ hnotBoth; simp]
        · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> [exact mem_part_self P _; exact hF]
      · exfalso; have hSing : P.part (wXS X i) = {wXS X i} := by
          ext q; constructor
          · intro hq; rcases hsub q hq with rfl | rfl | rfl <;> [simp; exact absurd hq hT; exact absurd hq hF]
          · intro hq; rw [Finset.mem_singleton.mp hq]; exact mem_part_self P _
        have hnoS : wXS X i ∉ P.part (wXTF X i true) := fun hm =>
          hT (by have :=
            ((part_eq_iff_mem_part P (wXS X i) (wXTF X i true)).mpr hm).symm; rw [← this]; exact mem_part_self P _)
        have huT : G.util (wXTF X i true) (P.part (wXTF X i true)) ≤ 0 := Finset.sum_nonpos fun q hq => by
          have hqz : q.1 ≠ 5 := fun h => hnoZ (wXTF X i true)
            (by dsimp [wXTF]; omega) ((show q = wZ X from Fin.ext h) ▸ hq)
          have hqs : q.1 ≠ 6 + 3 * i.1 := fun h => hnoS ((show q = wXS X i from Fin.ext h) ▸ hq)
          by_cases he : (wXTF X i true).1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
          · dsimp [G, woegingerASHG, wXTF] at he ⊢; rw [woegingerVal_xTF i.2 (Or.inl rfl) he]
            unfold wValXTF wM; split_ifs <;> omega
        refine hCore {wXS X i, wXTF X i true} ⟨⟨wXS X i, by simp⟩, fun p hp => ?_⟩
        have hne : wXS X i ≠ wXTF X i true := by simp [wXS, wXTF, Fin.ext_iff]
        rw [G.strictPref_iff]; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl
        · rw [hSing, G.util_singleton, ASHG.util, Finset.sum_pair hne, G.val_self]
          dsimp [G, woegingerASHG, wXS, wXTF]; rw [woegingerVal_xS i.2 (by omega)]; simp [wValXS]
        · have hRHS : G.util (wXTF X i true) {wXS X i, wXTF X i true} = 2 * (X : ℤ) + 4 := by
            rw [ASHG.util, Finset.sum_pair hne, G.val_self, add_zero]
            dsimp [G, woegingerASHG, wXS, wXTF]; rw [woegingerVal_xTF i.2 (Or.inl rfl) (by omega)]; simp [wValXTF]
          rw [hRHS]; omega
  let xFree : Fin X → Fin (6 * X + 6) := fun i => wXTF X i (!(decide (wXTF X i true ∈ P.part (wXS X i))))
  have hFreeNoXS : ∀ i : Fin X, wXS X i ∉ P.part (xFree i) := fun i hm => by
    have hEq : P.part (wXS X i) = P.part (xFree i) := (part_eq_iff_mem_part P _ _).mpr hm
    have hmem : xFree i ∈ P.part (wXS X i) := hEq ▸ mem_part_self P _
    dsimp [xFree] at hmem; rcases hxPair i with hT | hF; · rw [hT] at hmem; simp [wXS, wXTF, Fin.ext_iff] at hmem
    · rw [hF] at hmem; simp [wXS, wXTF, Fin.ext_iff] at hmem
  have huFreeX : ∀ i : Fin X, G.util (xFree i) (P.part (xFree i)) ≤ 0 := fun i => Finset.sum_nonpos fun q hq => by
      set b := !(decide (wXTF X i true ∈ P.part (wXS X i)))
      have hqz : q.1 ≠ 5 := fun h => hnoZ (wXTF X i b)
        (by cases b <;> dsimp [wXTF] <;> omega) ((show q = wZ X from Fin.ext h) ▸ hq)
      have hqs : q.1 ≠ 6 + 3 * i.1 := fun h => hFreeNoXS i ((show q = wXS X i from Fin.ext h) ▸ hq)
      change woegingerVal X φ (wXTF X i b).1 q.1 ≤ 0; by_cases he : (wXTF X i b).1 = q.1; · rw [he, woegingerVal_self]
      · dsimp only [wXTF] at he ⊢
        rw [woegingerVal_xTF i.2 (by cases b <;> simp) he]; unfold wValXTF wM; split_ifs <;> omega
  have huY : ∀ (j : Fin X) (b : Bool), G.util (wYTF X j b) (P.part (wYTF X j b)) ≤ 0 := fun j b =>
    Finset.sum_nonpos fun q hq => by
      have hqz : q.1 ≠ 5 := fun h => hnoZ (wYTF X j b)
        (by cases b <;> dsimp [wYTF] <;> omega) ((show q = wZ X from Fin.ext h) ▸ hq)
      by_cases he : (wYTF X j b).1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
      · dsimp [G, woegingerASHG, wYTF] at he ⊢
        rw [woegingerVal_y j.2 (by cases b <;> simp) he]; unfold wValY wM; split_ifs <;> omega
  have huCL : ∀ c : Fin X, G.util (wCL X c) (P.part (wCL X c)) ≤ 0 := fun c => Finset.sum_nonpos fun q hq => by
      have hqz : q.1 ≠ 5 := fun h => hnoZ (wCL X c) (by dsimp [wCL]; omega) ((show q = wZ X from Fin.ext h) ▸ hq)
      have hqNoXY : ¬ isFreeXY X q.1 := fun hxy => by
        have hEq : P.part q = P.part (wCL X c) := (part_eq_iff_mem_part P q (wCL X c)).mpr hq
        have hclInQ : wCL X c ∈ P.part q := hEq ▸ mem_part_self P _
        have hnoZq : wZ X ∉ P.part q := hnoZ q (by rcases hxy with ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega)
        have hnoXSq : ∀ i : Fin X, wXS X i ∉ P.part q := fun i hiq => by
          have hclInS : wCL X c ∈ P.part (wXS X i) := ((part_eq_iff_mem_part P _ _).mpr hiq) ▸ hclInQ
          rcases hxPair i with hT | hF; · rw [hT] at hclInS; simp [wXS, wXTF, wCL, Fin.ext_iff] at hclInS; omega
          · rw [hF] at hclInS; simp [wXS, wXTF, wCL, Fin.ext_iff] at hclInS; omega
        have hsum : G.util q (P.part q) ≤ -1 := by
          rw [ASHG.util, ← Finset.add_sum_erase _ _ hclInQ]; have hneg1 : G.val q (wCL X c) = -1 := by
            rcases hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
            · have hqE : q.1 = 6 + 3 * ((q.1 - 6) / 3) + (q.1 - 6) % 3 := by omega
              dsimp [G, woegingerASHG, wCL]; rw [hqE, woegingerVal_xTF (by omega) (by omega) (by omega)]
              unfold wValXTF; split_ifs <;> omega
            · have hqE : q.1 = 6 + 3 * X + 2 * ((q.1 - (6 + 3 * X)) / 2) + (q.1 - (6 + 3 * X)) % 2 := by omega
              dsimp [G, woegingerASHG, wCL]; rw [hqE, woegingerVal_y (by omega) (by omega) (by omega)]
              unfold wValY; split_ifs <;> omega
          have hrest : ∑ r ∈ (P.part q).erase (wCL X c), G.val q r ≤ 0 := Finset.sum_nonpos fun r hr => by
            have hrP := Finset.mem_of_mem_erase hr
            have hrz : r.1 ≠ 5 := fun h => hnoZq ((show r = wZ X from Fin.ext h) ▸ hrP)
            have hrxs : ∀ i : Fin X, r.1 ≠ 6 + 3 * i.1 := fun i h => hnoXSq i ((show r = wXS X i from Fin.ext h) ▸ hrP)
            by_cases he : q.1 = r.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
            · rcases hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
              · have hqE : q.1 = 6 + 3 * ((q.1 - 6) / 3) + (q.1 - 6) % 3 := by omega
                dsimp [G, woegingerASHG]; rw [hqE, woegingerVal_xTF (by omega) (by omega) (by omega)]
                have := hrxs ⟨(q.1 - 6) / 3, by omega⟩; dsimp only at this; unfold wValXTF wM; split_ifs <;> omega
              · have hqE : q.1 = 6 + 3 * X + 2 * ((q.1 - (6 + 3 * X)) / 2) + (q.1 - (6 + 3 * X)) % 2 := by omega
                dsimp [G, woegingerASHG]; rw [hqE, woegingerVal_y (by omega) (by omega) (by omega)]
                unfold wValY wM; split_ifs <;> omega
          linarith
        exact not_lt.mpr (hIR q) (by omega)
      have hqfals : ∀ cl, cubeFalsifiedByPlayer X (φ.blockLens 0) (φ.blockLens 1) cl q.1 = false :=
        cubeFalsifiedByPlayer_of_not_isFreeXY hqNoXY
      by_cases he : (wCL X c).1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
      · dsimp [G, woegingerASHG, wCL] at he ⊢; rw [woegingerVal_cl c.2 he]; unfold wValCL wValCLPos wM; dsimp only
        split_ifs with hc1 hoor1 _ hcf1 _ <;> first | omega | (rw [hqfals] at hcf1; cases hcf1)
  exact ⟨huzP, huFreeX, huY, huCL⟩
/-- Backward (`Core-Stable → YES`) direction of Woeginger (2013): a core partition implies `evalQBFk 2 φ = true`. -/
private theorem woegingerASHG_core_imp_yes {X : ℕ} {φ : QBFkInst 2}
    (hX : 1 ≤ X) (hm0 : φ.blockLens 0 ≤ X) (hm1 : φ.blockLens 1 ≤ X) (_hC : φ.matrix.length ≤ X)
    (hEx : ∃ P : CoalitionPartition (6 * X + 6), IsCoreStable (woegingerASHG X φ).toHedonicGame P) :
    evalQBFk 2 φ = true := by
  obtain ⟨P, hCore⟩ := hEx; let G := woegingerASHG X φ
  obtain ⟨huzP, huFreeX, huY, huCL⟩ := woegingerASHG_core_structure hX hCore
  change G.util (wZ X) (P.part (wZ X)) = 2 * (X : ℤ) - 1 at huzP
  change ∀ i : Fin X, G.util (wXTF X i (!(decide (wXTF X i true ∈ P.part (wXS X i)))))
    (P.part (wXTF X i (!(decide (wXTF X i true ∈ P.part (wXS X i)))))) ≤ 0 at huFreeX
  change ∀ (j : Fin X) (b : Bool), G.util (wYTF X j b) (P.part (wYTF X j b)) ≤ 0 at huY
  change ∀ c : Fin X, G.util (wCL X c) (P.part (wCL X c)) ≤ 0 at huCL
  let a : Word := (List.range (φ.blockLens 0)).map fun i =>
    if hi : i < X then decide (wXTF X ⟨i, hi⟩ true ∈ P.part (wXS X ⟨i, hi⟩)) else false
  have haLen : a.length = φ.blockLens 0 := by simp [a]
  let xFree : Fin X → Fin (6 * X + 6) := fun i => wXTF X i (!(decide (wXTF X i true ∈ P.part (wXS X i))))
  rw [evalQBFk_two_iff]; refine ⟨a, haLen, fun b hbLen => ?_⟩
  by_contra hnf; have hfalse : evalDNF3 (a ++ b) φ.matrix = false := Bool.eq_false_iff.mpr hnf
  let clSet : Finset (Fin (6 * X + 6)) := Finset.univ.image (wCL X)
  let xSet : Finset (Fin (6 * X + 6)) := (Finset.univ.filter fun i : Fin X => i.1 < φ.blockLens 0).image xFree
  let ySet : Finset (Fin (6 * X + 6)) :=
    (Finset.univ.filter fun j : Fin X => j.1 < φ.blockLens 1).image (fun j => wYTF X j (b.getD j.1 false))
  let S : Finset (Fin (6 * X + 6)) := insert (wZ X) (clSet ∪ xSet ∪ ySet)
  have hclDisj : ∀ p ∈ clSet, 6 + 5 * X ≤ p.1 := fun p hp => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp; dsimp [wCL]; omega
  have hxMem : ∀ p ∈ xSet, isFreeXY X p.1 ∧ p.1 < 6 + 3 * X := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; set bi := !(decide (wXTF X i true ∈ P.part (wXS X i)))
    change isFreeXY X (wXTF X i bi).1 ∧ (wXTF X i bi).1 < 6 + 3 * X
    cases bi <;> (dsimp only [wXTF]; unfold isFreeXY; simp; omega)
  have hyMem : ∀ p ∈ ySet, isFreeXY X p.1 ∧ 6 + 3 * X ≤ p.1 ∧ p.1 < 6 + 5 * X := fun p hp => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; dsimp [wYTF]; unfold isFreeXY
    cases b.getD j.1 false <;> simp <;> omega
  have hclCard : clSet.card = X := by
    rw [Finset.card_image_of_injective _ fun u v h => Fin.ext (by simpa [wCL] using congrArg Fin.val h)]; simp
  have hclSub : clSet ⊆ S.erase (wZ X) := fun q hq => Finset.mem_erase.mpr ⟨fun h => by
    have := hclDisj q hq; rw [h] at this; dsimp [wZ] at this; omega,
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hq))⟩
  refine hCore S ⟨⟨wZ X, Finset.mem_insert_self _ _⟩, fun p hpS => ?_⟩
  rw [G.strictPref_iff]; simp only [S, Finset.mem_insert, Finset.mem_union] at hpS
  rcases hpS with rfl | ((hpCL | hpX) | hpY)
  · have hsum : G.util (wZ X) S = 2 * (X : ℤ) := by
      have h1 : G.util (wZ X) S = ∑ q ∈ clSet, G.val (wZ X) q := by
        symm; refine Finset.sum_subset
          (fun q hq => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
          fun q hqS hqnc => ?_
        simp only [S, Finset.mem_insert, Finset.mem_union] at hqS; rcases hqS with rfl | ((hc | hx) | hy)
        · exact G.val_self _
        · exact absurd hc hqnc
        · have ⟨hxy, hlt⟩ := hxMem q hx; dsimp [G, woegingerASHG, wZ]
          rw [woegingerVal_z (by unfold isFreeXY at hxy; omega)]; unfold wValZ
          simp [show q.1 ≠ 0 by unfold isFreeXY at hxy; omega, show ¬(6 + 5 * X ≤ q.1 ∧ q.1 < 6 + 6 * X) by omega, hxy]
        · have ⟨hxy, hlo, hhi⟩ := hyMem q hy; dsimp [G, woegingerASHG, wZ]; rw [woegingerVal_z (by omega)]; unfold wValZ
          simp [show q.1 ≠ 0 by omega, show ¬(6 + 5 * X ≤ q.1 ∧ q.1 < 6 + 6 * X) by omega, hxy]
      rw [h1]; have h2 : ∑ q ∈ clSet, G.val (wZ X) q = ∑ _q ∈ clSet, (2 : ℤ) := Finset.sum_congr rfl fun q hq => by
        have hq' := hclDisj q hq; dsimp [G, woegingerASHG, wZ]; rw [woegingerVal_z (by omega)]; unfold wValZ
        simp [show q.1 ≠ 0 by omega, hq', show q.1 < 6 + 6 * X by omega]
      rw [h2, Finset.sum_const, hclCard, nsmul_eq_mul]; ring
    rw [hsum, huzP]; omega
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hpCL; have hleP := huCL c; suffices hge1 : 1 ≤ G.util (wCL X c) S by omega
    have hPosUtil : ∀ (h1 : ∀ q ∈ S, q ≠ wZ X → G.val (wCL X c) q = 0),
        G.val (wCL X c) (wZ X) = 1 → G.util (wCL X c) S = 1 := fun h1 hZ1 => by
      rw [ASHG.util, Finset.sum_eq_single (wZ X) h1 (fun h => absurd (Finset.mem_insert_self _ _) h), hZ1]
    have hPosZero : ∀ q ∈ S, q ≠ wZ X → wValCLPos X q.1 = 0 := fun q hqS hqne => by
      simp only [S, Finset.mem_insert, Finset.mem_union] at hqS; rcases hqS with rfl | ((h1 | h2) | h3)
      · exact absurd rfl hqne
      · have := hclDisj q h1; unfold wValCLPos; simp [show q.1 ≠ 5 by omega, this, show q.1 < 6 + 6 * X by omega]
      · have := (hxMem q h2).1; unfold wValCLPos; simp [show q.1 ≠ 5 by unfold isFreeXY at this; omega, this]
      · have := (hyMem q h3).1; unfold wValCLPos; simp [show q.1 ≠ 5 by unfold isFreeXY at this; omega, this]
    by_cases hcC : c.1 < φ.matrix.length
    · by_cases hoor : cubeHasOutOfRangePos (φ.blockLens 0) (φ.blockLens 1) (φ.matrix[c.1]'hcC) = true
      · rw [hPosUtil (fun q hqS hqne => by
          by_cases he : (wCL X c).1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
          · dsimp [G, woegingerASHG, wCL] at he ⊢; rw [woegingerVal_cl c.2 he]
            unfold wValCL; simp only [hcC, ↓reduceDIte, hoor, ↓reduceIte]; exact hPosZero q hqS hqne)
          (by dsimp [G, woegingerASHG, wCL, wZ]; rw [woegingerVal_cl c.2 (by omega)]
              unfold wValCL wValCLPos; simp only [hcC, ↓reduceDIte, hoor, ↓reduceIte])]
      · have hoorF : cubeHasOutOfRangePos (φ.blockLens 0) (φ.blockLens 1) (φ.matrix[c.1]'hcC) = false :=
          Bool.eq_false_iff.mpr hoor
        have hcubeF : evalCube3 (a ++ b) (φ.matrix[c.1]'hcC) = false := by
          simp only [evalDNF3, List.any_eq_false] at hfalse
          exact Bool.eq_false_iff.mpr (hfalse _ (List.getElem_mem hcC))
        have hlitWit : ∀ l : Literal, evalLit (a ++ b) l = false →
            ¬ (l.pos = true ∧ φ.blockLens 0 + φ.blockLens 1 ≤ l.varIdx) →
            ∃ q ∈ S, litFalsifiedByPlayer X (φ.blockLens 0) (φ.blockLens 1) l q.1 = true := by
          intro l hlF hnotOor; unfold evalLit at hlF; simp only [beq_eq_false_iff_ne] at hlF
          by_cases hlt0 : l.varIdx < φ.blockLens 0
          · let i : Fin X := ⟨l.varIdx, by omega⟩
            refine ⟨xFree i, Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩, rfl⟩))), ?_⟩
            have hget : (a ++ b).getD l.varIdx false = decide (wXTF X i true ∈ P.part (wXS X i)) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [haLen]; exact hlt0)]
              simp [a, hlt0, show l.varIdx < X by omega, i]
            dsimp only [xFree]; have hposEq : l.pos = !(decide (wXTF X i true ∈ P.part (wXS X i))) := by
              rw [hget] at hlF; cases h1 : l.pos <;> cases h2 : decide (wXTF X i true ∈ P.part (wXS X i)) <;> simp_all
            exact litFalsifiedByPlayer_xTF hlt0 rfl hposEq
          · by_cases hlt1 : l.varIdx < φ.blockLens 0 + φ.blockLens 1
            · let j : Fin X := ⟨l.varIdx - φ.blockLens 0, by omega⟩
              refine ⟨wYTF X j (b.getD j.1 false), Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j]; omega⟩, rfl⟩)), ?_⟩
              have hget : (a ++ b).getD l.varIdx false = b.getD j.1 false := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [haLen]; omega), haLen]; rfl
              have hposEq : l.pos = !(b.getD j.1 false) := by
                rw [hget] at hlF; cases h1 : l.pos <;> cases h2 : b.getD j.1 false <;> simp_all
              exact litFalsifiedByPlayer_yTF (by dsimp [j]; omega) (by dsimp [j]; omega) hposEq
            · exfalso; have hget : (a ++ b).getD l.varIdx false = false := by
                have hlen : (a ++ b).length ≤ l.varIdx := by rw [List.length_append, haLen, hbLen]; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]; rfl
              have hposT : l.pos = true := by rw [hget] at hlF; cases hp : l.pos <;> simp_all
              exact hnotOor ⟨hposT, by omega⟩
        have hexWit : ∃ q ∈ S,
            cubeFalsifiedByPlayer X (φ.blockLens 0) (φ.blockLens 1) (φ.matrix[c.1]'hcC) q.1 = true := by
          unfold evalCube3 at hcubeF; simp only [Bool.and_eq_false_iff] at hcubeF; unfold cubeHasOutOfRangePos at hoor
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hoor
          rcases hcubeF with (h1 | h2) | h3
          · obtain ⟨q, hqS, hq⟩ := hlitWit (φ.matrix[c.1]'hcC).l₁ h1 fun ⟨a1, a2⟩ => hoor.1.1 a1 a2
            exact ⟨q, hqS, by simp [cubeFalsifiedByPlayer, hq]⟩
          · obtain ⟨q, hqS, hq⟩ := hlitWit (φ.matrix[c.1]'hcC).l₂ h2 fun ⟨a1, a2⟩ => hoor.1.2 a1 a2
            exact ⟨q, hqS, by simp [cubeFalsifiedByPlayer, hq]⟩
          · obtain ⟨q, hqS, hq⟩ := hlitWit (φ.matrix[c.1]'hcC).l₃ h3 fun ⟨a1, a2⟩ => hoor.2 a1 a2
            exact ⟨q, hqS, by simp [cubeFalsifiedByPlayer, hq]⟩
        obtain ⟨qW, hqWS, hqW⟩ := hexWit; have hqWfree : isFreeXY X qW.1 := by
          by_contra hnot; rw [cubeFalsifiedByPlayer_of_not_isFreeXY hnot] at hqW; exact Bool.noConfusion hqW
        have hqWneZ : qW ≠ wZ X := fun h => by rw [h] at hqWfree; dsimp [wZ, isFreeXY] at hqWfree; omega
        have hqWneCL : qW ≠ wCL X c := fun h => by rw [h] at hqWfree; dsimp [wCL, isFreeXY] at hqWfree; omega
        have hvZ : G.val (wCL X c) (wZ X) = -2 := by
          dsimp [G, woegingerASHG, wCL, wZ]; rw [woegingerVal_cl c.2 (by omega)]
          unfold wValCL; simp only [hcC, ↓reduceDIte, hoorF, Bool.false_eq_true, ↓reduceIte]
        have hvW : G.val (wCL X c) qW = 3 := by
          dsimp [G, woegingerASHG, wCL]; rw [woegingerVal_cl c.2 (fun h => hqWneCL (Fin.ext h.symm))]
          unfold wValCL; simp only [hcC, ↓reduceDIte, hoorF, Bool.false_eq_true, ↓reduceIte,
            show qW.1 ≠ 5 from fun h => hqWneZ (Fin.ext h), hqW]
        have hrestNN : ∀ q ∈ (S.erase (wZ X)).erase qW, 0 ≤ G.val (wCL X c) q := fun q hq => by
          have hqS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
          have hqneZ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq); by_cases he : (wCL X c).1 = q.1
          · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
          · dsimp [G, woegingerASHG, wCL] at he ⊢; rw [woegingerVal_cl c.2 he]
            unfold wValCL; simp only [hcC, ↓reduceDIte, hoorF, Bool.false_eq_true, ↓reduceIte,
              show q.1 ≠ 5 from fun h => hqneZ (Fin.ext h)]
            have hmem0 := hPosZero q hqS hqneZ; unfold wValCLPos at hmem0
            simp only [show q.1 ≠ 5 from fun h => hqneZ (Fin.ext h), ↓reduceIte] at hmem0
            by_cases hxycl : isFreeXY X q.1 ∨ (6 + 5 * X ≤ q.1 ∧ q.1 < 6 + 6 * X)
            { split_ifs <;> omega }; { simp only [hxycl, ↓reduceIte] at hmem0; unfold wM at hmem0; omega }
        have hsplit : G.util (wCL X c) S = G.val (wCL X c) (wZ X) + G.val (wCL X c) qW +
            ∑ q ∈ (S.erase (wZ X)).erase qW, G.val (wCL X c) q := by
          rw [ASHG.util, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqWneZ, hqWS⟩), add_assoc]
        have hsumNN : 0 ≤ ∑ q ∈ (S.erase (wZ X)).erase qW, G.val (wCL X c) q := Finset.sum_nonneg hrestNN; linarith
    · rw [hPosUtil (fun q hqS hqne => by
        by_cases he : (wCL X c).1 = q.1; · dsimp [G, woegingerASHG]; rw [he, woegingerVal_self]
        · dsimp [G, woegingerASHG, wCL] at he ⊢; rw [woegingerVal_cl c.2 he]
          unfold wValCL; simp only [hcC, ↓reduceDIte]; exact hPosZero q hqS hqne)
        (by dsimp [G, woegingerASHG, wCL, wZ]; rw [woegingerVal_cl c.2 (by omega)]
            unfold wValCL wValCLPos; simp [hcC])]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpX
    have hleP := huFreeX i; set bi := !(decide (wXTF X i true ∈ P.part (wXS X i)))
    have hsum : G.util (wXTF X i bi) S = 1 := by
      have h1 : G.util (wXTF X i bi) S = G.val (wXTF X i bi) (wZ X) + ∑ q ∈ clSet, G.val (wXTF X i bi) q := by
        rw [ASHG.util, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _)]; congr 1; symm
        refine Finset.sum_subset hclSub fun q hqE hqnc => ?_
        have hqS := Finset.mem_of_mem_erase hqE; have hqneZ := Finset.ne_of_mem_erase hqE
        simp only [Finset.mem_insert, Finset.mem_union] at hqS; rcases hqS with rfl | ((h1 | h2) | h3)
        · exact absurd rfl hqneZ
        · exact absurd h1 hqnc
        · have hxy := (hxMem q h2).1; obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp h2
          refine wVal_xTF_free X φ i bi hxy ?_; by_cases hii : i' = i
          · subst hii; change (wXTF X i' bi).1 ≠ _; cases bi <;> (dsimp [wXTF]; omega)
          · set bi' := !(decide (wXTF X i' true ∈ P.part (wXS X i')))
            have hneI : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
            change (wXTF X i' bi').1 ≠ _; cases bi <;> cases bi' <;> (dsimp [wXTF]; omega)
        · exact wVal_xTF_free X φ i bi (hyMem q h3).1 (by have := (hyMem q h3).2.1; cases bi <;> dsimp <;> omega)
      have hvZ : G.val (wXTF X i bi) (wZ X) = (X : ℤ) + 1 := wVal_xTF_z X φ i bi
      have hvCL : ∑ q ∈ clSet, G.val (wXTF X i bi) q = -(X : ℤ) := by
        dsimp only [G, woegingerASHG]
        rw [Finset.sum_congr rfl fun q hq => wVal_xTF_cl X φ i bi (hclDisj q hq) (by omega),
          Finset.sum_const, hclCard, nsmul_eq_mul]; ring
      rw [h1, hvZ, hvCL]; ring
    change G.util (wXTF X i bi) (P.part (wXTF X i bi)) < G.util (wXTF X i bi) S; omega
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpY; have hleP := huY j (b.getD j.1 false); set bj := b.getD j.1 false
    have hsum : G.util (wYTF X j bj) S = 1 := by
      have h1 : G.util (wYTF X j bj) S = G.val (wYTF X j bj) (wZ X) + ∑ q ∈ clSet, G.val (wYTF X j bj) q := by
        rw [ASHG.util, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _)]; congr 1; symm
        refine Finset.sum_subset hclSub fun q hqE hqnc => ?_
        have hqS := Finset.mem_of_mem_erase hqE; have hqneZ := Finset.ne_of_mem_erase hqE
        simp only [Finset.mem_insert, Finset.mem_union] at hqS; rcases hqS with rfl | ((h1 | h2) | h3)
        · exact absurd rfl hqneZ
        · exact absurd h1 hqnc
        · exact wVal_yTF_free X φ j bj (hxMem q h2).1 (by have := (hxMem q h2).2; cases bj <;> dsimp <;> omega)
        · have hxy := (hyMem q h3).1; obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp h3
          refine wVal_yTF_free X φ j bj hxy ?_; by_cases hjj : j' = j
          · subst hjj; change (wYTF X j' bj).1 ≠ _; cases bj <;> (dsimp [wYTF]; omega)
          · have hneJ : j'.1 ≠ j.1 := fun h => hjj (Fin.ext h)
            cases bj <;> cases b.getD j'.1 false <;> (dsimp [wYTF]; omega)
      have hvZ : G.val (wYTF X j bj) (wZ X) = (X : ℤ) + 1 := wVal_yTF_z X φ j bj
      have hvCL : ∑ q ∈ clSet, G.val (wYTF X j bj) q = -(X : ℤ) := by
        dsimp only [G, woegingerASHG]
        rw [Finset.sum_congr rfl fun q hq => wVal_yTF_cl X φ j bj (hclDisj q hq) (by omega),
          Finset.sum_const, hclCard, nsmul_eq_mul]; ring
      rw [h1, hvZ, hvCL]; ring
    omega
/-- **Woeginger (2013) Equivalence (`woegingerASHG_core_iff`):** `woegingerASHG X φ` has a core iff `evalQBFk 2 φ`. -/
theorem woegingerASHG_core_iff {X : ℕ} {φ : QBFkInst 2}
    (hX : 1 ≤ X) (hm0 : φ.blockLens 0 ≤ X) (hm1 : φ.blockLens 1 ≤ X) (hC : φ.matrix.length ≤ X) :
    (∃ P : CoalitionPartition (6 * X + 6), IsCoreStable (woegingerASHG X φ).toHedonicGame P) ↔ evalQBFk 2 φ = true :=
  ⟨woegingerASHG_core_imp_yes hX hm0 hm1 hC, woegingerASHG_yes_core hX hm0 hm1 hC⟩
/-! ### Uniform Polynomial-Time `WordProg` Transducer for `QBF₂ ≤_m^p ASHGCoreExistLang` -/
private def qHdrP : WordProg := .fst .id
private def qBodyPP : WordProg := .snd .id
private def qBlksP : WordProg := .fst qHdrP
private def qWUP : WordProg := .snd qHdrP
private def qCntUP : WordProg := .fst qBodyPP
private def qMatP : WordProg := .snd qBodyPP
private def qM0UP : WordProg := .fst qBlksP
private def qM1PP : WordProg := .snd qBlksP
private def qM1UP : WordProg := .fst qM1PP
private def qM1TailP : WordProg := .snd qM1PP
private def wNExpr : PolyNatExpr := .add (.mul (.const 6) .inputLen) (.const 6)
private def wWExpr : PolyNatExpr := .add .inputLen (.const 8)
private def wMExpr : PolyNatExpr := .mul (.const 100) (.add .inputLen (.const 1))
private def wPExpr : PolyNatExpr := .div (.loopVar 0) wNExpr
private def wQExpr : PolyNatExpr := .mod (.loopVar 0) wNExpr
private def qbf2ValidNonEmptyP : BoolProg :=
  .and (.and (.and (.and (isPairP .id) (isPairP qHdrP)) (.and (isPairP qBodyPP) (isPairP qBlksP)))
    (.and (isPairP qM1PP) (.eqWord qM1TailP (.const []))))
  (.and (.and (.and (allTrueP qM0UP) (allTrueP qM1UP)) (.and (allTrueP qWUP) (allTrueP qCntUP)))
    (.and (eqLenP qMatP (.mulUnary qCntUP (.mulUnary (.const [true, true, true]) (.cons true qWUP))))
      (ltLenP (.const []) qCntUP)))
private def wPosBits (v : PolyNatExpr) : WordProg := .append (.natBits wWExpr v) (.natBits wWExpr (.const 0))
private def wNegBits (v : PolyNatExpr) : WordProg := .append (.natBits wWExpr (.const 0)) (.natBits wWExpr v)
private def wLitOffP (k : ℕ) : WordProg :=
  let cE : PolyNatExpr := .sub wPExpr (.add (.const 6) (.mul (.const 5) .inputLen))
  .mulUnary (.unaryExpr (.add (.mul (.const 3) cE) (.const k))) (.cons true qWUP)
private def wLitOorPosP (k : ℕ) : BoolProg :=
  .and (.bitAt qMatP (wLitOffP k)) (.not (.bitAtBin (.append qM0UP qM1UP) (.slice qMatP (.cons true (wLitOffP k))
    qWUP)))
private def wLitEqUnaryP (u : WordProg) (k : ℕ) : BoolProg :=
  let v := WordProg.slice qMatP (.cons true (wLitOffP k)) qWUP; .and (.bitAtBin (.cons true u) v) (.not (.bitAtBin u v))
private def wLitFalsP (k : ℕ) : BoolProg :=
  let q := wQExpr; let x3 := PolyNatExpr.add (.const 6) (.mul (.const 3) .inputLen)
  let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  let qi := PolyNatExpr.div (.sub q (.const 6)) (.const 3); let qr := PolyNatExpr.mod (.sub q (.const 6)) (.const 3)
  let qj := PolyNatExpr.div (.sub q x3) (.const 2); let qyr := PolyNatExpr.mod (.sub q x3) (.const 2)
  let posB := BoolProg.bitAt qMatP (wLitOffP k)
  let isXT := BoolProg.and (.natCmp (.and (.and (.not (.lt q (.const 6))) (.lt q x3)) (.eq qr (.const 1))))
    (.and (ltLenP (.unaryExpr qi) qM0UP) (.and posB (wLitEqUnaryP (.unaryExpr qi) k)))
  let isXF := BoolProg.and (.natCmp (.and (.and (.not (.lt q (.const 6))) (.lt q x3)) (.eq qr (.const 2))))
    (.and (ltLenP (.unaryExpr qi) qM0UP) (.and (.not posB) (wLitEqUnaryP (.unaryExpr qi) k)))
  let isYT := BoolProg.and (.natCmp (.and (.and (.not (.lt q x3)) (.lt q x5)) (.eq qyr (.const 0))))
    (.and (ltLenP (.unaryExpr qj) qM1UP) (.and (.not posB) (wLitEqUnaryP (.append qM0UP (.unaryExpr qj)) k)))
  let isYF := BoolProg.and (.natCmp (.and (.and (.not (.lt q x3)) (.lt q x5)) (.eq qyr (.const 1))))
    (.and (ltLenP (.unaryExpr qj) qM1UP) (.and posB (wLitEqUnaryP (.append qM0UP (.unaryExpr qj)) k)))
  .or (.or isXT isXF) (.or isYT isYF)
private def wQFreeXYB : PolyNatBool :=
  let q := wQExpr; let x3 := PolyNatExpr.add (.const 6) (.mul (.const 3) .inputLen)
  let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  .or (.and (.and (.not (.lt q (.const 6))) (.lt q x3)) (.not (.eq (.mod (.sub q (.const 6)) (.const 3)) (.const 0))))
      (.and (.not (.lt q x3)) (.lt q x5))
private def wQFreeXYCLB : PolyNatBool :=
  let q := wQExpr; let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  let x6 := PolyNatExpr.add (.const 6) (.mul (.const 6) .inputLen); .or wQFreeXYB (.and (.not (.lt q x5)) (.lt q x6))
private def wGBranchP : WordProg := .ite (.natCmp (.lt wQExpr (.const 5)))
    (.ite (.natCmp (.eq (.mod (.add wPExpr (.const 1)) (.const 5)) wQExpr)) (wPosBits (.const 3))
      (.ite (.natCmp (.eq (.mod (.add wQExpr (.const 1)) (.const 5)) wPExpr)) (wPosBits (.const 1)) (wNegBits (.const
        10))))
    (.ite (.natCmp (.and (.eq wPExpr (.const 0)) (.eq wQExpr (.const 5)))) (wPosBits (.const 4)) (wNegBits wMExpr))
private def wZBranchP : WordProg :=
  let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  let x6 := PolyNatExpr.add (.const 6) (.mul (.const 6) .inputLen)
  .ite (.natCmp (.eq wQExpr (.const 0))) (wPosBits (.sub (.mul (.const 2) .inputLen) (.const 1)))
    (.ite (.natCmp (.and (.not (.lt wQExpr x5)) (.lt wQExpr x6))) (wPosBits (.const 2))
      (.ite (.natCmp wQFreeXYB) (wPosBits (.const 0)) (wNegBits wMExpr)))
private def wXBranchP : WordProg :=
  let xi := PolyNatExpr.div (.sub wPExpr (.const 6)) (.const 3)
  let xr := PolyNatExpr.mod (.sub wPExpr (.const 6)) (.const 3)
  let xb := PolyNatExpr.add (.const 6) (.mul (.const 3) xi)
  let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  let x6 := PolyNatExpr.add (.const 6) (.mul (.const 6) .inputLen)
  .ite (.natCmp (.eq xr (.const 0)))
    (.ite (.natCmp (.or (.eq wQExpr (.add xb (.const 1))) (.eq wQExpr (.add xb (.const 2)))))
      (wPosBits (.const 2)) (wNegBits wMExpr))
    (.ite (.natCmp (.eq wQExpr xb)) (wPosBits (.add (.mul (.const 2) .inputLen) (.const 4)))
      (.ite (.natCmp (.eq wQExpr (.add xb (.sub (.const 3) xr)))) (wNegBits wMExpr)
        (.ite (.natCmp (.eq wQExpr (.const 5))) (wPosBits (.add .inputLen (.const 1)))
          (.ite (.natCmp (.and (.not (.lt wQExpr x5)) (.lt wQExpr x6))) (wNegBits (.const 1))
            (.ite (.natCmp wQFreeXYB) (wPosBits (.const 0)) (wNegBits wMExpr))))))
private def wYBranchP : WordProg :=
  let x3 := PolyNatExpr.add (.const 6) (.mul (.const 3) .inputLen)
  let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  let x6 := PolyNatExpr.add (.const 6) (.mul (.const 6) .inputLen)
  let yj := PolyNatExpr.div (.sub wPExpr x3) (.const 2); let yr := PolyNatExpr.mod (.sub wPExpr x3) (.const 2)
  let yTwin := PolyNatExpr.add (.add x3 (.mul (.const 2) yj)) (.sub (.const 1) yr)
  .ite (.natCmp (.eq wQExpr yTwin)) (wNegBits wMExpr)
    (.ite (.natCmp (.eq wQExpr (.const 5))) (wPosBits (.add .inputLen (.const 1)))
      (.ite (.natCmp (.and (.not (.lt wQExpr x5)) (.lt wQExpr x6))) (wNegBits (.const 1))
        (.ite (.natCmp wQFreeXYB) (wPosBits (.const 0)) (wNegBits wMExpr))))
private def wCLPosBranchP : WordProg := .ite (.natCmp (.eq wQExpr (.const 5))) (wPosBits (.const 1))
    (.ite (.natCmp wQFreeXYCLB) (wPosBits (.const 0)) (wNegBits wMExpr))
private def wCLBranchP : WordProg :=
  let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  .ite (ltLenP (.unaryExpr (.sub wPExpr x5)) qCntUP)
    (.ite (.or (.or (wLitOorPosP 0) (wLitOorPosP 1)) (wLitOorPosP 2)) wCLPosBranchP
      (.ite (.natCmp (.eq wQExpr (.const 5))) (wNegBits (.const 2))
        (.ite (.or (.or (wLitFalsP 0) (wLitFalsP 1)) (wLitFalsP 2)) (wPosBits (.const 3))
          (.ite (.natCmp wQFreeXYCLB) (wPosBits (.const 0)) (wNegBits wMExpr)))))
    wCLPosBranchP
private def woegingerEntryProg : WordProg :=
  let x3 := PolyNatExpr.add (.const 6) (.mul (.const 3) .inputLen)
  let x5 := PolyNatExpr.add (.const 6) (.mul (.const 5) .inputLen)
  let x6 := PolyNatExpr.add (.const 6) (.mul (.const 6) .inputLen)
  .ite (.natCmp (.eq wPExpr wQExpr)) (wPosBits (.const 0))
    (.ite (.natCmp (.lt wPExpr (.const 5))) wGBranchP (.ite (.natCmp (.eq wPExpr (.const 5))) wZBranchP
        (.ite (.natCmp (.and (.not (.lt wPExpr (.const 6))) (.lt wPExpr x3))) wXBranchP
          (.ite (.natCmp (.and (.not (.lt wPExpr x3)) (.lt wPExpr x5))) wYBranchP
            (.ite (.natCmp (.and (.not (.lt wPExpr x5)) (.lt wPExpr x6))) wCLBranchP (wPosBits (.const 0)))))))
/-- **Polytime `WordProg` Transducer (`woegingerReduceProg`):** computes `QBF₂ ≤_m^p ASHGCoreExistLang`. -/
def woegingerReduceProg : WordProg := .ite qbf2ValidNonEmptyP
    (.pair (.pair (.unaryExpr wNExpr) (.unaryExpr wWExpr))
      (.flatMapFixed (.mul wNExpr wNExpr) (.mul (.const 2) wWExpr) woegingerEntryProg))
    (.const c5EmptyCoreASHGWord)
private theorem decodeMatrix_length (W : ℕ) : ∀ (C : ℕ) (w : Word), (decodeMatrix W C w).length = C
  | 0, _ => rfl
  | C + 1, w => by simp [decodeMatrix, decodeMatrix_length W C]
private theorem decodeMatrix_getElem (W : ℕ) : ∀ (C : ℕ) (body : Word) (c : ℕ) (hc : c < C),
    GetElem.getElem (decodeMatrix W C body) c (by rw [decodeMatrix_length]; exact hc) =
    decodeClause3 W ((body.drop (c * (3 * (W + 1)))).take (3 * (W + 1)))
  | 0, _, _, hc => by omega
  | C + 1, body, 0, _ => by simp [decodeMatrix]
  | C + 1, body, c + 1, hc => by
    simp only [decodeMatrix, List.getElem_cons_succ, decodeMatrix_getElem W C _ c (by omega), List.drop_drop]
    congr 3; ring
private theorem decodeLit_eq_of_slice {W : ℕ} {body : Word} {off : ℕ} (hfit : off + (W + 1) ≤ body.length) :
    decodeLit W ((body.drop off).take (W + 1)) = ⟨bitsToNat ((body.drop (off + 1)).take W), body.getD off false⟩ := by
  have hlt : off < body.length := (by omega); have hdrop : body.drop off = body[off]'hlt :: body.drop (off + 1) := by
    induction body generalizing off with
    | nil => cases hlt
    | cons a as ih => cases off with | zero => rfl | succ k => exact ih (by simp at hfit; omega) (by simp at hlt; omega)
  rw [hdrop, List.take_succ_cons, decodeLit]; simp [List.getD_eq_getElem?_getD, hlt, List.take_take]
private theorem getD_replicate_true (n k : ℕ) : (List.replicate n true).getD k false = decide (k < n) := by
  by_cases h : k < n <;> simp [List.getD_eq_getElem?_getD, h]
private theorem decodeQBFk2_unpack {x : Word} {φ : QBFkInst 2} (hdec : decodeQBFk 2 x = some φ) :
    ∃ hdr bodyP blks wU cntU mat m0U m1P m1U : Word,
      unpairWord x = some (hdr, bodyP) ∧ unpairWord hdr = some (blks, wU) ∧
      unpairWord bodyP = some (cntU, mat) ∧ unpairWord blks = some (m0U, m1P) ∧ unpairWord m1P = some (m1U, []) ∧
      m0U.all (· == true) = true ∧ m1U.all (· == true) = true ∧
      wU.all (· == true) = true ∧ cntU.all (· == true) = true ∧ mat.length = cntU.length * (3 * (wU.length + 1)) ∧
      φ = ⟨Fin.cases m0U.length (Fin.cases m1U.length Fin.elim0), wU.length, decodeMatrix wU.length cntU.length mat⟩ ∧
      1 ≤ x.length ∧ m0U.length ≤ x.length ∧ m1U.length ≤ x.length ∧ wU.length ≤ x.length ∧ cntU.length ≤ x.length := by
  unfold decodeQBFk at hdec; cases hu : unpairWord x with
  | none => simp [hu] at hdec
  | some p =>
    rcases p with ⟨hdr, bodyP⟩; simp only [hu] at hdec; cases huH : unpairWord hdr with
    | none => simp [huH] at hdec
    | some pH =>
      rcases pH with ⟨blks, wU⟩; simp only [huH] at hdec; cases huB : unpairWord bodyP with
      | none => simp [huB] at hdec
      | some pB =>
        rcases pB with ⟨cntU, mat⟩; simp only [huB] at hdec; split_ifs at hdec with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        unfold decodeBlockLens at hdec; cases huBl : unpairWord blks with
        | none => simp [huBl] at hdec
        | some pBl =>
          rcases pBl with ⟨m0U, m1P⟩; simp only [huBl] at hdec; split_ifs at hdec with hm0A
          unfold decodeBlockLens at hdec; cases huM1 : unpairWord m1P with
          | none => simp [huM1] at hdec
          | some pM1 =>
            rcases pM1 with ⟨m1U, m1T⟩; simp only [huM1] at hdec; split_ifs at hdec with hm1A
            cases m1T with
            | cons _ _ => simp [decodeBlockLens] at hdec
            | nil =>
              simp only [decodeBlockLens, Option.some.injEq] at hdec
              have hL1 := congrArg List.length (unpairWord_sound hu)
              have hL2 := congrArg List.length (unpairWord_sound huH)
              have hL3 := congrArg List.length (unpairWord_sound huB)
              have hL4 := congrArg List.length (unpairWord_sound huBl)
              have hL5 := congrArg List.length (unpairWord_sound huM1)
              simp only [pairWord_length] at hL1 hL2 hL3 hL4 hL5
              refine ⟨hdr, bodyP, blks, wU, cntU, mat, m0U, m1P, m1U, ?_, ?_, ?_, ?_, ?_,
                hm0A, hm1A, hcond.1.1, hcond.1.2, hcond.2, hdec.symm, by omega, by omega, by omega,
                by omega, by omega⟩ <;> first | rfl | assumption
private theorem decodeQBFk2_valid_iff (x : Word) : evalB qbf2ValidNonEmptyP x [] = true ↔
      ∃ φ : QBFkInst 2, decodeQBFk 2 x = some φ ∧ 1 ≤ φ.matrix.length := by
  unfold qbf2ValidNonEmptyP; simp only [evalB_and_iff, evalB_isPairP, evalB_eqLenP, evalB_ltLenP]; constructor
  · rintro ⟨⟨⟨⟨⟨hdr, bodyP, hu⟩, ⟨blks, wU, huH⟩⟩, ⟨⟨cntU, mat, huB⟩, ⟨m0U, m1P, huBl⟩⟩⟩,
        ⟨⟨m1U, m1T, huM1⟩, hm1Tnil⟩⟩, ⟨⟨⟨hm0A, hm1A⟩, ⟨hwA, hcA⟩⟩, ⟨hmatL, hcPos⟩⟩⟩
    simp only [qHdrP, qBodyPP, qBlksP, qM1PP, qM1TailP, evalW, evalB, fstWord, sndWord,
      decide_eq_true_eq] at hu huH huB huBl huM1 hm1Tnil
    rw [hu] at huH huB huBl huM1 hm1Tnil; dsimp at huH huB huBl huM1 hm1Tnil
    rw [huH] at huBl huM1 hm1Tnil; dsimp at huBl huM1 hm1Tnil; rw [huBl] at huM1 hm1Tnil; dsimp at huM1 hm1Tnil
    rw [huM1] at hm1Tnil; dsimp at hm1Tnil; subst hm1Tnil; have hL1 := congrArg List.length (unpairWord_sound hu)
    have hL2 := congrArg List.length (unpairWord_sound huH); have hL3 := congrArg List.length (unpairWord_sound huB)
    have hL4 := congrArg List.length (unpairWord_sound huBl); have hL5 := congrArg List.length (unpairWord_sound huM1)
    simp only [pairWord_length] at hL1 hL2 hL3 hL4 hL5; have hevM0 : ∀ env, evalW qM0UP x env = m0U := fun _ => by
      simp [qM0UP, qBlksP, qHdrP, evalW, fstWord, hu, huH, huBl]
    have hevM1 : ∀ env, evalW qM1UP x env = m1U := fun _ => by
      simp [qM1UP, qM1PP, qBlksP, qHdrP, evalW, fstWord, sndWord, hu, huH, huBl, huM1]
    have hevW : ∀ env, evalW qWUP x env = wU := fun _ => by simp [qWUP, qHdrP, evalW, fstWord, sndWord, hu, huH]
    have hevC : ∀ env, evalW qCntUP x env = cntU := fun _ => by simp [qCntUP, qBodyPP, evalW, fstWord, sndWord, hu, huB]
    have hevMat : evalW qMatP x [] = mat := by simp [qMatP, qBodyPP, evalW, sndWord, hu, huB]
    rw [evalB_allTrueP _ _ _ (by rw [hevM0]; omega) (fun _ => by rw [hevM0, hevM0]), hevM0] at hm0A
    rw [evalB_allTrueP _ _ _ (by rw [hevM1]; omega) (fun _ => by rw [hevM1, hevM1]), hevM1] at hm1A
    rw [evalB_allTrueP _ _ _ (by rw [hevW]; omega) (fun _ => by rw [hevW, hevW]), hevW] at hwA
    rw [evalB_allTrueP _ _ _ (by rw [hevC]; omega) (fun _ => by rw [hevC, hevC]), hevC] at hcA
    simp only [evalW, evalW_cons, hevC, hevW, hevMat, List.length_replicate, List.length_cons,
      List.length_nil, decide_eq_true_eq] at hmatL hcPos
    refine ⟨⟨Fin.cases m0U.length (Fin.cases m1U.length Fin.elim0), wU.length,
        decodeMatrix wU.length cntU.length mat⟩, ?_, by rw [decodeMatrix_length]; omega⟩
    unfold decodeQBFk; rw [hu]; dsimp only; rw [huH, huB]; dsimp only
    have hcond : (((wU.all fun x => x == true) && cntU.all fun x => x == true) &&
        decide (mat.length = cntU.length * (3 * (wU.length + 1)))) = true := by
      simp only [hwA, hcA, Bool.and_self, Bool.true_and, decide_eq_true_eq]; exact hmatL
    simp only [hcond, ↓reduceIte]; unfold decodeBlockLens; rw [huBl]; dsimp only; simp only [hm0A, ↓reduceIte]
    unfold decodeBlockLens; rw [huM1]; dsimp only; simp only [hm1A, ↓reduceIte]; rfl
  · rintro ⟨φ, hdec, hCpos⟩; obtain ⟨hdr, bodyP, blks, wU, cntU, mat, m0U, m1P, m1U, hu, huH, huB, huBl, huM1,
      hm0A, hm1A, hwA, hcA, hmatL, rfl, _, hm0Le, hm1Le, hwLe, hcLe⟩ := decodeQBFk2_unpack hdec
    rw [decodeMatrix_length] at hCpos; have hevM0 : ∀ env, evalW qM0UP x env = m0U := fun _ => by
      simp [qM0UP, qBlksP, qHdrP, evalW, fstWord, hu, huH, huBl]
    have hevM1 : ∀ env, evalW qM1UP x env = m1U := fun _ => by
      simp [qM1UP, qM1PP, qBlksP, qHdrP, evalW, fstWord, sndWord, hu, huH, huBl, huM1]
    have hevW : ∀ env, evalW qWUP x env = wU := fun _ => by simp [qWUP, qHdrP, evalW, fstWord, sndWord, hu, huH]
    have hevC : ∀ env, evalW qCntUP x env = cntU := fun _ => by simp [qCntUP, qBodyPP, evalW, fstWord, sndWord, hu, huB]
    have hevMat : evalW qMatP x [] = mat := by simp [qMatP, qBodyPP, evalW, sndWord, hu, huB]
    refine ⟨⟨⟨⟨⟨hdr, bodyP, by simp [evalW, hu]⟩, ⟨blks, wU, by simp [qHdrP, evalW, fstWord, hu, huH]⟩⟩,
      ⟨⟨cntU, mat, by simp [qBodyPP, evalW, sndWord, hu, huB]⟩,
       ⟨m0U, m1P, by simp [qBlksP, qHdrP, evalW, fstWord, hu, huH, huBl]⟩⟩⟩,
      ⟨⟨m1U, [], by simp [qM1PP, qBlksP, qHdrP, evalW, fstWord, sndWord, hu, huH, huBl, huM1]⟩,
        by simp [qM1TailP, qM1PP, qBlksP, qHdrP, evalB, evalW, fstWord, sndWord, hu, huH, huBl, huM1]⟩⟩,
      ⟨⟨⟨(evalB_allTrueP _ _ _ (by rw [hevM0]; omega) (fun _ => by rw [hevM0, hevM0])).mpr (by rw [hevM0]; exact hm0A),
         (evalB_allTrueP _ _ _ (by rw [hevM1]; omega) (fun _ => by rw [hevM1, hevM1])).mpr (by rw [hevM1]; exact hm1A)⟩,
        ⟨(evalB_allTrueP _ _ _ (by rw [hevW]; omega) (fun _ => by rw [hevW, hevW])).mpr (by rw [hevW]; exact hwA),
         (evalB_allTrueP _ _ _ (by rw [hevC]; omega) (fun _ => by rw [hevC, hevC])).mpr (by rw [hevC]; exact hcA)⟩⟩,
       ⟨by simp [evalW, evalW_cons, hevC, hevW, hevMat, hmatL], by simp [evalW, hevC]; omega⟩⟩⟩
private theorem eval_wQFreeXYB (X idx : ℕ) : wQFreeXYB.eval X [idx] = decide (isFreeXY X (idx % (6 * X + 6))) := by
  unfold wQFreeXYB; rw [Bool.eq_iff_iff]
  simp only [PolyNatBool.eval, PolyNatExpr.eval, wQExpr, wNExpr, List.getD_cons_zero,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  unfold isFreeXY; generalize idx % (6 * X + 6) = q; constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
    { exact Or.inl ⟨by omega, h2, h3⟩ }; { exact Or.inr ⟨by omega, h2⟩ }
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    { exact Or.inl ⟨⟨by omega, h2⟩, h3⟩ }; { exact Or.inr ⟨by omega, h2⟩ }
private theorem eval_wQFreeXYCLB (X idx : ℕ) : wQFreeXYCLB.eval X [idx] =
      decide (isFreeXY X (idx % (6 * X + 6)) ∨ (6 + 5 * X ≤ idx % (6 * X + 6) ∧ idx % (6 * X + 6) < 6 + 6 * X)) := by
  unfold wQFreeXYCLB; rw [Bool.eq_iff_iff]
  simp only [PolyNatBool.eval, eval_wQFreeXYB, PolyNatExpr.eval, wQExpr, wNExpr, List.getD_cons_zero,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  generalize idx % (6 * X + 6) = q; by_cases h1 : isFreeXY X q <;> simp [h1]
private theorem evalW_wPosBits (x : Word) (idx : ℕ) (v : PolyNatExpr) : evalW (wPosBits v) x [idx] =
      (encodeSignedWeight (x.length + 8) (v.eval x.length [idx] : ℤ)).1 ++
      (encodeSignedWeight (x.length + 8) (v.eval x.length [idx] : ℤ)).2 := by
  simp [wPosBits, encodeSignedWeight, evalW, wWExpr, PolyNatExpr.eval]
private theorem evalW_wNegBits (x : Word) (idx : ℕ) (v : PolyNatExpr) (hv : 0 < v.eval x.length [idx]) :
    evalW (wNegBits v) x [idx] = (encodeSignedWeight (x.length + 8) (-(v.eval x.length [idx] : ℤ))).1 ++
      (encodeSignedWeight (x.length + 8) (-(v.eval x.length [idx] : ℤ))).2 := by
  have hne : v.eval x.length [idx] ≠ 0 := by omega
  simp [wNegBits, encodeSignedWeight, evalW, wWExpr, PolyNatExpr.eval, hne]
private theorem evalW_woegingerReduceProg_valid {x : Word} {φ : QBFkInst 2}
    (hdec : decodeQBFk 2 x = some φ) (hCpos : 1 ≤ φ.matrix.length) :
    evalW woegingerReduceProg x [] = encodeASHGTable (woegingerTable x.length φ) ∧
    1 ≤ x.length ∧ φ.blockLens 0 ≤ x.length ∧ φ.blockLens 1 ≤ x.length ∧ φ.matrix.length ≤ x.length := by
  have hvalid : evalB qbf2ValidNonEmptyP x [] = true := (decodeQBFk2_valid_iff x).mpr ⟨φ, hdec, hCpos⟩
  obtain ⟨hdr, bodyP, blks, wU, cntU, mat, m0U, m1P, m1U, hu, huH, huB, huBl, huM1,
    hm0A, hm1A, _, _, hmatL, rfl, hX1, hm0Le, hm1Le, _, hcLe⟩ := decodeQBFk2_unpack hdec
  rw [decodeMatrix_length] at hCpos; have hm0Rep : m0U = List.replicate m0U.length true :=
    List.eq_replicate_iff.mpr ⟨rfl, fun b hb => of_decide_eq_true (List.all_eq_true.mp hm0A b hb)⟩
  have hm1Rep : m1U = List.replicate m1U.length true :=
    List.eq_replicate_iff.mpr ⟨rfl, fun b hb => of_decide_eq_true (List.all_eq_true.mp hm1A b hb)⟩
  refine ⟨?_, hX1, hm0Le, hm1Le, by rw [decodeMatrix_length]; exact hcLe⟩
  have hevM0 : ∀ env, evalW qM0UP x env = m0U := fun _ => by simp [qM0UP, qBlksP, qHdrP, evalW, fstWord, hu, huH, huBl]
  have hevM1 : ∀ env, evalW qM1UP x env = m1U := fun _ => by
    simp [qM1UP, qM1PP, qBlksP, qHdrP, evalW, fstWord, sndWord, hu, huH, huBl, huM1]
  have hevW : ∀ env, evalW qWUP x env = wU := fun _ => by simp [qWUP, qHdrP, evalW, fstWord, sndWord, hu, huH]
  have hevC : ∀ env, evalW qCntUP x env = cntU := fun _ => by simp [qCntUP, qBodyPP, evalW, fstWord, sndWord, hu, huB]
  have hevMat : ∀ env, evalW qMatP x env = mat := fun _ => by simp [qMatP, qBodyPP, evalW, sndWord, hu, huB]
  let φ0 : QBFkInst 2 := ⟨Fin.cases m0U.length (Fin.cases m1U.length Fin.elim0),
    wU.length, decodeMatrix wU.length cntU.length mat⟩
  have hRangeF : ∀ a b v : ℕ, ¬(a ≤ v ∧ v < b) → (!(decide (v < a)) && decide (v < b)) = false :=
    fun _ _ _ h => by simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not]; omega
  have hEntry : ∀ idx < (6 * x.length + 6) * (6 * x.length + 6), evalW woegingerEntryProg x [idx] =
        let e := encodeSignedWeight (x.length + 8)
          (woegingerVal x.length φ0 (idx / (6 * x.length + 6)) (idx % (6 * x.length + 6)))
        e.1 ++ e.2 := by
    intro idx hidx; set X := x.length; set p := idx / (6 * X + 6); set q := idx % (6 * X + 6)
    have hXeq : x.length = X := rfl; have hPeq : idx / (6 * X + 6) = p := rfl; have hQeq : idx % (6 * X + 6) = q := rfl
    have hNegM : evalW (wNegBits wMExpr) x [idx] =
        (encodeSignedWeight (X + 8) (-wM X)).1 ++ (encodeSignedWeight (X + 8) (-wM X)).2 := by
      simpa [wMExpr, wM, PolyNatExpr.eval, X] using
        evalW_wNegBits x idx wMExpr (by simp [wMExpr, PolyNatExpr.eval])
    have hCLPos : evalW wCLPosBranchP x [idx] =
        (encodeSignedWeight (X + 8) (wValCLPos X q)).1 ++ (encodeSignedWeight (X + 8) (wValCLPos X q)).2 := by
      unfold wCLPosBranchP wValCLPos; simp only [evalW, evalB, eval_wQFreeXYCLB, PolyNatBool.eval, PolyNatExpr.eval,
        wQExpr, wNExpr, List.getD_cons_zero, hXeq, hQeq]
      by_cases hqz : q = 5; · simp only [hqz, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 1)
      · simp only [hqz, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hxy : isFreeXY X q ∨ (6 + 5 * X ≤ q ∧ q < 6 + 6 * X)
        · simp only [hxy, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 0)
        · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hNegM
    have hXYTail : (if (decide (q = 5)) = true then evalW (wPosBits (.add .inputLen (.const 1))) x [idx]
         else if ((!(decide (q < 6 + 5 * X)) && decide (q < 6 + 6 * X))) = true then evalW (wNegBits (.const 1)) x [idx]
         else if (decide (isFreeXY X q)) = true then evalW (wPosBits (.const 0)) x [idx]
         else evalW (wNegBits wMExpr) x [idx]) =
        (let v : ℤ := if q = 5 then (X : ℤ) + 1 else if 6 + 5 * X ≤ q ∧ q < 6 + 6 * X then -1
           else if isFreeXY X q then 0 else -wM X
         (encodeSignedWeight (X + 8) v).1 ++ (encodeSignedWeight (X + 8) v).2) := by
      by_cases hqz : q = 5
      · simp only [hqz, decide_true, ↓reduceIte]
        simpa [PolyNatExpr.eval, hXeq] using evalW_wPosBits x idx (.add .inputLen (.const 1))
      · simp only [hqz, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases hqcl : 6 + 5 * X ≤ q ∧ q < 6 + 6 * X
        · simp only [hqcl, show ¬(q < 6 + 5 * X) by omega, decide_false, decide_true,
            Bool.not_false, Bool.and_self, ↓reduceIte]
          exact evalW_wNegBits x idx (.const 1) (by simp [PolyNatExpr.eval])
        · simp only [hqcl, hRangeF _ _ _ hqcl, Bool.false_eq_true, ↓reduceIte]; by_cases hxy : isFreeXY X q
          · simp only [hxy, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 0)
          · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hNegM
    have hlitEv : ∀ (c : ℕ), c < cntU.length → ∀ (k : ℕ), k < 3 → p = 6 + 5 * X + c →
        let sl := (mat.drop ((3 * c + k) * (wU.length + 1))).take (wU.length + 1)
        evalB (wLitOorPosP k) x [idx] =
          ((decodeLit wU.length sl).pos && decide (m0U.length + m1U.length ≤ (decodeLit wU.length sl).varIdx)) ∧
        evalB (wLitFalsP k) x [idx] = litFalsifiedByPlayer X m0U.length m1U.length (decodeLit wU.length sl) q := by
      intro c hc k hk hpEq; have hfit : (3 * c + k) * (wU.length + 1) + (wU.length + 1) ≤ mat.length := by
        rw [hmatL]; have h2 := Nat.mul_le_mul_right (wU.length + 1) (show 3 * c + k + 1 ≤ 3 * cntU.length by omega)
        linarith [show (3 * c + k + 1) * (wU.length + 1) = (3 * c + k) * (wU.length + 1) + (wU.length + 1) by ring,
          show 3 * cntU.length * (wU.length + 1) = cntU.length * (3 * (wU.length + 1)) by ring]
      have hdl := decodeLit_eq_of_slice hfit
      have hoff : (evalW (wLitOffP k) x [idx]).length = (3 * c + k) * (wU.length + 1) := by
        simp [wLitOffP, evalW, evalW_cons, wPExpr, wNExpr, PolyNatExpr.eval, hevW, X, p, hpEq]
      have hvar : evalW (.slice qMatP (.cons true (wLitOffP k)) qWUP) x [idx] =
          (mat.drop ((3 * c + k) * (wU.length + 1) + 1)).take wU.length := by
        simp [evalW, evalW_cons, hevMat, hevW, hoff, Nat.add_comm]
      have hm01 : m0U ++ m1U = List.replicate (m0U.length + m1U.length) true := by
        conv_lhs => rw [hm0Rep, hm1Rep]; rw [← List.replicate_add]
      set varN := bitsToNat ((mat.drop ((3 * c + k) * (wU.length + 1) + 1)).take wU.length); constructor
      · unfold wLitOorPosP; simp only [evalB, evalB_bitAt, hvar, hdl]
        simp only [evalW, hevMat, hevM0, hevM1, hoff, hm01, getD_replicate_true]
        change (mat.getD ((3 * c + k) * (wU.length + 1)) false && !decide (varN < m0U.length + m1U.length)) =
          (mat.getD ((3 * c + k) * (wU.length + 1)) false && decide (m0U.length + m1U.length ≤ varN))
        by_cases hlt : varN < m0U.length + m1U.length; · simp [hlt, show ¬(m0U.length + m1U.length ≤ varN) by omega]
        · simp [hlt, show m0U.length + m1U.length ≤ varN by omega]
      · have heqU : ∀ (u : WordProg) (n : ℕ), evalW u x [idx] = List.replicate n true →
            evalB (wLitEqUnaryP u k) x [idx] = decide (varN = n) := by
          intro u n huRep; unfold wLitEqUnaryP; simp only [evalB, hvar]
          simp only [evalW_cons, huRep, show true :: List.replicate n true = List.replicate (n + 1) true from rfl,
            getD_replicate_true]
          change (decide (varN < n + 1) && !decide (varN < n)) = decide (varN = n)
          by_cases h1 : varN = n <;> [simp [h1]; (simp [h1]; omega)]
        have heqX := heqU (.unaryExpr (.div (.sub wQExpr (.const 6)) (.const 3))) ((q - 6) / 3) (by
          simp [evalW, PolyNatExpr.eval, wQExpr, wNExpr, hXeq, hQeq])
        have heqY := heqU
          (.append qM0UP (.unaryExpr (.div (.sub wQExpr (.add (.const 6) (.mul (.const 3) .inputLen))) (.const 2))))
          (m0U.length + (q - (6 + 3 * X)) / 2) (by
            simp only [evalW, PolyNatExpr.eval, wQExpr, wNExpr, hevM0, List.getD_cons_zero, hXeq, hQeq]
            conv_lhs => rw [hm0Rep]; rw [← List.replicate_add])
        unfold wLitFalsP; simp only [evalB_or, evalB, evalB_bitAt, evalB_ltLenP, heqX, heqY]
        simp only [evalW, PolyNatExpr.eval, PolyNatBool.eval, hevMat, hevM0, hevM1, hoff, hdl,
          wQExpr, wNExpr, hXeq, hQeq, List.getD_cons_zero, List.length_replicate]
        unfold litFalsifiedByPlayer; by_cases hq1 : 6 ≤ q ∧ q < 6 + 3 * X
        · rcases (by omega : (q - 6) % 3 = 0 ∨ (q - 6) % 3 = 1 ∨ (q - 6) % 3 = 2) with hr | hr | hr <;>
            simp [hq1, hr, show ¬(q < 6) by omega, show q < 6 + 5 * X by omega]
        · by_cases hq2 : 6 + 3 * X ≤ q ∧ q < 6 + 5 * X
          · rcases (by omega : (q - (6 + 3 * X)) % 2 = 0 ∨ (q - (6 + 3 * X)) % 2 = 1) with hr | hr <;>
              simp [hq2, hr, show ¬(q < 6 + 3 * X) by omega]
          · simp only [hq1, hq2, ↓reduceIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega
    unfold woegingerEntryProg woegingerVal
    simp only [evalW, evalB, PolyNatBool.eval, PolyNatExpr.eval, wPExpr, wQExpr, wNExpr,
      List.getD_cons_zero, hXeq, hPeq, hQeq]
    by_cases hpq : p = q; · simp only [hpq, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 0)
    · simp only [hpq, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases hp5 : p < 5
      · simp only [hp5, decide_true, ↓reduceIte]; unfold wGBranchP wValG
        simp only [evalW, evalB, PolyNatBool.eval, PolyNatExpr.eval, wPExpr, wQExpr, wNExpr,
          List.getD_cons_zero, hXeq, hPeq, hQeq]
        by_cases hq5 : q < 5
        · simp only [hq5, decide_true, ↓reduceIte]; by_cases hn : (p + 1) % 5 = q
          · simp only [hn, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 3)
          · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases hpr : (q + 1) % 5 = p
            · simp only [hpr, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 1)
            · simp only [hpr, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact evalW_wNegBits x idx (.const 10) (by simp [PolyNatExpr.eval])
        · simp only [hq5, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases h05 : p = 0 ∧ q = 5
          · simp only [h05, decide_true, Bool.and_self, ↓reduceIte]; exact evalW_wPosBits x idx (.const 4)
          · have h05B : (decide (p = 0) && decide (q = 5)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
            simp only [h05, h05B, Bool.false_eq_true, ↓reduceIte]; exact hNegM
      · simp only [hp5, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases hpZ : p = 5
        · simp only [hpZ, decide_true, ↓reduceIte]; unfold wZBranchP wValZ
          simp only [evalW, evalB, eval_wQFreeXYB, PolyNatBool.eval, PolyNatExpr.eval,
            wQExpr, wNExpr, List.getD_cons_zero, hXeq, hQeq]
          by_cases hq0 : q = 0
          · simp only [hq0, decide_true, ↓reduceIte]
            have h1 := evalW_wPosBits x idx (.sub (.mul (.const 2) .inputLen) (.const 1))
            simp only [PolyNatExpr.eval, hXeq] at h1; rwa [show ((2 * X - 1 : ℕ) : ℤ) = 2 * (X : ℤ) - 1 by omega] at h1
          · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases hqcl : 6 + 5 * X ≤ q ∧ q < 6 + 6 * X
            · simp only [hqcl, show ¬(q < 6 + 5 * X) by omega, decide_false, decide_true,
                Bool.not_false, Bool.and_self, ↓reduceIte]; exact evalW_wPosBits x idx (.const 2)
            · simp only [hqcl, hRangeF _ _ _ hqcl, Bool.false_eq_true, ↓reduceIte]; by_cases hxy : isFreeXY X q
              · simp only [hxy, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 0)
              · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hNegM
        · simp only [hpZ, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases hpX : 6 ≤ p ∧ p < 6 + 3 * X
          · simp only [hpX, show ¬(p < 6) by omega, decide_false, decide_true,
              Bool.not_false, Bool.and_self, ↓reduceIte]; unfold wXBranchP
            simp only [evalW, evalB, eval_wQFreeXYB, PolyNatBool.eval, PolyNatExpr.eval,
              wPExpr, wQExpr, wNExpr, List.getD_cons_zero, hXeq, hPeq, hQeq]
            by_cases hr0 : (p - 6) % 3 = 0
            · simp only [hr0, decide_true, ↓reduceIte]; unfold wValXS
              by_cases hqtf : q = 6 + 3 * ((p - 6) / 3) + 1 ∨ q = 6 + 3 * ((p - 6) / 3) + 2
              · have hB : (decide (q = 6 + 3 * ((p - 6) / 3) + 1) ||
                    decide (q = 6 + 3 * ((p - 6) / 3) + 2)) = true := by rcases hqtf with h | h <;> simp [h]
                simp only [hqtf, hB, ↓reduceIte]; exact evalW_wPosBits x idx (.const 2)
              · have hB : (decide (q = 6 + 3 * ((p - 6) / 3) + 1) ||
                    decide (q = 6 + 3 * ((p - 6) / 3) + 2)) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
                simp only [hqtf, hB, Bool.false_eq_true, ↓reduceIte]; exact hNegM
            · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; unfold wValXTF
              by_cases hqs : q = 6 + 3 * ((p - 6) / 3)
              · simp only [hqs, decide_true, ↓reduceIte]; simpa [PolyNatExpr.eval, hXeq] using
                  evalW_wPosBits x idx (.add (.mul (.const 2) .inputLen) (.const 4))
              · simp only [hqs, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hqtw : q = 6 + 3 * ((p - 6) / 3) + (3 - (p - 6) % 3)
                · simp only [hqtw, decide_true, ↓reduceIte]; exact hNegM
                · simp only [hqtw, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hXYTail
          · simp only [hpX, hRangeF _ _ _ hpX, Bool.false_eq_true, ↓reduceIte]
            by_cases hpY : 6 + 3 * X ≤ p ∧ p < 6 + 5 * X
            · simp only [hpY, show ¬(p < 6 + 3 * X) by omega, decide_false, decide_true,
                Bool.not_false, Bool.and_self, ↓reduceIte]; unfold wYBranchP wValY
              simp only [evalW, evalB, eval_wQFreeXYB, PolyNatBool.eval, PolyNatExpr.eval,
                wPExpr, wQExpr, wNExpr, List.getD_cons_zero, hXeq, hPeq, hQeq]
              by_cases hqtw : q = 6 + 3 * X + 2 * ((p - (6 + 3 * X)) / 2) + (1 - (p - (6 + 3 * X)) % 2)
              · simp only [hqtw, decide_true, ↓reduceIte]; exact hNegM
              · simp only [hqtw, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hXYTail
            · have hpCL : 6 + 5 * X ≤ p ∧ p < 6 + 6 * X := by
                have : p < 6 * X + 6 := Nat.div_lt_of_lt_mul (by linarith); omega
              simp only [hpY, hRangeF _ _ _ hpY, Bool.false_eq_true, ↓reduceIte]
              simp only [hpCL, and_self, show ¬(p < 6 + 5 * X) by omega,
                decide_false, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
              unfold wCLBranchP wValCL; simp only [evalW, evalB_ltLenP, PolyNatExpr.eval, wPExpr, wNExpr, hevC,
                List.getD_cons_zero, List.length_replicate, hXeq, hPeq]
              set c := p - (6 + 5 * X); by_cases hcC : c < cntU.length
              · have hcC' : c < φ0.matrix.length := by dsimp [φ0]; rw [decodeMatrix_length]; exact hcC
                simp only [hcC, hcC', decide_true, ↓reduceDIte, ↓reduceIte]
                have hdm := decodeMatrix_getElem wU.length cntU.length mat c hcC
                have h0 := hlitEv c hcC 0 (by omega) (by omega); have h1 := hlitEv c hcC 1 (by omega) (by omega)
                have h2 := hlitEv c hcC 2 (by omega) (by omega)
                have hSL : ∀ k < 3, (((mat.drop (c * (3 * (wU.length + 1)))).take (3 * (wU.length + 1))).drop
                      (k * (wU.length + 1))).take (wU.length + 1) =
                    (mat.drop ((3 * c + k) * (wU.length + 1))).take (wU.length + 1) := fun k hk => by
                  have hkm : k * (wU.length + 1) ≤ 2 * (wU.length + 1) := Nat.mul_le_mul_right _ (by omega)
                  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
                    show c * (3 * (wU.length + 1)) + k * (wU.length + 1) = (3 * c + k) * (wU.length + 1) by ring]
                have hs0 : ((mat.drop (c * (3 * (wU.length + 1)))).take (3 * (wU.length + 1))).take (wU.length + 1) =
                    (mat.drop ((3 * c + 0) * (wU.length + 1))).take (wU.length + 1) := by simpa using hSL 0 (by omega)
                have hs1 : (((mat.drop (c * (3 * (wU.length + 1)))).take (3 * (wU.length + 1))).drop
                    (wU.length + 1)).take (wU.length + 1) =
                    (mat.drop ((3 * c + 1) * (wU.length + 1))).take (wU.length + 1) := by simpa using hSL 1 (by omega)
                have hs2 := hSL 2 (by omega)
                have hoorEq : evalB (.or (.or (wLitOorPosP 0) (wLitOorPosP 1)) (wLitOorPosP 2)) x [idx] =
                    cubeHasOutOfRangePos (φ0.blockLens 0) (φ0.blockLens 1) (φ0.matrix[c]'hcC') := by
                  simp only [evalB_or, h0.1, h1.1, h2.1, φ0, hdm, decodeClause3,
                    cubeHasOutOfRangePos, hs0, hs1, hs2]; rfl
                have hfalsEq : evalB (.or (.or (wLitFalsP 0) (wLitFalsP 1)) (wLitFalsP 2)) x [idx] =
                    cubeFalsifiedByPlayer X (φ0.blockLens 0) (φ0.blockLens 1) (φ0.matrix[c]'hcC') q := by
                  simp only [evalB_or, h0.2, h1.2, h2.2, φ0, hdm, decodeClause3,
                    cubeFalsifiedByPlayer, hs0, hs1, hs2]; rfl
                rw [hoorEq]
                by_cases hoor : cubeHasOutOfRangePos (φ0.blockLens 0) (φ0.blockLens 1) (φ0.matrix[c]'hcC') = true
                · simp only [hoor, ↓reduceIte]; exact hCLPos
                · simp only [hoor, Bool.false_eq_true, ↓reduceIte, evalB, eval_wQFreeXYCLB,
                    PolyNatBool.eval, PolyNatExpr.eval, wQExpr, wNExpr, List.getD_cons_zero, hXeq, hQeq]
                  by_cases hqz : q = 5
                  · simp only [hqz, decide_true, ↓reduceIte]
                    exact evalW_wNegBits x idx (.const 2) (by simp [PolyNatExpr.eval])
                  · simp only [hqz, decide_false, Bool.false_eq_true, ↓reduceIte, hfalsEq]; by_cases hcf :
                        cubeFalsifiedByPlayer X (φ0.blockLens 0) (φ0.blockLens 1) (φ0.matrix[c]'hcC') q = true
                    · simp only [hcf, ↓reduceIte]; exact evalW_wPosBits x idx (.const 3)
                    · simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                      by_cases hxy : isFreeXY X q ∨ (6 + 5 * X ≤ q ∧ q < 6 + 6 * X)
                      · simp only [hxy, decide_true, ↓reduceIte]; exact evalW_wPosBits x idx (.const 0)
                      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hNegM
              · have hcC' : ¬ (c < φ0.matrix.length) := by dsimp [φ0]; rw [decodeMatrix_length]; exact hcC
                simp only [hcC, hcC', decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; exact hCLPos
  unfold woegingerReduceProg encodeASHGTable woegingerTable
  simp only [evalW, hvalid, ↓reduceIte, evalW_pair, wNExpr, wWExpr, PolyNatExpr.eval, List.flatMap_map]
  congr 1; refine List.flatMap_congr fun idx hidx => ?_; rw [hEntry idx (List.mem_range.mp hidx)]
  have hb := woegingerVal_abs_lt x.length φ0 (idx / (6 * x.length + 6)) (idx % (6 * x.length + 6))
  have hs := encodeSignedWeight_spec hb.1 hb.2; exact fixWidth_eq_of_length (by simp [hs.1, hs.2.1]; omega)
/-- **Woeginger (2013) Many-One Reduction:** `QBF₂ ≤_m^p ASHGCoreExistLang` via `woegingerReduceProg`. -/
theorem qbf2_polyTimeReducible_ashgCoreExist : PolyTimeReducible (QBFkLang 2) ASHGCoreExistLang := by
  refine ⟨⟨woegingerReduceProg⟩, fun x => ?_⟩; change QBFkLang 2 x = ASHGCoreExistLang (evalW woegingerReduceProg x [])
  by_cases hv : evalB qbf2ValidNonEmptyP x [] = true
  · obtain ⟨φ, hdec, hCpos⟩ := (decodeQBFk2_valid_iff x).mp hv
    obtain ⟨hred, hX, hm0, hm1, hC⟩ := evalW_woegingerReduceProg_valid hdec hCpos
    rw [hred, Bool.eq_iff_iff, ashgCoreExistLang_iff, QBFkLang, hdec]; constructor
    · intro heval; obtain ⟨P, hCore⟩ := (woegingerASHG_core_iff hX hm0 hm1 hC).mpr heval
      exact ⟨woegingerTable x.length φ, decodeASHGTable_encodeASHGTable (woegingerTable_wellEncoded x.length φ),
        P, by rwa [woegingerTable_toASHG]⟩
    · rintro ⟨t, htdec, P, hCore⟩; rw [decodeASHGTable_encodeASHGTable (woegingerTable_wellEncoded x.length φ)] at htdec
      injection htdec with ht; subst ht; rw [woegingerTable_toASHG] at hCore
      exact (woegingerASHG_core_iff hX hm0 hm1 hC).mp ⟨P, hCore⟩
  · have hfv : evalB qbf2ValidNonEmptyP x [] = false := Bool.eq_false_iff.mpr hv
    have hred : evalW woegingerReduceProg x [] = c5EmptyCoreASHGWord := by simp [woegingerReduceProg, evalW, hfv]
    rw [hred, c5EmptyCoreASHGWord_not_in_lang]; unfold QBFkLang
    cases hdec : decodeQBFk 2 x with
    | none => rfl
    | some φ =>
      have hC0 : φ.matrix.length = 0 := by by_contra hne; exact hv ((decodeQBFk2_valid_iff x).mpr ⟨φ, hdec, by omega⟩)
      have hnil : φ.matrix = [] := List.eq_nil_of_length_eq_zero hC0; rw [Bool.eq_false_iff]; intro ht
      obtain ⟨a, _, hb⟩ := (evalQBFk_two_iff φ).mp ht; have h0 := hb (List.replicate (φ.blockLens 1) false) (by simp)
      simp [hnil, evalDNF3] at h0
/-- **Woeginger (2013) Flagship (`woeginger13_ashg_core_sigma2_complete`):** `ASHGCoreExistLang` is `Σ₂ᵖ`-complete
(`InQuantSigma 2`), anchored on `wrathall76_qbfk_complete_for_all_k 2`. -/
theorem woeginger13_ashg_core_sigma2_complete : InQuantSigma 2 ASHGCoreExistLang ∧
    ∀ L : Lang, InQuantSigma 2 L → PolyTimeReducible L ASHGCoreExistLang :=
  ⟨ashgCoreExist_in_sigma2, fun L hL =>
    polyTimeReducible_trans ((wrathall76_qbfk_complete_for_all_k 2 (by omega)).1.2 L hL)
      qbf2_polyTimeReducible_ashgCoreExist⟩
/-- **Woeginger (2013) × Stockmeyer (1976) Bridge:** pairs `Σ₂ᵖ`-completeness of ASHG core stability with
`stockmeyer76_theorem_4_1_sigma 2`, `stockmeyer76_theorem_3_2_collapses`, and `ph_subset_inPSPACE`. -/
theorem woeginger13_stockmeyer76_ph_and_pspace_bridge : (InQuantSigma 2 ASHGCoreExistLang ∧
      ∀ L : Lang, InQuantSigma 2 L → PolyTimeReducible L ASHGCoreExistLang) ∧
    (∀ L, PNP.Stockmeyer76ThreeWayPHCore.InSigmaP 2 L ↔ PNP.Stockmeyer76CollapseAndPSpaceCore.BoundedQuant 2 true L) ∧
    (type_of% PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_3_2_collapses) ∧
    (∀ L, PNP.Stockmeyer76ThreeWayPHCore.InPH L → PNP.Stockmeyer76CollapseAndPSpaceCore.InPSPACE L) :=
  ⟨woeginger13_ashg_core_sigma2_complete, PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_4_1_sigma 2,
   PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_3_2_collapses,
   fun _ hL => PNP.Stockmeyer76CollapseAndPSpaceCore.ph_subset_inPSPACE hL⟩
/-- **Module Synthesis (`additive_hedonic_pls_and_sigma2p_synthesis`):** bundles Gairing–Savani (2019) `PLS`/`T¹₂`
bridge with Woeginger (2013) `Σ₂ᵖ`-completeness of ASHG core stability and the `Stockmeyer76` bridge. -/
theorem additive_hedonic_pls_and_sigma2p_synthesis : (∀ {n : ℕ} (G : WeightedGraph n) (c : Fin n → Bool),
      IsLocalMaxCut G c ↔ IsNashStable (maxCutToSymASHG G).toHedonicGame (cutToPartition c)) ∧
    (∀ {n : ℕ} (G : WeightedGraph n) (P : CoalitionPartition (n + 2)),
      IsNashStable (maxCutToSymASHG G).toHedonicGame P → IsLocalMaxCut G (partitionToCut P)) ∧
    (type_of% gs19_nonneg_weights_trivial_o1_ns) ∧ (type_of% gs19_symASHG_t12_pls_bridge) ∧
    (type_of% woeginger13_ashg_core_sigma2_complete) ∧ (type_of% woeginger13_stockmeyer76_ph_and_pspace_bridge) :=
  ⟨fun G c => gs19_maxCut_iff_symASHG_nashStable G c, fun G P hNS => gs19_nashStable_proj_localMaxCut G P hNS,
   gs19_nonneg_weights_trivial_o1_ns, gs19_symASHG_t12_pls_bridge,
   woeginger13_ashg_core_sigma2_complete, woeginger13_stockmeyer76_ph_and_pspace_bridge⟩
end PNP.AdditiveHedonicPLSAndSigma2PCore
