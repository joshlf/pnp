/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CMSApproximateRankUpperBound
import PNP.RandomizedQueryAndCommCore
import PNP.DeterministicQueryLiftingCore
import PNP.MNSW98RoundEliminationCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# `Ω(m)` Randomized CC, `2^{Ω(m)}` `rk⁺_{1/3}`, & Refutation of the Log-Approximate-Rank Conjecture

This module completes the exponential refutation of Lee and Shraibman's Log-Approximate-Rank
Conjecture (*Found. Trends Theor. Comput. Sci.* 3(4):263–399, 2009, `doi:10.1561/0400000040`)
proved by Arkadev Chattopadhyay, Nikhil S. Mande, and Suhail Sherif (*STOC 2019*, pp. 443–453,
`doi:10.1145/3313276.3316353`; *J. ACM* 67(4):23, 2020, `doi:10.1145/3396695`).

## Main Results

1. **Finite-Space Shearer's Inequality (`shearer_ineq`):**
   - Defines marginal distributions `marg p S` and subset Shannon entropy `subEntropy p S` (in
     nats), proves exact telescoping chain rule (`subEntropy_eq_sum_cond`), proves submodularity /
     conditioning-reduces-entropy (`condBitEntropy_mono`) directly from sharp Pinsker nonnegativity
     of KL divergence (`MNSW98RoundEliminationCore.pinsker_ineq`), and deduces Shearer's inequality
     `(r : ℝ) * subEntropy p Finset.univ ≤ ∑ v, subEntropy p (F v)`.
2. **Exponential Corruption Bound for `Sink_m ◦ XOR` (`sinkXOR_rectangle_corruption`):**
   - Applies Shearer's inequality (`r = 2`, since every tournament edge belongs to exactly two
     vertex stars) together with sharp Pinsker (`2 · TV² ≤ KL`) and a direct TV-to-collision lower
     bound (`tvDist_collision_lb`) to prove that for every `m ≥ 10` and every combinatorial
     rectangle `A × B`:
     `rectMass (sinkZeroDist m) A B ≤ (9 / 5) · rectMass (sinkOneDist m) A B + (10 / 9) · 2^{-⌊m / 262144⌋}`.
3. **Unconditional `Ω(m)` Randomized Communication Lower Bound (`sinkXOR_randCC_lb`):**
   - Combines `sinkXOR_rectangle_corruption` with Yao's minimax principle
     (`RandomizedQueryAndCommCore.minimax_randCC_iff_distCC`) and deterministic protocol rectangle
     partitions (`DeterministicQueryLiftingCore.detComm_to_rectPartition`) to prove unconditionally:
     `HasRandCCCost (sinkXORFn m) (1 / 3) c → m ≤ 262144 * (c + 6)` (and identically for
     `noSinkXORFn m`).
4. **Layer-Cake Decomposition & `2^{Ω(m)}` Approximate Nonnegative Rank Lower Bound
   (`noSinkXOR_approxNonnegRank_lb`):**
   - Proves a finite nonnegative peel-off layer-cake decomposition (`layerCake_nonneg_rank_one`)
     lifting any rectangle corruption bound to every nonnegative rank-`1` matrix `u · vᵀ`, yielding
     `HasApproxNonnegRankLe (noSinkXORMatrix m) (1 / 3) r → 2 ^ (m / 262144) ≤ 23 * r` for `m ≥ 10`.
5. **Exponential Refutation of Lee–Shraibman's Log-Approximate-Rank Conjecture:**
   - Combines `cms_sinkXOR_approxRank_le_explicit` (`rk_{1/3} ≤ 168 · m⁴`) with `sinkXOR_randCC_lb`
     (`R^{cc}_{1/3} = Ω(m)`) to establish `R^{cc}_{1/3}(Sink_m ◦ XOR) = Ω((rk_{1/3})^{1/4})`,
     `sinkXOR_superpolylog_approxRank_separation`, `not_logApproxRankConjecture`, and
     `not_realLogApproxRankConjecture`, together with the exponential `rk⁺_{1/3}` vs. `rk_{1/3}`
     separation on `¬(Sink_m ◦ XOR)` (`exp_approxNonnegRank_vs_approxRank_separation`).

## References

- Arkadev Chattopadhyay, Nikhil S. Mande, and Suhail Sherif (2019 / 2020), *The Log-Approximate-Rank
  Conjecture is False*, *STOC 2019*, pp. 443–453, `doi:10.1145/3313276.3316353`; *J. ACM*
  67(4):23:1–23:28 (2020), `doi:10.1145/3396695`.
- Troy Lee and Adi Shraibman (2009), *Lower Bounds in Communication Complexity*, *Found. Trends
  Theor. Comput. Sci.* 3(4):263–399, `doi:10.1561/0400000040`.
-/

namespace PNP.SinkXORRandomizedCommLBTheorem

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore (vecXor)
open PNP.SinkXORFourierApproxCore
  (edgeFin edgeFin_injective exists_edgeFin_eq otherVertex otherVertex_ne otherVertex_injective
    exists_otherVertex_eq incEdge incEdge_injective incTarget incShiftVec vertexSink
    vertexSink_mutually_exclusive sinkFn sink_eq_sum_vertexSink sinkXORFn noSinkXORFn
    sinkXORMatrix noSinkXORMatrix choose_two_eq uEdgeFin uEdgeFin_congr uEdgeFin_symm
    uEdgeFin_eq_iff)
open PNP.CMSApproximateRankUpperBound
  (approxRank HasApproxNonnegRankLe approxNonnegRank cms_sinkXOR_approxRank_le_explicit
    cms_noSinkXOR_approxRank_le_poly commMatrix_sinkXORFn_eq commMatrix_noSinkXORFn_eq
    cms_sinkXOR_approxNonnegRank_le_poly)
open PNP.DeterministicQueryLiftingCore
  (DetCommProtocol MonoRect MonoRectPartition detComm_to_rectPartition
    rectPartition_le_two_pow_ccCost)
open PNP.RandomizedQueryAndCommCore
  (InputDist HasRandCCCost HasDistCCCost detCommDistErr minimax_randCC_iff_distCC)
open PNP.MNSW98RoundEliminationCore (IsDist tvDist klDiv entropy pinsker_ineq tvDist_nonneg)
open PNP.ConicalJuntaAndNonnegRankCore (commMatrix HasNonnegRank)

/-! ## Section 1: Marginal Entropy, Conditioning Monotonicity, & Shearer's Inequality -/

/-- Restriction of a bit vector `x : Assignment N` to a coordinate subset `S : Finset (Fin N)`. -/
def restrictAssign {N : Nat} (S : Finset (Fin N)) (x : Assignment N) : (S → Bool) :=
  fun i => x i.1

/-- Marginal distribution of `p : Assignment N → ℝ` on a coordinate subset `S : Finset (Fin N)`. -/
noncomputable def marg {N : Nat} (p : Assignment N → ℝ) (S : Finset (Fin N)) :
    (S → Bool) → ℝ := by
  classical
  exact fun a => ∑ x ∈ Finset.univ.filter (fun x : Assignment N => restrictAssign S x = a), p x

/-- The marginal `marg p S` of a probability distribution `p` is itself a probability distribution. -/
theorem isDist_marg {N : Nat} {p : Assignment N → ℝ} (hp : IsDist p) (S : Finset (Fin N)) :
    IsDist (marg p S) := by
  classical
  refine ⟨fun a => Finset.sum_nonneg fun x _ => hp.nonneg x, ?_⟩
  unfold marg
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := restrictAssign S) (fun x _ => Finset.mem_univ (restrictAssign S x))]
  exact hp.sum_eq_one

/-- Subset Shannon entropy `H(X_S)` (in nats) of `p : Assignment N → ℝ`. -/
noncomputable def subEntropy {N : Nat} (p : Assignment N → ℝ) (S : Finset (Fin N)) : ℝ :=
  entropy (marg p S)

/-- Empty-subset entropy is `0`. -/
theorem subEntropy_empty {N : Nat} {p : Assignment N → ℝ} (hp : IsDist p) :
    subEntropy p ∅ = 0 := by
  classical
  unfold subEntropy entropy
  let a0 : (∅ : Finset (Fin N)) → Bool := fun i => absurd i.2 (Finset.notMem_empty i.1)
  have huniq : ∀ a : (∅ : Finset (Fin N)) → Bool, a = a0 := fun a =>
    funext fun i => absurd i.2 (Finset.notMem_empty i.1)
  rw [Finset.sum_eq_single a0]
  · have h1 : marg p ∅ a0 = 1 := by
      have htot := (isDist_marg hp ∅).sum_eq_one
      rw [Finset.sum_eq_single a0] at htot
      · exact htot
      · intro b _ hb; exact absurd (huniq b) hb
      · intro hm; exact absurd (Finset.mem_univ a0) hm
    rw [h1]
    simp [Real.negMulLog]
  · intro b _ hb; exact absurd (huniq b) hb
  · intro hm; exact absurd (Finset.mem_univ a0) hm

/-- Full-subset entropy `subEntropy p Finset.univ` equals `entropy p`. -/
theorem subEntropy_univ {N : Nat} (p : Assignment N → ℝ) :
    subEntropy p Finset.univ = entropy p := by
  classical
  unfold subEntropy entropy
  let e : (↥(Finset.univ : Finset (Fin N)) → Bool) ≃ Assignment N :=
    { toFun := fun a i => a ⟨i, Finset.mem_univ i⟩
      invFun := fun x i => x i.1
      left_inv := fun a => by funext ⟨i, hi⟩; rfl
      right_inv := fun x => rfl }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  congr 1
  unfold marg
  rw [Finset.sum_eq_single (e a)]
  · intro x hx hne
    exfalso
    apply hne
    have hrest : restrictAssign Finset.univ x = a := (Finset.mem_filter.mp hx).2
    funext i
    exact congrFun hrest ⟨i, Finset.mem_univ i⟩
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    funext ⟨i, hi⟩
    rfl

/-- Marginal fiber identity: if `S ⊆ T`, summing `marg p T` over extensions of `c : S → Bool`
recovers `marg p S c`. -/
theorem sum_marg_fiber {N : Nat} (p : Assignment N → ℝ) {S T : Finset (Fin N)} (hST : S ⊆ T)
    (c : S → Bool) :
    (∑ a ∈ Finset.univ.filter (fun a : T → Bool => (fun i : S => a ⟨i.1, hST i.2⟩) = c),
      marg p T a) = marg p S c := by
  classical
  unfold marg
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun a : T → Bool => (fun i : S => a ⟨i.1, hST i.2⟩) = c))
      (fun a : T → Bool => Finset.univ.filter fun x : Assignment N => restrictAssign T x = a) := by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    exact ⟨restrictAssign T x, hx, rfl⟩

/-- Reindexing equivalence `(↥(insert e S) → Bool) ≃ (S → Bool) × Bool` for `e ∉ S`. -/
def insertBoolEquiv {N : Nat} {S : Finset (Fin N)} {e : Fin N} (he : e ∉ S) :
    (↥(insert e S) → Bool) ≃ (S → Bool) × Bool where
  toFun f := (fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩, f ⟨e, Finset.mem_insert_self e S⟩)
  invFun ab := fun i =>
    if h : i.1 = e then ab.2 else ab.1 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv f := by
    funext ⟨i, hi⟩
    by_cases h : i = e
    · subst h; simp
    · simp [h]
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    ext i
    · have hne : i.1 ≠ e := fun h => he (h ▸ i.2)
      simp [hne]
    · simp

/-- Exact marginal identity for `insert e S`: summing `marg p (insert e S)` over the bit at `e`
recovers `marg p S`. -/
theorem sum_marg_insert_bit {N : Nat} (p : Assignment N → ℝ)
    {S : Finset (Fin N)} {e : Fin N} (he : e ∉ S) (a : S → Bool) :
    (∑ b : Bool, marg p (insert e S) ((insertBoolEquiv he).symm (a, b))) = marg p S a := by
  classical
  have hsub : S ⊆ insert e S := Finset.subset_insert e S
  rw [← sum_marg_fiber p hsub a]
  let φ : Bool → (↥(insert e S) → Bool) := fun b => (insertBoolEquiv he).symm (a, b)
  refine Finset.sum_bij (fun b _ => φ b) ?_ ?_ ?_ ?_
  · intro b _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    funext i
    have hne : i.1 ≠ e := fun h => he (h ▸ i.2)
    simp [φ, insertBoolEquiv, hne]
  · intro b₁ _ b₂ _ heq
    have h := congrFun heq ⟨e, Finset.mem_insert_self e S⟩
    simpa [φ, insertBoolEquiv] using h
  · intro f hf
    have hfa := (Finset.mem_filter.mp hf).2
    refine ⟨f ⟨e, Finset.mem_insert_self e S⟩, Finset.mem_univ _, ?_⟩
    funext ⟨i, hi⟩
    by_cases hie : i = e
    · subst hie; simp [φ, insertBoolEquiv]
    · have hval : φ (f ⟨e, Finset.mem_insert_self e S⟩) ⟨i, hi⟩ =
          a ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩ := by
        simp [φ, insertBoolEquiv, hie]
      rw [hval]
      exact (congrFun hfa ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩).symm
  · intro _ _; rfl

/-- **Conditioning Reduces Entropy (`condBitEntropy_mono`):**
For any distribution `p`, subsets `S ⊆ T`, and coordinate `e ∉ T`,
`H(X_e | X_T) ≤ H(X_e | X_S)`, proved directly via nonnegativity of KL divergence
(`pinsker_ineq`). -/
theorem condBitEntropy_mono {N : Nat} {p : Assignment N → ℝ} (hp : IsDist p)
    {S T : Finset (Fin N)} (hST : S ⊆ T) {e : Fin N} (heT : e ∉ T) :
    subEntropy p (insert e T) - subEntropy p T ≤
      subEntropy p (insert e S) - subEntropy p S := by
  classical
  have heS : e ∉ S := fun h => heT (hST h)
  let π : (T → Bool) → (S → Bool) := fun a i => a ⟨i.1, hST i.2⟩
  let qT : (T → Bool) × Bool → ℝ := fun ab => marg p (insert e T) ((insertBoolEquiv heT).symm ab)
  let pT : (T → Bool) → ℝ := marg p T
  let qS : (S → Bool) × Bool → ℝ := fun cb => marg p (insert e S) ((insertBoolEquiv heS).symm cb)
  let pS : (S → Bool) → ℝ := marg p S
  let Q : (T → Bool) × Bool → ℝ := fun ab =>
    if pS (π ab.1) = 0 then 0 else pT ab.1 * qS (π ab.1, ab.2) / pS (π ab.1)
  have hpT_dist : IsDist pT := isDist_marg hp T
  have hpS_dist : IsDist pS := isDist_marg hp S
  have hqT_dist : IsDist qT := by
    have hm := isDist_marg hp (insert e T)
    refine ⟨fun ab => hm.nonneg _, ?_⟩
    exact (Fintype.sum_equiv (insertBoolEquiv heT).symm _ _ fun _ => rfl).trans hm.sum_eq_one
  have hqS_nn : ∀ cb, 0 ≤ qS cb := fun cb => (isDist_marg hp (insert e S)).nonneg _
  have hsum_qT : ∀ a : T → Bool, (∑ b : Bool, qT (a, b)) = pT a :=
    fun a => sum_marg_insert_bit p heT a
  have hsum_qS : ∀ c : S → Bool, (∑ b : Bool, qS (c, b)) = pS c :=
    fun c => sum_marg_insert_bit p heS c
  have hsum_pT_fiber : ∀ c : S → Bool,
      (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c), pT a) = pS c :=
    fun c => sum_marg_fiber p hST c
  have hsum_qT_fiber : ∀ c : S → Bool, ∀ b : Bool,
      (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c), qT (a, b)) = qS (c, b) := by
    intro c b
    have hsub : insert e S ⊆ insert e T := Finset.insert_subset_insert e hST
    have hfib := sum_marg_fiber p hsub ((insertBoolEquiv heS).symm (c, b))
    change (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c), qT (a, b)) =
      marg p (insert e S) ((insertBoolEquiv heS).symm (c, b))
    rw [← hfib]
    refine Finset.sum_bij (fun a _ => (insertBoolEquiv heT).symm (a, b)) ?_ ?_ ?_ ?_
    · intro a ha
      have hπa : π a = c := (Finset.mem_filter.mp ha).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext ⟨i, hi⟩
      by_cases hie : i = e
      · subst hie; simp [insertBoolEquiv]
      · have h1 : (insertBoolEquiv heT).symm (a, b) ⟨i, Finset.insert_subset_insert e hST hi⟩ =
            a ⟨i, hST ((Finset.mem_insert.mp hi).resolve_left hie)⟩ := by
          simp [insertBoolEquiv, hie]
        have h2 : (insertBoolEquiv heS).symm (c, b) ⟨i, hi⟩ =
            c ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩ := by
          simp [insertBoolEquiv, hie]
        rw [h1, h2]
        exact congrFun hπa ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩
    · intro a₁ _ a₂ _ heq
      funext i
      have hne : i.1 ≠ e := fun h => heT (h ▸ i.2)
      have h := congrFun heq ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      simpa [insertBoolEquiv, hne] using h
    · intro f hf
      have hfc := (Finset.mem_filter.mp hf).2
      have hfe : f ⟨e, Finset.mem_insert_self e T⟩ = b := by
        have h := congrFun hfc ⟨e, Finset.mem_insert_self e S⟩
        simpa [insertBoolEquiv] using h
      refine ⟨fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        have hne : i.1 ≠ e := fun h => heS (h ▸ i.2)
        have h := congrFun hfc ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        simpa [π, insertBoolEquiv, hne] using h
      · funext ⟨i, hi⟩
        by_cases hie : i = e
        · subst hie; simp [insertBoolEquiv, hfe]
        · simp [insertBoolEquiv, hie]
    · intro _ _; rfl
  have hpT_le_pS : ∀ a : T → Bool, pT a ≤ pS (π a) := by
    intro a
    rw [← hsum_pT_fiber (π a)]
    exact Finset.single_le_sum (f := pT) (fun a' _ => hpT_dist.nonneg a')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
  have hqT_le_qS : ∀ a : T → Bool, ∀ b : Bool, qT (a, b) ≤ qS (π a, b) := by
    intro a b
    rw [← hsum_qT_fiber (π a) b]
    exact Finset.single_le_sum (f := fun a' => qT (a', b)) (fun a' _ => hqT_dist.nonneg (a', b))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
  have hqT_le_pT : ∀ a : T → Bool, ∀ b : Bool, qT (a, b) ≤ pT a := by
    intro a b
    rw [← hsum_qT a]
    exact Finset.single_le_sum (f := fun b' => qT (a, b'))
      (fun b' _ => hqT_dist.nonneg (a, b')) (Finset.mem_univ b)
  have hQ_dist : IsDist Q := by
    refine ⟨fun ab => ?_, ?_⟩
    · dsimp only [Q]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hpT_dist.nonneg ab.1) (hqS_nn _)) (hpS_dist.nonneg _)
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ a : T → Bool, (∑ b : Bool, Q (a, b)) = pT a := by
        intro a
        dsimp only [Q]
        by_cases h0 : pS (π a) = 0
        · simp only [h0, ite_true, Finset.sum_const_zero]
          have hle := hpT_le_pS a
          have hnn := hpT_dist.nonneg a
          linarith
        · simp only [h0, ite_false]
          have hpull : (∑ b : Bool, pT a * qS (π a, b) / pS (π a)) =
              pT a / pS (π a) * ∑ b : Bool, qS (π a, b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hpull, hsum_qS (π a)]
          field_simp [h0]
      simp_rw [hinner]
      exact hpT_dist.sum_eq_one
  have hQ_ac : ∀ ab : (T → Bool) × Bool, 0 < qT ab → 0 < Q ab := by
    rintro ⟨a, b⟩ hpos
    have hpT_pos : 0 < pT a := lt_of_lt_of_le hpos (hqT_le_pT a b)
    have hqS_pos : 0 < qS (π a, b) := lt_of_lt_of_le hpos (hqT_le_qS a b)
    have hpS_pos : 0 < pS (π a) := lt_of_lt_of_le hpT_pos (hpT_le_pS a)
    dsimp only [Q]
    simp only [hpS_pos.ne', ite_false]
    exact div_pos (mul_pos hpT_pos hqS_pos) hpS_pos
  have hkl_nn : 0 ≤ klDiv qT Q := by
    have hpin := pinsker_ineq hqT_dist hQ_dist hQ_ac
    have hsq : 0 ≤ 2 * tvDist qT Q ^ 2 := by positivity
    linarith
  have hkl_eq : klDiv qT Q =
      (subEntropy p (insert e S) - subEntropy p S) -
      (subEntropy p (insert e T) - subEntropy p T) := by
    have hterm : ∀ ab : (T → Bool) × Bool,
        qT ab * Real.log (qT ab / Q ab) =
          -Real.negMulLog (qT ab) - qT ab * Real.log (pT ab.1) -
          qT ab * Real.log (qS (π ab.1, ab.2)) + qT ab * Real.log (pS (π ab.1)) := by
      rintro ⟨a, b⟩
      rcases (hqT_dist.nonneg (a, b)).eq_or_lt with h0 | hpos
      · rw [← h0]; simp [Real.negMulLog]
      · have hpT_pos : 0 < pT a := lt_of_lt_of_le hpos (hqT_le_pT a b)
        have hqS_pos : 0 < qS (π a, b) := lt_of_lt_of_le hpos (hqT_le_qS a b)
        have hpS_pos : 0 < pS (π a) := lt_of_lt_of_le hpT_pos (hpT_le_pS a)
        have hQ_eq : Q (a, b) = pT a * qS (π a, b) / pS (π a) := by
          dsimp only [Q]; simp [hpS_pos.ne']
        rw [hQ_eq]
        have hdiv : qT (a, b) / (pT a * qS (π a, b) / pS (π a)) =
            (qT (a, b) * pS (π a)) / (pT a * qS (π a, b)) := by
          field_simp [hpT_pos.ne', hqS_pos.ne', hpS_pos.ne']
        rw [hdiv, Real.log_div (mul_pos hpos hpS_pos).ne' (mul_pos hpT_pos hqS_pos).ne',
          Real.log_mul hpos.ne' hpS_pos.ne', Real.log_mul hpT_pos.ne' hqS_pos.ne']
        simp only [Real.negMulLog]
        ring
    unfold klDiv
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ ab : (T → Bool) × Bool, -Real.negMulLog (qT ab)) = -subEntropy p (insert e T) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      unfold subEntropy entropy
      exact Fintype.sum_equiv (insertBoolEquiv heT).symm _ _ fun _ => rfl
    have h2 : (∑ ab : (T → Bool) × Bool, qT ab * Real.log (pT ab.1)) = -subEntropy p T := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : T → Bool,
          (∑ b : Bool, qT (a, b) * Real.log (pT a)) = -Real.negMulLog (pT a) := by
        intro a
        rw [← Finset.sum_mul, hsum_qT a]
        simp [Real.negMulLog]
      simp_rw [hrow, Finset.sum_neg_distrib]
      rfl
    have h3 : (∑ ab : (T → Bool) × Bool, qT ab * Real.log (qS (π ab.1, ab.2))) =
        -subEntropy p (insert e S) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hcol : ∀ b : Bool,
          (∑ a : T → Bool, qT (a, b) * Real.log (qS (π a, b))) =
          ∑ c : S → Bool, -Real.negMulLog (qS (c, b)) := by
        intro b
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun a _ => Finset.mem_univ (π a))]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hconst : (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c),
            qT (a, b) * Real.log (qS (π a, b))) =
            (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c), qT (a, b)) *
              Real.log (qS (c, b)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
        rw [hconst, hsum_qT_fiber c b]
        simp [Real.negMulLog]
      simp_rw [hcol, Finset.sum_neg_distrib]
      rw [← Finset.sum_neg_distrib]
      have hswap : (∑ b : Bool, ∑ c : S → Bool, Real.negMulLog (qS (c, b))) =
          ∑ cb : (S → Bool) × Bool, Real.negMulLog (qS cb) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_neg_distrib, hswap]
      congr 1
      unfold subEntropy entropy
      exact Fintype.sum_equiv (insertBoolEquiv heS).symm _ _ fun _ => rfl
    have h4 : (∑ ab : (T → Bool) × Bool, qT ab * Real.log (pS (π ab.1))) = -subEntropy p S := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : T → Bool,
          (∑ b : Bool, qT (a, b) * Real.log (pS (π a))) = pT a * Real.log (pS (π a)) := by
        intro a; rw [← Finset.sum_mul, hsum_qT a]
      simp_rw [hrow]
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun a _ => Finset.mem_univ (π a))]
      have hfib : ∀ c : S → Bool,
          (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c), pT a * Real.log (pS (π a))) =
          -Real.negMulLog (pS c) := by
        intro c
        have hconst : (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c),
            pT a * Real.log (pS (π a))) =
            (∑ a ∈ Finset.univ.filter (fun a : T → Bool => π a = c), pT a) *
              Real.log (pS c) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
        rw [hconst, hsum_pT_fiber c]
        simp [Real.negMulLog]
      simp_rw [hfib, Finset.sum_neg_distrib]
      rfl
    rw [h1, h2, h3, h4]
    ring
  linarith

/-- Strict prefix of `Fin N` before coordinate `e`: `{i : Fin N | i < e}`. -/
def finPrefix {N : Nat} (e : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => i < e

/-- Exact telescoping chain rule for subset entropy `subEntropy p S`:
`subEntropy p S = ∑ e ∈ S, (subEntropy p (insert e (S ∩ finPrefix e)) - subEntropy p (S ∩ finPrefix e))`. -/
theorem subEntropy_eq_sum_cond {N : Nat} {p : Assignment N → ℝ} (hp : IsDist p)
    (S : Finset (Fin N)) :
    subEntropy p S =
      ∑ e ∈ S, (subEntropy p (insert e (S ∩ finPrefix e)) -
        subEntropy p (S ∩ finPrefix e)) := by
  have haux : ∀ k ≤ N,
      subEntropy p (S.filter fun i : Fin N => i.val < k) =
        ∑ e ∈ S.filter (fun i : Fin N => i.val < k),
          (subEntropy p (insert e (S ∩ finPrefix e)) - subEntropy p (S ∩ finPrefix e)) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hemp : S.filter (fun i : Fin N => i.val < 0) = ∅ := by
          ext i; simp
        rw [hemp, subEntropy_empty hp, Finset.sum_empty]
    | succ k ih =>
        intro hk
        let e : Fin N := ⟨k, hk⟩
        have hprev : S.filter (fun i : Fin N => i.val < k) = S ∩ finPrefix e := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_inter, finPrefix, Finset.mem_univ, true_and]
          rfl
        by_cases heS : e ∈ S
        · have hnot : e ∉ S.filter (fun i : Fin N => i.val < k) := by
            simp [e]
          have hstep : S.filter (fun i : Fin N => i.val < k + 1) =
              insert e (S.filter fun i : Fin N => i.val < k) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert, e]
            constructor
            · rintro ⟨hiS, hilt⟩
              by_cases hik : i.val = k
              · left; exact Fin.ext hik
              · right; exact ⟨hiS, by omega⟩
            · rintro (rfl | ⟨hiS, hilt⟩)
              · exact ⟨heS, by change k < k + 1; omega⟩
              · exact ⟨hiS, by omega⟩
          rw [hstep, Finset.sum_insert hnot, ← ih (by omega), hprev]
          ring
        · have hstep : S.filter (fun i : Fin N => i.val < k + 1) =
              S.filter (fun i : Fin N => i.val < k) := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hiS, hilt⟩
              refine ⟨hiS, ?_⟩
              by_contra hge
              have hik : i = e := Fin.ext (by change i.val = k; omega)
              exact heS (hik ▸ hiS)
            · rintro ⟨hiS, hilt⟩
              exact ⟨hiS, by omega⟩
          rw [hstep]
          exact ih (by omega)
  have hall : S.filter (fun i : Fin N => i.val < N) = S := by
    ext i; simp
  simpa [hall] using haux N le_rfl

/-- **Finite-Space Shearer's Inequality (`shearer_ineq`):**
If every coordinate `e : Fin N` belongs to at least `r` subsets among `F 0, ..., F (m - 1)`,
then `(r : ℝ) * entropy p ≤ ∑ v : Fin m, subEntropy p (F v)`. -/
theorem shearer_ineq {N m r : Nat} {p : Assignment N → ℝ} (hp : IsDist p)
    (F : Fin m → Finset (Fin N))
    (hcov : ∀ e : Fin N, r ≤ (Finset.univ.filter fun v : Fin m => e ∈ F v).card) :
    (r : ℝ) * entropy p ≤ ∑ v : Fin m, subEntropy p (F v) := by
  let g : Fin N → ℝ := fun e =>
    subEntropy p (insert e (finPrefix e)) - subEntropy p (finPrefix e)
  have hg_nn : ∀ e : Fin N, 0 ≤ g e := by
    intro e
    have hne : e ∉ finPrefix e := by simp [finPrefix]
    have heq : subEntropy p (insert e (finPrefix e)) - subEntropy p (finPrefix e) =
        ∑ a : finPrefix e → Bool, ∑ b : Bool,
          let q := marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b))
          let m0 := marg p (finPrefix e) a
          if q = 0 then 0 else q * Real.log (m0 / q) := by
      classical
      have hsum_b : ∀ a : finPrefix e → Bool,
          (∑ b : Bool, marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b))) =
          marg p (finPrefix e) a := fun a => sum_marg_insert_bit p hne a
      have hLHS1 : subEntropy p (insert e (finPrefix e)) =
          ∑ a : finPrefix e → Bool, ∑ b : Bool,
            Real.negMulLog (marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b))) := by
        unfold subEntropy entropy
        rw [← Fintype.sum_prod_type (f := fun ab : (finPrefix e → Bool) × Bool =>
          Real.negMulLog (marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm ab)))]
        exact (Fintype.sum_equiv (insertBoolEquiv hne).symm _ _ fun _ => rfl).symm
      have hLHS2 : subEntropy p (finPrefix e) =
          ∑ a : finPrefix e → Bool, ∑ b : Bool,
            -(marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b)) *
              Real.log (marg p (finPrefix e) a)) := by
        unfold subEntropy entropy
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_b a]
        simp [Real.negMulLog]
      rw [hLHS1, hLHS2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      set q := marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b))
      set m0 := marg p (finPrefix e) a
      by_cases hq0 : q = 0
      · simp [hq0, Real.negMulLog]
      · have hq_pos : 0 < q := lt_of_le_of_ne ((isDist_marg hp _).nonneg _) (Ne.symm hq0)
        have hq_le : q ≤ m0 := by
          dsimp only [q, m0]
          rw [← hsum_b a]
          exact Finset.single_le_sum (f := fun b' =>
            marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b')))
            (fun b' _ => (isDist_marg hp _).nonneg _) (Finset.mem_univ b)
        have hm_pos : 0 < m0 := lt_of_lt_of_le hq_pos hq_le
        simp only [hq0, ite_false, Real.negMulLog]
        rw [Real.log_div hm_pos.ne' hq_pos.ne']
        ring
    rw [show g e = subEntropy p (insert e (finPrefix e)) - subEntropy p (finPrefix e) from rfl, heq]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    set q := marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b))
    set m0 := marg p (finPrefix e) a
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp only [hq0, ite_false]
      have hq_pos : 0 < q := lt_of_le_of_ne ((isDist_marg hp _).nonneg _) (Ne.symm hq0)
      have hq_le : q ≤ m0 := by
        dsimp only [q, m0]
        rw [← sum_marg_insert_bit p hne a]
        exact Finset.single_le_sum (f := fun b' =>
          marg p (insert e (finPrefix e)) ((insertBoolEquiv hne).symm (a, b')))
          (fun b' _ => (isDist_marg hp _).nonneg _) (Finset.mem_univ b)
      have h1 : 1 ≤ m0 / q := (one_le_div hq_pos).mpr hq_le
      exact mul_nonneg hq_pos.le (Real.log_nonneg h1)
  have hterm_ge : ∀ v : Fin m, (∑ e ∈ F v, g e) ≤ subEntropy p (F v) := by
    intro v
    rw [subEntropy_eq_sum_cond hp (F v)]
    refine Finset.sum_le_sum fun e _ => ?_
    have hne : e ∉ finPrefix e := by simp [finPrefix]
    exact condBitEntropy_mono hp Finset.inter_subset_right hne
  have hent_eq : entropy p = ∑ e : Fin N, g e := by
    rw [← subEntropy_univ p, subEntropy_eq_sum_cond hp Finset.univ]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [g]
  calc
    (r : ℝ) * entropy p
        = ∑ e : Fin N, (r : ℝ) * g e := by rw [hent_eq, Finset.mul_sum]
    _ ≤ ∑ e : Fin N, ((Finset.univ.filter fun v : Fin m => e ∈ F v).card : ℝ) * g e := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcov e) (hg_nn e)
    _ = ∑ e : Fin N, ∑ v : Fin m, if e ∈ F v then g e else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ v : Fin m, ∑ e : Fin N, if e ∈ F v then g e else 0 := Finset.sum_comm
    _ = ∑ v : Fin m, ∑ e ∈ F v, g e := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext e; simp
    _ ≤ ∑ v : Fin m, subEntropy p (F v) := Finset.sum_le_sum fun v _ => hterm_ge v

/-! ## Section 2: TV-to-Collision & Exponential Corruption Bound for `Sink_m ◦ XOR` -/

/-- Uniform distribution on a finite nonempty type `α`. -/
noncomputable def unifDist (α : Type) [Fintype α] : α → ℝ :=
  fun _ => (Fintype.card α : ℝ)⁻¹

/-- `unifDist α` is a probability distribution whenever `Nonempty α`. -/
theorem isDist_unifDist (α : Type) [Fintype α] [Nonempty α] : IsDist (unifDist α) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ => inv_nonneg.mpr hpos.le, ?_⟩
  unfold unifDist
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Exact KL divergence to the uniform distribution:
`klDiv p (unifDist α) = Real.log (Fintype.card α) - entropy p`. -/
theorem klDiv_unifDist {α : Type} [Fintype α] [Nonempty α] {p : α → ℝ} (hp : IsDist p) :
    klDiv p (unifDist α) = Real.log (Fintype.card α : ℝ) - entropy p := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ a : α,
      p a * Real.log (p a / unifDist α a) =
        p a * Real.log (Fintype.card α : ℝ) - Real.negMulLog (p a) := by
    intro a
    rcases (hp.nonneg a).eq_or_lt with h0 | hpa
    · rw [← h0]; simp [Real.negMulLog]
    · unfold unifDist
      rw [div_inv_eq_mul, Real.log_mul hpa.ne' hpos.ne']
      simp only [Real.negMulLog]; ring
  unfold klDiv entropy
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Uniform distribution on a nonempty `Finset` `A : Finset α`. -/
noncomputable def unifFinset {α : Type} [DecidableEq α] (A : Finset α) : α → ℝ :=
  fun x => if x ∈ A then (A.card : ℝ)⁻¹ else 0

/-- `unifFinset A` is a probability distribution whenever `A.Nonempty`. -/
theorem isDist_unifFinset {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    (hA : A.Nonempty) : IsDist (unifFinset A) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  refine ⟨fun x => by unfold unifFinset; split_ifs <;> positivity, ?_⟩
  unfold unifFinset
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun x : α => x ∈ A) = A := by ext x; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- Exact Shannon entropy of `unifFinset A`: `entropy (unifFinset A) = Real.log A.card`. -/
theorem entropy_unifFinset {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    (hA : A.Nonempty) : entropy (unifFinset A) = Real.log (A.card : ℝ) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  unfold entropy unifFinset
  have hsum : (∑ x : α, Real.negMulLog (if x ∈ A then (A.card : ℝ)⁻¹ else 0)) =
      ∑ x ∈ A, Real.negMulLog ((A.card : ℝ)⁻¹) := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x hx => by simp [hx]
    · intro x _ hx; simp [hx, Real.negMulLog]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  simp only [Real.negMulLog, Real.log_inv]
  field_simp [hpos.ne']

/-- **TV-to-Collision Lower Bound (`tvDist_collision_lb`):**
If `p` and `q` are distributions on a nonempty finite set `α` with
`tvDist p (unifDist α) + tvDist q (unifDist α) ≤ 1 / 100`, then
`7 / 10 ≤ (Fintype.card α : ℝ) * ∑ z : α, p z * q z`. -/
theorem tvDist_collision_lb {α : Type} [Fintype α] [Nonempty α] {p q : α → ℝ}
    (hp : IsDist p) (hq : IsDist q)
    (htv : tvDist p (unifDist α) + tvDist q (unifDist α) ≤ 1 / 100) :
    (7 / 10 : ℝ) ≤ (Fintype.card α : ℝ) * ∑ z : α, p z * q z := by
  classical
  let M : ℝ := (Fintype.card α : ℝ)
  let u : ℝ := M⁻¹
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hu_pos : 0 < u := inv_pos.mpr hM_pos
  let S : Finset α := Finset.univ.filter fun z => p z < (9 / 10 : ℝ) * u
  let T : Finset α := Finset.univ.filter fun z => q z < (9 / 10 : ℝ) * u
  have hS_bound : (S.card : ℝ) * ((1 / 10 : ℝ) * u) ≤ tvDist p (unifDist α) := by
    have h1 : (S.card : ℝ) * ((1 / 10 : ℝ) * u) ≤ ∑ z ∈ S, (u - p z) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z hz => ?_
      have hlt : p z < (9 / 10 : ℝ) * u := (Finset.mem_filter.mp hz).2
      linarith
    have h2 : ∑ z ∈ S, (u - p z) ≤ ∑ z : α, max (u - p z) 0 := by
      calc
        ∑ z ∈ S, (u - p z) ≤ ∑ z ∈ S, max (u - p z) 0 :=
          Finset.sum_le_sum fun z _ => le_max_left _ _
        _ ≤ ∑ z : α, max (u - p z) 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun z => le_max_right _ _
    have htv_eq : tvDist p (unifDist α) = ∑ z : α, max (u - p z) 0 := by
      rw [PNP.MNSW98RoundEliminationCore.tvDist_comm,
        PNP.MNSW98RoundEliminationCore.tvDist_eq_sum_pos (isDist_unifDist α) hp]
      rfl
    linarith
  have hT_bound : (T.card : ℝ) * ((1 / 10 : ℝ) * u) ≤ tvDist q (unifDist α) := by
    have h1 : (T.card : ℝ) * ((1 / 10 : ℝ) * u) ≤ ∑ z ∈ T, (u - q z) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z hz => ?_
      have hlt : q z < (9 / 10 : ℝ) * u := (Finset.mem_filter.mp hz).2
      linarith
    have h2 : ∑ z ∈ T, (u - q z) ≤ ∑ z : α, max (u - q z) 0 := by
      calc
        ∑ z ∈ T, (u - q z) ≤ ∑ z ∈ T, max (u - q z) 0 :=
          Finset.sum_le_sum fun z _ => le_max_left _ _
        _ ≤ ∑ z : α, max (u - q z) 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun z => le_max_right _ _
    have htv_eq : tvDist q (unifDist α) = ∑ z : α, max (u - q z) 0 := by
      rw [PNP.MNSW98RoundEliminationCore.tvDist_comm,
        PNP.MNSW98RoundEliminationCore.tvDist_eq_sum_pos (isDist_unifDist α) hq]
      rfl
    linarith
  let Good : Finset α := Finset.univ \ (S ∪ T)
  have hST_card : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S T
  have hST_frac : ((S ∪ T).card : ℝ) * u ≤ 1 / 10 := by
    have hadd : ((S.card : ℝ) + (T.card : ℝ)) * ((1 / 10 : ℝ) * u) ≤ 1 / 100 := by
      linarith
    have hle : ((S ∪ T).card : ℝ) * ((1 / 10 : ℝ) * u) ≤ 1 / 100 := by
      calc
        ((S ∪ T).card : ℝ) * ((1 / 10 : ℝ) * u)
            ≤ ((S.card : ℝ) + (T.card : ℝ)) * ((1 / 10 : ℝ) * u) := by
              gcongr
        _ ≤ 1 / 100 := hadd
    linarith
  have hGood_card : (9 / 10 : ℝ) * M ≤ (Good.card : ℝ) := by
    have hsub : (Good.card : ℝ) = M - ((S ∪ T).card : ℝ) := by
      dsimp only [Good, M]
      have hcard_sdiff : (Finset.univ \ (S ∪ T)).card = Fintype.card α - (S ∪ T).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rw [hcard_sdiff, Nat.cast_sub (Finset.card_le_univ _)]
    have hmul := mul_le_mul_of_nonneg_right hST_frac hM_pos.le
    have huM : u * M = 1 := inv_mul_cancel₀ hM_pos.ne'
    have hST_le : ((S ∪ T).card : ℝ) ≤ (1 / 10 : ℝ) * M := by
      have : ((S ∪ T).card : ℝ) * u * M = ((S ∪ T).card : ℝ) := by
        rw [mul_assoc, huM, mul_one]
      linarith
    linarith
  have hsum_ge : (Good.card : ℝ) * ((81 / 100 : ℝ) * u ^ 2) ≤ ∑ z : α, p z * q z := by
    calc
      (Good.card : ℝ) * ((81 / 100 : ℝ) * u ^ 2)
          = ∑ _z ∈ Good, ((81 / 100 : ℝ) * u ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Good, p z * q z := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hnotST : z ∉ S ∪ T := (Finset.mem_sdiff.mp hz).2
            have hnotS : z ∉ S := fun h => hnotST (Finset.mem_union_left T h)
            have hnotT : z ∉ T := fun h => hnotST (Finset.mem_union_right S h)
            have hpz : (9 / 10 : ℝ) * u ≤ p z := by
              by_contra hlt; push Not at hlt
              exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlt⟩)
            have hqz : (9 / 10 : ℝ) * u ≤ q z := by
              by_contra hlt; push Not at hlt
              exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlt⟩)
            have hprod : ((9 / 10 : ℝ) * u) * ((9 / 10 : ℝ) * u) ≤ p z * q z :=
              mul_le_mul hpz hqz (by positivity) (hp.nonneg z)
            linarith
      _ ≤ ∑ z : α, p z * q z :=
            Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (hp.nonneg z) (hq.nonneg z)
  have huM : M * u = 1 := mul_inv_cancel₀ hM_pos.ne'
  have hcalc : (7 / 10 : ℝ) ≤ M * ((Good.card : ℝ) * ((81 / 100 : ℝ) * u ^ 2)) := by
    have h1 : M * (((9 / 10 : ℝ) * M) * ((81 / 100 : ℝ) * u ^ 2)) = (729 / 1000 : ℝ) := by
      have : M * (M * u ^ 2) = (M * u) ^ 2 := by ring
      calc
        M * (((9 / 10 : ℝ) * M) * ((81 / 100 : ℝ) * u ^ 2))
            = (729 / 1000 : ℝ) * (M * (M * u ^ 2)) := by ring
        _ = (729 / 1000 : ℝ) * (M * u) ^ 2 := by rw [this]
        _ = (729 / 1000 : ℝ) := by rw [huM]; ring
    have h2 : M * (((9 / 10 : ℝ) * M) * ((81 / 100 : ℝ) * u ^ 2)) ≤
        M * ((Good.card : ℝ) * ((81 / 100 : ℝ) * u ^ 2)) := by
      gcongr
    linarith
  exact hcalc.trans (mul_le_mul_of_nonneg_left hsum_ge hM_pos.le)

/-- The star edge set `starSet m v : Finset (Fin (m.choose 2))` of vertex `v : Fin m`. -/
def starSet (m : Nat) (v : Fin m) : Finset (Fin (m.choose 2)) :=
  Finset.univ.image (incEdge m v)

/-- Every edge `e : Fin (m.choose 2)` belongs to exactly `2` vertex stars. -/
theorem card_stars_containing_edge (m : Nat) (e : Fin (m.choose 2)) :
    (Finset.univ.filter fun v : Fin m => e ∈ starSet m v).card = 2 := by
  obtain ⟨u, w, huw, hedge⟩ := exists_edgeFin_eq e
  have hne : u ≠ w := ne_of_lt huw
  have huEdge : uEdgeFin u w hne = e := by
    unfold uEdgeFin; simp only [huw, dite_true]; exact hedge
  have hfilt : (Finset.univ.filter fun v : Fin m => e ∈ starSet m v) = {u, w} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, starSet, Finset.mem_image]
    constructor
    · rintro ⟨r, hr⟩
      have hp : uEdgeFin (otherVertex m v r) v (otherVertex_ne m v r) = uEdgeFin u w hne :=
        Eq.trans hr huEdge.symm
      rcases (uEdgeFin_eq_iff (otherVertex_ne m v r) hne).mp hp with ⟨_, hvw⟩ | ⟨_, hvu⟩
      · exact Or.inr hvw
      · exact Or.inl hvu
    · rintro (rfl | rfl)
      · obtain ⟨r, hr⟩ := exists_otherVertex_eq hne.symm
        refine ⟨r, ?_⟩
        change uEdgeFin (otherVertex m v r) v (otherVertex_ne m v r) = e
        calc
          uEdgeFin (otherVertex m v r) v (otherVertex_ne m v r)
              = uEdgeFin w v hne.symm := uEdgeFin_congr _ _ hr rfl
          _ = uEdgeFin v w hne := uEdgeFin_symm w v hne.symm
          _ = e := huEdge
      · obtain ⟨r, hr⟩ := exists_otherVertex_eq hne
        refine ⟨r, ?_⟩
        change uEdgeFin (otherVertex m v r) v (otherVertex_ne m v r) = e
        calc
          uEdgeFin (otherVertex m v r) v (otherVertex_ne m v r)
              = uEdgeFin u v hne := uEdgeFin_congr _ _ hr rfl
          _ = e := huEdge
  rw [hfilt, Finset.card_pair hne]

/-- Cardinality of `starSet m v` is `m - 1`. -/
theorem card_starSet (m : Nat) (v : Fin m) : (starSet m v).card = m - 1 := by
  unfold starSet
  rw [Finset.card_image_of_injective _ (incEdge_injective m v)]
  simp

/-- Equivalence `(starSet m v → Bool) ≃ Assignment (m - 1)` induced by `incEdge m v`. -/
noncomputable def starSetEquiv (m : Nat) (v : Fin m) :
    (starSet m v → Bool) ≃ Assignment (m - 1) where
  toFun a r := a ⟨incEdge m v r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
  invFun z e :=
    let h := Finset.mem_image.mp e.2
    z h.choose
  left_inv a := by
    funext ⟨e, he⟩
    dsimp only
    have hspec := (Finset.mem_image.mp he).choose_spec
    have hsub : (⟨incEdge m v (Finset.mem_image.mp he).choose,
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩ : starSet m v) = ⟨e, he⟩ :=
      Subtype.ext hspec.2
    exact congrArg a hsub
  right_inv z := by
    funext r
    dsimp only
    have he : incEdge m v r ∈ starSet m v := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    have hspec := (Finset.mem_image.mp he).choose_spec
    have hr := incEdge_injective m v hspec.2
    exact congrArg z hr

/-- Exact count of `Sink_m` accepting assignments: `m * 2 ^ (m.choose 2 - (m - 1))`. -/
theorem card_sinkFn_true (m : Nat) :
    (Finset.univ.filter fun x : Assignment (m.choose 2) => sinkFn m x = true).card =
      m * 2 ^ (m.choose 2 - (m - 1)) := by
  classical
  have h1 : (Finset.univ.filter fun x : Assignment (m.choose 2) => sinkFn m x = true).card =
      ∑ v : Fin m, (Finset.univ.filter fun x : Assignment (m.choose 2) =>
        vertexSink m v x = true).card := by
    have hnat : ∀ x : Assignment (m.choose 2),
        (if sinkFn m x = true then (1 : Nat) else 0) =
        ∑ v : Fin m, if vertexSink m v x = true then 1 else 0 := by
      intro x
      have hR := sink_eq_sum_vertexSink ℝ m x
      have hcast : ((if sinkFn m x = true then (1 : Nat) else 0 : Nat) : ℝ) =
          ((∑ v : Fin m, if vertexSink m v x = true then (1 : Nat) else 0 : Nat) : ℝ) := by
        push_cast
        simpa [PNP.XORCommFourierSparsityCore.boolZeroOne] using hR
      exact Nat.cast_injective hcast
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => hnat x
  rw [h1]
  have hv_card : ∀ v : Fin m,
      (Finset.univ.filter fun x : Assignment (m.choose 2) => vertexSink m v x = true).card =
      2 ^ (m.choose 2 - (m - 1)) := by
    intro v
    let comp : Finset (Fin (m.choose 2)) := Finset.univ \ starSet m v
    have hcomp_card : comp.card = m.choose 2 - (m - 1) := by
      dsimp only [comp]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, card_starSet]
    let emb : (comp → Bool) → Assignment (m.choose 2) := fun y e =>
      if h : e ∈ starSet m v then
        incTarget m v (Finset.mem_image.mp h).choose
      else
        y ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
    have hbij : (Finset.univ.filter fun x : Assignment (m.choose 2) =>
        vertexSink m v x = true).card = Fintype.card (comp → Bool) := by
      symm
      refine Finset.card_bij (fun (y : comp → Bool) _ => emb y) ?_ ?_ ?_
      · intro y _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, decide_eq_true fun r => ?_⟩
        have hmem : incEdge m v r ∈ starSet m v := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        simp only [emb, hmem, dite_true]
        have hr := incEdge_injective m v (Finset.mem_image.mp hmem).choose_spec.2
        rw [hr]
      · intro y₁ _ y₂ _ heq
        funext ⟨e, he⟩
        have hnot : e ∉ starSet m v := (Finset.mem_sdiff.mp he).2
        have h := congrFun heq e
        simpa [emb, hnot] using h
      · intro x hx
        have hvs : ∀ r : Fin (m - 1), x (incEdge m v r) = incTarget m v r :=
          of_decide_eq_true (Finset.mem_filter.mp hx).2
        refine ⟨fun e => x e.1, Finset.mem_univ _, ?_⟩
        funext e
        by_cases hmem : e ∈ starSet m v
        · simp only [emb, hmem, dite_true]
          have hspec := (Finset.mem_image.mp hmem).choose_spec
          have hr_eq : x (incEdge m v (Finset.mem_image.mp hmem).choose) = x e :=
            congrArg x hspec.2
          rw [← hr_eq, hvs]
        · simp [emb, hmem]
    rw [hbij]
    simp [hcomp_card]
  simp_rw [hv_card]
  simp

/-- Helper inequality: for `m ≥ 10`, `10 * m ≤ 2 ^ (m - 1)`. -/
theorem ten_mul_le_two_pow_pred {m : Nat} (hm : 10 ≤ m) : 10 * m ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1, pow_succ]
      omega

/-- Number of `0`-pairs `{(x, y) | sinkXORFn m x y = false}` is positive for `m ≥ 10`. -/
theorem card_sinkXOR_zero_pos {m : Nat} (hm : 10 ≤ m) :
    0 < (Finset.univ.filter fun p : Assignment (m.choose 2) × Assignment (m.choose 2) =>
      sinkXORFn m p.1 p.2 = false).card := by
  classical
  let N := m.choose 2
  have h1 : (Finset.univ.filter fun x : Assignment N => sinkFn m x = true).card < 2 ^ N := by
    rw [card_sinkFn_true]
    have hle : m - 1 ≤ N := by
      dsimp only [N]; rw [choose_two_eq]
      have h2 : 2 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
      omega
    have h10 := ten_mul_le_two_pow_pred hm
    have hmul : m * 2 ^ (N - (m - 1)) < 2 ^ (m - 1) * 2 ^ (N - (m - 1)) := by
      have hlt : m < 2 ^ (m - 1) := by omega
      exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    rw [← pow_add, Nat.add_sub_cancel' hle] at hmul
    exact hmul
  have hex : ∃ z : Assignment N, sinkFn m z = false := by
    by_contra hall
    push Not at hall
    have hallt : ∀ z : Assignment N, sinkFn m z = true := fun z => by
      cases h : sinkFn m z
      · exact absurd h (hall z)
      · rfl
    have heq : (Finset.univ.filter fun x : Assignment N => sinkFn m x = true) = Finset.univ := by
      ext z; simp [hallt z]
    rw [heq] at h1
    simp [Assignment] at h1
  obtain ⟨z, hz⟩ := hex
  refine Finset.card_pos.mpr ⟨(z, PNP.XORCommFourierSparsityCore.vecZero N), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hxz : vecXor z (PNP.XORCommFourierSparsityCore.vecZero N) = z := by
    funext i; simp [vecXor, PNP.XORCommFourierSparsityCore.vecZero]
  simpa [sinkXORFn, PNP.XORCommFourierSparsityCore.xorLift, hxz] using hz

/-- Uniform distribution `μ₁` on accepting pairs `{(x, y) | sinkXORFn m x y = true}` (`m ≥ 1`). -/
noncomputable def sinkOneDist (m : Nat) :
    Assignment (m.choose 2) × Assignment (m.choose 2) → ℝ := by
  classical
  exact unifFinset (Finset.univ.filter fun p => sinkXORFn m p.1 p.2 = true)

/-- Uniform distribution `μ₀'` on rejecting pairs `{(x, y) | sinkXORFn m x y = false}`. -/
noncomputable def sinkZeroDist (m : Nat) :
    Assignment (m.choose 2) × Assignment (m.choose 2) → ℝ := by
  classical
  exact unifFinset (Finset.univ.filter fun p => sinkXORFn m p.1 p.2 = false)

/-- Exact probability mass of a combinatorial rectangle `A × B` under a pair function `μ`. -/
def rectMass {X Y : Type} [Fintype X] [Fintype Y] (μ : X × Y → ℝ)
    (A : X → Bool) (B : Y → Bool) : ℝ :=
  ∑ p : X × Y, if A p.1 && B p.2 then μ p else 0

/-- Exact count of `sinkXORFn m = true` pairs is `2 ^ N * (m * 2 ^ (N - (m - 1)))`. -/
theorem card_sinkXOR_one (m : Nat) :
    (Finset.univ.filter fun p : Assignment (m.choose 2) × Assignment (m.choose 2) =>
      sinkXORFn m p.1 p.2 = true).card =
      2 ^ (m.choose 2) * (m * 2 ^ (m.choose 2 - (m - 1))) := by
  classical
  let N := m.choose 2
  let e : Assignment N × Assignment N ≃ Assignment N × Assignment N :=
    { toFun := fun p => (p.1, vecXor p.1 p.2)
      invFun := fun p => (p.1, vecXor p.1 p.2)
      left_inv := fun ⟨x, y⟩ => by
        ext i
        · rfl
        · simp [vecXor]
      right_inv := fun ⟨x, z⟩ => by
        ext i
        · rfl
        · simp [vecXor] }
  have hcard : (Finset.univ.filter fun p : Assignment N × Assignment N =>
      sinkXORFn m p.1 p.2 = true).card =
      (Finset.univ.filter fun p : Assignment N × Assignment N => sinkFn m p.2 = true).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact hp.2
    · intro p₁ _ p₂ _ heq; exact e.injective heq
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change sinkFn m (vecXor q.1 (vecXor q.1 q.2)) = true
      have hinv : vecXor q.1 (vecXor q.1 q.2) = q.2 := by funext i; simp [vecXor]
      rw [hinv]; exact hq.2
  rw [hcard]
  have hprod : (Finset.univ.filter fun p : Assignment N × Assignment N => sinkFn m p.2 = true) =
      (Finset.univ : Finset (Assignment N)) ×ˢ
      (Finset.univ.filter fun z : Assignment N => sinkFn m z = true) := by
    ext ⟨x, z⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, card_sinkFn_true]
  simp [Assignment, N]

/-- Exact density of `sinkXORFn m = false` pairs is at least `9 / 10` for `m ≥ 10`. -/
theorem card_sinkXOR_zero_ge {m : Nat} (hm : 10 ≤ m) :
    (9 / 10 : ℝ) * ((2 : ℝ) ^ (m.choose 2) * (2 : ℝ) ^ (m.choose 2)) ≤
      ((Finset.univ.filter fun p : Assignment (m.choose 2) × Assignment (m.choose 2) =>
        sinkXORFn m p.1 p.2 = false).card : ℝ) := by
  classical
  let N := m.choose 2
  let S0 := Finset.univ.filter fun p : Assignment N × Assignment N => sinkXORFn m p.1 p.2 = false
  let S1 := Finset.univ.filter fun p : Assignment N × Assignment N => sinkXORFn m p.1 p.2 = true
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    have h0 := (Finset.mem_filter.mp hp0).2
    have h1 := (Finset.mem_filter.mp hp1).2
    rw [h0] at h1; exact Bool.false_ne_true h1
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S0, S1]
    cases sinkXORFn m p.1 p.2 <;> simp
  have htot : S0.card + S1.card = 2 ^ N * 2 ^ N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [Assignment]
  have h10 := ten_mul_le_two_pow_pred hm
  have hle : m - 1 ≤ N := by
    dsimp only [N]; rw [choose_two_eq]
    have h2 : 2 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
    omega
  have hS1_le : 10 * S1.card ≤ 2 ^ N * 2 ^ N := by
    change 10 * (Finset.univ.filter fun p : Assignment N × Assignment N =>
      sinkXORFn m p.1 p.2 = true).card ≤ 2 ^ N * 2 ^ N
    rw [card_sinkXOR_one]
    calc
      10 * (2 ^ N * (m * 2 ^ (N - (m - 1))))
          = 2 ^ N * ((10 * m) * 2 ^ (N - (m - 1))) := by ring
      _ ≤ 2 ^ N * (2 ^ (m - 1) * 2 ^ (N - (m - 1))) := by gcongr
      _ = 2 ^ N * 2 ^ ((m - 1) + (N - (m - 1))) := by rw [pow_add]
      _ = 2 ^ N * 2 ^ N := by rw [Nat.add_sub_cancel' hle]
  have hnat : 9 * (2 ^ N * 2 ^ N) ≤ 10 * S0.card := by omega
  have hR : (9 : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) ≤ 10 * (S0.card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- `sinkOneDist m` is a probability distribution for every `m ≥ 1`. -/
theorem isDist_sinkOneDist {m : Nat} (hm : 1 ≤ m) : IsDist (sinkOneDist m) := by
  classical
  unfold sinkOneDist
  refine isDist_unifFinset ?_
  rw [← Finset.card_pos, card_sinkXOR_one]
  exact Nat.mul_pos (by positivity) (Nat.mul_pos hm (by positivity))

/-- `sinkZeroDist m` is a probability distribution for every `m ≥ 10`. -/
theorem isDist_sinkZeroDist {m : Nat} (hm : 10 ≤ m) : IsDist (sinkZeroDist m) := by
  classical
  unfold sinkZeroDist
  exact isDist_unifFinset (Finset.card_pos.mp (card_sinkXOR_zero_pos hm))

/-- **Core Exponential Corruption Bound for `Sink_m ◦ XOR` (`sinkXOR_rectangle_corruption`):**
For every `m ≥ 10` and every combinatorial rectangle `A × B`,
`rectMass (sinkZeroDist m) A B ≤ (9 / 5) * rectMass (sinkOneDist m) A B + (10 / 9) * ((2 : ℝ) ^ (m / 262144))⁻¹`. -/
theorem sinkXOR_rectangle_corruption {m : Nat} (hm : 10 ≤ m)
    (A B : Assignment (m.choose 2) → Bool) :
    rectMass (sinkZeroDist m) A B ≤
      (9 / 5 : ℝ) * rectMass (sinkOneDist m) A B +
      (10 / 9 : ℝ) * ((2 : ℝ) ^ (m / 262144))⁻¹ := by
  classical
  let N := m.choose 2
  let As : Finset (Assignment N) := Finset.univ.filter fun x => A x = true
  let Bs : Finset (Assignment N) := Finset.univ.filter fun y => B y = true
  let α : ℝ := (As.card : ℝ) / (2 : ℝ) ^ N
  let β : ℝ := (Bs.card : ℝ) / (2 : ℝ) ^ N
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let S0 := Finset.univ.filter fun p : Assignment N × Assignment N => sinkXORFn m p.1 p.2 = false
  let S1 := Finset.univ.filter fun p : Assignment N × Assignment N => sinkXORFn m p.1 p.2 = true
  have hS0_pos : (0 : ℝ) < (S0.card : ℝ) := Nat.cast_pos.mpr (card_sinkXOR_zero_pos hm)
  have hS0_ge := card_sinkXOR_zero_ge hm
  have hzero_le_ab : rectMass (sinkZeroDist m) A B ≤ (10 / 9 : ℝ) * (α * β) := by
    unfold rectMass sinkZeroDist unifFinset
    have hsum_le : (∑ p : Assignment N × Assignment N,
        if A p.1 && B p.2 then if p ∈ S0 then (S0.card : ℝ)⁻¹ else 0 else 0) ≤
        ((As.card : ℝ) * (Bs.card : ℝ)) * (S0.card : ℝ)⁻¹ := by
      calc
        ∑ p : Assignment N × Assignment N,
            (if A p.1 && B p.2 then if p ∈ S0 then (S0.card : ℝ)⁻¹ else 0 else 0)
            ≤ ∑ p : Assignment N × Assignment N,
                if A p.1 && B p.2 then (S0.card : ℝ)⁻¹ else 0 := by
              refine Finset.sum_le_sum fun p _ => ?_
              split_ifs
              · exact le_rfl
              · positivity
              · exact le_rfl
        _ = ((As ×ˢ Bs).card : ℝ) * (S0.card : ℝ)⁻¹ := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1
              exact congrArg (fun (s : Finset (Assignment N × Assignment N)) => (s.card : ℝ))
                (by ext ⟨x, y⟩; simp [As, Bs])
        _ = ((As.card : ℝ) * (Bs.card : ℝ)) * (S0.card : ℝ)⁻¹ := by
              rw [Finset.card_product, Nat.cast_mul]
    have hinv : (S0.card : ℝ)⁻¹ ≤ (10 / 9 : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N)⁻¹ := by
      have h1 : (9 / 10 : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) ≤ (S0.card : ℝ) := hS0_ge
      rw [inv_le_comm₀ hS0_pos (by positivity)]
      have : ((10 / 9 : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N)⁻¹)⁻¹ =
          (9 / 10 : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) := by
        field_simp [h2N_pos.ne']
      linarith
    calc
      rectMass (sinkZeroDist m) A B
          ≤ ((As.card : ℝ) * (Bs.card : ℝ)) * (S0.card : ℝ)⁻¹ := hsum_le
      _ ≤ ((As.card : ℝ) * (Bs.card : ℝ)) * ((10 / 9 : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N)⁻¹) := by
            gcongr
      _ = (10 / 9 : ℝ) * (α * β) := by
            dsimp only [α, β]; field_simp [h2N_pos.ne']
  by_cases hsmall : α * β < ((2 : ℝ) ^ (m / 262144))⁻¹
  · have hnn1 : 0 ≤ rectMass (sinkOneDist m) A B := by
      unfold rectMass sinkOneDist unifFinset
      exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
    linarith
  · push Not at hsmall
    have hαβ_pos : 0 < α * β := lt_of_lt_of_le (by positivity) hsmall
    have hA_ne : As.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hα0 : α = 0 := by simp [α, hem]
      rw [hα0, zero_mul] at hαβ_pos; exact lt_irrefl 0 hαβ_pos
    have hB_ne : Bs.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hβ0 : β = 0 := by simp [β, hem]
      rw [hβ0, mul_zero] at hαβ_pos; exact lt_irrefl 0 hαβ_pos
    let pA : Assignment N → ℝ := unifFinset As
    let pB : Assignment N → ℝ := unifFinset Bs
    have hpA : IsDist pA := isDist_unifFinset hA_ne
    have hpB : IsDist pB := isDist_unifFinset hB_ne
    -- Apply Shearer's inequality with `r = 2` on `starSet m`.
    have hshA := shearer_ineq hpA (starSet m) (fun e => by rw [card_stars_containing_edge])
    have hshB := shearer_ineq hpB (starSet m) (fun e => by rw [card_stars_containing_edge])
    -- Convert each star marginal to `Assignment (m - 1)` and shift `B` by `incTarget m v`.
    let qA : Fin m → Assignment (m - 1) → ℝ := fun v z =>
      marg pA (starSet m v) ((starSetEquiv m v).symm z)
    let qB : Fin m → Assignment (m - 1) → ℝ := fun v z =>
      marg pB (starSet m v) ((starSetEquiv m v).symm (vecXor z (incTarget m v)))
    have hqA_dist : ∀ v : Fin m, IsDist (qA v) := fun v => by
      have hm_v := isDist_marg hpA (starSet m v)
      refine ⟨fun z => hm_v.nonneg _, ?_⟩
      exact (Fintype.sum_equiv (starSetEquiv m v).symm _ _ fun _ => rfl).trans hm_v.sum_eq_one
    have hqB_dist : ∀ v : Fin m, IsDist (qB v) := fun v => by
      have hm_v := isDist_marg hpB (starSet m v)
      let eB : Assignment (m - 1) ≃ (starSet m v → Bool) :=
        (PNP.XORCommFourierSparsityCore.xorShiftEquiv (incTarget m v)).trans
          (starSetEquiv m v).symm
      refine ⟨fun z => hm_v.nonneg _, ?_⟩
      exact (Fintype.sum_equiv eB _ _ fun _ => rfl).trans hm_v.sum_eq_one
    have hqA_ent : ∀ v : Fin m, entropy (qA v) = subEntropy pA (starSet m v) := fun v =>
      Fintype.sum_equiv (starSetEquiv m v).symm _ _ fun _ => rfl
    have hqB_ent : ∀ v : Fin m, entropy (qB v) = subEntropy pB (starSet m v) := fun v => by
      let eB : Assignment (m - 1) ≃ (starSet m v → Bool) :=
        (PNP.XORCommFourierSparsityCore.xorShiftEquiv (incTarget m v)).trans
          (starSetEquiv m v).symm
      exact Fintype.sum_equiv eB _ _ fun _ => rfl
    have hcard_m1 : (Fintype.card (Assignment (m - 1)) : ℝ) = (2 : ℝ) ^ (m - 1) := by
      simp [Assignment]
    have hN_mul2 : (m : ℝ) * ((m - 1 : Nat) : ℝ) = 2 * (N : ℝ) := by
      have h2N : 2 * N = m * (m - 1) := by
        dsimp only [N]; rw [choose_two_eq]
        have hev : 2 ∣ m * (m - 1) := by
          rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨r * (r + r - 1), by ring⟩
          · have hsub : 2 * r + 1 - 1 = 2 * r := by omega
            rw [hsub]; exact ⟨(2 * r + 1) * r, by ring⟩
        exact Nat.mul_div_cancel' hev
      exact_mod_cast h2N.symm
    have hkl_sumA : ∑ v : Fin m, klDiv (qA v) (unifDist (Assignment (m - 1))) ≤
        2 * Real.log (α⁻¹) := by
      have hpt : ∀ v : Fin m,
          klDiv (qA v) (unifDist (Assignment (m - 1))) =
            ((m - 1 : Nat) : ℝ) * Real.log 2 - subEntropy pA (starSet m v) := by
        intro v
        rw [klDiv_unifDist (hqA_dist v), hcard_m1, Real.log_pow, hqA_ent v]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hlogA : Real.log (α⁻¹) = (N : ℝ) * Real.log 2 - entropy pA := by
        rw [entropy_unifFinset hA_ne]
        dsimp only [α]
        rw [inv_div, Real.log_div h2N_pos.ne' (Nat.cast_pos.mpr hA_ne.card_pos).ne', Real.log_pow]
      have h1 : (m : ℝ) * (((m - 1 : Nat) : ℝ) * Real.log 2) = 2 * ((N : ℝ) * Real.log 2) := by
        calc
          (m : ℝ) * (((m - 1 : Nat) : ℝ) * Real.log 2)
              = ((m : ℝ) * ((m - 1 : Nat) : ℝ)) * Real.log 2 := by ring
          _ = (2 * (N : ℝ)) * Real.log 2 := by rw [hN_mul2]
          _ = 2 * ((N : ℝ) * Real.log 2) := by ring
      have hshA' : 2 * entropy pA ≤ ∑ v : Fin m, subEntropy pA (starSet m v) := by
        simpa using hshA
      linarith
    have hkl_sumB : ∑ v : Fin m, klDiv (qB v) (unifDist (Assignment (m - 1))) ≤
        2 * Real.log (β⁻¹) := by
      have hpt : ∀ v : Fin m,
          klDiv (qB v) (unifDist (Assignment (m - 1))) =
            ((m - 1 : Nat) : ℝ) * Real.log 2 - subEntropy pB (starSet m v) := by
        intro v
        rw [klDiv_unifDist (hqB_dist v), hcard_m1, Real.log_pow, hqB_ent v]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hlogB : Real.log (β⁻¹) = (N : ℝ) * Real.log 2 - entropy pB := by
        rw [entropy_unifFinset hB_ne]
        dsimp only [β]
        rw [inv_div, Real.log_div h2N_pos.ne' (Nat.cast_pos.mpr hB_ne.card_pos).ne', Real.log_pow]
      have h1 : (m : ℝ) * (((m - 1 : Nat) : ℝ) * Real.log 2) = 2 * ((N : ℝ) * Real.log 2) := by
        calc
          (m : ℝ) * (((m - 1 : Nat) : ℝ) * Real.log 2)
              = ((m : ℝ) * ((m - 1 : Nat) : ℝ)) * Real.log 2 := by ring
          _ = (2 * (N : ℝ)) * Real.log 2 := by rw [hN_mul2]
          _ = 2 * ((N : ℝ) * Real.log 2) := by ring
      have hshB' : 2 * entropy pB ≤ ∑ v : Fin m, subEntropy pB (starSet m v) := by
        simpa using hshB
      linarith
    -- Combine via Pinsker's inequality: `∑_v δ_v^2 ≤ 2 * log((α β)⁻¹) ≤ 2 * (m / 262144)`.
    let δv : Fin m → ℝ := fun v =>
      tvDist (qA v) (unifDist (Assignment (m - 1))) +
      tvDist (qB v) (unifDist (Assignment (m - 1)))
    have hδ_sq_sum : (∑ v : Fin m, δv v ^ 2) ≤ 2 * ((m : ℝ) / 262144) := by
      have hpt_pin : ∀ v : Fin m,
          δv v ^ 2 ≤ klDiv (qA v) (unifDist (Assignment (m - 1))) +
            klDiv (qB v) (unifDist (Assignment (m - 1))) := by
        intro v
        have hu_pos : ∀ z : Assignment (m - 1), 0 < unifDist (Assignment (m - 1)) z := fun _ => by
          unfold unifDist; positivity
        have hp1 := pinsker_ineq (hqA_dist v) (isDist_unifDist _) (fun z _ => hu_pos z)
        have hp2 := pinsker_ineq (hqB_dist v) (isDist_unifDist _) (fun z _ => hu_pos z)
        have hcs : δv v ^ 2 ≤
            2 * tvDist (qA v) (unifDist (Assignment (m - 1))) ^ 2 +
            2 * tvDist (qB v) (unifDist (Assignment (m - 1))) ^ 2 := by
          dsimp only [δv]
          nlinarith [sq_nonneg (tvDist (qA v) (unifDist (Assignment (m - 1))) -
            tvDist (qB v) (unifDist (Assignment (m - 1))))]
        linarith
      have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) h2N_pos
      have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hB_ne.card_pos) h2N_pos
      have hlog_ab : Real.log (α⁻¹) + Real.log (β⁻¹) ≤ (m : ℝ) / 262144 := by
        rw [← Real.log_mul (inv_pos.mpr hα_pos).ne' (inv_pos.mpr hβ_pos).ne', ← mul_inv]
        have hinv_le : (α * β)⁻¹ ≤ (2 : ℝ) ^ (m / 262144) := by
          rw [inv_le_comm₀ hαβ_pos (by positivity)]
          exact hsmall
        have hlog_le : Real.log ((α * β)⁻¹) ≤ Real.log ((2 : ℝ) ^ (m / 262144)) :=
          Real.log_le_log (inv_pos.mpr hαβ_pos) hinv_le
        rw [Real.log_pow] at hlog_le
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; linarith
        have hdiv : ((m / 262144 : Nat) : ℝ) ≤ (m : ℝ) / 262144 := by
          have hnat : (m / 262144) * 262144 ≤ m := Nat.div_mul_le_self m 262144
          have hR : ((m / 262144 : Nat) : ℝ) * 262144 ≤ (m : ℝ) := by exact_mod_cast hnat
          linarith
        have hmul_le : ((m / 262144 : Nat) : ℝ) * Real.log 2 ≤ ((m / 262144 : Nat) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        linarith
      calc
        ∑ v : Fin m, δv v ^ 2
            ≤ ∑ v : Fin m, (klDiv (qA v) (unifDist (Assignment (m - 1))) +
                klDiv (qB v) (unifDist (Assignment (m - 1)))) :=
              Finset.sum_le_sum fun v _ => hpt_pin v
        _ = (∑ v : Fin m, klDiv (qA v) (unifDist (Assignment (m - 1)))) +
            (∑ v : Fin m, klDiv (qB v) (unifDist (Assignment (m - 1)))) :=
              Finset.sum_add_distrib
        _ ≤ 2 * Real.log (α⁻¹) + 2 * Real.log (β⁻¹) := add_le_add hkl_sumA hkl_sumB
        _ = 2 * (Real.log (α⁻¹) + Real.log (β⁻¹)) := by ring
        _ ≤ 2 * ((m : ℝ) / 262144) := by linarith
    -- Markov: at least `(9 / 10) * m` vertices satisfy `δv v ≤ 1 / 100`.
    let GoodV : Finset (Fin m) := Finset.univ.filter fun v => δv v ≤ 1 / 100
    let BadV : Finset (Fin m) := Finset.univ.filter fun v => ¬ (δv v ≤ 1 / 100)
    have hBad_card : (BadV.card : ℝ) ≤ (1 / 10 : ℝ) * (m : ℝ) := by
      have h1 : (BadV.card : ℝ) * (1 / 10000 : ℝ) ≤ ∑ v ∈ BadV, δv v ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun v hv => ?_
        have hgt : (1 / 100 : ℝ) < δv v := lt_of_not_ge (Finset.mem_filter.mp hv).2
        nlinarith
      have h2 : ∑ v ∈ BadV, δv v ^ 2 ≤ ∑ v : Fin m, δv v ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg (δv v)
      linarith
    have hGood_card : (9 / 10 : ℝ) * (m : ℝ) ≤ (GoodV.card : ℝ) := by
      have htot : GoodV.card + BadV.card = m := by
        have hdisj : Disjoint GoodV BadV := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
        have hunion : GoodV ∪ BadV = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true, GoodV, BadV]
          exact em _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have htotR : (GoodV.card : ℝ) + (BadV.card : ℝ) = (m : ℝ) := by exact_mod_cast htot
      linarith
    -- Express `rectMass (sinkOneDist m) A B` in terms of `∑_v ∑_z qA v z * qB v z`.
    have hone_eq : rectMass (sinkOneDist m) A B =
        (α * β / (m : ℝ)) * ∑ v : Fin m, (2 : ℝ) ^ (m - 1) * ∑ z : Assignment (m - 1), qA v z * qB v z := by
      have hpair_v : ∀ v : Fin m,
          (∑ z : Assignment (m - 1), qA v z * qB v z) =
            ((As.card : ℝ) * (Bs.card : ℝ))⁻¹ *
              ∑ p : Assignment N × Assignment N,
                if A p.1 && B p.2 && vertexSink m v (vecXor p.1 p.2) then (1 : ℝ) else 0 := by
        intro v
        have hA_val : ∀ z : Assignment (m - 1),
            qA v z = (As.card : ℝ)⁻¹ *
              ∑ x : Assignment N,
                if A x && decide ((fun r => x (incEdge m v r)) = z) then (1 : ℝ) else 0 := by
          intro z
          dsimp only [qA, marg, pA, unifFinset]
          have hiff : ∀ x : Assignment N,
              restrictAssign (starSet m v) x = (starSetEquiv m v).symm z ↔
                (fun r => x (incEdge m v r)) = z := by
            intro x
            constructor
            · intro h
              have h1 := congrArg (starSetEquiv m v) h
              rw [Equiv.apply_symm_apply] at h1
              exact h1
            · intro h
              apply (starSetEquiv m v).injective
              rw [Equiv.apply_symm_apply]
              exact h
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxA : A x = true
          · by_cases hxz : (fun r => x (incEdge m v r)) = z
            · have hmem : x ∈ As := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA⟩
              simp [hxA, hxz, hmem, (hiff x).mpr hxz]
            · have hnot : restrictAssign (starSet m v) x ≠ (starSetEquiv m v).symm z :=
                fun h => hxz ((hiff x).mp h)
              simp [hxA, hxz, hnot]
          · have hxAf : A x = false := Bool.eq_false_iff.mpr hxA
            have hnot : x ∉ As := fun h => hxA (Finset.mem_filter.mp h).2
            simp [hxAf, hnot]
        have hB_val : ∀ z : Assignment (m - 1),
            qB v z = (Bs.card : ℝ)⁻¹ *
              ∑ y : Assignment N,
                if B y && decide ((fun r => y (incEdge m v r)) = vecXor z (incTarget m v))
                then (1 : ℝ) else 0 := by
          intro z
          dsimp only [qB, marg, pB, unifFinset]
          have hiff : ∀ y : Assignment N,
              restrictAssign (starSet m v) y = (starSetEquiv m v).symm (vecXor z (incTarget m v)) ↔
                (fun r => y (incEdge m v r)) = vecXor z (incTarget m v) := by
            intro y
            constructor
            · intro h
              have h1 := congrArg (starSetEquiv m v) h
              rw [Equiv.apply_symm_apply] at h1
              exact h1
            · intro h
              apply (starSetEquiv m v).injective
              rw [Equiv.apply_symm_apply]
              exact h
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyB : B y = true
          · by_cases hyz : (fun r => y (incEdge m v r)) = vecXor z (incTarget m v)
            · have hmem : y ∈ Bs := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyB⟩
              simp [hyB, hyz, hmem, (hiff y).mpr hyz]
            · have hnot : restrictAssign (starSet m v) y ≠
                  (starSetEquiv m v).symm (vecXor z (incTarget m v)) :=
                fun h => hyz ((hiff y).mp h)
              simp [hyB, hyz, hnot]
          · have hyBf : B y = false := Bool.eq_false_iff.mpr hyB
            have hnot : y ∉ Bs := fun h => hyB (Finset.mem_filter.mp h).2
            simp [hyBf, hnot]
        simp_rw [hA_val, hB_val]
        have hpull : (∑ z : Assignment (m - 1),
            ((As.card : ℝ)⁻¹ * ∑ x : Assignment N,
              if A x && decide ((fun r => x (incEdge m v r)) = z) then (1 : ℝ) else 0) *
            ((Bs.card : ℝ)⁻¹ * ∑ y : Assignment N,
              if B y && decide ((fun r => y (incEdge m v r)) = vecXor z (incTarget m v))
              then (1 : ℝ) else 0)) =
            ((As.card : ℝ) * (Bs.card : ℝ))⁻¹ *
              ∑ z : Assignment (m - 1),
                ∑ p : Assignment N × Assignment N,
                  if A p.1 && B p.2 && decide ((fun r => p.1 (incEdge m v r)) = z) &&
                    decide ((fun r => p.2 (incEdge m v r)) = vecXor z (incTarget m v))
                  then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [mul_inv]
          have hmul_sum :
              (∑ x : Assignment N,
                if A x && decide ((fun r => x (incEdge m v r)) = z) then (1 : ℝ) else 0) *
              (∑ y : Assignment N,
                if B y && decide ((fun r => y (incEdge m v r)) = vecXor z (incTarget m v))
                then (1 : ℝ) else 0) =
              ∑ p : Assignment N × Assignment N,
                if A p.1 && B p.2 && decide ((fun r => p.1 (incEdge m v r)) = z) &&
                  decide ((fun r => p.2 (incEdge m v r)) = vecXor z (incTarget m v))
                then (1 : ℝ) else 0 := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            cases A x <;> cases B y <;>
              cases decide ((fun r => x (incEdge m v r)) = z) <;>
              cases decide ((fun r => y (incEdge m v r)) = vecXor z (incTarget m v)) <;> simp
          rw [← hmul_sum]; ring
        rw [hpull, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
        let zx : Assignment (m - 1) := fun r => x (incEdge m v r)
        rw [Finset.sum_eq_single zx]
        · have hvs_iff : vertexSink m v (vecXor x y) = true ↔
              (fun r => y (incEdge m v r)) = vecXor zx (incTarget m v) := by
            unfold vertexSink
            rw [decide_eq_true_eq]
            constructor
            · intro hall
              funext r
              have hr := hall r
              simp only [vecXor, zx] at hr ⊢
              cases hx : x (incEdge m v r) <;> cases hy : y (incEdge m v r) <;>
                cases ht : incTarget m v r <;> simp [hx, hy, ht] at hr ⊢
            · intro heq r
              have hr := congrFun heq r
              simp only [vecXor, zx] at hr ⊢
              rw [hr]
              cases x (incEdge m v r) <;> cases incTarget m v r <;> rfl
          by_cases hvs : vertexSink m v (vecXor x y) = true
          · have hyz := hvs_iff.mp hvs
            simp [zx, hvs, hyz]
          · have hyz : (fun r => y (incEdge m v r)) ≠ vecXor zx (incTarget m v) :=
              fun h => hvs (hvs_iff.mpr h)
            have hvsf : vertexSink m v (vecXor x y) = false := Bool.eq_false_iff.mpr hvs
            simp [zx, hvsf, hyz]
        · intro z _ hne
          have hne' : zx ≠ z := Ne.symm hne
          simp [zx, hne']
        · intro hm'; exact absurd (Finset.mem_univ zx) hm'
      simp_rw [hpair_v]
      have hsum_v :
          (∑ v : Fin m, (2 : ℝ) ^ (m - 1) * (((As.card : ℝ) * (Bs.card : ℝ))⁻¹ *
            ∑ p : Assignment N × Assignment N,
              if A p.1 && B p.2 && vertexSink m v (vecXor p.1 p.2) then (1 : ℝ) else 0)) =
          (2 : ℝ) ^ (m - 1) * ((As.card : ℝ) * (Bs.card : ℝ))⁻¹ *
            ∑ p : Assignment N × Assignment N,
              if A p.1 && B p.2 && sinkXORFn m p.1 p.2 then (1 : ℝ) else 0 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        rw [mul_assoc]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
        cases hA : A x <;> cases hB : B y
        · simp
        · simp
        · simp
        · simp only [Bool.true_and]
          have hR := sink_eq_sum_vertexSink ℝ m (vecXor x y)
          change (∑ v : Fin m, PNP.XORCommFourierSparsityCore.boolZeroOne ℝ (vertexSink m v) (vecXor x y)) =
            PNP.XORCommFourierSparsityCore.boolZeroOne ℝ (sinkFn m) (vecXor x y)
          exact hR.symm
      rw [hsum_v]
      have hcard_S1 : (S1.card : ℝ) = (m : ℝ) * (2 : ℝ) ^ N * (2 : ℝ) ^ (N - (m - 1)) := by
        dsimp only [S1]
        rw [card_sinkXOR_one]
        push_cast; ring
      have hle_N : m - 1 ≤ N := by
        dsimp only [N]; rw [choose_two_eq]
        have h2 : 2 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
        omega
      have hpow_split : (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (N - (m - 1)) = (2 : ℝ) ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hle_N]
      have hcoeff_eq :
          (α * β / (m : ℝ)) * ((2 : ℝ) ^ (m - 1) * ((As.card : ℝ) * (Bs.card : ℝ))⁻¹) =
            (S1.card : ℝ)⁻¹ := by
        rw [hcard_S1]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hA_pos : (0 : ℝ) < (As.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
        have hB_pos : (0 : ℝ) < (Bs.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
        have h2Nm1_pos : (0 : ℝ) < (2 : ℝ) ^ (N - (m - 1)) := by positivity
        dsimp only [α, β]
        have hmul_cancel :
            ((As.card : ℝ) / (2 : ℝ) ^ N * ((Bs.card : ℝ) / (2 : ℝ) ^ N) / (m : ℝ)) *
              ((2 : ℝ) ^ (m - 1) * ((As.card : ℝ) * (Bs.card : ℝ))⁻¹) *
              ((m : ℝ) * (2 : ℝ) ^ N * (2 : ℝ) ^ (N - (m - 1))) = 1 := by
          calc
            ((As.card : ℝ) / (2 : ℝ) ^ N * ((Bs.card : ℝ) / (2 : ℝ) ^ N) / (m : ℝ)) *
                ((2 : ℝ) ^ (m - 1) * ((As.card : ℝ) * (Bs.card : ℝ))⁻¹) *
                ((m : ℝ) * (2 : ℝ) ^ N * (2 : ℝ) ^ (N - (m - 1)))
                = ((As.card : ℝ) * (Bs.card : ℝ) * ((As.card : ℝ) * (Bs.card : ℝ))⁻¹) *
                  ((m : ℝ) / (m : ℝ)) *
                  (((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (N - (m - 1))) / (2 : ℝ) ^ N) *
                  ((2 : ℝ) ^ N / (2 : ℝ) ^ N) := by ring
            _ = 1 := by
                  rw [hpow_split, mul_inv_cancel₀ (mul_pos hA_pos hB_pos).ne',
                    div_self hm_pos.ne', div_self h2N_pos.ne']; ring
        exact eq_inv_of_mul_eq_one_left hmul_cancel
      rw [← mul_assoc, hcoeff_eq]
      unfold rectMass sinkOneDist unifFinset
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases hA : A p.1 <;> cases hB : B p.2 <;> cases hS : sinkXORFn m p.1 p.2
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp [S1, hS]
      · simp [S1, hS]
        congr 1
    -- Apply `tvDist_collision_lb` to every `v ∈ GoodV`.
    have hsum_good : (63 / 100 : ℝ) * (m : ℝ) ≤
        ∑ v : Fin m, (2 : ℝ) ^ (m - 1) * ∑ z : Assignment (m - 1), qA v z * qB v z := by
      calc
        (63 / 100 : ℝ) * (m : ℝ)
            = (9 / 10 : ℝ) * (m : ℝ) * (7 / 10 : ℝ) := by ring
        _ ≤ (GoodV.card : ℝ) * (7 / 10 : ℝ) := by gcongr
        _ = ∑ _v ∈ GoodV, (7 / 10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ GoodV, (2 : ℝ) ^ (m - 1) * ∑ z : Assignment (m - 1), qA v z * qB v z := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hδv : δv v ≤ 1 / 100 := (Finset.mem_filter.mp hv).2
              have hcol := tvDist_collision_lb (hqA_dist v) (hqB_dist v) hδv
              simpa [hcard_m1] using hcol
        _ ≤ ∑ v : Fin m, (2 : ℝ) ^ (m - 1) * ∑ z : Assignment (m - 1), qA v z * qB v z :=
              Finset.sum_le_univ_sum_of_nonneg fun v =>
                mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun z _ => mul_nonneg ((hqA_dist v).nonneg z) ((hqB_dist v).nonneg z))
    have hone_ge : (63 / 100 : ℝ) * (α * β) ≤ rectMass (sinkOneDist m) A B := by
      rw [hone_eq]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have h1 : (α * β / (m : ℝ)) * ((63 / 100 : ℝ) * (m : ℝ)) ≤
          (α * β / (m : ℝ)) *
            ∑ v : Fin m, (2 : ℝ) ^ (m - 1) * ∑ z : Assignment (m - 1), qA v z * qB v z :=
        mul_le_mul_of_nonneg_left hsum_good (div_nonneg hαβ_pos.le hm_pos.le)
      have h2 : (α * β / (m : ℝ)) * ((63 / 100 : ℝ) * (m : ℝ)) = (63 / 100 : ℝ) * (α * β) := by
        field_simp [hm_pos.ne']
      linarith
    have hB_nn : (0 : ℝ) ≤ (10 / 9 : ℝ) * ((2 : ℝ) ^ (m / 262144))⁻¹ := by positivity
    linarith

/-! ## Section 3: Unconditional `Ω(m)` Randomized Communication Lower Bound -/

/-- Exact `rectMass` decomposition of deterministic-protocol acceptance over a rectangle partition. -/
private theorem sum_det_false_eq_sum_rectMass {X Y : Type} [Fintype X] [Fintype Y]
    (π : DetCommProtocol X Y Bool) (μ : X × Y → ℝ) :
    (∑ p : X × Y, if π.eval p.1 p.2 = false then μ p else 0) =
      (((detComm_to_rectPartition π (fun _ _ => rfl)).parts.filter
        (fun r => r.val == false)).map fun r => rectMass μ r.A r.B).sum := by
  classical
  let P := detComm_to_rectPartition π (fun _ _ => rfl)
  have hpart : ∀ (L : List (MonoRect X Y Bool)),
      (L.map fun r => rectMass μ r.A r.B).sum =
        ∑ p : X × Y, (L.map fun r => if r.mem p.1 p.2 then μ p else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        unfold rectMass MonoRect.mem
        rw [← Finset.sum_add_distrib]
  rw [hpart]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  -- Count how many `false`-labeled rectangles in `P.parts` contain `(x, y)`.
  have huniq : ∀ (L : List (MonoRect X Y Bool)),
      (∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
        ¬ ((L[i]'hi).mem x y = true ∧ (L[j]'hj).mem x y = true)) →
      (L.map fun r => if r.mem x y then μ (x, y) else 0).sum =
        if ∃ r ∈ L, r.mem x y = true then μ (x, y) else 0 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons r rest ih =>
        intro hdisj
        simp only [List.map_cons, List.sum_cons]
        have hdisj_rest : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i ≠ j →
            ¬ ((rest[i]'hi).mem x y = true ∧ (rest[j]'hj).mem x y = true) := fun i j hi hj hne =>
          hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
        rw [ih hdisj_rest]
        by_cases hrm : r.mem x y = true
        · have hnone : ¬ ∃ r' ∈ rest, r'.mem x y = true := by
            rintro ⟨r', hr', hmem'⟩
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr'
            exact hdisj 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (by omega)
              ⟨hrm, hmem'⟩
          simp [hrm, hnone]
        · have hrmf : r.mem x y = false := Bool.eq_false_iff.mpr hrm
          by_cases hex : ∃ r' ∈ rest, r'.mem x y = true
          · obtain ⟨r', hr', hmem'⟩ := hex
            simp [hrmf, show ∃ r' ∈ rest, r'.mem x y = true from ⟨r', hr', hmem'⟩]
          · simp [hrmf, hex]
  have hdisj_filt : ∀ (L : List (MonoRect X Y Bool)),
      (∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
        ¬ ((L[i]'hi).mem x y = true ∧ (L[j]'hj).mem x y = true)) →
      ∀ (q : MonoRect X Y Bool → Bool) (i j : Nat)
        (hi : i < (L.filter q).length) (hj : j < (L.filter q).length), i ≠ j →
          ¬ ((GetElem.getElem (L.filter q) i hi).mem x y = true ∧
             (GetElem.getElem (L.filter q) j hj).mem x y = true) := by
    intro L
    induction L with
    | nil => intro _ _ i _ hi; cases hi
    | cons a rest ih =>
        intro hdisj q
        have hdisj_r : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i ≠ j →
            ¬ ((rest[i]'hi).mem x y = true ∧ (rest[j]'hj).mem x y = true) := fun i j hi hj hne =>
          hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
        rcases Bool.eq_false_or_eq_true (q a) with hqa | hqa
        · intro i j hi hj hne
          simp only [List.filter_cons_of_pos hqa] at hi hj ⊢
          cases i with
          | zero =>
              cases j with
              | zero => exact absurd rfl hne
              | succ j' =>
                  rintro ⟨ha, hj'⟩
                  have hj'_lt : j' < (rest.filter q).length := Nat.lt_of_succ_lt_succ hj
                  have hmem : GetElem.getElem (rest.filter q) j' hj'_lt ∈ rest :=
                    (List.mem_filter.mp (List.getElem_mem hj'_lt)).1
                  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
                  have hj'' : (rest[idx]'hidx).mem x y = true := by simpa [heq] using hj'
                  exact hdisj 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (by omega)
                    ⟨ha, hj''⟩
          | succ i' =>
              cases j with
              | zero =>
                  rintro ⟨hi', ha⟩
                  have hi'_lt : i' < (rest.filter q).length := Nat.lt_of_succ_lt_succ hi
                  have hmem : GetElem.getElem (rest.filter q) i' hi'_lt ∈ rest :=
                    (List.mem_filter.mp (List.getElem_mem hi'_lt)).1
                  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
                  have hi'' : (rest[idx]'hidx).mem x y = true := by simpa [heq] using hi'
                  exact hdisj 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (by omega)
                    ⟨ha, hi''⟩
              | succ j' =>
                  exact ih hdisj_r q i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                    (by omega)
        · intro i j hi hj hne
          have hqan : ¬ q a = true := by simp [hqa]
          simp only [List.filter_cons_of_neg hqan] at hi hj ⊢
          exact ih hdisj_r q i j hi hj hne
  rw [huniq _ (hdisj_filt P.parts (fun i j hi hj hne => P.disjoint i j hi hj hne x y) _)]
  have hiff : (∃ r ∈ P.parts.filter (fun r => r.val == false), r.mem x y = true) ↔
      π.eval x y = false := by
    constructor
    · rintro ⟨r, hr, hmem⟩
      have hmemP := (List.mem_filter.mp hr).1
      have hval : r.val = false := beq_iff_eq.mp (List.mem_filter.mp hr).2
      rw [P.monochromatic r hmemP x y hmem, hval]
    · intro hev
      obtain ⟨r, hr, hmem⟩ := P.covers x y
      have hval : r.val = false := (P.monochromatic r hr x y hmem).symm.trans hev
      refine ⟨r, List.mem_filter.mpr ⟨hr, by simp [hval]⟩, hmem⟩
  by_cases hev : π.eval x y = false
  · simp only [hev, ite_true, hiff.mpr hev]
  · have hnot : ¬ ∃ r ∈ P.parts.filter (fun r => r.val == false), r.mem x y = true :=
      fun h => hev (hiff.mp h)
    have hevt : π.eval x y = true := Bool.eq_true_of_not_eq_false hev
    simp only [hevt, Bool.true_eq_false, ite_false, hnot]

/-- **General Corruption-to-Randomized-CC Lower Bound (`randCC_lb_of_zero_corruption`):**
If `μ₀` is supported on `F = false`, `μ₁` on `F = true`, and every rectangle satisfies
`rectMass μ₀ A B ≤ (9 / 5) * rectMass μ₁ A B + B_err`, then any `(1 / 3)`-error randomized
protocol of cost `c` satisfies `(1 / 42 : ℝ) ≤ (5 / 14 : ℝ) * (2 : ℝ) ^ c * B_err`. -/
theorem randCC_lb_of_zero_corruption {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {F : X → Y → Bool}
    {μ₀ μ₁ : X × Y → ℝ} (h₀ : IsDist μ₀) (h₁ : IsDist μ₁)
    (hsupp₀ : ∀ x y, F x y = true → μ₀ (x, y) = 0)
    (hsupp₁ : ∀ x y, F x y = false → μ₁ (x, y) = 0)
    {B_err : ℝ} (hB_nn : 0 ≤ B_err)
    (hcorr : ∀ (A : X → Bool) (B : Y → Bool),
      rectMass μ₀ A B ≤ (9 / 5 : ℝ) * rectMass μ₁ A B + B_err)
    {c : Nat} (hcc : HasRandCCCost F (1 / 3 : ℝ) c) :
    (1 / 42 : ℝ) ≤ (5 / 14 : ℝ) * (2 : ℝ) ^ c * B_err := by
  classical
  let ν : InputDist (X × Y) :=
    { prob := fun p => (5 / 14 : ℝ) * μ₀ p + (9 / 14 : ℝ) * μ₁ p
      nonneg := fun p => by
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 14) (h₀.nonneg p),
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 14) (h₁.nonneg p)]
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          h₀.sum_eq_one, h₁.sum_eq_one]
        norm_num }
  obtain ⟨π, hcost, herr⟩ := (minimax_randCC_iff_distCC F (1 / 3 : ℝ) c).mp hcc ν
  have hcomp : π.ComputesFn π.eval := fun _ _ => rfl
  let P := detComm_to_rectPartition π hcomp
  let L0 := P.parts.filter fun r => r.val == false
  have hL0_len : L0.length ≤ 2 ^ c := by
    have h1 : L0.length ≤ P.parts.length := List.length_filter_le _ _
    have h2 : P.parts.length ≤ 2 ^ π.ccCost := by
      have hsize := PNP.DeterministicQueryLiftingCore.detComm_to_rectPartition_size π hcomp
      change (detComm_to_rectPartition π hcomp).size ≤ 2 ^ π.ccCost
      rw [hsize]
      exact π.leafCount_le_two_pow_ccCost
    have h3 : 2 ^ π.ccCost ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hcost
    omega
  have hlist_corr : (L0.map fun r => rectMass μ₀ r.A r.B).sum ≤
      (9 / 5 : ℝ) * (L0.map fun r => rectMass μ₁ r.A r.B).sum + (L0.length : ℝ) * B_err := by
    have haux : ∀ (L : List (MonoRect X Y Bool)),
        (L.map fun r => rectMass μ₀ r.A r.B).sum ≤
          (9 / 5 : ℝ) * (L.map fun r => rectMass μ₁ r.A r.B).sum + (L.length : ℝ) * B_err := by
      intro L
      induction L with
      | nil => simp
      | cons r rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hcorr r.A r.B]
    exact haux L0
  have hm0_eq := sum_det_false_eq_sum_rectMass π μ₀
  have hm1_eq := sum_det_false_eq_sum_rectMass π μ₁
  let m0 : ℝ := ∑ p : X × Y, if π.eval p.1 p.2 = false then μ₀ p else 0
  let m1 : ℝ := ∑ p : X × Y, if π.eval p.1 p.2 = false then μ₁ p else 0
  have hcorr_m : m0 ≤ (9 / 5 : ℝ) * m1 + (2 : ℝ) ^ c * B_err := by
    have hlenR : (L0.length : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast hL0_len
    have hmul : (L0.length : ℝ) * B_err ≤ (2 : ℝ) ^ c * B_err :=
      mul_le_mul_of_nonneg_right hlenR hB_nn
    dsimp only [m0, m1]
    rw [hm0_eq, hm1_eq]
    linarith
  have herr_eq : detCommDistErr π F ν = (5 / 14 : ℝ) * (1 - m0) + (9 / 14 : ℝ) * m1 := by
    unfold detCommDistErr InputDist.expect
    dsimp only [ν]
    trans (∑ p : X × Y,
      ((5 / 14 : ℝ) * (if π.eval p.1 p.2 = true then μ₀ p else 0) +
       (9 / 14 : ℝ) * (if π.eval p.1 p.2 = false then μ₁ p else 0)))
    · refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
      cases hF : F x y <;> cases hπ : π.eval x y
      · simp [hsupp₁ x y hF]
      · simp [hsupp₁ x y hF]
      · simp [hsupp₀ x y hF]
      · simp [hsupp₀ x y hF]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hcomp0 : (∑ p : X × Y, if π.eval p.1 p.2 = true then μ₀ p else 0) = 1 - m0 := by
        have htot : (∑ p : X × Y, if π.eval p.1 p.2 = true then μ₀ p else 0) + m0 = 1 := by
          dsimp only [m0]
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ p : X × Y,
              (if π.eval p.1 p.2 = true then μ₀ p else 0) +
              (if π.eval p.1 p.2 = false then μ₀ p else 0) = μ₀ p := fun p => by
            cases π.eval p.1 p.2 <;> simp
          simp_rw [hpt]
          exact h₀.sum_eq_one
        linarith
      rw [hcomp0]
  rw [herr_eq] at herr
  linarith

/-- **Unconditional `Ω(m)` Randomized Communication Lower Bound for `Sink_m ◦ XOR`
(`sinkXOR_randCC_lb`):**
For every `m : Nat` and `c : Nat`, if `HasRandCCCost (sinkXORFn m) (1 / 3) c`, then
`m ≤ 262144 * (c + 6)`. -/
theorem sinkXOR_randCC_lb (m c : Nat)
    (hcc : HasRandCCCost (sinkXORFn m) (1 / 3 : ℝ) c) :
    m ≤ 262144 * (c + 6) := by
  by_cases hm : 10 ≤ m
  · have hsupp0 : ∀ x y : Assignment (m.choose 2),
        sinkXORFn m x y = true → sinkZeroDist m (x, y) = 0 := by
      intro x y h
      unfold sinkZeroDist unifFinset
      have hnot : (x, y) ∉ Finset.univ.filter
          (fun p : Assignment (m.choose 2) × Assignment (m.choose 2) =>
            sinkXORFn m p.1 p.2 = false) := by
        simp [h]
      simp [hnot]
    have hsupp1 : ∀ x y : Assignment (m.choose 2),
        sinkXORFn m x y = false → sinkOneDist m (x, y) = 0 := by
      intro x y h
      unfold sinkOneDist unifFinset
      have hnot : (x, y) ∉ Finset.univ.filter
          (fun p : Assignment (m.choose 2) × Assignment (m.choose 2) =>
            sinkXORFn m p.1 p.2 = true) := by
        simp [h]
      simp [hnot]
    have hbound := randCC_lb_of_zero_corruption (isDist_sinkZeroDist hm)
      (isDist_sinkOneDist (by omega)) hsupp0 hsupp1
      (B_err := (10 / 9 : ℝ) * ((2 : ℝ) ^ (m / 262144))⁻¹)
      (by positivity) (sinkXOR_rectangle_corruption hm) hcc
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m / 262144) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbound hpow_pos.le
    have hcancel : (5 / 14 : ℝ) * (2 : ℝ) ^ c *
        ((10 / 9 : ℝ) * ((2 : ℝ) ^ (m / 262144))⁻¹) * (2 : ℝ) ^ (m / 262144) =
        (25 / 63 : ℝ) * (2 : ℝ) ^ c := by
      field_simp [hpow_pos.ne']
      ring
    rw [hcancel] at hmul
    have hpow_le : (2 : ℝ) ^ (m / 262144) ≤ (2 : ℝ) ^ (c + 5) := by
      have h32 : (2 : ℝ) ^ (c + 5) = 32 * (2 : ℝ) ^ c := by rw [pow_add]; norm_num; ring
      have hc_nn : (0 : ℝ) ≤ (2 : ℝ) ^ c := by positivity
      linarith
    have hnat_pow : 2 ^ (m / 262144) ≤ 2 ^ (c + 5) := by exact_mod_cast hpow_le
    have hdiv_le : m / 262144 ≤ c + 5 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat_pow
    omega
  · omega

/-- Negating the Boolean output of a deterministic protocol preserves `ccCost`. -/
def negBoolProtocol {X Y : Type} : DetCommProtocol X Y Bool → DetCommProtocol X Y Bool
  | .leaf b => .leaf (!b)
  | .alice f l r => .alice f (negBoolProtocol l) (negBoolProtocol r)
  | .bob g l r => .bob g (negBoolProtocol l) (negBoolProtocol r)

/-- `negBoolProtocol` negates the output on every input pair. -/
theorem negBoolProtocol_eval {X Y : Type} (π : DetCommProtocol X Y Bool) (x : X) (y : Y) :
    (negBoolProtocol π).eval x y = !(π.eval x y) := by
  induction π with
  | leaf b => rfl
  | alice f l r ihl ihr =>
      dsimp only [negBoolProtocol, DetCommProtocol.eval]
      cases f x <;> simp [ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [negBoolProtocol, DetCommProtocol.eval]
      cases g y <;> simp [ihl, ihr]

/-- `negBoolProtocol` preserves communication cost identically. -/
theorem negBoolProtocol_ccCost {X Y : Type} (π : DetCommProtocol X Y Bool) :
    (negBoolProtocol π).ccCost = π.ccCost := by
  induction π with
  | leaf b => rfl
  | alice f l r ihl ihr => simp [negBoolProtocol, DetCommProtocol.ccCost, ihl, ihr]
  | bob g l r ihl ihr => simp [negBoolProtocol, DetCommProtocol.ccCost, ihl, ihr]

/-- **Unconditional `Ω(m)` Randomized Communication Lower Bound for `¬(Sink_m ◦ XOR)`
(`noSinkXOR_randCC_lb`):**
Negating outputs costs zero communication bits, so `HasRandCCCost (noSinkXORFn m) (1 / 3) c`
implies `m ≤ 262144 * (c + 6)`. -/
theorem noSinkXOR_randCC_lb (m c : Nat)
    (hcc : HasRandCCCost (noSinkXORFn m) (1 / 3 : ℝ) c) :
    m ≤ 262144 * (c + 6) := by
  apply sinkXOR_randCC_lb m c
  obtain ⟨P, hcost, herr⟩ := hcc
  refine ⟨P.map negBoolProtocol, ?_, fun x y => ?_⟩
  · refine PNP.RandomizedQueryAndCommCore.RandCommProtocol.cost_le_of_all _ c fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [negBoolProtocol_ccCost]
    exact (P.ccCost_le_cost e₀ he₀).trans hcost
  · dsimp only [PNP.RandomizedQueryAndCommCore.RandCommProtocol.fnErrProb]
    rw [PNP.RandomizedQueryAndCommCore.FinDist.expect_map]
    refine le_trans (le_of_eq ?_) (herr x y)
    dsimp only [PNP.RandomizedQueryAndCommCore.RandCommProtocol.fnErrProb]
    refine P.expect_congr fun e _ => ?_
    rw [negBoolProtocol_eval]
    unfold noSinkXORFn
    cases e.2.eval x y <;> cases sinkXORFn m x y <;> simp

/-! ## Section 4: Layer-Cake Decomposition & `2^{Ω(m)}` Approximate Nonnegative Rank Lower Bound -/

/-- **Finite Peel-Off Layer-Cake Decomposition (1D):**
Any nonnegative function `u : X → ℝ` on a finite type `X` is a nonnegative linear combination of
Boolean indicators `A : X → Bool` whose weights sum to `max_x u x` (bounded by `U_max`). -/
theorem finite_layerCake_1d {X : Type} [Fintype X] (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (U_max : ℝ) (hU : ∀ x, u x ≤ U_max) (hU_nn : 0 ≤ U_max) :
    ∃ (L : List (ℝ × (X → Bool))),
      (∀ e ∈ L, 0 ≤ e.1) ∧
      (L.map Prod.fst).sum ≤ U_max ∧
      ∀ x : X, u x = (L.map fun e => if e.2 x then e.1 else 0).sum := by
  classical
  have haux : ∀ (k : Nat) (f : X → ℝ),
      (∀ x, 0 ≤ f x) →
      (Finset.univ.filter fun x : X => 0 < f x).card ≤ k →
      ∀ (M : ℝ), (∀ x, f x ≤ M) → 0 ≤ M →
        ∃ (L : List (ℝ × (X → Bool))),
          (∀ e ∈ L, 0 ≤ e.1) ∧
          (L.map Prod.fst).sum ≤ M ∧
          ∀ x : X, f x = (L.map fun e => if e.2 x then e.1 else 0).sum := by
    intro k
    induction k with
    | zero =>
        intro f hf hcard M _ hM_nn
        refine ⟨[], ?_, by simpa using hM_nn, fun x => ?_⟩
        · intro _ h; cases h
        · have hnot : x ∉ Finset.univ.filter (fun x : X => 0 < f x) := by
            have hemp : (Finset.univ.filter fun x : X => 0 < f x) = ∅ :=
              Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
            rw [hemp]; exact Finset.notMem_empty x
          have hle0 : f x ≤ 0 := le_of_not_gt fun hpos =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩)
          simp [le_antisymm hle0 (hf x)]
    | succ k ih =>
        intro f hf hcard M hM hM_nn
        let supp := Finset.univ.filter fun x : X => 0 < f x
        by_cases hemp : supp = ∅
        · refine ⟨[], ?_, by simpa using hM_nn, fun x => ?_⟩
          · intro _ h; cases h
          · have hle0 : f x ≤ 0 := le_of_not_gt fun hpos => by
              have : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩
              rw [hemp] at this; exact Finset.notMem_empty x this
            simp [le_antisymm hle0 (hf x)]
        · have hne : supp.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image supp f hne
          let s : ℝ := f x₀
          have hs_pos : 0 < s := (Finset.mem_filter.mp hx₀).2
          have hs_le_M : s ≤ M := hM x₀
          let A : X → Bool := fun x => decide (0 < f x)
          let f' : X → ℝ := fun x => if 0 < f x then f x - s else 0
          have hf'_nn : ∀ x, 0 ≤ f' x := by
            intro x
            dsimp only [f']
            split_ifs with hpos
            · have hmem : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩
              linarith [hmin x hmem]
            · exact le_rfl
          have hf'_le : ∀ x, f' x ≤ M - s := by
            intro x
            dsimp only [f']
            split_ifs
            · linarith [hM x]
            · linarith
          have hsupp'_sub : (Finset.univ.filter fun x : X => 0 < f' x) ⊆ supp.erase x₀ := by
            intro x hx
            have hpos' : 0 < f' x := (Finset.mem_filter.mp hx).2
            have hpos : 0 < f x := by
              by_contra hle
              simp [f', hle] at hpos'
            have hne_x : x ≠ x₀ := by
              intro heq; subst heq
              simp [f', s, hs_pos] at hpos'
            exact Finset.mem_erase.mpr ⟨hne_x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩⟩
          have hcard' : (Finset.univ.filter fun x : X => 0 < f' x).card ≤ k := by
            have h1 := Finset.card_le_card hsupp'_sub
            rw [Finset.card_erase_of_mem hx₀] at h1
            have hsc : supp.card ≤ k + 1 := hcard
            omega
          obtain ⟨L', hL'_nn, hL'_sum, hL'_eq⟩ := ih f' hf'_nn hcard' (M - s) hf'_le (by linarith)
          refine ⟨(s, A) :: L', ?_, ?_, fun x => ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | hrest
            · exact hs_pos.le
            · exact hL'_nn e hrest
          · simp only [List.map_cons, List.sum_cons]
            linarith
          · simp only [List.map_cons, List.sum_cons, ← hL'_eq x]
            dsimp only [A, f']
            by_cases hpos : 0 < f x
            · simp [hpos]
            · have hf0 : f x = 0 := le_antisymm (le_of_not_gt hpos) (hf x)
              simp [hf0]
  exact haux (Fintype.card X) u hu (Finset.card_le_univ _) U_max hU hU_nn

/-- **2D Layer-Cake Corruption Lifting (`layerCake_nonneg_rank_one`):**
Any rectangle corruption inequality `rectMass μ₀ A B ≤ α * rectMass μ₁ A B + B_err` lifts
automatically to every nonnegative rank-`1` matrix `u · vᵀ` bounded entrywise by `M_max`. -/
theorem layerCake_nonneg_rank_one {X Y : Type} [Fintype X] [Fintype Y]
    {μ₀ μ₁ : X × Y → ℝ} {α B_err M_max : ℝ} (hB_nn : 0 ≤ B_err) (hM_nn : 0 ≤ M_max)
    (hcorr : ∀ (A : X → Bool) (B : Y → Bool),
      rectMass μ₀ A B ≤ α * rectMass μ₁ A B + B_err)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (huv_le : ∀ x y, u x * v y ≤ M_max) :
    (∑ p : X × Y, μ₀ p * (u p.1 * v p.2)) ≤
      α * (∑ p : X × Y, μ₁ p * (u p.1 * v p.2)) + M_max * B_err := by
  classical
  by_cases hu0 : ∀ x, u x = 0
  · have hzero : ∀ p : X × Y, u p.1 * v p.2 = 0 := fun p => by simp [hu0 p.1]
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]
    have hnn : 0 ≤ M_max * B_err := mul_nonneg hM_nn hB_nn
    linarith
  · push Not at hu0
    obtain ⟨x_any, hx_ne⟩ := hu0
    have hneX : (Finset.univ : Finset X).Nonempty := ⟨x_any, Finset.mem_univ _⟩
    obtain ⟨x_max, _, hx_max⟩ := Finset.exists_max_image Finset.univ u hneX
    let Umax : ℝ := u x_max
    have hUmax_pos : 0 < Umax := lt_of_lt_of_le (lt_of_le_of_ne (hu x_any) (Ne.symm hx_ne))
      (hx_max x_any (Finset.mem_univ _))
    let Vmax : ℝ := M_max / Umax
    have hVmax_nn : 0 ≤ Vmax := div_nonneg hM_nn hUmax_pos.le
    have hv_le : ∀ y : Y, v y ≤ Vmax := fun y => by
      dsimp only [Vmax]
      rw [le_div_iff₀ hUmax_pos, mul_comm]
      exact huv_le x_max y
    obtain ⟨Lu, hLu_nn, hLu_sum, hLu_eq⟩ :=
      finite_layerCake_1d u hu Umax (fun x => hx_max x (Finset.mem_univ x)) hUmax_pos.le
    obtain ⟨Lv, hLv_nn, hLv_sum, hLv_eq⟩ :=
      finite_layerCake_1d v hv Vmax hv_le hVmax_nn
    have hdecomp : ∀ (μ : X × Y → ℝ),
        (∑ p : X × Y, μ p * (u p.1 * v p.2)) =
          (Lu.map fun eu => (Lv.map fun ev => (eu.1 * ev.1) * rectMass μ eu.2 ev.2).sum).sum := by
      intro μ
      have hinner : ∀ (L1 : List (ℝ × (X → Bool))) (L2 : List (ℝ × (Y → Bool))),
          (L1.map fun eu => (L2.map fun ev => (eu.1 * ev.1) * rectMass μ eu.2 ev.2).sum).sum =
            ∑ p : X × Y, μ p *
              ((L1.map fun eu => if eu.2 p.1 then eu.1 else 0).sum *
               (L2.map fun ev => if ev.2 p.2 then ev.1 else 0).sum) := by
        intro L1 L2
        induction L1 with
        | nil => simp
        | cons e1 r1 ih1 =>
            simp only [List.map_cons, List.sum_cons, ih1]
            have hstep : (L2.map fun ev => (e1.1 * ev.1) * rectMass μ e1.2 ev.2).sum =
                ∑ p : X × Y, μ p *
                  ((if e1.2 p.1 then e1.1 else 0) *
                   (L2.map fun ev => if ev.2 p.2 then ev.1 else 0).sum) := by
              clear ih1
              induction L2 with
              | nil => simp
              | cons e2 r2 ih2 =>
                  simp only [List.map_cons, List.sum_cons]
                  rw [ih2]
                  have hterm : (e1.1 * e2.1) * rectMass μ e1.2 e2.2 =
                      ∑ p : X × Y, μ p * ((if e1.2 p.1 then e1.1 else 0) *
                        (if e2.2 p.2 then e2.1 else 0)) := by
                    unfold rectMass
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    (cases e1.2 p.1 <;> cases e2.2 p.2 <;> simp); ring
                  rw [hterm, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun p _ => by ring
            rw [hstep, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => by ring
      rw [hinner Lu Lv]
      refine Finset.sum_congr rfl fun p _ => by rw [← hLu_eq p.1, ← hLv_eq p.2]
    rw [hdecomp μ₀, hdecomp μ₁]
    have hsum_ineq : ∀ (L1 : List (ℝ × (X → Bool))) (L2 : List (ℝ × (Y → Bool))),
        (∀ e ∈ L1, 0 ≤ e.1) → (∀ e ∈ L2, 0 ≤ e.1) →
        (L1.map fun eu => (L2.map fun ev => (eu.1 * ev.1) * rectMass μ₀ eu.2 ev.2).sum).sum ≤
          α * (L1.map fun eu => (L2.map fun ev => (eu.1 * ev.1) * rectMass μ₁ eu.2 ev.2).sum).sum +
          ((L1.map Prod.fst).sum * (L2.map Prod.fst).sum) * B_err := by
      intro L1 L2 h1 h2
      induction L1 with
      | nil => simp
      | cons e1 r1 ih1 =>
          simp only [List.map_cons, List.sum_cons]
          have hih := ih1 fun e he => h1 e (List.mem_cons_of_mem e1 he)
          have he1 : 0 ≤ e1.1 := h1 e1 List.mem_cons_self
          have hrow : (L2.map fun ev => (e1.1 * ev.1) * rectMass μ₀ e1.2 ev.2).sum ≤
              α * (L2.map fun ev => (e1.1 * ev.1) * rectMass μ₁ e1.2 ev.2).sum +
              (e1.1 * (L2.map Prod.fst).sum) * B_err := by
            clear ih1 hih
            induction L2 with
            | nil => simp
            | cons e2 r2 ih2 =>
                simp only [List.map_cons, List.sum_cons]
                have he2 : 0 ≤ e2.1 := h2 e2 List.mem_cons_self
                have hih2 := ih2 fun e he => h2 e (List.mem_cons_of_mem e2 he)
                have hpt := mul_le_mul_of_nonneg_left (hcorr e1.2 e2.2) (mul_nonneg he1 he2)
                have hmul_eq : (e1.1 * e2.1) * (α * rectMass μ₁ e1.2 e2.2 + B_err) =
                    α * ((e1.1 * e2.1) * rectMass μ₁ e1.2 e2.2) + (e1.1 * e2.1) * B_err := by ring
                rw [hmul_eq] at hpt
                have hdist : (e1.1 * (e2.1 + (r2.map Prod.fst).sum)) * B_err =
                    (e1.1 * e2.1) * B_err + (e1.1 * (r2.map Prod.fst).sum) * B_err := by ring
                have hdist_a : α * ((e1.1 * e2.1) * rectMass μ₁ e1.2 e2.2 +
                    (r2.map fun ev => (e1.1 * ev.1) * rectMass μ₁ e1.2 ev.2).sum) =
                    α * ((e1.1 * e2.1) * rectMass μ₁ e1.2 e2.2) +
                    α * (r2.map fun ev => (e1.1 * ev.1) * rectMass μ₁ e1.2 ev.2).sum := by ring
                linarith
          have hdist1 : ((e1.1 + (r1.map Prod.fst).sum) * (L2.map Prod.fst).sum) * B_err =
              (e1.1 * (L2.map Prod.fst).sum) * B_err +
              ((r1.map Prod.fst).sum * (L2.map Prod.fst).sum) * B_err := by ring
          have hdist1_a : α * ((L2.map fun ev => (e1.1 * ev.1) * rectMass μ₁ e1.2 ev.2).sum +
              (r1.map fun eu => (L2.map fun ev => (eu.1 * ev.1) * rectMass μ₁ eu.2 ev.2).sum).sum) =
              α * (L2.map fun ev => (e1.1 * ev.1) * rectMass μ₁ e1.2 ev.2).sum +
              α * (r1.map fun eu => (L2.map fun ev => (eu.1 * ev.1) * rectMass μ₁ eu.2 ev.2).sum).sum := by ring
          linarith
    have hmain := hsum_ineq Lu Lv hLu_nn hLv_nn
    have hLu_sum_nn : 0 ≤ (Lu.map Prod.fst).sum := by
      have : ∀ L : List (ℝ × (X → Bool)), (∀ e ∈ L, 0 ≤ e.1) → 0 ≤ (L.map Prod.fst).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a r ih =>
            intro h; simp only [List.map_cons, List.sum_cons]
            exact add_nonneg (h a List.mem_cons_self) (ih fun e he => h e (List.mem_cons_of_mem a he))
      exact this Lu hLu_nn
    have hLv_sum_nn : 0 ≤ (Lv.map Prod.fst).sum := by
      have : ∀ L : List (ℝ × (Y → Bool)), (∀ e ∈ L, 0 ≤ e.1) → 0 ≤ (L.map Prod.fst).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a r ih =>
            intro h; simp only [List.map_cons, List.sum_cons]
            exact add_nonneg (h a List.mem_cons_self) (ih fun e he => h e (List.mem_cons_of_mem a he))
      exact this Lv hLv_nn
    have hprod_le : (Lu.map Prod.fst).sum * (Lv.map Prod.fst).sum ≤ M_max := by
      calc
        (Lu.map Prod.fst).sum * (Lv.map Prod.fst).sum ≤ Umax * Vmax :=
          mul_le_mul hLu_sum hLv_sum hLv_sum_nn hUmax_pos.le
        _ = M_max := by dsimp only [Vmax]; field_simp [hUmax_pos.ne']
    have hmul_B := mul_le_mul_of_nonneg_right hprod_le hB_nn
    linarith

/-- **Exponential `2^{Ω(m)}` Approximate Nonnegative Rank Lower Bound for `¬(Sink_m ◦ XOR)`
(`noSinkXOR_approxNonnegRank_lb`):**
For every `m ≥ 10` and `r : Nat`, if `HasApproxNonnegRankLe (noSinkXORMatrix m) (1 / 3) r`, then
`2 ^ (m / 262144) ≤ 23 * r`. -/
theorem noSinkXOR_approxNonnegRank_lb {m r : Nat} (hm : 10 ≤ m)
    (h : HasApproxNonnegRankLe (noSinkXORMatrix m) (1 / 3 : ℝ) r) :
    2 ^ (m / 262144) ≤ 23 * r := by
  obtain ⟨A, ⟨U, V, hU, hV, hA_eq⟩, herr⟩ := h
  let μ₀ := sinkZeroDist m
  let μ₁ := sinkOneDist m
  have hμ₀ : IsDist μ₀ := isDist_sinkZeroDist hm
  have hμ₁ : IsDist μ₁ := isDist_sinkOneDist (by omega)
  let B_err : ℝ := (10 / 9 : ℝ) * ((2 : ℝ) ^ (m / 262144))⁻¹
  have hB_nn : 0 ≤ B_err := by positivity
  have hA_le : ∀ x y, A x y ≤ (4 / 3 : ℝ) := by
    intro x y
    have h1 := (abs_sub_le_iff.mp (herr x y)).1
    have hM1 : noSinkXORMatrix m x y ≤ 1 := by
      rw [PNP.SinkXORFourierApproxCore.noSinkXORMatrix_apply]
      split_ifs <;> norm_num
    linarith
  have hterm : ∀ i : Fin r,
      (∑ p : Assignment (m.choose 2) × Assignment (m.choose 2), μ₀ p * (U i p.1 * V i p.2)) ≤
        (9 / 5 : ℝ) *
          (∑ p : Assignment (m.choose 2) × Assignment (m.choose 2), μ₁ p * (U i p.1 * V i p.2)) +
        (4 / 3 : ℝ) * B_err := by
    intro i
    refine layerCake_nonneg_rank_one hB_nn (by norm_num : (0 : ℝ) ≤ 4 / 3)
      (sinkXOR_rectangle_corruption hm) (U i) (V i)
      (fun x => hU i x) (fun y => hV i y) fun x y => ?_
    have hsingle : U i x * V i y ≤ A x y := by
      rw [hA_eq, Matrix.sum_apply]
      exact Finset.single_le_sum (f := fun j : Fin r => Matrix.vecMulVec (U j) (V j) x y)
        (fun j _ => mul_nonneg (hU j x) (hV j y)) (Finset.mem_univ i)
    exact hsingle.trans (hA_le x y)
  have hsum_all :
      (∑ p : Assignment (m.choose 2) × Assignment (m.choose 2), μ₀ p * A p.1 p.2) ≤
        (9 / 5 : ℝ) *
          (∑ p : Assignment (m.choose 2) × Assignment (m.choose 2), μ₁ p * A p.1 p.2) +
        (r : ℝ) * ((4 / 3 : ℝ) * B_err) := by
    have hrew : ∀ (μ : Assignment (m.choose 2) × Assignment (m.choose 2) → ℝ),
        (∑ p, μ p * A p.1 p.2) = ∑ i : Fin r, ∑ p, μ p * (U i p.1 * V i p.2) := by
      intro μ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hA_eq, Matrix.sum_apply, Finset.mul_sum]
      rfl
    rw [hrew μ₀, hrew μ₁]
    calc
      ∑ i : Fin r, ∑ p, μ₀ p * (U i p.1 * V i p.2)
          ≤ ∑ i : Fin r, ((9 / 5 : ℝ) * (∑ p, μ₁ p * (U i p.1 * V i p.2)) + (4 / 3 : ℝ) * B_err) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = (9 / 5 : ℝ) * (∑ i : Fin r, ∑ p, μ₁ p * (U i p.1 * V i p.2)) +
            (r : ℝ) * ((4 / 3 : ℝ) * B_err) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
  have hE0 : (2 / 3 : ℝ) ≤ ∑ p, μ₀ p * A p.1 p.2 := by
    calc
      (2 / 3 : ℝ) = ∑ p, μ₀ p * (2 / 3 : ℝ) := by rw [← Finset.sum_mul, hμ₀.sum_eq_one, one_mul]
      _ ≤ ∑ p, μ₀ p * A p.1 p.2 := by
            refine Finset.sum_le_sum fun ⟨x, y⟩ _ => ?_
            by_cases h0 : sinkXORFn m x y = false
            · have hM : noSinkXORMatrix m x y = 1 := by
                rw [PNP.SinkXORFourierApproxCore.noSinkXORMatrix_apply]
                simp [noSinkXORFn, h0]
              have hA_ge : (2 / 3 : ℝ) ≤ A x y := by
                have := (abs_sub_le_iff.mp (herr x y)).2
                linarith
              exact mul_le_mul_of_nonneg_left hA_ge (hμ₀.nonneg (x, y))
            · have hμ0 : μ₀ (x, y) = 0 := by
                dsimp only [μ₀, sinkZeroDist, unifFinset]
                have hnot : (x, y) ∉ Finset.univ.filter
                    (fun p : Assignment (m.choose 2) × Assignment (m.choose 2) =>
                      sinkXORFn m p.1 p.2 = false) := by simp [h0]
                simp [hnot]
              simp [hμ0]
  have hE1 : ∑ p, μ₁ p * A p.1 p.2 ≤ (1 / 3 : ℝ) := by
    calc
      ∑ p, μ₁ p * A p.1 p.2
          ≤ ∑ p, μ₁ p * (1 / 3 : ℝ) := by
            refine Finset.sum_le_sum fun ⟨x, y⟩ _ => ?_
            by_cases h1 : sinkXORFn m x y = true
            · have hM : noSinkXORMatrix m x y = 0 := by
                rw [PNP.SinkXORFourierApproxCore.noSinkXORMatrix_apply]
                simp [noSinkXORFn, h1]
              have hA_le' : A x y ≤ (1 / 3 : ℝ) := by
                have := (abs_sub_le_iff.mp (herr x y)).1
                linarith
              exact mul_le_mul_of_nonneg_left hA_le' (hμ₁.nonneg (x, y))
            · have hμ1 : μ₁ (x, y) = 0 := by
                dsimp only [μ₁, sinkOneDist, unifFinset]
                have hnot : (x, y) ∉ Finset.univ.filter
                    (fun p : Assignment (m.choose 2) × Assignment (m.choose 2) =>
                      sinkXORFn m p.1 p.2 = true) := by simp [h1]
                simp [hnot]
              simp [hμ1]
      _ = (1 / 3 : ℝ) := by rw [← Finset.sum_mul, hμ₁.sum_eq_one, one_mul]
  have hcomb : (1 / 15 : ℝ) ≤ (r : ℝ) * ((4 / 3 : ℝ) * B_err) := by linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m / 262144) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcomb hpow_pos.le
  have hcancel : (r : ℝ) * ((4 / 3 : ℝ) * B_err) * (2 : ℝ) ^ (m / 262144) =
      (40 / 27 : ℝ) * (r : ℝ) := by
    dsimp only [B_err]; field_simp [hpow_pos.ne']; ring
  rw [hcancel] at hmul
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hR : (2 : ℝ) ^ (m / 262144) ≤ 23 * (r : ℝ) := by linarith
  exact_mod_cast hR

/-- `approxNonnegRank` lower bound for `noSinkXORMatrix m` (`m ≥ 10`):
`2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3) (noSinkXORMatrix m)`. -/
theorem noSinkXOR_approxNonnegRank_ge {m : Nat} (hm : 10 ≤ m) :
    2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3 : ℝ) (noSinkXORMatrix m) := by
  have hex : ∃ r : Nat, HasApproxNonnegRankLe (noSinkXORMatrix m) (1 / 3 : ℝ) r := by
    have hnn_self : HasNonnegRank (noSinkXORMatrix m) (Fintype.card (Assignment (m.choose 2))) := by
      refine PNP.ConicalJuntaAndNonnegRankCore.hasNonnegRank_card_rows (noSinkXORMatrix m) fun x y => ?_
      rw [PNP.SinkXORFourierApproxCore.noSinkXORMatrix_apply]
      split_ifs <;> norm_num
    exact ⟨_, noSinkXORMatrix m, hnn_self, fun x y => by norm_num⟩
  have hmem : HasApproxNonnegRankLe (noSinkXORMatrix m) (1 / 3 : ℝ)
      (approxNonnegRank (1 / 3 : ℝ) (noSinkXORMatrix m)) := Nat.sInf_mem hex
  exact noSinkXOR_approxNonnegRank_lb hm hmem

/-! ## Section 5: Exponential Refutation of Lee–Shraibman's Log-Approximate-Rank Conjecture -/

/-- **Lee–Shraibman Log-Approximate-Rank Conjecture (Integer-Log Formulation):**
Asserts that `R^{cc}_{1/3}(F) ≤ C · (⌈log₂(rk_{1/3}(M_F) + 2)⌉ + 1)^d` for all Boolean matrices `F`
with fixed constants `C, d`. -/
def LogApproxRankConjecture : Prop :=
  ∃ C d : Nat, 0 < C ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (F : X → Y → Bool),
      HasRandCCCost F (1 / 3 : ℝ)
        (C * (Nat.clog 2 (approxRank (1 / 3 : ℝ) (commMatrix ℝ F) + 2) + 1) ^ d)

/-- **Lee–Shraibman Log-Approximate-Rank Conjecture (Real-Log Formulation):**
Asserts that `R^{cc}_{1/3}(F) ≤ C · (log₂(rk_{1/3}(M_F) + 2) + 1)^d` for all Boolean matrices `F`. -/
def RealLogApproxRankConjecture : Prop :=
  ∃ (C : ℝ) (d : Nat), 0 < C ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (F : X → Y → Bool),
      ∃ c : Nat, HasRandCCCost F (1 / 3 : ℝ) c ∧
        (c : ℝ) ≤ C * (Real.logb 2 ((approxRank (1 / 3 : ℝ) (commMatrix ℝ F) + 2 : Nat) : ℝ) + 1) ^ d

/-- **Quartic Power Separation (`sinkXOR_quartic_approxRank_comm_gap`):**
For every `m ≥ 1` and every randomized `(1 / 3)`-error protocol of cost `c` for `Sink_m ◦ XOR`,
`rk_{1/3}(Sink_m ◦ XOR) ≤ 168 · (262144 · (c + 6))⁴`, i.e., `R^{cc}_{1/3} = Ω(rk_{1/3}^{1/4})`. -/
theorem sinkXOR_quartic_approxRank_comm_gap {m c : Nat} (hm : 1 ≤ m)
    (hcc : HasRandCCCost (sinkXORFn m) (1 / 3 : ℝ) c) :
    approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * (262144 * (c + 6)) ^ 4 := by
  have hub := cms_sinkXOR_approxRank_le_explicit hm
  have hlb := sinkXOR_randCC_lb m c hcc
  calc
    approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4 := hub
    _ ≤ 168 * (262144 * (c + 6)) ^ 4 := by gcongr

/-- Elementary exponential-over-polynomial domination on `Nat`: for every `A d : Nat`, there exists
`t ≥ 4` such that `A * (t + 1) ^ d < 2 ^ t`. -/
theorem exists_two_pow_gt_poly (A d : Nat) :
    ∃ t : Nat, 4 ≤ t ∧ A * (t + 1) ^ d < 2 ^ t := by
  let k := max 5 (A + 2 * d + 5)
  have hk_dom : A + d * (k + 1) < 2 ^ k := by
    have hsq : ∀ n : Nat, 5 ≤ n → n * n < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
          rw [pow_succ]
          nlinarith
    have hk5 : 5 ≤ k := le_max_left 5 _
    have hk_ge : A + 2 * d + 5 ≤ k := le_max_right 5 _
    have hsq_k := hsq k hk5
    have hbound : A + d * (k + 1) ≤ k * k := by nlinarith
    omega
  refine ⟨2 ^ k, ?_, ?_⟩
  · have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    omega
  · have hA_le : A < 2 ^ A := Nat.lt_two_pow_self
    have ht1 : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    calc
      A * (2 ^ k + 1) ^ d
          < 2 ^ A * (2 ^ (k + 1)) ^ d := by
            have h1 : A * (2 ^ k + 1) ^ d ≤ A * (2 ^ (k + 1)) ^ d :=
              Nat.mul_le_mul_left A (Nat.pow_le_pow_left ht1 d)
            have h2 : A * (2 ^ (k + 1)) ^ d < 2 ^ A * (2 ^ (k + 1)) ^ d :=
              Nat.mul_lt_mul_of_pos_right hA_le (by positivity)
            exact lt_of_le_of_lt h1 h2
      _ = 2 ^ (A + (k + 1) * d) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 ^ k) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            rw [mul_comm]; omega

/-- **Super-Polylogarithmic Approximate-Rank vs. Randomized-CC Separation
(`sinkXOR_superpolylog_approxRank_separation`):**
For every `C d : Nat`, there exists `m ≥ 10` such that every `(1 / 3)`-error randomized protocol
for `Sink_m ◦ XOR` requires communication strictly exceeding
`C · (⌈log₂(rk_{1/3}(Sink_m ◦ XOR) + 2)⌉ + 1)^d`. -/
theorem sinkXOR_superpolylog_approxRank_separation (C d : Nat) :
    ∃ m : Nat, 10 ≤ m ∧
      ∀ c : Nat, HasRandCCCost (sinkXORFn m) (1 / 3 : ℝ) c →
        C * (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) + 1) ^ d < c := by
  let A := 262144 * (C * 10 ^ d + 7)
  obtain ⟨t, ht4, hdom⟩ := exists_two_pow_gt_poly A d
  refine ⟨2 ^ t, ?_, fun c hcc => ?_⟩
  · have : 2 ^ 4 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht4
    omega
  · have hm1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hlb := sinkXOR_randCC_lb (2 ^ t) c hcc
    have hub := cms_sinkXOR_approxRank_le_explicit hm1
    have hrk_le : approxRank (1 / 3 : ℝ) (sinkXORMatrix (2 ^ t)) + 2 ≤ 2 ^ (4 * t + 8) := by
      have h168 : 168 * (2 ^ t) ^ 4 + 2 ≤ 256 * 2 ^ (4 * t) := by
        rw [← pow_mul, mul_comm t 4]
        have hpos : 1 ≤ 2 ^ (4 * t) := Nat.one_le_two_pow
        omega
      have h256 : 256 * 2 ^ (4 * t) = 2 ^ (4 * t + 8) := by
        rw [pow_add]; norm_num; ring
      omega
    have hclog_le : Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix (2 ^ t)) + 2) ≤ 4 * t + 8 := by
      calc
        Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix (2 ^ t)) + 2)
            ≤ Nat.clog 2 (2 ^ (4 * t + 8)) := Nat.clog_mono_right 2 hrk_le
        _ = 4 * t + 8 := Nat.clog_pow 2 (4 * t + 8) (by norm_num)
    have hbase_le : Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix (2 ^ t)) + 2) + 1 ≤
        10 * (t + 1) := by omega
    have hpow_le : (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix (2 ^ t)) + 2) + 1) ^ d ≤
        10 ^ d * (t + 1) ^ d := by
      calc
        (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix (2 ^ t)) + 2) + 1) ^ d
            ≤ (10 * (t + 1)) ^ d := Nat.pow_le_pow_left hbase_le d
        _ = 10 ^ d * (t + 1) ^ d := mul_pow 10 (t + 1) d
    have h1_le : 1 ≤ (t + 1) ^ d := Nat.one_le_pow d (t + 1) (Nat.succ_pos t)
    by_contra hle
    have hc_le : c ≤ C * (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix (2 ^ t)) + 2) + 1) ^ d :=
      Nat.le_of_not_lt hle
    have hc_bound : c + 6 ≤ (C * 10 ^ d + 7) * (t + 1) ^ d := by
      calc
        c + 6 ≤ C * (10 ^ d * (t + 1) ^ d) + 6 := by nlinarith
        _ ≤ C * 10 ^ d * (t + 1) ^ d + 7 * (t + 1) ^ d := by nlinarith
        _ = (C * 10 ^ d + 7) * (t + 1) ^ d := by ring
    have hcontra : 2 ^ t ≤ A * (t + 1) ^ d := by
      dsimp only [A]
      calc
        2 ^ t ≤ 262144 * (c + 6) := hlb
        _ ≤ 262144 * ((C * 10 ^ d + 7) * (t + 1) ^ d) := Nat.mul_le_mul_left _ hc_bound
        _ = 262144 * (C * 10 ^ d + 7) * (t + 1) ^ d := by ring
    omega

/-- **Unconditional Refutation of Lee–Shraibman's Log-Approximate-Rank Conjecture
(`not_logApproxRankConjecture`):**
Directly refutes `LogApproxRankConjecture`. -/
theorem not_logApproxRankConjecture : ¬ LogApproxRankConjecture := by
  rintro ⟨C, d, _, hconj⟩
  obtain ⟨m, _, hsep⟩ := sinkXOR_superpolylog_approxRank_separation C d
  have hcc := hconj (Assignment (m.choose 2)) (Assignment (m.choose 2)) (sinkXORFn m)
  rw [commMatrix_sinkXORFn_eq] at hcc
  exact lt_irrefl _ (hsep _ hcc)

/-- **Unconditional Refutation of the Real-Log Formulation (`not_realLogApproxRankConjecture`):**
Directly refutes `RealLogApproxRankConjecture`. -/
theorem not_realLogApproxRankConjecture : ¬ RealLogApproxRankConjecture := by
  rintro ⟨C, d, _, hconj⟩
  obtain ⟨m, _, hsep⟩ := sinkXOR_superpolylog_approxRank_separation (Nat.ceil C + 1) d
  obtain ⟨c, hcc, hle⟩ := hconj (Assignment (m.choose 2)) (Assignment (m.choose 2)) (sinkXORFn m)
  rw [commMatrix_sinkXORFn_eq] at hle
  have hgt := hsep c hcc
  have hlog_le : Real.logb 2 ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ) ≤
      (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) : ℝ) := by
    have hpow : (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) ≤
        2 ^ Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) :=
      Nat.le_pow_clog (by norm_num : 1 < 2) _
    have hpowR : ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ) ≤
        (2 : ℝ) ^ Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) := by exact_mod_cast hpow
    calc
      Real.logb 2 ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
      _ = (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hC_le : C ≤ ((Nat.ceil C + 1 : Nat) : ℝ) := by
    have := Nat.le_ceil C; push_cast; linarith
  have hbase_nn : (0 : ℝ) ≤
      Real.logb 2 ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ) := by
      have : 1 ≤ approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 := by omega
      exact_mod_cast this
    have h0 : 0 ≤ Real.logb 2 ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ) :=
      Real.logb_nonneg (by norm_num) h1
    linarith
  have hpow_R :
      (Real.logb 2 ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ) + 1) ^ d ≤
      ((Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) : ℝ) + 1) ^ d := by
    refine pow_le_pow_left₀ hbase_nn ?_ d
    linarith
  have hc_R : (c : ℝ) ≤
      ((Nat.ceil C + 1 : Nat) : ℝ) *
        ((Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) : ℝ) + 1) ^ d := by
    calc
      (c : ℝ) ≤ C * (Real.logb 2 ((approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2 : Nat) : ℝ) + 1) ^ d := hle
      _ ≤ ((Nat.ceil C + 1 : Nat) : ℝ) *
            ((Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) : ℝ) + 1) ^ d :=
            mul_le_mul hC_le hpow_R (by positivity) (by positivity)
  have hgt_R : (((Nat.ceil C + 1) *
      (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) + 1) ^ d : Nat) : ℝ) < (c : ℝ) := by
    exact_mod_cast hgt
  have hcast_eq : (((Nat.ceil C + 1) *
      (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) + 1) ^ d : Nat) : ℝ) =
      ((Nat.ceil C + 1 : Nat) : ℝ) *
        ((Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) : ℝ) + 1) ^ d := by
    push_cast; rfl
  rw [hcast_eq] at hgt_R
  linarith

/-- **Exponential `rk⁺_{1/3}` vs. `rk_{1/3}` Separation & Complement Asymmetry
(`exp_approxNonnegRank_vs_approxRank_separation`):**
For every `m ≥ 10`:
1. `approxRank (1 / 3) (noSinkXORMatrix m) ≤ 169 * m ^ 4` (polynomial approximate real rank),
2. `2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3) (noSinkXORMatrix m)` (exponential approximate
   nonnegative rank of `¬(Sink_m ◦ XOR)`),
3. `approxNonnegRank (1 / 3) (sinkXORMatrix m) ≤ 168 * m ^ 4` (polynomial approximate nonnegative
   rank of unnegated `Sink_m ◦ XOR`, witnessing complement asymmetry of `rk⁺_{1/3}`). -/
theorem exp_approxNonnegRank_vs_approxRank_separation {m : Nat} (hm : 10 ≤ m) :
    approxRank (1 / 3 : ℝ) (noSinkXORMatrix m) ≤ 169 * m ^ 4 ∧
    2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3 : ℝ) (noSinkXORMatrix m) ∧
    approxNonnegRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4 :=
  ⟨cms_noSinkXOR_approxRank_le_poly (by omega),
   noSinkXOR_approxNonnegRank_ge hm,
   cms_sinkXOR_approxNonnegRank_le_poly (by omega)⟩

end PNP.SinkXORRandomizedCommLBTheorem
