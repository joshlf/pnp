/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD06InformationTransferTreeCore
import PNP.PD06DynamicPartialSumsLBCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Unconditional Logarithmic Cell-Probe Lower Bounds & Tight Upper Bound (PD06)

This module proves the headline unconditional logarithmic cell-probe lower bounds and
matching upper bound for dynamic partial sums from Mihai Pǎtraşcu and Erik D. Demaine
(*Logarithmic Lower Bounds in the Cell-Probe Model*, *SIAM J. Comput.* 35(4):932–963,
2006, `doi:10.1137/s0097539705447256`):

1. **Master `η`-Correctness Information-Transfer Lower Bound
   (`pd06_partial_sums_eta_correct_lb`):**
   Any deterministic cell-probe data structure `ds` of word size `w ≥ 1` that is
   correct on at least an `η`-fraction of uniform update vectors `Δ : Fin (2 ^ k) → ZMod (2 ^ δ)`
   under the bit-reversal interleaved sequence `bitRevOps k δ Δ` satisfies
   `P_avg ≥ (η ^ 2 / 384) * (δ / w) * (k - s) * 2 ^ k` (whenever `k ≤ 2 ^ w` and
   `(4 / η) ^ 2 ≤ 2 ^ (δ * 2 ^ s)`), with zero dependence on memory size `S`.
2. **Deterministic Amortized, Worst-Case, and Update/Query Trade-Off Lower Bounds
   (`pd06_dynamic_partial_sums_log_lb`, `pd06_dynamic_partial_sums_worst_case_lb`,
   `pd06_update_query_tradeoff_sym`):**
   Instantiating `η = 1, s = 2` yields `P_avg / 2 ^ (k + 1) ≥ (1 / 768) * (δ / w) * (k - 2)`
   for every `k ≥ 3` and `k ≤ 2 ^ w` (hence `Ω(log₂ N)` when `δ = w ≥ log₂ N`), together
   with `max(t_u, t_q) ≥ (1 / 768) * (δ / w) * (k - 2)`.
3. **Randomized Extensions via Yao's Minimax Principle
   (`pd06_las_vegas_partial_sums_log_lb`, `pd06_rand_partial_sums_log_lb`):**
   Both zero-error Las Vegas (`P_exp ≥ (1 / 384) * (δ / w) * (k - 2) * 2 ^ k`) and
   whole-sequence Monte Carlo (`err ≤ 1 / 3`, `P_exp ≥ (1 / 27648) * (δ / w) * (k - 4) * 2 ^ k`
   for `k ≥ 5`) randomized cell-probe data structures obey the same `Ω((δ / w) * log₂ N)`
   probe lower bound.
4. **Matching Tight `O(log N)` Segment-Tree Upper Bound (`segment_tree_upper_bound`):**
   An explicit heap-indexed binary segment tree `segTreeDS k δ w hδw` solves dynamic
   partial sums on `N = 2 ^ k` elements over `ZMod (2 ^ δ)` (`δ ≤ w`) with exact
   `2 * k + 2` cell probes per `update` and at most `k + 1` cell probes per `query`,
   certifying `Θ(log N)` tightness up to constant factors when `δ = w ≥ log₂ N`.
-/

namespace PNP.PD06LogCellProbeLowerBoundTheorem

open scoped BigOperators
open PNP.PD06InformationTransferTreeCore
open PNP.PD06DynamicPartialSumsLBCore

/-! ## Section 1: Master `η`-Correctness Information-Transfer Lower Bound -/

/-- Set of active internal nodes of `T_k` with `v.level + s + 1 ≤ k` (i.e. `2 ^ s ≤ v.half`). -/
def activeNodes (k s : ℕ) : Finset (TreeNode k) :=
  Finset.univ.filter fun v : TreeNode k => v.level.val + s + 1 ≤ k

/-- Every node `v ∈ activeNodes k s` satisfies `2 ^ s ≤ v.half`. -/
theorem two_pow_le_half_of_mem_activeNodes {k s : ℕ} {v : TreeNode k}
    (hv : v ∈ activeNodes k s) : 2 ^ s ≤ v.half := by
  have hle : v.level.val + s + 1 ≤ k := (Finset.mem_filter.mp hv).2
  unfold TreeNode.half
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Exact sum of `2 * v.half` over `activeNodes k s` equals `(k - s) * 2 ^ k` when `s ≤ k`. -/
theorem two_mul_sum_activeNodes_half {k s : ℕ} (hsk : s ≤ k) :
    2 * ∑ v ∈ activeNodes k s, v.half = (k - s) * 2 ^ k := by
  rw [Finset.mul_sum]
  have hfilter : ∑ v ∈ activeNodes k s, 2 * v.half =
      ∑ v : TreeNode k, if v.level.val + s + 1 ≤ k then 2 * v.half else 0 := by
    unfold activeNodes
    rw [Finset.sum_filter]
  rw [hfilter]
  have hsigma : (∑ v : TreeNode k, if v.level.val + s + 1 ≤ k then 2 * v.half else 0) =
      ∑ ℓ : Fin k, ∑ j : Fin (2 ^ ℓ.val),
        if ℓ.val + s + 1 ≤ k then 2 * (TreeNode.mk ℓ j).half else 0 := by
    calc
      _ = ∑ p : (Σ ℓ : Fin k, Fin (2 ^ ℓ.val)),
            if p.1.val + s + 1 ≤ k then 2 * (TreeNode.mk p.1 p.2).half else 0 :=
        Fintype.sum_equiv (treeNodeEquivSigma k) _ _ (fun _ => rfl)
      _ = _ := Fintype.sum_sigma _
  rw [hsigma]
  have hinner : ∀ ℓ : Fin k,
      (∑ j : Fin (2 ^ ℓ.val),
        if ℓ.val + s + 1 ≤ k then 2 * (TreeNode.mk ℓ j).half else 0) =
        if ℓ.val + s + 1 ≤ k then 2 ^ k else 0 := by
    intro ℓ
    by_cases hℓ : ℓ.val + s + 1 ≤ k
    · simp only [hℓ, ↓reduceIte]
      have h0 : 0 < 2 ^ ℓ.val := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      have hconst : ∀ j : Fin (2 ^ ℓ.val),
          2 * (TreeNode.mk ℓ j).half = 2 * (TreeNode.mk ℓ ⟨0, h0⟩).half := fun _ => rfl
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (TreeNode.mk ℓ ⟨0, h0⟩).level_mul_block
    · simp [hℓ]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun ℓ : Fin k => ℓ.val + s + 1 ≤ k)).card = k - s := by
    have hbij : (Finset.univ.filter (fun ℓ : Fin k => ℓ.val + s + 1 ≤ k)).card =
        (Finset.univ : Finset (Fin (k - s))).card := by
      refine Finset.card_bij (fun (ℓ : Fin k) (hℓ : ℓ ∈ Finset.univ.filter _) =>
          ⟨ℓ.val, by have h := (Finset.mem_filter.mp hℓ).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i _
        refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        ext; rfl
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-- Sum of `probesInR ds (bitRevOps k δ Δ) (liftNode v)` over `v ∈ activeNodes k s`
is at most `(k - s) * totalProbes ds (bitRevOps k δ Δ)`. -/
theorem sum_activeNodes_probesInR_le {k δ w s : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (Δ : Fin (2 ^ k) → ZMod (2 ^ δ)) (hsk : s ≤ k) :
    ∑ v ∈ activeNodes k s, probesInR ds (bitRevOps k δ Δ) (liftNode v) ≤
      (k - s) * totalProbes ds (bitRevOps k δ Δ) := by
  have hfilter : ∑ v ∈ activeNodes k s, probesInR ds (bitRevOps k δ Δ) (liftNode v) =
      ∑ v : TreeNode k,
        if v.level.val + s + 1 ≤ k then probesInR ds (bitRevOps k δ Δ) (liftNode v) else 0 := by
    unfold activeNodes; rw [Finset.sum_filter]
  rw [hfilter]
  have hsigma :
      (∑ v : TreeNode k,
        if v.level.val + s + 1 ≤ k then probesInR ds (bitRevOps k δ Δ) (liftNode v) else 0) =
      ∑ ℓ : Fin k, ∑ j : Fin (2 ^ ℓ.val),
        if ℓ.val + s + 1 ≤ k then
          probesInR ds (bitRevOps k δ Δ) (liftNode (TreeNode.mk ℓ j))
        else 0 := by
    calc
      _ = ∑ p : (Σ ℓ : Fin k, Fin (2 ^ ℓ.val)),
            if p.1.val + s + 1 ≤ k then
              probesInR ds (bitRevOps k δ Δ) (liftNode (TreeNode.mk p.1 p.2))
            else 0 :=
        Fintype.sum_equiv (treeNodeEquivSigma k) _ _ (fun _ => rfl)
      _ = _ := Fintype.sum_sigma _
  rw [hsigma]
  have hle_level : ∀ ℓ : Fin k,
      (∑ j : Fin (2 ^ ℓ.val),
        if ℓ.val + s + 1 ≤ k then
          probesInR ds (bitRevOps k δ Δ) (liftNode (TreeNode.mk ℓ j))
        else 0) ≤
      if ℓ.val + s + 1 ≤ k then totalProbes ds (bitRevOps k δ Δ) else 0 := by
    intro ℓ
    by_cases hℓ : ℓ.val + s + 1 ≤ k
    · simp only [hℓ, ↓reduceIte]
      exact sum_probesInR_level_le ds (bitRevOps k δ Δ) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
    · simp [hℓ]
  calc
    _ ≤ ∑ ℓ : Fin k, if ℓ.val + s + 1 ≤ k then totalProbes ds (bitRevOps k δ Δ) else 0 :=
      Finset.sum_le_sum fun ℓ _ => hle_level ℓ
    _ = (Finset.univ.filter (fun ℓ : Fin k => ℓ.val + s + 1 ≤ k)).card *
          totalProbes ds (bitRevOps k δ Δ) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ = (k - s) * totalProbes ds (bitRevOps k δ Δ) := by
      congr 1
      have hbij : (Finset.univ.filter (fun ℓ : Fin k => ℓ.val + s + 1 ≤ k)).card =
          (Finset.univ : Finset (Fin (k - s))).card := by
        refine Finset.card_bij (fun (ℓ : Fin k) (hℓ : ℓ ∈ Finset.univ.filter _) =>
            ⟨ℓ.val, by have h := (Finset.mem_filter.mp hℓ).2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro i _
          refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          ext; rfl
      rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Sum of `(infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card` over
`v ∈ activeNodes k s` is at most `totalProbes ds (bitRevOps k δ Δ)`. -/
theorem sum_activeNodes_infoTransfer_le {k δ w s : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (Δ : Fin (2 ^ k) → ZMod (2 ^ δ)) :
    ∑ v ∈ activeNodes k s, (infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card ≤
      totalProbes ds (bitRevOps k δ Δ) := by
  let emb : TreeNode k ↪ TreeNode (k + 1) := ⟨liftNode, liftNode_injective⟩
  calc
    ∑ v ∈ activeNodes k s, (infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card
        = ∑ u ∈ (activeNodes k s).map emb,
            (infoTransferSet ds (bitRevOps k δ Δ) u).card :=
      (Finset.sum_map (activeNodes k s) emb
        (fun u => (infoTransferSet ds (bitRevOps k δ Δ) u).card)).symm
    _ ≤ ∑ u : TreeNode (k + 1), (infoTransferSet ds (bitRevOps k δ Δ) u).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ totalProbes ds (bitRevOps k δ Δ) :=
      pd06_info_transfer_sum_le_probes ds (bitRevOps k δ Δ)

/-- Elementary Markov counting lemma on a finite set: for any `f : α → ℕ` and threshold
`c > 0`, the number of `x : α` with `f x > ⌊c * (∑ y, f y) / |α|⌋` is at most `|α| / c`. -/
theorem card_gt_floor_markov {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (c : ℝ) (hc : 0 < c) :
    let q : ℕ := Nat.floor (c * (∑ y : α, (f y : ℝ)) / (Fintype.card α : ℝ))
    ((Finset.univ.filter (fun x : α => q < f x)).card : ℝ) ≤ (Fintype.card α : ℝ) / c := by
  intro q
  set S : ℝ := ∑ y : α, (f y : ℝ)
  set B : Finset α := Finset.univ.filter (fun x : α => q < f x)
  by_cases hS : S = 0
  · have hzero : ∀ x : α, f x = 0 := by
      intro x
      have hle : (f x : ℝ) ≤ S :=
        Finset.single_le_sum (fun y _ => Nat.cast_nonneg (f y)) (Finset.mem_univ x)
      have hfx0 : (f x : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
      exact Nat.cast_eq_zero.mp hfx0
    have hBempty : B = ∅ := by
      ext x
      simp [B, hzero x]
    rw [hBempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ => Nat.cast_nonneg (f y)) (Ne.symm hS)
    have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
      by_contra hle
      have hcard0 : Fintype.card α = 0 := by
        have : (Fintype.card α : ℝ) ≤ 0 := le_of_not_gt hle
        exact Nat.cast_eq_zero.mp (le_antisymm this (Nat.cast_nonneg _))
      have hEmpty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard0
      have : S = 0 := by simp [S]
      exact hS this
    have hbound : ∀ x ∈ B, c * S / (Fintype.card α : ℝ) ≤ (f x : ℝ) := by
      intro x hx
      have hgt : q < f x := (Finset.mem_filter.mp hx).2
      have hq1 : (q : ℝ) + 1 ≤ (f x : ℝ) := by exact_mod_cast hgt
      have hfl : c * S / (Fintype.card α : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hsum_le : (B.card : ℝ) * (c * S / (Fintype.card α : ℝ)) ≤ S := by
      calc
        (B.card : ℝ) * (c * S / (Fintype.card α : ℝ))
            = ∑ _x ∈ B, (c * S / (Fintype.card α : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ B, (f x : ℝ) := Finset.sum_le_sum hbound
        _ ≤ ∑ y : α, (f y : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun y => Nat.cast_nonneg (f y)
    have hmul : (B.card : ℝ) * c ≤ (Fintype.card α : ℝ) := by
      have h1 : (B.card : ℝ) * c * S ≤ (Fintype.card α : ℝ) * S := by
        have h2 := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hN_pos)
        have hsimp : (B.card : ℝ) * (c * S / (Fintype.card α : ℝ)) * (Fintype.card α : ℝ) =
            (B.card : ℝ) * c * S := by
          field_simp [ne_of_gt hN_pos]
        linarith
      exact le_of_mul_le_mul_right h1 hS_pos
    exact (le_div_iff₀ hc).mpr hmul

/-- Splitting a real-valued sum over all update vectors `Δ : Fin (2 ^ k) → ZMod (2 ^ δ)`
into outside and inside assignments at internal node `v`. -/
private theorem sum_splitNode {k δ : ℕ} (v : TreeNode k)
    (f : (Fin (2 ^ k) → ZMod (2 ^ δ)) → ℝ) :
    ∑ outA : OutsideAssign k δ v, ∑ inA : InsideAssign k δ v, f (mergeNode v outA inA) =
      ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), f Δ := by
  calc
    ∑ outA : OutsideAssign k δ v, ∑ inA : InsideAssign k δ v, f (mergeNode v outA inA)
        = ∑ p : OutsideAssign k δ v × InsideAssign k δ v, f (mergeNode v p.1 p.2) :=
      (Fintype.sum_prod_type (fun p : OutsideAssign k δ v × InsideAssign k δ v =>
        f (mergeNode v p.1 p.2))).symm
    _ = ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), f Δ := by
      symm
      refine Fintype.sum_equiv (splitNodeEquiv v) _ _ fun Δ => ?_
      have hinv : mergeNode v (splitNodeEquiv v Δ).1 (splitNodeEquiv v Δ).2 = Δ :=
        (splitNodeEquiv v).left_inv Δ
      rw [hinv]

/-- Reverse Markov helper: if `G` has density `≥ η`, then at least an `η / 2` fraction of
outside assignments at node `v` have at least an `η / 2` fraction of inside assignments in `G`. -/
private theorem goodOut_card_ge {k δ : ℕ}
    (G : Finset (Fin (2 ^ k) → ZMod (2 ^ δ))) {η : ℝ} (hη_pos : 0 < η)
    (hGcard : η * (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) ≤ (G.card : ℝ))
    (v : TreeNode k) :
    let G_in : OutsideAssign k δ v → Finset (InsideAssign k δ v) :=
      fun outA => Finset.univ.filter fun inA => mergeNode v outA inA ∈ G
    let goodOut : Finset (OutsideAssign k δ v) :=
      Finset.univ.filter fun outA =>
        (η / 2) * (Fintype.card (InsideAssign k δ v) : ℝ) ≤ ((G_in outA).card : ℝ)
    (η / 2) * (Fintype.card (OutsideAssign k δ v) : ℝ) ≤ (goodOut.card : ℝ) := by
  intro G_in goodOut
  set InCard : ℝ := (Fintype.card (InsideAssign k δ v) : ℝ)
  set OutCard : ℝ := (Fintype.card (OutsideAssign k δ v) : ℝ)
  have hIn_pos : 0 < InCard := by
    change 0 < (Fintype.card (InsideAssign k δ v) : ℝ)
    rw [card_insideAssign]; positivity
  have hprod : (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) = OutCard * InCard := by
    rw [card_fullAssign_eq_mul, Nat.cast_mul]
  have hsum_G : (G.card : ℝ) = ∑ outA : OutsideAssign k δ v, ((G_in outA).card : ℝ) := by
    have h1 : (G.card : ℝ) =
        ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), if Δ ∈ G then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun Δ => Δ ∈ G) = G := by ext Δ; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, ← sum_splitNode v (fun Δ => if Δ ∈ G then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun outA _ => ?_
    dsimp only [G_in]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsplit_sum : ∑ outA : OutsideAssign k δ v, ((G_in outA).card : ℝ) ≤
      (goodOut.card : ℝ) * InCard + OutCard * ((η / 2) * InCard) := by
    have hpt : ∀ outA : OutsideAssign k δ v,
        ((G_in outA).card : ℝ) ≤
          (if outA ∈ goodOut then InCard else 0) + (η / 2) * InCard := by
      intro outA
      by_cases hg : outA ∈ goodOut
      · simp only [hg, ↓reduceIte]
        have hle : ((G_in outA).card : ℝ) ≤ InCard := by
          dsimp only [InCard]
          exact_mod_cast Finset.card_le_univ (G_in outA)
        have hnn : 0 ≤ (η / 2) * InCard := by positivity
        linarith
      · simp only [hg, ↓reduceIte, zero_add]
        have hlt : ((G_in outA).card : ℝ) < (η / 2) * InCard := by
          by_contra hge
          exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩)
        exact le_of_lt hlt
    calc
      ∑ outA : OutsideAssign k δ v, ((G_in outA).card : ℝ)
          ≤ ∑ outA : OutsideAssign k δ v,
              ((if outA ∈ goodOut then InCard else 0) + (η / 2) * InCard) :=
        Finset.sum_le_sum fun outA _ => hpt outA
      _ = (∑ outA : OutsideAssign k δ v, if outA ∈ goodOut then InCard else 0) +
            (∑ _outA : OutsideAssign k δ v, (η / 2) * InCard) :=
        Finset.sum_add_distrib
      _ = (goodOut.card : ℝ) * InCard + OutCard * ((η / 2) * InCard) := by
        have hf : Finset.univ.filter (fun outA : OutsideAssign k δ v => outA ∈ goodOut) =
            goodOut := by ext outA; simp
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG' : η * (OutCard * InCard) ≤ (G.card : ℝ) := by rwa [← hprod]
  have hmul : (η / 2) * OutCard * InCard ≤ (goodOut.card : ℝ) * InCard := by
    linarith [hG', hsum_G, hsplit_sum]
  exact le_of_mul_le_mul_right hmul hIn_pos

/-- Per-`(v, outA)` entropy bound for an active node `v` and good outside assignment `outA`. -/
private theorem goodPair_entropy_lb {k δ w s : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (G : Finset (Fin (2 ^ k) → ZMod (2 ^ δ)))
    (hGcorr : ∀ Δ ∈ G, CorrectOnSeq ds (bitRevOps k δ Δ))
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hThresh : (4 / η) ^ 2 ≤ ((2 ^ (δ * 2 ^ s) : ℕ) : ℝ))
    {v : TreeNode k} (hv : v ∈ activeNodes k s)
    (outA : OutsideAssign k δ v)
    (houtA : (η / 2) * (Fintype.card (InsideAssign k δ v) : ℝ) ≤
      ((Finset.univ.filter fun inA : InsideAssign k δ v => mergeNode v outA inA ∈ G).card : ℝ)) :
    let c : ℝ := 8 / η
    let I_sum : ℝ := ∑ inA : InsideAssign k δ v,
      ((infoTransferSet ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)).card : ℝ)
    let R_sum : ℝ := ∑ inA : InsideAssign k δ v,
      (probesInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v) : ℝ)
    let q : ℕ := Nat.floor (c * I_sum / (Fintype.card (InsideAssign k δ v) : ℝ))
    let T : ℕ := Nat.floor (c * R_sum / (Fintype.card (InsideAssign k δ v) : ℝ))
    1 ≤ q ∧ q ≤ T ∧
    (1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2 ≤
      (q : ℝ) * ((w : ℝ) * Real.log 2 + Real.log 4) +
        (q : ℝ) * Real.log ((T : ℝ) / (q : ℝ)) := by
  intro c I_sum R_sum q T
  have hc_pos : 0 < c := div_pos (by norm_num) hη_pos
  have hhalf_ge : 2 ^ s ≤ v.half := two_pow_le_half_of_mem_activeNodes hv
  have hpow_ge : ((2 ^ (δ * 2 ^ s) : ℕ) : ℝ) ≤ ((2 ^ (δ * v.half) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left δ hhalf_ge)
  have hInCard_eq : (Fintype.card (InsideAssign k δ v) : ℝ) = ((2 ^ (δ * v.half) : ℕ) : ℝ) := by
    rw [card_insideAssign]
  have hI_le_R : I_sum ≤ R_sum := by
    refine Finset.sum_le_sum fun inA _ => ?_
    exact_mod_cast infoTransferSet_card_le_probesInR ds
      (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)
  have hq_le_T : q ≤ T := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI_le_R (le_of_lt hc_pos)) (Nat.cast_nonneg _)
  let G_in : Finset (InsideAssign k δ v) :=
    Finset.univ.filter fun inA => mergeNode v outA inA ∈ G
  let S : Finset (InsideAssign k δ v) :=
    G_in.filter fun inA =>
      (infoTransferSet ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)).card ≤ q ∧
      probesInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v) ≤ T
  have hBI := card_gt_floor_markov
    (fun inA : InsideAssign k δ v =>
      (infoTransferSet ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)).card) c hc_pos
  have hBR := card_gt_floor_markov
    (fun inA : InsideAssign k δ v =>
      probesInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)) c hc_pos
  have hS_card : (η / 4) * (Fintype.card (InsideAssign k δ v) : ℝ) ≤ (S.card : ℝ) := by
    let BI := Finset.univ.filter fun inA : InsideAssign k δ v =>
      q < (infoTransferSet ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)).card
    let BR := Finset.univ.filter fun inA : InsideAssign k δ v =>
      T < probesInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)
    have hcov : G_in ⊆ S ∪ (BI ∪ BR) := by
      intro inA hin
      by_cases h1 : (infoTransferSet ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)).card ≤ q
      · by_cases h2 : probesInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v) ≤ T
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge h1⟩))
    have hcard_le : G_in.card ≤ S.card + BI.card + BR.card := by
      calc G_in.card ≤ (S ∪ (BI ∪ BR)).card := Finset.card_le_card hcov
        _ ≤ S.card + (BI ∪ BR).card := Finset.card_union_le _ _
        _ ≤ S.card + (BI.card + BR.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = S.card + BI.card + BR.card := by omega
    have hcard_real : (G_in.card : ℝ) ≤ (S.card : ℝ) + (BI.card : ℝ) + (BR.card : ℝ) := by
      exact_mod_cast hcard_le
    have hdiv_c : (Fintype.card (InsideAssign k δ v) : ℝ) / c =
        (η / 8) * (Fintype.card (InsideAssign k δ v) : ℝ) := by
      dsimp only [c]; field_simp [ne_of_gt hη_pos]
    have hBI' : (BI.card : ℝ) ≤ (η / 8) * (Fintype.card (InsideAssign k δ v) : ℝ) := by
      rw [← hdiv_c]; exact hBI
    have hBR' : (BR.card : ℝ) ≤ (η / 8) * (Fintype.card (InsideAssign k δ v) : ℝ) := by
      rw [← hdiv_c]; exact hBR
    linarith
  have hS_ge_four : (4 : ℝ) ≤ (S.card : ℝ) := by
    have h4_le : 4 ≤ 4 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h1 : (4 : ℝ) * (4 / η) ≤ (4 / η) ^ 2 := by nlinarith
    have h2 : (4 : ℝ) * (4 / η) ≤ ((2 ^ (δ * v.half) : ℕ) : ℝ) :=
      le_trans h1 (le_trans hThresh hpow_ge)
    have h3 : (4 : ℝ) ≤ (η / 4) * ((2 ^ (δ * v.half) : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt hη_pos) (by norm_num : (0 : ℝ) ≤ 4))
      have hsimp : (η / 4) * (4 * (4 / η)) = 4 := by field_simp [ne_of_gt hη_pos]
      linarith
    rw [hInCard_eq] at hS_card
    linarith
  have hS_pos : 0 < S.card := by
    by_contra h0
    have : S.card = 0 := by omega
    rw [this, Nat.cast_zero] at hS_ge_four
    linarith
  have hpre : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ (k + 1)), i.val < (liftNode v).leftStart →
      bitRevOps k δ (mergeNode v outA x) i = bitRevOps k δ (mergeNode v outA y) i :=
    fun x _ y _ => bitRevOps_prefix_eq_of_outside_eq v (mergeNode_outside_eq v outA x y)
  have hR : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ (k + 1)), (liftNode v).inRight i →
      bitRevOps k δ (mergeNode v outA x) i = bitRevOps k δ (mergeNode v outA y) i :=
    fun x _ y _ => bitRevOps_right_eq_of_outside_eq v (mergeNode_outside_eq v outA x y)
  have hinj : ∀ x ∈ S, ∀ y ∈ S,
      answersInR ds (bitRevOps k δ (mergeNode v outA x)) (liftNode v) =
      answersInR ds (bitRevOps k δ (mergeNode v outA y)) (liftNode v) → x = y := by
    intro x hx y hy hans
    have hxG : mergeNode v outA x ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hyG : mergeNode v outA y ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    exact mergeNode_injective v outA
      (pd06_answersInR_injective_of_correct ds v (hGcorr _ hxG) (hGcorr _ hyG)
        (mergeNode_outside_eq v outA x y) hans)
  have hIT : ∀ x ∈ S,
      (infoTransferSet ds (bitRevOps k δ (mergeNode v outA x)) (liftNode v)).card ≤ q :=
    fun x hx => (Finset.mem_filter.mp hx).2.1
  have hT : ∀ x ∈ S,
      probesInR ds (bitRevOps k δ (mergeNode v outA x)) (liftNode v) ≤ T :=
    fun x hx => (Finset.mem_filter.mp hx).2.2
  have hq_pos : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := by omega
    have hcnt := pd06_node_info_transfer_counting_lb ds (liftNode v)
      (fun x => bitRevOps k δ (mergeNode v outA x)) S T q hpre hR hinj hIT hT
    rw [hq0] at hcnt
    simp at hcnt
    have hS1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcnt
    linarith
  have hnode_lb := pd06_node_info_transfer_lb ds (liftNode v)
    (fun x => bitRevOps k δ (mergeNode v outA x)) S T q hS_pos hq_pos hq_le_T hpre hR hinj hIT hT
  have hlog_S : (1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2 ≤ Real.log (S.card : ℝ) := by
    have h2_pos : (0 : ℝ) < ((2 ^ (δ * v.half) : ℕ) : ℝ) := by positivity
    have h4η_pos : (0 : ℝ) < 4 / η := div_pos (by norm_num) hη_pos
    have hlog1 : Real.log ((η / 4) * ((2 ^ (δ * v.half) : ℕ) : ℝ)) ≤ Real.log (S.card : ℝ) := by
      apply Real.log_le_log (by positivity)
      rwa [hInCard_eq] at hS_card
    have hlog_prod : Real.log ((η / 4) * ((2 ^ (δ * v.half) : ℕ) : ℝ)) =
        (δ : ℝ) * (v.half : ℝ) * Real.log 2 - Real.log (4 / η) := by
      have hrew : (η / 4) * ((2 ^ (δ * v.half) : ℕ) : ℝ) =
          ((2 ^ (δ * v.half) : ℕ) : ℝ) / (4 / η) := by
        field_simp [ne_of_gt hη_pos]
      rw [hrew, Real.log_div (ne_of_gt h2_pos) (ne_of_gt h4η_pos)]
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      norm_num
    have hlog_thresh : 2 * Real.log (4 / η) ≤ (δ : ℝ) * (v.half : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (pow_pos h4η_pos 2) (le_trans hThresh hpow_ge)
      rw [Real.log_pow] at h1
      have h2 : Real.log ((2 ^ (δ * v.half) : ℕ) : ℝ) = (δ : ℝ) * (v.half : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]; norm_num
      rw [h2] at h1
      simpa using h1
    rw [hlog_prod] at hlog1
    linarith
  exact ⟨hq_pos, hq_le_T, le_trans hlog_S hnode_lb⟩

/-- **Master `η`-Correctness Information-Transfer Lower Bound (`pd06_partial_sums_eta_correct_lb_raw`):**
Any deterministic cell-probe data structure `ds` of word size `w ≥ 1` that is correct on a set
`G` of at least `η · |Ω|` update vectors `Δ : Fin (2 ^ k) → ZMod (2 ^ δ)` satisfies
`(η / 8) * δ * (k - s) * 2 ^ k * log 2 ≤ (8 / η) * P_avg * (w * log 2 + log 4 + log k + 1)`
whenever `s < k`, `1 ≤ δ`, `0 < η ≤ 1`, and `(4 / η) ^ 2 ≤ 2 ^ (δ * 2 ^ s)`. -/
theorem pd06_partial_sums_eta_correct_lb_raw {k δ w s : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hsk : s < k) (hδ : 1 ≤ δ)
    (G : Finset (Fin (2 ^ k) → ZMod (2 ^ δ)))
    (hGcorr : ∀ Δ ∈ G, CorrectOnSeq ds (bitRevOps k δ Δ))
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hGcard : η * (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) ≤ (G.card : ℝ))
    (hThresh : (4 / η) ^ 2 ≤ ((2 ^ (δ * 2 ^ s) : ℕ) : ℝ)) :
    let P_avg : ℝ :=
      (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        (totalProbes ds (bitRevOps k δ Δ) : ℝ)) /
        (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
    (η / 8) * (δ : ℝ) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * Real.log 2 ≤
      (8 / η) * P_avg * ((w : ℝ) * Real.log 2 + Real.log 4 + Real.log (k : ℝ) + 1) := by
  intro P_avg
  set Ωcard : ℝ := (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
  have hΩ_pos : 0 < Ωcard := by
    change 0 < (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
    rw [card_fullAssign]; positivity
  let goodOut : (v : TreeNode k) → Finset (OutsideAssign k δ v) := fun v =>
    Finset.univ.filter fun outA =>
      (η / 2) * (Fintype.card (InsideAssign k δ v) : ℝ) ≤
        ((Finset.univ.filter fun inA : InsideAssign k δ v => mergeNode v outA inA ∈ G).card : ℝ)
  let c : ℝ := 8 / η
  have hc_pos : 0 < c := div_pos (by norm_num) hη_pos
  let I_sum : (v : TreeNode k) → OutsideAssign k δ v → ℝ := fun v outA =>
    ∑ inA : InsideAssign k δ v,
      ((infoTransferSet ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v)).card : ℝ)
  let R_sum : (v : TreeNode k) → OutsideAssign k δ v → ℝ := fun v outA =>
    ∑ inA : InsideAssign k δ v,
      (probesInR ds (bitRevOps k δ (mergeNode v outA inA)) (liftNode v) : ℝ)
  let qOf : (v : TreeNode k) → OutsideAssign k δ v → ℕ := fun v outA =>
    Nat.floor (c * I_sum v outA / (Fintype.card (InsideAssign k δ v) : ℝ))
  let TOf : (v : TreeNode k) → OutsideAssign k δ v → ℕ := fun v outA =>
    Nat.floor (c * R_sum v outA / (Fintype.card (InsideAssign k δ v) : ℝ))
  have hgoodOut_card : ∀ v : TreeNode k,
      (η / 2) * (Fintype.card (OutsideAssign k δ v) : ℝ) ≤ ((goodOut v).card : ℝ) :=
    fun v => goodOut_card_ge G hη_pos hGcard v
  have hpair_bound : ∀ v ∈ activeNodes k s, ∀ outA ∈ goodOut v,
      1 ≤ qOf v outA ∧ qOf v outA ≤ TOf v outA ∧
      (1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2 ≤
        (qOf v outA : ℝ) * ((w : ℝ) * Real.log 2 + Real.log 4) +
          (qOf v outA : ℝ) * Real.log ((TOf v outA : ℝ) / (qOf v outA : ℝ)) :=
    fun v hv outA houtA =>
      goodPair_entropy_lb ds G hGcorr hη_pos hη_le hThresh hv outA (Finset.mem_filter.mp houtA).2
  -- Step 3: Sum over all active `(v, outA)` pairs weighted by `1 / |OutsideAssign k δ v|`.
  let J : Finset (Σ v : TreeNode k, OutsideAssign k δ v) :=
    (activeNodes k s).sigma goodOut
  let a : (Σ v : TreeNode k, OutsideAssign k δ v) → ℝ := fun p =>
    (qOf p.1 p.2 : ℝ) / (Fintype.card (OutsideAssign k δ p.1) : ℝ)
  let b : (Σ v : TreeNode k, OutsideAssign k δ v) → ℝ := fun p =>
    (TOf p.1 p.2 : ℝ) / (Fintype.card (OutsideAssign k δ p.1) : ℝ)
  have hOut_pos : ∀ v : TreeNode k, (0 : ℝ) < (Fintype.card (OutsideAssign k δ v) : ℝ) := by
    intro v
    have hmul := card_fullAssign_eq_mul k δ v
    have hpos : 0 < Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) := by
      rw [card_fullAssign]; positivity
    have hOut_nat : 0 < Fintype.card (OutsideAssign k δ v) := by
      by_contra h0
      have : Fintype.card (OutsideAssign k δ v) = 0 := by omega
      rw [this, zero_mul] at hmul
      omega
    exact Nat.cast_pos.mpr hOut_nat
  have hJ_nonempty : J.Nonempty := by
    let v0 : TreeNode k := ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩
    have hv0 : v0 ∈ activeNodes k s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v0]; omega⟩
    have hg0 : (goodOut v0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hle := hgoodOut_card v0
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hle
      have hpos : 0 < (η / 2) * (Fintype.card (OutsideAssign k δ v0) : ℝ) :=
        mul_pos (div_pos hη_pos (by norm_num)) (hOut_pos v0)
      linarith
    obtain ⟨out0, hout0⟩ := hg0
    exact ⟨⟨v0, out0⟩, Finset.mem_sigma.mpr ⟨hv0, hout0⟩⟩
  have ha_pos : ∀ p ∈ J, 0 < a p := by
    intro p hp
    have hmem := Finset.mem_sigma.mp hp
    have hq1 := (hpair_bound p.1 hmem.1 p.2 hmem.2).1
    exact div_pos (Nat.cast_pos.mpr (by omega)) (hOut_pos p.1)
  have hb_pos : ∀ p ∈ J, 0 < b p := by
    intro p hp
    have hmem := Finset.mem_sigma.mp hp
    have h1 := (hpair_bound p.1 hmem.1 p.2 hmem.2).1
    have h2 := (hpair_bound p.1 hmem.1 p.2 hmem.2).2.1
    exact div_pos (Nat.cast_pos.mpr (by omega)) (hOut_pos p.1)
  -- Sum the weighted node-level inequality over `J`.
  have hweighted_sum :
      ∑ p ∈ J, ((1 / 2 : ℝ) * (δ : ℝ) * (p.1.half : ℝ) * Real.log 2) /
          (Fintype.card (OutsideAssign k δ p.1) : ℝ) ≤
      (∑ p ∈ J, a p) * ((w : ℝ) * Real.log 2 + Real.log 4) +
        ∑ p ∈ J, a p * Real.log (b p / a p) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hmem := Finset.mem_sigma.mp hp
    have hpb := (hpair_bound p.1 hmem.1 p.2 hmem.2).2.2
    have hOutp := hOut_pos p.1
    have hdiv := div_le_div_of_nonneg_right hpb (le_of_lt hOutp)
    have hratio : b p / a p = (TOf p.1 p.2 : ℝ) / (qOf p.1 p.2 : ℝ) := by
      dsimp only [a, b]
      field_simp [ne_of_gt hOutp]
    rw [hratio]
    have hrhs_eq :
        ((qOf p.1 p.2 : ℝ) * ((w : ℝ) * Real.log 2 + Real.log 4) +
          (qOf p.1 p.2 : ℝ) * Real.log ((TOf p.1 p.2 : ℝ) / (qOf p.1 p.2 : ℝ))) /
            (Fintype.card (OutsideAssign k δ p.1) : ℝ) =
        a p * ((w : ℝ) * Real.log 2 + Real.log 4) +
          a p * Real.log ((TOf p.1 p.2 : ℝ) / (qOf p.1 p.2 : ℝ)) := by
      dsimp only [a]; ring
    linarith
  -- Helper to rewrite sums over `J` via `Finset.sum_sigma`.
  have hsumJ : ∀ f : (Σ v : TreeNode k, OutsideAssign k δ v) → ℝ,
      ∑ p ∈ J, f p = ∑ v ∈ activeNodes k s, ∑ outA ∈ goodOut v, f ⟨v, outA⟩ :=
    fun f => Finset.sum_sigma (activeNodes k s) goodOut f
  -- Step 4: Lower-bound the LHS sum over `J`.
  have hLHS_ge :
      (η / 8) * (δ : ℝ) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * Real.log 2 ≤
        ∑ p ∈ J, ((1 / 2 : ℝ) * (δ : ℝ) * (p.1.half : ℝ) * Real.log 2) /
          (Fintype.card (OutsideAssign k δ p.1) : ℝ) := by
    have hrewrite :
        (∑ p ∈ J, ((1 / 2 : ℝ) * (δ : ℝ) * (p.1.half : ℝ) * Real.log 2) /
          (Fintype.card (OutsideAssign k δ p.1) : ℝ)) =
        ∑ v ∈ activeNodes k s,
          (((goodOut v).card : ℝ) / (Fintype.card (OutsideAssign k δ v) : ℝ)) *
            ((1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2) := by
      rw [hsumJ]
      refine Finset.sum_congr rfl fun v _ => ?_
      change ∑ _outA ∈ goodOut v,
          ((1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2) /
            (Fintype.card (OutsideAssign k δ v) : ℝ) = _
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hrewrite]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hterm_ge : ∀ v ∈ activeNodes k s,
        (η / 2) * ((1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2) ≤
          (((goodOut v).card : ℝ) / (Fintype.card (OutsideAssign k δ v) : ℝ)) *
            ((1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2) := by
      intro v _
      have hfrac : η / 2 ≤ ((goodOut v).card : ℝ) / (Fintype.card (OutsideAssign k δ v) : ℝ) :=
        (le_div_iff₀ (hOut_pos v)).mpr (hgoodOut_card v)
      exact mul_le_mul_of_nonneg_right hfrac (by positivity)
    have hsum_half : (2 : ℝ) * (∑ v ∈ activeNodes k s, (v.half : ℝ)) =
        ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
      have hnat := two_mul_sum_activeNodes_half (Nat.le_of_lt hsk)
      have hcast : ((2 * ∑ v ∈ activeNodes k s, v.half : ℕ) : ℝ) =
          (((k - s) * 2 ^ k : ℕ) : ℝ) := congrArg Nat.cast hnat
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul] at hcast
      simpa using hcast
    calc
      (η / 8) * (δ : ℝ) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * Real.log 2
          = (η / 8) * (δ : ℝ) * (((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) * Real.log 2 := by ring
      _ = (η / 8) * (δ : ℝ) * ((2 : ℝ) * ∑ v ∈ activeNodes k s, (v.half : ℝ)) * Real.log 2 := by
            rw [← hsum_half]
      _ = ∑ v ∈ activeNodes k s, (η / 2) * ((1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2) := by
            have hpull :
                ∑ v ∈ activeNodes k s, (η / 2) * ((1 / 2 : ℝ) * (δ : ℝ) * (v.half : ℝ) * Real.log 2) =
                ∑ v ∈ activeNodes k s, ((η / 4) * (δ : ℝ) * Real.log 2) * (v.half : ℝ) := by
              refine Finset.sum_congr rfl fun v _ => by ring
            rw [hpull, ← Finset.mul_sum]
            ring
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  -- Step 5: Apply `pd06_log_sum_ineq` and bound `Q := ∑ p ∈ J, a p` and `T_tot := ∑ p ∈ J, b p`.
  set Q : ℝ := ∑ p ∈ J, a p
  set T_tot : ℝ := ∑ p ∈ J, b p
  have hQ_pos : 0 < Q := Finset.sum_pos ha_pos hJ_nonempty
  have hT_pos : 0 < T_tot := Finset.sum_pos hb_pos hJ_nonempty
  have hlogsum := pd06_log_sum_ineq J a b ha_pos hb_pos hJ_nonempty
  -- Upper-bound `Q ≤ c * P_avg`.
  have hQ_le : Q ≤ c * P_avg := by
    have h1 : Q ≤ ∑ v ∈ activeNodes k s,
        c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          ((infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card : ℝ)) / Ωcard := by
      change ∑ p ∈ J, a p ≤ _
      rw [hsumJ]
      refine Finset.sum_le_sum fun v _ => ?_
      have hOutp := hOut_pos v
      have hInp : (0 : ℝ) < (Fintype.card (InsideAssign k δ v) : ℝ) := by
        rw [card_insideAssign]; positivity
      have hprod : Ωcard = (Fintype.card (OutsideAssign k δ v) : ℝ) *
          (Fintype.card (InsideAssign k δ v) : ℝ) := by
        change (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) = _
        rw [card_fullAssign_eq_mul, Nat.cast_mul]
      have hstep : ∀ outA ∈ goodOut v,
          a ⟨v, outA⟩ ≤ c * I_sum v outA / Ωcard := by
        intro outA _
        dsimp only [a]
        have hfl : (qOf v outA : ℝ) ≤ c * I_sum v outA / (Fintype.card (InsideAssign k δ v) : ℝ) :=
          Nat.floor_le (div_nonneg (mul_nonneg (le_of_lt hc_pos)
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        have hdiv := div_le_div_of_nonneg_right hfl (le_of_lt hOutp)
        rw [hprod]
        have heq : c * I_sum v outA / (Fintype.card (InsideAssign k δ v) : ℝ) /
            (Fintype.card (OutsideAssign k δ v) : ℝ) =
            c * I_sum v outA / ((Fintype.card (OutsideAssign k δ v) : ℝ) *
              (Fintype.card (InsideAssign k δ v) : ℝ)) := by
          field_simp [ne_of_gt hOutp, ne_of_gt hInp]
        linarith
      calc
        ∑ outA ∈ goodOut v, a ⟨v, outA⟩
            ≤ ∑ outA ∈ goodOut v, c * I_sum v outA / Ωcard := Finset.sum_le_sum hstep
        _ ≤ ∑ outA : OutsideAssign k δ v, c * I_sum v outA / Ωcard :=
            Finset.sum_le_univ_sum_of_nonneg fun outA =>
              div_nonneg (mul_nonneg (le_of_lt hc_pos)
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (le_of_lt hΩ_pos)
        _ = c * (∑ outA : OutsideAssign k δ v, I_sum v outA) / Ωcard := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
              ((infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card : ℝ)) / Ωcard := by
            congr 2
            exact sum_splitNode v fun Δ =>
              ((infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card : ℝ)
    calc
      Q ≤ ∑ v ∈ activeNodes k s,
            c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
              ((infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card : ℝ)) / Ωcard := h1
      _ = c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
            ∑ v ∈ activeNodes k s,
              ((infoTransferSet ds (bitRevOps k δ Δ) (liftNode v)).card : ℝ)) / Ωcard := by
          rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
            (totalProbes ds (bitRevOps k δ Δ) : ℝ)) / Ωcard := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hΩ_pos)
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hc_pos)
          refine Finset.sum_le_sum fun Δ _ => ?_
          exact_mod_cast sum_activeNodes_infoTransfer_le ds Δ
      _ = c * P_avg := by dsimp only [P_avg, Ωcard]; ring
  -- Upper-bound `T_tot ≤ (k : ℝ) * (c * P_avg)`.
  have hT_le : T_tot ≤ (k : ℝ) * (c * P_avg) := by
    have h1 : T_tot ≤ ∑ v ∈ activeNodes k s,
        c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          (probesInR ds (bitRevOps k δ Δ) (liftNode v) : ℝ)) / Ωcard := by
      change ∑ p ∈ J, b p ≤ _
      rw [hsumJ]
      refine Finset.sum_le_sum fun v _ => ?_
      have hOutp := hOut_pos v
      have hInp : (0 : ℝ) < (Fintype.card (InsideAssign k δ v) : ℝ) := by
        rw [card_insideAssign]; positivity
      have hprod : Ωcard = (Fintype.card (OutsideAssign k δ v) : ℝ) *
          (Fintype.card (InsideAssign k δ v) : ℝ) := by
        change (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) = _
        rw [card_fullAssign_eq_mul, Nat.cast_mul]
      have hstep : ∀ outA ∈ goodOut v,
          b ⟨v, outA⟩ ≤ c * R_sum v outA / Ωcard := by
        intro outA _
        dsimp only [b]
        have hfl : (TOf v outA : ℝ) ≤ c * R_sum v outA / (Fintype.card (InsideAssign k δ v) : ℝ) :=
          Nat.floor_le (div_nonneg (mul_nonneg (le_of_lt hc_pos)
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        have hdiv := div_le_div_of_nonneg_right hfl (le_of_lt hOutp)
        rw [hprod]
        have heq : c * R_sum v outA / (Fintype.card (InsideAssign k δ v) : ℝ) /
            (Fintype.card (OutsideAssign k δ v) : ℝ) =
            c * R_sum v outA / ((Fintype.card (OutsideAssign k δ v) : ℝ) *
              (Fintype.card (InsideAssign k δ v) : ℝ)) := by
          field_simp [ne_of_gt hOutp, ne_of_gt hInp]
        linarith
      calc
        ∑ outA ∈ goodOut v, b ⟨v, outA⟩
            ≤ ∑ outA ∈ goodOut v, c * R_sum v outA / Ωcard := Finset.sum_le_sum hstep
        _ ≤ ∑ outA : OutsideAssign k δ v, c * R_sum v outA / Ωcard :=
            Finset.sum_le_univ_sum_of_nonneg fun outA =>
              div_nonneg (mul_nonneg (le_of_lt hc_pos)
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (le_of_lt hΩ_pos)
        _ = c * (∑ outA : OutsideAssign k δ v, R_sum v outA) / Ωcard := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
              (probesInR ds (bitRevOps k δ Δ) (liftNode v) : ℝ)) / Ωcard := by
            congr 2
            exact sum_splitNode v fun Δ =>
              (probesInR ds (bitRevOps k δ Δ) (liftNode v) : ℝ)
    calc
      T_tot ≤ ∑ v ∈ activeNodes k s,
            c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
              (probesInR ds (bitRevOps k δ Δ) (liftNode v) : ℝ)) / Ωcard := h1
      _ = c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
            ∑ v ∈ activeNodes k s,
              (probesInR ds (bitRevOps k δ Δ) (liftNode v) : ℝ)) / Ωcard := by
          rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
            ((k - s : ℕ) : ℝ) * (totalProbes ds (bitRevOps k δ Δ) : ℝ)) / Ωcard := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hΩ_pos)
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hc_pos)
          refine Finset.sum_le_sum fun Δ _ => ?_
          exact_mod_cast sum_activeNodes_probesInR_le ds Δ (Nat.le_of_lt hsk)
      _ ≤ c * (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
            (k : ℝ) * (totalProbes ds (bitRevOps k δ Δ) : ℝ)) / Ωcard := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hΩ_pos)
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hc_pos)
          refine Finset.sum_le_sum fun Δ _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k s) (Nat.cast_nonneg _)
      _ = (k : ℝ) * (c * P_avg) := by
          rw [← Finset.mul_sum]
          dsimp only [P_avg, Ωcard]; ring
  -- Step 6: Combine with `pd06_mul_log_div_le`.
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hmul_log := pd06_mul_log_div_le hQ_pos hQ_le hT_pos hT_le hk1
  have hterm1 : Q * ((w : ℝ) * Real.log 2 + Real.log 4) ≤
      (c * P_avg) * ((w : ℝ) * Real.log 2 + Real.log 4) := by
    have hnn : 0 ≤ (w : ℝ) * Real.log 2 + Real.log 4 := by
      have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    exact mul_le_mul_of_nonneg_right hQ_le hnn
  have hcomb : (η / 8) * (δ : ℝ) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * Real.log 2 ≤
      c * P_avg * ((w : ℝ) * Real.log 2 + Real.log 4 + Real.log (k : ℝ) + 1) := by
    linarith [hLHS_ge, hweighted_sum, hlogsum, hmul_log, hterm1]
  simpa [c] using hcomb

/-- **Clean Word-Size Specialization (`pd06_partial_sums_eta_correct_lb`):**
Under `1 ≤ w` and `k ≤ 2 ^ w` (e.g., standard word RAM `w ≥ log₂ N = k`), cancels `log 2`
and yields the explicit algebraic lower bound
`(η ^ 2 / 384) * ((δ : ℝ) / (w : ℝ)) * (k - s) * 2 ^ k ≤ P_avg`. -/
theorem pd06_partial_sums_eta_correct_lb {k δ w s : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hsk : s < k) (hδ : 1 ≤ δ) (hw : 1 ≤ w) (hkw : k ≤ 2 ^ w)
    (G : Finset (Fin (2 ^ k) → ZMod (2 ^ δ)))
    (hGcorr : ∀ Δ ∈ G, CorrectOnSeq ds (bitRevOps k δ Δ))
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hGcard : η * (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) ≤ (G.card : ℝ))
    (hThresh : (4 / η) ^ 2 ≤ ((2 ^ (δ * 2 ^ s) : ℕ) : ℝ)) :
    (η ^ 2 / 384) * ((δ : ℝ) / (w : ℝ)) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
      (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        (totalProbes ds (bitRevOps k δ Δ) : ℝ)) /
        (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) := by
  set P_avg : ℝ :=
    (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
      (totalProbes ds (bitRevOps k δ Δ) : ℝ)) /
      (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
  have hraw := pd06_partial_sums_eta_correct_lb_raw ds hsk hδ G hGcorr hη_pos hη_le hGcard hThresh
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hone_le : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogk_le : Real.log (k : ℝ) ≤ (w : ℝ) * Real.log 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hkw
    have h1 := Real.log_le_log hk_pos hk_le
    rwa [Real.log_pow] at h1
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hfac_le : (w : ℝ) * Real.log 2 + Real.log 4 + Real.log (k : ℝ) + 1 ≤
      6 * (w : ℝ) * Real.log 2 := by
    nlinarith [hlog4, hone_le, hlogk_le, hw_ge1, hlog2_pos]
  have hP_nn : 0 ≤ P_avg := by
    dsimp only [P_avg]
    apply div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hRHS_le : (8 / η) * P_avg * ((w : ℝ) * Real.log 2 + Real.log 4 + Real.log (k : ℝ) + 1) ≤
      (48 / η) * P_avg * (w : ℝ) * Real.log 2 := by
    have hcoeff_nn : 0 ≤ (8 / η) * P_avg := by positivity
    have h := mul_le_mul_of_nonneg_left hfac_le hcoeff_nn
    have hsimp : (8 / η) * P_avg * (6 * (w : ℝ) * Real.log 2) =
        (48 / η) * P_avg * (w : ℝ) * Real.log 2 := by ring
    linarith
  have hcancel : (η / 8) * (δ : ℝ) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
      (48 / η) * P_avg * (w : ℝ) :=
    le_of_mul_le_mul_right (by linarith [hraw, hRHS_le]) hlog2_pos
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (η ^ 2 / 384) * ((δ : ℝ) / (w : ℝ)) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) *
      ((48 / η) * (w : ℝ)) =
      (η / 8) * (δ : ℝ) * ((k - s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
    field_simp [ne_of_gt hη_pos, ne_of_gt hw_pos]
    ring
  have hpos_fac : 0 < (48 / η) * (w : ℝ) := mul_pos (div_pos (by norm_num) hη_pos) hw_pos
  exact le_of_mul_le_mul_right (by linarith [hcancel, hmul]) hpos_fac

/-! ## Section 2: Headline Deterministic Lower Bounds & Update/Query Trade-Off -/

/-- **Headline Deterministic Amortized Lower Bound (`pd06_dynamic_partial_sums_log_lb`):**
For any `k ≥ 3`, `1 ≤ δ`, `1 ≤ w` with `k ≤ 2 ^ w` (covering `w ≥ log₂ N`), any
deterministic cell-probe data structure solving dynamic partial sums over `ZMod (2 ^ δ)`
on an array of size `N = 2 ^ k` has average total probe cost at least
`(1 / 384) * (δ / w) * (k - 2) * 2 ^ k` over the `2 ^ (k + 1)`-operation bit-reversal
sequence (i.e., amortized time `≥ (1 / 768) * (δ / w) * (log₂ N - 2)` per operation). -/
theorem pd06_dynamic_partial_sums_log_lb {k δ w : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds)
    (hk : 3 ≤ k) (hδ : 1 ≤ δ) (hw : 1 ≤ w) (hkw : k ≤ 2 ^ w) :
    (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤
      ((∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        (totalProbes ds (bitRevOps k δ Δ) : ℝ)) /
        (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)) /
        ((2 ^ (k + 1) : ℕ) : ℝ) := by
  have hmain := pd06_partial_sums_eta_correct_lb ds (s := 2) (by omega) hδ hw hkw
    Finset.univ (fun Δ _ => hcorr _ _) (η := 1) (by norm_num) (le_refl 1)
    (by simp) (by
      have hpow : 2 ^ 4 ≤ 2 ^ (δ * 2 ^ 2) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have h16 : (16 : ℝ) ≤ ((2 ^ (δ * 2 ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast hpow
      norm_num at h16 ⊢
      linarith)
  have h2k_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ h2k_pos]
  have hpow_succ : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  rw [hpow_succ]
  linarith

/-- **Headline `δ = w` Tight `Ω(log N)` Specialization (`pd06_dynamic_partial_sums_log_lb_word`):**
When `δ = w` and `k ≤ 2 ^ w` (e.g., `w = log₂ N`), every deterministic dynamic cell-probe
data structure for `PartialSums_N` requires amortized time at least `(1 / 768) * (k - 2)`. -/
theorem pd06_dynamic_partial_sums_log_lb_word {k w : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ w)) (ZMod (2 ^ w)) w)
    (hcorr : CorrectPartialSumDS ds)
    (hk : 3 ≤ k) (hw : 1 ≤ w) (hkw : k ≤ 2 ^ w) :
    (1 / 768 : ℝ) * ((k - 2 : ℕ) : ℝ) ≤
      ((∑ Δ : Fin (2 ^ k) → ZMod (2 ^ w),
        (totalProbes ds (bitRevOps k w Δ) : ℝ)) /
        (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ w)) : ℝ)) /
        ((2 ^ (k + 1) : ℕ) : ℝ) := by
  have h := pd06_dynamic_partial_sums_log_lb ds hcorr hk hw hw hkw
  have hw_ne : (w : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  rw [div_self hw_ne, mul_one] at h
  exact h

/-- **Worst-Case Hard Sequence Existence (`pd06_dynamic_partial_sums_worst_case_lb`):**
There exists a concrete `2 ^ (k + 1)`-operation sequence `bitRevOps k δ Δ` forcing
`totalProbes ds (bitRevOps k δ Δ) ≥ (1 / 384) * (δ / w) * (k - 2) * 2 ^ k`. -/
theorem pd06_dynamic_partial_sums_worst_case_lb {k δ w : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds)
    (hk : 3 ≤ k) (hδ : 1 ≤ δ) (hw : 1 ≤ w) (hkw : k ≤ 2 ^ w) :
    ∃ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
      (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
        (totalProbes ds (bitRevOps k δ Δ) : ℝ) := by
  have havg := pd06_dynamic_partial_sums_log_lb ds hcorr hk hδ hw hkw
  have h2k_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ h2k_pos] at havg
  have hpow_succ : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  rw [hpow_succ] at havg
  set L : ℝ := (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)
  have hΩ_pos : (0 : ℝ) < (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) := by
    rw [card_fullAssign]; positivity
  have hsum_ge : L * (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ) ≤
      ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), (totalProbes ds (bitRevOps k δ Δ) : ℝ) := by
    have hL : (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) = L := by
      dsimp only [L]; ring
    rw [hL] at havg
    exact (le_div_iff₀ hΩ_pos).mp havg
  by_contra hnone
  push Not at hnone
  have hlt : ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), (totalProbes ds (bitRevOps k δ Δ) : ℝ) <
      ∑ _Δ : Fin (2 ^ k) → ZMod (2 ^ δ), L := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty_iff.mpr ⟨fun _ => 0⟩
    · intro Δ _; exact hnone Δ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith

/-- **Symmetric Update/Query Trade-Off (`pd06_update_query_tradeoff_sym`):**
If every `update` takes at most `t_u` cell probes and every `query` takes at most `t_q`
cell probes, then `t_u + t_q ≥ (1 / 384) * (δ / w) * (k - 2)` and
`max t_u t_q ≥ (1 / 768) * (δ / w) * (k - 2)`. -/
theorem pd06_update_query_tradeoff_sym {k δ w t_u t_q : ℕ}
    (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : CorrectPartialSumDS ds)
    (hk : 3 ≤ k) (hδ : 1 ≤ δ) (hw : 1 ≤ w) (hkw : k ≤ 2 ^ w)
    (hu : ∀ (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes (ds.prog (.update idx delta)) m ≤ t_u)
    (hq : ∀ (idx : Fin (2 ^ k)) (m : Mem w),
      treeProbes (ds.prog (.query idx)) m ≤ t_q) :
    (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤ (t_u : ℝ) + (t_q : ℝ) ∧
    (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤ (max t_u t_q : ℝ) := by
  obtain ⟨Δ, hΔ⟩ := pd06_dynamic_partial_sums_worst_case_lb ds hcorr hk hδ hw hkw
  have htot_le : totalProbes ds (bitRevOps k δ Δ) ≤ 2 ^ k * (t_u + t_q) := by
    unfold totalProbes
    let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by
          have h1 := p.1.isLt; have h2 := p.2.isLt; rw [pow_succ]; omega⟩
        invFun := fun s =>
          (⟨s.val / 2, by
              have h : s.val < 2 ^ k * 2 := by simpa [pow_succ] using s.isLt
              omega⟩,
           ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> have := b.isLt <;> omega
        right_inv := fun s => by ext; dsimp; omega }
    have hsplit : ∑ s : Fin (2 ^ (k + 1)), opProbes ds (bitRevOps k δ Δ) s =
        ∑ leaf : Fin (2 ^ k),
          (opProbes ds (bitRevOps k δ Δ) ⟨2 * leaf.val, by have := leaf.isLt; rw [pow_succ]; omega⟩ +
           opProbes ds (bitRevOps k δ Δ) ⟨2 * leaf.val + 1, by have := leaf.isLt; rw [pow_succ]; omega⟩) := by
      calc
        _ = ∑ p : Fin (2 ^ k) × Fin 2, opProbes ds (bitRevOps k δ Δ) (e p) :=
          (Fintype.sum_equiv e (fun p => opProbes ds (bitRevOps k δ Δ) (e p)) _ (fun _ => rfl)).symm
        _ = ∑ leaf : Fin (2 ^ k), ∑ b : Fin 2, opProbes ds (bitRevOps k δ Δ) (e (leaf, b)) :=
          Fintype.sum_prod_type _
        _ = _ := by
          refine Finset.sum_congr rfl fun leaf _ => ?_
          rw [Fin.sum_univ_two]; simp [e]
    rw [hsplit]
    calc
      _ ≤ ∑ _leaf : Fin (2 ^ k), (t_u + t_q) := by
        refine Finset.sum_le_sum fun leaf _ => Nat.add_le_add ?_ ?_
        · unfold opProbes opTrace
          rw [bitRevOps_even]
          exact hu (bitRev k leaf) (Δ leaf) _
        · unfold opProbes opTrace
          rw [bitRevOps_odd]
          exact hq (bitRev k leaf) _
      _ = 2 ^ k * (t_u + t_q) := by simp [Finset.sum_const, smul_eq_mul]
  have htot_real : (totalProbes ds (bitRevOps k δ Δ) : ℝ) ≤
      ((2 ^ k : ℕ) : ℝ) * ((t_u : ℝ) + (t_q : ℝ)) := by
    exact_mod_cast htot_le
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsum : (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤ (t_u : ℝ) + (t_q : ℝ) :=
    le_of_mul_le_mul_right (by linarith) h2k_pos
  have hmax : (t_u : ℝ) + (t_q : ℝ) ≤ 2 * (max t_u t_q : ℝ) := by
    have h1 : (t_u : ℝ) ≤ (max t_u t_q : ℝ) := by exact_mod_cast le_max_left t_u t_q
    have h2 : (t_q : ℝ) ≤ (max t_u t_q : ℝ) := by exact_mod_cast le_max_right t_u t_q
    linarith
  exact ⟨hsum, by linarith⟩

/-! ## Section 3: Randomized Lower Bounds via Yao's Minimax Principle -/

/-- A randomized dynamic cell-probe data structure modeled as a uniform distribution over
`numCoins ≥ 1` deterministic cell-probe data structures (covering all rational coin
distributions by repetition). -/
structure RandCellProbeDS (Op Ans : Type) (w : ℕ) : Type where
  -- Number of random coin outcomes (strictly positive).
  numCoins : ℕ
  -- Proof that the random tape space is nonempty.
  numCoins_pos : 0 < numCoins
  -- Deterministic data structure realized for each coin outcome.
  inst : Fin numCoins → CellProbeDS Op Ans w

/-- Expected total probes of a randomized data structure on a fixed operation sequence. -/
noncomputable def expectedTotalProbes {Op Ans : Type} {w N : ℕ}
    (rds : RandCellProbeDS Op Ans w) (ops : Fin N → Op) : ℝ :=
  (∑ r : Fin rds.numCoins, (totalProbes (rds.inst r) ops : ℝ)) / (rds.numCoins : ℝ)

/-- **Las Vegas (Zero-Error) Randomized Lower Bound (`pd06_las_vegas_partial_sums_log_lb`):**
Every zero-error randomized dynamic cell-probe data structure for `PartialSums_{2^k}`
over `ZMod (2 ^ δ)` has a hard input sequence forcing expected total probes at least
`(1 / 384) * (δ / w) * (k - 2) * 2 ^ k` (amortized `≥ (1 / 768) * (δ / w) * (k - 2)`). -/
theorem pd06_las_vegas_partial_sums_log_lb {k δ w : ℕ}
    (rds : RandCellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hcorr : ∀ r : Fin rds.numCoins, CorrectPartialSumDS (rds.inst r))
    (hk : 3 ≤ k) (hδ : 1 ≤ δ) (hw : 1 ≤ w) (hkw : k ≤ 2 ^ w) :
    ∃ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
      (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
        expectedTotalProbes rds (bitRevOps k δ Δ) := by
  set L : ℝ := (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)
  set Ωcard : ℝ := (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
  have hΩ_pos : 0 < Ωcard := by
    change 0 < (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
    rw [card_fullAssign]; positivity
  have hR_pos : (0 : ℝ) < (rds.numCoins : ℝ) := Nat.cast_pos.mpr rds.numCoins_pos
  have hper_r : ∀ r : Fin rds.numCoins,
      L * Ωcard ≤ ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        (totalProbes (rds.inst r) (bitRevOps k δ Δ) : ℝ) := by
    intro r
    have h1 := pd06_dynamic_partial_sums_log_lb (rds.inst r) (hcorr r) hk hδ hw hkw
    have h2k_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ h2k_pos] at h1
    have hpow_succ : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    rw [hpow_succ] at h1
    have hL : (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) = L := by
      dsimp only [L]; ring
    rw [hL] at h1
    exact (le_div_iff₀ hΩ_pos).mp h1
  have havg : L * Ωcard ≤
      ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), expectedTotalProbes rds (bitRevOps k δ Δ) := by
    have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_r r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at hsum_r
    have hdiv := div_le_div_of_nonneg_right hsum_r (le_of_lt hR_pos)
    rw [Finset.sum_div] at hdiv
    have hlhs : (rds.numCoins : ℝ) * (L * Ωcard) / (rds.numCoins : ℝ) = L * Ωcard := by
      field_simp [ne_of_gt hR_pos]
    simpa [expectedTotalProbes, hlhs] using hdiv
  by_contra hnone
  push Not at hnone
  have hlt : ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ), expectedTotalProbes rds (bitRevOps k δ Δ) <
      ∑ _Δ : Fin (2 ^ k) → ZMod (2 ^ δ), L := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty_iff.mpr ⟨fun _ => 0⟩
    · intro Δ _; exact hnone Δ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith

/-- Decidability of `CorrectOnSeq` for any finite operation sequence on `PartialSumOp`. -/
instance decidableCorrectOnSeq {n B w N : ℕ}
    (ds : CellProbeDS (PartialSumOp n B) (ZMod B) w)
    (ops : Fin N → PartialSumOp n B) : Decidable (CorrectOnSeq ds ops) :=
  inferInstanceAs (Decidable (∀ t : Fin N, (∃ idx, ops t = .query idx) →
    ansAt ds ops t = psTrueAns ops t))

/-- Complement cardinality identity for a filtered `Finset.univ`. -/
private theorem card_filter_add_card_filter_not_univ {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card =
      Fintype.card α := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x : α, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x; by_cases hx : p x <;> simp [hx]
  simp_rw [h1]
  simp

/-- **Monte Carlo Randomized Lower Bound via Yao's Minimax (`pd06_rand_partial_sums_log_lb`):**
Suppose a randomized cell-probe data structure `rds` answers every bit-reversal operation
sequence `bitRevOps k δ Δ` completely correctly with probability at least `2 / 3` (error
`≤ 1 / 3`) and has expected total probes at most `P_max` on every sequence. Then for all
`k ≥ 5`, `1 ≤ δ`, `1 ≤ w` with `k ≤ 2 ^ w`:
`P_max ≥ (1 / 27648) * (δ / w) * (k - 4) * 2 ^ k`
(amortized `≥ (1 / 55296) * (δ / w) * (k - 4)` per operation). -/
theorem pd06_rand_partial_sums_log_lb {k δ w : ℕ}
    (rds : RandCellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w)
    (hk : 5 ≤ k) (hδ : 1 ≤ δ) (hw : 1 ≤ w) (hkw : k ≤ 2 ^ w)
    {P_max : ℝ}
    (herr : ∀ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
      (2 / 3 : ℝ) * (rds.numCoins : ℝ) ≤
        ((Finset.univ.filter fun r : Fin rds.numCoins =>
          CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card : ℝ))
    (hprobes : ∀ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
      expectedTotalProbes rds (bitRevOps k δ Δ) ≤ P_max) :
    (1 / 27648 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 4 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ P_max := by
  set Ωcard : ℝ := (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
  have hΩ_pos : 0 < Ωcard := by
    change 0 < (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)
    rw [card_fullAssign]; positivity
  have hR_pos : (0 : ℝ) < (rds.numCoins : ℝ) := Nat.cast_pos.mpr rds.numCoins_pos
  -- Per-coin error count (number of inputs `Δ` where `rds.inst r` errs) and average probes.
  let errCount : Fin rds.numCoins → ℕ := fun r =>
    (Finset.univ.filter fun Δ : Fin (2 ^ k) → ZMod (2 ^ δ) =>
      ¬ CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card
  let goodSet : Fin rds.numCoins → Finset (Fin (2 ^ k) → ZMod (2 ^ δ)) := fun r =>
    Finset.univ.filter fun Δ : Fin (2 ^ k) → ZMod (2 ^ δ) =>
      CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)
  let P_avg : Fin rds.numCoins → ℝ := fun r =>
    (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
      (totalProbes (rds.inst r) (bitRevOps k δ Δ) : ℝ)) / Ωcard
  have hP_nn : ∀ r, 0 ≤ P_avg r := fun r =>
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hΩ_pos)
  -- Double counting: `∑ r, errCount r ≤ (1 / 3) * numCoins * Ωcard`.
  have herr_sum : ∑ r : Fin rds.numCoins, (errCount r : ℝ) ≤
      (1 / 3 : ℝ) * (rds.numCoins : ℝ) * Ωcard := by
    have hnat : ∑ r : Fin rds.numCoins, errCount r =
        ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          (Finset.univ.filter fun r : Fin rds.numCoins =>
            ¬ CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card := by
      simp_rw [errCount, Finset.card_filter]
      exact Finset.sum_comm
    have hcast : ∑ r : Fin rds.numCoins, (errCount r : ℝ) =
        ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          ((Finset.univ.filter fun r : Fin rds.numCoins =>
            ¬ CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    have hper_Δ : ∀ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        ((Finset.univ.filter fun r : Fin rds.numCoins =>
          ¬ CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card : ℝ) ≤
          (1 / 3 : ℝ) * (rds.numCoins : ℝ) := by
      intro Δ
      have hcomp :
          (Finset.univ.filter fun r : Fin rds.numCoins =>
            CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card +
          (Finset.univ.filter fun r : Fin rds.numCoins =>
            ¬ CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card = rds.numCoins := by
        simpa [Fintype.card_fin] using card_filter_add_card_filter_not_univ
          (fun r : Fin rds.numCoins => CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ))
      have hcomp_r :
          ((Finset.univ.filter fun r : Fin rds.numCoins =>
            CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card : ℝ) +
          ((Finset.univ.filter fun r : Fin rds.numCoins =>
            ¬ CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card : ℝ) = (rds.numCoins : ℝ) := by
        exact_mod_cast hcomp
      linarith [herr Δ]
    calc
      _ ≤ ∑ _Δ : Fin (2 ^ k) → ZMod (2 ^ δ), (1 / 3 : ℝ) * (rds.numCoins : ℝ) :=
        Finset.sum_le_sum fun Δ _ => hper_Δ Δ
      _ = (1 / 3 : ℝ) * (rds.numCoins : ℝ) * Ωcard := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Double counting: `∑ r, P_avg r ≤ numCoins * P_max`.
  have hP_sum : ∑ r : Fin rds.numCoins, P_avg r ≤ (rds.numCoins : ℝ) * P_max := by
    have h1 : ∑ r : Fin rds.numCoins, P_avg r =
        (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          expectedTotalProbes rds (bitRevOps k δ Δ)) * (rds.numCoins : ℝ) / Ωcard := by
      dsimp only [P_avg, expectedTotalProbes]
      rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div]
      field_simp [ne_of_gt hR_pos, ne_of_gt hΩ_pos]
    rw [h1]
    have h2 : ∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        expectedTotalProbes rds (bitRevOps k δ Δ) ≤ Ωcard * P_max := by
      calc
        _ ≤ ∑ _Δ : Fin (2 ^ k) → ZMod (2 ^ δ), P_max := Finset.sum_le_sum fun Δ _ => hprobes Δ
        _ = Ωcard * P_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        expectedTotalProbes rds (bitRevOps k δ Δ)) * (rds.numCoins : ℝ) ≤
        Ωcard * P_max * (rds.numCoins : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hR_pos)
    have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hΩ_pos)
    have hsimp : Ωcard * P_max * (rds.numCoins : ℝ) / Ωcard = (rds.numCoins : ℝ) * P_max := by
      field_simp [ne_of_gt hΩ_pos]
    linarith
  -- Yao selection: find `r₀` with `errCount r₀ ≤ (5 / 6) * Ωcard` AND `P_avg r₀ ≤ 2 * P_max`.
  let badErr := Finset.univ.filter fun r : Fin rds.numCoins => (5 / 6 : ℝ) * Ωcard < (errCount r : ℝ)
  let badP := Finset.univ.filter fun r : Fin rds.numCoins => 2 * P_max < P_avg r
  have hbadErr_card : (badErr.card : ℝ) ≤ (2 / 5 : ℝ) * (rds.numCoins : ℝ) := by
    have h1 : (badErr.card : ℝ) * ((5 / 6 : ℝ) * Ωcard) ≤
        ∑ r : Fin rds.numCoins, (errCount r : ℝ) := by
      calc
        (badErr.card : ℝ) * ((5 / 6 : ℝ) * Ωcard)
            = ∑ _r ∈ badErr, (5 / 6 : ℝ) * Ωcard := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ badErr, (errCount r : ℝ) :=
            Finset.sum_le_sum fun r hr => le_of_lt (Finset.mem_filter.mp hr).2
        _ ≤ ∑ r : Fin rds.numCoins, (errCount r : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun r => Nat.cast_nonneg _
    have h2 : (badErr.card : ℝ) * (5 / 6 : ℝ) * Ωcard ≤ (1 / 3 : ℝ) * (rds.numCoins : ℝ) * Ωcard := by
      linarith [h1, herr_sum]
    have h3 : (badErr.card : ℝ) * (5 / 6 : ℝ) ≤ (1 / 3 : ℝ) * (rds.numCoins : ℝ) :=
      le_of_mul_le_mul_right h2 hΩ_pos
    linarith
  have hP_max_nn : 0 ≤ P_max := by
    have h0 := hprobes (fun _ => 0)
    have hnn : 0 ≤ expectedTotalProbes rds (bitRevOps k δ (fun _ => 0)) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hR_pos)
    linarith
  have hbadP_card : (badP.card : ℝ) ≤ (1 / 2 : ℝ) * (rds.numCoins : ℝ) := by
    by_cases hP0 : P_max = 0
    · have hzero : ∀ r : Fin rds.numCoins, P_avg r = 0 := by
        intro r
        have hle : P_avg r ≤ ∑ r' : Fin rds.numCoins, P_avg r' :=
          Finset.single_le_sum (fun r' _ => hP_nn r') (Finset.mem_univ r)
        rw [hP0, mul_zero] at hP_sum
        exact le_antisymm (le_trans hle hP_sum) (hP_nn r)
      have hemp : badP = ∅ := by
        ext r; simp [badP, hP0, hzero r]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hPpos : 0 < P_max := lt_of_le_of_ne hP_max_nn (Ne.symm hP0)
      have h1 : (badP.card : ℝ) * (2 * P_max) ≤ ∑ r : Fin rds.numCoins, P_avg r := by
        calc
          (badP.card : ℝ) * (2 * P_max)
              = ∑ _r ∈ badP, (2 * P_max) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r ∈ badP, P_avg r :=
              Finset.sum_le_sum fun r hr => le_of_lt (Finset.mem_filter.mp hr).2
          _ ≤ ∑ r : Fin rds.numCoins, P_avg r :=
              Finset.sum_le_univ_sum_of_nonneg hP_nn
      have h2 : (badP.card : ℝ) * (2 * P_max) ≤ (rds.numCoins : ℝ) * P_max :=
        le_trans h1 hP_sum
      have h3 : (badP.card : ℝ) * 2 ≤ (rds.numCoins : ℝ) :=
        le_of_mul_le_mul_right (by linarith) hPpos
      linarith
  have hexists_r : ∃ r₀ : Fin rds.numCoins, r₀ ∉ badErr ∧ r₀ ∉ badP := by
    by_contra hall
    push Not at hall
    have hcov : (Finset.univ : Finset (Fin rds.numCoins)) ⊆ badErr ∪ badP := by
      intro r _
      by_cases h1 : r ∈ badErr
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hall r h1)
    have hle : rds.numCoins ≤ badErr.card + badP.card := by
      calc rds.numCoins = (Finset.univ : Finset (Fin rds.numCoins)).card := by simp
        _ ≤ (badErr ∪ badP).card := Finset.card_le_card hcov
        _ ≤ badErr.card + badP.card := Finset.card_union_le _ _
    have hle_r : (rds.numCoins : ℝ) ≤ (badErr.card : ℝ) + (badP.card : ℝ) := by exact_mod_cast hle
    linarith [hbadErr_card, hbadP_card, hR_pos]
  obtain ⟨r₀, hr_err, hr_P⟩ := hexists_r
  have herr_le : (errCount r₀ : ℝ) ≤ (5 / 6 : ℝ) * Ωcard :=
    le_of_not_gt fun hgt => hr_err (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  have hP_le : P_avg r₀ ≤ 2 * P_max :=
    le_of_not_gt fun hgt => hr_P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  have hgood_card : (1 / 6 : ℝ) * Ωcard ≤ ((goodSet r₀).card : ℝ) := by
    have hcomp : (goodSet r₀).card + errCount r₀ = Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) :=
      card_filter_add_card_filter_not_univ
        (fun Δ : Fin (2 ^ k) → ZMod (2 ^ δ) => CorrectOnSeq (rds.inst r₀) (bitRevOps k δ Δ))
    have hcomp_r : ((goodSet r₀).card : ℝ) + (errCount r₀ : ℝ) = Ωcard := by
      dsimp only [Ωcard]; exact_mod_cast hcomp
    linarith
  have hlb := pd06_partial_sums_eta_correct_lb (rds.inst r₀) (s := 4) (by omega) hδ hw hkw
    (goodSet r₀) (fun Δ hΔ => (Finset.mem_filter.mp hΔ).2)
    (η := 1 / 6) (by norm_num) (by norm_num) hgood_card (by
      have hpow : 2 ^ 16 ≤ 2 ^ (δ * 2 ^ 4) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have h65536 : (65536 : ℝ) ≤ ((2 ^ (δ * 2 ^ 4) : ℕ) : ℝ) := by exact_mod_cast hpow
      norm_num at h65536 ⊢
      linarith)
  change ((1 / 6 : ℝ) ^ 2 / 384) * ((δ : ℝ) / (w : ℝ)) * ((k - 4 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
      P_avg r₀ at hlb
  linarith

/-! ## Section 4: Matching Tight `O(log N)` Segment-Tree Upper Bound -/

/-- Encode an element of `ZMod (2 ^ δ)` into a `w`-bit cell when `δ ≤ w`. -/
def encZMod {δ w : ℕ} (hδw : δ ≤ w) (x : ZMod (2 ^ δ)) : Fin (2 ^ w) :=
  ⟨x.val, lt_of_lt_of_le (ZMod.val_lt x) (Nat.pow_le_pow_right (by decide) hδw)⟩

/-- Decode a `w`-bit cell back into `ZMod (2 ^ δ)`. -/
def decZMod {δ w : ℕ} (v : Fin (2 ^ w)) : ZMod (2 ^ δ) :=
  (v.val : ZMod (2 ^ δ))

/-- Decoding an encoded `ZMod (2 ^ δ)` element recovers it identically. -/
theorem decZMod_encZMod {δ w : ℕ} (hδw : δ ≤ w) (x : ZMod (2 ^ δ)) :
    decZMod (encZMod hδw x) = x :=
  ZMod.natCast_zmod_val x

/-- Adaptive probe tree for a segment-tree `update(idx, delta)`: walks `d + 1` nodes
from `p` up to the root (`p, p / 2, ..., p / 2 ^ d`), reading and adding `delta` to each. -/
def segUpdateTree {δ w : ℕ} (hδw : δ ≤ w) (delta : ZMod (2 ^ δ)) :
    ℕ → ℕ → ProbeTree w (ZMod (2 ^ δ))
  | 0, p =>
    .read p fun old => .write p (encZMod hδw (decZMod old + delta)) (.done 0)
  | d + 1, p =>
    .read p fun old =>
      .write p (encZMod hδw (decZMod old + delta)) (segUpdateTree hδw delta d (p / 2))

/-- Adaptive probe tree loop for a segment-tree prefix-sum `query`: climbs `d` levels
from `p`, reading left sibling `p - 1` whenever `p` is odd (a right child). -/
def segQueryLoop {δ w : ℕ} : ℕ → ℕ → ZMod (2 ^ δ) → ProbeTree w (ZMod (2 ^ δ))
  | 0, _, acc => .done acc
  | d + 1, p, acc =>
    if p % 2 = 1 then
      .read (p - 1) fun lv => segQueryLoop d (p / 2) (acc + decZMod lv)
    else
      segQueryLoop d (p / 2) acc

/-- Adaptive probe tree for `query(idx)` on `2 ^ k` elements: reads leaf `2 ^ k + idx`
and climbs `k` levels with `segQueryLoop`. -/
def segQueryTree {δ w : ℕ} (k : ℕ) (idx : Fin (2 ^ k)) : ProbeTree w (ZMod (2 ^ δ)) :=
  .read (2 ^ k + idx.val) fun lv => segQueryLoop k (2 ^ k + idx.val) (decZMod lv)

/-- Explicit heap-indexed binary segment tree cell-probe data structure for dynamic
partial sums on `2 ^ k` elements over `ZMod (2 ^ δ)` with `δ ≤ w`. -/
def segTreeDS (k δ w : ℕ) (hδw : δ ≤ w) :
    CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w where
  initMem := fun _ => ⟨0, Nat.pos_of_ne_zero (pow_ne_zero w (by decide))⟩
  prog := fun op => match op with
    | .update idx delta => segUpdateTree hδw delta k (2 ^ k + idx.val)
    | .query idx => segQueryTree k idx

/-- Exact probe count of `segUpdateTree`: `2 * (d + 1)` probes on every memory `m`. -/
theorem segUpdateTree_probes {δ w : ℕ} (hδw : δ ≤ w) (delta : ZMod (2 ^ δ))
    (d p : ℕ) (m : Mem w) :
    treeProbes (segUpdateTree hδw delta d p) m = 2 * (d + 1) := by
  induction d generalizing p m with
  | zero => simp [segUpdateTree, treeProbes, treeTrace]
  | succ d ih =>
    simp only [segUpdateTree, treeProbes, treeTrace, List.length_cons]
    have h := ih (p / 2) (memUpdate m p (encZMod hδw (decZMod (m p) + delta)))
    unfold treeProbes at h
    omega

/-- Upper bound on probe count of `segQueryLoop`: at most `d` probes on every memory `m`. -/
theorem segQueryLoop_probes_le {δ w : ℕ} (d p : ℕ) (acc : ZMod (2 ^ δ)) (m : Mem w) :
    treeProbes (segQueryLoop d p acc) m ≤ d := by
  induction d generalizing p acc with
  | zero => simp [segQueryLoop, treeProbes, treeTrace]
  | succ d ih =>
    unfold segQueryLoop
    split_ifs with hmod
    · simp only [treeProbes, treeTrace, List.length_cons]
      have h := ih (p / 2) (acc + decZMod (m (p - 1)))
      unfold treeProbes at h
      omega
    · exact Nat.le_succ_of_le (ih (p / 2) acc)

/-- Probe count of `segQueryTree`: at most `k + 1` probes on every memory `m`. -/
theorem segQueryTree_probes_le {δ w : ℕ} (k : ℕ) (idx : Fin (2 ^ k)) (m : Mem w) :
    treeProbes (segQueryTree (δ := δ) (w := w) k idx) m ≤ k + 1 := by
  simp only [segQueryTree, treeProbes, treeTrace, List.length_cons]
  have h := segQueryLoop_probes_le (δ := δ) k (2 ^ k + idx.val)
    (decZMod (δ := δ) (m (2 ^ k + idx.val))) m
  unfold treeProbes at h
  omega

/-- `segQueryLoop` performs zero writes, leaving memory completely unchanged. -/
theorem segQueryLoop_mem_eq {δ w : ℕ} (d p : ℕ) (acc : ZMod (2 ^ δ)) (m : Mem w) :
    (evalTree (segQueryLoop d p acc) m).2 = m := by
  induction d generalizing p acc with
  | zero => rfl
  | succ d ih =>
    unfold segQueryLoop
    split_ifs
    · exact ih (p / 2) (acc + decZMod (m (p - 1)))
    · exact ih (p / 2) acc

/-- Segment-tree memory invariant: for every level `d ≤ k` and block index `q < 2 ^ (k - d)`,
cell `2 ^ (k - d) + q` stores the exact block sum `∑_{j / 2^d = q} A[j]`. -/
def SegInvariant (k δ w : ℕ) (hδw : δ ≤ w) (A : Fin (2 ^ k) → ZMod (2 ^ δ)) (m : Mem w) : Prop :=
  ∀ (d : ℕ), d ≤ k → ∀ (q : ℕ), q < 2 ^ (k - d) →
    m (2 ^ (k - d) + q) =
      encZMod hδw (∑ j : Fin (2 ^ k), if j.val / 2 ^ d = q then A j else 0)

/-- Memory effect of `segUpdateTree`: for any address `a`, if `a` equals `p / 2 ^ r` for some
`r ≤ d` (and `p / 2 ^ r` are pairwise distinct because `p ≥ 2 ^ d`), cell `a` increases by
`delta`; otherwise `a` is unchanged. -/
theorem segUpdateTree_mem_eval {δ w : ℕ} (hδw : δ ≤ w) (delta : ZMod (2 ^ δ))
    (d p : ℕ) (hp : 2 ^ d ≤ p) (m : Mem w) (a : ℕ) :
    (evalTree (segUpdateTree hδw delta d p) m).2 a =
      if ∃ r ≤ d, a = p / 2 ^ r then
        encZMod hδw (decZMod (m a) + delta)
      else
        m a := by
  induction d generalizing p m with
  | zero =>
    simp only [segUpdateTree, evalTree]
    by_cases h : a = p
    · subst h
      have hex : ∃ r ≤ 0, a = a / 2 ^ r := ⟨0, le_refl 0, by simp⟩
      simp only [memUpdate_same, hex, ↓reduceIte]
    · have hnex : ¬ ∃ r ≤ 0, a = p / 2 ^ r := by
        rintro ⟨r, hr, ha⟩
        have hr0 : r = 0 := by omega
        subst hr0; simp at ha; exact h ha
      simp only [memUpdate_other m p a _ h, hnex, ↓reduceIte]
  | succ d ih =>
    simp only [segUpdateTree, evalTree]
    have hp2 : 2 ^ d ≤ p / 2 := by
      rw [pow_succ] at hp; omega
    have h2pos : 0 < 2 ^ (d + 1) := by positivity
    have hgt : p / 2 < p := Nat.div_lt_self (by omega) (by decide)
    rw [ih (p / 2) hp2 (memUpdate m p (encZMod hδw (decZMod (m p) + delta)))]
    have hnot_tail : ¬ ∃ r ≤ d, p = (p / 2) / 2 ^ r := by
      rintro ⟨r, _, hpeq⟩
      have hle : (p / 2) / 2 ^ r ≤ p / 2 := Nat.div_le_self _ _
      omega
    by_cases hap : a = p
    · subst hap
      have hex : ∃ r ≤ d + 1, a = a / 2 ^ r := ⟨0, Nat.zero_le _, by simp⟩
      simp [hnot_tail, hex, memUpdate]
    · have hex_iff : (∃ r ≤ d, a = (p / 2) / 2 ^ r) ↔ (∃ r ≤ d + 1, a = p / 2 ^ r) := by
        constructor
        · rintro ⟨r, hr, ha⟩
          refine ⟨r + 1, by omega, ?_⟩
          rw [ha, Nat.div_div_eq_div_mul, ← pow_succ']
        · rintro ⟨r, hr, ha⟩
          cases r with
          | zero => simp at ha; exact absurd ha hap
          | succ r' =>
            refine ⟨r', by omega, ?_⟩
            rw [ha, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [memUpdate_other m p a _ hap]
      by_cases h : ∃ r ≤ d, a = (p / 2) / 2 ^ r
      · have h' := hex_iff.mp h
        simp [h, h']
      · have h' : ¬ ∃ r ≤ d + 1, a = p / 2 ^ r := fun x => h (hex_iff.mpr x)
        simp [h, h']

/-- `segUpdateTree` preserves `SegInvariant` under `psStep A (.update idx delta)`. -/
theorem segUpdateTree_preserves_invariant {k δ w : ℕ} (hδw : δ ≤ w)
    (A : Fin (2 ^ k) → ZMod (2 ^ δ)) (m : Mem w)
    (hinv : SegInvariant k δ w hδw A m) (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ δ)) :
    SegInvariant k δ w hδw (psStep A (.update idx delta))
      (evalTree (segUpdateTree hδw delta k (2 ^ k + idx.val)) m).2 := by
  intro d hd q hq
  rw [segUpdateTree_mem_eval hδw delta k (2 ^ k + idx.val) (Nat.le_add_right _ _) m]
  -- Characterize when `2 ^ (k - d) + q = (2 ^ k + idx) / 2 ^ r` for some `r ≤ k`.
  have hdiv_form : ∀ r ≤ k, (2 ^ k + idx.val) / 2 ^ r = 2 ^ (k - r) + idx.val / 2 ^ r := by
    intro r hr
    have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr]
    calc
      (2 ^ k + idx.val) / 2 ^ r = (2 ^ r * 2 ^ (k - r) + idx.val) / 2 ^ r := by
        congr 1; exact congrArg (· + idx.val) hpow
      _ = 2 ^ (k - r) + idx.val / 2 ^ r :=
        Nat.mul_add_div (by positivity : 0 < 2 ^ r) (2 ^ (k - r)) idx.val
  have hex_iff : (∃ r ≤ k, 2 ^ (k - d) + q = (2 ^ k + idx.val) / 2 ^ r) ↔ q = idx.val / 2 ^ d := by
    constructor
    · rintro ⟨r, hr, heq⟩
      rw [hdiv_form r hr] at heq
      have hidx_div : idx.val / 2 ^ r < 2 ^ (k - r) := by
        have hlt : idx.val < 2 ^ (k - r) * 2 ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hr]; exact idx.isLt
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hrd : r = d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : 2 ^ (k - d + 1) ≤ 2 ^ (k - r) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpow1 : 2 ^ (k - d + 1) = 2 ^ (k - d) + 2 ^ (k - d) := by
            rw [pow_succ]; omega
          have hlt_lhs : 2 ^ (k - d) + q < 2 ^ (k - r) := by omega
          have hge_rhs : 2 ^ (k - r) ≤ 2 ^ (k - r) + idx.val / 2 ^ r := Nat.le_add_right _ _
          omega
        · have hle : 2 ^ (k - r + 1) ≤ 2 ^ (k - d) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpow1 : 2 ^ (k - r + 1) = 2 ^ (k - r) + 2 ^ (k - r) := by
            rw [pow_succ]; omega
          have hlt_rhs : 2 ^ (k - r) + idx.val / 2 ^ r < 2 ^ (k - d) := by omega
          have hge_lhs : 2 ^ (k - d) ≤ 2 ^ (k - d) + q := Nat.le_add_right _ _
          omega
      subst hrd
      omega
    · intro hqeq
      refine ⟨d, hd, ?_⟩
      rw [hdiv_form d hd, hqeq]
  -- Compute the updated block sum directly.
  have hsum_upd :
      (∑ j : Fin (2 ^ k), if j.val / 2 ^ d = q then psStep A (.update idx delta) j else 0) =
      (∑ j : Fin (2 ^ k), if j.val / 2 ^ d = q then A j else 0) +
        (if q = idx.val / 2 ^ d then delta else 0) := by
    have hpt : ∀ j : Fin (2 ^ k),
        (if j.val / 2 ^ d = q then psStep A (.update idx delta) j else 0) =
          (if j.val / 2 ^ d = q then A j else 0) +
            (if j = idx then (if q = idx.val / 2 ^ d then delta else 0) else 0) := by
      intro j
      by_cases hj : j = idx
      · subst hj
        simp only [psStep, Function.update_self, ↓reduceIte]
        by_cases hq' : q = j.val / 2 ^ d
        · subst hq'
          simp
        · have hq'' : j.val / 2 ^ d ≠ q := Ne.symm hq'
          simp only [hq', hq'', ↓reduceIte, add_zero]
      · simp [psStep, hj]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib]
    congr 1
    simp
  rw [hsum_upd, hinv d hd q hq, decZMod_encZMod]
  by_cases hq' : q = idx.val / 2 ^ d
  · have hex := hex_iff.mpr hq'
    simp only [hex, ↓reduceIte]
    simp only [hq', ↓reduceIte]
  · have hnex : ¬ ∃ r ≤ k, 2 ^ (k - d) + q = (2 ^ k + idx.val) / 2 ^ r :=
      fun h => hq' (hex_iff.mp h)
    simp only [hnex, ↓reduceIte]
    simp only [hq', ↓reduceIte, add_zero]

/-- Exact evaluation lemma for `segQueryLoop` under `SegInvariant`: climbing `d` levels from
node `(r, q)` (with `r + d ≤ k` and `q < 2 ^ (k - r)`) accumulates the exact sum of `A[j]`
over all `j` sharing the ancestor block `j / 2 ^ (r + d) = q / 2 ^ d` with `j / 2 ^ r < q`. -/
theorem segQueryLoop_eval {k δ w : ℕ} (hδw : δ ≤ w)
    (A : Fin (2 ^ k) → ZMod (2 ^ δ)) (m : Mem w)
    (hinv : SegInvariant k δ w hδw A m) :
    ∀ (d r q : ℕ), r + d ≤ k → q < 2 ^ (k - r) → ∀ (acc : ZMod (2 ^ δ)),
      (evalTree (segQueryLoop d (2 ^ (k - r) + q) acc) m).1 =
        acc + ∑ j : Fin (2 ^ k),
          if j.val / 2 ^ (r + d) = q / 2 ^ d ∧ j.val / 2 ^ r < q then A j else 0 := by
  intro d
  induction d with
  | zero =>
    intro r q _ _ acc
    simp only [segQueryLoop, evalTree, Nat.add_zero, pow_zero, Nat.div_one]
    have hzero : (∑ j : Fin (2 ^ k),
        if j.val / 2 ^ r = q ∧ j.val / 2 ^ r < q then A j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · omega
      · rfl
    rw [hzero, add_zero]
  | succ d ih =>
    intro r q hrd hq acc
    have hkr_pos : 1 ≤ k - r := by omega
    have hpow_even : 2 ^ (k - r) = 2 * 2 ^ (k - (r + 1)) := by
      have : k - r = (k - (r + 1)) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hmod_eq : (2 ^ (k - r) + q) % 2 = q % 2 := by
      rw [hpow_even]; omega
    have hdiv_eq : (2 ^ (k - r) + q) / 2 = 2 ^ (k - (r + 1)) + q / 2 := by
      rw [hpow_even]; omega
    have hq2 : q / 2 < 2 ^ (k - (r + 1)) := by
      rw [hpow_even] at hq; omega
    have hr1d : (r + 1) + d = r + (d + 1) := by omega
    have hqdiv : (q / 2) / 2 ^ d = q / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    unfold segQueryLoop
    rw [hmod_eq]
    by_cases hodd : q % 2 = 1
    · simp only [hodd, ↓reduceIte, evalTree]
      rw [hdiv_eq, ih (r + 1) (q / 2) (by omega) hq2]
      have hqm1_lt : q - 1 < 2 ^ (k - r) := by omega
      have hp_sub : 2 ^ (k - r) + q - 1 = 2 ^ (k - r) + (q - 1) := by omega
      rw [hp_sub, hinv r (by omega) (q - 1) hqm1_lt, decZMod_encZMod, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hr1d, hqdiv]
      -- Split `j / 2^r < q` (with `q` odd) into `j / 2^r = q - 1` vs `j / 2^(r+1) < q / 2`.
      have hj_div1 : j.val / 2 ^ (r + 1) = (j.val / 2 ^ r) / 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hj_div_d : j.val / 2 ^ (r + (d + 1)) = (j.val / 2 ^ r) / 2 ^ (d + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      by_cases h1 : j.val / 2 ^ r = q - 1
      · have h2 : ¬ j.val / 2 ^ (r + 1) < q / 2 := by rw [hj_div1, h1]; omega
        have h3 : j.val / 2 ^ (r + (d + 1)) = q / 2 ^ (d + 1) := by
          rw [hj_div_d, h1]
          have hq_eq : q = 2 * (q / 2) + 1 := by omega
          have hqm1_eq : q - 1 = 2 * (q / 2) := by omega
          have hpow1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
          rw [hpow1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have : (q - 1) / 2 = q / 2 := by omega
          rw [this]
        have h4' : q - 1 < q := by omega
        simp only [h1, h2, h3, h4', and_false, and_true, ↓reduceIte, add_zero]
      · have hiff : j.val / 2 ^ (r + 1) < q / 2 ↔ j.val / 2 ^ r < q := by
          rw [hj_div1]; omega
        by_cases h2 : j.val / 2 ^ (r + (d + 1)) = q / 2 ^ (d + 1) ∧ j.val / 2 ^ (r + 1) < q / 2
        · have h3 : j.val / 2 ^ (r + (d + 1)) = q / 2 ^ (d + 1) ∧ j.val / 2 ^ r < q :=
            ⟨h2.1, hiff.mp h2.2⟩
          simp [h1, h2, h3]
        · have h3 : ¬ (j.val / 2 ^ (r + (d + 1)) = q / 2 ^ (d + 1) ∧ j.val / 2 ^ r < q) :=
            fun x => h2 ⟨x.1, hiff.mpr x.2⟩
          simp [h1, h2, h3]
    · simp only [hodd, ↓reduceIte]
      rw [hdiv_eq, ih (r + 1) (q / 2) (by omega) hq2]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hr1d, hqdiv]
      have hj_div1 : j.val / 2 ^ (r + 1) = (j.val / 2 ^ r) / 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hiff : j.val / 2 ^ (r + 1) < q / 2 ↔ j.val / 2 ^ r < q := by
        rw [hj_div1]; omega
      simp [hiff]

/-- Under `SegInvariant`, `segQueryTree k idx` returns the exact prefix sum `psPrefixSum A idx`. -/
theorem segQueryTree_eval {k δ w : ℕ} (hδw : δ ≤ w)
    (A : Fin (2 ^ k) → ZMod (2 ^ δ)) (m : Mem w)
    (hinv : SegInvariant k δ w hδw A m) (idx : Fin (2 ^ k)) :
    (evalTree (segQueryTree (δ := δ) (w := w) k idx) m).1 = psPrefixSum A idx := by
  simp only [segQueryTree, evalTree]
  have hleaf : decZMod (m (2 ^ k + idx.val)) = A idx := by
    have h0 := hinv 0 (Nat.zero_le k) idx.val (by simp)
    simp only [Nat.sub_zero, pow_zero, Nat.div_one] at h0
    rw [h0, decZMod_encZMod]
    have hpt : ∀ j : Fin (2 ^ k), (if j.val = idx.val then A j else 0) = if j = idx then A j else 0 := by
      intro j
      by_cases h : j = idx
      · subst h; simp
      · have hv : j.val ≠ idx.val := fun heq => h (Fin.ext heq)
        simp [h, hv]
    simp_rw [hpt]
    simp
  rw [hleaf]
  have hloop := segQueryLoop_eval hδw A m hinv k 0 idx.val (by omega) (by simp) (A idx)
  simp only [Nat.sub_zero, Nat.zero_add, pow_zero, Nat.div_one] at hloop
  rw [hloop]
  unfold psPrefixSum
  have hsplit : (∑ j : Fin (2 ^ k), if j.val ≤ idx.val then A j else 0) =
      A idx + ∑ j : Fin (2 ^ k),
        if j.val / 2 ^ k = idx.val / 2 ^ k ∧ j.val < idx.val then A j else 0 := by
    have hpt : ∀ j : Fin (2 ^ k),
        (if j.val ≤ idx.val then A j else 0) =
          (if j = idx then A j else 0) +
            (if j.val / 2 ^ k = idx.val / 2 ^ k ∧ j.val < idx.val then A j else 0) := by
      intro j
      have hj0 : j.val / 2 ^ k = 0 := Nat.div_eq_of_lt j.isLt
      have hi0 : idx.val / 2 ^ k = 0 := Nat.div_eq_of_lt idx.isLt
      by_cases heq : j = idx
      · subst heq; simp
      · have hne : j.val ≠ idx.val := fun h => heq (Fin.ext h)
        by_cases hlt : j.val < idx.val
        · have hle : j.val ≤ idx.val := Nat.le_of_lt hlt
          simp [heq, hlt, hle, hj0, hi0]
        · have hnotle : ¬ j.val ≤ idx.val := by omega
          simp [heq, hlt, hnotle]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib]
    congr 1
    simp
  exact hsplit.symm

/-- **Matching Tight `O(log N)` Segment-Tree Upper Bound (`segment_tree_upper_bound`):**
For every `k, δ, w : ℕ` with `δ ≤ w`, `segTreeDS k δ w hδw` is a correct deterministic
dynamic cell-probe data structure for `PartialSums_{2^k}` over `ZMod (2 ^ δ)` executing
every `update` in exactly `2 * k + 2` cell probes and every `query` in at most `k + 1`
cell probes. -/
theorem segment_tree_upper_bound (k δ w : ℕ) (hδw : δ ≤ w) :
    CorrectPartialSumDS (segTreeDS k δ w hδw) ∧
    (∀ (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ δ)) (m : Mem w),
      treeProbes ((segTreeDS k δ w hδw).prog (.update idx delta)) m = 2 * k + 2) ∧
    (∀ (idx : Fin (2 ^ k)) (m : Mem w),
      treeProbes ((segTreeDS k δ w hδw).prog (.query idx)) m ≤ k + 1) := by
  refine ⟨?_, fun idx delta m => segUpdateTree_probes hδw delta k (2 ^ k + idx.val) m,
    fun idx m => segQueryTree_probes_le k idx m⟩
  intro N ops
  have hinv_all : ∀ t : ℕ, SegInvariant k δ w hδw (psArrayAt ops t) (memAt (segTreeDS k δ w hδw) ops t) := by
    intro t
    induction t with
    | zero =>
      intro d hd q hq
      simp only [psArrayAt, memAt, segTreeDS, ite_self, Finset.sum_const_zero, encZMod, ZMod.val_zero]
    | succ t ih =>
      simp only [psArrayAt, memAt]
      split_ifs with ht
      · cases hop : ops ⟨t, ht⟩ with
        | update idx delta =>
          exact segUpdateTree_preserves_invariant hδw _ _ ih idx delta
        | query idx =>
          have hmem : (evalTree ((segTreeDS k δ w hδw).prog (.query idx))
              (memAt (segTreeDS k δ w hδw) ops t)).2 = memAt (segTreeDS k δ w hδw) ops t := by
            simp only [segTreeDS, segQueryTree, evalTree]
            exact segQueryLoop_mem_eq k _ _ _
          rw [hmem]
          simpa [psStep] using ih
      · exact ih
  intro t ⟨idx, hq⟩
  unfold ansAt psTrueAns
  rw [hq]
  exact segQueryTree_eval hδw (psArrayAt ops t.val) (memAt (segTreeDS k δ w hδw) ops t.val)
    (hinv_all t.val) idx

end PNP.PD06LogCellProbeLowerBoundTheorem
