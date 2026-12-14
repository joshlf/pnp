/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ER14CayleyPermABPCore

/-!
# Exact Non-Commutative ABP Characterization for Disjoint Two-Cycles & Average-Case Bounds

This module formalizes Section 4 of Christian Engels and B. V. Raghavendra Rao,
*New Algorithms and Hard Instances for Non-Commutative Computation*
(*Discrete Applied Mathematics* 279:52–65, 2020, `doi:10.1016/j.dam.2019.09.003`,
arXiv:1409.0742v3), repairing and sharpening all bounds over **every** field `F`:

1. **Fixed-Point-Free Involutions, Disjoint 2-Cycles `G_π`, and Half-Open Cuts (Section 4):**
   - Formalizes `FPFInvolution n`, the disjoint 2-cycle digraph with self-loops
     `disjointCycleGraph π`, and the half-open cut `halfOpenCut π k = { a | a < k ≤ π(a) }`,
     together with `cutParam π = max_{0 ≤ k ≤ n} |halfOpenCut π k|`.
   - Proves that every SCC of `disjointCycleGraph π` has cardinality `2` and that
     `|pendingSet (disjointCycleGraph π) k| = |halfOpenCut π k|`.

2. **Repaired `Lemma 4.1`, Counterexample to Original Proof, and Sharpened `Lemma 4.2`:**
   - Repairs `Lemma 4.1` (`cutParam π ≤ near(G_π)`) via the averaging inequality
     `∑_{a ∈ C_k} (π(a) - a) ≥ r^2` over `ℕ`, and exhibits the concrete counterexample
     `π = (0, 2)(1, 3)` at `k = 2` refuting the original paper proof's extremal-pair claim.
   - Specializes `sccPendingABP` from `PNP.ER14CayleyPermABPCore` to prove sharpened `Lemma 4.2`:
     explicit layered `NCABP`s compute `C-perm(G_π)` and `C-det(G_π)` with exact layer-`k` width
     `2 ^ |halfOpenCut π k|` and total size `∑_{k=0}^n 2 ^ |halfOpenCut π k|`.

3. **Repaired `Lemma 4.3` & `Theorem 4.2`, Exact Minimum ABP Size, `Corollary 4.1`, and
   Commutative Formula Separation:**
   - Repairs `Lemma 4.3` and `Theorem 4.2` (fixing the closed-interval and `M_{|C_k|}` index
     defects, concretely refuted at `n = 6, π = (0,1)(2,4)(3,5), k = 4` where
     `rank(M_2) = 1 < 4 = rank(M_4)`), exhibiting the explicit `2^{|C_k^{ho}|} × 2^{|C_k^{ho}|}`
     diagonal submatrix (`1` for `C-perm`, `±1`-diagonal squaring to `1` for `C-det`) inside
     `nisanMat f n k`.
   - Combines upper and lower bounds via `minNCABPSize_eq_sum_ranks` to establish the **exact**
     characterization over every field `F`:
     `minNCABPSize F n (graphCayleyPerm F G_π) = minNCABPSize F n (graphCayleyDet F G_π) = ∑ k, 2 ^ |halfOpenCut π k|`.
   - Proves `Corollary 4.1` (`halfShiftInvolution m` achieves `cutParam = m = n / 2` and
     `minNCABPSize ≥ 2 ^ m`), contrasted against the `O(n)`-size commutative formula computing
     `ncToMvPoly (graphCayleyPerm F G_π)`.

4. **Inline Scheinerman Exact Moments, 2× Sharpened `Lemma 4.4`, and Pure-`ℕ` Chebyshev
   Concentration (`Theorem 4.4`, `Corollary 4.2`, `Theorem 4.3`):**
   - Proves `|FPFInvolution (2 * m)| = (2m - 1)!!`, the exact cut-edge identity
     `∑_{c < π(c)} |halfOpenCut π c| = |E(H_π)|` (sharpening `Lemma 4.4` to `|E(H_π)| ≤ m · cut(π)`),
     and the exact Scheinerman first and second moments in pure integer arithmetic (`0` `Real`,
     `0` `ℚ`, `0` `MeasureTheory`):
     * `3 * ∑_π |E(H_π)| = m * (m - 1) * (2m - 1)!!`,
     * `45 * ∑_π |E(H_π)|^2 = m * (m - 1) * (5 * m^2 - 3 * m + 1) * (2m - 1)!!`,
     * `5 * ∑_π (3 * |E(H_π)| - m * (m - 1))^2 = m * (m - 1) * (2 * m + 1) * (2m - 1)!!`.
   - Deduces pure cross-multiplied `ℕ` Chebyshev concentration for both Scheinerman's
     `m(m - 1)/3 - n^{7/4}` threshold (`Theorem 4.4`) and the average-case exponential lower
     bound (`Corollary 4.2` & `Theorem 4.3`): strictly more than `1 - 1 / √(2m)` of all
     fixed-point-free involutions on `2m ≥ 16` vertices satisfy `cut(π) > (m - 1) / 6` and
     `minNCABPSize ≥ 2 ^ ((m - 1) / 6)`.
-/

namespace PNP.ER14DisjointCycleExactABPTheorem

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.ER14CayleyPermABPCore

/-! ## Section 1: Fixed-Point-Free Involutions, Disjoint 2-Cycles, and Half-Open Cuts -/

/-- A fixed-point-free involution on `Fin n`: a permutation `perm` satisfying `perm (perm i) = i`
and `perm i ≠ i` for all `i : Fin n`. -/
@[ext]
structure FPFInvolution (n : Nat) where
  perm : Equiv.Perm (Fin n)
  invol : ∀ i : Fin n, perm (perm i) = i
  fpf : ∀ i : Fin n, perm i ≠ i

/-- Decidable equality on `FPFInvolution n`. -/
instance instDecidableEqFPFInvolution (n : Nat) : DecidableEq (FPFInvolution n) := fun a b =>
  if h : a.perm = b.perm then isTrue (FPFInvolution.ext h)
  else isFalse fun hab => h (congrArg FPFInvolution.perm hab)

/-- `FPFInvolution n` is equivalent to a decidable subtype of `Equiv.Perm (Fin n)`. -/
def fpfInvolutionEquivSubtype (n : Nat) :
    FPFInvolution n ≃ { σ : Equiv.Perm (Fin n) // (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) } where
  toFun π := ⟨π.perm, π.invol, π.fpf⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `FPFInvolution n`. -/
instance instFintypeFPFInvolution (n : Nat) : Fintype (FPFInvolution n) :=
  Fintype.ofEquiv _ (fpfInvolutionEquivSubtype n).symm

/-- Disjoint 2-cycle directed graph `G_π` with self-loops on every vertex and directed edges
`(i, π(i))` for all `i : Fin n`. -/
def disjointCycleGraph {n : Nat} (π : FPFInvolution n) : DiGraph n where
  adj i j := decide (j = i ∨ j = π.perm i)

/-- Reachability in `disjointCycleGraph π`: `v` is reachable from `u` iff `v = u ∨ v = π u`. -/
theorem disjointCycleGraph_reachable {n : Nat} (π : FPFInvolution n) (u v : Fin n) :
    (disjointCycleGraph π).Reachable u v ↔ v = u ∨ v = π.perm u := by
  constructor
  · intro h
    induction h with
    | refl => left; rfl
    | @tail b c _ hbc ih =>
        simp only [disjointCycleGraph, decide_eq_true_eq] at hbc
        rcases ih with rfl | rfl
        · exact hbc
        · rcases hbc with rfl | rfl
          · right; rfl
          · left; exact π.invol u
  · rintro (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [disjointCycleGraph])

/-- Mutual reachability in `disjointCycleGraph π`: `u` and `v` are strongly connected iff
`v = u ∨ v = π u`. -/
theorem disjointCycleGraph_stronglyConnected {n : Nat} (π : FPFInvolution n) (u v : Fin n) :
    (disjointCycleGraph π).StronglyConnected u v ↔ v = u ∨ v = π.perm u := by
  constructor
  · intro h; exact (disjointCycleGraph_reachable π u v).mp h.1
  · intro h
    refine ⟨(disjointCycleGraph_reachable π u v).mpr h, (disjointCycleGraph_reachable π v u).mpr ?_⟩
    rcases h with rfl | rfl
    · left; rfl
    · right; exact (π.invol u).symm

/-- Every strongly connected component of `disjointCycleGraph π` is the 2-element set `{u, π u}`. -/
theorem disjointCycleGraph_scc {n : Nat} (π : FPFInvolution n) (u : Fin n) :
    (disjointCycleGraph π).scc u = {u, π.perm u} := by
  ext v
  rw [DiGraph.mem_scc, disjointCycleGraph_stronglyConnected]
  simp

/-- Every strongly connected component of `disjointCycleGraph π` has cardinality `2`. -/
theorem disjointCycleGraph_scc_card {n : Nat} (π : FPFInvolution n) (u : Fin n) :
    ((disjointCycleGraph π).scc u).card = 2 := by
  rw [disjointCycleGraph_scc, Finset.card_pair (π.fpf u).symm]

/-- `disjointCycleGraph π` has component size bounded by `2`. -/
theorem disjointCycleGraph_compSizeBound {n : Nat} (π : FPFInvolution n) :
    (disjointCycleGraph π).HasCompSizeBound 2 :=
  fun u => le_of_eq (disjointCycleGraph_scc_card π u)

/-- **Half-Open Cut `C_k^{ho}(π)`:**
The set of left endpoints `a : Fin n` whose 2-cycle `(a, π(a))` crosses cut `k` in the half-open
sense `a < k ≤ π(a)`. -/
def halfOpenCut {n : Nat} (π : FPFInvolution n) (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n => a.val < k ∧ k ≤ (π.perm a).val

/-- Membership characterization for `halfOpenCut π k`. -/
theorem mem_halfOpenCut {n : Nat} (π : FPFInvolution n) (k : Nat) (a : Fin n) :
    a ∈ halfOpenCut π k ↔ a.val < k ∧ k ≤ (π.perm a).val := by
  simp [halfOpenCut]

/-- **Cut Parameter `cutParam π`:**
Maximum half-open cut size `max_{0 ≤ k ≤ n} |C_k^{ho}(π)|`. -/
def cutParam {n : Nat} (π : FPFInvolution n) : Nat :=
  (Finset.range (n + 1)).sup fun k => (halfOpenCut π k).card

/-- At every `k ≤ n`, `(halfOpenCut π k).card ≤ cutParam π`. -/
theorem card_halfOpenCut_le_cutParam {n : Nat} (π : FPFInvolution n) {k : Nat} (hk : k ≤ n) :
    (halfOpenCut π k).card ≤ cutParam π :=
  Finset.le_sup (f := fun k => (halfOpenCut π k).card)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- For `disjointCycleGraph π`, `pendingSet` at layer `k` is the image of `halfOpenCut π k` under
`π.perm`. -/
theorem pendingSet_disjointCycleGraph {n : Nat} (π : FPFInvolution n) (k : Nat) :
    pendingSet (disjointCycleGraph π) k = (halfOpenCut π k).image π.perm := by
  ext v
  rw [mem_pendingSet, Finset.mem_image]
  constructor
  · rintro ⟨hkv, u, huk, huv⟩
    have hor := (disjointCycleGraph_stronglyConnected π u v).mp huv
    rcases hor with rfl | rfl
    · omega
    · refine ⟨u, (mem_halfOpenCut π k u).mpr ⟨huk, hkv⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hak, hka⟩ := (mem_halfOpenCut π k a).mp ha
    exact ⟨hka, a, hak, (disjointCycleGraph_stronglyConnected π a (π.perm a)).mpr (Or.inr rfl)⟩

/-- Cardinality of `pendingSet (disjointCycleGraph π) k` equals `(halfOpenCut π k).card`. -/
theorem pendingSet_disjointCycleGraph_card {n : Nat} (π : FPFInvolution n) (k : Nat) :
    (pendingSet (disjointCycleGraph π) k).card = (halfOpenCut π k).card := by
  rw [pendingSet_disjointCycleGraph, Finset.card_image_of_injective _ π.perm.injective]

/-! ## Section 2: Repaired `Lemma 4.1`, Counterexample, and Sharpened `Lemma 4.2` -/

/-- Pure-`ℕ` sum-of-distinct-naturals inequality: every `Finset Nat` `S` satisfies
`S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x`. -/
theorem card_mul_pred_le_two_mul_sum (S : Finset Nat) :
    S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
      have ha_not : a ∉ s := fun hm => lt_irrefl a (hmax a hm)
      have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hmax x hx)
      have hcard_le : s.card ≤ a := by
        have := Finset.card_le_card hsub
        simpa using this
      rw [Finset.card_insert_of_notMem ha_not, Finset.sum_insert ha_not]
      cases hc : s.card with
      | zero => simp
      | succ r =>
          rw [hc] at ih hcard_le
          have h1 : (r + 1) * r ≤ 2 * ∑ x ∈ s, x := by simpa using ih
          have h2 : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
          have h3 : (r + 1 + 1) * (r + 1 + 1 - 1) = (r + 2) * (r + 1) := by simp
          rw [h3, h2]
          omega

/-- **Repaired Lemma 4.1 (`cutParam_le_near`):**
For every fixed-point-free involution `π` on `Fin n`, `cutParam π ≤ (disjointCycleGraph π).near`,
proved via the averaging inequality `∑_{a ∈ C_k} (π(a) - a) ≥ |C_k|^2`. -/
theorem er14_lemma41_cutParam_le_near {n : Nat} (π : FPFInvolution n) :
    cutParam π ≤ (disjointCycleGraph π).near := by
  unfold cutParam
  refine Finset.sup_le fun k _ => ?_
  set C := halfOpenCut π k
  set r := C.card
  let fL : Fin n → Nat := fun a => k - 1 - a.val
  let fR : Fin n → Nat := fun a => (π.perm a).val - k
  have hfL_inj : Set.InjOn fL C := by
    intro a ha b hb heq
    have ha1 := ((mem_halfOpenCut π k a).mp ha).1
    have hb1 := ((mem_halfOpenCut π k b).mp hb).1
    apply Fin.ext
    dsimp [fL] at heq
    omega
  have hfR_inj : Set.InjOn fR C := by
    intro a ha b hb heq
    have ha2 := ((mem_halfOpenCut π k a).mp ha).2
    have hb2 := ((mem_halfOpenCut π k b).mp hb).2
    apply π.perm.injective
    apply Fin.ext
    dsimp [fR] at heq
    omega
  have hsumL : r * (r - 1) ≤ 2 * ∑ a ∈ C, fL a := by
    have h := card_mul_pred_le_two_mul_sum (C.image fL)
    rw [Finset.card_image_of_injOn hfL_inj, Finset.sum_image hfL_inj] at h
    exact h
  have hsumR : r * (r - 1) ≤ 2 * ∑ a ∈ C, fR a := by
    have h := card_mul_pred_le_two_mul_sum (C.image fR)
    rw [Finset.card_image_of_injOn hfR_inj, Finset.sum_image hfR_inj] at h
    exact h
  have hdist_sum : ∑ a ∈ C, (fL a + fR a + 1) ≤ r * (disjointCycleGraph π).near := by
    calc
      ∑ a ∈ C, (fL a + fR a + 1)
        ≤ ∑ _a ∈ C, (disjointCycleGraph π).near := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha1, ha2⟩ := (mem_halfOpenCut π k a).mp ha
          have hsc : (disjointCycleGraph π).StronglyConnected a (π.perm a) :=
            (disjointCycleGraph_stronglyConnected π a (π.perm a)).mpr (Or.inr rfl)
          have hnear := (disjointCycleGraph π).natDist_le_near hsc
          have hle : a.val ≤ (π.perm a).val := by omega
          simp only [natDist, hle, ↓reduceIte] at hnear
          dsimp [fL, fR]
          omega
      _ = r * (disjointCycleGraph π).near := by simp [r]
  have hsplit : ∑ a ∈ C, (fL a + fR a + 1) = (∑ a ∈ C, fL a) + (∑ a ∈ C, fR a) + r := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, r]
  have hsq : r * r ≤ r * (disjointCycleGraph π).near := by
    cases hr : r with
    | zero => simp
    | succ r' =>
        rw [hr] at hsumL hsumR hdist_sum hsplit
        have h1 : (r' + 1) * r' ≤ 2 * ∑ a ∈ C, fL a := by simpa using hsumL
        have h2 : (r' + 1) * r' ≤ 2 * ∑ a ∈ C, fR a := by simpa using hsumR
        nlinarith
  cases hr : r with
  | zero => exact Nat.zero_le _
  | succ r' =>
      rw [hr] at hsq
      exact Nat.le_of_mul_le_mul_left hsq (Nat.succ_pos r')

/-- Concrete witness `π = (0, 2)(1, 3)` on `Fin 4` refuting the original paper proof of Lemma 4.1
(the minimum left endpoint `0` and maximum right endpoint `3` crossing `k = 2` do not share a
2-cycle). -/
def lemma41CounterexampleInv : FPFInvolution 4 where
  perm := Equiv.swap 0 2 * Equiv.swap 1 3
  invol := by decide
  fpf := by decide

/-- Concrete refutation of the original Lemma 4.1 proof claim: on `π = (0, 2)(1, 3)` at `k = 2`,
`0, 1 ∈ halfOpenCut π 2`, `0` is the least left endpoint and `3` is the greatest right endpoint,
yet `π(0) = 2 ≠ 3`. -/
theorem er14_lemma41_original_proof_refutation :
    (0 : Fin 4) ∈ halfOpenCut lemma41CounterexampleInv 2 ∧
    (1 : Fin 4) ∈ halfOpenCut lemma41CounterexampleInv 2 ∧
    (halfOpenCut lemma41CounterexampleInv 2).card = 2 ∧
    lemma41CounterexampleInv.perm 0 ≠ 3 := by
  decide

/-- **Sharpened Lemma 4.2 (`er14_lemma42_disjointCycle_abp_upper`):**
Over every commutative ring `F` and every fixed-point-free involution `π` on `Fin n`,
`sccPendingABP F (disjointCycleGraph π) false` (resp. `true`) computes `graphCayleyPerm` (resp.
`graphCayleyDet`) with **exact** layer-`k` width `2 ^ (halfOpenCut π k.val).card` and total size
`∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card ≤ (n + 1) * 2 ^ cutParam π`. -/
theorem er14_lemma42_disjointCycle_abp_upper (F : Type*) [CommRing F] {n : Nat}
    (π : FPFInvolution n) :
    (∃ Bp : NCABP F (n * n) n,
      Bp.evalPoly = graphCayleyPerm F (disjointCycleGraph π) ∧
      (∀ k : Fin (n + 1), Bp.width k = 2 ^ (halfOpenCut π k.val).card) ∧
      Bp.totalSize = ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card ∧
      Bp.totalSize ≤ (n + 1) * 2 ^ cutParam π) ∧
    (∃ Bd : NCABP F (n * n) n,
      Bd.evalPoly = graphCayleyDet F (disjointCycleGraph π) ∧
      (∀ k : Fin (n + 1), Bd.width k = 2 ^ (halfOpenCut π k.val).card) ∧
      Bd.totalSize = ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card ∧
      Bd.totalSize ≤ (n + 1) * 2 ^ cutParam π) := by
  have hw : ∀ (isDet : Bool) (k : Fin (n + 1)),
      (sccPendingABP F (disjointCycleGraph π) isDet).width k = 2 ^ (halfOpenCut π k.val).card := by
    intro isDet k
    rw [sccPendingABP_width]
    have hprod : ∏ v ∈ pendingSet (disjointCycleGraph π) k.val,
        ((disjointCycleGraph π).scc v).card =
        ∏ _v ∈ pendingSet (disjointCycleGraph π) k.val, 2 :=
      Finset.prod_congr rfl fun v _ => disjointCycleGraph_scc_card π v
    rw [hprod, Finset.prod_const, pendingSet_disjointCycleGraph_card]
  have hbound : (∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card) ≤ (n + 1) * 2 ^ cutParam π := by
    calc
      ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card
        ≤ ∑ _k : Fin (n + 1), 2 ^ cutParam π :=
          Finset.sum_le_sum fun k _ =>
            Nat.pow_le_pow_right (by omega)
              (card_halfOpenCut_le_cutParam π (Nat.le_of_lt_succ k.isLt))
      _ = (n + 1) * 2 ^ cutParam π := by simp
  refine ⟨⟨sccPendingABP F (disjointCycleGraph π) false,
      sccPendingABP_evalPoly_perm F _, hw false, ?_, ?_⟩,
    ⟨sccPendingABP F (disjointCycleGraph π) true,
      sccPendingABP_evalPoly_det F _, hw true, ?_, ?_⟩⟩
  · unfold NCABP.totalSize; exact Finset.sum_congr rfl fun k _ => hw false k
  · calc (sccPendingABP F (disjointCycleGraph π) false).totalSize
        = ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card :=
            Finset.sum_congr rfl fun k _ => hw false k
      _ ≤ (n + 1) * 2 ^ cutParam π := hbound
  · unfold NCABP.totalSize; exact Finset.sum_congr rfl fun k _ => hw true k
  · calc (sccPendingABP F (disjointCycleGraph π) true).totalSize
        = ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card :=
            Finset.sum_congr rfl fun k _ => hw true k
      _ ≤ (n + 1) * 2 ^ cutParam π := hbound

/-! ## Section 3: Repaired `Lemma 4.3`, `Theorem 4.2`, Exact ABP Size, & `Corollary 4.1` -/

/-- The cycle-cover involution on `Fin n` that activates the 2-cycle `(a, π(a))` iff `a ∈ C_k^{ho}`
and `bits ⟨a, _⟩ = true`, and takes the self-loop on all other vertices. -/
def cutSwapPerm {n : Nat} (π : FPFInvolution n) (k : Nat)
    (bits : { a : Fin n // a ∈ halfOpenCut π k } → Bool) : Equiv.Perm (Fin n) where
  toFun v :=
    if h1 : v ∈ halfOpenCut π k then
      if bits ⟨v, h1⟩ then π.perm v else v
    else if h2 : π.perm v ∈ halfOpenCut π k then
      if bits ⟨π.perm v, h2⟩ then π.perm v else v
    else v
  invFun v :=
    if h1 : v ∈ halfOpenCut π k then
      if bits ⟨v, h1⟩ then π.perm v else v
    else if h2 : π.perm v ∈ halfOpenCut π k then
      if bits ⟨π.perm v, h2⟩ then π.perm v else v
    else v
  left_inv v := by
    by_cases h1 : v ∈ halfOpenCut π k
    · have hnot : π.perm v ∉ halfOpenCut π k := by
        rw [mem_halfOpenCut] at h1 ⊢
        omega
      simp only [h1, ↓reduceDIte]
      by_cases hb : bits ⟨v, h1⟩ = true
      · simp only [hb, ↓reduceIte, hnot, ↓reduceDIte, π.invol v, h1]
      · have hbf : bits ⟨v, h1⟩ = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]
    · by_cases h2 : π.perm v ∈ halfOpenCut π k
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hb : bits ⟨π.perm v, h2⟩ = true
        · simp only [hb, ↓reduceIte, h2, ↓reduceDIte, π.invol v]
        · have hbf : bits ⟨π.perm v, h2⟩ = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte]
      · simp [h1, h2]
  right_inv v := by
    by_cases h1 : v ∈ halfOpenCut π k
    · have hnot : π.perm v ∉ halfOpenCut π k := by
        rw [mem_halfOpenCut] at h1 ⊢
        omega
      simp only [h1, ↓reduceDIte]
      by_cases hb : bits ⟨v, h1⟩ = true
      · simp only [hb, ↓reduceIte, hnot, ↓reduceDIte, π.invol v, h1]
      · have hbf : bits ⟨v, h1⟩ = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]
    · by_cases h2 : π.perm v ∈ halfOpenCut π k
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hb : bits ⟨π.perm v, h2⟩ = true
        · simp only [hb, ↓reduceIte, h2, ↓reduceDIte, π.invol v]
        · have hbf : bits ⟨π.perm v, h2⟩ = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte]
      · simp [h1, h2]

/-- `cutSwapPerm π k bits` is a valid cycle cover of `disjointCycleGraph π`. -/
theorem cutSwapPerm_isCycleCover {n : Nat} (π : FPFInvolution n) (k : Nat)
    (bits : { a : Fin n // a ∈ halfOpenCut π k } → Bool) :
    (disjointCycleGraph π).IsCycleCover (cutSwapPerm π k bits) := by
  intro v
  simp only [disjointCycleGraph, cutSwapPerm, Equiv.coe_fn_mk, decide_eq_true_eq]
  split_ifs <;> simp

/-- Prefix row word of length `k` for `bits : halfOpenCut π k → Bool` inside `nisanMat f n k`. -/
def cutRowWord {n k : Nat} (π : FPFInvolution n) (hk : k ≤ n)
    (bits : { a : Fin n // a ∈ halfOpenCut π k } → Bool) : Fin k → Fin (n * n) :=
  fun i => permWord n (cutSwapPerm π k bits) ⟨i.val, by omega⟩

/-- Suffix column word of length `n - k` for `bits : halfOpenCut π k → Bool` inside `nisanMat f n k`. -/
def cutColWord {n k : Nat} (π : FPFInvolution n) (hk : k ≤ n)
    (bits : { a : Fin n // a ∈ halfOpenCut π k } → Bool) : Fin (n - k) → Fin (n * n) :=
  fun j => permWord n (cutSwapPerm π k bits) ⟨k + j.val, by omega⟩

/-- Concatenating `cutRowWord` and `cutColWord` for the same `bits` reconstructs
`List.ofFn (permWord n (cutSwapPerm π k bits))`. -/
theorem cutRowWord_append_cutColWord_self {n k : Nat} (π : FPFInvolution n) (hk : k ≤ n)
    (bits : { a : Fin n // a ∈ halfOpenCut π k } → Bool) :
    List.ofFn (cutRowWord π hk bits) ++ List.ofFn (cutColWord π hk bits) =
      List.ofFn (permWord n (cutSwapPerm π k bits)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, cutRowWord, cutColWord]
    split_ifs with hi
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega

/-- When `bits₁ ≠ bits₂`, concatenating `cutRowWord bits₁` and `cutColWord bits₂` is never equal
to `List.ofFn (permWord n σ)` for any permutation `σ ∈ S_n` (the crossing 2-cycle where
`bits₁ a ≠ bits₂ a` forces a column collision between row `a < k` and row `π(a) ≥ k`). -/
theorem cutRowWord_append_cutColWord_ne {n k : Nat} (π : FPFInvolution n) (hk : k ≤ n)
    {bits₁ bits₂ : { a : Fin n // a ∈ halfOpenCut π k } → Bool} (hne : bits₁ ≠ bits₂)
    (σ : Equiv.Perm (Fin n)) :
    List.ofFn (permWord n σ) ≠
      List.ofFn (cutRowWord π hk bits₁) ++ List.ofFn (cutColWord π hk bits₂) := by
  intro heq
  have hex : ∃ a : { a : Fin n // a ∈ halfOpenCut π k }, bits₁ a ≠ bits₂ a := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨⟨a, ha⟩, hbit_ne⟩ := hex
  obtain ⟨hak, hka⟩ := (mem_halfOpenCut π k a).mp ha
  have hnot_pa : π.perm a ∉ halfOpenCut π k := by
    rw [mem_halfOpenCut]; omega
  -- Extract column at row `a < k` (from `bits₁`).
  have hleft := congrArg (fun l => l[a.val]?) heq
  have hlt1 : a.val < n := a.isLt
  have hlt2 : a.val < k + (n - k) := by omega
  simp only [List.getElem?_eq_getElem, List.length_ofFn, List.length_append, hlt1, hlt2,
    List.getElem_ofFn, List.getElem_append, hak, ↓reduceDIte, Option.some.injEq,
    cutRowWord, permWord] at hleft
  have hsig_a : σ a = cutSwapPerm π k bits₁ a := (matVarIdx_injective n hleft).2
  -- Extract column at row `π(a) ≥ k` (from `bits₂`).
  have hright := congrArg (fun l => l[(π.perm a).val]?) heq
  have hlt3 : (π.perm a).val < n := (π.perm a).isLt
  have hlt4 : (π.perm a).val < k + (n - k) := by omega
  have hnotlt : ¬ (π.perm a).val < k := by omega
  simp only [List.getElem?_eq_getElem, List.length_ofFn, List.length_append, hlt3, hlt4,
    List.getElem_ofFn, List.getElem_append, hnotlt, ↓reduceDIte, Option.some.injEq,
    cutColWord, permWord] at hright
  have hidx_eq : (⟨k + ((π.perm a).val - k), by omega⟩ : Fin n) = π.perm a := by
    apply Fin.ext; dsimp; omega
  rw [hidx_eq] at hright
  have hsig_pa : σ (π.perm a) = cutSwapPerm π k bits₂ (π.perm a) := (matVarIdx_injective n hright).2
  have hval1 : cutSwapPerm π k bits₁ a = if bits₁ ⟨a, ha⟩ then π.perm a else a := by
    simp [cutSwapPerm, ha]
  have hval2 : cutSwapPerm π k bits₂ (π.perm a) = if bits₂ ⟨a, ha⟩ then a else π.perm a := by
    simp [cutSwapPerm, hnot_pa, π.invol a, ha]
  rw [hval1] at hsig_a
  rw [hval2] at hsig_pa
  cases hb1 : bits₁ ⟨a, ha⟩ <;> cases hb2 : bits₂ ⟨a, ha⟩
  · exact hbit_ne (hb1.trans hb2.symm)
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hsig_a hsig_pa
    exact (π.fpf a).symm (σ.injective (hsig_a.trans hsig_pa.symm))
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hsig_a hsig_pa
    exact (π.fpf a).symm (σ.injective (hsig_a.trans hsig_pa.symm))
  · exact hbit_ne (hb1.trans hb2.symm)

/-- **Repaired Lemma 4.3 (`er14_lemma43_submatrix_diagonal`):**
For every `k ≤ n`, restricting `nisanMat (graphWeightPerm F G_π ε) n k` to the `2 ^ |C_k^{ho}|`
prefix/suffix words `(cutRowWord, cutColWord)` yields the diagonal matrix
`Matrix.diagonal (fun bits => invWeight ε (cutSwapPerm π k bits))`. -/
theorem er14_lemma43_submatrix_diagonal (F : Type*) [CommSemiring F] {n k : Nat}
    (π : FPFInvolution n) (hk : k ≤ n) (ε : F) :
    (nisanMat (graphWeightPerm F (disjointCycleGraph π) ε) n k).submatrix
        (cutRowWord π hk) (cutColWord π hk) =
      Matrix.diagonal (fun bits => invWeight ε (cutSwapPerm π k bits)) := by
  ext bits₁ bits₂
  simp only [Matrix.submatrix_apply, nisanMat, Matrix.diagonal_apply]
  by_cases h : bits₁ = bits₂
  · subst h
    simp only [↓reduceIte]
    rw [cutRowWord_append_cutColWord_self π hk bits₁, ncCoeff_graphWeightPerm_permWord,
      ite_eq_left_iff.mpr fun hn => absurd (cutSwapPerm_isCycleCover π k bits₁) hn]
  · simp only [h, ↓reduceIte]
    exact ncCoeff_graphWeightPerm_eq_zero _ ε (cutRowWord_append_cutColWord_ne π hk h)

/-- For `C-perm(G_π)`, the `2 ^ |C_k^{ho}| × 2 ^ |C_k^{ho}|` submatrix of `nisanMat f n k` is
literally the identity matrix `1` (`I_2^{⊗ |C_k^{ho}|}`). -/
theorem er14_lemma43_perm_submatrix_eq_one (F : Type*) [CommSemiring F] {n k : Nat}
    (π : FPFInvolution n) (hk : k ≤ n) :
    (nisanMat (graphCayleyPerm F (disjointCycleGraph π)) n k).submatrix
        (cutRowWord π hk) (cutColWord π hk) = 1 := by
  rw [← graphWeightPerm_one F (disjointCycleGraph π), er14_lemma43_submatrix_diagonal]
  ext b₁ b₂
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Rank lower bound `2 ^ |C_k^{ho}| ≤ (nisanMat f n k).rank` over every field `F` whenever
`ε * ε = 1` (covering both `C-perm(G_π)` and `C-det(G_π)`). -/
theorem disjointCycle_nisanMat_rank_ge (F : Type*) [Field F] {n k : Nat}
    (π : FPFInvolution n) (hk : k ≤ n) {ε : F} (hε : ε * ε = 1) :
    2 ^ (halfOpenCut π k).card ≤
      (nisanMat (graphWeightPerm F (disjointCycleGraph π) ε) n k).rank := by
  let D := (nisanMat (graphWeightPerm F (disjointCycleGraph π) ε) n k).submatrix
    (cutRowWord π hk) (cutColWord π hk)
  have hDsq : D * D = 1 := by
    have hdiag := er14_lemma43_submatrix_diagonal F π hk ε
    change D = _ at hdiag
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext b₁ b₂
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact invWeight_mul_self hε (cutSwapPerm π k b₁)
    · rfl
  have hcard : Fintype.card ({ a : Fin n // a ∈ halfOpenCut π k } → Bool) =
      2 ^ (halfOpenCut π k).card := by
    simp
  calc
    2 ^ (halfOpenCut π k).card
      = Fintype.card ({ a : Fin n // a ∈ halfOpenCut π k } → Bool) := hcard.symm
    _ = (1 : Matrix ({ a : Fin n // a ∈ halfOpenCut π k } → Bool)
          ({ a : Fin n // a ∈ halfOpenCut π k } → Bool) F).rank := Matrix.rank_one.symm
    _ = (D * D).rank := by rw [hDsq]
    _ ≤ D.rank := Matrix.rank_mul_le_left D D
    _ ≤ (nisanMat (graphWeightPerm F (disjointCycleGraph π) ε) n k).rank :=
        Matrix.rank_submatrix_le _ _ _

/-- **Exact Layer-`k` Nisan Rank for `C-perm(G_π)`:**
Over every field `F` and every `k ≤ n`,
`(nisanMat (graphCayleyPerm F (disjointCycleGraph π)) n k).rank = 2 ^ (halfOpenCut π k).card`. -/
theorem disjointCycle_exact_rank_perm (F : Type*) [Field F] {n k : Nat}
    (π : FPFInvolution n) (hk : k ≤ n) :
    (nisanMat (graphCayleyPerm F (disjointCycleGraph π)) n k).rank =
      2 ^ (halfOpenCut π k).card := by
  apply le_antisymm
  · obtain ⟨⟨Bp, hBeval, hBwidth, _, _⟩, _⟩ := er14_lemma42_disjointCycle_abp_upper F π
    have h := nisan91_abp_width_ge_rank Bp hBeval ⟨k, Nat.lt_succ_of_le hk⟩
    rwa [hBwidth ⟨k, Nat.lt_succ_of_le hk⟩] at h
  · rw [← graphWeightPerm_one F (disjointCycleGraph π)]
    exact disjointCycle_nisanMat_rank_ge F π hk (one_mul 1)

/-- **Exact Layer-`k` Nisan Rank for `C-det(G_π)`:**
Over every field `F` and every `k ≤ n`,
`(nisanMat (graphCayleyDet F (disjointCycleGraph π)) n k).rank = 2 ^ (halfOpenCut π k).card`. -/
theorem disjointCycle_exact_rank_det (F : Type*) [Field F] {n k : Nat}
    (π : FPFInvolution n) (hk : k ≤ n) :
    (nisanMat (graphCayleyDet F (disjointCycleGraph π)) n k).rank =
      2 ^ (halfOpenCut π k).card := by
  apply le_antisymm
  · obtain ⟨_, ⟨Bd, hBeval, hBwidth, _, _⟩⟩ := er14_lemma42_disjointCycle_abp_upper F π
    have h := nisan91_abp_width_ge_rank Bd hBeval ⟨k, Nat.lt_succ_of_le hk⟩
    rwa [hBwidth ⟨k, Nat.lt_succ_of_le hk⟩] at h
  · rw [← graphWeightPerm_neg_one F (disjointCycleGraph π)]
    exact disjointCycle_nisanMat_rank_ge F π hk (by ring)

/-- **Exact Minimum `NCABP` Size Characterization for `C-perm(G_π)` and `C-det(G_π)`:**
Over every field `F` and every fixed-point-free involution `π` on `Fin n`,
`minNCABPSize F n (C-perm(G_π)) = minNCABPSize F n (C-det(G_π)) = ∑_{k=0}^n 2 ^ |halfOpenCut π k|`. -/
theorem disjointCycle_minNCABPSize_exact (F : Type*) [Field F] {n : Nat}
    (π : FPFInvolution n) :
    minNCABPSize F n (graphCayleyPerm F (disjointCycleGraph π)) =
      ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card ∧
    minNCABPSize F n (graphCayleyDet F (disjointCycleGraph π)) =
      ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card := by
  constructor
  · rw [minNCABPSize_eq_sum_ranks F (graphCayleyPerm_isHomog F _)]
    exact Finset.sum_congr rfl fun k _ =>
      disjointCycle_exact_rank_perm F π (Nat.le_of_lt_succ k.isLt)
  · rw [minNCABPSize_eq_sum_ranks F (graphCayleyDet_isHomog F _)]
    exact Finset.sum_congr rfl fun k _ =>
      disjointCycle_exact_rank_det F π (Nat.le_of_lt_succ k.isLt)

/-- **Repaired Theorem 4.2 & Corollary 4.1 (Part 1):**
Over every field `F`, both `C-perm(G_π)` and `C-det(G_π)` satisfy the tight sandwich
`2 ^ cutParam π ≤ minNCABPSize F n f ≤ (n + 1) * 2 ^ cutParam π`. -/
theorem er14_thm42_cut_abp_tight (F : Type*) [Field F] {n : Nat} (π : FPFInvolution n) :
    (2 ^ cutParam π ≤ minNCABPSize F n (graphCayleyPerm F (disjointCycleGraph π)) ∧
      minNCABPSize F n (graphCayleyPerm F (disjointCycleGraph π)) ≤ (n + 1) * 2 ^ cutParam π) ∧
    (2 ^ cutParam π ≤ minNCABPSize F n (graphCayleyDet F (disjointCycleGraph π)) ∧
      minNCABPSize F n (graphCayleyDet F (disjointCycleGraph π)) ≤ (n + 1) * 2 ^ cutParam π) := by
  have ⟨hPerm, hDet⟩ := disjointCycle_minNCABPSize_exact F π
  have hlb : 2 ^ cutParam π ≤ ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card := by
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1)) hne
      (fun k => (halfOpenCut π k).card)
    have hk0_lt : k0 < n + 1 := Finset.mem_range.mp hk0_mem
    have hcut_eq : cutParam π = (halfOpenCut π k0).card := hk0_eq
    rw [hcut_eq]
    exact Finset.single_le_sum (f := fun k : Fin (n + 1) => 2 ^ (halfOpenCut π k.val).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨k0, hk0_lt⟩)
  have hub : (∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card) ≤ (n + 1) * 2 ^ cutParam π := by
    calc
      ∑ k : Fin (n + 1), 2 ^ (halfOpenCut π k.val).card
        ≤ ∑ _k : Fin (n + 1), 2 ^ cutParam π :=
          Finset.sum_le_sum fun k _ =>
            Nat.pow_le_pow_right (by omega)
              (card_halfOpenCut_le_cutParam π (Nat.le_of_lt_succ k.isLt))
      _ = (n + 1) * 2 ^ cutParam π := by simp
  rw [hPerm, hDet]
  exact ⟨⟨hlb, hub⟩, ⟨hlb, hub⟩⟩

/-- Concrete witness `π = (0, 1)(2, 4)(3, 5)` on `Fin 6` refuting the printed `M_{|C_k|}` index
claim in Lemma 4.3 / Theorem 4.2. -/
def lemma43IndexCounterexampleInv : FPFInvolution 6 where
  perm := Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5
  invol := by decide
  fpf := by decide

/-- **Concrete Refutation of Printed `M_{|C_k|}` Index Claim:**
On `n = 6`, `π = (0, 1)(2, 4)(3, 5)`, at `k = 4`: `|C_4^{ho}(π)| = 2`, the repaired matrix
`nisanMat (C-perm(G_π)) 6 4` has exact rank `4 = 2^2`, whereas the printed index matrix
`nisanMat (C-perm(G_π)) 6 2` has exact rank `1 < 4` over every field `F`. -/
theorem er14_lemma43_broken_index_refutation (F : Type*) [Field F] :
    (halfOpenCut lemma43IndexCounterexampleInv 4).card = 2 ∧
    (nisanMat (graphCayleyPerm F (disjointCycleGraph lemma43IndexCounterexampleInv)) 6 4).rank = 4 ∧
    (nisanMat (graphCayleyPerm F (disjointCycleGraph lemma43IndexCounterexampleInv)) 6 2).rank = 1 := by
  have hc4 : (halfOpenCut lemma43IndexCounterexampleInv 4).card = 2 := by decide
  have hc2 : (halfOpenCut lemma43IndexCounterexampleInv 2).card = 0 := by decide
  refine ⟨hc4, ?_, ?_⟩
  · rw [disjointCycle_exact_rank_perm F lemma43IndexCounterexampleInv (by omega), hc4]
    norm_num
  · rw [disjointCycle_exact_rank_perm F lemma43IndexCounterexampleInv (by omega), hc2]
    norm_num

/-- The half-shift involution `i ↦ i + m (mod 2m)` on `Fin (2 * m)` witnessing `cut = m = n / 2`
in Corollary 4.1. -/
def halfShiftInvolution (m : Nat) : FPFInvolution (2 * m) where
  perm :=
    { toFun := fun i => if h : i.val < m then ⟨i.val + m, by omega⟩ else ⟨i.val - m, by omega⟩
      invFun := fun i => if h : i.val < m then ⟨i.val + m, by omega⟩ else ⟨i.val - m, by omega⟩
      left_inv := fun i => by
        apply Fin.ext
        by_cases h : i.val < m
        · have h2 : ¬ i.val + m < m := by omega
          simp [h, h2]
        · have h2 : i.val - m < m := by omega
          simp only [h, ↓reduceDIte, h2]
          omega
      right_inv := fun i => by
        apply Fin.ext
        by_cases h : i.val < m
        · have h2 : ¬ i.val + m < m := by omega
          simp [h, h2]
        · have h2 : i.val - m < m := by omega
          simp only [h, ↓reduceDIte, h2]
          omega }
  invol := fun i => by
    apply Fin.ext
    dsimp only [Equiv.coe_fn_mk]
    by_cases h : i.val < m
    · have h2 : ¬ i.val + m < m := by omega
      simp [h, h2]
    · have h2 : i.val - m < m := by omega
      simp only [h, ↓reduceDIte, h2]
      omega
  fpf := fun i => by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases h : i.val < m
    · simp [h] at hv; omega
    · simp [h] at hv; omega

/-- At `k = m`, `(halfOpenCut (halfShiftInvolution m) m).card = m`. -/
theorem halfShiftInvolution_cut_mid (m : Nat) :
    (halfOpenCut (halfShiftInvolution m) m).card = m := by
  have heq : halfOpenCut (halfShiftInvolution m) m =
      (Finset.univ : Finset (Fin m)).image (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (2 * m))) := by
    ext a
    simp only [mem_halfOpenCut, Finset.mem_image, Finset.mem_univ, true_and, halfShiftInvolution,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨ham, _⟩
      exact ⟨⟨a.val, ham⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      simp [i.isLt]
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val hij)

/-- `cutParam (halfShiftInvolution m) = m`. -/
theorem halfShiftInvolution_cutParam (m : Nat) :
    cutParam (halfShiftInvolution m) = m := by
  apply le_antisymm
  · unfold cutParam
    refine Finset.sup_le fun k _ => ?_
    calc
      (halfOpenCut (halfShiftInvolution m) k).card
        ≤ (Finset.univ.filter fun a : Fin (2 * m) => a.val < m).card := by
          refine Finset.card_le_card fun a ha => ?_
          obtain ⟨hak, hka⟩ := (mem_halfOpenCut _ k a).mp ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hnot
          have hval : ((halfShiftInvolution m).perm a).val = a.val - m := by
            simp [halfShiftInvolution, hnot]
          omega
      _ = m := by
          have heq : (Finset.univ.filter fun a : Fin (2 * m) => a.val < m) =
              (Finset.univ : Finset (Fin m)).image
                (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (2 * m))) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨a.val, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
          rw [heq, Finset.card_image_of_injective]
          · simp
          · intro i j hij; exact Fin.ext (by simpa using congrArg Fin.val hij)
  · calc
      m = (halfOpenCut (halfShiftInvolution m) m).card := (halfShiftInvolution_cut_mid m).symm
      _ ≤ cutParam (halfShiftInvolution m) :=
          card_halfOpenCut_le_cutParam (halfShiftInvolution m) (by omega)

/-- **Corollary 4.1 (`er14_cor41_exp_lower_bound`):**
For every field `F` and every `m : Nat`, the disjoint 2-cycle graph `G_π` of `halfShiftInvolution m`
on `n = 2 * m` vertices satisfies `cutParam π = m`,
`2 ^ m ≤ minNCABPSize F (2 * m) (C-perm(G_π))`, `2 ^ m ≤ minNCABPSize F (2 * m) (C-det(G_π))`,
and `2 ^ m ≤ (2 * m + 1) * φ.size` for every `NCFormula` computing `C-perm(G_π)` or `C-det(G_π)`. -/
theorem er14_cor41_exp_lower_bound (F : Type*) [Field F] (m : Nat) :
    cutParam (halfShiftInvolution m) = m ∧
    2 ^ m ≤ minNCABPSize F (2 * m) (graphCayleyPerm F (disjointCycleGraph (halfShiftInvolution m))) ∧
    2 ^ m ≤ minNCABPSize F (2 * m) (graphCayleyDet F (disjointCycleGraph (halfShiftInvolution m))) ∧
    (∀ φ : NCFormula F (2 * m * (2 * m)),
      φ.eval = graphCayleyPerm F (disjointCycleGraph (halfShiftInvolution m)) →
        2 ^ m ≤ (2 * m + 1) * φ.size) ∧
    (∀ φ : NCFormula F (2 * m * (2 * m)),
      φ.eval = graphCayleyDet F (disjointCycleGraph (halfShiftInvolution m)) →
        2 ^ m ≤ (2 * m + 1) * φ.size) := by
  have hcut := halfShiftInvolution_cutParam m
  have ⟨⟨hP_lb, _⟩, ⟨hD_lb, _⟩⟩ := er14_thm42_cut_abp_tight F (halfShiftInvolution m)
  rw [hcut] at hP_lb hD_lb
  refine ⟨hcut, hP_lb, hD_lb, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · have h := nisan91_formula_size_ge_sum_ranks φ hφ (graphCayleyPerm_isHomog F _)
    rw [← minNCABPSize_eq_sum_ranks F (graphCayleyPerm_isHomog F _)] at h
    exact hP_lb.trans h
  · have h := nisan91_formula_size_ge_sum_ranks φ hφ (graphCayleyDet_isHomog F _)
    rw [← minNCABPSize_eq_sum_ranks F (graphCayleyDet_isHomog F _)] at h
    exact hD_lb.trans h

/-- Left endpoints `{ a : Fin n | a < π(a) }` of a fixed-point-free involution `π`. -/
def leftEndpoints {n : Nat} (π : FPFInvolution n) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n => a.val < (π.perm a).val

/-- Membership in `leftEndpoints π`. -/
theorem mem_leftEndpoints {n : Nat} (π : FPFInvolution n) (a : Fin n) :
    a ∈ leftEndpoints π ↔ a.val < (π.perm a).val := by
  simp [leftEndpoints]

/-- `leftEndpoints π` and its image under `π.perm` partition `Finset.univ`, so when `n = 2 * m`,
`(leftEndpoints π).card = m`. -/
theorem card_leftEndpoints {m : Nat} (π : FPFInvolution (2 * m)) :
    (leftEndpoints π).card = m := by
  have hdisj : Disjoint (leftEndpoints π) ((leftEndpoints π).image π.perm) := by
    rw [Finset.disjoint_left]
    intro a ha himg
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp himg
    rw [mem_leftEndpoints] at ha hb
    have hb_eq : π.perm a = b := by rw [← hba, π.invol b]
    rw [hb_eq] at ha
    rw [hba] at hb
    omega
  have hunion : leftEndpoints π ∪ (leftEndpoints π).image π.perm = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_leftEndpoints, Finset.mem_image, Finset.mem_univ, iff_true]
    have hne : x.val ≠ (π.perm x).val := fun h => π.fpf x (Fin.ext h).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; exact hlt
    · right; refine ⟨π.perm x, ?_, π.invol x⟩
      rw [π.invol x]; exact hgt
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ π.perm.injective,
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Product of `CommFormula`s over a list of factors. -/
def prodCommFormula {F : Type*} [One F] {n : Nat} : List (CommFormula F n) → CommFormula F n
  | [] => .const 1
  | φ :: rest => .mul φ (prodCommFormula rest)

/-- Evaluation of `prodCommFormula`. -/
theorem prodCommFormula_eval {F : Type*} [CommSemiring F] {n : Nat} :
    ∀ L : List (CommFormula F n), (prodCommFormula L).eval = (L.map CommFormula.eval).prod
  | [] => by simp [prodCommFormula, CommFormula.eval]
  | φ :: rest => by
      simp [prodCommFormula, CommFormula.eval, prodCommFormula_eval rest]

/-- Size of `prodCommFormula` when each factor has size `7`. -/
theorem prodCommFormula_size_of_seven {F : Type*} [One F] {n : Nat} :
    ∀ L : List (CommFormula F n), (∀ φ ∈ L, φ.size = 7) →
      (prodCommFormula L).size = 8 * L.length + 1
  | [], _ => by simp [prodCommFormula, CommFormula.size]
  | φ :: rest, h => by
      have hφ := h φ List.mem_cons_self
      have hrest := prodCommFormula_size_of_seven rest fun ψ hψ =>
        h ψ (List.mem_cons_of_mem φ hψ)
      simp only [prodCommFormula, CommFormula.size, List.length_cons, hφ, hrest]
      ring

/-- Commutative depth-3 factor `x_{a,a} x_{b,b} + x_{a,b} x_{b,a}` of size `7` for 2-cycle `(a, b)`. -/
def twoCycleCommFactor (F : Type*) {n : Nat} (a b : Fin n) : CommFormula F (n * n) :=
  .add (.mul (.var (matVarIdx n a a)) (.var (matVarIdx n b b)))
       (.mul (.var (matVarIdx n a b)) (.var (matVarIdx n b a)))

/-- Explicit `O(n)` commutative formula for `ncToMvPoly (graphCayleyPerm F (disjointCycleGraph π))`. -/
def disjointCycleCommFormula (F : Type*) [One F] {n : Nat} (π : FPFInvolution n) :
    CommFormula F (n * n) :=
  prodCommFormula ((leftEndpoints π).sort (· ≤ ·) |>.map fun a => twoCycleCommFactor F a (π.perm a))

/-- **Commutative Easy vs. Non-Commutative Hard Separation for `G_π` (Section 1.0.3):**
For every fixed-point-free involution `π` on `Fin (2 * m)`, the commutative image
`ncToMvPoly (graphCayleyPerm F (disjointCycleGraph π))` equals
`∏ a ∈ leftEndpoints π, (X_{a,a} X_{π a, π a} + X_{a, π a} X_{π a, a})` and is computed by
`disjointCycleCommFormula F π` of exact linear size `8 * m + 1`. -/
theorem disjointCycle_commFormula_linear (F : Type*) [CommSemiring F] {m : Nat}
    (π : FPFInvolution (2 * m)) :
    (disjointCycleCommFormula F π).eval =
      ncToMvPoly (graphCayleyPerm F (disjointCycleGraph π)) ∧
    (disjointCycleCommFormula F π).size = 8 * m + 1 := by
  let L := (leftEndpoints π).sort (· ≤ ·)
  have hL_nodup : L.Nodup := (leftEndpoints π).sort_nodup (· ≤ ·)
  have hL_mem : ∀ a, a ∈ L ↔ a ∈ leftEndpoints π := fun a => (leftEndpoints π).mem_sort (· ≤ ·)
  have hL_len : L.length = m := by
    rw [Finset.length_sort, card_leftEndpoints]
  constructor
  · -- First show `(disjointCycleCommFormula F π).eval = ∏ a ∈ leftEndpoints π, factor a`.
    have heval_prod :
        (disjointCycleCommFormula F π).eval =
          ∏ a ∈ leftEndpoints π,
            ((MvPolynomial.X (matVarIdx (2 * m) a a) : MvPolynomial (Fin (2 * m * (2 * m))) F) *
              MvPolynomial.X (matVarIdx (2 * m) (π.perm a) (π.perm a)) +
            MvPolynomial.X (matVarIdx (2 * m) a (π.perm a)) *
              MvPolynomial.X (matVarIdx (2 * m) (π.perm a) a)) := by
      unfold disjointCycleCommFormula
      rw [prodCommFormula_eval, List.map_map]
      have hprod_to_finset :
          (L.map (CommFormula.eval ∘ fun a => twoCycleCommFactor F a (π.perm a))).prod =
            ∏ a ∈ L.toFinset, (twoCycleCommFactor F a (π.perm a)).eval :=
        (List.prod_toFinset _ hL_nodup).symm
      rw [hprod_to_finset]
      have htoF : L.toFinset = leftEndpoints π := by
        ext a; simp [hL_mem]
      rw [htoF]
      rfl
    rw [heval_prod]
    -- Expand `∏_{a ∈ leftEndpoints π} (term_false a + term_true a)` via `Fintype.prod_sum` over `Bool`.
    let pairTerm : Fin (2 * m) → Bool → MvPolynomial (Fin (2 * m * (2 * m))) F := fun a b =>
      if b then
        MvPolynomial.X (matVarIdx (2 * m) a (π.perm a)) *
          MvPolynomial.X (matVarIdx (2 * m) (π.perm a) a)
      else
        MvPolynomial.X (matVarIdx (2 * m) a a) *
          MvPolynomial.X (matVarIdx (2 * m) (π.perm a) (π.perm a))
    have hfact : ∀ a : Fin (2 * m),
        ((MvPolynomial.X (matVarIdx (2 * m) a a) : MvPolynomial (Fin (2 * m * (2 * m))) F) *
          MvPolynomial.X (matVarIdx (2 * m) (π.perm a) (π.perm a)) +
        MvPolynomial.X (matVarIdx (2 * m) a (π.perm a)) *
          MvPolynomial.X (matVarIdx (2 * m) (π.perm a) a)) =
        ∑ b : Bool, pairTerm a b := by
      intro a; simp [pairTerm, add_comm]
    simp_rw [hfact]
    rw [← Finset.prod_attach (leftEndpoints π)]
    change (∏ a : { a : Fin (2 * m) // a ∈ leftEndpoints π }, ∑ b : Bool, pairTerm a.1 b) = _
    rw [Fintype.prod_sum]
    -- Bijection between `bits : leftEndpoints π → Bool` and cycle covers of `disjointCycleGraph π`.
    let bitsToPerm : ({ a : Fin (2 * m) // a ∈ leftEndpoints π } → Bool) → Equiv.Perm (Fin (2 * m)) :=
      fun bits =>
        { toFun := fun v =>
            if h1 : v ∈ leftEndpoints π then
              if bits ⟨v, h1⟩ then π.perm v else v
            else if h2 : π.perm v ∈ leftEndpoints π then
              if bits ⟨π.perm v, h2⟩ then π.perm v else v
            else v
          invFun := fun v =>
            if h1 : v ∈ leftEndpoints π then
              if bits ⟨v, h1⟩ then π.perm v else v
            else if h2 : π.perm v ∈ leftEndpoints π then
              if bits ⟨π.perm v, h2⟩ then π.perm v else v
            else v
          left_inv := fun v => by
            by_cases h1 : v ∈ leftEndpoints π
            · have hnot : π.perm v ∉ leftEndpoints π := by
                rw [mem_leftEndpoints] at h1 ⊢; rw [π.invol v]; omega
              simp only [h1, ↓reduceDIte]
              by_cases hb : bits ⟨v, h1⟩ = true
              · simp only [hb, ↓reduceIte, hnot, ↓reduceDIte, π.invol v, h1]
              · have hbf : bits ⟨v, h1⟩ = false := Bool.eq_false_iff.mpr hb
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]
            · by_cases h2 : π.perm v ∈ leftEndpoints π
              · simp only [h1, h2, ↓reduceDIte]
                by_cases hb : bits ⟨π.perm v, h2⟩ = true
                · simp only [hb, ↓reduceIte, h2, ↓reduceDIte, π.invol v]
                · have hbf : bits ⟨π.perm v, h2⟩ = false := Bool.eq_false_iff.mpr hb
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte]
              · simp [h1, h2]
          right_inv := fun v => by
            by_cases h1 : v ∈ leftEndpoints π
            · have hnot : π.perm v ∉ leftEndpoints π := by
                rw [mem_leftEndpoints] at h1 ⊢; rw [π.invol v]; omega
              simp only [h1, ↓reduceDIte]
              by_cases hb : bits ⟨v, h1⟩ = true
              · simp only [hb, ↓reduceIte, hnot, ↓reduceDIte, π.invol v, h1]
              · have hbf : bits ⟨v, h1⟩ = false := Bool.eq_false_iff.mpr hb
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]
            · by_cases h2 : π.perm v ∈ leftEndpoints π
              · simp only [h1, h2, ↓reduceDIte]
                by_cases hb : bits ⟨π.perm v, h2⟩ = true
                · simp only [hb, ↓reduceIte, h2, ↓reduceDIte, π.invol v]
                · have hbf : bits ⟨π.perm v, h2⟩ = false := Bool.eq_false_iff.mpr hb
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte]
              · simp [h1, h2] }
    have hcov_bits : ∀ bits, (disjointCycleGraph π).IsCycleCover (bitsToPerm bits) := by
      intro bits v
      simp only [disjointCycleGraph, bitsToPerm, Equiv.coe_fn_mk, decide_eq_true_eq]
      split_ifs <;> simp
    have hinj_bits : Function.Injective bitsToPerm := by
      intro b₁ b₂ heq
      funext ⟨a, ha⟩
      have hv := congrFun (congrArg Equiv.toFun heq) a
      simp only [bitsToPerm, ha, ↓reduceDIte] at hv
      cases h1 : b₁ ⟨a, ha⟩ <;> cases h2 : b₂ ⟨a, ha⟩
      · rfl
      · simp [h1, h2] at hv; exact absurd hv.symm (π.fpf a)
      · simp [h1, h2] at hv; exact absurd hv (π.fpf a)
      · rfl
    have hsurj_bits : ∀ σ : Equiv.Perm (Fin (2 * m)),
        (disjointCycleGraph π).IsCycleCover σ → ∃ bits, bitsToPerm bits = σ := by
      intro σ hcov
      refine ⟨fun a => decide (σ a.1 = π.perm a.1), ?_⟩
      ext v
      have hv_adj : σ v = v ∨ σ v = π.perm v := by
        simpa [disjointCycleGraph] using hcov v
      by_cases h1 : v ∈ leftEndpoints π
      · simp only [bitsToPerm, Equiv.coe_fn_mk, h1, ↓reduceDIte]
        rcases hv_adj with hfix | hswap
        · have hne : v ≠ π.perm v := (π.fpf v).symm
          simp [hfix, hne]
        · simp [hswap]
      · have h2 : π.perm v ∈ leftEndpoints π := by
          rw [mem_leftEndpoints] at h1 ⊢
          have hne : v.val ≠ (π.perm v).val := fun h => π.fpf v (Fin.ext h).symm
          rw [π.invol v]; omega
        simp only [bitsToPerm, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        have hpa_adj : σ (π.perm v) = π.perm v ∨ σ (π.perm v) = v := by
          have := hcov (π.perm v)
          simp only [disjointCycleGraph, π.invol v, decide_eq_true_eq] at this
          exact this
        rcases hpa_adj with hpa_fix | hpa_swap
        · have hne : σ (π.perm v) ≠ v := by rw [hpa_fix]; exact π.fpf v
          simp only [π.invol v, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases hv_adj with hfix | hswap
          · exact congrArg Fin.val hfix.symm
          · exfalso
            have := σ.injective (hswap.trans hpa_fix.symm)
            exact π.fpf v this.symm
        · simp only [π.invol v, hpa_swap, decide_true, ↓reduceIte]
          rcases hv_adj with hfix | hswap
          · exfalso
            have := σ.injective (hfix.trans hpa_swap.symm)
            exact π.fpf v this.symm
          · exact congrArg Fin.val hswap.symm
    -- Show each `bits` product matches `ncToMvPoly (ncMonomial (permWord (bitsToPerm bits)) 1)`.
    have hterm_eq : ∀ bits,
        (∏ a : { a : Fin (2 * m) // a ∈ leftEndpoints π }, pairTerm a.1 (bits a)) =
        ncToMvPoly (ncMonomial (List.ofFn (permWord (2 * m) (bitsToPerm bits))) (1 : F)) := by
      intro bits
      rw [ncToMvPoly_ncMonomial, map_one, one_mul]
      have hlist_prod :
          ((List.ofFn (permWord (2 * m) (bitsToPerm bits))).map (MvPolynomial.X (R := F))).prod =
          ∏ v : Fin (2 * m), MvPolynomial.X (permWord (2 * m) (bitsToPerm bits) v) := by
        have hof : (List.ofFn (permWord (2 * m) (bitsToPerm bits))).map (MvPolynomial.X (R := F)) =
            List.ofFn (fun v => MvPolynomial.X (permWord (2 * m) (bitsToPerm bits) v)) := by
          rw [List.map_ofFn]; rfl
        rw [hof]
        have haux : ∀ {k : Nat} (g : Fin k → MvPolynomial (Fin (2 * m * (2 * m))) F),
            (List.ofFn g).prod = ∏ i : Fin k, g i := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro g; rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]
        exact haux _
      rw [hlist_prod]
      have hdisj : Disjoint (leftEndpoints π) ((leftEndpoints π).image π.perm) := by
        rw [Finset.disjoint_left]
        intro a ha himg
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp himg
        rw [mem_leftEndpoints] at ha hb
        have hb_eq : π.perm a = b := by rw [← hba, π.invol b]
        rw [hb_eq] at ha; rw [hba] at hb; omega
      have hunion : leftEndpoints π ∪ (leftEndpoints π).image π.perm = Finset.univ := by
        ext x
        simp only [Finset.mem_union, mem_leftEndpoints, Finset.mem_image, Finset.mem_univ, iff_true]
        have hne : x.val ≠ (π.perm x).val := fun h => π.fpf x (Fin.ext h).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact hlt
        · right; refine ⟨π.perm x, ?_, π.invol x⟩; rw [π.invol x]; exact hgt
      rw [← hunion, Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h => π.perm.injective h), ← Finset.prod_mul_distrib,
        ← Finset.prod_attach (leftEndpoints π)]
      apply Finset.prod_congr rfl
      intro ⟨a, ha⟩ _
      have hnot : π.perm a ∉ leftEndpoints π := by
        rw [mem_leftEndpoints] at ha ⊢; rw [π.invol a]; omega
      simp only [pairTerm, permWord, bitsToPerm, Equiv.coe_fn_mk, ha, hnot, π.invol a, ↓reduceDIte]
      cases bits ⟨a, ha⟩ <;> simp
    rw [graphCayleyPerm, map_sum]
    simp_rw [hterm_eq]
    rw [← Finset.sum_image (f := fun σ =>
      ncToMvPoly (ncMonomial (List.ofFn (permWord (2 * m) σ)) (1 : F)))
      (fun _ _ _ _ h => hinj_bits h)]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image bitsToPerm))]
    · apply Finset.sum_congr rfl
      intro σ hσ
      obtain ⟨bits, _, rfl⟩ := Finset.mem_image.mp hσ
      simp [hcov_bits bits]
    · intro σ _ hnot
      by_cases hcov : (disjointCycleGraph π).IsCycleCover σ
      · exfalso
        obtain ⟨bits, rfl⟩ := hsurj_bits σ hcov
        exact hnot (Finset.mem_image.mpr ⟨bits, Finset.mem_univ _, rfl⟩)
      · simp [hcov]
  · unfold disjointCycleCommFormula
    rw [prodCommFormula_size_of_seven]
    · simp [L, hL_len]
    · intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨a, _, rfl⟩ := hφ
      rfl

/-! ## Section 4: Scheinerman Exact Moments & Pure-`ℕ` Chebyshev Concentration -/

/-- Odd double factorial `doubleFact m = (2m - 1)!!` (`doubleFact 0 = 1`,
`doubleFact (m + 1) = (2 * m + 1) * doubleFact m`). -/
def doubleFact : Nat → Nat
  | 0 => 1
  | m + 1 => (2 * m + 1) * doubleFact m

/-- `doubleFact m` is always positive. -/
theorem doubleFact_pos (m : Nat) : 0 < doubleFact m := by
  induction m with
  | zero => simp [doubleFact]
  | succ m ih => simp only [doubleFact]; exact Nat.mul_pos (by omega) ih

/-- Fixed-point-free involutions on an arbitrary finite decidable type `α`. -/
abbrev FPFInvOn (α : Type*) : Type _ :=
  { σ : Equiv.Perm α // (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) }

/-- Helper: restrict an `FPFInvOn α` to `{ x : α // x ≠ a₀ ∧ x ≠ σ a₀ }`. -/
private def restrictFPF {α : Type*} [DecidableEq α] (a₀ : α) (σ : FPFInvOn α) :
    FPFInvOn { x : α // x ≠ a₀ ∧ x ≠ σ.1 a₀ } where
  val :=
    { toFun := fun x =>
        ⟨σ.1 x.1,
          fun h => x.2.2 (by have h' := congrArg σ.1 h; rw [σ.2.1 x.1] at h'; exact h'),
          fun h => x.2.1 (σ.1.injective h)⟩
      invFun := fun x =>
        ⟨σ.1 x.1,
          fun h => x.2.2 (by have h' := congrArg σ.1 h; rw [σ.2.1 x.1] at h'; exact h'),
          fun h => x.2.1 (σ.1.injective h)⟩
      left_inv := fun x => Subtype.ext (σ.2.1 x.1)
      right_inv := fun x => Subtype.ext (σ.2.1 x.1) }
  property := ⟨fun x => Subtype.ext (σ.2.1 x.1), fun x h => σ.2.2 x.1 (congrArg Subtype.val h)⟩

/-- Helper: heterogeneous equality of `FPFInvOn` over equal subtype predicates. -/
private theorem fpfInvOn_heq {α : Type*} {p q : α → Prop} (hpq : p = q)
    (σ : FPFInvOn { x // p x }) (τ : FPFInvOn { x // q x })
    (h : ∀ x (hp : p x), (σ.1 ⟨x, hp⟩).1 = (τ.1 ⟨x, hpq ▸ hp⟩).1) : HEq σ τ := by
  subst hpq
  exact heq_of_eq (Subtype.ext (Equiv.ext fun x => Subtype.ext (h x.1 x.2)))

/-- Helper: extend a pair `(b, τ)` (`b ≠ a₀`, `τ : FPFInvOn {x // x ≠ a₀ ∧ x ≠ b}`) back to
`FPFInvOn α`. -/
private def extendFPF {α : Type*} [DecidableEq α] (a₀ : α) (b : { y : α // y ≠ a₀ })
    (τ : FPFInvOn { x : α // x ≠ a₀ ∧ x ≠ b.1 }) : FPFInvOn α where
  val :=
    { toFun := fun x =>
        if hx1 : x = a₀ then b.1
        else if hx2 : x = b.1 then a₀
        else (τ.1 ⟨x, hx1, hx2⟩).1
      invFun := fun x =>
        if hx1 : x = a₀ then b.1
        else if hx2 : x = b.1 then a₀
        else (τ.1 ⟨x, hx1, hx2⟩).1
      left_inv := fun x => by
        by_cases hx1 : x = a₀
        · subst hx1; simp [b.2]
        · by_cases hx2 : x = b.1
          · subst hx2; simp [b.2]
          · simp only [hx1, hx2, ↓reduceDIte]
            have h1 := (τ.1 ⟨x, hx1, hx2⟩).2.1
            have h2 := (τ.1 ⟨x, hx1, hx2⟩).2.2
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg Subtype.val (τ.2.1 ⟨x, hx1, hx2⟩)
      right_inv := fun x => by
        by_cases hx1 : x = a₀
        · subst hx1; simp [b.2]
        · by_cases hx2 : x = b.1
          · subst hx2; simp [b.2]
          · simp only [hx1, hx2, ↓reduceDIte]
            have h1 := (τ.1 ⟨x, hx1, hx2⟩).2.1
            have h2 := (τ.1 ⟨x, hx1, hx2⟩).2.2
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg Subtype.val (τ.2.1 ⟨x, hx1, hx2⟩) }
  property := by
    constructor
    · intro x
      by_cases hx1 : x = a₀
      · subst hx1; simp [b.2]
      · by_cases hx2 : x = b.1
        · subst hx2; simp [b.2]
        · simp only [Equiv.coe_fn_mk, hx1, hx2, ↓reduceDIte]
          have h1 := (τ.1 ⟨x, hx1, hx2⟩).2.1
          have h2 := (τ.1 ⟨x, hx1, hx2⟩).2.2
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg Subtype.val (τ.2.1 ⟨x, hx1, hx2⟩)
    · intro x
      by_cases hx1 : x = a₀
      · subst hx1; simp [b.2]
      · by_cases hx2 : x = b.1
        · subst hx2; simp [b.2, b.2.symm]
        · simp only [Equiv.coe_fn_mk, hx1, hx2, ↓reduceDIte]
          intro h
          exact τ.2.2 ⟨x, hx1, hx2⟩ (Subtype.ext h)

/-- **Exact Count of Fixed-Point-Free Involutions (`card_fpfInvOn`):**
On any finite type `α` of cardinality `2 * m`, `Fintype.card (FPFInvOn α) = doubleFact m`. -/
theorem card_fpfInvOn :
    ∀ (m : Nat) {α : Type*} [Fintype α] [DecidableEq α],
      Fintype.card α = 2 * m → Fintype.card (FPFInvOn α) = doubleFact m
  | 0, α, _, _, hcard => by
      have h0 : Fintype.card α = 0 := by simpa using hcard
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
      let e : FPFInvOn α ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨1, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
          left_inv := fun σ => Subtype.ext (Equiv.ext fun x => isEmptyElim x)
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]
      rfl
  | m + 1, α, _, _, hcard => by
      have hpos : 0 < Fintype.card α := by omega
      have hne : Nonempty α := Fintype.card_pos_iff.mp hpos
      obtain ⟨a₀⟩ := hne
      let e : FPFInvOn α ≃
          (b : { y : α // y ≠ a₀ }) × FPFInvOn { x : α // x ≠ a₀ ∧ x ≠ b.1 } :=
        { toFun := fun σ => ⟨⟨σ.1 a₀, σ.2.2 a₀⟩, restrictFPF a₀ σ⟩
          invFun := fun p => extendFPF a₀ p.1 p.2
          left_inv := fun σ => by
            apply Subtype.ext
            ext x
            dsimp only [extendFPF, restrictFPF, Equiv.coe_fn_mk]
            by_cases hx1 : x = a₀
            · subst hx1; simp
            · by_cases hx2 : x = σ.1 a₀
              · subst hx2; simp [hx1, σ.2.1 a₀]
              · simp [hx1, hx2]
          right_inv := fun ⟨b, τ⟩ => by
            dsimp only
            have hb : (extendFPF a₀ b τ).1 a₀ = b.1 := by simp [extendFPF]
            refine Sigma.ext (Subtype.ext hb) ?_
            refine fpfInvOn_heq (by funext x; dsimp only; rw [hb]) _ _ fun x hx => ?_
            have hx2 : x ≠ b.1 := by rw [← hb]; exact hx.2
            change (if h1 : x = a₀ then b.1 else if h2 : x = b.1 then a₀ else (τ.1 ⟨x, h1, h2⟩).1) =
              (τ.1 ⟨x, hx.1, hx2⟩).1
            simp only [hx.1, hx2, ↓reduceDIte] }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hsub_card : ∀ b : { y : α // y ≠ a₀ },
          Fintype.card { x : α // x ≠ a₀ ∧ x ≠ b.1 } = 2 * m := by
        intro b
        have heq_set : (Finset.univ.filter fun x : α => x ≠ a₀ ∧ x ≠ b.1) =
            (Finset.univ.erase a₀).erase b.1 := by
          ext x; simp [and_comm]
        have h1 : Fintype.card { x : α // x ≠ a₀ ∧ x ≠ b.1 } =
            (Finset.univ.filter fun x : α => x ≠ a₀ ∧ x ≠ b.1).card := by
          rw [Fintype.card_subtype]
        rw [h1, heq_set, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
        omega
      have hterm : ∀ b : { y : α // y ≠ a₀ },
          Fintype.card (FPFInvOn { x : α // x ≠ a₀ ∧ x ≠ b.1 }) = doubleFact m :=
        fun b => card_fpfInvOn m (hsub_card b)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ]
      have hbcard : Fintype.card { y : α // y ≠ a₀ } = 2 * m + 1 := by
        rw [Fintype.card_subtype]
        have heq_set : (Finset.univ.filter fun y : α => y ≠ a₀) = Finset.univ.erase a₀ := by
          ext y; simp
        rw [heq_set, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
        omega
      rw [hbcard, smul_eq_mul, doubleFact]

/-- Cardinality of `FPFInvolution (2 * m)` equals `doubleFact m`. -/
theorem card_fpfInvolution (m : Nat) :
    Fintype.card (FPFInvolution (2 * m)) = doubleFact m := by
  rw [Fintype.card_congr (fpfInvolutionEquivSubtype (2 * m))]
  convert card_fpfInvOn m (Fintype.card_fin (2 * m))

/-- Extension fiber count: for any subset `S : Finset (Fin (2 * m))` of even cardinality `2 * k`
and any fixed `τ : FPFInvOn S`, the number of `π : FPFInvolution (2 * m)` restricting to `τ` on
`S` equals `doubleFact (m - k)`. -/
theorem card_fpfInvolution_extending {m k : Nat} (S : Finset (Fin (2 * m)))
    (hS : S.card = 2 * k) (τ : FPFInvOn { x : Fin (2 * m) // x ∈ S }) :
    (Finset.univ.filter fun π : FPFInvolution (2 * m) =>
      ∀ x : { x : Fin (2 * m) // x ∈ S }, π.perm x.1 = (τ.1 x).1).card =
      doubleFact (m - k) := by
  have hk_le : k ≤ m := by
    have := S.card_le_univ
    rw [Fintype.card_fin, hS] at this
    omega
  let e : { π : FPFInvolution (2 * m) // ∀ x : { x : Fin (2 * m) // x ∈ S }, π.perm x.1 = (τ.1 x).1 } ≃
      FPFInvOn { x : Fin (2 * m) // x ∉ S } :=
    { toFun := fun ⟨π, hπ⟩ =>
        ⟨{ toFun := fun x =>
            ⟨π.perm x.1, fun hmem => by
              have hback := hπ ⟨π.perm x.1, hmem⟩
              rw [π.invol x.1] at hback
              exact x.2 (hback ▸ (τ.1 ⟨π.perm x.1, hmem⟩).2)⟩
           invFun := fun x =>
            ⟨π.perm x.1, fun hmem => by
              have hback := hπ ⟨π.perm x.1, hmem⟩
              rw [π.invol x.1] at hback
              exact x.2 (hback ▸ (τ.1 ⟨π.perm x.1, hmem⟩).2)⟩
           left_inv := fun x => Subtype.ext (π.invol x.1)
           right_inv := fun x => Subtype.ext (π.invol x.1) },
         ⟨fun x => Subtype.ext (π.invol x.1), fun x h => π.fpf x.1 (congrArg Subtype.val h)⟩⟩
      invFun := fun ρ =>
        ⟨{ perm :=
            { toFun := fun x => if hx : x ∈ S then (τ.1 ⟨x, hx⟩).1 else (ρ.1 ⟨x, hx⟩).1
              invFun := fun x => if hx : x ∈ S then (τ.1 ⟨x, hx⟩).1 else (ρ.1 ⟨x, hx⟩).1
              left_inv := fun x => by
                by_cases hx : x ∈ S
                · simp only [hx, ↓reduceDIte, (τ.1 ⟨x, hx⟩).2]
                  exact congrArg Subtype.val (τ.2.1 ⟨x, hx⟩)
                · simp only [hx, ↓reduceDIte, (ρ.1 ⟨x, hx⟩).2]
                  exact congrArg Subtype.val (ρ.2.1 ⟨x, hx⟩)
              right_inv := fun x => by
                by_cases hx : x ∈ S
                · simp only [hx, ↓reduceDIte, (τ.1 ⟨x, hx⟩).2]
                  exact congrArg Subtype.val (τ.2.1 ⟨x, hx⟩)
                · simp only [hx, ↓reduceDIte, (ρ.1 ⟨x, hx⟩).2]
                  exact congrArg Subtype.val (ρ.2.1 ⟨x, hx⟩) }
           invol := fun x => by
             by_cases hx : x ∈ S
             · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, (τ.1 ⟨x, hx⟩).2]
               exact congrArg Subtype.val (τ.2.1 ⟨x, hx⟩)
             · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, (ρ.1 ⟨x, hx⟩).2]
               exact congrArg Subtype.val (ρ.2.1 ⟨x, hx⟩)
           fpf := fun x => by
             by_cases hx : x ∈ S
             · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
               intro h; exact τ.2.2 ⟨x, hx⟩ (Subtype.ext h)
             · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
               intro h; exact ρ.2.2 ⟨x, hx⟩ (Subtype.ext h) },
         fun x => by simp [x.2]⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; apply FPFInvolution.ext; ext x
        by_cases hx : x ∈ S
        · simp [hx, hπ ⟨x, hx⟩]
        · simp [hx]
      right_inv := fun ρ => by
        apply Subtype.ext; apply Equiv.ext; intro x
        apply Subtype.ext
        simp [x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  apply card_fpfInvOn (m - k)
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hS]
  omega

/-- Edges of the interval graph `H_π`: ordered pairs `(a, c)` of left endpoints with
`a < c < π(a)` and `c < π(c)` (uniquely representing intersecting intervals `[a, π a]` and
`[c, π c]`). -/
def intervalEdges {n : Nat} (π : FPFInvolution n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n =>
    p.1.val < p.2.val ∧ p.2.val < (π.perm p.1).val ∧ p.2.val < (π.perm p.2).val

/-- Membership characterization for `intervalEdges π`. -/
theorem mem_intervalEdges {n : Nat} (π : FPFInvolution n) (p : Fin n × Fin n) :
    p ∈ intervalEdges π ↔
      p.1.val < p.2.val ∧ p.2.val < (π.perm p.1).val ∧ p.2.val < (π.perm p.2).val := by
  simp [intervalEdges]

/-- **Exact Cut-Edge Sum Identity (`sum_halfOpenCut_eq_card_intervalEdges`):**
Summing the half-open cut size `|halfOpenCut π c|` over all left endpoints `c ∈ leftEndpoints π`
equals `|intervalEdges π|` identically! -/
theorem sum_halfOpenCut_eq_card_intervalEdges {n : Nat} (π : FPFInvolution n) :
    ∑ c ∈ leftEndpoints π, (halfOpenCut π c.val).card = (intervalEdges π).card := by
  have hbi : intervalEdges π =
      (leftEndpoints π).biUnion (fun c => (halfOpenCut π c.val).image fun a => (a, c)) := by
    ext ⟨a, c⟩
    simp only [mem_intervalEdges, Finset.mem_biUnion, mem_leftEndpoints, Finset.mem_image,
      Prod.mk.injEq, mem_halfOpenCut]
    constructor
    · rintro ⟨hac, hca, hcc⟩
      exact ⟨c, hcc, a, ⟨hac, le_of_lt hca⟩, rfl, rfl⟩
    · rintro ⟨c', hc', a', ⟨ha'c', hc'a'⟩, rfl, rfl⟩
      refine ⟨ha'c', lt_of_le_of_ne hc'a' ?_, hc'⟩
      intro heq
      have hc_eq : c' = π.perm a' := Fin.ext heq
      have hpa : π.perm c' = a' := by rw [hc_eq, π.invol a']
      rw [hpa] at hc'
      omega
  rw [hbi, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro c _
    exact (Finset.card_image_of_injective _
      fun (a b : Fin n) (h : (a, c) = (b, c)) => (Prod.mk.inj h).1).symm
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact hne (Prod.mk.inj h2).2.symm

/-- **2× Sharpened Lemma 4.4 (`er14_lemma44_sharpened`):**
For every fixed-point-free involution `π` on `Fin (2 * m)`,
`(intervalEdges π).card ≤ m * cutParam π` (hence also `(intervalEdges π).card ≤ (2 * m) * cutParam π`). -/
theorem er14_lemma44_sharpened {m : Nat} (π : FPFInvolution (2 * m)) :
    (intervalEdges π).card ≤ m * cutParam π ∧
    (intervalEdges π).card ≤ (2 * m) * cutParam π := by
  have h1 : (intervalEdges π).card ≤ m * cutParam π := by
    rw [← sum_halfOpenCut_eq_card_intervalEdges]
    calc
      ∑ c ∈ leftEndpoints π, (halfOpenCut π c.val).card
        ≤ ∑ _c ∈ leftEndpoints π, cutParam π :=
          Finset.sum_le_sum fun c _ => card_halfOpenCut_le_cutParam π (le_of_lt c.isLt)
      _ = (leftEndpoints π).card * cutParam π := by simp
      _ = m * cutParam π := by rw [card_leftEndpoints]
  exact ⟨h1, h1.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- Predicate stating that `π` stabilizes a 4-element subset `Q` and induces an intersecting pair
of intervals on `Q` (i.e., the two smallest elements of `Q` are NOT paired with each other). -/
def IsIntersectingOn4 {n : Nat} (π : FPFInvolution n) (Q : Finset (Fin n)) : Prop :=
  ∃ hQ : Q.card = 4,
    (∀ x ∈ Q, π.perm x ∈ Q) ∧
    π.perm (Q.orderEmbOfFin hQ 0) ≠ Q.orderEmbOfFin hQ 1

/-- Decidability of `IsIntersectingOn4`. -/
instance decidableIsIntersectingOn4 {n : Nat} (π : FPFInvolution n) (Q : Finset (Fin n)) :
    Decidable (IsIntersectingOn4 π Q) := by
  unfold IsIntersectingOn4
  by_cases hQ : Q.card = 4
  · exact decidable_of_iff
      ((∀ x ∈ Q, π.perm x ∈ Q) ∧ π.perm (Q.orderEmbOfFin hQ 0) ≠ Q.orderEmbOfFin hQ 1)
      ⟨fun h => ⟨hQ, h⟩, fun ⟨_, h⟩ => h⟩
  · exact isFalse fun ⟨h, _⟩ => hQ h

/-- Bijection between `intervalEdges π` and the set of 4-subsets `Q` satisfying
`IsIntersectingOn4 π Q`. -/
theorem card_intervalEdges_eq_card_inter4 {n : Nat} (π : FPFInvolution n) :
    (intervalEdges π).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 4 |>.filter (IsIntersectingOn4 π)).card := by
  let toQ : Fin n × Fin n → Finset (Fin n) := fun p => {p.1, π.perm p.1, p.2, π.perm p.2}
  have hmap : ∀ p ∈ intervalEdges π,
      toQ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 ∧ IsIntersectingOn4 π (toQ p) := by
    intro ⟨a, c⟩ hp
    obtain ⟨hac, hca, hcc⟩ := (mem_intervalEdges π (a, c)).mp hp
    dsimp only at hac hca hcc
    have hab : a ≠ π.perm a := (π.fpf a).symm
    have hcd : c ≠ π.perm c := (π.fpf c).symm
    have hac_ne : a ≠ c := fun h => by rw [h] at hac; omega
    have hcb_ne : c ≠ π.perm a := fun h => by rw [h] at hca; omega
    have had_ne : a ≠ π.perm c := fun h => by rw [h] at hac; omega
    have hbd_ne : π.perm a ≠ π.perm c := fun h => hac_ne (π.perm.injective h)
    have hcard : (toQ (a, c)).card = 4 := by
      simp only [toQ]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd]
      · simp [hcb_ne.symm, hbd_ne]
      · simp [hab, hac_ne, had_ne]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
    · intro x hx
      simp only [toQ, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · right; left; rfl
      · left; exact π.invol a
      · right; right; right; rfl
      · right; right; left; exact π.invol c
    · -- `a` is the 0th element and `c` is the 1st element of `toQ (a, c)`.
      have hmin0 : (toQ (a, c)).orderEmbOfFin hcard 0 = a := by
        have ha_mem : a ∈ toQ (a, c) := by simp [toQ]
        obtain ⟨i, hi⟩ : a ∈ Set.range ((toQ (a, c)).orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact ha_mem
        have hle0 : (toQ (a, c)).orderEmbOfFin hcard 0 ≤ a :=
          calc
            (toQ (a, c)).orderEmbOfFin hcard 0
              ≤ (toQ (a, c)).orderEmbOfFin hcard i :=
                (toQ (a, c)).orderEmbOfFin hcard |>.monotone (Fin.zero_le i)
            _ = a := hi
        have hmem0 : (toQ (a, c)).orderEmbOfFin hcard 0 ∈ toQ (a, c) :=
          Finset.orderEmbOfFin_mem _ _ _
        simp only [toQ, Finset.mem_insert, Finset.mem_singleton] at hmem0
        rcases hmem0 with h0 | h0 | h0 | h0
        · exact h0
        · rw [h0] at hle0; exact absurd hle0 (not_le.mpr (show a.val < (π.perm a).val by omega))
        · rw [h0] at hle0; exact absurd hle0 (not_le.mpr hac)
        · rw [h0] at hle0; exact absurd hle0 (not_le.mpr (show a.val < (π.perm c).val by omega))
      have hmin1 : (toQ (a, c)).orderEmbOfFin hcard 1 = c := by
        have hc_mem : c ∈ toQ (a, c) := by simp [toQ]
        obtain ⟨i, hi⟩ : c ∈ Set.range ((toQ (a, c)).orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hc_mem
        have hi_ne0 : i ≠ 0 := fun h0 => by
          rw [h0, hmin0] at hi; exact hac_ne hi
        have h1_le : (1 : Fin 4) ≤ i := by
          show 1 ≤ i.val; have : i.val ≠ 0 := fun hv => hi_ne0 (Fin.ext hv); omega
        have hle1 : (toQ (a, c)).orderEmbOfFin hcard 1 ≤ c :=
          calc
            (toQ (a, c)).orderEmbOfFin hcard 1
              ≤ (toQ (a, c)).orderEmbOfFin hcard i :=
                (toQ (a, c)).orderEmbOfFin hcard |>.monotone h1_le
            _ = c := hi
        have hlt1 : a < (toQ (a, c)).orderEmbOfFin hcard 1 :=
          calc
            a = (toQ (a, c)).orderEmbOfFin hcard 0 := hmin0.symm
            _ < (toQ (a, c)).orderEmbOfFin hcard 1 :=
                (toQ (a, c)).orderEmbOfFin hcard |>.strictMono (by decide)
        have hmem1 : (toQ (a, c)).orderEmbOfFin hcard 1 ∈ toQ (a, c) :=
          Finset.orderEmbOfFin_mem _ _ _
        simp only [toQ, Finset.mem_insert, Finset.mem_singleton] at hmem1
        rcases hmem1 with h1 | h1 | h1 | h1
        · rw [h1] at hlt1; exact absurd hlt1 (lt_irrefl _)
        · rw [h1] at hle1; exact absurd hle1 (not_le.mpr hca)
        · exact h1
        · rw [h1] at hle1; exact absurd hle1 (not_le.mpr hcc)
      rw [hmin0, hmin1]
      exact hcb_ne.symm
  have hcard_eq :
      ((intervalEdges π).image toQ) =
        ((Finset.univ : Finset (Fin n)).powersetCard 4 |>.filter (IsIntersectingOn4 π)) := by
    ext Q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hmap p hp
    · rintro ⟨hQpow, hQcard, hstab, hne01⟩
      let e := Q.orderEmbOfFin hQcard
      let a := e 0
      let c := e 1
      have ha_mem : a ∈ Q := Finset.orderEmbOfFin_mem _ _ _
      have hc_mem : c ∈ Q := Finset.orderEmbOfFin_mem _ _ _
      have hac : a < c := e.strictMono (by decide)
      have hpa_mem : π.perm a ∈ Q := hstab a ha_mem
      have hpc_mem : π.perm c ∈ Q := hstab c hc_mem
      have hpa_gt_c : c < π.perm a := by
        obtain ⟨i, hi⟩ : π.perm a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hpa_mem
        have hi0 : i ≠ 0 := fun h0 => by rw [h0] at hi; exact (π.fpf a) hi.symm
        have hi1 : i ≠ 1 := fun h1 => by rw [h1] at hi; exact hne01 hi.symm
        have h1lt : (1 : Fin 4) < i := by
          show 1 < i.val
          have h0' : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have h1' : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          omega
        rw [← hi]; exact e.strictMono h1lt
      have hpc_gt_c : c < π.perm c := by
        obtain ⟨i, hi⟩ : π.perm c ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hpc_mem
        have hi0 : i ≠ 0 := fun h0 => by
          rw [h0] at hi
          have hca : π.perm a = c := by dsimp only [a]; rw [hi, π.invol c]
          exact hne01 hca
        have hi1 : i ≠ 1 := fun h1 => by rw [h1] at hi; exact (π.fpf c) hi.symm
        have h1lt : (1 : Fin 4) < i := by
          show 1 < i.val
          have h0' : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have h1' : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          omega
        rw [← hi]; exact e.strictMono h1lt
      have hp_mem : (a, c) ∈ intervalEdges π :=
        (mem_intervalEdges π (a, c)).mpr ⟨hac, hpa_gt_c, hpc_gt_c⟩
      have hsub : toQ (a, c) ⊆ Q := by
        intro x hx
        simp only [toQ, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have htoQ_card : (toQ (a, c)).card = 4 := (Finset.mem_powersetCard.mp (hmap (a, c) hp_mem).1).2
      exact ⟨(a, c), hp_mem, Finset.eq_of_subset_of_card_le hsub (by rw [htoQ_card, hQcard])⟩
  rw [← hcard_eq, Finset.card_image_of_injOn]
  intro ⟨a₁, c₁⟩ h1 ⟨a₂, c₂⟩ h2 heq
  have hc1 := (Finset.mem_powersetCard.mp (hmap (a₁, c₁) h1).1).2
  have hc2 := (Finset.mem_powersetCard.mp (hmap (a₂, c₂) h2).1).2
  have hmin01 : ∀ (a c : Fin n) (hp : (a, c) ∈ intervalEdges π) (hc : (toQ (a, c)).card = 4),
      (toQ (a, c)).orderEmbOfFin hc 0 = a ∧ (toQ (a, c)).orderEmbOfFin hc 1 = c := by
    intro a c hp hc
    obtain ⟨hac, hca, hcc⟩ := (mem_intervalEdges π (a, c)).mp hp
    dsimp only at hac hca hcc
    have h0 : (toQ (a, c)).orderEmbOfFin hc 0 = a := by
      have ha_mem : a ∈ toQ (a, c) := by simp [toQ]
      obtain ⟨i, hi⟩ : a ∈ Set.range ((toQ (a, c)).orderEmbOfFin hc) := by
        rw [Finset.range_orderEmbOfFin]; exact ha_mem
      have hle0 : (toQ (a, c)).orderEmbOfFin hc 0 ≤ a :=
        calc
          (toQ (a, c)).orderEmbOfFin hc 0
            ≤ (toQ (a, c)).orderEmbOfFin hc i :=
              (toQ (a, c)).orderEmbOfFin hc |>.monotone (Fin.zero_le i)
          _ = a := hi
      have hmem0 : (toQ (a, c)).orderEmbOfFin hc 0 ∈ toQ (a, c) := Finset.orderEmbOfFin_mem _ _ _
      simp only [toQ, Finset.mem_insert, Finset.mem_singleton] at hmem0
      rcases hmem0 with h0 | h0 | h0 | h0
      · exact h0
      · rw [h0] at hle0; exact absurd hle0 (not_le.mpr (show a.val < (π.perm a).val by omega))
      · rw [h0] at hle0; exact absurd hle0 (not_le.mpr hac)
      · rw [h0] at hle0; exact absurd hle0 (not_le.mpr (show a.val < (π.perm c).val by omega))
    have h1' : (toQ (a, c)).orderEmbOfFin hc 1 = c := by
      have hc_mem : c ∈ toQ (a, c) := by simp [toQ]
      obtain ⟨i, hi⟩ : c ∈ Set.range ((toQ (a, c)).orderEmbOfFin hc) := by
        rw [Finset.range_orderEmbOfFin]; exact hc_mem
      have hi_ne0 : i ≠ 0 := fun hz => by
        rw [hz, h0] at hi
        have := congrArg Fin.val hi
        omega
      have h1le : (1 : Fin 4) ≤ i := by
        show 1 ≤ i.val; have : i.val ≠ 0 := fun hv => hi_ne0 (Fin.ext hv); omega
      have hle1 : (toQ (a, c)).orderEmbOfFin hc 1 ≤ c :=
        calc
          (toQ (a, c)).orderEmbOfFin hc 1
            ≤ (toQ (a, c)).orderEmbOfFin hc i :=
              (toQ (a, c)).orderEmbOfFin hc |>.monotone h1le
          _ = c := hi
      have hlt1 : a < (toQ (a, c)).orderEmbOfFin hc 1 :=
        calc
          a = (toQ (a, c)).orderEmbOfFin hc 0 := h0.symm
          _ < (toQ (a, c)).orderEmbOfFin hc 1 :=
              (toQ (a, c)).orderEmbOfFin hc |>.strictMono (by decide)
      have hmem1 : (toQ (a, c)).orderEmbOfFin hc 1 ∈ toQ (a, c) := Finset.orderEmbOfFin_mem _ _ _
      simp only [toQ, Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h1' | h1' | h1' | h1'
      · rw [h1'] at hlt1; exact absurd hlt1 (lt_irrefl _)
      · rw [h1'] at hle1; exact absurd hle1 (not_le.mpr hca)
      · exact h1'
      · rw [h1'] at hle1; exact absurd hle1 (not_le.mpr hcc)
    exact ⟨h0, h1'⟩
  have ⟨ha1, hc1'⟩ := hmin01 a₁ c₁ h1 hc1
  have ⟨ha2, hc2'⟩ := hmin01 a₂ c₂ h2 hc2
  have hemb : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (h1' : S₁.card = 4) (h2' : S₂.card = 4)
      (i : Fin 4), S₁.orderEmbOfFin h1' i = S₂.orderEmbOfFin h2' i := by
    intro S₁ S₂ h _ _ i; subst h; rfl
  exact Prod.ext (ha1.symm.trans ((hemb _ _ heq hc1 hc2 0).trans ha2))
    (hc1'.symm.trans ((hemb _ _ heq hc1 hc2 1).trans hc2'))

/-- For any fixed 4-element subset `Q ⊆ Fin (2 * m)` (`m ≥ 2`), exactly `2 * doubleFact (m - 2)`
fixed-point-free involutions `π` satisfy `IsIntersectingOn4 π Q`. -/
theorem card_fpf_intersectingOn4 {m : Nat} (Q : Finset (Fin (2 * m))) (hQ : Q.card = 4) :
    (Finset.univ.filter fun π : FPFInvolution (2 * m) => IsIntersectingOn4 π Q).card =
      2 * doubleFact (m - 2) := by
  let e : Fin 4 ≃ { x : Fin (2 * m) // x ∈ Q } :=
    Equiv.ofBijective
      (fun i : Fin 4 => (⟨Q.orderEmbOfFin hQ i, Finset.orderEmbOfFin_mem _ _ _⟩ :
        { x : Fin (2 * m) // x ∈ Q }))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => (Q.orderEmbOfFin hQ).injective (congrArg Subtype.val h),
         by simp [hQ]⟩)
  -- The two intersecting matchings on `Fin 4`: `(0,2)(1,3)` and `(0,3)(1,2)`.
  let τ1 : FPFInvOn { x : Fin (2 * m) // x ∈ Q } :=
    ⟨e.symm.trans ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).trans e),
     ⟨fun x => by
        obtain ⟨i, rfl⟩ := e.surjective x
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        congr 1; revert i; decide,
      fun x h => by
        obtain ⟨i, rfl⟩ := e.surjective x
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h
        have hi := e.injective h
        exact (by decide : ∀ k : Fin 4,
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Equiv.Perm (Fin 4)) k ≠ k) i hi⟩⟩
  let τ2 : FPFInvOn { x : Fin (2 * m) // x ∈ Q } :=
    ⟨e.symm.trans ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2).trans e),
     ⟨fun x => by
        obtain ⟨i, rfl⟩ := e.surjective x
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        congr 1; revert i; decide,
      fun x h => by
        obtain ⟨i, rfl⟩ := e.surjective x
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h
        have hi := e.injective h
        exact (by decide : ∀ k : Fin 4,
          (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 : Equiv.Perm (Fin 4)) k ≠ k) i hi⟩⟩
  let S1 := Finset.univ.filter fun π : FPFInvolution (2 * m) =>
    ∀ x : { x : Fin (2 * m) // x ∈ Q }, π.perm x.1 = (τ1.1 x).1
  let S2 := Finset.univ.filter fun π : FPFInvolution (2 * m) =>
    ∀ x : { x : Fin (2 * m) // x ∈ Q }, π.perm x.1 = (τ2.1 x).1
  have hτ10 : Equiv.swap (0 : Fin 4) 2 (Equiv.swap (1 : Fin 4) 3 0) = 2 := by decide
  have hτ20 : Equiv.swap (0 : Fin 4) 3 (Equiv.swap (1 : Fin 4) 2 0) = 3 := by decide
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    have p1 := (Finset.mem_filter.mp h1).2 (e 0)
    have p2 := (Finset.mem_filter.mp h2).2 (e 0)
    have heq := p1.symm.trans p2
    have h23 : (e 2).1 = (e 3).1 := by
      simp only [τ1, τ2, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,
        hτ10, hτ20] at heq
      exact heq
    have : (2 : Fin 4) = 3 := e.injective (Subtype.ext h23)
    exact absurd this (by decide)
  have hunion : (Finset.univ.filter fun π : FPFInvolution (2 * m) => IsIntersectingOn4 π Q) =
      S1 ∪ S2 := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
    constructor
    · rintro ⟨_, hstab, hne01⟩
      have h0_mem : π.perm (e 0).1 ∈ Q := hstab _ (e 0).2
      obtain ⟨j, hj⟩ := e.surjective ⟨π.perm (e 0).1, h0_mem⟩
      have hj_eq : π.perm (e 0).1 = (e j).1 := (congrArg Subtype.val hj).symm
      have hj0 : j ≠ 0 := fun hz => by rw [hz] at hj_eq; exact π.fpf (e 0).1 hj_eq
      have hj1 : j ≠ 1 := fun h1 => by rw [h1] at hj_eq; exact hne01 hj_eq
      fin_cases j
      · exact absurd rfl hj0
      · exact absurd rfl hj1
      · left
        change π.perm (e 0).1 = (e 2).1 at hj_eq
        have h20 : π.perm (e 2).1 = (e 0).1 := by rw [← hj_eq, π.invol]
        have h1_mem : π.perm (e 1).1 ∈ Q := hstab _ (e 1).2
        obtain ⟨k, hk⟩ := e.surjective ⟨π.perm (e 1).1, h1_mem⟩
        have hk_eq : π.perm (e 1).1 = (e k).1 := (congrArg Subtype.val hk).symm
        have hk3 : k = 3 := by
          fin_cases k
          · exfalso; exact (by decide : (1 : Fin 4) ≠ 2) (e.injective (Subtype.ext
              (congrArg Subtype.val (Subtype.ext (π.perm.injective (hk_eq.trans h20.symm))))))
          · exfalso; exact π.fpf (e 1).1 hk_eq
          · exfalso; exact (by decide : (1 : Fin 4) ≠ 0) (e.injective (Subtype.ext
              (π.perm.injective (hk_eq.trans hj_eq.symm))))
          · rfl
        subst hk3
        have h31 : π.perm (e 3).1 = (e 1).1 := by rw [← hk_eq, π.invol]
        intro x
        obtain ⟨i, rfl⟩ := e.surjective x
        fin_cases i <;> simpa [τ1]
      · right
        change π.perm (e 0).1 = (e 3).1 at hj_eq
        have h30 : π.perm (e 3).1 = (e 0).1 := by rw [← hj_eq, π.invol]
        have h1_mem : π.perm (e 1).1 ∈ Q := hstab _ (e 1).2
        obtain ⟨k, hk⟩ := e.surjective ⟨π.perm (e 1).1, h1_mem⟩
        have hk_eq : π.perm (e 1).1 = (e k).1 := (congrArg Subtype.val hk).symm
        have hk2 : k = 2 := by
          fin_cases k
          · exfalso; exact (by decide : (1 : Fin 4) ≠ 3) (e.injective (Subtype.ext
              (π.perm.injective (hk_eq.trans h30.symm))))
          · exfalso; exact π.fpf (e 1).1 hk_eq
          · rfl
          · exfalso; exact (by decide : (1 : Fin 4) ≠ 0) (e.injective (Subtype.ext
              (π.perm.injective (hk_eq.trans hj_eq.symm))))
        subst hk2
        have h21 : π.perm (e 2).1 = (e 1).1 := by rw [← hk_eq, π.invol]
        intro x
        obtain ⟨i, rfl⟩ := e.surjective x
        fin_cases i <;> simpa [τ2]
    · rintro (h1 | h2)
      · refine ⟨hQ, fun x hx => ?_, ?_⟩
        · rw [h1 ⟨x, hx⟩]; exact (τ1.1 ⟨x, hx⟩).2
        · have h0 := h1 (e 0)
          change π.perm (e 0).1 ≠ (e 1).1
          rw [h0]
          intro heq
          have : (2 : Fin 4) = 1 := e.injective (Subtype.ext (by
            simp only [τ1, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,
              hτ10] at heq
            exact heq))
          exact absurd this (by decide)
      · refine ⟨hQ, fun x hx => ?_, ?_⟩
        · rw [h2 ⟨x, hx⟩]; exact (τ2.1 ⟨x, hx⟩).2
        · have h0 := h2 (e 0)
          change π.perm (e 0).1 ≠ (e 1).1
          rw [h0]
          intro heq
          have : (3 : Fin 4) = 1 := e.injective (Subtype.ext (by
            simp only [τ2, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,
              hτ20] at heq
            exact heq))
          exact absurd this (by decide)
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_fpfInvolution_extending Q (by omega : Q.card = 2 * 2) τ1,
    card_fpfInvolution_extending Q (by omega : Q.card = 2 * 2) τ2]
  omega

/-- Helper: pure-`ℕ` binomial identity `3 * (C(2m, 4) * (2 * doubleFact (m - 2))) = m * (m - 1) * doubleFact m`
for `m ≥ 2`. -/
private theorem nat_choose4_doubleFact (m : Nat) (hm : 2 ≤ m) :
    3 * (Nat.choose (2 * m) 4 * (2 * doubleFact (m - 2))) = m * (m - 1) * doubleFact m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hsub : r + 2 - 2 = r := by omega
  have hdf : doubleFact (r + 2) = (2 * r + 3) * (2 * r + 1) * doubleFact r := by
    simp [doubleFact]; ring
  rw [hsub, hdf]
  have hch : 24 * Nat.choose (2 * (r + 2)) 4 =
      (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) := by
    have h4 : Nat.descFactorial (2 * (r + 2)) 4 = Nat.factorial 4 * Nat.choose (2 * (r + 2)) 4 :=
      Nat.descFactorial_eq_factorial_mul_choose (2 * (r + 2)) 4
    have hfac : Nat.factorial 4 = 24 := by decide
    have hdesc : Nat.descFactorial (2 * (r + 2)) 4 =
        (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      have hs1 : 2 * (r + 2) - 1 = 2 * r + 3 := by omega
      have hs2 : 2 * (r + 2) - 2 = 2 * r + 2 := by omega
      have hs3 : 2 * (r + 2) - 3 = 2 * r + 1 := by omega
      rw [hs1, hs2, hs3]; ring
    rw [hfac] at h4; linarith
  have hmul : 4 * (3 * (Nat.choose (2 * (r + 2)) 4 * (2 * doubleFact r))) =
      4 * ((r + 2) * (r + 2 - 1) * ((2 * r + 3) * (2 * r + 1) * doubleFact r)) := by
    have h1 : 4 * (3 * (Nat.choose (2 * (r + 2)) 4 * (2 * doubleFact r))) =
        (24 * Nat.choose (2 * (r + 2)) 4) * doubleFact r := by ring
    rw [h1, hch]
    have h2 : r + 2 - 1 = r + 1 := by omega
    rw [h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) hmul

/-- **Inline Scheinerman First Moment (`scheinerman_first_moment`):**
Over all `(2m - 1)!!` fixed-point-free involutions on `Fin (2 * m)`,
`3 * ∑ π, |E(H_π)| = m * (m - 1) * (2m - 1)!!` (i.e. `E[|E(H_π)|] = m(m - 1)/3`). -/
theorem scheinerman_first_moment (m : Nat) :
    3 * ∑ π : FPFInvolution (2 * m), (intervalEdges π).card = m * (m - 1) * doubleFact m := by
  by_cases hm : m < 2
  · have hzero : ∀ π : FPFInvolution (2 * m), (intervalEdges π).card = 0 := by
      intro π
      rw [card_intervalEdges_eq_card_inter4, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Q hQ
      exfalso
      have hcard := (Finset.mem_powersetCard.mp hQ).2
      have hle := Q.card_le_univ
      rw [Fintype.card_fin] at hle
      omega
    simp only [hzero, Finset.sum_const_zero, mul_zero]
    interval_cases m <;> simp
  · have hm2 : 2 ≤ m := by omega
    simp_rw [card_intervalEdges_eq_card_inter4]
    have hswap :
        (∑ π : FPFInvolution (2 * m),
          ((Finset.univ : Finset (Fin (2 * m))).powersetCard 4 |>.filter
            (IsIntersectingOn4 π)).card) =
        ∑ Q ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard 4,
          (Finset.univ.filter fun π : FPFInvolution (2 * m) => IsIntersectingOn4 π Q).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ Q ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard 4,
        (Finset.univ.filter fun π : FPFInvolution (2 * m) => IsIntersectingOn4 π Q).card =
          2 * doubleFact (m - 2) :=
      fun Q hQ => card_fpf_intersectingOn4 Q (Finset.mem_powersetCard.mp hQ).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact nat_choose4_doubleFact m hm2

/-- Concrete kernel-checked finite constant for the 6-vertex intersecting-pair sum:
`∑ τ : FPFInvolution 6, |E(H_τ)| * (|E(H_τ)| - 1) = 44`. -/
theorem fpf6_ordered_edge_pairs_sum :
    ∑ τ : FPFInvolution 6, (intervalEdges τ).card * ((intervalEdges τ).card - 1) = 44 := by
  -- Enumerate all 15 fixed-point-free involutions on `Fin 6` explicitly as a `List`.
  let mk6 : Equiv.Perm (Fin 6) → Option (FPFInvolution 6) := fun σ =>
    if h1 : ∀ i, σ (σ i) = i then
      if h2 : ∀ i, σ i ≠ i then some ⟨σ, h1, h2⟩ else none
    else none
  let p3 (a b c d e f : Fin 6) : Equiv.Perm (Fin 6) :=
    Equiv.swap a b * Equiv.swap c d * Equiv.swap e f
  let raw : List (Equiv.Perm (Fin 6)) :=
    [p3 0 1 2 3 4 5, p3 0 1 2 4 3 5, p3 0 1 2 5 3 4,
     p3 0 2 1 3 4 5, p3 0 2 1 4 3 5, p3 0 2 1 5 3 4,
     p3 0 3 1 2 4 5, p3 0 3 1 4 2 5, p3 0 3 1 5 2 4,
     p3 0 4 1 2 3 5, p3 0 4 1 3 2 5, p3 0 4 1 5 2 3,
     p3 0 5 1 2 3 4, p3 0 5 1 3 2 4, p3 0 5 1 4 2 3]
  let L : List (FPFInvolution 6) := raw.filterMap mk6
  have hnodup : L.Nodup := by decide
  have hlen : L.length = 15 := by decide
  have hsumL : (L.map fun τ => (intervalEdges τ).card * ((intervalEdges τ).card - 1)).sum = 44 := by
    decide
  have htoFinset : L.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnodup, hlen]
    have hcard := card_fpfInvolution 3
    simpa [doubleFact] using hcard.symm
  rw [← htoFinset, List.sum_toFinset _ hnodup]
  exact hsumL

/-- Helper: for a fixed 6-element subset `S ⊆ Fin (2 * m)`, the number of pairs `(π, Q₁, Q₂)`
where `Q₁, Q₂ ∈ powersetCard 4 univ`, `IsIntersectingOn4 π Q₁`, `IsIntersectingOn4 π Q₂`,
`(Q₁ ∩ Q₂).card = 2`, and `Q₁ ∪ Q₂ = S` equals `44 * doubleFact (m - 3)`. -/
private theorem card_shared2_for_fixed6 {m : Nat} (S : Finset (Fin (2 * m))) (hS : S.card = 6) :
    (∑ π : FPFInvolution (2 * m),
      ((((Finset.univ : Finset (Fin (2 * m))).powersetCard 4) ×ˢ
        ((Finset.univ : Finset (Fin (2 * m))).powersetCard 4)) |>.filter fun p =>
          IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧
            (p.1 ∩ p.2).card = 2 ∧ p.1 ∪ p.2 = S).card) =
      44 * doubleFact (m - 3) := by
  let eEquiv : Fin 6 ≃ { x : Fin (2 * m) // x ∈ S } :=
    Equiv.ofBijective
      (fun i : Fin 6 => (⟨S.orderEmbOfFin hS i, Finset.orderEmbOfFin_mem _ _ _⟩ :
        { x : Fin (2 * m) // x ∈ S }))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => (S.orderEmbOfFin hS).injective (congrArg Subtype.val h),
         by simp [hS]⟩)
  let e : Fin 6 ≃o { x : Fin (2 * m) // x ∈ S } :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {i j} => by
        show S.orderEmbOfFin hS i ≤ S.orderEmbOfFin hS j ↔ i ≤ j
        exact (S.orderEmbOfFin hS).le_iff_le }
  -- Map each `τ : FPFInvolution 6` to the corresponding `FPFInvOn S`.
  let lift6 : FPFInvolution 6 → FPFInvOn { x : Fin (2 * m) // x ∈ S } := fun τ =>
    ⟨e.toEquiv.symm.trans (τ.perm.trans e.toEquiv),
     ⟨fun x => by
        obtain ⟨i, rfl⟩ := e.toEquiv.surjective x
        simp [τ.invol i],
      fun x h => by
        obtain ⟨i, rfl⟩ := e.toEquiv.surjective x
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h
        exact τ.fpf i (e.toEquiv.injective h)⟩⟩
  -- For any `π`, if `(Q₁, Q₂)` satisfies `IsIntersectingOn4 π` on both and `Q₁ ∪ Q₂ = S`,
  -- then `π` stabilizes `S`, so `π|_S = lift6 τ` for a unique `τ : FPFInvolution 6`.
  have hterm : ∀ π : FPFInvolution (2 * m),
      ((((Finset.univ : Finset (Fin (2 * m))).powersetCard 4) ×ˢ
        ((Finset.univ : Finset (Fin (2 * m))).powersetCard 4)) |>.filter fun p =>
          IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧
            (p.1 ∩ p.2).card = 2 ∧ p.1 ∪ p.2 = S).card =
      ∑ τ : FPFInvolution 6,
        if (∀ x : { x : Fin (2 * m) // x ∈ S }, π.perm x.1 = ((lift6 τ).1 x).1) then
          (intervalEdges τ).card * ((intervalEdges τ).card - 1)
        else 0 := by
    intro π
    by_cases hstabS : ∀ x ∈ S, π.perm x ∈ S
    · -- Construct the unique `τ₀ : FPFInvolution 6` induced by `π` on `S`.
      let τ₀ : FPFInvolution 6 :=
        { perm :=
            { toFun := fun i => e.symm ⟨π.perm (e i).1, hstabS _ (e i).2⟩
              invFun := fun i => e.symm ⟨π.perm (e i).1, hstabS _ (e i).2⟩
              left_inv := fun i => by
                have h1 : (e (e.symm ⟨π.perm (e i).1, hstabS _ (e i).2⟩)).1 = π.perm (e i).1 :=
                  congrArg Subtype.val (e.apply_symm_apply _)
                simp only [h1, π.invol]
                exact e.symm_apply_apply i
              right_inv := fun i => by
                have h1 : (e (e.symm ⟨π.perm (e i).1, hstabS _ (e i).2⟩)).1 = π.perm (e i).1 :=
                  congrArg Subtype.val (e.apply_symm_apply _)
                simp only [h1, π.invol]
                exact e.symm_apply_apply i }
          invol := fun i => by
            simp only [Equiv.coe_fn_mk]
            have h1 : (e (e.symm ⟨π.perm (e i).1, hstabS _ (e i).2⟩)).1 = π.perm (e i).1 :=
              congrArg Subtype.val (e.apply_symm_apply _)
            simp only [h1, π.invol]
            exact e.symm_apply_apply i
          fpf := fun i h => by
            simp only [Equiv.coe_fn_mk] at h
            have h1 := congrArg (fun k => (e k).1) h
            have h2 : (e (e.symm ⟨π.perm (e i).1, hstabS _ (e i).2⟩)).1 = π.perm (e i).1 :=
              congrArg Subtype.val (e.apply_symm_apply _)
            rw [h2] at h1
            exact π.fpf (e i).1 h1 }
      have hmatch : ∀ x : { x : Fin (2 * m) // x ∈ S }, π.perm x.1 = ((lift6 τ₀).1 x).1 := by
        intro x
        obtain ⟨i, rfl⟩ := e.toEquiv.surjective x
        simp only [lift6, τ₀, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
        exact (congrArg Subtype.val (e.apply_symm_apply ⟨π.perm (e i).1, hstabS _ (e i).2⟩)).symm
      rw [Finset.sum_eq_single τ₀]
      · rw [ite_eq_left_iff.mpr fun hc => absurd hmatch hc]
        -- Bijection between distinct pairs `(R₁, R₂)` of `IsIntersectingOn4 τ₀` subsets of `Fin 6`
        -- and `(Q₁, Q₂)` of `IsIntersectingOn4 π` subsets with `|Q₁ ∩ Q₂| = 2, Q₁ ∪ Q₂ = S`.
        let img : Finset (Fin 6) → Finset (Fin (2 * m)) := fun R => R.image fun i => (e i).1
        have himg_inj : Function.Injective img := by
          intro R₁ R₂ h
          ext i
          have hmem : (e i).1 ∈ img R₁ ↔ (e i).1 ∈ img R₂ := by rw [h]
          simp only [img, Finset.mem_image] at hmem
          constructor
          · intro hi
            obtain ⟨j, hj, hje⟩ := hmem.mp ⟨i, hi, rfl⟩
            have : j = i := e.injective (Subtype.ext hje)
            rwa [← this]
          · intro hi
            obtain ⟨j, hj, hje⟩ := hmem.mpr ⟨i, hi, rfl⟩
            have : j = i := e.injective (Subtype.ext hje)
            rwa [← this]
        have himg_card : ∀ R : Finset (Fin 6), (img R).card = R.card := fun R =>
          Finset.card_image_of_injective R fun i j h => e.injective (Subtype.ext h)
        have himg_inter4 : ∀ R : Finset (Fin 6),
            IsIntersectingOn4 τ₀ R ↔ IsIntersectingOn4 π (img R) := by
          intro R
          have hcardR : (img R).card = R.card := himg_card R
          have hord : ∀ (hR : R.card = 4) (i : Fin 4),
              (img R).orderEmbOfFin (hcardR.trans hR) i = (e (R.orderEmbOfFin hR i)).1 := by
            intro hR i
            let g : Fin 4 ↪o Fin (2 * m) :=
              (R.orderEmbOfFin hR).trans (S.orderEmbOfFin hS)
            have hrange : Set.range g = (img R : Set (Fin (2 * m))) := by
              ext x
              simp only [Set.mem_range, Finset.mem_coe, img, Finset.mem_image, g,
                RelEmbedding.coe_trans, Function.comp_apply]
              constructor
              · rintro ⟨j, rfl⟩
                exact ⟨R.orderEmbOfFin hR j, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
              · rintro ⟨y, hy, rfl⟩
                obtain ⟨j, hj⟩ : y ∈ Set.range (R.orderEmbOfFin hR) := by
                  rw [Finset.range_orderEmbOfFin]; exact hy
                exact ⟨j, by rw [hj]; rfl⟩
            have huniq := Finset.orderEmbOfFin_unique (hcardR.trans hR)
              (fun j => by
                have : g j ∈ Set.range g := ⟨j, rfl⟩
                rw [hrange] at this; exact this)
              g.strictMono
            exact (congrFun huniq i).symm
          constructor
          · rintro ⟨hR, hstabR, hne01⟩
            refine ⟨hcardR.trans hR, ?_, ?_⟩
            · intro x hx
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
              have hτi := hstabR i hi
              rw [hmatch (e i)]
              refine Finset.mem_image.mpr ⟨τ₀.perm i, hτi, ?_⟩
              simp [lift6]
            · rw [hord hR 0, hord hR 1, hmatch (e (R.orderEmbOfFin hR 0))]
              intro heq
              have : (e (τ₀.perm (R.orderEmbOfFin hR 0))).1 = (e (R.orderEmbOfFin hR 1)).1 := by
                simpa [lift6] using heq
              exact hne01 (e.injective (Subtype.ext this))
          · rintro ⟨hIR, hstabIR, hne01⟩
            have hR : R.card = 4 := hcardR.symm.trans hIR
            refine ⟨hR, ?_, ?_⟩
            · intro i hi
              have hmem : π.perm (e i).1 ∈ img R := hstabIR _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
              obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hmem
              have hτ : τ₀.perm i = j := by
                apply e.injective; apply Subtype.ext
                have hm := hmatch (e i)
                simp only [lift6, Equiv.trans_apply] at hm
                change π.perm (e i).1 = (e (τ₀.perm (e.symm (e i)))).1 at hm
                rw [OrderIso.symm_apply_apply] at hm
                exact hm.symm.trans hje.symm
              rwa [hτ]
            · intro heq
              apply hne01
              rw [hord hR 0, hord hR 1, hmatch (e (R.orderEmbOfFin hR 0))]
              simp [lift6, heq]
        -- Now relate `(Q₁, Q₂)` to ordered pairs of distinct elements of `inter4(τ₀)`.
        let A := (Finset.univ : Finset (Fin 6)).powersetCard 4 |>.filter (IsIntersectingOn4 τ₀)
        have hA_card : A.card = (intervalEdges τ₀).card := (card_intervalEdges_eq_card_inter4 τ₀).symm
        have hpair_eq :
            ((((Finset.univ : Finset (Fin (2 * m))).powersetCard 4) ×ˢ
              ((Finset.univ : Finset (Fin (2 * m))).powersetCard 4)) |>.filter fun p =>
                IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧
                  (p.1 ∩ p.2).card = 2 ∧ p.1 ∪ p.2 = S) =
            (A.offDiag).image (fun p => (img p.1, img p.2)) := by
          ext ⟨Q₁, Q₂⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, Finset.mem_image, Finset.mem_offDiag, Prod.mk.injEq, A]
          constructor
          · rintro ⟨⟨hQ1, hQ2⟩, hi1, hi2, hinter, hunion⟩
            have hsub1 : Q₁ ⊆ S := hunion ▸ Finset.subset_union_left
            have hsub2 : Q₂ ⊆ S := hunion ▸ Finset.subset_union_right
            let R₁ : Finset (Fin 6) := Finset.univ.filter fun i => (e i).1 ∈ Q₁
            let R₂ : Finset (Fin 6) := Finset.univ.filter fun i => (e i).1 ∈ Q₂
            have h1eq : img R₁ = Q₁ := by
              ext x; simp only [img, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, R₁]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                obtain ⟨i, hi⟩ := e.surjective ⟨x, hsub1 hx⟩
                exact ⟨i, by rw [congrArg Subtype.val hi]; exact hx, congrArg Subtype.val hi⟩
            have h2eq : img R₂ = Q₂ := by
              ext x; simp only [img, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, R₂]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                obtain ⟨i, hi⟩ := e.surjective ⟨x, hsub2 hx⟩
                exact ⟨i, by rw [congrArg Subtype.val hi]; exact hx, congrArg Subtype.val hi⟩
            refine ⟨(R₁, R₂), ⟨⟨(himg_card R₁).symm.trans (h1eq.symm ▸ hQ1),
                (himg_inter4 R₁).mpr (h1eq.symm ▸ hi1)⟩,
              ⟨(himg_card R₂).symm.trans (h2eq.symm ▸ hQ2),
                (himg_inter4 R₂).mpr (h2eq.symm ▸ hi2)⟩, ?_⟩, h1eq, h2eq⟩
            intro hR
            dsimp only at hR
            have : Q₁ = Q₂ := by rw [← h1eq, ← h2eq, hR]
            subst this; rw [Finset.inter_self, hQ1] at hinter; omega
          · rintro ⟨⟨R₁, R₂⟩, ⟨⟨hR1, hi1⟩, ⟨hR2, hi2⟩, hne⟩, rfl, rfl⟩
            dsimp only at hR1 hR2 hne
            have hQ1 : (img R₁).card = 4 := (himg_card R₁).trans hR1
            have hQ2 : (img R₂).card = 4 := (himg_card R₂).trans hR2
            -- On `Fin 6`, two distinct 4-subsets `R₁ ≠ R₂` stabilized by `τ₀` have `|R₁ ∩ R₂| = 2`
            -- and `R₁ ∪ R₂ = univ` (each is a union of 2 of the 3 `τ₀`-orbits!).
            have hR_inter_even : (R₁ ∩ R₂).card = 2 ∧ R₁ ∪ R₂ = Finset.univ := by
              have hle6 : (R₁ ∪ R₂).card ≤ 6 := by
                have := (R₁ ∪ R₂).card_le_univ; simpa using this
              have hge5 : 5 ≤ (R₁ ∪ R₂).card := by
                have hlt : ¬ R₁ ⊆ R₂ := fun hsub =>
                  hne (Finset.eq_of_subset_of_card_le hsub (by rw [hR1, hR2]))
                obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp hlt
                have hcard_lt : R₂.card < (R₁ ∪ R₂).card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.subset_union_right, fun h => hx2 (h ▸ Finset.mem_union_left R₂ hx1)⟩)
                omega
              have h6 : (R₁ ∪ R₂).card = 6 := by
                by_contra hne6
                have h5 : (R₁ ∪ R₂).card = 5 := by omega
                have hcompl : ((R₁ ∪ R₂)ᶜ).card = 1 := by
                  rw [Finset.card_compl, Fintype.card_fin, h5]
                obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl
                have hz_not : z ∉ R₁ ∪ R₂ := by
                  have : z ∈ (R₁ ∪ R₂)ᶜ := by rw [hz]; exact Finset.mem_singleton_self z
                  exact Finset.mem_compl.mp this
                have hτz_not : τ₀.perm z ∉ R₁ ∪ R₂ := by
                  intro hm
                  rcases Finset.mem_union.mp hm with h1' | h2'
                  · have := hi1.2.1 _ h1'; rw [τ₀.invol] at this
                    exact hz_not (Finset.mem_union_left R₂ this)
                  · have := hi2.2.1 _ h2'; rw [τ₀.invol] at this
                    exact hz_not (Finset.mem_union_right R₁ this)
                have hτz_mem : τ₀.perm z ∈ (R₁ ∪ R₂)ᶜ := Finset.mem_compl.mpr hτz_not
                rw [hz, Finset.mem_singleton] at hτz_mem
                exact τ₀.fpf z hτz_mem
              have huniv : R₁ ∪ R₂ = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h6)
              have hi_card := Finset.card_union_add_card_inter R₁ R₂
              rw [hR1, hR2, h6] at hi_card
              exact ⟨by omega, huniv⟩
            have himg_union : img R₁ ∪ img R₂ = S := by
              rw [← Finset.image_union, hR_inter_even.2]
              ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩; exact (e i).2
              · intro hx
                obtain ⟨i, hi⟩ := e.toEquiv.surjective ⟨x, hx⟩
                exact ⟨i, congrArg Subtype.val hi⟩
            have himg_inter : (img R₁ ∩ img R₂).card = 2 := by
              have h := Finset.card_union_add_card_inter (img R₁) (img R₂)
              rw [hQ1, hQ2, himg_union, hS] at h
              omega
            exact ⟨⟨hQ1, hQ2⟩, (himg_inter4 R₁).mp hi1, (himg_inter4 R₂).mp hi2,
              himg_inter, himg_union⟩
        rw [hpair_eq, Finset.card_image_of_injective _ fun p q h =>
          Prod.ext (himg_inj (Prod.mk.inj h).1) (himg_inj (Prod.mk.inj h).2),
          Finset.offDiag_card, hA_card]
        cases hc : (intervalEdges τ₀).card with
        | zero => simp
        | succ r =>
            have hsub : (r + 1) * (r + 1) - (r + 1) = (r + 1) * r := by
              have hmul : (r + 1) * (r + 1) = (r + 1) * r + (r + 1) := by ring
              omega
            simpa only [Nat.add_sub_cancel] using hsub
      · intro τ _ hne
        have hnot : ¬ (∀ x : { x : Fin (2 * m) // x ∈ S }, π.perm x.1 = ((lift6 τ).1 x).1) := by
          intro hτ
          apply hne
          apply FPFInvolution.ext
          ext i
          have h1 := hmatch (e i)
          have h2 := hτ (e i)
          have heq := h1.symm.trans h2
          simp only [lift6, Equiv.trans_apply] at heq
          change (e (τ₀.perm (e.symm (e i)))).1 = (e (τ.perm (e.symm (e i)))).1 at heq
          rw [OrderIso.symm_apply_apply] at heq
          exact congrArg Fin.val (e.injective (Subtype.ext heq)).symm
        exact ite_eq_right_iff.mpr fun hc => absurd hc hnot
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · -- If `π` does not stabilize `S`, both sides are `0`.
      have hLHS :
          ((((Finset.univ : Finset (Fin (2 * m))).powersetCard 4) ×ˢ
            ((Finset.univ : Finset (Fin (2 * m))).powersetCard 4)) |>.filter fun p =>
              IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧
                (p.1 ∩ p.2).card = 2 ∧ p.1 ∪ p.2 = S).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨Q₁, Q₂⟩ _ ⟨hi1, hi2, _, hunion⟩
        apply hstabS
        intro x hx
        rw [← hunion, Finset.mem_union] at hx ⊢
        rcases hx with h1 | h2
        · left; exact hi1.2.1 x h1
        · right; exact hi2.2.1 x h2
      rw [hLHS]
      symm
      apply Finset.sum_eq_zero
      intro τ _
      have hnot : ¬ (∀ x : { x : Fin (2 * m) // x ∈ S }, π.perm x.1 = ((lift6 τ).1 x).1) := by
        intro hτ
        apply hstabS
        intro x hx
        rw [hτ ⟨x, hx⟩]
        exact ((lift6 τ).1 ⟨x, hx⟩).2
      exact ite_eq_right_iff.mpr fun hc => absurd hc hnot
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ τ : FPFInvolution 6,
      (∑ π : FPFInvolution (2 * m),
        if (∀ x : { x : Fin (2 * m) // x ∈ S }, π.perm x.1 = ((lift6 τ).1 x).1) then
          (intervalEdges τ).card * ((intervalEdges τ).card - 1)
        else 0) =
      ((intervalEdges τ).card * ((intervalEdges τ).card - 1)) * doubleFact (m - 3) := by
    intro τ
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      card_fpfInvolution_extending S (by omega : S.card = 2 * 3) (lift6 τ), mul_comm]
  simp_rw [hinner]
  rw [← Finset.sum_mul, fpf6_ordered_edge_pairs_sum]

/-- Helper: for fixed disjoint 4-element subsets `Q₁, Q₂ ⊆ Fin (2 * m)`, exactly
`4 * doubleFact (m - 4)` involutions `π` satisfy `IsIntersectingOn4 π Q₁ ∧ IsIntersectingOn4 π Q₂`. -/
private theorem card_disjoint4_for_fixed {m : Nat} (Q₁ Q₂ : Finset (Fin (2 * m)))
    (h1 : Q₁.card = 4) (h2 : Q₂.card = 4) (hdisj : Disjoint Q₁ Q₂) :
    (Finset.univ.filter fun π : FPFInvolution (2 * m) =>
      IsIntersectingOn4 π Q₁ ∧ IsIntersectingOn4 π Q₂).card =
      4 * doubleFact (m - 4) := by
  let e1 : Fin 4 ≃ { x : Fin (2 * m) // x ∈ Q₁ } :=
    Equiv.ofBijective
      (fun i : Fin 4 => (⟨Q₁.orderEmbOfFin h1 i, Finset.orderEmbOfFin_mem _ _ _⟩ :
        { x : Fin (2 * m) // x ∈ Q₁ }))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => (Q₁.orderEmbOfFin h1).injective (congrArg Subtype.val h),
         by simp [h1]⟩)
  let e2 : Fin 4 ≃ { x : Fin (2 * m) // x ∈ Q₂ } :=
    Equiv.ofBijective
      (fun i : Fin 4 => (⟨Q₂.orderEmbOfFin h2 i, Finset.orderEmbOfFin_mem _ _ _⟩ :
        { x : Fin (2 * m) // x ∈ Q₂ }))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => (Q₂.orderEmbOfFin h2).injective (congrArg Subtype.val h),
         by simp [h2]⟩)
  let match4 (b : Bool) : Equiv.Perm (Fin 4) :=
    if b then Equiv.swap 0 3 * Equiv.swap 1 2 else Equiv.swap 0 2 * Equiv.swap 1 3
  have hm4_invol : ∀ b i, match4 b (match4 b i) = i := by decide
  have hm4_fpf : ∀ b i, match4 b i ≠ i := by decide
  have hQ12_card : (Q₁ ∪ Q₂).card = 2 * 4 := by
    rw [Finset.card_union_of_disjoint hdisj, h1, h2]
  let mk8 : Bool × Bool → FPFInvOn { x : Fin (2 * m) // x ∈ Q₁ ∪ Q₂ } := fun bb =>
    ⟨{ toFun := fun x =>
        if hx : x.1 ∈ Q₁ then
          ⟨(e1 (match4 bb.1 (e1.symm ⟨x.1, hx⟩))).1,
            Finset.mem_union_left Q₂ (e1 _).2⟩
        else
          have hx2 : x.1 ∈ Q₂ := (Finset.mem_union.mp x.2).resolve_left hx
          ⟨(e2 (match4 bb.2 (e2.symm ⟨x.1, hx2⟩))).1,
            Finset.mem_union_right Q₁ (e2 _).2⟩
       invFun := fun x =>
        if hx : x.1 ∈ Q₁ then
          ⟨(e1 (match4 bb.1 (e1.symm ⟨x.1, hx⟩))).1,
            Finset.mem_union_left Q₂ (e1 _).2⟩
        else
          have hx2 : x.1 ∈ Q₂ := (Finset.mem_union.mp x.2).resolve_left hx
          ⟨(e2 (match4 bb.2 (e2.symm ⟨x.1, hx2⟩))).1,
            Finset.mem_union_right Q₁ (e2 _).2⟩
       left_inv := fun x => by
         apply Subtype.ext
         by_cases hx : x.1 ∈ Q₁
         · simp only [hx, ↓reduceDIte, (e1 _).2, Subtype.coe_eta, Equiv.symm_apply_apply, hm4_invol]
           exact congrArg Subtype.val (e1.apply_symm_apply ⟨x.1, hx⟩)
         · have hx2 : x.1 ∈ Q₂ := (Finset.mem_union.mp x.2).resolve_left hx
           have hnot1 : (e2 (match4 bb.2 (e2.symm ⟨x.1, hx2⟩))).1 ∉ Q₁ :=
             Finset.disjoint_right.mp hdisj (e2 _).2
           simp only [hx, hnot1, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, hm4_invol]
           exact congrArg Subtype.val (e2.apply_symm_apply ⟨x.1, hx2⟩)
       right_inv := fun x => by
         apply Subtype.ext
         by_cases hx : x.1 ∈ Q₁
         · simp only [hx, ↓reduceDIte, (e1 _).2, Subtype.coe_eta, Equiv.symm_apply_apply, hm4_invol]
           exact congrArg Subtype.val (e1.apply_symm_apply ⟨x.1, hx⟩)
         · have hx2 : x.1 ∈ Q₂ := (Finset.mem_union.mp x.2).resolve_left hx
           have hnot1 : (e2 (match4 bb.2 (e2.symm ⟨x.1, hx2⟩))).1 ∉ Q₁ :=
             Finset.disjoint_right.mp hdisj (e2 _).2
           simp only [hx, hnot1, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, hm4_invol]
           exact congrArg Subtype.val (e2.apply_symm_apply ⟨x.1, hx2⟩) },
     ⟨fun x => by
        apply Subtype.ext
        by_cases hx : x.1 ∈ Q₁
        · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, (e1 _).2, Subtype.coe_eta,
            Equiv.symm_apply_apply, hm4_invol]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨x.1, hx⟩)
        · have hx2 : x.1 ∈ Q₂ := (Finset.mem_union.mp x.2).resolve_left hx
          have hnot1 : (e2 (match4 bb.2 (e2.symm ⟨x.1, hx2⟩))).1 ∉ Q₁ :=
            Finset.disjoint_right.mp hdisj (e2 _).2
          simp only [Equiv.coe_fn_mk, hx, hnot1, ↓reduceDIte, Subtype.coe_eta,
            Equiv.symm_apply_apply, hm4_invol]
          exact congrArg Subtype.val (e2.apply_symm_apply ⟨x.1, hx2⟩),
      fun x h => by
        have hv := congrArg Subtype.val h
        by_cases hx : x.1 ∈ Q₁
        · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte] at hv
          have : match4 bb.1 (e1.symm ⟨x.1, hx⟩) = e1.symm ⟨x.1, hx⟩ :=
            e1.injective (Subtype.ext (hv.trans (congrArg Subtype.val (e1.apply_symm_apply ⟨x.1, hx⟩)).symm))
          exact hm4_fpf bb.1 _ this
        · have hx2 : x.1 ∈ Q₂ := (Finset.mem_union.mp x.2).resolve_left hx
          simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte] at hv
          have : match4 bb.2 (e2.symm ⟨x.1, hx2⟩) = e2.symm ⟨x.1, hx2⟩ :=
            e2.injective (Subtype.ext (hv.trans (congrArg Subtype.val (e2.apply_symm_apply ⟨x.1, hx2⟩)).symm))
          exact hm4_fpf bb.2 _ this⟩⟩
  let fiber : Bool × Bool → Finset (FPFInvolution (2 * m)) := fun bb =>
    Finset.univ.filter fun π =>
      ∀ x : { x : Fin (2 * m) // x ∈ Q₁ ∪ Q₂ }, π.perm x.1 = ((mk8 bb).1 x).1
  have hbi :
      (Finset.univ.filter fun π : FPFInvolution (2 * m) =>
        IsIntersectingOn4 π Q₁ ∧ IsIntersectingOn4 π Q₂) =
      (Finset.univ : Finset (Bool × Bool)).biUnion fiber := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    constructor
    · rintro ⟨⟨_, hstab1, hne1⟩, ⟨_, hstab2, hne2⟩⟩
      -- Determine which of the two intersecting matchings `π` induces on `Q₁` and `Q₂`.
      have hchar : ∀ (Q : Finset (Fin (2 * m))) (hQ : Q.card = 4)
          (e : Fin 4 ≃ { x : Fin (2 * m) // x ∈ Q })
          (he : ∀ i, (e i).1 = Q.orderEmbOfFin hQ i)
          (_hstab : ∀ x ∈ Q, π.perm x ∈ Q)
          (_hne : π.perm (Q.orderEmbOfFin hQ 0) ≠ Q.orderEmbOfFin hQ 1),
          ∃ b : Bool, ∀ x : { x : Fin (2 * m) // x ∈ Q },
            π.perm x.1 = (e (match4 b (e.symm x))).1 := by
        intro Q hQ e he hstab hne
        obtain ⟨j, hj⟩ := e.surjective ⟨π.perm (e 0).1, hstab _ (e 0).2⟩
        have hj_eq : π.perm (e 0).1 = (e j).1 := (congrArg Subtype.val hj).symm
        have hj0 : j ≠ 0 := fun hz => by rw [hz] at hj_eq; exact π.fpf _ hj_eq
        have hj1 : j ≠ 1 := fun h1' => by
          rw [h1', he 1, he 0] at hj_eq
          exact hne hj_eq
        fin_cases j
        · exact absurd rfl hj0
        · exact absurd rfl hj1
        · refine ⟨false, ?_⟩
          change π.perm (e 0).1 = (e 2).1 at hj_eq
          have h20 : π.perm (e 2).1 = (e 0).1 := by rw [← hj_eq, π.invol]
          obtain ⟨k, hk⟩ := e.surjective ⟨π.perm (e 1).1, hstab _ (e 1).2⟩
          have hk_eq : π.perm (e 1).1 = (e k).1 := (congrArg Subtype.val hk).symm
          have hk3 : k = 3 := by
            fin_cases k
            · exfalso; exact (by decide : (1 : Fin 4) ≠ 2) (e.injective (Subtype.ext
                (π.perm.injective (hk_eq.trans h20.symm))))
            · exfalso; exact π.fpf _ hk_eq
            · exfalso; exact (by decide : (1 : Fin 4) ≠ 0) (e.injective (Subtype.ext
                (π.perm.injective (hk_eq.trans hj_eq.symm))))
            · rfl
          subst hk3
          have h31 : π.perm (e 3).1 = (e 1).1 := by rw [← hk_eq, π.invol]
          intro x; obtain ⟨i, rfl⟩ := e.surjective x
          fin_cases i <;> simpa [match4]
        · refine ⟨true, ?_⟩
          change π.perm (e 0).1 = (e 3).1 at hj_eq
          have h30 : π.perm (e 3).1 = (e 0).1 := by rw [← hj_eq, π.invol]
          obtain ⟨k, hk⟩ := e.surjective ⟨π.perm (e 1).1, hstab _ (e 1).2⟩
          have hk_eq : π.perm (e 1).1 = (e k).1 := (congrArg Subtype.val hk).symm
          have hk2 : k = 2 := by
            fin_cases k
            · exfalso; exact (by decide : (1 : Fin 4) ≠ 3) (e.injective (Subtype.ext
                (π.perm.injective (hk_eq.trans h30.symm))))
            · exfalso; exact π.fpf _ hk_eq
            · rfl
            · exfalso; exact (by decide : (1 : Fin 4) ≠ 0) (e.injective (Subtype.ext
                (π.perm.injective (hk_eq.trans hj_eq.symm))))
          subst hk2
          have h21 : π.perm (e 2).1 = (e 1).1 := by rw [← hk_eq, π.invol]
          intro x; obtain ⟨i, rfl⟩ := e.surjective x
          fin_cases i <;> simpa [match4]
      obtain ⟨b₁, hb1⟩ := hchar Q₁ h1 e1 (fun _ => rfl) hstab1 hne1
      obtain ⟨b₂, hb2⟩ := hchar Q₂ h2 e2 (fun _ => rfl) hstab2 hne2
      refine ⟨(b₁, b₂), fun x => ?_⟩
      by_cases hx : x.1 ∈ Q₁
      · simp only [mk8, Equiv.coe_fn_mk, hx, ↓reduceDIte]; exact hb1 ⟨x.1, hx⟩
      · have hx2 : x.1 ∈ Q₂ := (Finset.mem_union.mp x.2).resolve_left hx
        simp only [mk8, Equiv.coe_fn_mk, hx, ↓reduceDIte]; exact hb2 ⟨x.1, hx2⟩
    · rintro ⟨⟨b₁, b₂⟩, hfib⟩
      refine ⟨⟨h1, fun x hx => ?_, ?_⟩, ⟨h2, fun x hx => ?_, ?_⟩⟩
      · have h := hfib ⟨x, Finset.mem_union_left Q₂ hx⟩
        simp only [mk8, Equiv.coe_fn_mk, hx, ↓reduceDIte] at h
        rw [h]; exact (e1 _).2
      · have h := hfib ⟨(e1 0).1, Finset.mem_union_left Q₂ (e1 0).2⟩
        simp only [mk8, Equiv.coe_fn_mk, (e1 0).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.symm_apply_apply] at h
        change π.perm (e1 0).1 ≠ (e1 1).1
        rw [h]
        intro heq
        have hi := e1.injective (Subtype.ext heq)
        cases b₁ <;> exact absurd hi (by decide)
      · have hxnot : x ∉ Q₁ := Finset.disjoint_right.mp hdisj hx
        have h := hfib ⟨x, Finset.mem_union_right Q₁ hx⟩
        simp only [mk8, Equiv.coe_fn_mk, hxnot, ↓reduceDIte] at h
        rw [h]; exact (e2 _).2
      · have hxnot : (e2 0).1 ∉ Q₁ := Finset.disjoint_right.mp hdisj (e2 0).2
        have h := hfib ⟨(e2 0).1, Finset.mem_union_right Q₁ (e2 0).2⟩
        simp only [mk8, Equiv.coe_fn_mk, hxnot, ↓reduceDIte, Subtype.coe_eta,
          Equiv.symm_apply_apply] at h
        change π.perm (e2 0).1 ≠ (e2 1).1
        rw [h]
        intro heq
        have hi := e2.injective (Subtype.ext heq)
        cases b₂ <;> exact absurd hi (by decide)
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ bb : Bool × Bool, (fiber bb).card = doubleFact (m - 4) := fun bb =>
      card_fpfInvolution_extending (Q₁ ∪ Q₂) hQ12_card (mk8 bb)
    simp_rw [hterm]
    simp
  · intro bb₁ _ bb₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1' h2'
    apply hne
    have h1f := (Finset.mem_filter.mp h1').2
    have h2f := (Finset.mem_filter.mp h2').2
    have hb1 : bb₁.1 = bb₂.1 := by
      have p1 := h1f ⟨(e1 0).1, Finset.mem_union_left Q₂ (e1 0).2⟩
      have p2 := h2f ⟨(e1 0).1, Finset.mem_union_left Q₂ (e1 0).2⟩
      have heq := p1.symm.trans p2
      simp only [mk8, Equiv.coe_fn_mk, (e1 0).2, ↓reduceDIte, Subtype.coe_eta,
        Equiv.symm_apply_apply] at heq
      have hi := e1.injective (Subtype.ext heq)
      cases b1 : bb₁.1 <;> cases b2 : bb₂.1 <;>
        simp only [b1, b2, match4, ↓reduceIte, Bool.false_eq_true] at hi ⊢
      all_goals first | rfl | exact absurd hi (by decide)
    have hb2 : bb₁.2 = bb₂.2 := by
      have hnot : (e2 0).1 ∉ Q₁ := Finset.disjoint_right.mp hdisj (e2 0).2
      have p1 := h1f ⟨(e2 0).1, Finset.mem_union_right Q₁ (e2 0).2⟩
      have p2 := h2f ⟨(e2 0).1, Finset.mem_union_right Q₁ (e2 0).2⟩
      have heq := p1.symm.trans p2
      simp only [mk8, Equiv.coe_fn_mk, hnot, ↓reduceDIte, Subtype.coe_eta,
        Equiv.symm_apply_apply] at heq
      have hi := e2.injective (Subtype.ext heq)
      cases b1 : bb₁.2 <;> cases b2 : bb₂.2 <;>
        simp only [b1, b2, match4, ↓reduceIte, Bool.false_eq_true] at hi ⊢
      all_goals first | rfl | exact absurd hi (by decide)
    exact Prod.ext hb1 hb2

/-- Helper: pure-`ℕ` binomial identity for the 6-subset case of Scheinerman's second moment. -/
private theorem nat_choose6_doubleFact (m : Nat) (hm : 3 ≤ m) :
    45 * (Nat.choose (2 * m) 6 * (44 * doubleFact (m - 3))) =
      22 * m * (m - 1) * (m - 2) * doubleFact m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hsub : r + 3 - 3 = r := by omega
  have hdf : doubleFact (r + 3) = (2 * r + 5) * (2 * r + 3) * (2 * r + 1) * doubleFact r := by
    simp [doubleFact]; ring
  rw [hsub, hdf]
  have hch : 720 * Nat.choose (2 * (r + 3)) 6 =
      (2 * r + 6) * (2 * r + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) := by
    have h6 := Nat.descFactorial_eq_factorial_mul_choose (2 * (r + 3)) 6
    have hfac : Nat.factorial 6 = 720 := by decide
    have hdesc : Nat.descFactorial (2 * (r + 3)) 6 =
        (2 * r + 6) * (2 * r + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      have hs1 : 2 * (r + 3) - 1 = 2 * r + 5 := by omega
      have hs2 : 2 * (r + 3) - 2 = 2 * r + 4 := by omega
      have hs3 : 2 * (r + 3) - 3 = 2 * r + 3 := by omega
      have hs4 : 2 * (r + 3) - 4 = 2 * r + 2 := by omega
      have hs5 : 2 * (r + 3) - 5 = 2 * r + 1 := by omega
      rw [hs1, hs2, hs3, hs4, hs5]; ring
    rw [hfac] at h6; linarith
  have hmul : 4 * (45 * (Nat.choose (2 * (r + 3)) 6 * (44 * doubleFact r))) =
      4 * (22 * (r + 3) * (r + 3 - 1) * (r + 3 - 2) *
        ((2 * r + 5) * (2 * r + 3) * (2 * r + 1) * doubleFact r)) := by
    have h1 : 4 * (45 * (Nat.choose (2 * (r + 3)) 6 * (44 * doubleFact r))) =
        11 * (720 * Nat.choose (2 * (r + 3)) 6) * doubleFact r := by ring
    rw [h1, hch]
    have hs1 : r + 3 - 1 = r + 2 := by omega
    have hs2 : r + 3 - 2 = r + 1 := by omega
    rw [hs1, hs2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) hmul

/-- Helper: pure-`ℕ` binomial identity for the disjoint-8-subset case of Scheinerman's second moment. -/
private theorem nat_choose44_doubleFact (m : Nat) (hm : 4 ≤ m) :
    45 * (Nat.choose (2 * m) 4 * Nat.choose (2 * m - 4) 4 * (4 * doubleFact (m - 4))) =
      5 * m * (m - 1) * (m - 2) * (m - 3) * doubleFact m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 4 := ⟨m - 4, by omega⟩
  have hsub : r + 4 - 4 = r := by omega
  have hdf : doubleFact (r + 4) =
      (2 * r + 7) * (2 * r + 5) * (2 * r + 3) * (2 * r + 1) * doubleFact r := by
    simp [doubleFact]; ring
  rw [hsub, hdf]
  have hch1 : 24 * Nat.choose (2 * (r + 4)) 4 =
      (2 * r + 8) * (2 * r + 7) * (2 * r + 6) * (2 * r + 5) := by
    have h4 := Nat.descFactorial_eq_factorial_mul_choose (2 * (r + 4)) 4
    have hfac : Nat.factorial 4 = 24 := by decide
    have hdesc : Nat.descFactorial (2 * (r + 4)) 4 =
        (2 * r + 8) * (2 * r + 7) * (2 * r + 6) * (2 * r + 5) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      have hs1 : 2 * (r + 4) - 1 = 2 * r + 7 := by omega
      have hs2 : 2 * (r + 4) - 2 = 2 * r + 6 := by omega
      have hs3 : 2 * (r + 4) - 3 = 2 * r + 5 := by omega
      rw [hs1, hs2, hs3]; ring
    rw [hfac] at h4; linarith
  have hch2 : 24 * Nat.choose (2 * (r + 4) - 4) 4 =
      (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) := by
    have hsub4 : 2 * (r + 4) - 4 = 2 * r + 4 := by omega
    rw [hsub4]
    have h4 := Nat.descFactorial_eq_factorial_mul_choose (2 * r + 4) 4
    have hfac : Nat.factorial 4 = 24 := by decide
    have hdesc : Nat.descFactorial (2 * r + 4) 4 =
        (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      have hs1 : 2 * r + 4 - 1 = 2 * r + 3 := by omega
      have hs2 : 2 * r + 4 - 2 = 2 * r + 2 := by omega
      have hs3 : 2 * r + 4 - 3 = 2 * r + 1 := by omega
      rw [hs1, hs2, hs3]; ring
    rw [hfac] at h4; linarith
  have hmul : 16 * (45 * (Nat.choose (2 * (r + 4)) 4 * Nat.choose (2 * (r + 4) - 4) 4 *
        (4 * doubleFact r))) =
      16 * (5 * (r + 4) * (r + 4 - 1) * (r + 4 - 2) * (r + 4 - 3) *
        ((2 * r + 7) * (2 * r + 5) * (2 * r + 3) * (2 * r + 1) * doubleFact r)) := by
    have h1 : 16 * (45 * (Nat.choose (2 * (r + 4)) 4 * Nat.choose (2 * (r + 4) - 4) 4 *
          (4 * doubleFact r))) =
        5 * (24 * Nat.choose (2 * (r + 4)) 4) * (24 * Nat.choose (2 * (r + 4) - 4) 4) *
          doubleFact r := by ring
    rw [h1, hch1, hch2]
    have hs1 : r + 4 - 1 = r + 3 := by omega
    have hs2 : r + 4 - 2 = r + 2 := by omega
    have hs3 : r + 4 - 3 = r + 1 := by omega
    rw [hs1, hs2, hs3]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 16) hmul

/-- **Inline Scheinerman Second Moment (`scheinerman_second_moment`):**
Over all `(2m - 1)!!` fixed-point-free involutions on `Fin (2 * m)`,
`45 * ∑ π, |E(H_π)|^2 = m * (m - 1) * (5 * m^2 - 3 * m + 1) * (2m - 1)!!`. -/
theorem scheinerman_second_moment (m : Nat) :
    45 * ∑ π : FPFInvolution (2 * m), (intervalEdges π).card ^ 2 =
      m * (m - 1) * (5 * m ^ 2 - 3 * m + 1) * doubleFact m := by
  let P4 := (Finset.univ : Finset (Fin (2 * m))).powersetCard 4
  -- For each `π`, split `|inter4 π|^2` by `(Q₁ ∩ Q₂).card ∈ {4, 2, 0}`.
  have hsplit_pi : ∀ π : FPFInvolution (2 * m),
      (intervalEdges π).card ^ 2 =
      (P4.filter (IsIntersectingOn4 π)).card +
      ((P4 ×ˢ P4).filter fun p =>
        IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ (p.1 ∩ p.2).card = 2).card +
      ((P4 ×ˢ P4).filter fun p =>
        IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ Disjoint p.1 p.2).card := by
    intro π
    rw [card_intervalEdges_eq_card_inter4, sq, ← Finset.card_product]
    let A := P4.filter (IsIntersectingOn4 π)
    let C4 := (P4 ×ˢ P4).filter fun p =>
      IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ p.1 = p.2
    let C2 := (P4 ×ˢ P4).filter fun p =>
      IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ (p.1 ∩ p.2).card = 2
    let C0 := (P4 ×ˢ P4).filter fun p =>
      IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ Disjoint p.1 p.2
    have hC4_card : C4.card = A.card := by
      have heq : C4 = A.image fun Q => (Q, Q) := by
        ext ⟨Q₁, Q₂⟩
        simp only [C4, A, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hi1, _, rfl⟩; exact ⟨Q₁, ⟨h1, hi1⟩, rfl, rfl⟩
        · rintro ⟨Q, ⟨hQ, hi⟩, rfl, rfl⟩; exact ⟨⟨hQ, hQ⟩, hi, hi, rfl⟩
      rw [heq, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
    have hdisj42 : Disjoint C4 C2 := by
      rw [Finset.disjoint_left]
      rintro ⟨Q₁, Q₂⟩ h4 h2
      simp only [C4, C2, Finset.mem_filter, Finset.mem_product] at h4 h2
      have hcard := (Finset.mem_powersetCard.mp h4.1.1).2
      rw [h4.2.2.2, Finset.inter_self] at h2
      have hcard2 := (Finset.mem_powersetCard.mp h2.1.2).2
      omega
    have hdisj420 : Disjoint (C4 ∪ C2) C0 := by
      rw [Finset.disjoint_left]
      rintro ⟨Q₁, Q₂⟩ h42 h0
      simp only [C4, C2, C0, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at h42 h0
      have h0c : (Q₁ ∩ Q₂).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp h0.2.2.2)
      rcases h42 with h4 | h2
      · rw [h4.2.2.2, Finset.inter_self] at h0c
        have hcard := (Finset.mem_powersetCard.mp h4.1.2).2
        omega
      · omega
    have hunion : A ×ˢ A = (C4 ∪ C2) ∪ C0 := by
      ext ⟨Q₁, Q₂⟩
      simp only [A, C4, C2, C0, Finset.mem_product, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, hi1⟩, ⟨h2, hi2⟩⟩
        have hcard1 := (Finset.mem_powersetCard.mp h1).2
        have hcard2 := (Finset.mem_powersetCard.mp h2).2
        -- `Q₁ ∩ Q₂` is stabilized by the FPF involution `π`, hence has even cardinality `∈ {0, 2, 4}`!
        have heven : Even (Q₁ ∩ Q₂).card := by
          have hstab : ∀ x ∈ Q₁ ∩ Q₂, π.perm x ∈ Q₁ ∩ Q₂ := fun x hx =>
            Finset.mem_inter.mpr ⟨hi1.2.1 x (Finset.mem_inter.mp hx).1,
              hi2.2.1 x (Finset.mem_inter.mp hx).2⟩
          let L := (Q₁ ∩ Q₂).filter fun x => x.val < (π.perm x).val
          have hLd : Disjoint L (L.image π.perm) := by
            rw [Finset.disjoint_left]
            intro a ha hb
            obtain ⟨b, hb', hba⟩ := Finset.mem_image.mp hb
            have ha' := (Finset.mem_filter.mp ha).2
            have hb'' := (Finset.mem_filter.mp hb').2
            have : π.perm a = b := by rw [← hba, π.invol b]
            rw [this] at ha'; rw [hba] at hb''; omega
          have hLu : L ∪ L.image π.perm = Q₁ ∩ Q₂ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, L]
            constructor
            · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
              · exact hx
              · exact hstab y hy
            · intro hx
              have hne : x.val ≠ (π.perm x).val := fun h => π.fpf x (Fin.ext h).symm
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · left; exact ⟨hx, hlt⟩
              · right; exact ⟨π.perm x, ⟨hstab x hx, by rw [π.invol x]; exact hgt⟩, π.invol x⟩
          have hc := congrArg Finset.card hLu
          rw [Finset.card_union_of_disjoint hLd, Finset.card_image_of_injective _ π.perm.injective] at hc
          exact ⟨L.card, hc.symm⟩
        have hle4 : (Q₁ ∩ Q₂).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hcard1)
        obtain ⟨k, hk⟩ := heven
        have hk2 : k ≤ 2 := by omega
        interval_cases k
        · right
          refine ⟨⟨h1, h2⟩, hi1, hi2, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hk)⟩
        · left; right
          exact ⟨⟨h1, h2⟩, hi1, hi2, hk⟩
        · left; left
          have hsub : Q₁ ⊆ Q₂ := by
            have heq1 : Q₁ ∩ Q₂ = Q₁ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            rw [← heq1]; exact Finset.inter_subset_right
          exact ⟨⟨h1, h2⟩, hi1, hi2, Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2])⟩
      · rintro ((⟨⟨h1, h2⟩, hi1, hi2, _⟩ | ⟨⟨h1, h2⟩, hi1, hi2, _⟩) | ⟨⟨h1, h2⟩, hi1, hi2, _⟩) <;>
          exact ⟨⟨h1, hi1⟩, ⟨h2, hi2⟩⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj420, Finset.card_union_of_disjoint hdisj42, hC4_card]
  simp_rw [hsplit_pi, Finset.sum_add_distrib]
  -- Evaluate each of the 3 sums!
  have hS1 :
      45 * ∑ π : FPFInvolution (2 * m), (P4.filter (IsIntersectingOn4 π)).card =
        15 * (m * (m - 1) * doubleFact m) := by
    have h1 := scheinerman_first_moment m
    simp_rw [card_intervalEdges_eq_card_inter4] at h1
    change 3 * ∑ π : FPFInvolution (2 * m), (P4.filter (IsIntersectingOn4 π)).card = _ at h1
    linarith
  have hS2 :
      45 * ∑ π : FPFInvolution (2 * m),
        ((P4 ×ˢ P4).filter fun p =>
          IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ (p.1 ∩ p.2).card = 2).card =
        22 * m * (m - 1) * (m - 2) * doubleFact m := by
    let P6 := (Finset.univ : Finset (Fin (2 * m))).powersetCard 6
    have hpart6 : ∀ π : FPFInvolution (2 * m),
        ((P4 ×ˢ P4).filter fun p =>
          IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ (p.1 ∩ p.2).card = 2).card =
        ∑ S ∈ P6,
          ((P4 ×ˢ P4).filter fun p =>
            IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧
              (p.1 ∩ p.2).card = 2 ∧ p.1 ∪ p.2 = S).card := by
      intro π
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨Q₁, Q₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, P6,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, hi1, hi2, hinter⟩
          have hc1 := (Finset.mem_powersetCard.mp h1).2
          have hc2 := (Finset.mem_powersetCard.mp h2).2
          have hu : (Q₁ ∪ Q₂).card = 6 := by
            have := Finset.card_union_add_card_inter Q₁ Q₂; omega
          exact ⟨Q₁ ∪ Q₂, hu, ⟨h1, h2⟩, hi1, hi2, hinter, rfl⟩
        · rintro ⟨_, _, ⟨h1, h2⟩, hi1, hi2, hinter, _⟩
          exact ⟨⟨h1, h2⟩, hi1, hi2, hinter⟩
      · intro S₁ _ S₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨Q₁, Q₂⟩ h1' h2'
        simp only [Finset.mem_filter] at h1' h2'
        exact hne (h1'.2.2.2.2.symm.trans h2'.2.2.2.2)
    simp_rw [hpart6]
    rw [Finset.sum_comm]
    by_cases hm3 : m < 3
    · have hemp : P6 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hc := (Finset.mem_powersetCard.mp hS).2
        have hle := S.card_le_univ
        rw [Fintype.card_fin] at hle
        omega
      rw [hemp, Finset.sum_empty, mul_zero]
      interval_cases m <;> simp
    · have hterm6 : ∀ S ∈ P6,
          (∑ π : FPFInvolution (2 * m),
            ((P4 ×ˢ P4).filter fun p =>
              IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧
                (p.1 ∩ p.2).card = 2 ∧ p.1 ∪ p.2 = S).card) =
          44 * doubleFact (m - 3) :=
        fun S hS => card_shared2_for_fixed6 S (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_congr rfl hterm6, Finset.sum_const, smul_eq_mul]
      have hP6c : P6.card = Nat.choose (2 * m) 6 := by
        simp [P6, Finset.card_powersetCard]
      rw [hP6c]
      exact nat_choose6_doubleFact m (by omega)
  have hS3 :
      45 * ∑ π : FPFInvolution (2 * m),
        ((P4 ×ˢ P4).filter fun p =>
          IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ Disjoint p.1 p.2).card =
        5 * m * (m - 1) * (m - 2) * (m - 3) * doubleFact m := by
    have hswap :
        (∑ π : FPFInvolution (2 * m),
          ((P4 ×ˢ P4).filter fun p =>
            IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ Disjoint p.1 p.2).card) =
        ∑ p ∈ (P4 ×ˢ P4).filter (fun p => Disjoint p.1 p.2),
          (Finset.univ.filter fun π : FPFInvolution (2 * m) =>
            IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2).card := by
      have h1 : ∀ π : FPFInvolution (2 * m),
          ((P4 ×ˢ P4).filter fun p =>
            IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 ∧ Disjoint p.1 p.2) =
          ((P4 ×ˢ P4).filter fun p => Disjoint p.1 p.2).filter fun p =>
            IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2 := by
        intro π; ext p
        simp only [Finset.mem_filter]
        tauto
      simp_rw [h1, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    by_cases hm4 : m < 4
    · have hemp : ((P4 ×ˢ P4).filter fun p => Disjoint p.1 p.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨Q₁, Q₂⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, P4, Finset.mem_powersetCard] at hp
        have hu : (Q₁ ∪ Q₂).card = 8 := by
          rw [Finset.card_union_of_disjoint hp.2, hp.1.1.2, hp.1.2.2]
        have hle := (Q₁ ∪ Q₂).card_le_univ
        rw [Fintype.card_fin] at hle
        omega
      rw [hemp, Finset.sum_empty, mul_zero]
      interval_cases m <;> simp
    · have hterm8 : ∀ p ∈ (P4 ×ˢ P4).filter (fun p => Disjoint p.1 p.2),
          (Finset.univ.filter fun π : FPFInvolution (2 * m) =>
            IsIntersectingOn4 π p.1 ∧ IsIntersectingOn4 π p.2).card =
          4 * doubleFact (m - 4) := by
        rintro ⟨Q₁, Q₂⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, P4, Finset.mem_powersetCard] at hp
        exact card_disjoint4_for_fixed Q₁ Q₂ hp.1.1.2 hp.1.2.2 hp.2
      rw [Finset.sum_congr rfl hterm8, Finset.sum_const, smul_eq_mul]
      -- Count disjoint ordered pairs `(Q₁, Q₂)` of 4-subsets: `C(2m, 4) * C(2m - 4, 4)`.
      have hdisj_card :
          ((P4 ×ˢ P4).filter fun p => Disjoint p.1 p.2).card =
            Nat.choose (2 * m) 4 * Nat.choose (2 * m - 4) 4 := by
        have hbi : ((P4 ×ˢ P4).filter fun p => Disjoint p.1 p.2) =
            P4.biUnion fun Q₁ => (Q₁ᶜ.powersetCard 4).image fun Q₂ => (Q₁, Q₂) := by
          ext ⟨Q₁, Q₂⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
            Prod.mk.injEq, P4, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · rintro ⟨⟨h1, h2⟩, hd⟩
            refine ⟨Q₁, h1, Q₂, ⟨Finset.subset_compl_iff_disjoint_left.mpr hd, h2⟩, rfl, rfl⟩
          · rintro ⟨Q₁', h1', Q₂', ⟨hsub, h2'⟩, rfl, rfl⟩
            exact ⟨⟨h1', h2'⟩, Finset.subset_compl_iff_disjoint_left.mp hsub⟩
        rw [hbi, Finset.card_biUnion]
        · have hQ1 : ∀ Q₁ ∈ P4,
              ((Q₁ᶜ.powersetCard 4).image fun Q₂ => (Q₁, Q₂)).card =
              Nat.choose (2 * m - 4) 4 := by
            intro Q₁ hQ1
            rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2,
              Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
              (Finset.mem_powersetCard.mp hQ1).2]
          rw [Finset.sum_congr rfl hQ1, Finset.sum_const, smul_eq_mul]
          simp [P4, Finset.card_powersetCard]
        · intro Q₁ _ Q₁' _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, h2'⟩ := hp2
          exact hne (Prod.mk.inj h2').1.symm
      rw [hdisj_card]
      exact nat_choose44_doubleFact m (by omega)
  rw [mul_add, mul_add, hS1, hS2, hS3]
  cases m with
  | zero => simp
  | succ m1 =>
      cases m1 with
      | zero => simp
      | succ m2 =>
          cases m2 with
          | zero => simp; ring
          | succ m3 =>
              have hs1 : m3 + 3 - 1 = m3 + 2 := by omega
              have hs2 : m3 + 3 - 2 = m3 + 1 := by omega
              have hs3 : m3 + 3 - 3 = m3 := by omega
              have hs4 : 5 * (m3 + 3) ^ 2 - 3 * (m3 + 3) + 1 =
                  5 * m3 ^ 2 + 27 * m3 + 37 := by
                have heq : 5 * (m3 + 3) ^ 2 = 3 * (m3 + 3) + (5 * m3 ^ 2 + 27 * m3 + 36) := by ring
                omega
              rw [hs1, hs2, hs3, hs4]
              ring

/-- **Inline Scheinerman Exact Variance Identity (`scheinerman_exact_variance`):**
Over `ℤ` (zero `Real`, zero `ℚ`, zero `MeasureTheory`), for every `m : Nat`:
`5 * ∑ π, (3 * |E(H_π)| - m * (m - 1))^2 = m * (m - 1) * (2 * m + 1) * (2m - 1)!!`. -/
theorem scheinerman_exact_variance (m : Nat) :
    5 * ∑ π : FPFInvolution (2 * m),
        (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 =
      (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) + 1) * (doubleFact m : ℤ) := by
  have h1 : (3 : ℤ) * ∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ) =
      (m : ℤ) * ((m : ℤ) - 1) * (doubleFact m : ℤ) := by
    have hnat := congrArg (Nat.cast (R := ℤ)) (scheinerman_first_moment m)
    push_cast at hnat
    cases m with
    | zero => simp at hnat ⊢; omega
    | succ m' =>
        have hsub : ((m' + 1 - 1 : Nat) : ℤ) = ((m' + 1 : Nat) : ℤ) - 1 := by omega
        rw [hsub] at hnat
        exact hnat
  have h2 : (45 : ℤ) * ∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ) ^ 2 =
      (m : ℤ) * ((m : ℤ) - 1) * (5 * (m : ℤ) ^ 2 - 3 * (m : ℤ) + 1) * (doubleFact m : ℤ) := by
    have hnat := congrArg (Nat.cast (R := ℤ)) (scheinerman_second_moment m)
    push_cast at hnat
    cases m with
    | zero => simp at hnat ⊢; omega
    | succ m' =>
        have hsub1 : ((m' + 1 - 1 : Nat) : ℤ) = ((m' + 1 : Nat) : ℤ) - 1 := by omega
        have hle : 3 * (m' + 1) ≤ 5 * (m' + 1) ^ 2 := by nlinarith
        have hsub2 : ((5 * (m' + 1) ^ 2 - 3 * (m' + 1) : Nat) : ℤ) =
            5 * ((m' + 1 : Nat) : ℤ) ^ 2 - 3 * ((m' + 1 : Nat) : ℤ) := by
          rw [Nat.cast_sub hle]
          push_cast
          ring
        rw [hsub1, hsub2] at hnat
        exact hnat
  have hcard : (∑ _π : FPFInvolution (2 * m), (1 : ℤ)) = (doubleFact m : ℤ) := by
    simp [card_fpfInvolution]
  have hexpand :
      ∑ π : FPFInvolution (2 * m),
        (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 =
      9 * (∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ) ^ 2) -
        6 * ((m : ℤ) * ((m : ℤ) - 1)) * (∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ)) +
        ((m : ℤ) * ((m : ℤ) - 1)) ^ 2 * (doubleFact m : ℤ) := by
    have hterm : ∀ π : FPFInvolution (2 * m),
        (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 =
        9 * ((intervalEdges π).card : ℤ) ^ 2 -
          6 * ((m : ℤ) * ((m : ℤ) - 1)) * ((intervalEdges π).card : ℤ) +
          ((m : ℤ) * ((m : ℤ) - 1)) ^ 2 * 1 := fun π => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard]
  rw [hexpand]
  have hrew :
      5 * (9 * (∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ) ^ 2) -
        6 * ((m : ℤ) * ((m : ℤ) - 1)) * (∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ)) +
        ((m : ℤ) * ((m : ℤ) - 1)) ^ 2 * (doubleFact m : ℤ)) =
      (45 * ∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ) ^ 2) -
        10 * ((m : ℤ) * ((m : ℤ) - 1)) * (3 * ∑ π : FPFInvolution (2 * m), ((intervalEdges π).card : ℤ)) +
        5 * ((m : ℤ) * ((m : ℤ) - 1)) ^ 2 * (doubleFact m : ℤ) := by ring
  rw [hrew, h2, h1]
  ring

/-- Pure-`ℕ` Chebyshev bound for any threshold `T` with `3 * T ≤ m * (m - 1)`:
`5 * bad.card * (m * (m - 1) - 3 * T)^2 ≤ m * (m - 1) * (2 * m + 1) * doubleFact m`. -/
theorem scheinerman_chebyshev_nat (m T : Nat) (hT : 3 * T ≤ m * (m - 1)) :
    5 * (Finset.univ.filter fun π : FPFInvolution (2 * m) => (intervalEdges π).card ≤ T).card *
        (m * (m - 1) - 3 * T) ^ 2 ≤
      m * (m - 1) * (2 * m + 1) * doubleFact m := by
  let bad := Finset.univ.filter fun π : FPFInvolution (2 * m) => (intervalEdges π).card ≤ T
  have hvar := scheinerman_exact_variance m
  have hsub_le :
      5 * ∑ π ∈ bad, ((m * (m - 1) - 3 * T : Nat) : ℤ) ^ 2 ≤
        5 * ∑ π : FPFInvolution (2 * m),
          (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 := by
    have h1 :
        ∑ π ∈ bad, ((m * (m - 1) - 3 * T : Nat) : ℤ) ^ 2 ≤
          ∑ π ∈ bad, (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 := by
      refine Finset.sum_le_sum fun π hπ => ?_
      have hle : (intervalEdges π).card ≤ T := (Finset.mem_filter.mp hπ).2
      have hgap : ((m * (m - 1) - 3 * T : Nat) : ℤ) ≤
          (m : ℤ) * ((m : ℤ) - 1) - 3 * ((intervalEdges π).card : ℤ) := by
        cases m with
        | zero => simp at hT ⊢; omega
        | succ m' =>
            have hm1 : m' + 1 - 1 = m' := by omega
            rw [hm1] at hT ⊢
            have h2' : ((m' + 1 : Nat) : ℤ) * (((m' + 1 : Nat) : ℤ) - 1) =
                ((m' + 1 : Nat) : ℤ) * (m' : ℤ) := by push_cast; ring
            rw [h2', Nat.cast_sub hT]
            have h3' : ((intervalEdges π).card : ℤ) ≤ (T : ℤ) := Int.ofNat_le.mpr hle
            push_cast
            linarith
      have h0 : (0 : ℤ) ≤ ((m * (m - 1) - 3 * T : Nat) : ℤ) := Int.natCast_nonneg _
      have hsq : ((m * (m - 1) - 3 * T : Nat) : ℤ) ^ 2 ≤
          ((m : ℤ) * ((m : ℤ) - 1) - 3 * ((intervalEdges π).card : ℤ)) ^ 2 := by
        nlinarith
      have heq_sq :
          ((m : ℤ) * ((m : ℤ) - 1) - 3 * ((intervalEdges π).card : ℤ)) ^ 2 =
          (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 := by ring
      rwa [heq_sq] at hsq
    have h2 :
        ∑ π ∈ bad, (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 ≤
          ∑ π : FPFInvolution (2 * m),
            (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun π => sq_nonneg _
    linarith
  rw [hvar, Finset.sum_const, nsmul_eq_mul] at hsub_le
  have hcast :
      ((5 * bad.card * (m * (m - 1) - 3 * T) ^ 2 : Nat) : ℤ) ≤
        ((m * (m - 1) * (2 * m + 1) * doubleFact m : Nat) : ℤ) := by
    cases m with
    | zero => simp at hsub_le ⊢
    | succ m' =>
        have h1' : (((m' + 1) * (m' + 1 - 1) : Nat) : ℤ) =
            ((m' + 1 : Nat) : ℤ) * (((m' + 1 : Nat) : ℤ) - 1) := by
          have : m' + 1 - 1 = m' := by omega
          rw [this]; push_cast; ring
        push_cast at hsub_le ⊢
        rw [← mul_assoc] at hsub_le
        have h2' : ((m' + 1 : Nat) : ℤ) * ((m' + 1 - 1 : Nat) : ℤ) =
            ((m' + 1 : Nat) : ℤ) * (((m' + 1 : Nat) : ℤ) - 1) := by
          have : m' + 1 - 1 = m' := by omega
          rw [this]; push_cast; ring
        linarith
  exact Int.ofNat_le.mp hcast

/-- **Theorem 4.4 (Scheinerman `[21]` Concentration in Pure `ℕ`):**
For every `m ≥ 1` (`n = 2 * m`) and every integer deviation `D` satisfying `D ^ 4 ≥ (2 * m) ^ 7`
(i.e. `D ≥ n^{7/4}`), the set of fixed-point-free involutions with
`|E(H_π)| ≤ m(m - 1)/3 - D` has cardinality at most `|Ω_m| / √(2m)`, expressed identically in pure
`ℕ` as `bad.card ^ 2 * (2 * m) ≤ (doubleFact m) ^ 2`. -/
theorem er14_thm44_scheinerman_chebyshev (m D : Nat) (hm : 1 ≤ m) (hD : (2 * m) ^ 7 ≤ D ^ 4) :
    (Finset.univ.filter fun π : FPFInvolution (2 * m) =>
      3 * (intervalEdges π).card + 3 * D ≤ m * (m - 1)).card ^ 2 * (2 * m) ≤
      (doubleFact m) ^ 2 := by
  let bad := Finset.univ.filter fun π : FPFInvolution (2 * m) =>
    3 * (intervalEdges π).card + 3 * D ≤ m * (m - 1)
  by_cases hbig : m * (m - 1) < 3 * D
  · have hemp : bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      have := (Finset.mem_filter.mp hπ).2
      omega
    simp [bad, hemp]
  · have hD_le : 3 * D ≤ m * (m - 1) := by omega
    -- Every `π ∈ bad` satisfies `3 * D ≤ m * (m - 1) - 3 * |E(H_π)|`, so by variance:
    have hvar := scheinerman_exact_variance m
    have hsum :
        5 * bad.card * (3 * D) ^ 2 ≤ m * (m - 1) * (2 * m + 1) * doubleFact m := by
      have h1 :
          5 * ∑ π ∈ bad, ((3 * D : Nat) : ℤ) ^ 2 ≤
            5 * ∑ π : FPFInvolution (2 * m),
              (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 := by
        have ha :
            ∑ π ∈ bad, ((3 * D : Nat) : ℤ) ^ 2 ≤
              ∑ π ∈ bad, (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have hle := (Finset.mem_filter.mp hπ).2
          have hgap : ((3 * D : Nat) : ℤ) ≤
              (m : ℤ) * ((m : ℤ) - 1) - 3 * ((intervalEdges π).card : ℤ) := by
            have h1' : ((m * (m - 1) : Nat) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
              cases m with
              | zero => omega
              | succ m' =>
                  have : m' + 1 - 1 = m' := by omega
                  rw [this]; push_cast; ring
            have hleZ : (3 * ((intervalEdges π).card : ℤ) + ((3 * D : Nat) : ℤ)) ≤
                ((m * (m - 1) : Nat) : ℤ) := by exact_mod_cast hle
            linarith
          have h0 : (0 : ℤ) ≤ ((3 * D : Nat) : ℤ) := Int.natCast_nonneg _
          have hsq : ((3 * D : Nat) : ℤ) ^ 2 ≤
              ((m : ℤ) * ((m : ℤ) - 1) - 3 * ((intervalEdges π).card : ℤ)) ^ 2 := by nlinarith
          have heq_sq :
              ((m : ℤ) * ((m : ℤ) - 1) - 3 * ((intervalEdges π).card : ℤ)) ^ 2 =
              (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 := by ring
          rwa [heq_sq] at hsq
        have hb :
            ∑ π ∈ bad, (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 ≤
              ∑ π : FPFInvolution (2 * m),
                (3 * ((intervalEdges π).card : ℤ) - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        linarith
      rw [hvar, Finset.sum_const, nsmul_eq_mul] at h1
      have hcast :
          ((5 * bad.card * (3 * D) ^ 2 : Nat) : ℤ) ≤
            ((m * (m - 1) * (2 * m + 1) * doubleFact m : Nat) : ℤ) := by
        cases m with
        | zero => omega
        | succ m' =>
            push_cast at h1 ⊢
            have hsubZ : ((m' : ℤ) + 1 - 1) = (m' : ℤ) := by ring
            rw [hsubZ] at h1
            linarith
      exact Int.ofNat_le.mp hcast
    -- Square `45 * bad.card * D^2 ≤ m * (m - 1) * (2 * m + 1) * doubleFact m` and use `D^4 ≥ (2m)^7`.
    have h45 : 45 * bad.card * D ^ 2 ≤ m * (m - 1) * (2 * m + 1) * doubleFact m := by
      have : 5 * bad.card * (3 * D) ^ 2 = 45 * bad.card * D ^ 2 := by ring
      linarith
    have hsq : (45 * bad.card * D ^ 2) ^ 2 ≤ (m * (m - 1) * (2 * m + 1) * doubleFact m) ^ 2 :=
      Nat.pow_le_pow_left h45 2
    have hDpos : 0 < D ^ 4 := by
      have : 0 < (2 * m) ^ 7 := Nat.pow_pos (by omega)
      omega
    have hnum : (m * (m - 1) * (2 * m + 1)) ^ 2 * (2 * m) ≤ 2025 * (2 * m) ^ 7 := by
      have h1 : m * (m - 1) * (2 * m + 1) ≤ 3 * m ^ 3 := by
        cases m with
        | zero => omega
        | succ m' =>
            have : m' + 1 - 1 = m' := by omega
            rw [this]
            have hdiff : 3 * (m' + 1) ^ 3 =
                (m' + 1) * m' * (2 * (m' + 1) + 1) + (m' ^ 3 + 4 * m' ^ 2 + 6 * m' + 3) := by ring
            omega
      have h2 : (m * (m - 1) * (2 * m + 1)) ^ 2 ≤ 9 * m ^ 6 := by
        have := Nat.pow_le_pow_left h1 2
        calc (m * (m - 1) * (2 * m + 1)) ^ 2 ≤ (3 * m ^ 3) ^ 2 := this
          _ = 9 * m ^ 6 := by ring
      calc
        (m * (m - 1) * (2 * m + 1)) ^ 2 * (2 * m)
          ≤ (9 * m ^ 6) * (2 * m) := Nat.mul_le_mul_right _ h2
        _ = 18 * m ^ 7 := by ring
        _ ≤ 2025 * (128 * m ^ 7) := by nlinarith [Nat.pow_pos hm (n := 7)]
        _ = 2025 * (2 * m) ^ 7 := by ring
    have hfinal :
        (2025 * D ^ 4) * (bad.card ^ 2 * (2 * m)) ≤ (2025 * D ^ 4) * (doubleFact m) ^ 2 := by
      calc
        (2025 * D ^ 4) * (bad.card ^ 2 * (2 * m))
          = (45 * bad.card * D ^ 2) ^ 2 * (2 * m) := by ring
        _ ≤ (m * (m - 1) * (2 * m + 1) * doubleFact m) ^ 2 * (2 * m) :=
            Nat.mul_le_mul_right _ hsq
        _ = ((m * (m - 1) * (2 * m + 1)) ^ 2 * (2 * m)) * (doubleFact m) ^ 2 := by ring
        _ ≤ (2025 * (2 * m) ^ 7) * (doubleFact m) ^ 2 := Nat.mul_le_mul_right _ hnum
        _ ≤ (2025 * D ^ 4) * (doubleFact m) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2025 hD)
    exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-- **Corollary 4.2 & Theorem 4.3 (Average-Case Exponential ABP Lower Bound in Pure `ℕ`):**
Over every field `F` and every `m ≥ 8` (`n = 2 * m ≥ 16`), strictly more than `1 - 1 / √(2 * m)`
of all fixed-point-free involutions `π` on `Fin (2 * m)` satisfy:
1. `(m - 1) / 6 < cutParam π`, and
2. `2 ^ ((m - 1) / 6) ≤ minNCABPSize F (2 * m) (graphCayleyPerm F (disjointCycleGraph π))` and
   `2 ^ ((m - 1) / 6) ≤ minNCABPSize F (2 * m) (graphCayleyDet F (disjointCycleGraph π))`
(expressed in exact cross-multiplied `ℕ` as `(doubleFact m - good.card)^2 * (2 * m) < (doubleFact m)^2`). -/
theorem er14_thm43_and_cor42_random_exp_abp_lb (F : Type*) [Field F] (m : Nat) (hm : 8 ≤ m) :
    let good := Finset.univ.filter fun π : FPFInvolution (2 * m) =>
      (m - 1) / 6 < cutParam π ∧
      2 ^ ((m - 1) / 6) ≤ minNCABPSize F (2 * m) (graphCayleyPerm F (disjointCycleGraph π)) ∧
      2 ^ ((m - 1) / 6) ≤ minNCABPSize F (2 * m) (graphCayleyDet F (disjointCycleGraph π))
    (doubleFact m - good.card) ^ 2 * (2 * m) < (doubleFact m) ^ 2 := by
  intro good
  let T := m * (m - 1) / 6
  let bad := Finset.univ.filter fun π : FPFInvolution (2 * m) => (intervalEdges π).card ≤ T
  have hT_le : 3 * T ≤ m * (m - 1) := by omega
  have hsub_compl : goodᶜ ⊆ bad := by
    intro π hπ
    rw [Finset.mem_compl, Finset.mem_filter] at hπ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hgt
    have hE_gt : m * (m - 1) / 6 < (intervalEdges π).card := lt_of_not_ge hgt
    have h44 := (er14_lemma44_sharpened π).1
    have hcut_gt : (m - 1) / 6 < cutParam π := by
      by_contra hle
      have hcut_le : cutParam π ≤ (m - 1) / 6 := le_of_not_gt hle
      have hmul : m * cutParam π ≤ m * ((m - 1) / 6) := Nat.mul_le_mul_left m hcut_le
      have hdiv : m * ((m - 1) / 6) ≤ m * (m - 1) / 6 := by
        have h1 : 6 * (m * ((m - 1) / 6)) = m * (6 * ((m - 1) / 6)) := by ring
        have h2 : 6 * ((m - 1) / 6) ≤ m - 1 := Nat.mul_div_le (m - 1) 6
        have h3 : 6 * (m * ((m - 1) / 6)) ≤ m * (m - 1) := by
          rw [h1]; exact Nat.mul_le_mul_left m h2
        omega
      omega
    have ⟨⟨hPlb, _⟩, ⟨hDlb, _⟩⟩ := er14_thm42_cut_abp_tight F π
    have hpow : 2 ^ ((m - 1) / 6) ≤ 2 ^ cutParam π := Nat.pow_le_pow_right (by omega) (le_of_lt hcut_gt)
    exact hπ ⟨Finset.mem_univ _, hcut_gt, hpow.trans hPlb, hpow.trans hDlb⟩
  have hcompl_card : doubleFact m - good.card ≤ bad.card := by
    have h1 : goodᶜ.card = doubleFact m - good.card := by
      rw [Finset.card_compl, card_fpfInvolution]
    rw [← h1]
    exact Finset.card_le_card hsub_compl
  have hcheb := scheinerman_chebyshev_nat m T hT_le
  -- Since `T = m * (m - 1) / 6`, `m * (m - 1) - 3 * T ≥ m * (m - 1) / 2`, so
  -- `2 * (m * (m - 1) - 3 * T) ≥ m * (m - 1)`.
  have hgap : m * (m - 1) ≤ 2 * (m * (m - 1) - 3 * T) := by omega
  have hgap_sq : (m * (m - 1)) ^ 2 ≤ 4 * (m * (m - 1) - 3 * T) ^ 2 := by
    have := Nat.pow_le_pow_left hgap 2
    linarith
  have hbad_bound : 5 * bad.card * (m * (m - 1)) ≤ 4 * (2 * m + 1) * doubleFact m := by
    have hpos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    have h1 : (m * (m - 1)) * (5 * bad.card * (m * (m - 1))) ≤
        (m * (m - 1)) * (4 * (2 * m + 1) * doubleFact m) := by
      calc
        (m * (m - 1)) * (5 * bad.card * (m * (m - 1)))
          = 5 * bad.card * (m * (m - 1)) ^ 2 := by ring
        _ ≤ 5 * bad.card * (4 * (m * (m - 1) - 3 * T) ^ 2) := Nat.mul_le_mul_left _ hgap_sq
        _ = 4 * (5 * bad.card * (m * (m - 1) - 3 * T) ^ 2) := by ring
        _ ≤ 4 * (m * (m - 1) * (2 * m + 1) * doubleFact m) := Nat.mul_le_mul_left 4 hcheb
        _ = (m * (m - 1)) * (4 * (2 * m + 1) * doubleFact m) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hpos
  -- For `m ≥ 8`, `(4 * (2 * m + 1))^2 * (2 * m) < (5 * m * (m - 1))^2`!
  have hstrict : (4 * (2 * m + 1)) ^ 2 * (2 * m) < (5 * (m * (m - 1))) ^ 2 := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 8 := ⟨m - 8, by omega⟩
    have hs : r + 8 - 1 = r + 7 := by omega
    rw [hs]
    have hdiff : (5 * ((r + 8) * (r + 7))) ^ 2 =
        (4 * (2 * (r + 8) + 1)) ^ 2 * (2 * (r + 8)) +
          (25 * r ^ 4 + 622 * r ^ 3 + 5225 * r ^ 2 + 15344 * r + 4416) := by ring
    omega
  have hApos : 0 < (5 * (m * (m - 1))) ^ 2 := Nat.pow_pos (by nlinarith)
  have hbad_sq : (5 * (m * (m - 1))) ^ 2 * (bad.card ^ 2 * (2 * m)) <
      (5 * (m * (m - 1))) ^ 2 * (doubleFact m) ^ 2 := by
    have h1 : (5 * bad.card * (m * (m - 1))) ^ 2 ≤ (4 * (2 * m + 1) * doubleFact m) ^ 2 :=
      Nat.pow_le_pow_left hbad_bound 2
    have hdf_sq_pos : 0 < (doubleFact m) ^ 2 := Nat.pow_pos (doubleFact_pos m)
    calc
      (5 * (m * (m - 1))) ^ 2 * (bad.card ^ 2 * (2 * m))
        = (5 * bad.card * (m * (m - 1))) ^ 2 * (2 * m) := by ring
      _ ≤ (4 * (2 * m + 1) * doubleFact m) ^ 2 * (2 * m) := Nat.mul_le_mul_right _ h1
      _ = ((4 * (2 * m + 1)) ^ 2 * (2 * m)) * (doubleFact m) ^ 2 := by ring
      _ < (5 * (m * (m - 1))) ^ 2 * (doubleFact m) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hstrict hdf_sq_pos
  have hbad_lt : bad.card ^ 2 * (2 * m) < (doubleFact m) ^ 2 :=
    Nat.lt_of_mul_lt_mul_left hbad_sq
  calc
    (doubleFact m - good.card) ^ 2 * (2 * m)
      ≤ bad.card ^ 2 * (2 * m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcompl_card 2)
    _ < (doubleFact m) ^ 2 := hbad_lt

end PNP.ER14DisjointCycleExactABPTheorem
