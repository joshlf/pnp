/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KK16FiniteMartonDiameterCore
import PNP.KK16GapHammingPaleyZygmundCore

/-!
# KK16 One-Sided SMP Communication Complexity of Gap-Hamming Distance: `Θ̃(L^2 / U + 1)`

This module formalizes the matching upper and lower bounds for one-sided error simultaneous
message passing (`R^{0, ∥}_{1/2}`) and interactive communication (`R^0_{1/2}`, `R^1_{1/2}`) on
Gap-Hamming Distance `GHD^n_{L, U}` from Egor Klenin and Alexander Kozachinskiy, *"One-Sided Error
Communication Complexity of Gap Hamming Distance"*, *MFCS 2018* (LIPIcs Vol. 117, Art. 7,
`https://doi.org/10.4230/LIPIcs.MFCS.2018.7`; *ECCC TR16-173*, Rev. 2,
`https://eccc.weizmann.ac.il/report/2016/173/`):

1. **Gavinsky–Kempe–de Wolf `𝔽₂` Hamming-Ball Hashing (`§3.2`, `[KK16-E2]`):**
   - Formalizes `f2Inner`, `xorCube`, `gkdBall n L` (`|gkdBall n L| ≤ (n + 1)^L`), and
     `gkdProtocol n L` with `N = Nat.clog 2 ((n + 1)^L) + 2` hash bits (`0`-error on `d ≤ L`,
     error `≤ 1 / 4` on `L < d` for every `L ≥ 0`, cost `≤ 2 * L * Nat.clog 2 (n + 1) + 4`).
2. **Simplified Triangle Inequality Protocol (`§3.3`):**
   - Combines `paley_zygmund_rademacher` and `bernoulliSum_mod_unif_ge` via modular interval
     distance `modDist` to obtain `simplifiedTipProtocol n L` costing `≤ 6 * Nat.clog 2 (L + 2)` bits
     with `0`-error on `d ≤ L` and rejection probability `≥ 1 / 48` on `d ≥ 2 * (4L + 2)^4`.
3. **Parallel-OR Combine Protocol & `Theorem 2` (`MFCS Theorem 2` = `TR16 Theorem 1`, `[KK16-E1, E4]`):**
   - Runs `simplifiedTipProtocol` in parallel (`parOrSMP`) with a `w = 8 * (4L + 2)^8`-block XOR
     reduction feeding `tipProtocol` (`U ≥ 2 * tipC * L + 4`) or `gkdProtocol` (`U < 2 * tipC * L + 4`)
     and amplifies `144` times via `ampOrSMP`, proving `R^{0, ∥}_{1/2}(GHD^n_{L, U}) = O((L^2/U + 1) log(L+2))`
     under `GapHammingPromise n L U`.
4. **Marton + Zero-Padding + Bit-Flip Lower Bounds (`Theorem 3`, `Corollary 4`):**
   - Applies `kk16_finite_marton_empty_or_card_lt` and `DetCommProtocol` leaf-rectangle counting to
     prove `R^1_{1/2}(GHD^n_{0, U}) ≥ ((n - U)^2 / n + 1) / 6` for `1 ≤ U ≤ n`, then lifts via
     `U`-bit complementation + zero-padding to `R^0_{1/2}(GHD^n_{L, U}) ≥ (L^2 / U + 1) / 6`.
-/

namespace PNP.KK16OneSidedSMPLowerBoundTheorem

open Finset
open PNP.DeterministicQueryLiftingCore
  (DetCommProtocol)
open PNP.RandomizedQueryAndCommCore
  (FinDist RandCommProtocol)
open PNP.KK16GapHammingPaleyZygmundCore
  (hammingDist hammingDist_flip_left GapHammingPromise
   DetSMPProtocol RandSMPProtocol parOrSMP parOrSMP_cost_le parOrSMP_outProb_false
   ampOrSMP ampOrSMP_cost_le ampOrSMP_outProb_false_one ampOrSMP_err_le_half
   HasZeroSidedSMPCost HasZeroSidedCCCost
   natToBits bitsToNat bitsToNat_natToBits
   rademacherWalk rademacherWalk_paley_zygmund hammingDistSub hammingDiffSub_paley_zygmund
   tipC tipBlocks tipProtocol tipProtocol_cost_le
   tipProtocol_zero_err tipProtocol_detect_ge unifFinDist unifFinDist_expect unifFinDist_prob
   bernoulliSum_mod_unif_ge)
open PNP.KK16FiniteMartonDiameterCore
  (flipCube hammingDist_symm kk16_finite_marton_empty_or_card_lt)

/-! ## Section 1: Gavinsky–Kempe–de Wolf `𝔽₂` Hamming-Ball Hashing (`§3.2`, `[KK16-E2]`) -/

/-- Bitwise XOR on `{0, 1}^n`. -/
def xorCube {n : Nat} (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (a i) (b i)

/-- Hamming weight of `f : Fin n → Bool`. -/
def hammingWeight {n : Nat} (f : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => f i = true).card

/-- `hammingWeight (xorCube x y) = hammingDist x y`. -/
theorem hammingWeight_xorCube {n : Nat} (x y : Fin n → Bool) :
    hammingWeight (xorCube x y) = hammingDist x y := by
  unfold hammingWeight hammingDist xorCube
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> cases y i <;> simp

/-- `xorCube x (xorCube x y) = y`. -/
theorem xorCube_self_left {n : Nat} (x y : Fin n → Bool) :
    xorCube x (xorCube x y) = y := by
  funext i
  dsimp only [xorCube]
  cases x i <;> cases y i <;> rfl

/-- `hammingDist x (xorCube x f) = hammingWeight f`. -/
theorem hammingDist_xorCube_right {n : Nat} (x f : Fin n → Bool) :
    hammingDist x (xorCube x f) = hammingWeight f := by
  unfold hammingDist hammingWeight xorCube
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> cases f i <;> simp

/-- Inner product modulo `2` over `𝔽₂^n`. -/
def f2Inner {n : Nat} (a b : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if a i && b i then 1 else 0) % 2 = 1)

/-- Bilinearity of `f2Inner` under `xorCube` on the left argument. -/
theorem f2Inner_xor_left {n : Nat} (a b r : Fin n → Bool) :
    f2Inner (xorCube a b) r = xor (f2Inner a r) (f2Inner b r) := by
  have hpt : ∀ i : Fin n,
      (if (xorCube a b i) && r i then 1 else 0) +
        2 * (if (a i && r i) && (b i && r i) then 1 else 0) =
        (if a i && r i then 1 else 0) + (if b i && r i then 1 else 0) := by
    intro i
    have hbool : ∀ ba bb br : Bool,
        ((if xor ba bb && br then 1 else 0) + 2 * if (ba && br) && (bb && br) then 1 else 0) =
          (if ba && br then 1 else 0) + (if bb && br then 1 else 0) := by
      intro ba bb br; cases ba <;> cases bb <;> cases br <;> rfl
    exact hbool (a i) (b i) (r i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt i
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  dsimp only [f2Inner]
  set sX := ∑ i : Fin n, if xorCube a b i && r i then 1 else 0
  set sC := ∑ i : Fin n, if (a i && r i) && (b i && r i) then 1 else 0
  set sA := ∑ i : Fin n, if a i && r i then 1 else 0
  set sB := ∑ i : Fin n, if b i && r i then 1 else 0
  have hmod : sX % 2 = (sA + sB) % 2 := by
    have : sX + 2 * sC = sA + sB := hsum
    omega
  rw [hmod]
  have ha2 : sA % 2 = 0 ∨ sA % 2 = 1 := Nat.mod_two_eq_zero_or_one sA
  have hb2 : sB % 2 = 0 ∨ sB % 2 = 1 := Nat.mod_two_eq_zero_or_one sB
  rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1 <;>
    simp [*, Nat.add_mod]

/-- For nonzero `Δ : Fin n → Bool`, exactly half of `r : Fin n → Bool` satisfy `f2Inner Δ r = false`. -/
theorem card_f2Inner_eq_false {n : Nat} {Δ : Fin n → Bool} (hΔ : ∃ i₀ : Fin n, Δ i₀ = true) :
    (Finset.univ.filter fun r : Fin n → Bool => f2Inner Δ r = false).card * 2 = 2 ^ n := by
  classical
  obtain ⟨i₀, hi₀⟩ := hΔ
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun r i => if i = i₀ then !(r i) else r i
      invFun := fun r i => if i = i₀ then !(r i) else r i
      left_inv := fun r => by funext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun r => by funext i; by_cases h : i = i₀ <;> simp [h] }
  have hflip_inner : ∀ r : Fin n → Bool, f2Inner Δ (flip r) = !(f2Inner Δ r) := by
    intro r
    have hsplit : ∀ f : Fin n → Nat,
        (∑ i : Fin n, f i) = f i₀ + ∑ i ∈ Finset.univ.erase i₀, f i := by
      intro f
      exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (if Δ i && (flip r) i then 1 else 0) =
        ∑ i ∈ Finset.univ.erase i₀, (if Δ i && r i then 1 else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [flip, hne]
    dsimp only [f2Inner]
    rw [hsplit (fun i => if Δ i && flip r i then 1 else 0),
      hsplit (fun i => if Δ i && r i then 1 else 0), hrest]
    have h0 : flip r i₀ = !(r i₀) := by simp [flip]
    rw [h0, hi₀]
    set s := ∑ i ∈ Finset.univ.erase i₀, if (Δ i && r i) = true then 1 else 0
    cases hri : r i₀ <;> rcases Nat.mod_two_eq_zero_or_one s with hm | hm <;>
      simp [hm, Nat.add_mod]
  let S0 := Finset.univ.filter fun r : Fin n → Bool => f2Inner Δ r = false
  let S1 := Finset.univ.filter fun r : Fin n → Bool => f2Inner Δ r = true
  have hun : S0 ∪ S1 = Finset.univ := by
    ext r
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f2Inner Δ r <;> simp
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hS1_eq : S1 = S0.map flip.toEmbedding := by
    ext r
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hr
      refine ⟨flip r, ?_, flip.apply_symm_apply r⟩
      rw [hflip_inner, hr]
      rfl
    · rintro ⟨s, hs, rfl⟩
      rw [hflip_inner, hs]
      rfl
  have hcard1 : S1.card = S0.card := by
    rw [hS1_eq, Finset.card_map]
  have htot := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, hcard1, ← mul_two] at htot
  exact htot

/-- Combinatorial binomial-sum bound `Nat.choose n k ≤ n ^ k`. -/
private theorem choose_le_pow (n k : Nat) : Nat.choose n k ≤ n ^ k := by
  have hmul : Nat.choose n k * k.factorial = n.descFactorial k := by
    rw [mul_comm]
    exact (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hpos : 1 ≤ k.factorial := Nat.factorial_pos k
  have h1 : Nat.choose n k ≤ Nat.choose n k * k.factorial := Nat.le_mul_of_pos_right _ hpos
  exact le_trans h1 (hmul ▸ Nat.descFactorial_le_pow n k)

/-- Sum of binomial coefficients up to `L` is at most `(n + 1) ^ L` for all `n, L : Nat`. -/
theorem sum_choose_le_pow (n : Nat) : ∀ L : Nat,
    (∑ k ∈ Finset.range (L + 1), Nat.choose n k) ≤ (n + 1) ^ L
  | 0 => by simp
  | L + 1 => by
      rw [Finset.sum_range_succ, Nat.pow_succ']
      have ih := sum_choose_le_pow n L
      have hch : Nat.choose n (L + 1) ≤ n ^ (L + 1) := choose_le_pow n (L + 1)
      have hn : n ^ (L + 1) ≤ n * (n + 1) ^ L := by
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) L)
      calc (∑ k ∈ Finset.range (L + 1), Nat.choose n k) + Nat.choose n (L + 1)
          ≤ (n + 1) ^ L + n * (n + 1) ^ L := Nat.add_le_add ih (le_trans hch hn)
        _ = (n + 1) * (n + 1) ^ L := by ring

/-- Hamming ball `{f : Fin n → Bool | hammingWeight f ≤ L}`. -/
def gkdBall (n L : Nat) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun f : Fin n → Bool => hammingWeight f ≤ L

/-- Hamming-ball cardinality bound `|gkdBall n L| ≤ (n + 1) ^ L`. -/
theorem card_gkdBall_le_pow (n L : Nat) : (gkdBall n L).card ≤ (n + 1) ^ L := by
  classical
  let toSet : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun f => Finset.univ.filter fun i => f i = true
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun f => by
        funext i
        by_cases h : f i = true <;> simp [h]
      right_inv := fun s => by
        ext i
        simp }
  let S : Finset (Finset (Fin n)) :=
    (Finset.range (L + 1)).biUnion fun k => (Finset.univ : Finset (Fin n)).powersetCard k
  have hmap : gkdBall n L = S.map toSet.symm.toEmbedding := by
    ext f
    simp only [gkdBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · intro hwt
      refine ⟨toSet f, ⟨hammingWeight f, Nat.lt_succ_of_le hwt, rfl⟩, ?_⟩
      exact toSet.symm_apply_apply f
    · rintro ⟨s, ⟨k, hk, _, hcard⟩, rfl⟩
      have hwt : hammingWeight (toSet.symm s) = s.card := by
        dsimp only [hammingWeight]
        have hs : (Finset.univ.filter fun i : Fin n => toSet.symm s i = true) = s := by
          ext i
          simp [toSet]
        rw [hs]
      omega
  have hdisj : (Finset.range (L + 1) : Set Nat).PairwiseDisjoint
      (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs1 hs2
    exact hne (hs1.symm.trans hs2)
  rw [hmap, Finset.card_map, Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne => hdisj hk₁ hk₂ hne)]
  have hcards : ∑ k ∈ Finset.range (L + 1),
      ((Finset.univ : Finset (Fin n)).powersetCard k).card =
      ∑ k ∈ Finset.range (L + 1), Nat.choose n k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcards]
  exact sum_choose_le_pow n L

/-- Number of `𝔽₂` inner-product hashes in `gkdProtocol`: `⌈L log_2 (n + 1)⌉ + 2` (`≥ 2`
for all `L ≥ 0`, preventing `[KK16-E2]` vacuity at `L = 0`). -/
def gkdNumHashes (n L : Nat) : Nat :=
  Nat.clog 2 ((n + 1) ^ L) + 2

/-- `gkdNumHashes n L` satisfies `gkdNumHashes n L ≤ L * Nat.clog 2 (n + 1) + 2`. -/
theorem gkdNumHashes_le (n L : Nat) :
    gkdNumHashes n L ≤ L * Nat.clog 2 (n + 1) + 2 := by
  dsimp only [gkdNumHashes]
  have hpow : (n + 1) ^ L ≤ 2 ^ (L * Nat.clog 2 (n + 1)) := by
    calc (n + 1) ^ L ≤ (2 ^ Nat.clog 2 (n + 1)) ^ L :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (n + 1)) L
      _ = 2 ^ (L * Nat.clog 2 (n + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hclog : Nat.clog 2 ((n + 1) ^ L) ≤ L * Nat.clog 2 (n + 1) :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
  omega

/-- Deterministic Gavinsky–Kempe–de Wolf `𝔽₂`-hashing SMP protocol for fixed random hash vectors
`R : Fin (gkdNumHashes n L) → Fin n → Bool`. -/
def gkdDetProto (n L : Nat) (R : Fin (gkdNumHashes n L) → Fin n → Bool) :
    DetSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool where
  c₁ := gkdNumHashes n L
  c₂ := gkdNumHashes n L
  aliceMsg x j := f2Inner x (R j)
  bobMsg y j := f2Inner y (R j)
  charlie msgA msgB :=
    decide (¬ ∃ f ∈ gkdBall n L, ∀ j : Fin (gkdNumHashes n L),
      xor (msgA j) (f2Inner f (R j)) = msgB j)

/-- Randomized Gavinsky–Kempe–de Wolf `𝔽₂`-hashing SMP protocol (`[KK16-E2]`). -/
noncomputable def gkdProtocol (n L : Nat) :
    RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  (unifFinDist (Fin (gkdNumHashes n L) → Fin n → Bool)).map (gkdDetProto n L)

/-- Communication cost bound for `gkdProtocol`: at most `2 * gkdNumHashes n L ≤ 2 * L * clog 2 (n+1) + 4`. -/
theorem gkdProtocol_cost_le (n L : Nat) :
    (gkdProtocol n L).cost ≤ 2 * gkdNumHashes n L ∧
      (gkdProtocol n L).cost ≤ 2 * L * Nat.clog 2 (n + 1) + 4 := by
  have h1 : (gkdProtocol n L).cost ≤ 2 * gkdNumHashes n L := by
    refine RandSMPProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    dsimp only [DetSMPProtocol.cost, gkdDetProto]
    omega
  have h2 := gkdNumHashes_le n L
  refine ⟨h1, ?_⟩
  calc (gkdProtocol n L).cost ≤ 2 * gkdNumHashes n L := h1
    _ ≤ 2 * (L * Nat.clog 2 (n + 1) + 2) := Nat.mul_le_mul_left 2 h2
    _ = 2 * L * Nat.clog 2 (n + 1) + 4 := by ring

/-- Zero-error soundness of `gkdProtocol` when `hammingDist x y ≤ L`. -/
theorem gkdProtocol_zero_err (n L : Nat) (x y : Fin n → Bool) (hxy : hammingDist x y ≤ L) :
    (gkdProtocol n L).outProb x y false = 1 := by
  dsimp only [RandSMPProtocol.outProb, gkdProtocol]
  rw [FinDist.expect_map]
  trans (unifFinDist (Fin (gkdNumHashes n L) → Fin n → Bool)).expect (fun _ => (1 : ℝ))
  · refine FinDist.expect_congr _ fun e _ => ?_
    dsimp only [DetSMPProtocol.eval, gkdDetProto]
    have hmem : xorCube x y ∈ gkdBall n L := by
      simp only [gkdBall, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_xorCube]
      exact hxy
    have hmatch : ∀ j : Fin (gkdNumHashes n L),
        xor (f2Inner x (e.2 j)) (f2Inner (xorCube x y) (e.2 j)) = f2Inner y (e.2 j) := by
      intro j
      rw [← f2Inner_xor_left, xorCube_self_left]
    have hex : ∃ f ∈ gkdBall n L, ∀ j : Fin (gkdNumHashes n L),
        xor (f2Inner x (e.2 j)) (f2Inner f (e.2 j)) = f2Inner y (e.2 j) :=
      ⟨xorCube x y, hmem, hmatch⟩
    simp [hex]
  · exact (unifFinDist _).expect_const 1

/-- Error bound of `gkdProtocol` when `L < hammingDist x y`: `outProb x y false ≤ 1 / 4` (holds
uniformly for all `L ≥ 0`, including `L = 0`). -/
theorem gkdProtocol_err_le_quarter (n L : Nat) (x y : Fin n → Bool) (hxy : L < hammingDist x y) :
    (gkdProtocol n L).outProb x y false ≤ 1 / 4 := by
  classical
  let N := gkdNumHashes n L
  have hN_ge : 2 ≤ N := by dsimp only [N, gkdNumHashes]; omega
  dsimp only [RandSMPProtocol.outProb, gkdProtocol]
  rw [FinDist.expect_map]
  have hprob : (unifFinDist (Fin N → Fin n → Bool)).expect
      (fun R => if (gkdDetProto n L R).eval x y = false then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun R : Fin N → Fin n → Bool =>
        (gkdDetProto n L R).eval x y = false).card : ℝ) /
        (((2 ^ n) ^ N : Nat) : ℝ) := by
    have heq := unifFinDist_prob (fun R : Fin N → Fin n → Bool =>
      decide ((gkdDetProto n L R).eval x y = false))
    dsimp only [FinDist.prob] at heq
    have hcard : Fintype.card (Fin N → Fin n → Bool) = (2 ^ n) ^ N := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have h1 : ((unifFinDist (Fin N → Fin n → Bool)).expect fun R =>
        if (gkdDetProto n L R).eval x y = false then (1 : ℝ) else 0) =
        (unifFinDist (Fin N → Fin n → Bool)).expect fun R =>
          if decide ((gkdDetProto n L R).eval x y = false) = true then 1 else 0 := by
      refine FinDist.expect_congr _ fun R _ => by simp
    rw [h1, heq, hcard]
    congr 1
    exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun R => by simp))
  rw [hprob]
  let hitSet (f : Fin n → Bool) : Finset (Fin N → Fin n → Bool) :=
    Finset.univ.filter fun R : Fin N → Fin n → Bool =>
      ∀ j : Fin N, xor (f2Inner x (R j)) (f2Inner f (R j)) = f2Inner y (R j)
  have hsub : (Finset.univ.filter fun R : Fin N → Fin n → Bool =>
      (gkdDetProto n L R).eval x y = false) ⊆ (gkdBall n L).biUnion hitSet := by
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DetSMPProtocol.eval, gkdDetProto,
      decide_eq_false_iff_not, not_not] at hR
    obtain ⟨f, hf, hmatch⟩ := hR
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨Finset.mem_univ R, hmatch⟩⟩
  have hhit_card : ∀ f ∈ gkdBall n L, (hitSet f).card * 2 ^ N = (2 ^ n) ^ N := by
    intro f hf
    have hf_wt : hammingWeight f ≤ L := (Finset.mem_filter.mp hf).2
    let Δ := xorCube (xorCube x f) y
    have hΔ_nz : ∃ i₀ : Fin n, Δ i₀ = true := by
      by_contra hno
      push Not at hno
      have hall : ∀ i : Fin n, Δ i = false := fun i => Bool.eq_false_iff.mpr (hno i)
      have heq_xy : xorCube x f = y := by
        funext i
        have hbool : ∀ a b c : Bool, xor (xor a b) c = false → xor a b = c := by decide
        exact hbool (x i) (f i) (y i) (hall i)
      have hd_le : hammingDist x y ≤ L := by
        rw [← heq_xy, hammingDist_xorCube_right]
        exact hf_wt
      omega
    let good1 : Finset (Fin n → Bool) := Finset.univ.filter fun r : Fin n → Bool => f2Inner Δ r = false
    have hgood1 : good1.card * 2 = 2 ^ n := card_f2Inner_eq_false hΔ_nz
    have hhit_eq : hitSet f = Fintype.piFinset fun _ : Fin N => good1 := by
      ext R
      simp only [hitSet, good1, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      refine forall_congr' fun j => ?_
      rw [← f2Inner_xor_left]
      have hxor : xor (f2Inner (xorCube x f) (R j)) (f2Inner y (R j)) =
          f2Inner Δ (R j) := (f2Inner_xor_left (xorCube x f) y (R j)).symm
      cases ha : f2Inner (xorCube x f) (R j) <;> cases hb : f2Inner y (R j) <;> simp_all [Δ]
    rw [hhit_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.mul_pow, hgood1]
  have hcard_nat : (Finset.univ.filter fun R : Fin N → Fin n → Bool =>
      (gkdDetProto n L R).eval x y = false).card * 2 ^ N ≤
      (gkdBall n L).card * (2 ^ n) ^ N := by
    calc (Finset.univ.filter fun R : Fin N → Fin n → Bool =>
          (gkdDetProto n L R).eval x y = false).card * 2 ^ N
        ≤ ((gkdBall n L).biUnion hitSet).card * 2 ^ N :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ f ∈ gkdBall n L, (hitSet f).card) * 2 ^ N :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ f ∈ gkdBall n L, ((hitSet f).card * 2 ^ N) := Finset.sum_mul _ _ _
      _ = ∑ _f ∈ gkdBall n L, (2 ^ n) ^ N :=
          Finset.sum_congr rfl fun f hf => hhit_card f hf
      _ = (gkdBall n L).card * (2 ^ n) ^ N := by rw [Finset.sum_const, smul_eq_mul]
  have hball_pow : (gkdBall n L).card * 4 ≤ 2 ^ N := by
    have hb := card_gkdBall_le_pow n L
    have hc := Nat.le_pow_clog (by decide : 1 < 2) ((n + 1) ^ L)
    have hpowN : 2 ^ N = 2 ^ Nat.clog 2 ((n + 1) ^ L) * 4 := by
      dsimp only [N, gkdNumHashes]
      rw [Nat.pow_add]
    rw [hpowN]
    exact Nat.mul_le_mul_right 4 (le_trans hb hc)
  have hfinal_nat : (Finset.univ.filter fun R : Fin N → Fin n → Bool =>
      (gkdDetProto n L R).eval x y = false).card * 4 ≤ ((2 ^ n) ^ N) := by
    have h1 : (Finset.univ.filter fun R : Fin N → Fin n → Bool =>
        (gkdDetProto n L R).eval x y = false).card * 4 * 2 ^ N ≤
        ((2 ^ n) ^ N) * 2 ^ N := by
      calc _ = ((Finset.univ.filter fun R : Fin N → Fin n → Bool =>
              (gkdDetProto n L R).eval x y = false).card * 2 ^ N) * 4 := by ring
        _ ≤ ((gkdBall n L).card * (2 ^ n) ^ N) * 4 := Nat.mul_le_mul_right 4 hcard_nat
        _ = ((gkdBall n L).card * 4) * ((2 ^ n) ^ N) := by ring
        _ ≤ 2 ^ N * ((2 ^ n) ^ N) := Nat.mul_le_mul_right _ hball_pow
        _ = ((2 ^ n) ^ N) * 2 ^ N := by ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide))
  have hden_pos : (0 : ℝ) < (((2 ^ n) ^ N : Nat) : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hfinal_real : ((Finset.univ.filter fun R : Fin N → Fin n → Bool =>
      (gkdDetProto n L R).eval x y = false).card : ℝ) * 4 ≤ (((2 ^ n) ^ N : Nat) : ℝ) := by
    exact_mod_cast hfinal_nat
  linarith

/-! ## Section 2: Simplified Triangle Inequality Protocol (`§3.3`, `U₀ = 2 * (4L + 2)^4`) -/

/-- Modulus `m = 4 * L + 2` used in the `§3.3` Simplified Triangle Inequality Protocol. -/
def simpTipMod (L : Nat) : Nat := 4 * L + 2

/-- Threshold `U₀ = 2 * (4 * L + 2)^4` in the `§3.3` Simplified Triangle Inequality Protocol. -/
def simpTipU0 (L : Nat) : Nat := 2 * (4 * L + 2) ^ 4

/-- Shortest cyclic distance between two residues in `Fin m`. -/
def modDist (m : Nat) (a b : Fin m) : Nat :=
  min (if b.val ≤ a.val then a.val - b.val else m + a.val - b.val)
    (if a.val ≤ b.val then b.val - a.val else m + b.val - a.val)

/-- `modDist m` never exceeds the exact integer difference `|s - t|`. -/
theorem modDist_le_natAbs {m : Nat} (hm : 1 ≤ m) (s t : Nat) :
    modDist m ⟨s % m, Nat.mod_lt s hm⟩ ⟨t % m, Nat.mod_lt t hm⟩ ≤
      Int.natAbs ((s : ℤ) - (t : ℤ)) := by
  dsimp only [modDist]
  set d := Int.natAbs ((s : ℤ) - (t : ℤ))
  by_cases hdm : m ≤ d
  · have hlt : (if t % m ≤ s % m then s % m - t % m else m + s % m - t % m) < m := by
      have hs := Nat.mod_lt s hm
      have ht := Nat.mod_lt t hm
      split_ifs <;> omega
    exact le_trans (Nat.min_le_left _ _) (le_trans hlt.le hdm)
  · have hd_lt : d < m := Nat.lt_of_not_le hdm
    have hmod_le_of : ∀ a b : Nat, b ≤ a → a = b + d →
        min (if b % m ≤ a % m then a % m - b % m else m + a % m - b % m)
          (if a % m ≤ b % m then b % m - a % m else m + b % m - a % m) ≤ d := by
      intro a b hba ha_eq
      have hqm := Nat.div_add_mod b m
      have hmod_a : a % m = (b % m + d) % m := by
        rw [ha_eq]
        conv_lhs => rw [← hqm, Nat.add_assoc, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      have hb_lt := Nat.mod_lt b hm
      by_cases hwrap : b % m + d < m
      · have ha' : a % m = b % m + d := by rw [hmod_a, Nat.mod_eq_of_lt hwrap]
        refine le_trans (Nat.min_le_left _ _) ?_
        split_ifs <;> omega
      · have hsub : b % m + d - m < m := by omega
        have ha' : a % m = b % m + d - m := by
          rw [hmod_a, Nat.mod_eq_sub_mod (by omega : m ≤ b % m + d), Nat.mod_eq_of_lt hsub]
        refine le_trans (Nat.min_le_left _ _) ?_
        split_ifs <;> omega
    rcases le_total t s with hts | hst
    · have hs_eq : s = t + d := by
        have : (d : ℤ) = (s : ℤ) - (t : ℤ) := by
          dsimp only [d]; rw [Int.natAbs_of_nonneg (by omega)]
        omega
      exact hmod_le_of s t hts hs_eq
    · have ht_eq : t = s + d := by
        have : (d : ℤ) = (t : ℤ) - (s : ℤ) := by
          dsimp only [d]
          rw [← Int.natAbs_neg, neg_sub, Int.natAbs_of_nonneg (by omega)]
        omega
      rw [Nat.min_comm]
      exact hmod_le_of t s hst ht_eq

-- Symmetry helper for cyclic modular distance.
private theorem modDist_symm (m : Nat) (a b : Fin m) : modDist m a b = modDist m b a := by
  dsimp only [modDist]
  exact Nat.min_comm _ _

-- Every residue `t ∈ [L + 1, 3L + 1]` forces cyclic distance `> L` from any shift `s₀`.
private theorem modDist_shift_gt_of_mem_Ico (L : Nat) (s₀ : Fin (4 * L + 2))
    {t : Nat} (ht1 : L + 1 ≤ t) (ht2 : t < 3 * L + 2) :
    L < modDist (4 * L + 2) ⟨(s₀.val + t) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩ s₀ := by
  have hs0 := s₀.isLt
  by_cases hwrap : s₀.val + t < 4 * L + 2
  · have hmod : (s₀.val + t) % (4 * L + 2) = s₀.val + t := Nat.mod_eq_of_lt hwrap
    have hfin : (⟨(s₀.val + t) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩ : Fin (4 * L + 2)) =
        ⟨s₀.val + t, hwrap⟩ := Fin.ext hmod
    rw [hfin]
    dsimp only [modDist]
    simp only [lt_min_iff]
    constructor <;> split_ifs <;> omega
  · have hsub : s₀.val + t - (4 * L + 2) < 4 * L + 2 := by omega
    have hmod : (s₀.val + t) % (4 * L + 2) = s₀.val + t - (4 * L + 2) := by
      rw [Nat.mod_eq_sub_mod (by omega : 4 * L + 2 ≤ s₀.val + t), Nat.mod_eq_of_lt hsub]
    have hfin : (⟨(s₀.val + t) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩ : Fin (4 * L + 2)) =
        ⟨s₀.val + t - (4 * L + 2), hsub⟩ := Fin.ext hmod
    rw [hfin]
    dsimp only [modDist]
    simp only [lt_min_iff]
    constructor <;> split_ifs <;> omega

/-- Deterministic `§3.3` Simplified Triangle Inequality Protocol for fixed `(r, Z)`. -/
def simpTipDetProto (n L : Nat) (r Z : Fin n → Bool) :
    DetSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool where
  c₁ := Nat.clog 2 (4 * L + 2)
  c₂ := Nat.clog 2 (4 * L + 2)
  aliceMsg x :=
    let m := 4 * L + 2
    let a := hammingDist x r
    let sA := (∑ i : Fin n, if i.val < a ∧ Z i then 1 else 0) % m
    natToBits (Nat.clog 2 m) sA
  bobMsg y :=
    let m := 4 * L + 2
    let b := hammingDist y r
    let sB := (∑ i : Fin n, if i.val < b ∧ Z i then 1 else 0) % m
    natToBits (Nat.clog 2 m) sB
  charlie msgA msgB :=
    let m := 4 * L + 2
    let k := Nat.clog 2 m
    let uA := bitsToNat k msgA
    let uB := bitsToNat k msgB
    if h : uA < m ∧ uB < m then
      decide (L < modDist m ⟨uA, h.1⟩ ⟨uB, h.2⟩)
    else true

/-- Exact evaluation formula for `simpTipDetProto`. -/
theorem simpTipDetProto_eval (n L : Nat) (r Z x y : Fin n → Bool) :
    (simpTipDetProto n L r Z).eval x y =
      decide (L < modDist (4 * L + 2)
        ⟨(∑ i : Fin n, if i.val < hammingDist x r ∧ Z i then 1 else 0) % (4 * L + 2),
          Nat.mod_lt _ (by omega)⟩
        ⟨(∑ i : Fin n, if i.val < hammingDist y r ∧ Z i then 1 else 0) % (4 * L + 2),
          Nat.mod_lt _ (by omega)⟩) := by
  dsimp only [DetSMPProtocol.eval, simpTipDetProto]
  set m := 4 * L + 2
  set sA := (∑ i : Fin n, if i.val < hammingDist x r ∧ Z i then 1 else 0) % m
  set sB := (∑ i : Fin n, if i.val < hammingDist y r ∧ Z i then 1 else 0) % m
  have hsA_lt : sA < m := Nat.mod_lt _ (by omega)
  have hsB_lt : sB < m := Nat.mod_lt _ (by omega)
  have huA : bitsToNat (Nat.clog 2 m) (natToBits (Nat.clog 2 m) sA) = sA :=
    bitsToNat_natToBits _ _ (lt_of_lt_of_le hsA_lt (Nat.le_pow_clog (by decide) m))
  have huB : bitsToNat (Nat.clog 2 m) (natToBits (Nat.clog 2 m) sB) = sB :=
    bitsToNat_natToBits _ _ (lt_of_lt_of_le hsB_lt (Nat.le_pow_clog (by decide) m))
  have hcond : bitsToNat (Nat.clog 2 m) (natToBits (Nat.clog 2 m) sA) < m ∧
      bitsToNat (Nat.clog 2 m) (natToBits (Nat.clog 2 m) sB) < m := by
    rw [huA, huB]; exact ⟨hsA_lt, hsB_lt⟩
  change (if h : _ then decide (L < modDist m ⟨bitsToNat _ _, _⟩ ⟨bitsToNat _ _, _⟩) else true) = _
  split_ifs with h
  · exact congrArg (fun d => decide (L < d)) (congrArg₂ (modDist m) (Fin.ext huA) (Fin.ext huB))
  · exact absurd hcond h

/-- Randomized `§3.3` Simplified Triangle Inequality Protocol (`simplifiedTipProtocol`). -/
noncomputable def simplifiedTipProtocol (n L : Nat) :
    RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  ((unifFinDist (Fin n → Bool)).prod (unifFinDist (Fin n → Bool))).map
    (fun p => simpTipDetProto n L p.1 p.2)

/-- Communication cost of `simplifiedTipProtocol` is at most `2 * Nat.clog 2 (4L + 2) ≤ 6 * Nat.clog 2 (L + 2)`. -/
theorem simplifiedTipProtocol_cost_le (n L : Nat) :
    (simplifiedTipProtocol n L).cost ≤ 2 * Nat.clog 2 (4 * L + 2) ∧
      (simplifiedTipProtocol n L).cost ≤ 6 * Nat.clog 2 (L + 2) := by
  have h1 : (simplifiedTipProtocol n L).cost ≤ 2 * Nat.clog 2 (4 * L + 2) := by
    refine RandSMPProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    dsimp only [DetSMPProtocol.cost, simpTipDetProto]
    omega
  have h4L : 4 * L + 2 ≤ 2 ^ (Nat.clog 2 (L + 2) + 2) := by
    calc 4 * L + 2 ≤ 4 * (L + 2) := by omega
      _ ≤ 4 * 2 ^ Nat.clog 2 (L + 2) := Nat.mul_le_mul_left 4 (Nat.le_pow_clog (by decide) (L + 2))
      _ = 2 ^ (Nat.clog 2 (L + 2) + 2) := by rw [Nat.pow_add]; ring
  have hclog : Nat.clog 2 (4 * L + 2) ≤ Nat.clog 2 (L + 2) + 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h4L
  have hc1 : 1 ≤ Nat.clog 2 (L + 2) := by
    by_contra h0
    have hz : Nat.clog 2 (L + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (L + 2)
    rw [hz, pow_zero] at hle
    omega
  exact ⟨h1, by omega⟩

/-- Zero-error soundness of `simplifiedTipProtocol` whenever `hammingDist x y ≤ L`. -/
theorem simplifiedTipProtocol_zero_err (n L : Nat) (x y : Fin n → Bool)
    (hxy : hammingDist x y ≤ L) :
    (simplifiedTipProtocol n L).outProb x y false = 1 := by
  dsimp only [RandSMPProtocol.outProb, simplifiedTipProtocol]
  rw [FinDist.expect_map]
  trans ((unifFinDist (Fin n → Bool)).prod (unifFinDist (Fin n → Bool))).expect (fun _ => (1 : ℝ))
  · refine FinDist.expect_congr _ fun e _ => ?_
    rw [simpTipDetProto_eval]
    set r := e.2.1
    set Z := e.2.2
    set a := hammingDist x r
    set b := hammingDist y r
    have hdiff_ab : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ hammingDist x y := by
      have htri1 : a ≤ hammingDist x y + b := by
        calc a = hammingDist x r := rfl
          _ ≤ hammingDist x y + hammingDist y r :=
            PNP.KK16FiniteMartonDiameterCore.hammingDist_triangle x y r
      have htri2 : b ≤ hammingDist x y + a := by
        calc b = hammingDist y r := rfl
          _ ≤ hammingDist y x + hammingDist x r :=
            PNP.KK16FiniteMartonDiameterCore.hammingDist_triangle y x r
          _ = hammingDist x y + a := by rw [hammingDist_symm]
      omega
    have hsum_diff :
        Int.natAbs ((∑ i : Fin n, if i.val < a ∧ Z i then (1 : ℤ) else 0) -
          (∑ i : Fin n, if i.val < b ∧ Z i then (1 : ℤ) else 0)) ≤
          Int.natAbs ((a : ℤ) - (b : ℤ)) := by
      rcases le_total a b with hab | hba
      · have hle : ∑ i : Fin n, (if i.val < b ∧ Z i then (1 : ℤ) else 0) -
            ∑ i : Fin n, (if i.val < a ∧ Z i then (1 : ℤ) else 0) =
            ∑ i : Fin n, if (a ≤ i.val ∧ i.val < b) ∧ Z i then (1 : ℤ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          (by_cases hia : i.val < a <;> by_cases hib : i.val < b <;> by_cases hZ : Z i <;>
            simp [hia, hib, hZ])
          omega
        have hcnt : (∑ i : Fin n, if (a ≤ i.val ∧ i.val < b) ∧ Z i then (1 : ℤ) else 0) ≤
            ((b - a : Nat) : ℤ) := by
          calc (∑ i : Fin n, if (a ≤ i.val ∧ i.val < b) ∧ Z i then (1 : ℤ) else 0)
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b), (1 : ℤ) := by
                rw [Finset.sum_filter]
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h1 : a ≤ i.val ∧ i.val < b <;> by_cases hZ : Z i <;> simp [h1, hZ]
            _ = (((Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card : Nat) : ℤ) := by
                simp
            _ ≤ ((b - a : Nat) : ℤ) := by
                have hinj : (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card ≤
                    (Finset.Ico a b).card := by
                  refine Finset.card_le_card_of_injOn Fin.val
                    (fun i hi => by
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                      exact Finset.mem_Ico.mpr hi)
                    (fun _ _ _ _ h => Fin.ext h)
                simpa [Nat.card_Ico] using Int.ofNat_le.mpr hinj
        have hnn : 0 ≤ ∑ i : Fin n, if (a ≤ i.val ∧ i.val < b) ∧ Z i then (1 : ℤ) else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
        omega
      · have hle : ∑ i : Fin n, (if i.val < a ∧ Z i then (1 : ℤ) else 0) -
            ∑ i : Fin n, (if i.val < b ∧ Z i then (1 : ℤ) else 0) =
            ∑ i : Fin n, if (b ≤ i.val ∧ i.val < a) ∧ Z i then (1 : ℤ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          (by_cases hia : i.val < a <;> by_cases hib : i.val < b <;> by_cases hZ : Z i <;>
            simp [hia, hib, hZ])
          omega
        have hcnt : (∑ i : Fin n, if (b ≤ i.val ∧ i.val < a) ∧ Z i then (1 : ℤ) else 0) ≤
            ((a - b : Nat) : ℤ) := by
          calc (∑ i : Fin n, if (b ≤ i.val ∧ i.val < a) ∧ Z i then (1 : ℤ) else 0)
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => b ≤ i.val ∧ i.val < a), (1 : ℤ) := by
                rw [Finset.sum_filter]
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h1 : b ≤ i.val ∧ i.val < a <;> by_cases hZ : Z i <;> simp [h1, hZ]
            _ = (((Finset.univ.filter fun i : Fin n => b ≤ i.val ∧ i.val < a).card : Nat) : ℤ) := by
                simp
            _ ≤ ((a - b : Nat) : ℤ) := by
                have hinj : (Finset.univ.filter fun i : Fin n => b ≤ i.val ∧ i.val < a).card ≤
                    (Finset.Ico b a).card := by
                  refine Finset.card_le_card_of_injOn Fin.val
                    (fun i hi => by
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                      exact Finset.mem_Ico.mpr hi)
                    (fun _ _ _ _ h => Fin.ext h)
                simpa [Nat.card_Ico] using Int.ofNat_le.mpr hinj
        have hnn : 0 ≤ ∑ i : Fin n, if (b ≤ i.val ∧ i.val < a) ∧ Z i then (1 : ℤ) else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
        omega
    have hmd := modDist_le_natAbs (by omega : 1 ≤ 4 * L + 2)
      (∑ i : Fin n, if i.val < a ∧ Z i then 1 else 0)
      (∑ i : Fin n, if i.val < b ∧ Z i then 1 else 0)
    have hmd_nat : modDist (4 * L + 2)
        ⟨(∑ i : Fin n, if i.val < a ∧ Z i then 1 else 0) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
        ⟨(∑ i : Fin n, if i.val < b ∧ Z i then 1 else 0) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩ ≤ L := by
      have hcast_diff : Int.natAbs ((∑ i : Fin n, if i.val < a ∧ Z i then (1 : ℤ) else 0) -
          (∑ i : Fin n, if i.val < b ∧ Z i then (1 : ℤ) else 0)) =
          Int.natAbs (((∑ i : Fin n, if i.val < a ∧ Z i then 1 else 0 : Nat) : ℤ) -
            ((∑ i : Fin n, if i.val < b ∧ Z i then 1 else 0 : Nat) : ℤ)) := by
        congr 2 <;> simp
      rw [← hcast_diff] at hmd
      exact le_trans hmd (le_trans hsum_diff (le_trans hdiff_ab hxy))
    simp only [decide_eq_false_iff_not, not_lt]
    split_ifs with hlt
    · rfl
    · exact absurd hmd_nat hlt
  · exact ((unifFinDist _).prod (unifFinDist _)).expect_const 1

-- Conditional uniform Fourier lower bound on `Z : Fin n → Bool` when `b + m^2 ≤ a ≤ n`.
private theorem simpTip_inner_Z_prob {n L a b : Nat} (ha_le : a ≤ n)
    (hgap : (4 * L + 2) ^ 2 ≤ a - b) :
    (1 / 4 : ℝ) ≤ (unifFinDist (Fin n → Bool)).prob (fun Z =>
      decide (L < modDist (4 * L + 2)
        ⟨(∑ i : Fin n, if i.val < a ∧ Z i then 1 else 0) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
        ⟨(∑ i : Fin n, if i.val < b ∧ Z i then 1 else 0) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩)) := by
  classical
  set m := 4 * L + 2
  set N := a - b
  have hm_pos : 1 ≤ m := by omega
  have hb_le_a : b ≤ a := by
    have hpos : 0 < a - b := lt_of_lt_of_le (Nat.pow_pos (by omega)) hgap
    omega
  let P (i : Fin n) : Prop := b ≤ i.val ∧ i.val < a
  let eCoord : (Fin N ⊕ {i : Fin n // ¬ P i}) ≃ Fin n :=
    { toFun := fun s => match s with
        | Sum.inl j => ⟨b + j.val, by have := j.isLt; dsimp only [N] at this; omega⟩
        | Sum.inr r => r.1
      invFun := fun i =>
        if h : P i then Sum.inl ⟨i.val - b, by dsimp only [P] at h; dsimp only [N]; omega⟩
        else Sum.inr ⟨i, h⟩
      left_inv := fun s => by
        cases s with
        | inl j =>
            have hj : P ⟨b + j.val, by have := j.isLt; dsimp only [N] at this; omega⟩ := by
              dsimp only [P]; have := j.isLt; dsimp only [N] at this; omega
            simp only [hj, ↓reduceDIte]
            congr 1
            exact Fin.ext (Nat.add_sub_cancel_left b j.val)
        | inr r => simp [r.2]
      right_inv := fun i => by
        by_cases h : P i
        · simp only [h, ↓reduceDIte]
          exact Fin.ext (by dsimp only [P] at h; simp; omega)
        · simp [h] }
  let equivZ : (Fin N → Bool) × ({i : Fin n // ¬ P i} → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun p i => match eCoord.symm i with
        | Sum.inl j => p.1 j
        | Sum.inr r => p.2 r
      invFun := fun Z => (fun j => Z (eCoord (Sum.inl j)), fun r => Z (eCoord (Sum.inr r)))
      left_inv := fun ⟨zI, zR⟩ => Prod.ext (funext fun j => by simp) (funext fun r => by simp)
      right_inv := fun Z => funext fun i => by
        cases h : eCoord.symm i with
        | inl j =>
            have hi : eCoord (Sum.inl j) = i := ((Equiv.symm_apply_eq eCoord).mp h).symm
            simp [h, hi]
        | inr r =>
            have hi : eCoord (Sum.inr r) = i := ((Equiv.symm_apply_eq eCoord).mp h).symm
            simp [h, hi] }
  have hsB_indep : ∀ (zI : Fin N → Bool) (zR : {i : Fin n // ¬ P i} → Bool),
      (∑ i : Fin n, if i.val < b ∧ equivZ (zI, zR) i then 1 else 0) =
        ∑ r : {i : Fin n // ¬ P i}, if r.1.val < b ∧ zR r then 1 else 0 := by
    intro zI zR
    rw [← Equiv.sum_comp eCoord, Fintype.sum_sum_type]
    have hzero : ∑ j : Fin N, (if (eCoord (Sum.inl j)).val < b ∧
        equivZ (zI, zR) (eCoord (Sum.inl j)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ ((eCoord (Sum.inl j)).val < b) := by
        dsimp only [eCoord, Equiv.coe_fn_mk]; omega
      simp [hnot]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hev : equivZ (zI, zR) (eCoord (Sum.inr r)) = zR r := by
      dsimp only [equivZ, Equiv.coe_fn_mk]; rw [eCoord.symm_apply_apply]
    rw [hev]; rfl
  have hsplit_sum : ∀ (zI : Fin N → Bool) (zR : {i : Fin n // ¬ P i} → Bool),
      (∑ i : Fin n, if i.val < a ∧ equivZ (zI, zR) i then 1 else 0) =
        (∑ i : Fin n, if i.val < b ∧ equivZ (zI, zR) i then 1 else 0) +
          ∑ j : Fin N, if zI j then 1 else 0 := by
    intro zI zR
    have ha_sum : (∑ i : Fin n, if i.val < a ∧ equivZ (zI, zR) i then 1 else 0) =
        (∑ j : Fin N, if zI j then 1 else 0) +
          ∑ r : {i : Fin n // ¬ P i}, if r.1.val < b ∧ zR r then 1 else 0 := by
      rw [← Equiv.sum_comp eCoord, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (eCoord (Sum.inl j)).val < a := by
          dsimp only [eCoord, Equiv.coe_fn_mk]; have := j.isLt; dsimp only [N] at this; omega
        have hev : equivZ (zI, zR) (eCoord (Sum.inl j)) = zI j := by
          dsimp only [equivZ, Equiv.coe_fn_mk]; rw [eCoord.symm_apply_apply]
        simp [hlt, hev]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hlt_iff : (eCoord (Sum.inr r)).val < a ↔ r.1.val < b := by
          dsimp only [eCoord, Equiv.coe_fn_mk]; have hr := r.2; dsimp only [P] at hr; omega
        have hev : equivZ (zI, zR) (eCoord (Sum.inr r)) = zR r := by
          dsimp only [equivZ, Equiv.coe_fn_mk]; rw [eCoord.symm_apply_apply]
        simp [hlt_iff, hev]
    rw [ha_sum, hsB_indep zI zR]
    omega
  rw [unifFinDist_prob]
  have hcard_dom : Fintype.card (Fin n → Bool) =
      2 ^ N * Fintype.card ({i : Fin n // ¬ P i} → Bool) := by
    rw [← Fintype.card_congr equivZ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hper_zR : ∀ zR : {i : Fin n // ¬ P i} → Bool,
      ((2 ^ N : ℝ) / 4) ≤
        ((Finset.univ.filter fun zI : Fin N → Bool =>
          L < modDist m
            ⟨(∑ i : Fin n, if i.val < a ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩
            ⟨(∑ i : Fin n, if i.val < b ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩).card : ℝ) := by
    intro zR
    let sB0 : Fin m := ⟨(∑ i : {i : Fin n // ¬ P i}, if i.1.val < b ∧ zR i then 1 else 0) % m,
      Nat.mod_lt _ hm_pos⟩
    let badRes : Finset (Fin m) :=
      Finset.univ.filter fun k : Fin m => L + 1 ≤ k.val ∧ k.val < 3 * L + 2
    have hbadRes_card : badRes.card = 2 * L + 1 := by
      have hmap : badRes = (Finset.Ico (L + 1) (3 * L + 2)).image
          (fun t => (⟨t % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) := by
        ext k
        simp only [badRes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Ico]
        constructor
        · intro hk
          exact ⟨k.val, hk, Fin.ext (Nat.mod_eq_of_lt k.isLt)⟩
        · rintro ⟨t, ht, rfl⟩
          have hlt : t < m := by dsimp only [m]; omega
          simpa [Nat.mod_eq_of_lt hlt] using ht
      rw [hmap, Finset.card_image_of_injOn, Nat.card_Ico]
      · omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.coe_Ico, Set.mem_Ico] at ht₁ ht₂
        have hlt1 : t₁ < m := by dsimp only [m]; omega
        have hlt2 : t₂ < m := by dsimp only [m]; omega
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    have hsub_good : (badRes.biUnion fun k : Fin m =>
        Finset.univ.filter fun zI : Fin N → Bool =>
          (∑ j : Fin N, if zI j then 1 else 0) % m = k.val) ⊆
        Finset.univ.filter fun zI : Fin N → Bool =>
          L < modDist m
            ⟨(∑ i : Fin n, if i.val < a ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩
            ⟨(∑ i : Fin n, if i.val < b ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩ := by
      intro zI hzI
      simp only [Finset.mem_biUnion, badRes, Finset.mem_filter, Finset.mem_univ, true_and] at hzI ⊢
      obtain ⟨k, ⟨hk1, hk2⟩, hzI_mod⟩ := hzI
      rw [hsplit_sum zI zR, hsB_indep zI zR]
      have hmod_eq : ((∑ i : {i : Fin n // ¬ P i}, if i.1.val < b ∧ zR i then 1 else 0) +
          ∑ j : Fin N, if zI j then 1 else 0) % m = (sB0.val + k.val) % m := by
        dsimp only [sB0]
        rw [Nat.add_mod, hzI_mod]
      have hfin_a : (⟨((∑ i : {i : Fin n // ¬ P i}, if i.1.val < b ∧ zR i then 1 else 0) +
          ∑ j : Fin N, if zI j then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
          ⟨(sB0.val + k.val) % m, Nat.mod_lt _ hm_pos⟩ := Fin.ext hmod_eq
      have hfin_b : (⟨(∑ i : {i : Fin n // ¬ P i}, if i.1.val < b ∧ zR i then 1 else 0) % m,
          Nat.mod_lt _ hm_pos⟩ : Fin m) = sB0 := rfl
      rw [hfin_a, hfin_b]
      exact modDist_shift_gt_of_mem_Ico L sB0 hk1 hk2
    have hdisj_k : (badRes : Set (Fin m)).PairwiseDisjoint (fun k : Fin m =>
        Finset.univ.filter fun zI : Fin N → Bool =>
          (∑ j : Fin N, if zI j then 1 else 0) % m = k.val) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro zI h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (Fin.ext (h1.symm.trans h2))
    have hsum_fourier : (badRes.card : ℝ) * ((5 : ℝ) / (7 * (m : ℝ)) * (2 ^ N : ℝ)) ≤
        ∑ k ∈ badRes, ((Finset.univ.filter fun zI : Fin N → Bool =>
          (∑ j : Fin N, if zI j then 1 else 0) % m = k.val).card : ℝ) := by
      calc (badRes.card : ℝ) * ((5 : ℝ) / (7 * (m : ℝ)) * (2 ^ N : ℝ))
          = ∑ _k ∈ badRes, ((5 : ℝ) / (7 * (m : ℝ)) * (2 ^ N : ℝ)) := by simp
        _ ≤ ∑ k ∈ badRes, ((Finset.univ.filter fun zI : Fin N → Bool =>
              (∑ j : Fin N, if zI j then 1 else 0) % m = k.val).card : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hfou := (bernoulliSum_mod_unif_ge m N hm_pos hgap k).1
            have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
            exact (le_div_iff₀ h2N_pos).mp hfou
    have hdisj_card := Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne => hdisj_k hk₁ hk₂ hne)
    have hle_good : ∑ k ∈ badRes, ((Finset.univ.filter fun zI : Fin N → Bool =>
          (∑ j : Fin N, if zI j then 1 else 0) % m = k.val).card : ℝ) ≤
        ((Finset.univ.filter fun zI : Fin N → Bool =>
          L < modDist m
            ⟨(∑ i : Fin n, if i.val < a ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩
            ⟨(∑ i : Fin n, if i.val < b ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩).card : ℝ) := by
      rw [← Nat.cast_sum, ← hdisj_card]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub_good)
    have hcoef : (1 / 4 : ℝ) ≤ (badRes.card : ℝ) * ((5 : ℝ) / (7 * (m : ℝ))) := by
      rw [hbadRes_card]
      have hm_eq : (m : ℝ) = 2 * ((2 * L + 1 : Nat) : ℝ) := by
        dsimp only [m]; push_cast; ring
      rw [hm_eq]
      have hpos : (0 : ℝ) < ((2 * L + 1 : Nat) : ℝ) := by positivity
      field_simp [hpos.ne']
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ (2 ^ N : ℝ))
    have hmul' : (2 ^ N : ℝ) / 4 ≤ (badRes.card : ℝ) * ((5 : ℝ) / (7 * (m : ℝ)) * (2 ^ N : ℝ)) := by
      linarith
    exact le_trans hmul' (le_trans hsum_fourier hle_good)
  let GoodZ := Finset.univ.filter fun Z : Fin n → Bool =>
    decide (L < modDist m
      ⟨(∑ i : Fin n, if i.val < a ∧ Z i then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩
      ⟨(∑ i : Fin n, if i.val < b ∧ Z i then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩) = true
  have hGood_card : (((Fintype.card (Fin n → Bool) : Nat) : ℝ) / 4) ≤ (GoodZ.card : ℝ) := by
    have hmap : GoodZ = (Finset.univ.filter fun p : (Fin N → Bool) × ({i : Fin n // ¬ P i} → Bool) =>
        L < modDist m
          ⟨(∑ i : Fin n, if i.val < a ∧ equivZ p i then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩
          ⟨(∑ i : Fin n, if i.val < b ∧ equivZ p i then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩).map
        equivZ.toEmbedding := by
      ext Z
      simp only [GoodZ, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hZ; exact ⟨equivZ.symm Z, by simpa using hZ, equivZ.apply_symm_apply Z⟩
      · rintro ⟨p, hp, rfl⟩; exact hp
    rw [hmap, Finset.card_map]
    have hsum_zR : (∑ zR : {i : Fin n // ¬ P i} → Bool,
        ((Finset.univ.filter fun zI : Fin N → Bool =>
          L < modDist m
            ⟨(∑ i : Fin n, if i.val < a ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩
            ⟨(∑ i : Fin n, if i.val < b ∧ equivZ (zI, zR) i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩).card : ℝ)) =
        ((Finset.univ.filter fun p : (Fin N → Bool) × ({i : Fin n // ¬ P i} → Bool) =>
          L < modDist m
            ⟨(∑ i : Fin n, if i.val < a ∧ equivZ p i then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩
            ⟨(∑ i : Fin n, if i.val < b ∧ equivZ p i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      let filt := Finset.univ.filter fun p : (Fin N → Bool) × ({i : Fin n // ¬ P i} → Bool) =>
        L < modDist m
          ⟨(∑ i : Fin n, if i.val < a ∧ equivZ p i then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩
          ⟨(∑ i : Fin n, if i.val < b ∧ equivZ p i then 1 else 0) % m, Nat.mod_lt _ hm_pos⟩
      have heq : filt.card = ∑ zR : {i : Fin n // ¬ P i} → Bool,
          (Finset.univ.filter fun zI : Fin N → Bool => (zI, zR) ∈ filt).card := by
        calc filt.card = ∑ _p ∈ filt, 1 := Finset.card_eq_sum_ones filt
          _ = ∑ p : (Fin N → Bool) × ({i : Fin n // ¬ P i} → Bool),
                if p ∈ filt then 1 else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ zR : {i : Fin n // ¬ P i} → Bool, ∑ zI : Fin N → Bool,
                if (zI, zR) ∈ filt then 1 else 0 := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
          _ = ∑ zR : {i : Fin n // ¬ P i} → Bool,
                (Finset.univ.filter fun zI : Fin N → Bool => (zI, zR) ∈ filt).card := by
              refine Finset.sum_congr rfl fun zR _ => ?_
              rw [Finset.card_filter]
      rw [heq]
      refine Finset.sum_congr rfl fun zR _ => ?_
      congr 1; ext zI; simp [filt]
    calc ((Fintype.card (Fin n → Bool) : Nat) : ℝ) / 4
        = (Fintype.card ({i : Fin n // ¬ P i} → Bool) : ℝ) * ((2 ^ N : ℝ) / 4) := by
          rw [hcard_dom, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      _ = ∑ _zR : {i : Fin n // ¬ P i} → Bool, ((2 ^ N : ℝ) / 4) := by simp
      _ ≤ ∑ zR : {i : Fin n // ¬ P i} → Bool,
            ((Finset.univ.filter fun zI : Fin N → Bool =>
              L < modDist m
                ⟨(∑ i : Fin n, if i.val < a ∧ equivZ (zI, zR) i then 1 else 0) % m,
                  Nat.mod_lt _ hm_pos⟩
                ⟨(∑ i : Fin n, if i.val < b ∧ equivZ (zI, zR) i then 1 else 0) % m,
                  Nat.mod_lt _ hm_pos⟩).card : ℝ) := Finset.sum_le_sum fun zR _ => hper_zR zR
      _ = _ := hsum_zR
  have hden_pos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hden_pos]
  linarith

-- Shared helper: complementary `FinDist` expectations summing pointwise to `1`.
private theorem finDist_expect_add_eq_one {α : Type} (P : FinDist α) (f g : α → ℝ)
    (hfg : ∀ a, f a + g a = 1) : P.expect f + P.expect g = 1 := by
  dsimp only [FinDist.expect]
  have hlist : ∀ l : List (ℝ × α),
      (l.map fun e => e.1 * f e.2).sum + (l.map fun e => e.1 * g e.2).sum =
        (l.map Prod.fst).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hpt : e.1 * f e.2 + e.1 * g e.2 = e.1 := by
          have := hfg e.2
          linear_combination e.1 * this
        linarith [ih, hpt]
  rw [hlist P.entries, P.sum_one]

/-- Rejection guarantee of `simplifiedTipProtocol`: when `hammingDist x y ≥ 2 * (4L + 2)^4`,
`outProb x y false ≤ 1 - 1 / 48`. -/
theorem simplifiedTipProtocol_detect (n L : Nat) (x y : Fin n → Bool)
    (hxy : simpTipU0 L ≤ hammingDist x y) :
    (simplifiedTipProtocol n L).outProb x y false ≤ 1 - 1 / 48 := by
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i ≠ y i
  let Pr := unifFinDist (Fin n → Bool)
  let PZ := unifFinDist (Fin n → Bool)
  let m := 4 * L + 2
  have hm_pos : 1 ≤ m := by omega
  have hgood_r_prob : (1 / 12 : ℝ) ≤ Pr.prob (fun r =>
      decide ((m ^ 2 : ℝ) ≤
        ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ))) := by
    have hpz := hammingDiffSub_paley_zygmund Finset.univ x y
    have hD_real : (m ^ 4 : ℝ) ≤ (D.card : ℝ) / 2 := by
      have hnat : 2 * m ^ 4 ≤ D.card := by simpa [D, simpTipU0, m, hammingDist] using hxy
      have hreal : (2 : ℝ) * (m : ℝ) ^ 4 ≤ (D.card : ℝ) := by exact_mod_cast hnat
      linarith
    rw [unifFinDist_prob]
    have hsub_r : (Finset.univ.filter fun r : Fin n → Bool =>
        (D.card : ℝ) / 2 ≤ ((hammingDistSub Finset.univ x r : ℝ) -
          (hammingDistSub Finset.univ y r : ℝ)) ^ 2) ⊆
        Finset.univ.filter fun r : Fin n → Bool =>
          decide ((m ^ 2 : ℝ) ≤
            ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ)) = true := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr ⊢
      have hsq : ((m : ℝ) ^ 2) ^ 2 ≤
          ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ) ^ 2 := by
        have hcast_abs :
            ((Int.natAbs ((hammingDist x r : ℤ) -
              (hammingDist y r : ℤ)) : Nat) : ℝ) ^ 2 =
            ((hammingDistSub Finset.univ x r : ℝ) -
              (hammingDistSub Finset.univ y r : ℝ)) ^ 2 := by
          rw [← Int.cast_natCast (Int.natAbs _), Int.natCast_natAbs, Int.cast_abs, sq_abs,
            Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          unfold hammingDistSub; rfl
        rw [hcast_abs]
        exact le_trans (by nlinarith [hD_real]) hr
      nlinarith [sq_nonneg (m : ℝ), (Nat.cast_nonneg
        (Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ))) :
          (0 : ℝ) ≤ ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ))]
    have hcard_cast : ((Finset.univ.filter fun r : Fin n → Bool =>
        (D.card : ℝ) / 2 ≤ ((hammingDistSub Finset.univ x r : ℝ) -
          (hammingDistSub Finset.univ y r : ℝ)) ^ 2).card : ℝ) ≤
        ((Finset.univ.filter fun r : Fin n → Bool =>
          decide ((m ^ 2 : ℝ) ≤
            ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ)) = true).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_r)
    have hden_eq : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hden_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hcard_cast hden_pos.le
    rw [hden_eq]
    exact le_trans hpz hdiv
  have hinner : ∀ r : Fin n → Bool,
      ((m ^ 2 : ℝ) ≤ ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ)) →
      (1 / 4 : ℝ) ≤ PZ.prob (fun Z => decide ((simpTipDetProto n L r Z).eval x y = true)) := by
    intro r hr
    have hnat : m ^ 2 ≤ Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) := by
      exact_mod_cast hr
    have ha_le : hammingDist x r ≤ n := by
      unfold hammingDist
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
    have hb_le : hammingDist y r ≤ n := by
      unfold hammingDist
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
    have heq_prob : PZ.prob (fun Z => decide ((simpTipDetProto n L r Z).eval x y = true)) =
        PZ.prob (fun Z => decide (L < modDist m
          ⟨(∑ i : Fin n, if i.val < hammingDist x r ∧ Z i then 1 else 0) % m,
            Nat.mod_lt _ hm_pos⟩
          ⟨(∑ i : Fin n, if i.val < hammingDist y r ∧ Z i then 1 else 0) % m,
            Nat.mod_lt _ hm_pos⟩)) := by
      dsimp only [FinDist.prob]
      refine PZ.expect_congr fun e _ => if_congr ?_ rfl rfl
      simp only [decide_eq_true_eq, simpTipDetProto_eval]
      rfl
    rw [heq_prob]
    rcases le_total (hammingDist y r) (hammingDist x r) with hle | hle
    · have hgap : m ^ 2 ≤ hammingDist x r - hammingDist y r := by omega
      exact simpTip_inner_Z_prob ha_le hgap
    · have hgap : m ^ 2 ≤ hammingDist y r - hammingDist x r := by omega
      have hsym : PZ.prob (fun Z => decide (L < modDist m
          ⟨(∑ i : Fin n, if i.val < hammingDist x r ∧ Z i then 1 else 0) % m,
            Nat.mod_lt _ hm_pos⟩
          ⟨(∑ i : Fin n, if i.val < hammingDist y r ∧ Z i then 1 else 0) % m,
            Nat.mod_lt _ hm_pos⟩)) =
          PZ.prob (fun Z => decide (L < modDist m
            ⟨(∑ i : Fin n, if i.val < hammingDist y r ∧ Z i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩
            ⟨(∑ i : Fin n, if i.val < hammingDist x r ∧ Z i then 1 else 0) % m,
              Nat.mod_lt _ hm_pos⟩)) := by
        dsimp only [FinDist.prob]
        refine PZ.expect_congr fun e _ => if_congr ?_ rfl rfl
        simp only [decide_eq_true_eq, modDist_symm]
      rw [hsym]
      exact simpTip_inner_Z_prob hb_le hgap
  have htrue_ge : (1 / 48 : ℝ) ≤ (simplifiedTipProtocol n L).outProb x y true := by
    dsimp only [RandSMPProtocol.outProb, simplifiedTipProtocol]
    rw [FinDist.expect_map, FinDist.expect_prod]
    have hpt : ∀ r : Fin n → Bool,
        (if (m ^ 2 : ℝ) ≤
            ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ)
          then (1 / 4 : ℝ) else 0) ≤
          PZ.expect (fun Z => if (simpTipDetProto n L r Z).eval x y = true then (1 : ℝ) else 0) := by
      intro r
      by_cases hr : (m ^ 2 : ℝ) ≤
          ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ)
      · simp only [hr, ↓reduceIte]
        have h := hinner r hr
        dsimp only [FinDist.prob] at h
        refine le_trans h (le_of_eq ?_)
        refine PZ.expect_congr fun e _ => if_congr ?_ rfl rfl
        simp only [decide_eq_true_eq]
      · simp only [hr, ↓reduceIte]
        trans PZ.expect (fun _ => (0 : ℝ))
        · exact (PZ.expect_const 0).symm.le
        · exact PZ.expect_le_expect fun e _ => by
            cases (simpTipDetProto n L r e.2).eval x y <;> norm_num
    calc (1 / 48 : ℝ) = (1 / 4 : ℝ) * (1 / 12 : ℝ) := by norm_num
      _ ≤ (1 / 4 : ℝ) * Pr.prob (fun r =>
            decide ((m ^ 2 : ℝ) ≤
              ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ))) :=
          mul_le_mul_of_nonneg_left hgood_r_prob (by norm_num)
      _ = Pr.expect (fun r => if (m ^ 2 : ℝ) ≤
            ((Int.natAbs ((hammingDist x r : ℤ) - (hammingDist y r : ℤ)) : Nat) : ℝ)
          then (1 / 4 : ℝ) else 0) := by
          dsimp only [FinDist.prob]
          rw [← Pr.expect_const_mul (1 / 4)]
          refine Pr.expect_congr fun e _ => ?_
          by_cases hr : (m ^ 2 : ℝ) ≤
              ((Int.natAbs ((hammingDist x e.2 : ℤ) - (hammingDist y e.2 : ℤ)) : Nat) : ℝ)
          · simp only [hr, ↓reduceIte, decide_true, mul_one]
          · simp only [hr, ↓reduceIte, decide_false, Bool.false_eq_true, mul_zero]
      _ ≤ Pr.expect (fun r =>
            PZ.expect (fun Z => if (simpTipDetProto n L r Z).eval x y = true then 1 else 0)) :=
          Pr.expect_le_expect fun e _ => hpt e.2
  have hsum_one : (simplifiedTipProtocol n L).outProb x y false +
      (simplifiedTipProtocol n L).outProb x y true = 1 :=
    finDist_expect_add_eq_one (simplifiedTipProtocol n L) _ _ fun τ => by
      cases τ.eval x y <;> simp
  linarith

/-! ## Section 3: Parallel-OR Combine Protocol & Proof of `Theorem 2` (`[KK16-E1, E4]`) -/

/-- Block count `w = 2 * U₀^2 = 8 * (4 * L + 2)^8` used in Step 2 of `§3.4`. -/
def step2Width (L : Nat) : Nat :=
  2 * (simpTipU0 L) ^ 2

/-- Positivity of `step2Width L` for all `L : Nat`. -/
theorem step2Width_pos (L : Nat) : 0 < step2Width L := by
  dsimp only [step2Width, simpTipU0]
  have h0 : 0 < 4 * L + 2 := by omega
  have h4 : 0 < (4 * L + 2) ^ 4 := Nat.pow_pos h0
  have h2 : 0 < 2 * (4 * L + 2) ^ 4 := Nat.mul_pos (by decide) h4
  exact Nat.mul_pos (by decide) (Nat.pow_pos h2)

instance (L : Nat) : NeZero (step2Width L) :=
  ⟨Nat.pos_iff_ne_zero.mp (step2Width_pos L)⟩

-- Partition helper for Boolean filter cardinality:
-- `#{i | p i} = #{i | p i ∧ c i} + #{i | p i ∧ ¬ c i}`.
private theorem card_filter_split_bool {n : Nat} (p c : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n => p i = true).card =
      (Finset.univ.filter fun i : Fin n => p i = true ∧ c i = true).card +
        (Finset.univ.filter fun i : Fin n => p i = true ∧ c i = false).card := by
  classical
  have hu : (Finset.univ.filter fun i : Fin n => p i = true) =
      (Finset.univ.filter fun i : Fin n => p i = true ∧ c i = true) ∪
        (Finset.univ.filter fun i : Fin n => p i = true ∧ c i = false) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c i <;> simp
  have hd : Disjoint (Finset.univ.filter fun i : Fin n => p i = true ∧ c i = true)
      (Finset.univ.filter fun i : Fin n => p i = true ∧ c i = false) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2
  exact congrArg Finset.card hu |>.trans (Finset.card_union_of_disjoint hd)

/-- Hash `x : Fin n → Bool` into `Fin (step2Width L) → Bool` via block XOR parities under
partition `χ : Fin n → Fin (step2Width L)`. -/
def xorBlockHash {n L : Nat} (χ : Fin n → Fin (step2Width L)) (x : Fin n → Bool) :
    Fin (step2Width L) → Bool :=
  fun j => decide (((Finset.univ.filter fun i : Fin n => χ i = j ∧ x i = true).card) % 2 = 1)

/-- `xorBlockHash` never increases Hamming distance (`d(u, v) ≤ d(x, y)`), and preserves it
exactly (`d(u, v) = d(x, y)`) whenever `χ` is injective on `{i | x i ≠ y i}`. -/
theorem hammingDist_xorBlockHash {n L : Nat} (χ : Fin n → Fin (step2Width L))
    (x y : Fin n → Bool) :
    hammingDist (xorBlockHash χ x) (xorBlockHash χ y) ≤ hammingDist x y ∧
      (Set.InjOn χ (Finset.univ.filter fun i : Fin n => x i ≠ y i : Finset (Fin n)) →
        hammingDist (xorBlockHash χ x) (xorBlockHash χ y) = hammingDist x y) := by
  let D := Finset.univ.filter fun i : Fin n => x i ≠ y i
  have hpar : ∀ a b c d e f : Nat, a = d + f → b = e + f → c = d + e →
      (decide (a % 2 = 1) ≠ decide (b % 2 = 1) ↔ c % 2 = 1) := by
    intro a b c d e f ha hb hc
    subst ha hb hc
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
      rcases Nat.mod_two_eq_zero_or_one e with he | he <;>
      rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;>
      simp [Nat.add_mod, hd, he, hf]
  have hneq_iff : ∀ j : Fin (step2Width L),
      (xorBlockHash χ x j ≠ xorBlockHash χ y j) ↔
        (Finset.univ.filter fun i : Fin n => χ i = j ∧ x i ≠ y i).card % 2 = 1 := by
    intro j
    have hx := card_filter_split_bool (fun i => decide (χ i = j) && x i) y
    have hy := card_filter_split_bool (fun i => decide (χ i = j) && y i) x
    have hd := card_filter_split_bool (fun i => decide (χ i = j) && decide (x i ≠ y i)) x
    have hsx_eq : (Finset.univ.filter fun i : Fin n => χ i = j ∧ x i = true).card =
        (Finset.univ.filter fun i : Fin n => (decide (χ i = j) && x i) = true).card := by
      congr 1; ext i; simp
    have hsy_eq : (Finset.univ.filter fun i : Fin n => χ i = j ∧ y i = true).card =
        (Finset.univ.filter fun i : Fin n => (decide (χ i = j) && y i) = true).card := by
      congr 1; ext i; simp
    have hsd_eq : (Finset.univ.filter fun i : Fin n => χ i = j ∧ x i ≠ y i).card =
        (Finset.univ.filter fun i : Fin n => (decide (χ i = j) && decide (x i ≠ y i)) = true).card := by
      congr 1; ext i; simp
    have hs10_eq1 : (Finset.univ.filter fun i : Fin n => (decide (χ i = j) && x i) = true ∧ y i = false) =
        Finset.univ.filter fun i : Fin n =>
          (decide (χ i = j) && decide (x i ≠ y i)) = true ∧ x i = true := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq]
      cases x i <;> cases y i <;> simp
    have hs01_eq : (Finset.univ.filter fun i : Fin n => (decide (χ i = j) && y i) = true ∧ x i = false) =
        Finset.univ.filter fun i : Fin n =>
          (decide (χ i = j) && decide (x i ≠ y i)) = true ∧ x i = false := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq]
      cases x i <;> cases y i <;> simp
    have hs11_eq : (Finset.univ.filter fun i : Fin n => (decide (χ i = j) && x i) = true ∧ y i = true) =
        Finset.univ.filter fun i : Fin n => (decide (χ i = j) && y i) = true ∧ x i = true := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq]
      cases x i <;> cases y i <;> simp
    rw [hs10_eq1] at hx
    rw [hs01_eq, ← hs11_eq] at hy
    rw [← hsx_eq, add_comm] at hx
    rw [← hsy_eq, add_comm] at hy
    rw [← hsd_eq] at hd
    change decide (_ % 2 = 1) ≠ decide (_ % 2 = 1) ↔ _ % 2 = 1
    exact hpar _ _ _ _ _ _ hx hy hd
  constructor
  · unfold hammingDist
    have hcard_le : (Finset.univ.filter fun j : Fin (step2Width L) =>
        xorBlockHash χ x j ≠ xorBlockHash χ y j).card ≤
        ∑ j : Fin (step2Width L),
          (Finset.univ.filter fun i : Fin n => χ i = j ∧ x i ≠ y i).card := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · have hodd := (hneq_iff j).mp h
        omega
      · exact Nat.zero_le _
    have hpart : ∑ j : Fin (step2Width L),
        (Finset.univ.filter fun i : Fin n => χ i = j ∧ x i ≠ y i).card = D.card := by
      have hcard_eq : ∀ j : Fin (step2Width L),
          (Finset.univ.filter fun i : Fin n => χ i = j ∧ x i ≠ y i).card =
            (D.filter fun i => χ i = j).card := by
        intro j; congr 1; ext i
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      simp_rw [hcard_eq]
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp [D]
    exact hcard_le.trans_eq hpart
  · intro hinj
    unfold hammingDist
    have hmap : Finset.univ.filter (fun j : Fin (step2Width L) =>
        xorBlockHash χ x j ≠ xorBlockHash χ y j) = D.image χ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hneq_iff j, Finset.mem_image, D]
      constructor
      · intro hodd
        have hne : (Finset.univ.filter fun i : Fin n => χ i = j ∧ x i ≠ y i).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, hi.2, hi.1⟩
      · rintro ⟨i, hiD, rfl⟩
        have heq1 : (Finset.univ.filter fun i' : Fin n => χ i' = χ i ∧ x i' ≠ y i') = {i} := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hχ, hi'D⟩
            exact hinj (by simpa [D] using hi'D) (by simpa [D] using hiD) hχ
          · rintro rfl; exact ⟨rfl, hiD⟩
        rw [heq1, Finset.card_singleton]
    rw [hmap]
    exact Finset.card_image_of_injOn hinj

/-- When `D.card < simpTipU0 L`, at least `1 / 2` of uniform block partitions `χ : Fin n → Fin (step2Width L)`
are injective on `D`. -/
theorem prob_injOn_xorBlock_ge_half {n L : Nat} (D : Finset (Fin n)) (hD : D.card < simpTipU0 L) :
    (1 / 2 : ℝ) ≤ (unifFinDist (Fin n → Fin (step2Width L))).prob
      (fun χ => decide (Set.InjOn χ (D : Set (Fin n)))) := by
  classical
  set w := step2Width L
  have hw_pos : 1 ≤ w := step2Width_pos L
  have hw_sq : 2 * D.card ^ 2 < w := by
    have h2 : D.card ^ 2 < (simpTipU0 L) ^ 2 := Nat.pow_lt_pow_left hD (by decide)
    exact Nat.mul_lt_mul_of_pos_left h2 (by decide)
  have hpair : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (Finset.univ.filter fun χ : Fin n → Fin w => χ i₁ = χ i₂).card * w = w ^ n := by
    intro i₁ i₂ hne
    let σ : (Fin n → Fin w) × Fin w ≃ (Fin n → Fin w) × Fin w :=
      { toFun := fun χc => (Function.update χc.1 i₁ χc.2, χc.1 i₁)
        invFun := fun χc => (Function.update χc.1 i₁ χc.2, χc.1 i₁)
        left_inv := fun ⟨χ, c⟩ => Prod.ext (by funext k; by_cases hk : k = i₁ <;> simp [hk]) (by simp)
        right_inv := fun ⟨χ, c⟩ => Prod.ext (by funext k; by_cases hk : k = i₁ <;> simp [hk]) (by simp) }
    have hsum1 : ∑ χ : Fin n → Fin w, ∑ c : Fin w,
        (if Function.update χ i₁ c i₁ = Function.update χ i₁ c i₂ then 1 else 0) = w ^ n := by
      have hin : ∀ χ : Fin n → Fin w,
          (∑ c : Fin w, if Function.update χ i₁ c i₁ = Function.update χ i₁ c i₂ then 1 else 0) = 1 := by
        intro χ
        have hupd : ∀ c : Fin w,
            (if Function.update χ i₁ c i₁ = Function.update χ i₁ c i₂ then 1 else 0) =
              if c = χ i₂ then 1 else 0 := by
          intro c
          simp [Function.update_self, Function.update_of_ne hne.symm]
        simp_rw [hupd]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hswap : (∑ χc : (Fin n → Fin w) × Fin w, if χc.1 i₁ = χc.1 i₂ then 1 else 0) =
        ∑ χ : Fin n → Fin w, ∑ c : Fin w,
          (if Function.update χ i₁ c i₁ = Function.update χ i₁ c i₂ then 1 else 0) := by
      have hc := Equiv.sum_comp σ (fun χc : (Fin n → Fin w) × Fin w =>
        if χc.1 i₁ = χc.1 i₂ then (1 : Nat) else 0)
      rw [← hc, Fintype.sum_prod_type]
      rfl
    have hlhs : (∑ χc : (Fin n → Fin w) × Fin w, if χc.1 i₁ = χc.1 i₂ then 1 else 0) =
        (Finset.univ.filter fun χ : Fin n → Fin w => χ i₁ = χ i₂).card * w := by
      calc (∑ χc : (Fin n → Fin w) × Fin w, if χc.1 i₁ = χc.1 i₂ then 1 else 0)
          = ∑ χ : Fin n → Fin w, ∑ _c : Fin w, (if χ i₁ = χ i₂ then 1 else 0) :=
              Fintype.sum_prod_type _
        _ = ∑ χ : Fin n → Fin w, w * (if χ i₁ = χ i₂ then 1 else 0) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = w * ∑ χ : Fin n → Fin w, (if χ i₁ = χ i₂ then 1 else 0) := by
              rw [← Finset.mul_sum]
        _ = (Finset.univ.filter fun χ : Fin n → Fin w => χ i₁ = χ i₂).card * w := by
              rw [← Finset.card_filter, mul_comm]
    rw [← hlhs, hswap, hsum1]
  let Bad := Finset.univ.filter fun χ : Fin n → Fin w => ¬ Set.InjOn χ (D : Set (Fin n))
  have hBad_sub : Bad ⊆ D.offDiag.biUnion fun p =>
      Finset.univ.filter fun χ : Fin n → Fin w => χ p.1 = χ p.2 := by
    intro χ hχ
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Set.InjOn, not_forall] at hχ
    obtain ⟨i₁, hi₁, i₂, hi₂, heq, hne⟩ := hχ
    exact Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_offDiag.mpr ⟨hi₁, hi₂, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ χ, heq⟩⟩
  have hBad_w : Bad.card * w ≤ D.offDiag.card * w ^ n := by
    calc Bad.card * w
        ≤ (D.offDiag.biUnion fun p =>
            Finset.univ.filter fun χ : Fin n → Fin w => χ p.1 = χ p.2).card * w :=
          Nat.mul_le_mul_right w (Finset.card_le_card hBad_sub)
      _ ≤ (∑ p ∈ D.offDiag, (Finset.univ.filter fun χ : Fin n → Fin w => χ p.1 = χ p.2).card) * w :=
          Nat.mul_le_mul_right w Finset.card_biUnion_le
      _ = ∑ p ∈ D.offDiag, (Finset.univ.filter fun χ : Fin n → Fin w => χ p.1 = χ p.2).card * w :=
          Finset.sum_mul _ _ _
      _ = ∑ _p ∈ D.offDiag, w ^ n :=
          Finset.sum_congr rfl fun p hp => hpair p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      _ = D.offDiag.card * w ^ n := by rw [Finset.sum_const, smul_eq_mul]
  have hoff_le : D.offDiag.card ≤ D.card ^ 2 := by
    have hsub : D.offDiag ⊆ D ×ˢ D := fun p hp =>
      Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_product, sq])
  have hBad_half : 2 * Bad.card ≤ w ^ n := by
    have hmul : (2 * Bad.card) * w ≤ (w ^ n) * w := by
      calc (2 * Bad.card) * w = 2 * (Bad.card * w) := by ring
        _ ≤ 2 * (D.offDiag.card * w ^ n) := Nat.mul_le_mul_left 2 hBad_w
        _ ≤ (2 * D.card ^ 2) * w ^ n := by
            have := Nat.mul_le_mul_right (w ^ n) hoff_le
            linarith
        _ ≤ w * w ^ n := Nat.mul_le_mul_right (w ^ n) hw_sq.le
        _ = (w ^ n) * w := by ring
    exact Nat.le_of_mul_le_mul_right hmul hw_pos
  rw [unifFinDist_prob]
  have hcomp : Bad.card + (Finset.univ.filter fun χ : Fin n → Fin w =>
      decide (Set.InjOn χ (D : Set (Fin n))) = true).card = Fintype.card (Fin n → Fin w) := by
    have hun : Bad ∪ (Finset.univ.filter fun χ : Fin n → Fin w =>
        decide (Set.InjOn χ (D : Set (Fin n))) = true) = Finset.univ := by
      ext χ
      simp only [Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, iff_true]
      exact em' (Set.InjOn χ (D : Set (Fin n)))
    have hdisj : Disjoint Bad (Finset.univ.filter fun χ : Fin n → Fin w =>
        decide (Set.InjOn χ (D : Set (Fin n))) = true) := by
      rw [Finset.disjoint_left]
      intro χ h1 h2
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h1 h2
      exact h1 h2
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ] at hc
    exact hc
  have hcard_dom : Fintype.card (Fin n → Fin w) = w ^ n := by
    simp [Fintype.card_fin]
  have hwn_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin w) : ℝ) := by
    rw [hcard_dom]
    exact_mod_cast Nat.pow_pos hw_pos
  rw [le_div_iff₀ hwn_pos]
  have hgood_nat : w ^ n ≤ 2 * (Finset.univ.filter fun χ : Fin n → Fin w =>
      decide (Set.InjOn χ (D : Set (Fin n))) = true).card := by
    rw [hcard_dom] at hcomp; omega
  have hgood_real : (w ^ n : ℝ) ≤ 2 * ((Finset.univ.filter fun χ : Fin n → Fin w =>
      decide (Set.InjOn χ (D : Set (Fin n))) = true).card : ℝ) := by
    exact_mod_cast hgood_nat
  rw [hcard_dom, Nat.cast_pow]
  linarith

/-- Step-2 protocol choice on `w = step2Width L` bits: `tipProtocol` when `2 * tipC * L + 4 ≤ U`,
otherwise `gkdProtocol`. -/
noncomputable def step2BaseProto (L U : Nat) :
    RandSMPProtocol (Fin (step2Width L) → Bool) (Fin (step2Width L) → Bool) Bool :=
  if 2 * tipC * L + 4 ≤ U then
    tipProtocol (step2Width L) L U
  else
    gkdProtocol (step2Width L) L

/-- Pullback of a randomized SMP protocol on `{0, 1}^w` to `{0, 1}^n` via random XOR block
hashing `xorBlockHash χ`. -/
noncomputable def step2HashedProto (n L U : Nat) :
    RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  have : Nonempty (Fin (step2Width L)) := by
    refine ⟨⟨0, ?_⟩⟩
    dsimp only [step2Width, simpTipU0]; positivity
  ((unifFinDist (Fin n → Fin (step2Width L))).prod (step2BaseProto L U)).map
    (fun p =>
      { c₁ := p.2.c₁
        c₂ := p.2.c₂
        aliceMsg := fun x => p.2.aliceMsg (xorBlockHash p.1 x)
        bobMsg := fun y => p.2.bobMsg (xorBlockHash p.1 y)
        charlie := p.2.charlie })

/-- Full unamplified `§3.4` parallel-OR protocol `parOrSMP (simplifiedTipProtocol n L) (step2HashedProto n L U)`. -/
noncomputable def kk16RawOrProtocol (n L U : Nat) :
    RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  parOrSMP (simplifiedTipProtocol n L) (step2HashedProto n L U)

/-- Amplified `144`-fold parallel-OR protocol for `Theorem 2` (`[KK16-E1]`, `[KK16-E4]`). -/
noncomputable def kk16FinalSMPProtocol (n L U : Nat) :
    RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  ampOrSMP (kk16RawOrProtocol n L U) 144

/-- Explicit universal leading constant in `kk16_theorem2_smp_upper_bound`. -/
def kk16UpperConst : Nat := 144 * (6 + 57 * (2 * tipC + 4))

/-- **KK16 `Theorem 2` (`MFCS Theorem 2` = `TR16 Theorem 1`, `[KK16-E1]`, `[KK16-E4]`):**
Under `GapHammingPromise n L U` (`L < U ≤ n`), there exists a public-coin `0`-error one-sided SMP
protocol (`kk16FinalSMPProtocol n L U`) achieving error `≤ 1 / 2` on `d(x, y) ≥ U` with total
communication cost at most `kk16UpperConst * (L^2 / U + 1) * Nat.clog 2 (L + 2)`. -/
theorem kk16_theorem2_smp_upper_bound (n L U : Nat) (hprom : GapHammingPromise n L U) :
    HasZeroSidedSMPCost n L U (1 / 2 : ℝ)
      (kk16UpperConst * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) := by
  have hLU : L < U := hprom.1
  have hU1 : 1 ≤ U := by omega
  have hw_log : Nat.clog 2 (step2Width L + 1) ≤ 28 * Nat.clog 2 (L + 2) := by
    have hL2 : 2 ≤ L + 2 := by omega
    have h4L : 4 * L + 2 ≤ 4 * (L + 2) := by omega
    have hw_bound : step2Width L + 1 ≤ (L + 2) ^ 28 := by
      dsimp only [step2Width, simpTipU0]
      have h8 : (4 * L + 2) ^ 8 ≤ 4 ^ 8 * (L + 2) ^ 8 := by
        calc (4 * L + 2) ^ 8 ≤ (4 * (L + 2)) ^ 8 := Nat.pow_le_pow_left h4L 8
          _ = 4 ^ 8 * (L + 2) ^ 8 := mul_pow 4 (L + 2) 8
      have hpow20 : 2 ^ 20 ≤ (L + 2) ^ 20 := Nat.pow_le_pow_left hL2 20
      have h1_le : 1 ≤ (L + 2) ^ 8 := Nat.pow_pos (by omega)
      calc 2 * (2 * (4 * L + 2) ^ 4) ^ 2 + 1
          = 8 * (4 * L + 2) ^ 8 + 1 := by ring
        _ ≤ 8 * (4 ^ 8 * (L + 2) ^ 8) + (L + 2) ^ 8 := by omega
        _ = (8 * 4 ^ 8 + 1) * (L + 2) ^ 8 := by ring
        _ ≤ 2 ^ 20 * (L + 2) ^ 8 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (L + 2) ^ 20 * (L + 2) ^ 8 := Nat.mul_le_mul_right _ hpow20
        _ = (L + 2) ^ 28 := by rw [← Nat.pow_add]
    have hpow28 : step2Width L + 1 ≤ 2 ^ (28 * Nat.clog 2 (L + 2)) := by
      calc step2Width L + 1 ≤ (L + 2) ^ 28 := hw_bound
        _ ≤ (2 ^ Nat.clog 2 (L + 2)) ^ 28 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 28
        _ = 2 ^ (28 * Nat.clog 2 (L + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow28
  have hc1 : 1 ≤ Nat.clog 2 (L + 2) := by
    by_contra h0
    have hz : Nat.clog 2 (L + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (L + 2)
    rw [hz, pow_zero] at hle
    omega
  have hstep2_cost : (step2BaseProto L U).cost ≤
      57 * (2 * tipC + 4) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
    dsimp only [step2BaseProto]
    split_ifs with hU
    · have hc := tipProtocol_cost_le (step2Width L) L U
      have hdiv_le : tipBlocks L U ≤ tipC * (L ^ 2 / U + 1) + 2 := by
        dsimp only [tipBlocks]
        have h1 : (tipC * L ^ 2 + U - 1) / U ≤ tipC * (L ^ 2 / U + 1) + 1 := by
          have hUmul : L ^ 2 < U * (L ^ 2 / U + 1) := by
            have h0 := Nat.lt_div_mul_add (a := L ^ 2) hU1
            rw [Nat.mul_comm] at h0
            rw [Nat.mul_add, Nat.mul_one]
            exact h0
          have htip_mul : tipC * L ^ 2 < tipC * (U * (L ^ 2 / U + 1)) :=
            Nat.mul_lt_mul_of_pos_left hUmul (by decide : 0 < tipC)
          have hlt : tipC * L ^ 2 + U - 1 < U * (tipC * (L ^ 2 / U + 1) + 2) := by
            calc tipC * L ^ 2 + U - 1 < tipC * (U * (L ^ 2 / U + 1)) + 2 * U := by omega
              _ = U * (tipC * (L ^ 2 / U + 1) + 2) := by ring
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
        omega
      calc (tipProtocol (step2Width L) L U).cost
          ≤ 2 * tipBlocks L U * Nat.clog 2 (step2Width L + 1) := hc
        _ ≤ 2 * (tipC * (L ^ 2 / U + 1) + 2) * (28 * Nat.clog 2 (L + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdiv_le) hw_log
        _ = 56 * (tipC * (L ^ 2 / U + 1) + 2) * Nat.clog 2 (L + 2) := by ring
        _ ≤ 57 * (2 * tipC + 4) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
            have hq1 : 1 ≤ L ^ 2 / U + 1 := Nat.succ_pos _
            have hinner_le : tipC * (L ^ 2 / U + 1) + 2 ≤ (2 * tipC + 4) * (L ^ 2 / U + 1) := by
              nlinarith
            have hmul1 := Nat.mul_le_mul_right (Nat.clog 2 (L + 2)) (Nat.mul_le_mul_left 56 hinner_le)
            have hmul2 : 56 * ((2 * tipC + 4) * (L ^ 2 / U + 1)) * Nat.clog 2 (L + 2) ≤
                57 * (2 * tipC + 4) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
              nlinarith
            exact le_trans (by linarith) hmul2
    · have hU_lt : U ≤ 2 * tipC * L + 3 := by omega
      have hL_bound : L ≤ (2 * tipC + 4) * (L ^ 2 / U + 1) := by
        by_cases hL0 : L = 0
        · subst hL0; positivity
        · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
          have h1 : L * U ≤ L * (2 * tipC * L + 3) := Nat.mul_le_mul_left L hU_lt
          have h2 : L * (2 * tipC * L + 3) ≤ (2 * tipC + 4) * L ^ 2 := by
            nlinarith [hL1, sq L]
          have h3 : L ^ 2 < U * (L ^ 2 / U + 1) := by
            have h0 := Nat.lt_div_mul_add (a := L ^ 2) hU1
            rw [Nat.mul_comm] at h0
            rw [Nat.mul_add, Nat.mul_one]
            exact h0
          have hmul : L * U < ((2 * tipC + 4) * (L ^ 2 / U + 1)) * U := by
            calc L * U ≤ (2 * tipC + 4) * L ^ 2 := le_trans h1 h2
              _ < (2 * tipC + 4) * (U * (L ^ 2 / U + 1)) :=
                  Nat.mul_lt_mul_of_pos_left h3 (by decide : 0 < 2 * tipC + 4)
              _ = ((2 * tipC + 4) * (L ^ 2 / U + 1)) * U := by ring
          exact (Nat.lt_of_mul_lt_mul_right hmul).le
      have hc := (gkdProtocol_cost_le (step2Width L) L).2
      calc (gkdProtocol (step2Width L) L).cost
          ≤ 2 * L * Nat.clog 2 (step2Width L + 1) + 4 := hc
        _ ≤ 2 * ((2 * tipC + 4) * (L ^ 2 / U + 1)) * (28 * Nat.clog 2 (L + 2)) + 4 := by
            have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL_bound) hw_log
            omega
        _ ≤ 57 * (2 * tipC + 4) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
            have hq : 1 ≤ (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) :=
              Nat.mul_pos (Nat.succ_pos _) hc1
            have h4le : 4 ≤ (2 * tipC + 4) * ((L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) := by
              calc 4 ≤ 2 * tipC + 4 := by decide
                _ = (2 * tipC + 4) * 1 := (Nat.mul_one _).symm
                _ ≤ (2 * tipC + 4) * ((L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) :=
                    Nat.mul_le_mul_left _ hq
            have h56 : 2 * ((2 * tipC + 4) * (L ^ 2 / U + 1)) * (28 * Nat.clog 2 (L + 2)) =
                56 * (2 * tipC + 4) * ((L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) := by ring
            have h57 : 57 * (2 * tipC + 4) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) =
                56 * (2 * tipC + 4) * ((L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) +
                  (2 * tipC + 4) * ((L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) := by ring
            omega
  have hhashed_cost : (step2HashedProto n L U).cost ≤ (step2BaseProto L U).cost := by
    refine RandSMPProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    dsimp only [FinDist.prod] at hp
    obtain ⟨e₁, _, hmap⟩ := List.mem_flatMap.mp hp
    obtain ⟨e₂, he₂, hpair⟩ := List.mem_map.mp hmap
    have hp22 : p.2.2 = e₂.2 := by rw [← hpair]
    dsimp only [DetSMPProtocol.cost]
    rw [hp22]
    exact (step2BaseProto L U).cost_le_cost e₂ he₂
  have hcost_tot : (kk16FinalSMPProtocol n L U).cost ≤
      kk16UpperConst * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
    have hamp := ampOrSMP_cost_le (kk16RawOrProtocol n L U) 144
    have hpar := parOrSMP_cost_le (simplifiedTipProtocol n L) (step2HashedProto n L U)
    have htip := (simplifiedTipProtocol_cost_le n L).2
    have hraw : (kk16RawOrProtocol n L U).cost ≤
        (6 + 57 * (2 * tipC + 4)) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
      calc (kk16RawOrProtocol n L U).cost
          ≤ (simplifiedTipProtocol n L).cost + (step2HashedProto n L U).cost := hpar
        _ ≤ 6 * Nat.clog 2 (L + 2) + (step2BaseProto L U).cost := Nat.add_le_add htip hhashed_cost
        _ ≤ 6 * Nat.clog 2 (L + 2) + 57 * (2 * tipC + 4) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) :=
            Nat.add_le_add_left hstep2_cost _
        _ ≤ (6 + 57 * (2 * tipC + 4)) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
            have h1 : 1 ≤ L ^ 2 / U + 1 := Nat.le_add_left 1 _
            nlinarith
    calc (kk16FinalSMPProtocol n L U).cost
        ≤ 144 * (kk16RawOrProtocol n L U).cost := hamp
      _ ≤ 144 * ((6 + 57 * (2 * tipC + 4)) * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) :=
          Nat.mul_le_mul_left 144 hraw
      _ = kk16UpperConst * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2) := by
          dsimp only [kk16UpperConst]; ring
  have hzero : ∀ x y : Fin n → Bool, hammingDist x y ≤ L →
      (kk16FinalSMPProtocol n L U).outProb x y false = 1 := by
    intro x y hxy
    have : Nonempty (Fin (step2Width L)) := by
      refine ⟨⟨0, ?_⟩⟩
      dsimp only [step2Width, simpTipU0]; positivity
    refine ampOrSMP_outProb_false_one _ x y ?_ 144
    dsimp only [kk16RawOrProtocol]
    rw [parOrSMP_outProb_false, simplifiedTipProtocol_zero_err n L x y hxy, one_mul]
    dsimp only [RandSMPProtocol.outProb, step2HashedProto]
    rw [FinDist.expect_map, FinDist.expect_prod]
    trans (unifFinDist (Fin n → Fin (step2Width L))).expect (fun _ => (1 : ℝ))
    · refine FinDist.expect_congr _ fun e _ => ?_
      have hdist : hammingDist (xorBlockHash e.2 x) (xorBlockHash e.2 y) ≤ L :=
        le_trans (hammingDist_xorBlockHash e.2 x y).1 hxy
      have hstep2_zero : (step2BaseProto L U).outProb (xorBlockHash e.2 x) (xorBlockHash e.2 y) false = 1 := by
        dsimp only [step2BaseProto]
        split_ifs
        · exact tipProtocol_zero_err (step2Width L) L U _ _ hdist
        · exact gkdProtocol_zero_err (step2Width L) L _ _ hdist
      dsimp only [RandSMPProtocol.outProb, DetSMPProtocol.eval] at hstep2_zero
      exact hstep2_zero
    · exact (unifFinDist _).expect_const 1
  have herr : ∀ x y : Fin n → Bool, U ≤ hammingDist x y →
      (kk16FinalSMPProtocol n L U).outProb x y false ≤ 1 / 2 := by
    intro x y hxy
    refine ampOrSMP_err_le_half _ x y (δ := (1 / 144 : ℝ)) (by norm_num) (by norm_num) ?_ (by norm_num)
    dsimp only [kk16RawOrProtocol]
    rw [parOrSMP_outProb_false]
    have h1_bnd := (simplifiedTipProtocol n L).outProb_bounds x y false
    have h2_bnd := (step2HashedProto n L U).outProb_bounds x y false
    by_cases hU0 : simpTipU0 L ≤ hammingDist x y
    · have hdet1 := simplifiedTipProtocol_detect n L x y hU0
      calc (simplifiedTipProtocol n L).outProb x y false * (step2HashedProto n L U).outProb x y false
          ≤ (1 - 1 / 48) * 1 := mul_le_mul hdet1 h2_bnd.2 h2_bnd.1 (by norm_num)
        _ ≤ 1 - 1 / 144 := by norm_num
    · have hltU0 : hammingDist x y < simpTipU0 L := Nat.lt_of_not_le hU0
      let D := Finset.univ.filter fun i : Fin n => x i ≠ y i
      have hD : D.card < simpTipU0 L := hltU0
      have hinj_prob := prob_injOn_xorBlock_ge_half D hD
      have hstep2_good : ∀ χ : Fin n → Fin (step2Width L),
          Set.InjOn χ (D : Set (Fin n)) →
          (step2BaseProto L U).outProb (xorBlockHash χ x) (xorBlockHash χ y) false ≤ 1 - 1 / 72 := by
        intro χ hχ
        have hdist : U ≤ hammingDist (xorBlockHash χ x) (xorBlockHash χ y) := by
          rw [(hammingDist_xorBlockHash χ x y).2 hχ]
          exact hxy
        dsimp only [step2BaseProto]
        split_ifs with hU
        · exact le_trans (tipProtocol_detect_ge (step2Width L) L U hLU hU _ _ hdist) (by norm_num)
        · have hgtL : L < hammingDist (xorBlockHash χ x) (xorBlockHash χ y) :=
            lt_of_lt_of_le hLU hdist
          exact le_trans (gkdProtocol_err_le_quarter (step2Width L) L _ _ hgtL) (by norm_num)
      have hdet2 : (step2HashedProto n L U).outProb x y false ≤ 1 - 1 / 144 := by
        have hpt : ∀ χ : Fin n → Fin (step2Width L),
            (step2BaseProto L U).outProb (xorBlockHash χ x) (xorBlockHash χ y) false ≤
              1 - (if Set.InjOn χ (D : Set (Fin n)) then (1 / 72 : ℝ) else 0) := by
          intro χ
          by_cases hχ : Set.InjOn χ (D : Set (Fin n))
          · simp only [hχ, ↓reduceIte]; exact hstep2_good χ hχ
          · simp only [hχ, ↓reduceIte, sub_zero]
            exact ((step2BaseProto L U).outProb_bounds _ _ false).2
        have hnot : (unifFinDist (Fin n → Fin (step2Width L))).expect
            (fun χ => if Set.InjOn χ (D : Set (Fin n)) then (1 / 72 : ℝ) else 0) ≥ 1 / 144 := by
          have hc := (unifFinDist (Fin n → Fin (step2Width L))).expect_const_mul (1 / 72)
            (fun χ => if decide (Set.InjOn χ (D : Set (Fin n))) = true then (1 : ℝ) else 0)
          have hinj' : (1 / 2 : ℝ) ≤ (unifFinDist (Fin n → Fin (step2Width L))).expect
              (fun χ => if decide (Set.InjOn χ (D : Set (Fin n))) = true then (1 : ℝ) else 0) :=
            hinj_prob
          have heq : (unifFinDist (Fin n → Fin (step2Width L))).expect
              (fun χ => if Set.InjOn χ (D : Set (Fin n)) then (1 / 72 : ℝ) else 0) =
              (1 / 72 : ℝ) * (unifFinDist (Fin n → Fin (step2Width L))).expect
                (fun χ => if decide (Set.InjOn χ (D : Set (Fin n))) = true then (1 : ℝ) else 0) := by
            rw [← hc]
            refine FinDist.expect_congr _ fun e _ => by
              by_cases h : Set.InjOn e.2 (D : Set (Fin n)) <;> simp [h]
          rw [heq]
          linarith
        dsimp only [RandSMPProtocol.outProb, step2HashedProto]
        rw [FinDist.expect_map, FinDist.expect_prod]
        calc (unifFinDist (Fin n → Fin (step2Width L))).expect (fun χ =>
              (step2BaseProto L U).expect fun τ =>
                if τ.eval (xorBlockHash χ x) (xorBlockHash χ y) = false then (1 : ℝ) else 0)
            ≤ (unifFinDist (Fin n → Fin (step2Width L))).expect (fun χ =>
                1 - (if Set.InjOn χ (D : Set (Fin n)) then (1 / 72 : ℝ) else 0)) := by
              refine FinDist.expect_le_expect _ fun e _ => hpt e.2
          _ = 1 - (unifFinDist (Fin n → Fin (step2Width L))).expect
                (fun χ => if Set.InjOn χ (D : Set (Fin n)) then (1 / 72 : ℝ) else 0) := by
              dsimp only [FinDist.expect]
              have hfold : ∀ (l : List (ℝ × (Fin n → Fin (step2Width L)))),
                  (l.map fun e => e.1 * (1 - if Set.InjOn e.2 (D : Set (Fin n)) then (1 / 72 : ℝ) else 0)).sum =
                    (l.map Prod.fst).sum -
                      (l.map fun e => e.1 * if Set.InjOn e.2 (D : Set (Fin n)) then (1 / 72 : ℝ) else 0).sum := by
                intro l
                induction l with
                | nil => simp
                | cons e rest ih => simp only [List.map_cons, List.sum_cons]; linarith
              rw [hfold, (unifFinDist (Fin n → Fin (step2Width L))).sum_one]
          _ ≤ 1 - 1 / 144 := by linarith
      calc (simplifiedTipProtocol n L).outProb x y false * (step2HashedProto n L U).outProb x y false
          ≤ 1 * (1 - 1 / 144) := mul_le_mul h1_bnd.2 hdet2 h2_bnd.1 zero_le_one
        _ = 1 - 1 / 144 := one_mul _
  exact ⟨kk16FinalSMPProtocol n L U, hcost_tot, hzero, herr⟩

/-! ## Section 4: Marton + Zero-Padding + Bit-Flip Lower Bounds (`Theorem 3`, `Corollary 4`) -/

/-- One-sided `1`-error (`R^1_ε`) interactive communication complexity predicate for `GHD^n_{L, U}`:
error at most `ε` on `d ≤ L`, and exact `0`-error (`always true`) on `U ≤ d`. -/
def HasOneSided0CCCost (n L U : Nat) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
    P.cost ≤ c ∧
    (∀ x y, hammingDist x y ≤ L → P.fnErrProb (fun _ _ => false) x y ≤ ε) ∧
    (∀ x y, U ≤ hammingDist x y → P.fnErrProb (fun _ _ => true) x y = 0)

-- Monochromatic leaf index in a deterministic `DetCommProtocol`.
private def detLeafId {X Y α : Type} : DetCommProtocol X Y α → X → Y → Nat
  | .leaf _, _, _ => 0
  | .alice f l r, x, y => if f x then l.leafCount + detLeafId r x y else detLeafId l x y
  | .bob g l r, x, y => if g y then l.leafCount + detLeafId r x y else detLeafId l x y

private theorem detLeafId_lt_leafCount {X Y α : Type} :
    ∀ (τ : DetCommProtocol X Y α) (x : X) (y : Y), detLeafId τ x y < τ.leafCount
  | .leaf _, _, _ => by simp [detLeafId, DetCommProtocol.leafCount]
  | .alice f l r, x, y => by
      dsimp only [detLeafId, DetCommProtocol.leafCount]
      have hL := detLeafId_lt_leafCount l x y
      have hR := detLeafId_lt_leafCount r x y
      split_ifs <;> omega
  | .bob g l r, x, y => by
      dsimp only [detLeafId, DetCommProtocol.leafCount]
      have hL := detLeafId_lt_leafCount l x y
      have hR := detLeafId_lt_leafCount r x y
      split_ifs <;> omega

private theorem detLeafId_rect_eval {X Y α : Type} :
    ∀ (τ : DetCommProtocol X Y α) (x₁ x₂ : X) (y₁ y₂ : Y),
      detLeafId τ x₁ y₁ = detLeafId τ x₂ y₂ → τ.eval x₁ y₂ = τ.eval x₁ y₁
  | .leaf _, _, _, _, _, _ => rfl
  | .alice f l r, x₁, x₂, y₁, y₂, h => by
      dsimp only [detLeafId, DetCommProtocol.eval] at h ⊢
      have hL1 := detLeafId_lt_leafCount l x₁ y₁
      have hL2 := detLeafId_lt_leafCount l x₂ y₂
      by_cases hx1 : f x₁ <;> by_cases hx2 : f x₂
      · simp only [hx1, hx2, ↓reduceIte] at h ⊢
        exact detLeafId_rect_eval r x₁ x₂ y₁ y₂ (by omega)
      · simp only [hx1, hx2, ↓reduceIte, Bool.false_eq_true] at h
        omega
      · simp only [hx1, hx2, ↓reduceIte, Bool.false_eq_true] at h
        omega
      · simp only [hx1, hx2, ↓reduceIte, Bool.false_eq_true] at h ⊢
        exact detLeafId_rect_eval l x₁ x₂ y₁ y₂ h
  | .bob g l r, x₁, x₂, y₁, y₂, h => by
      dsimp only [detLeafId, DetCommProtocol.eval] at h ⊢
      have hL1 := detLeafId_lt_leafCount l x₁ y₁
      have hL2 := detLeafId_lt_leafCount l x₂ y₂
      by_cases hy1 : g y₁ <;> by_cases hy2 : g y₂
      · simp only [hy1, hy2, ↓reduceIte] at h ⊢
        exact detLeafId_rect_eval r x₁ x₂ y₁ y₂ (by omega)
      · simp only [hy1, hy2, ↓reduceIte, Bool.false_eq_true] at h
        omega
      · simp only [hy1, hy2, ↓reduceIte, Bool.false_eq_true] at h
        omega
      · simp only [hy1, hy2, ↓reduceIte, Bool.false_eq_true] at h ⊢
        exact detLeafId_rect_eval l x₁ x₂ y₁ y₂ h

-- Positive-weight support extraction from `FinDist.expect` inequality.
private theorem exists_pos_entry_of_expect_ge {α : Type} (P : FinDist α) (g : α → ℝ) (B : ℝ)
    (hle : B ≤ P.expect g) :
    ∃ e ∈ P.entries, 0 < e.1 ∧ B ≤ g e.2 := by
  by_contra hno
  push Not at hno
  have hlt : P.expect g < B := by
    have hpt : ∀ e ∈ P.entries, e.1 * g e.2 ≤ e.1 * B := by
      intro e he
      rcases (P.nonneg e he).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hno e he hpos).le hpos.le
    -- Strictness: at least one entry has `0 < e.1` since `∑ e.1 = 1`.
    have hex_pos : ∃ e ∈ P.entries, 0 < e.1 := by
      by_contra h0
      push Not at h0
      have hall0 : ∀ e ∈ P.entries, e.1 = 0 := fun e he => le_antisymm (h0 e he) (P.nonneg e he)
      have hsum0_list : ∀ (l : List (ℝ × α)), (∀ e ∈ l, e.1 = 0) → (l.map Prod.fst).sum = 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons e rest ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [hl e List.mem_cons_self, ih (fun e' he' => hl e' (List.mem_cons_of_mem e he'))]
            ring
      have hsum0 := hsum0_list P.entries hall0
      linarith [P.sum_one]
    obtain ⟨e0, he0, hp0⟩ := hex_pos
    have hstrict : P.expect g < P.expect (fun _ => B) := by
      dsimp only [FinDist.expect]
      have hlist : ∀ (l : List (ℝ × α)),
          e0 ∈ l → (∀ e ∈ l, e.1 * g e.2 ≤ e.1 * B) →
          e0.1 * g e0.2 < e0.1 * B →
          (l.map fun e => e.1 * g e.2).sum < (l.map fun e => e.1 * B).sum := by
        intro l hmem hl hlt0
        induction l with
        | nil => cases hmem
        | cons e rest ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact add_lt_add_of_lt_of_le hlt0 (by
                have hrest_le : ∀ e' ∈ rest, e'.1 * g e'.2 ≤ e'.1 * B := fun e' he' =>
                  hl e' (List.mem_cons_of_mem e0 he')
                clear ih hlt0 hl hpt hmem
                induction rest with
                | nil => simp
                | cons e' r' ihr =>
                    simp only [List.map_cons, List.sum_cons]
                    exact add_le_add (hrest_le e' List.mem_cons_self)
                      (ihr fun e'' he'' => hrest_le e'' (List.mem_cons_of_mem e' he'')))
            · exact add_lt_add_of_le_of_lt (hl e List.mem_cons_self)
                (ih hrest fun e' he' => hl e' (List.mem_cons_of_mem e he'))
      exact hlist P.entries he0 hpt (mul_lt_mul_of_pos_left (hno e0 he0 hp0) hp0)
    rw [P.expect_const] at hstrict
    exact hstrict
  linarith

-- Strict positivity of weighted list sum when one member has positive weight and value.
private theorem list_sum_nonneg_pos_of_mem {α : Type} {a₀ : α} {w₀ : ℝ}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hw₀ : 0 < w₀) (hf₀ : 0 < f a₀) :
    ∀ l : List (ℝ × α), (∀ e ∈ l, 0 ≤ e.1) → (w₀, a₀) ∈ l →
      0 < (l.map fun e => e.1 * f e.2).sum
  | [], _, hmem => by cases hmem
  | e :: rest, hnn, hmem => by
      simp only [List.map_cons, List.sum_cons]
      have hrest_nn : 0 ≤ (rest.map fun e => e.1 * f e.2).sum :=
        List.sum_nonneg fun z hz => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hz
          exact mul_nonneg (hnn e' (List.mem_cons_of_mem e he')) (hf e'.2)
      have _he_nn : 0 ≤ e.1 * f e.2 := mul_nonneg (hnn e List.mem_cons_self) (hf e.2)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · linarith [mul_pos hw₀ hf₀]
      · linarith [list_sum_nonneg_pos_of_mem hf hw₀ hf₀ rest
          (fun e' he' => hnn e' (List.mem_cons_of_mem e he')) hrest]

/-- **KK16 `Theorem 3` (`MFCS Theorem 3` = `TR16 Theorem 2`):**
For all `n, U, c : Nat` with `1 ≤ U ≤ n`, any `R^1_{1/2}(GHD^n_{0, U})` randomized protocol
satisfies `((n - U : ℝ)^2 / n + 1) / 6 ≤ c`. -/
theorem kk16_theorem3_ghd0U_lower_bound (n U c : Nat) (hU1 : 1 ≤ U) (hUn : U ≤ n)
    (hcost : HasOneSided0CCCost n 0 U (1 / 2 : ℝ) c) :
    (((n : ℝ) - (U : ℝ)) ^ 2 / (n : ℝ) + 1) / 6 ≤ (c : ℝ) := by
  classical
  obtain ⟨P, hP_cost, hP_diag, hP_far⟩ := hcost
  let g (τ : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool) : ℝ :=
    ((Finset.univ.filter fun x : Fin n → Bool => τ.eval x x = false).card : ℝ)
  have hdiag_ge : ∀ x : Fin n → Bool,
      (1 / 2 : ℝ) ≤ P.expect (fun τ => if τ.eval x x = false then (1 : ℝ) else 0) := by
    intro x
    have hd0 : hammingDist x x ≤ 0 := by simp [hammingDist]
    have herr := hP_diag x x hd0
    have hsum1 : P.expect (fun τ => if τ.eval x x = false then (1 : ℝ) else 0) +
        P.fnErrProb (fun _ _ => false) x x = 1 := by
      dsimp only [RandCommProtocol.fnErrProb]
      exact finDist_expect_add_eq_one P _ _ fun τ => by cases τ.eval x x <;> simp
    linarith
  have hsum_ge : (2 ^ n : ℝ) / 2 ≤ P.expect g := by
    have hswap : (∑ x : Fin n → Bool,
        P.expect (fun τ => if τ.eval x x = false then (1 : ℝ) else 0)) = P.expect g := by
      dsimp only [FinDist.expect, g]
      induction P.entries with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          rw [ih, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          congr 1
          refine congrArg (fun z => e.1 * z) (Finset.sum_congr rfl fun x _ => ?_)
          cases e.2.eval x x <;> simp
    have h1 : (∑ _x : Fin n → Bool, (1 / 2 : ℝ)) ≤
        ∑ x : Fin n → Bool, P.expect (fun τ => if τ.eval x x = false then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun x _ => hdiag_ge x
    rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    linarith
  obtain ⟨⟨p, τ⟩, he_mem, hp_pos, hτ_ge⟩ := exists_pos_entry_of_expect_ge P g ((2 ^ n : ℝ) / 2) hsum_ge
  have hτ_cost : τ.ccCost ≤ c := le_trans (P.ccCost_le_cost (p, τ) he_mem) hP_cost
  have hτ_far : ∀ x y : Fin n → Bool, U ≤ hammingDist x y → τ.eval x y = true := by
    intro x y hxy
    have h0 := hP_far x y hxy
    by_contra hne
    have hfalse : τ.eval x y = false := Bool.eq_false_iff.mpr hne
    have hpos_err : 0 < P.fnErrProb (fun _ _ => true) x y := by
      have hfn_eq : P.fnErrProb (fun _ _ => true) x y =
          P.expect (fun τ' => if τ'.eval x y = true then (0 : ℝ) else 1) := by
        dsimp only [RandCommProtocol.fnErrProb]
        exact P.expect_congr fun e _ => by cases e.2.eval x y <;> simp
      rw [hfn_eq]
      dsimp only [FinDist.expect]
      exact list_sum_nonneg_pos_of_mem
        (f := fun τ' => if τ'.eval x y = true then (0 : ℝ) else 1)
        (fun τ' => by by_cases h : τ'.eval x y = true <;> simp [h])
        hp_pos (by simp [hfalse]) P.entries P.nonneg he_mem
    linarith
  have h1_le_cost : 1 ≤ τ.ccCost := by
    have hne0 : 0 < (Finset.univ.filter fun x : Fin n → Bool => τ.eval x x = false).card := by
      have hpos : (0 : ℝ) < g τ := lt_of_lt_of_le (by positivity) hτ_ge
      exact Nat.cast_pos.mp hpos
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hne0
    have hx₀_false : τ.eval x₀ x₀ = false := (Finset.mem_filter.mp hx₀).2
    have hflip_dist : hammingDist (flipCube x₀) x₀ = n := by
      rw [show flipCube x₀ = fun i => !(x₀ i) from rfl, hammingDist_flip_left,
        show hammingDist x₀ x₀ = 0 by simp [hammingDist]]
      omega
    have hy₀_true : τ.eval (flipCube x₀) x₀ = true :=
      hτ_far (flipCube x₀) x₀ (by rw [hflip_dist]; exact hUn)
    by_contra hc0
    have hz : τ.ccCost = 0 := by omega
    have hconst : ∀ a b c d, τ.eval a b = τ.eval c d := by
      intro a b c d
      cases τ with
      | leaf _ => rfl
      | alice _ _ _ => simp [DetCommProtocol.ccCost] at hz
      | bob _ _ _ => simp [DetCommProtocol.ccCost] at hz
    have heq := hconst x₀ x₀ (flipCube x₀) x₀
    rw [hx₀_false, hy₀_true] at heq
    exact Bool.noConfusion heq
  let leafSet (ℓ : Fin τ.leafCount) : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool => τ.eval x x = false ∧ detLeafId τ x x = ℓ.val
  have hleaf_diam : ∀ ℓ : Fin τ.leafCount,
      ∀ x ∈ leafSet ℓ, ∀ y ∈ leafSet ℓ, hammingDist x y < U := by
    intro ℓ x hx y hy
    simp only [leafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hge
    have hU : U ≤ hammingDist x y := Nat.le_of_not_lt hge
    have htrue : τ.eval x y = true := hτ_far x y hU
    have heq : τ.eval x y = τ.eval x x :=
      detLeafId_rect_eval τ x y x y (hx.2.trans hy.2.symm)
    rw [hx.1] at heq
    rw [htrue] at heq
    exact Bool.noConfusion heq
  have hleaf_card : ∀ ℓ : Fin τ.leafCount,
      ((leafSet ℓ).card : ℝ) <
        (2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) :=
    fun ℓ => kk16_finite_marton_empty_or_card_lt hU1 hUn (leafSet ℓ) (hleaf_diam ℓ)
  have hsum_leaf : (Finset.univ.filter fun x : Fin n → Bool => τ.eval x x = false).card =
      ∑ ℓ : Fin τ.leafCount, (leafSet ℓ).card := by
    have hpart : (Finset.univ.filter fun x : Fin n → Bool => τ.eval x x = false) =
        Finset.univ.biUnion leafSet := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, leafSet]
      constructor
      · intro hx
        exact ⟨⟨detLeafId τ x x, detLeafId_lt_leafCount τ x x⟩, hx, rfl⟩
      · rintro ⟨ℓ, hx, _⟩; exact hx
    have hdisj : ((Finset.univ : Finset (Fin τ.leafCount)) :
        Set (Fin τ.leafCount)).PairwiseDisjoint leafSet := by
      intro ℓ₁ _ ℓ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [leafSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (Fin.ext (hx1.2.symm.trans hx2.2))
    rw [hpart, Finset.card_biUnion (fun ℓ₁ h1 ℓ₂ h2 hne => hdisj h1 h2 hne)]
  have hpow_lt : (2 ^ n : ℝ) / 2 <
      (2 ^ τ.ccCost : ℝ) * ((2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)))) := by
    have : Nonempty (Fin τ.leafCount) := ⟨⟨0, τ.leafCount_pos⟩⟩
    have hlt_sum : ∑ ℓ : Fin τ.leafCount, ((leafSet ℓ).card : ℝ) <
        ∑ _ℓ : Fin τ.leafCount,
          (2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ℓ _ => hleaf_card ℓ
    have hτ_le_pow : (τ.leafCount : ℝ) ≤ (2 ^ τ.ccCost : ℝ) := by
      exact_mod_cast τ.leafCount_le_two_pow_ccCost
    calc (2 ^ n : ℝ) / 2 ≤ g τ := hτ_ge
      _ = ∑ ℓ : Fin τ.leafCount, ((leafSet ℓ).card : ℝ) := by
          dsimp only [g]; rw [hsum_leaf, Nat.cast_sum]
      _ < (τ.leafCount : ℝ) * ((2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)))) := by
          simpa using hlt_sum
      _ ≤ (2 ^ τ.ccCost : ℝ) * ((2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right hτ_le_pow (by positivity)
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hexp_pos : 0 < Real.exp (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) := Real.exp_pos _
  have h1_lt : Real.exp (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) < 2 * (2 ^ τ.ccCost : ℝ) := by
    have hdiv := lt_of_mul_lt_mul_left (by linarith [hpow_lt] :
      (2 ^ n : ℝ) * (1 / 2) <
        (2 ^ n : ℝ) * ((2 ^ τ.ccCost : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)))))
      h2n_pos.le
    rw [show -((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)) =
      -(((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) by ring, Real.exp_neg] at hdiv
    have hmul := mul_lt_mul_of_pos_right hdiv hexp_pos
    have hcanc : (2 ^ τ.ccCost : ℝ) *
        (Real.exp (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))))⁻¹ *
        Real.exp (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) = (2 ^ τ.ccCost : ℝ) := by
      field_simp [hexp_pos.ne']
    rw [hcanc] at hmul
    linarith
  have hlog2_lt_one : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hlog_bnd : ((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)) < ((τ.ccCost + 1 : Nat) : ℝ) := by
    have hl := Real.log_lt_log (Real.exp_pos _) h1_lt
    rw [Real.log_exp] at hl
    have hpow2 : (2 : ℝ) * (2 ^ τ.ccCost : ℝ) = (2 : ℝ) ^ (τ.ccCost + 1) := by
      rw [pow_succ']
    rw [hpow2, Real.log_pow] at hl
    have hmul : ((τ.ccCost + 1 : Nat) : ℝ) * Real.log 2 < ((τ.ccCost + 1 : Nat) : ℝ) * 1 := by
      refine mul_lt_mul_of_pos_left hlog2_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _))
    linarith
  have hcc_real : (τ.ccCost : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hτ_cost
  have h1_real : (1 : ℝ) ≤ (τ.ccCost : ℝ) := by exact_mod_cast h1_le_cost
  have hquad : ((n : ℝ) - (U : ℝ)) ^ 2 / (4 * (n : ℝ)) < (τ.ccCost : ℝ) := by
    have h2 : ((τ.ccCost + 1 : Nat) : ℝ) ≤ 2 * (τ.ccCost : ℝ) := by push_cast; linarith
    have hlt2 : ((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)) < 2 * (τ.ccCost : ℝ) := lt_of_lt_of_le hlog_bnd h2
    have hhalf : ((n : ℝ) - (U : ℝ)) ^ 2 / (4 * (n : ℝ)) =
        (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) / 2 := by ring
    linarith
  have hdiv4 : ((n : ℝ) - (U : ℝ)) ^ 2 / (4 * (n : ℝ)) < (c : ℝ) := lt_of_lt_of_le hquad hcc_real
  have h1c : (1 : ℝ) ≤ (c : ℝ) := le_trans h1_real hcc_real
  have h6eq : (((n : ℝ) - (U : ℝ)) ^ 2 / (n : ℝ) + 1) / 6 =
      (4 * (((n : ℝ) - (U : ℝ)) ^ 2 / (4 * (n : ℝ))) + 1) / 6 := by ring
  linarith [h6eq, hdiv4, h1c]

-- Pad a `Fin U → Bool` word with `false` on indices `≥ U` to obtain a `Fin n → Bool` word.
private def zeroPadCube {U n : Nat} (x : Fin U → Bool) : Fin n → Bool :=
  fun i => if h : i.val < U then x ⟨i.val, h⟩ else false

private theorem hammingDist_zeroPadCube {U n : Nat} (hUn : U ≤ n) (x y : Fin U → Bool) :
    hammingDist (zeroPadCube x : Fin n → Bool) (zeroPadCube y) = hammingDist x y := by
  unfold hammingDist
  let emb : Fin U ↪ Fin n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hUn⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩
  have hmap : (Finset.univ.filter fun i : Fin U => x i ≠ y i).map emb =
      Finset.univ.filter fun i : Fin n =>
        (zeroPadCube x : Fin n → Bool) i ≠ (zeroPadCube y : Fin n → Bool) i := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj_lt : (emb j).val < U := j.isLt
      simp only [zeroPadCube, hj_lt, ↓reduceDIte]
      exact hj
    · intro hi
      by_cases hlt : i.val < U
      · simp only [zeroPadCube, hlt, ↓reduceDIte] at hi
        exact ⟨⟨i.val, hlt⟩, hi, Fin.ext rfl⟩
      · simp [zeroPadCube, hlt] at hi
  rw [← hmap, Finset.card_map]

-- Lift a deterministic protocol on `{0, 1}^n` to `{0, 1}^U` via zero-padding, Alice flip, and
-- negated output.
private def liftZeroPadFlipDet (U : Nat) {n : Nat} :
    DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool →
      DetCommProtocol (Fin U → Bool) (Fin U → Bool) Bool
  | .leaf out => .leaf (!out)
  | .alice f l r => .alice (fun x => f (zeroPadCube (flipCube x)))
      (liftZeroPadFlipDet U l) (liftZeroPadFlipDet U r)
  | .bob g l r => .bob (fun y => g (zeroPadCube y))
      (liftZeroPadFlipDet U l) (liftZeroPadFlipDet U r)

private theorem liftZeroPadFlipDet_eval (U : Nat) {n : Nat} :
    ∀ (τ : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool) (x y : Fin U → Bool),
      (liftZeroPadFlipDet U τ).eval x y = !(τ.eval (zeroPadCube (flipCube x)) (zeroPadCube y))
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      dsimp only [liftZeroPadFlipDet, DetCommProtocol.eval]
      by_cases h : f (zeroPadCube (flipCube x)) = true
      · simp [h, liftZeroPadFlipDet_eval]
      · simp [h, liftZeroPadFlipDet_eval]
  | .bob g l r, x, y => by
      dsimp only [liftZeroPadFlipDet, DetCommProtocol.eval]
      by_cases h : g (zeroPadCube y) = true
      · simp [h, liftZeroPadFlipDet_eval]
      · simp [h, liftZeroPadFlipDet_eval]

private theorem liftZeroPadFlipDet_ccCost (U : Nat) {n : Nat} :
    ∀ (τ : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool),
      (liftZeroPadFlipDet U τ).ccCost = τ.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      dsimp only [liftZeroPadFlipDet, DetCommProtocol.ccCost]
      rw [liftZeroPadFlipDet_ccCost U l, liftZeroPadFlipDet_ccCost U r]
  | .bob _ l r => by
      dsimp only [liftZeroPadFlipDet, DetCommProtocol.ccCost]
      rw [liftZeroPadFlipDet_ccCost U l, liftZeroPadFlipDet_ccCost U r]

/-- **KK16 `Corollary 4` (`MFCS Corollary 4`):**
For ALL `n, L, U, c : Nat` with `GapHammingPromise n L U` (`L < U ≤ n`), any `R^0_{1/2}(GHD^n_{L, U})`
(and hence any `R^{0, ∥}_{1/2}(GHD^n_{L, U})`) protocol satisfies `(L^2 / U + 1) / 6 ≤ c`. -/
theorem kk16_corollary4_ghdLU_lower_bound (n L U c : Nat) (hprom : GapHammingPromise n L U)
    (hcost : HasZeroSidedCCCost n L U (1 / 2 : ℝ) c) :
    ((L : ℝ) ^ 2 / (U : ℝ) + 1) / 6 ≤ (c : ℝ) := by
  obtain ⟨hLU, hUn⟩ := hprom
  obtain ⟨P, hP_cost, hP_small, hP_large⟩ := hcost
  let P' : RandCommProtocol (Fin U → Bool) (Fin U → Bool) Bool := P.map (liftZeroPadFlipDet U)
  have hP'_cost : P'.cost ≤ c := by
    refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [liftZeroPadFlipDet_ccCost]
    exact le_trans (P.ccCost_le_cost e₀ he₀) hP_cost
  have hP'_diag : ∀ x y : Fin U → Bool, hammingDist x y ≤ 0 →
      P'.fnErrProb (fun _ _ => false) x y ≤ 1 / 2 := by
    intro x y hxy
    have hpad_dist : U ≤ hammingDist (zeroPadCube (flipCube x) : Fin n → Bool) (zeroPadCube y) := by
      rw [hammingDist_zeroPadCube hUn, show flipCube x = fun i => !(x i) from rfl, hammingDist_flip_left]
      omega
    have h1 := hP_large (zeroPadCube (flipCube x)) (zeroPadCube y) hpad_dist
    have heq : P'.fnErrProb (fun _ _ => false) x y =
        P.fnErrProb (fun _ _ => true) (zeroPadCube (flipCube x)) (zeroPadCube y) := by
      dsimp only [RandCommProtocol.fnErrProb, P']
      rw [FinDist.expect_map]
      refine P.expect_congr fun e _ => ?_
      rw [liftZeroPadFlipDet_eval]
      cases e.2.eval (zeroPadCube (flipCube x)) (zeroPadCube y) <;> simp
    rw [heq]
    exact h1
  have hP'_far : ∀ x y : Fin U → Bool, U - L ≤ hammingDist x y →
      P'.fnErrProb (fun _ _ => true) x y = 0 := by
    intro x y hxy
    have hpad_dist : hammingDist (zeroPadCube (flipCube x) : Fin n → Bool) (zeroPadCube y) ≤ L := by
      rw [hammingDist_zeroPadCube hUn, show flipCube x = fun i => !(x i) from rfl, hammingDist_flip_left]
      omega
    have h0 := hP_small (zeroPadCube (flipCube x)) (zeroPadCube y) hpad_dist
    have heq : P'.fnErrProb (fun _ _ => true) x y =
        P.fnErrProb (fun _ _ => false) (zeroPadCube (flipCube x)) (zeroPadCube y) := by
      dsimp only [RandCommProtocol.fnErrProb, P']
      rw [FinDist.expect_map]
      refine P.expect_congr fun e _ => ?_
      rw [liftZeroPadFlipDet_eval]
      cases e.2.eval (zeroPadCube (flipCube x)) (zeroPadCube y) <;> simp
    rw [heq]
    exact h0
  have hlb := kk16_theorem3_ghd0U_lower_bound U (U - L) c (by omega) (Nat.sub_le U L)
    ⟨P', hP'_cost, hP'_diag, hP'_far⟩
  have hsub_eq : (U : ℝ) - ((U - L : Nat) : ℝ) = (L : ℝ) := by
    rw [Nat.cast_sub hLU.le]
    ring
  rw [hsub_eq] at hlb
  exact hlb

/-- **Tight KK16 Main Theorem (`R^{0, ∥}_{1/2}(GHD^n_{L, U}) = Θ̃(L^2 / U + 1)`):**
Simultaneously packages the `O((L^2 / U + 1) * Nat.clog 2 (L + 2))` public-coin one-sided SMP upper
bound and the interactive `Ω(L^2 / U + 1)` one-sided lower bound for every `GapHammingPromise n L U`. -/
theorem kk16_tight_onesided_smp_theta_tilde (n L U : Nat) (hprom : GapHammingPromise n L U) :
    HasZeroSidedSMPCost n L U (1 / 2 : ℝ)
        (kk16UpperConst * (L ^ 2 / U + 1) * Nat.clog 2 (L + 2)) ∧
      (∀ c : Nat, HasZeroSidedSMPCost n L U (1 / 2 : ℝ) c →
        ((L : ℝ) ^ 2 / (U : ℝ) + 1) / 6 ≤ (c : ℝ)) ∧
      (∀ c : Nat, HasZeroSidedCCCost n L U (1 / 2 : ℝ) c →
        ((L : ℝ) ^ 2 / (U : ℝ) + 1) / 6 ≤ (c : ℝ)) := by
  refine ⟨kk16_theorem2_smp_upper_bound n L U hprom, ?_, ?_⟩
  · intro c ⟨P, hP_cost, hP_zero, hP_err⟩
    refine kk16_corollary4_ghdLU_lower_bound n L U c hprom
      ⟨P.toRandCommProtocol, le_trans P.toRandCommProtocol_cost hP_cost, ?_, ?_⟩
    · intro x y hxy
      rw [P.toRandCommProtocol_fnErrProb]
      have h1 := hP_zero x y hxy
      dsimp only [RandSMPProtocol.outProb] at h1
      have hsum1 : P.expect (fun τ => if τ.eval x y = false then (0 : ℝ) else 1) +
          P.expect (fun τ => if τ.eval x y = false then (1 : ℝ) else 0) = 1 :=
        finDist_expect_add_eq_one P _ _ fun τ => by cases τ.eval x y <;> simp
      linarith
    · intro x y hxy
      rw [P.toRandCommProtocol_fnErrProb]
      have h1 := hP_err x y hxy
      dsimp only [RandSMPProtocol.outProb] at h1
      have heq : P.expect (fun τ => if τ.eval x y = true then (0 : ℝ) else 1) =
          P.expect (fun τ => if τ.eval x y = false then (1 : ℝ) else 0) :=
        P.expect_congr fun e _ => by cases e.2.eval x y <;> simp
      linarith
  · exact fun c hc => kk16_corollary4_ghdLU_lower_bound n L U c hprom hc

/-! ## Section 5: `O(1)` vs `Ω(n)` Two-Sided vs One-Sided SMP Separation -/

/-- Two-sided bounded-error (`R^{||}_ε`) public-coin SMP complexity predicate for `GHD^n_{L, U}`:
error at most `ε` on inputs at distance `≤ L` (`outProb x y true ≤ ε`) and at most `ε` on inputs
at distance `≥ U` (`outProb x y false ≤ ε`). -/
def HasTwoSidedSMPCost (n L U : Nat) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool,
    P.cost ≤ c ∧
    (∀ x y, hammingDist x y ≤ L → P.outProb x y true ≤ ε) ∧
    (∀ x y, U ≤ hammingDist x y → P.outProb x y false ≤ ε)

/-- Public-coin `36`-coordinate independent sampling SMP protocol achieving `R^{||}_{1/4} ≤ 72`
on `GHD^n_{n/3, 2n/3}`. -/
noncomputable def twoSidedSampleSMP (n : Nat) (hn : 1 ≤ n) :
    RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (unifFinDist (Fin 36 → Fin n)).map fun s =>
    { c₁ := 36
      c₂ := 36
      aliceMsg := fun x j => x (s j)
      bobMsg := fun y j => y (s j)
      charlie := fun u v => decide (18 < (Finset.univ.filter fun j : Fin 36 => u j ≠ v j).card) }

-- Shared discrete Chebyshev variance bound for `36` independent uniform samples `Fin 36 → Fin n`.
private theorem sample_hamming_var_le {n : Nat} (hn : 1 ≤ n) (x y : Fin n → Bool) :
    let p : ℝ := (hammingDist x y : ℝ) / (n : ℝ)
    ∑ s : Fin 36 → Fin n,
      (((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card : ℝ) - 36 * p) ^ 2 ≤
        9 * (n ^ 36 : ℝ) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Z (j : Fin 36) (s : Fin 36 → Fin n) : ℝ :=
    (if x (s j) ≠ y (s j) then (1 : ℝ) else 0) - p
  have hp_sum : ∑ c : Fin n, ((if x c ≠ y c then (1 : ℝ) else 0) - p) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : ∑ c : Fin n, (if x c ≠ y c then (1 : ℝ) else 0) = (hammingDist x y : ℝ) := by
      unfold hammingDist
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [hd]
    dsimp only [p]
    field_simp [hn_pos.ne']
    ring
  have hZ_orthog : ∀ j₁ j₂ : Fin 36, j₁ ≠ j₂ →
      ∑ s : Fin 36 → Fin n, Z j₁ s * Z j₂ s = 0 := by
    intro j₁ j₂ hne
    let σ : (Fin 36 → Fin n) × Fin n ≃ (Fin 36 → Fin n) × Fin n :=
      { toFun := fun sc => (Function.update sc.1 j₁ sc.2, sc.1 j₁)
        invFun := fun sc => (Function.update sc.1 j₁ sc.2, sc.1 j₁)
        left_inv := fun ⟨s, c⟩ => Prod.ext (by funext k; by_cases hk : k = j₁ <;> simp [hk]) (by simp)
        right_inv := fun ⟨s, c⟩ => Prod.ext (by funext k; by_cases hk : k = j₁ <;> simp [hk]) (by simp) }
    have hmul : (n : ℝ) * ∑ s : Fin 36 → Fin n, Z j₁ s * Z j₂ s = 0 := by
      calc (n : ℝ) * ∑ s : Fin 36 → Fin n, Z j₁ s * Z j₂ s
          = ∑ sc : (Fin 36 → Fin n) × Fin n, Z j₁ sc.1 * Z j₂ sc.1 := by
              rw [Fintype.sum_prod_type]
              simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Finset.mul_sum]
        _ = ∑ sc : (Fin 36 → Fin n) × Fin n, Z j₁ (σ sc).1 * Z j₂ (σ sc).1 :=
              (Equiv.sum_comp σ _).symm
        _ = ∑ s : Fin 36 → Fin n, ∑ c : Fin n,
              ((if x c ≠ y c then (1 : ℝ) else 0) - p) * Z j₂ s := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
              dsimp only [Z, σ, Equiv.coe_fn_mk]
              rw [Function.update_self, Function.update_of_ne hne.symm]
        _ = ∑ s : Fin 36 → Fin n, 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.sum_mul, hp_sum, zero_mul]
        _ = 0 := by simp
    exact (mul_eq_zero.mp hmul).resolve_left hn_pos.ne'
  have hZ_sq : ∀ j : Fin 36, ∑ s : Fin 36 → Fin n, (Z j s) ^ 2 ≤ (n ^ 36 : ℝ) / 4 := by
    intro j
    let σ : (Fin 36 → Fin n) × Fin n ≃ (Fin 36 → Fin n) × Fin n :=
      { toFun := fun sc => (Function.update sc.1 j sc.2, sc.1 j)
        invFun := fun sc => (Function.update sc.1 j sc.2, sc.1 j)
        left_inv := fun ⟨s, c⟩ => Prod.ext (by funext k; by_cases hk : k = j <;> simp [hk]) (by simp)
        right_inv := fun ⟨s, c⟩ => Prod.ext (by funext k; by_cases hk : k = j <;> simp [hk]) (by simp) }
    have hp_var : ∑ c : Fin n, ((if x c ≠ y c then (1 : ℝ) else 0) - p) ^ 2 ≤ (n : ℝ) / 4 := by
      have hterm : ∀ c : Fin n, ((if x c ≠ y c then (1 : ℝ) else 0) - p) ^ 2 =
          (1 - 2 * p) * (if x c ≠ y c then (1 : ℝ) else 0) + p ^ 2 := by
        intro c; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd : ∑ c : Fin n, (if x c ≠ y c then (1 : ℝ) else 0) = (hammingDist x y : ℝ) := by
        unfold hammingDist
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
      rw [hd]
      have hpn : (hammingDist x y : ℝ) = (n : ℝ) * p := by
        dsimp only [p]; field_simp [hn_pos.ne']
      rw [hpn]
      have hp_quarter : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      nlinarith [hn_pos]
    have hmul : (n : ℝ) * ∑ s : Fin 36 → Fin n, (Z j s) ^ 2 ≤ (n : ℝ) * ((n ^ 36 : ℝ) / 4) := by
      calc (n : ℝ) * ∑ s : Fin 36 → Fin n, (Z j s) ^ 2
          = ∑ sc : (Fin 36 → Fin n) × Fin n, (Z j sc.1) ^ 2 := by
              rw [Fintype.sum_prod_type]
              simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Finset.mul_sum]
        _ = ∑ sc : (Fin 36 → Fin n) × Fin n, (Z j (σ sc).1) ^ 2 :=
              (Equiv.sum_comp σ _).symm
        _ = ∑ _s : Fin 36 → Fin n, ∑ c : Fin n, ((if x c ≠ y c then (1 : ℝ) else 0) - p) ^ 2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
              dsimp only [Z, σ, Equiv.coe_fn_mk]
              rw [Function.update_self]
        _ ≤ ∑ _s : Fin 36 → Fin n, (n : ℝ) / 4 := Finset.sum_le_sum fun _ _ => hp_var
        _ = (n ^ 36 : ℝ) * ((n : ℝ) / 4) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        _ = (n : ℝ) * ((n ^ 36 : ℝ) / 4) := by ring
    exact le_of_mul_le_mul_left hmul hn_pos
  have hdiff_eq : ∀ s : Fin 36 → Fin n,
      ((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card : ℝ) - 36 * p =
        ∑ j : Fin 36, Z j s := by
    intro s
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  simp_rw [hdiff_eq]
  have hsq_exp : ∀ s : Fin 36 → Fin n,
      (∑ j : Fin 36, Z j s) ^ 2 = ∑ j₁ : Fin 36, ∑ j₂ : Fin 36, Z j₁ s * Z j₂ s := fun s => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq_exp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 36 → Fin n)))]
  have hdiag : ∑ j₁ : Fin 36, ∑ j₂ : Fin 36, ∑ s : Fin 36 → Fin n, Z j₁ s * Z j₂ s =
      ∑ j₁ : Fin 36, ∑ s : Fin 36 → Fin n, (Z j₁ s) ^ 2 := by
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_eq_single j₁]
    · simp_rw [sq]
    · intro j₂ _ hne; exact hZ_orthog j₁ j₂ hne.symm
    · intro hnot; exact absurd (Finset.mem_univ j₁) hnot
  rw [hdiag]
  calc ∑ j : Fin 36, ∑ s : Fin 36 → Fin n, (Z j s) ^ 2
      ≤ ∑ _j : Fin 36, (n ^ 36 : ℝ) / 4 := Finset.sum_le_sum fun j _ => hZ_sq j
    _ = 9 * (n ^ 36 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Two-sided `O(1)` SMP upper bound on `GHD^n_{L, U}` whenever `3 * L ≤ n` and `2 * n ≤ 3 * U`:
`twoSidedSampleSMP n hn` achieves error `≤ 1 / 4` on both sides with total cost `72`. -/
theorem kk16_twosided_third_gap_smp_upper_bound (n L U : Nat) (hn : 1 ≤ n)
    (hL : 3 * L ≤ n) (hU : 2 * n ≤ 3 * U) :
    HasTwoSidedSMPCost n L U (1 / 4 : ℝ) 72 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn36_pos : (0 : ℝ) < (n ^ 36 : ℝ) := pow_pos hn_pos 36
  have hcost : (twoSidedSampleSMP n hn).cost ≤ 72 := by
    refine RandSMPProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    simp [DetSMPProtocol.cost]
  -- Shared Chebyshev tail inequality: any event `Bad` whose points have `(S(s) - 36 * p)^2 ≥ 36`
  -- has uniform probability `≤ 1 / 4`.
  have hcheb_quarter : ∀ (x y : Fin n → Bool) (P_ev : (Fin 36 → Fin n) → Bool),
      (∀ s, P_ev s = true →
        (36 : ℝ) ≤ (((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card : ℝ) -
          36 * ((hammingDist x y : ℝ) / (n : ℝ))) ^ 2) →
      (unifFinDist (Fin 36 → Fin n)).prob P_ev ≤ 1 / 4 := by
    intro x y P_ev hsq
    rw [unifFinDist_prob]
    have hcard_dom : (Fintype.card (Fin 36 → Fin n) : ℝ) = (n ^ 36 : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    rw [hcard_dom, div_le_iff₀ hn36_pos]
    let Bad := Finset.univ.filter fun s : Fin 36 → Fin n => P_ev s = true
    have hvar := sample_hamming_var_le hn x y
    dsimp only at hvar
    have hsum_bad : (Bad.card : ℝ) * 36 ≤ 9 * (n ^ 36 : ℝ) := by
      calc (Bad.card : ℝ) * 36 = ∑ _s ∈ Bad, (36 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Bad, (((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card : ℝ) -
              36 * ((hammingDist x y : ℝ) / (n : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun s hs => hsq s (Finset.mem_filter.mp hs).2
        _ ≤ ∑ s : Fin 36 → Fin n,
              (((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card : ℝ) -
                36 * ((hammingDist x y : ℝ) / (n : ℝ))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ 9 * (n ^ 36 : ℝ) := hvar
    linarith
  refine ⟨twoSidedSampleSMP n hn, hcost, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · dsimp only [RandSMPProtocol.outProb, twoSidedSampleSMP]
    rw [FinDist.expect_map]
    have hprob := hcheb_quarter x y
      (fun s => decide (18 < (Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card))
      (fun s hs => by
        have h19 : 19 ≤ (Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card := by
          simp only [decide_eq_true_eq] at hs; omega
        have h19R : (19 : ℝ) ≤
            ((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card : ℝ) := by
          exact_mod_cast h19
        have hp_le : 36 * ((hammingDist x y : ℝ) / (n : ℝ)) ≤ 12 := by
          have hd : (hammingDist x y : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hxy
          have hL_real : 3 * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL
          have hle1 : 3 * (hammingDist x y : ℝ) ≤ (n : ℝ) := by linarith
          rw [show (36 : ℝ) * ((hammingDist x y : ℝ) / (n : ℝ)) =
              12 * ((3 * (hammingDist x y : ℝ)) / (n : ℝ)) by ring]
          have hdiv1 : 3 * (hammingDist x y : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hle1
          linarith
        nlinarith)
    dsimp only [FinDist.prob] at hprob
    refine le_trans (le_of_eq ?_) hprob
    refine (unifFinDist (Fin 36 → Fin n)).expect_congr fun e _ => if_congr ?_ rfl rfl
    simp [DetSMPProtocol.eval]
  · dsimp only [RandSMPProtocol.outProb, twoSidedSampleSMP]
    rw [FinDist.expect_map]
    have hprob := hcheb_quarter x y
      (fun s => decide ((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card ≤ 18))
      (fun s hs => by
        have h18 : (Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card ≤ 18 := by
          simpa [decide_eq_true_eq] using hs
        have h18R : ((Finset.univ.filter fun j : Fin 36 => x (s j) ≠ y (s j)).card : ℝ) ≤ 18 := by
          exact_mod_cast h18
        have hp_ge : 24 ≤ 36 * ((hammingDist x y : ℝ) / (n : ℝ)) := by
          have hd : (U : ℝ) ≤ (hammingDist x y : ℝ) := Nat.cast_le.mpr hxy
          have hU_real : 2 * (n : ℝ) ≤ 3 * (U : ℝ) := by exact_mod_cast hU
          have hge2 : 2 * (n : ℝ) ≤ 3 * (hammingDist x y : ℝ) := by linarith
          rw [show (36 : ℝ) * ((hammingDist x y : ℝ) / (n : ℝ)) =
              12 * ((3 * (hammingDist x y : ℝ)) / (n : ℝ)) by ring]
          have hdiv2 : 2 ≤ 3 * (hammingDist x y : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
          linarith
        nlinarith)
    dsimp only [FinDist.prob] at hprob
    refine le_trans (le_of_eq ?_) hprob
    refine (unifFinDist (Fin 36 → Fin n)).expect_congr fun e _ => if_congr ?_ rfl rfl
    simp only [DetSMPProtocol.eval, decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt]

/-- Quantitative `Ω(n)` one-sided lower bound on `GHD^n_{n/3, (2n+2)/3}` for every `n ≥ 3`:
combining this with `kk16_twosided_third_gap_smp_upper_bound` yields an exponential `O(1)` vs
`Ω(n)` separation between two-sided and one-sided SMP on `GHD`. -/
theorem kk16_third_gap_onesided_linear_lower_bound (n c : Nat) (hn : 3 ≤ n)
    (hcost : HasZeroSidedCCCost n (n / 3) ((2 * n + 2) / 3) (1 / 2 : ℝ) c) :
    (n : ℝ) / 36 ≤ (c : ℝ) := by
  let L := n / 3
  let U := (2 * n + 2) / 3
  have hLU : L < U := by dsimp only [L, U]; omega
  have hUn : U ≤ n := by dsimp only [U]; omega
  have hlb := kk16_corollary4_ghdLU_lower_bound n L U c ⟨hLU, hUn⟩ hcost
  have hU_pos : (0 : ℝ) < (U : ℝ) := by
    have : 1 ≤ U := by dsimp only [U]; omega
    exact Nat.cast_pos.mpr this
  have hL_ge : (n : ℝ) - 2 ≤ 3 * (L : ℝ) := by
    have : n - 2 ≤ 3 * L := by dsimp only [L]; omega
    have hn3 : 2 ≤ n := by omega
    have := Nat.cast_le (α := ℝ).mpr this
    rw [Nat.cast_sub hn3] at this
    push_cast at this ⊢; linarith
  have hU_le : 3 * (U : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : 3 * U ≤ 2 * n + 2 := by dsimp only [U]; omega
    exact_mod_cast this
  have hnum : (n : ℝ) * (U : ℝ) ≤ 6 * (L : ℝ) ^ 2 + 6 * (U : ℝ) := by
    have hL2 : ((n : ℝ) - 2) ^ 2 ≤ (3 * (L : ℝ)) ^ 2 := by
      have hn2 : 0 ≤ (n : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      nlinarith
    by_cases hn6 : n ≤ 6
    · have hn6R : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
      nlinarith [sq_nonneg (L : ℝ), hU_pos]
    · have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
      have hsub_nn : 0 ≤ (n : ℝ) - 6 := by linarith
      have hmul_U : ((n : ℝ) - 6) * (3 * (U : ℝ)) ≤ ((n : ℝ) - 6) * (2 * (n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hU_le hsub_nn
      nlinarith
  have hdiv_ge : (n : ℝ) / 36 ≤ ((L : ℝ) ^ 2 / (U : ℝ) + 1) / 6 := by
    have h1 : (n : ℝ) * (U : ℝ) ≤ 36 * (((L : ℝ) ^ 2 / (U : ℝ) + 1) / 6) * (U : ℝ) := by
      calc (n : ℝ) * (U : ℝ) ≤ 6 * (L : ℝ) ^ 2 + 6 * (U : ℝ) := hnum
        _ = 36 * (((L : ℝ) ^ 2 / (U : ℝ) + 1) / 6) * (U : ℝ) := by
            field_simp [hU_pos.ne']; norm_num
    have h2 : (n : ℝ) ≤ 36 * (((L : ℝ) ^ 2 / (U : ℝ) + 1) / 6) :=
      le_of_mul_le_mul_right h1 hU_pos
    linarith
  exact le_trans hdiv_ge hlb

/-- Pure-`Nat` separation corollary on `GHD^n_{n/3, (2n+2)/3}`: once `36 * k + 1 ≤ n` (`n ≥ 3`),
no one-sided interactive (or SMP) protocol of cost `≤ k` can achieve error `≤ 1 / 2`, whereas
`kk16_twosided_third_gap_smp_upper_bound` gives two-sided SMP error `≤ 1 / 4` at cost `≤ 72`. -/
theorem kk16_third_gap_onesided_not_le (n k : Nat) (hn : 3 ≤ n) (hsep : 36 * k + 1 ≤ n) :
    ¬ HasZeroSidedCCCost n (n / 3) ((2 * n + 2) / 3) (1 / 2 : ℝ) k ∧
      ¬ HasZeroSidedSMPCost n (n / 3) ((2 * n + 2) / 3) (1 / 2 : ℝ) k := by
  have hcc : ¬ HasZeroSidedCCCost n (n / 3) ((2 * n + 2) / 3) (1 / 2 : ℝ) k := by
    intro hcost
    have hlb := kk16_third_gap_onesided_linear_lower_bound n k hn hcost
    have hreal : (n : ℝ) ≤ ((36 * k : Nat) : ℝ) := by push_cast; linarith
    have hnat : n ≤ 36 * k := by exact_mod_cast hreal
    omega
  exact ⟨hcc, fun hsmp => hcc (KK16GapHammingPaleyZygmundCore.hasZeroSidedCCCost_of_smp hsmp)⟩

end PNP.KK16OneSidedSMPLowerBoundTheorem
