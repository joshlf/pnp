/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialDerivMatrixRankBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Sign

/-!
# Ran Raz's Unconditional `n^{Ω(log n)}` Multilinear Formula Lower Bounds for `Perm` and `Det`

This module formalizes **Ran Raz's (*STOC 2004* / *J. ACM* 56(2), 2009) unconditional
`n^{Ω(log n)}` super-polynomial lower bounds** on syntactic multilinear arithmetic formulas
computing the `n × n` Permanent and Determinant over **every field `F`** (characteristic-free),
using purely finite `Finset` counting and integer binomial bounds (no measure theory or real
analysis).

## Contents

1. **Elementary Finite Binomial Anti-Concentration (`Section 1`):**
   - Proves the exact integer central-binomial lower and upper bounds
     `4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m` and
     `(Nat.choose s (s / 2)) ^ 2 * (s + 1) ≤ 4 ^ s` for all `s : Nat`.
   - Proves that for any block `B` of size `≥ 4 * q ^ 4`, at most a `1 / q` fraction of all
     subsets `A ⊆ B` are `q`-balanced (`q * (balancedSubsets B q).card ≤ 2 ^ B.card`), and
     extends this via `Finset` injection across `2 * r` pairwise disjoint blocks to show that
     at most `(4 / q) ^ r` of all subsets `Y ⊆ Fin (2 * m)` are weak (`≥ r` balanced blocks).
2. **Master Unbalanced-Partition Counting Theorem (`exists_unbalanced_balanced_partition`):**
   - Combines `raz_log_product_decomposition` (Module 1) and `logProduct_rank_deficiency_*`
     (Module 2) over an arbitrary coefficient ring `R`: for any `Φ : MultilinearFormula R (2 * m)`
     of size `Φ.size * 4 ^ r * (2 * m + 1) < q ^ r` (where `q = ⌊m^{1/8}⌋ ≥ 4`,
     `r = logSteps (2 * m) (4 * q ^ 4) / 2`), there exists a balanced bipartition `(Y, Z)` of
     `Fin (2 * m)` (`|Y| = |Z| = m`) under which `(partMatrix Y Z (MvPolynomial.map ψ Φ.toMvPoly)).rank
     < 2 ^ m` simultaneously for **every** ring homomorphism `ψ : R →+* F` into any field `F`.
3. **Block-Diagonal Pairing Substitutions for `Perm_n` and `Det_n` (`Section 3`):**
   - Given any balanced partition `(Y, Z)` of `Fin (2 * m)` (`m = n / 2`), embeds `m` paired
     `2 × 2` blocks `[[X_{y_k}, 1], [1, X_{z_k}]]` along the diagonal of an `n × n` matrix
     (padding the final entry with `1` when `n = 2 * m + 1`), proving that `permPoly F n`
     restricts identically to `pairedProdPoly y z 1` and `detPoly F n` restricts identically
     to `pairedProdPoly y z (-1)`—both achieving exact full rank `2 ^ m` over every field `F`.
4. **Main Lower Bounds (`Section 4`):**
   - `raz_perm_multilinear_formula_lb_explicit` & `raz_det_multilinear_formula_lb_explicit`;
   - `raz_perm_multilinear_formula_n_pow_log_n` & `raz_det_multilinear_formula_n_pow_log_n`
     (`n ^ (Nat.log 2 n / 256) ≤ Φ.size` for all `n ≥ 2 ^ 2048`);
   - `raz_perm_multilinear_formula_superpoly_lb` & `raz_det_multilinear_formula_superpoly_lb`
     (`∀ c k, ∃ n₀, ∀ n ≥ n₀, c * (n + 2) ^ k < Φ.size`).
-/

namespace PNP.RazPermanentDeterminantMultilinearLB

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Elementary Finite Binomial & Disjoint-Block Counting Bounds -/

/-- Central binomial lower bound: `4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m`. -/
theorem central_choose_lower (m : Nat) :
    4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hpow : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
  rw [hpow, ← Nat.sum_range_choose (2 * m)]
  calc ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k
      ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hm := Nat.choose_le_middle k (2 * m)
          have hdiv : (2 * m) / 2 = m := by omega
          rwa [hdiv] at hm
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp

private theorem choose_two_mul_succ_eq (k : Nat) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
    Nat.choose_symm_of_eq_add (a := k + 1) (b := k) (by omega)
  have h1 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Nat.choose_succ_succ, hsym]
    omega
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) := by
    have hsr : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * (2 * k - k) :=
      Nat.choose_succ_right_eq (2 * k) k
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hsr
    calc (2 * k + 1) * Nat.choose (2 * k) k
        = Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) k * k := by ring
      _ = Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) (k + 1) * (k + 1) := by rw [← hsr]
      _ = (Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1)) * (k + 1) := by ring
      _ = Nat.choose (2 * k + 1) (k + 1) * (k + 1) := by rw [Nat.choose_succ_succ]
  rw [hsym] at h2
  calc (k + 1) * Nat.choose (2 * (k + 1)) (k + 1)
      = 2 * (Nat.choose (2 * k + 1) k * (k + 1)) := by rw [h1]; ring
    _ = 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h2]
    _ = (4 * k + 2) * Nat.choose (2 * k) k := by ring

/-- Exact integer central binomial upper bound for even arguments:
`(Nat.choose (2 * k) k) ^ 2 * (2 * k + 1) ≤ 4 ^ (2 * k)`. -/
theorem central_choose_sq_upper_even (k : Nat) :
    (Nat.choose (2 * k) k) ^ 2 * (2 * k + 1) ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hrec := choose_two_mul_succ_eq k
      have hpos : 0 < (k + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos k)
      have hquad : (2 * k + 1) * (2 * k + 3) ≤ 4 * (k + 1) ^ 2 := by nlinarith
      have hmul : (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1)) ≤
          (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
        calc (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1))
            = ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * k + 3) := by ring
          _ = ((4 * k + 2) * Nat.choose (2 * k) k) ^ 2 * (2 * k + 3) := by rw [hrec]
          _ = 4 * ((2 * k + 1) * (2 * k + 3)) * ((Nat.choose (2 * k) k) ^ 2 * (2 * k + 1)) := by
                ring
          _ ≤ 4 * ((2 * k + 1) * (2 * k + 3)) * 4 ^ (2 * k) := Nat.mul_le_mul_left _ ih
          _ ≤ 4 * (4 * (k + 1) ^ 2) * 4 ^ (2 * k) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hquad)
          _ = (k + 1) ^ 2 * (4 ^ (2 * k) * 4 ^ 2) := by ring
          _ = (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
                rw [← Nat.pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
      exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Exact integer central binomial upper bound for all `s : Nat`:
`(Nat.choose s (s / 2)) ^ 2 * (s + 1) ≤ 4 ^ s`. -/
theorem central_choose_sq_upper (s : Nat) :
    (Nat.choose s (s / 2)) ^ 2 * (s + 1) ≤ 4 ^ s := by
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by omega
    rw [h2, show (2 * k) / 2 = k by omega]
    exact central_choose_sq_upper_even k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
      Nat.choose_symm_of_eq_add (a := k + 1) (b := k) (by omega)
    have hdouble : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, Nat.choose_succ_succ, hsym]
      omega
    have heven := central_choose_sq_upper_even (k + 1)
    rw [hdouble] at heven
    have hmul : 4 * ((Nat.choose (2 * k + 1) k) ^ 2 * (2 * k + 1 + 1)) ≤ 4 * 4 ^ (2 * k + 1) := by
      calc 4 * ((Nat.choose (2 * k + 1) k) ^ 2 * (2 * k + 1 + 1))
          ≤ (2 * Nat.choose (2 * k + 1) k) ^ 2 * (2 * (k + 1) + 1) := by nlinarith
        _ ≤ 4 ^ (2 * (k + 1)) := heven
        _ = 4 * 4 ^ (2 * k + 1) := by rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Collection of subsets `A ⊆ B` that are `b`-balanced (`||A| - |B \ A|| < 2 * b`). -/
def balancedSubsets {n : Nat} (B : Finset (Fin n)) (b : Nat) : Finset (Finset (Fin n)) :=
  B.powerset.filter fun A => (A.card - (B \ A).card) + ((B \ A).card - A.card) < 2 * b

private theorem card_balanced_indices_le (s b : Nat) :
    ((Finset.range (s + 1)).filter fun k => (k - (s - k)) + ((s - k) - k) < 2 * b).card ≤ 2 * b := by
  by_cases hb : b = 0
  · subst hb
    have hemp : ((Finset.range (s + 1)).filter fun k =>
        (k - (s - k)) + ((s - k) - k) < 2 * 0) = ∅ := by
      ext k; simp
    rw [hemp]; simp
  · by_cases hs : s < 2 * b
    · calc ((Finset.range (s + 1)).filter _).card
          ≤ (Finset.range (s + 1)).card := Finset.card_filter_le _ _
        _ = s + 1 := Finset.card_range _
        _ ≤ 2 * b := by omega
    · let a : Nat := (s - 2 * b) / 2 + 1
      have hsub : ((Finset.range (s + 1)).filter fun k =>
          (k - (s - k)) + ((s - k) - k) < 2 * b) ⊆ Finset.Ico a (a + 2 * b) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        simp only [Finset.mem_Ico]
        omega
      calc ((Finset.range (s + 1)).filter _).card
          ≤ (Finset.Ico a (a + 2 * b)).card := Finset.card_le_card hsub
        _ = 2 * b := by simp

/-- Upper bound on the number of `b`-balanced subsets of a block `B`:
`(balancedSubsets B b).card ≤ 2 * b * Nat.choose B.card (B.card / 2)`. -/
theorem balancedSubsets_card_le_choose {n : Nat} (B : Finset (Fin n)) (b : Nat) :
    (balancedSubsets B b).card ≤ 2 * b * Nat.choose B.card (B.card / 2) := by
  let goodK : Finset Nat :=
    (Finset.range (B.card + 1)).filter fun k =>
      (k - (B.card - k)) + ((B.card - k) - k) < 2 * b
  have hsub : balancedSubsets B b ⊆ goodK.biUnion fun k => B.powersetCard k := by
    intro A hA
    simp only [balancedSubsets, Finset.mem_filter, Finset.mem_powerset] at hA
    have hcard_le : A.card ≤ B.card := Finset.card_le_card hA.1
    have hsdiff : (B \ A).card = B.card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.1]
    rw [hsdiff] at hA
    refine Finset.mem_biUnion.mpr ⟨A.card, ?_, Finset.mem_powersetCard.mpr ⟨hA.1, rfl⟩⟩
    simp only [goodK, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hA.2⟩
  calc (balancedSubsets B b).card
      ≤ (goodK.biUnion fun k => B.powersetCard k).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ goodK, (B.powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ goodK, Nat.choose B.card k := by
          refine Finset.sum_congr rfl fun k _ => Finset.card_powersetCard k B
    _ ≤ ∑ _k ∈ goodK, Nat.choose B.card (B.card / 2) :=
          Finset.sum_le_sum fun k _ => Nat.choose_le_middle k B.card
    _ = goodK.card * Nat.choose B.card (B.card / 2) := by simp
    _ ≤ 2 * b * Nat.choose B.card (B.card / 2) :=
          Nat.mul_le_mul_right _ (card_balanced_indices_le B.card b)

/-- **Single-Block Anti-Concentration Bound:** whenever `1 ≤ q` and `4 * q ^ 4 ≤ B.card`,
at most a `1 / q` fraction of all subsets of `B` are `q`-balanced:
`q * (balancedSubsets B q).card ≤ 2 ^ B.card`. -/
theorem balancedSubsets_card_mul_q_le {n : Nat} (B : Finset (Fin n)) (q : Nat)
    (hB : 4 * q ^ 4 ≤ B.card) :
    q * (balancedSubsets B q).card ≤ 2 ^ B.card := by
  have hch := balancedSubsets_card_le_choose B q
  have hup := central_choose_sq_upper B.card
  have hsq : (q * (balancedSubsets B q).card) ^ 2 ≤ (2 ^ B.card) ^ 2 := by
    calc (q * (balancedSubsets B q).card) ^ 2
        ≤ (q * (2 * q * Nat.choose B.card (B.card / 2))) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left q hch) 2
      _ = (Nat.choose B.card (B.card / 2)) ^ 2 * (4 * q ^ 4) := by ring
      _ ≤ (Nat.choose B.card (B.card / 2)) ^ 2 * (B.card + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 ^ B.card := hup
      _ = (2 ^ B.card) ^ 2 := by
          rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  by_contra hlt
  have h1 : 2 ^ B.card < q * (balancedSubsets B q).card := Nat.lt_of_not_ge hlt
  have h2 : (2 ^ B.card) ^ 2 < (q * (balancedSubsets B q).card) ^ 2 :=
    Nat.pow_lt_pow_left h1 (by omega)
  omega

/-- Predicate asserting that `Y` is `q`-balanced on every block `B ∈ Bs`. -/
def AllBalancedIn {n : Nat} (Bs : List (Finset (Fin n))) (q : Nat)
    (Y : Finset (Fin n)) : Prop :=
  ∀ B ∈ Bs, Y ∩ B ∈ balancedSubsets B q

/-- **Multi-Block Independent Disjoint-Block Counting:** for any ambient set `U` and any pairwise
disjoint list `Bs` of subsets of `U`, each of size `≥ 4 * q ^ 4`,
`q ^ Bs.length * (U.powerset.filter (AllBalancedIn Bs q)).card ≤ 2 ^ U.card`. -/
theorem card_allBalancedIn_powerset_le {n : Nat} (q : Nat) :
    ∀ (Bs : List (Finset (Fin n))) (U : Finset (Fin n)),
      Bs.Pairwise Disjoint →
      (∀ B ∈ Bs, B ⊆ U) →
      (∀ B ∈ Bs, 4 * q ^ 4 ≤ B.card) →
      haveI : DecidablePred (AllBalancedIn Bs q) := Classical.decPred _
      q ^ Bs.length * (U.powerset.filter (AllBalancedIn Bs q)).card ≤ 2 ^ U.card
  | [], U, _, _, _ => by
      classical
      have hfilt : (U.powerset.filter (AllBalancedIn ([] : List (Finset (Fin n))) q)) =
          U.powerset := by
        ext Y; simp [AllBalancedIn]
      rw [List.length_nil, Nat.pow_zero, Nat.one_mul, hfilt, Finset.card_powerset]
  | B :: tl, U, hpd, hsubU, hsz => by
      classical
      obtain ⟨hB_disj, htl_pd⟩ := List.pairwise_cons.mp hpd
      have hBU : B ⊆ U := hsubU B List.mem_cons_self
      have htl_sub : ∀ B' ∈ tl, B' ⊆ U \ B := fun B' hB' => by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hsubU B' (List.mem_cons_of_mem B hB') hx,
          Finset.disjoint_right.mp (hB_disj B' hB') hx⟩
      have htl_sz : ∀ B' ∈ tl, 4 * q ^ 4 ≤ B'.card :=
        fun B' hB' => hsz B' (List.mem_cons_of_mem B hB')
      let S_all := U.powerset.filter (AllBalancedIn (B :: tl) q)
      let S_tl := (U \ B).powerset.filter (AllBalancedIn tl q)
      have hinj : S_all.card ≤ (balancedSubsets B q ×ˢ S_tl).card := by
        refine Finset.card_le_card_of_injOn (fun Y => (Y ∩ B, Y \ B)) ?_ ?_
        · intro Y hY
          simp only [Finset.mem_coe, S_all, Finset.mem_filter, Finset.mem_powerset] at hY
          simp only [Finset.mem_coe, Finset.mem_product, S_tl, Finset.mem_filter,
            Finset.mem_powerset]
          refine ⟨hY.2 B List.mem_cons_self, Finset.sdiff_subset_sdiff hY.1 (Finset.Subset.refl _),
            fun B' hB' => ?_⟩
          have heq : (Y \ B) ∩ B' = Y ∩ B' := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ => ⟨⟨h1, Finset.disjoint_right.mp (hB_disj B' hB') h2⟩, h2⟩⟩
          rw [heq]
          exact hY.2 B' (List.mem_cons_of_mem B hB')
        · intro Y₁ _ Y₂ _ hEq
          have h1 : Y₁ ∩ B = Y₂ ∩ B := congrArg Prod.fst hEq
          have h2 : Y₁ \ B = Y₂ \ B := congrArg Prod.snd hEq
          ext x
          by_cases hx : x ∈ B
          · have hx1 := Finset.ext_iff.mp h1 x
            simp only [Finset.mem_inter, hx, and_true] at hx1
            exact hx1
          · have hx2 := Finset.ext_iff.mp h2 x
            simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at hx2
            exact hx2
      rw [Finset.card_product] at hinj
      have h1 := balancedSubsets_card_mul_q_le B q (hsz B List.mem_cons_self)
      have ih := card_allBalancedIn_powerset_le q tl (U \ B) htl_pd htl_sub htl_sz
      have hcardU : B.card + (U \ B).card = U.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBU]
        have := Finset.card_le_card hBU
        omega
      have hpow : q ^ (B :: tl).length = q * q ^ tl.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      have hfilt_eq : (@Finset.filter (Finset (Fin n)) (AllBalancedIn (B :: tl) q)
          (Classical.decPred _) U.powerset).card = S_all.card := by
        congr 1
      rw [hfilt_eq, hpow]
      calc q * q ^ tl.length * S_all.card
          ≤ q * q ^ tl.length * ((balancedSubsets B q).card * S_tl.card) :=
            Nat.mul_le_mul_left _ hinj
        _ = (q * (balancedSubsets B q).card) * (q ^ tl.length * S_tl.card) := by ring
        _ ≤ 2 ^ B.card * 2 ^ (U \ B).card := by
            have htl_eq : S_tl.card = (@Finset.filter (Finset (Fin n)) (AllBalancedIn tl q)
                (Classical.decPred _) (U \ B).powerset).card := by
              congr 1
            rw [htl_eq]
            exact Nat.mul_le_mul h1 ih
        _ = 2 ^ (B.card + (U \ B).card) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ U.card := by rw [hcardU]

/-- Predicate asserting that subset `Y` is `q`-balanced on at least `r` blocks of `Bs`. -/
def IsWeakOn {n : Nat} (Bs : List (Finset (Fin n))) (q r : Nat)
    (Y : Finset (Fin n)) : Prop :=
  r ≤ (Bs.filter fun B => decide (Y ∩ B ∈ balancedSubsets B q)).length

private def indexedSublist {α : Type} (l : List α) (S : Finset (Fin l.length)) : List α :=
  ((List.finRange l.length).filter fun i => decide (i ∈ S)).map fun i => l[i.val]'i.isLt

private theorem indexedSublist_length {α : Type} (l : List α) (S : Finset (Fin l.length)) :
    (indexedSublist l S).length = S.card := by
  unfold indexedSublist
  rw [List.length_map]
  have hnd : ((List.finRange l.length).filter fun i => decide (i ∈ S)).Nodup :=
    (List.nodup_finRange l.length).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem indexedSublist_pairwise {α : Type} {R : α → α → Prop}
    {l : List α} (hpd : l.Pairwise R) (S : Finset (Fin l.length)) :
    (indexedSublist l S).Pairwise R := by
  unfold indexedSublist
  rw [List.pairwise_map]
  have hflt : ((List.finRange l.length).filter fun i => decide (i ∈ S)).Pairwise (· < ·) := by
    refine List.Pairwise.filter _ ?_
    have hlt : (List.finRange l.length).Pairwise (fun a b => a.val < b.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_finRange]
      exact hij
    exact hlt
  refine hflt.imp fun {a b} hab => ?_
  exact (List.pairwise_iff_getElem.mp hpd) a.val b.val a.isLt b.isLt hab

private theorem indexedSublist_mem {α : Type} {l : List α} {S : Finset (Fin l.length)}
    {x : α} (hx : x ∈ indexedSublist l S) : x ∈ l := by
  unfold indexedSublist at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact List.getElem_mem i.isLt

private theorem exists_finset_of_filter_length_ge {α : Type} (l : List α) (p : α → Bool) (r : Nat)
    (hr : r ≤ (l.filter p).length) :
    ∃ S : Finset (Fin l.length), S.card = r ∧
      ∀ x ∈ indexedSublist l S, p x = true := by
  let goodIdx : Finset (Fin l.length) := Finset.univ.filter fun i => p (l[i.val]'i.isLt) = true
  have hcard : goodIdx.card = (l.filter p).length := by
    have hnd : ((List.finRange l.length).filter fun i => p (l[i.val]'i.isLt)).Nodup :=
      (List.nodup_finRange l.length).filter _
    have hfin : ((List.finRange l.length).filter fun i => p (l[i.val]'i.isLt)).toFinset = goodIdx := by
      ext i; simp [goodIdx]
    rw [← hfin, List.toFinset_card_of_nodup hnd]
    have hmap : l = (List.finRange l.length).map fun i => l[i.val]'i.isLt := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    conv_rhs => rw [hmap, List.filter_map, List.length_map]
    rfl
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hcard ▸ hr)
  refine ⟨S, hScard, fun x hx => ?_⟩
  unfold indexedSublist at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
  have hig := hSsub hi
  simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hig
  exact hig

/-- **Weak-Partition Union Bound for `2 * r` Disjoint Blocks (`card_isWeakOn_le`):**
For any pairwise disjoint list `Bs` of length `2 * r` whose blocks each have size `≥ 4 * q ^ 4`,
`q ^ r * (Finset.univ.filter (IsWeakOn Bs q r)).card ≤ 4 ^ r * 2 ^ n`. -/
theorem card_isWeakOn_le {n q r : Nat} (Bs : List (Finset (Fin n)))
    (hlen : Bs.length = 2 * r) (hpd : Bs.Pairwise Disjoint)
    (hsz : ∀ B ∈ Bs, 4 * q ^ 4 ≤ B.card) :
    haveI : DecidablePred (IsWeakOn Bs q r) := Classical.decPred _
    q ^ r * (Finset.univ.filter (IsWeakOn Bs q r)).card ≤ 4 ^ r * 2 ^ n := by
  classical
  let idxSubsets : Finset (Finset (Fin Bs.length)) :=
    (Finset.univ : Finset (Fin Bs.length)).powersetCard r
  have hsub : (Finset.univ.filter (IsWeakOn Bs q r)) ⊆
      idxSubsets.biUnion fun S =>
        (Finset.univ : Finset (Fin n)).powerset.filter (AllBalancedIn (indexedSublist Bs S) q) := by
    intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsWeakOn] at hY
    obtain ⟨S, hScard, hSall⟩ := exists_finset_of_filter_length_ge Bs
      (fun B => decide (Y ∩ B ∈ balancedSubsets B q)) r hY
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, AllBalancedIn]
    intro B hB
    exact of_decide_eq_true (hSall B hB)
  have hbi : (Finset.univ.filter (IsWeakOn Bs q r)).card ≤
      ∑ S ∈ idxSubsets,
        ((Finset.univ : Finset (Fin n)).powerset.filter (AllBalancedIn (indexedSublist Bs S) q)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have heach : ∀ S ∈ idxSubsets,
      q ^ r * ((Finset.univ : Finset (Fin n)).powerset.filter
        (AllBalancedIn (indexedSublist Bs S) q)).card ≤ 2 ^ n := by
    intro S hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hlenS : (indexedSublist Bs S).length = r := by rw [indexedSublist_length, hScard]
    have hcount := card_allBalancedIn_powerset_le q (indexedSublist Bs S) Finset.univ
      (indexedSublist_pairwise hpd S) (fun _ _ => Finset.subset_univ _)
      (fun B hB => hsz B (indexedSublist_mem hB))
    rw [hlenS, Finset.card_univ, Fintype.card_fin] at hcount
    convert hcount using 2
  have hidx_card : idxSubsets.card ≤ 4 ^ r := by
    calc idxSubsets.card
        ≤ ((Finset.univ : Finset (Fin Bs.length)).powerset).card :=
          Finset.card_le_card fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
      _ = 2 ^ Bs.length := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ (2 * r) := by rw [hlen]
      _ = 4 ^ r := by rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
  have hfilt_eq : (@Finset.filter (Finset (Fin n)) (IsWeakOn Bs q r)
      (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter (IsWeakOn Bs q r)).card := by
    congr 1
  rw [hfilt_eq]
  calc q ^ r * (Finset.univ.filter (IsWeakOn Bs q r)).card
      ≤ q ^ r * ∑ S ∈ idxSubsets,
          ((Finset.univ : Finset (Fin n)).powerset.filter
            (AllBalancedIn (indexedSublist Bs S) q)).card := Nat.mul_le_mul_left _ hbi
    _ = ∑ S ∈ idxSubsets,
          q ^ r * ((Finset.univ : Finset (Fin n)).powerset.filter
            (AllBalancedIn (indexedSublist Bs S) q)).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _S ∈ idxSubsets, 2 ^ n := Finset.sum_le_sum heach
    _ = idxSubsets.card * 2 ^ n := by simp
    _ ≤ 4 ^ r * 2 ^ n := Nat.mul_le_mul_right _ hidx_card

/-! ## Section 2: Parameter Arithmetic & Master Unbalanced-Partition Counting Theorem -/

/-- Eighth-root parameter `qParam m = ⌊m^{1/8}⌋ = √(√(√m))`. -/
def qParam (m : Nat) : Nat :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt m))

/-- Block-size threshold `ΔParam m = 4 * (qParam m) ^ 4`. -/
def ΔParam (m : Nat) : Nat :=
  4 * (qParam m) ^ 4

/-- Target unbalanced-block count `rParam m = logSteps (2 * m) (ΔParam m) / 2`. -/
def rParam (m : Nat) : Nat :=
  logSteps (2 * m) (ΔParam m) / 2

/-- `(qParam m) ^ 8 ≤ m` for every `m : Nat`. -/
theorem qParam_pow_eight_le (m : Nat) : (qParam m) ^ 8 ≤ m := by
  let a := Nat.sqrt m
  let b := Nat.sqrt a
  let q := Nat.sqrt b
  have hq : q * q ≤ b := Nat.sqrt_le b
  have hb : b * b ≤ a := Nat.sqrt_le a
  have ha : a * a ≤ m := Nat.sqrt_le m
  change q ^ 8 ≤ m
  calc q ^ 8 = (q * q) ^ 4 := by ring
    _ ≤ b ^ 4 := Nat.pow_le_pow_left hq 4
    _ = (b * b) ^ 2 := by ring
    _ ≤ a ^ 2 := Nat.pow_le_pow_left hb 2
    _ = a * a := by ring
    _ ≤ m := ha

/-- `m < (qParam m + 1) ^ 8` for every `m : Nat`. -/
theorem lt_qParam_succ_pow_eight (m : Nat) : m < (qParam m + 1) ^ 8 := by
  let a := Nat.sqrt m
  let b := Nat.sqrt a
  let q := Nat.sqrt b
  have hq : b < (q + 1) * (q + 1) := Nat.lt_succ_sqrt b
  have hb : a < (b + 1) * (b + 1) := Nat.lt_succ_sqrt a
  have ha : m < (a + 1) * (a + 1) := Nat.lt_succ_sqrt m
  have hb1 : b + 1 ≤ (q + 1) ^ 2 := by nlinarith
  have ha1 : a + 1 ≤ (q + 1) ^ 4 := by
    have : a < (q + 1) ^ 4 := calc
      a < (b + 1) ^ 2 := by simpa [sq] using hb
      _ ≤ ((q + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hb1 2
      _ = (q + 1) ^ 4 := by ring
    omega
  change m < (q + 1) ^ 8
  calc m < (a + 1) ^ 2 := by simpa [sq] using ha
    _ ≤ ((q + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left ha1 2
    _ = (q + 1) ^ 8 := by ring

/-- Lower bound linking `qParam m` and `rParam m`: whenever `1 ≤ qParam m`,
`(qParam m) ^ 4 < 12 * 3 ^ (2 * rParam m + 1)`. -/
theorem qParam_pow_four_lt_twelve_mul_three_pow (m : Nat) (hq : 1 ≤ qParam m) :
    (qParam m) ^ 4 < 12 * 3 ^ (2 * rParam m + 1) := by
  have hΔ : 1 ≤ ΔParam m := by
    unfold ΔParam
    have : 1 ≤ (qParam m) ^ 4 := Nat.one_le_pow 4 _ hq
    omega
  have hlt := lt_six_mul_three_pow_logSteps (2 * m) (ΔParam m) hΔ
  have hm := qParam_pow_eight_le m
  have hT_le : logSteps (2 * m) (ΔParam m) ≤ 2 * rParam m + 1 := by
    unfold rParam; omega
  have h3le : 3 ^ logSteps (2 * m) (ΔParam m) ≤ 3 ^ (2 * rParam m + 1) :=
    Nat.pow_le_pow_right (by omega) hT_le
  have hmul : 2 * (qParam m) ^ 4 * (qParam m) ^ 4 <
      2 * (qParam m) ^ 4 * (12 * 3 ^ (2 * rParam m + 1)) := by
    calc 2 * (qParam m) ^ 4 * (qParam m) ^ 4
        = 2 * (qParam m) ^ 8 := by ring
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm
      _ < 6 * ΔParam m * 3 ^ logSteps (2 * m) (ΔParam m) := hlt
      _ = 2 * (qParam m) ^ 4 * (12 * 3 ^ logSteps (2 * m) (ΔParam m)) := by unfold ΔParam; ring
      _ ≤ 2 * (qParam m) ^ 4 * (12 * 3 ^ (2 * rParam m + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 12 h3le)
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem two_mul_succ_pow_eight_lt_24_pow_eight (q : Nat) (hq : 4 ≤ q) :
    2 * (q + 1) ^ 8 < 24 * q ^ 8 := by
  have h1 : 4 * (q + 1) ≤ 5 * q := by omega
  have hpow : (4 * (q + 1)) ^ 8 ≤ (5 * q) ^ 8 := Nat.pow_le_pow_left h1 8
  have h58 : 2 * 5 ^ 8 < 24 * 4 ^ 8 := by norm_num
  have hqpos : 0 < q ^ 8 := Nat.pow_pos (by omega)
  have hmul : 4 ^ 8 * (2 * (q + 1) ^ 8) < 4 ^ 8 * (24 * q ^ 8) := by
    calc 4 ^ 8 * (2 * (q + 1) ^ 8)
        = 2 * (4 * (q + 1)) ^ 8 := by rw [Nat.mul_pow]; ring
      _ ≤ 2 * (5 * q) ^ 8 := Nat.mul_le_mul_left 2 hpow
      _ = (2 * 5 ^ 8) * q ^ 8 := by rw [Nat.mul_pow]; ring
      _ < (24 * 4 ^ 8) * q ^ 8 := Nat.mul_lt_mul_of_pos_right h58 hqpos
      _ = 4 ^ 8 * (24 * q ^ 8) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem pow_four_lt_three_pow_cube_pred (q : Nat) (hq : 4 ≤ q) :
    q ^ 4 < 3 ^ (q ^ 3 - 1) := by
  have h1 : q < 2 ^ q := Nat.lt_two_pow_self
  have h2 : q ^ 4 < (2 ^ q) ^ 4 := Nat.pow_lt_pow_left h1 (by omega)
  have h3 : (2 ^ q) ^ 4 = 2 ^ (4 * q) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have h4 : 4 * q ≤ q ^ 3 - 1 := by
    have hq2 : 16 ≤ q * q := by nlinarith
    have hq3 : 16 * q ≤ q ^ 3 := by
      calc 16 * q ≤ (q * q) * q := Nat.mul_le_mul_right q hq2
        _ = q ^ 3 := by ring
    omega
  calc q ^ 4 < 2 ^ (4 * q) := h3 ▸ h2
    _ ≤ 2 ^ (q ^ 3 - 1) := Nat.pow_le_pow_right (by omega) h4
    _ ≤ 3 ^ (q ^ 3 - 1) := Nat.pow_le_pow_left (by omega) _

/-- Upper bound `rParam m ≤ (qParam m) ^ 3` whenever `4 ≤ qParam m`. -/
theorem rParam_le_qParam_cube (m : Nat) (hq : 4 ≤ qParam m) :
    rParam m ≤ (qParam m) ^ 3 := by
  let T := logSteps (2 * m) (ΔParam m)
  by_cases hT : T = 0
  · unfold rParam; change T / 2 ≤ (qParam m) ^ 3; rw [hT]; simp
  · have hΔ : 1 ≤ ΔParam m := by
      unfold ΔParam; have : 1 ≤ (qParam m) ^ 4 := Nat.one_le_pow 4 _ (by omega); omega
    have hle := six_mul_three_pow_pred_logSteps_le (2 * m) (ΔParam m) hΔ (by omega)
    have hm_lt := lt_qParam_succ_pow_eight m
    have h24 := two_mul_succ_pow_eight_lt_24_pow_eight (qParam m) hq
    have h3lt : 3 ^ (T - 1) < (qParam m) ^ 4 := by
      have hmul : 24 * (qParam m) ^ 4 * 3 ^ (T - 1) < 24 * (qParam m) ^ 4 * (qParam m) ^ 4 := by
        calc 24 * (qParam m) ^ 4 * 3 ^ (T - 1)
            = 6 * ΔParam m * 3 ^ (T - 1) := by unfold ΔParam; ring
          _ ≤ 2 * m := hle
          _ < 2 * (qParam m + 1) ^ 8 := Nat.mul_lt_mul_of_pos_left hm_lt (by omega)
          _ < 24 * (qParam m) ^ 8 := h24
          _ = 24 * (qParam m) ^ 4 * (qParam m) ^ 4 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcube := pow_four_lt_three_pow_cube_pred (qParam m) hq
    have hpowlt : 3 ^ (T - 1) < 3 ^ ((qParam m) ^ 3 - 1) := h3lt.trans hcube
    have hTlt : T - 1 < (qParam m) ^ 3 - 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp hpowlt
    change T / 2 ≤ (qParam m) ^ 3
    omega

/-- **Master Unbalanced-Partition Counting Theorem (`exists_unbalanced_balanced_partition`):**
Over any commutative ring `R`, for any `m` with `4 ≤ qParam m` and any syntactic multilinear
formula `Φ : MultilinearFormula R (2 * m)` satisfying
`Φ.size * 4 ^ (rParam m) * (2 * m + 1) < (qParam m) ^ (rParam m)`,
there exists a balanced bipartition `(Y, Z)` of `Fin (2 * m)` (`Disjoint Y Z`,
`Y ∪ Z = Finset.univ`, `Y.card = m`, `Z.card = m`) such that for **every** field `F` and
**every** ring homomorphism `ψ : R →+* F`,
`(partMatrix Y Z (MvPolynomial.map ψ Φ.toMvPoly)).rank < 2 ^ m`. -/
theorem exists_unbalanced_balanced_partition {R : Type} [CommRing R] {m : Nat}
    (hq : 4 ≤ qParam m) (Φ : MultilinearFormula R (2 * m))
    (hsmall : Φ.size * 4 ^ (rParam m) * (2 * m + 1) < (qParam m) ^ (rParam m)) :
    ∃ Y Z : Finset (Fin (2 * m)),
      Disjoint Y Z ∧ Y ∪ Z = Finset.univ ∧ Y.card = m ∧ Z.card = m ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F),
        (partMatrix Y Z (MvPolynomial.map ψ Φ.toMvPoly)).rank < 2 ^ m := by
  classical
  let q := qParam m
  let Δ := ΔParam m
  let r := rParam m
  have hΔ : 1 ≤ Δ := by
    have hq4 : 1 ≤ (qParam m) ^ 4 := Nat.one_le_pow 4 (qParam m) (by omega)
    change 1 ≤ 4 * (qParam m) ^ 4
    omega
  obtain ⟨terms, hlen, hgood, hsum⟩ := raz_log_product_decomposition Φ Δ hΔ
  let logTerms := terms.filter fun P => decide (logSteps (2 * m) Δ ≤ P.largeBlockCount Δ)
  let largeBlocksOf : BlockProd R (2 * m) → List (Finset (Fin (2 * m))) := fun P =>
    ((P.blocks.filter fun p => decide (Δ ≤ p.1.card)).take (2 * r)).map Prod.fst
  let badSet : Finset (Finset (Fin (2 * m))) :=
    logTerms.toFinset.biUnion fun P =>
      Finset.univ.filter (IsWeakOn (largeBlocksOf P) q r)
  have hbad_each : ∀ P ∈ logTerms.toFinset,
      q ^ r * (Finset.univ.filter (IsWeakOn (largeBlocksOf P) q r)).card ≤ 4 ^ r * 2 ^ (2 * m) := by
    intro P hP
    have hPmem : P ∈ logTerms := List.mem_toFinset.mp hP
    have hPlog : logSteps (2 * m) Δ ≤ P.largeBlockCount Δ :=
      of_decide_eq_true (List.mem_filter.mp hPmem).2
    have h2r_le : 2 * r ≤ (P.blocks.filter fun p => decide (Δ ≤ p.1.card)).length := by
      have : 2 * r ≤ logSteps (2 * m) Δ := by dsimp only [r, rParam, Δ]; omega
      exact this.trans hPlog
    have hlenB : (largeBlocksOf P).length = 2 * r := by
      simp only [largeBlocksOf, List.length_map, List.length_take]
      exact Nat.min_eq_left h2r_le
    have hpdB : (largeBlocksOf P).Pairwise Disjoint := by
      dsimp only [largeBlocksOf]
      rw [List.pairwise_map]
      exact (P.pairwiseDisjoint.filter _).take
    have hszB : ∀ B ∈ largeBlocksOf P, 4 * q ^ 4 ≤ B.card := by
      intro B hB
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hB
      have hp' := List.mem_of_mem_take hp
      exact of_decide_eq_true (List.mem_filter.mp hp').2
    have hc := card_isWeakOn_le (largeBlocksOf P) hlenB hpdB hszB
    convert hc using 2
  have hbad_tot : q ^ r * badSet.card ≤ Φ.size * 4 ^ r * 2 ^ (2 * m) := by
    calc q ^ r * badSet.card
        ≤ q ^ r * ∑ P ∈ logTerms.toFinset,
            (Finset.univ.filter (IsWeakOn (largeBlocksOf P) q r)).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ P ∈ logTerms.toFinset,
            q ^ r * (Finset.univ.filter (IsWeakOn (largeBlocksOf P) q r)).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _P ∈ logTerms.toFinset, 4 ^ r * 2 ^ (2 * m) := Finset.sum_le_sum hbad_each
      _ = logTerms.toFinset.card * (4 ^ r * 2 ^ (2 * m)) := by simp
      _ ≤ Φ.size * (4 ^ r * 2 ^ (2 * m)) := by
          have h1 : logTerms.toFinset.card ≤ logTerms.length := List.toFinset_card_le _
          have h2 : logTerms.length ≤ terms.length := List.length_filter_le _ _
          exact Nat.mul_le_mul_right _ (h1.trans (h2.trans hlen))
      _ = Φ.size * 4 ^ r * 2 ^ (2 * m) := by ring
  let balancedAll : Finset (Finset (Fin (2 * m))) :=
    (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  have hbal_card : balancedAll.card = Nat.choose (2 * m) m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hstrict : badSet.card < balancedAll.card := by
    have hch := central_choose_lower m
    have hpow2 : 2 ^ (2 * m) = 4 ^ m := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
    have hch_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
    have hlt : q ^ r * badSet.card < q ^ r * balancedAll.card := by
      calc q ^ r * badSet.card
          ≤ Φ.size * 4 ^ r * 2 ^ (2 * m) := hbad_tot
        _ = Φ.size * 4 ^ r * 4 ^ m := by rw [hpow2]
        _ ≤ Φ.size * 4 ^ r * ((2 * m + 1) * Nat.choose (2 * m) m) :=
            Nat.mul_le_mul_left _ hch
        _ = (Φ.size * 4 ^ r * (2 * m + 1)) * Nat.choose (2 * m) m := by ring
        _ < q ^ r * Nat.choose (2 * m) m := Nat.mul_lt_mul_of_pos_right hsmall hch_pos
        _ = q ^ r * balancedAll.card := by rw [hbal_card]
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hnonempty : (balancedAll \ badSet).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : balancedAll ⊆ badSet := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨Y, hY⟩ := hnonempty
  obtain ⟨hYbal, hYnotbad⟩ := Finset.mem_sdiff.mp hY
  have hYcard : Y.card = m := (Finset.mem_powersetCard.mp hYbal).2
  let Z : Finset (Fin (2 * m)) := Finset.univ \ Y
  have hdisj : Disjoint Y Z := Finset.disjoint_sdiff
  have hcov : Y ∪ Z = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Y)
  have hZcard : Z.card = m := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hcov, Finset.card_univ, Fintype.card_fin, hYcard] at this
    omega
  refine ⟨Y, Z, hdisj, hcov, hYcard, hZcard, ?_⟩
  intro F _ ψ
  have hmap_sum : MvPolynomial.map ψ Φ.toMvPoly =
      (terms.map fun P => (P.mapCoeffs ψ).eval).sum := by
    rw [hsum]
    have haux : ∀ ts : List (BlockProd R (2 * m)),
        MvPolynomial.map ψ (ts.map BlockProd.eval).sum =
          (ts.map fun P => (P.mapCoeffs ψ).eval).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons P tl ih => simp [map_add, BlockProd.eval_mapCoeffs, ih]
    exact haux terms
  have hr_le_cube := rParam_le_qParam_cube m hq
  have hrq_le_2q4 : r * q ≤ 2 * q ^ 4 := by
    calc r * q ≤ q ^ 3 * q := Nat.mul_le_mul_right q hr_le_cube
      _ = q ^ 4 := by ring
      _ ≤ 2 * q ^ 4 := by omega
  have hrq_le_m : r * q ≤ m := by
    have hq4_le_q8 : 2 * q ^ 4 ≤ q ^ 8 := by
      have hq4 : 2 ≤ q ^ 4 := by
        have : 4 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
        omega
      calc 2 * q ^ 4 ≤ q ^ 4 * q ^ 4 := Nat.mul_le_mul_right _ hq4
        _ = q ^ 8 := by ring
    exact hrq_le_2q4.trans (hq4_le_q8.trans (qParam_pow_eight_le m))
  have hterm_rank : ∀ P ∈ terms,
      (partMatrix Y Z (P.mapCoeffs ψ).eval).rank ≤ 2 ^ (m - r * q) := by
    intro P hP
    rcases hgood P hP with hmiss | hlog
    · have hmiss' : (P.mapCoeffs ψ).covered.card + Δ ≤ 2 * m := by
        rw [BlockProd.covered_mapCoeffs]; exact hmiss
      have hdef := logProduct_rank_deficiency_missing hdisj hcov (P.mapCoeffs ψ) hmiss'
      have hexp : m - Δ / 2 ≤ m - r * q := by
        have hΔ2 : Δ / 2 = 2 * q ^ 4 := by dsimp only [Δ, ΔParam, q]; omega
        omega
      exact hdef.trans (Nat.pow_le_pow_right (by omega) hexp)
    · have hPinLog : P ∈ logTerms.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hP, decide_eq_true hlog⟩)
      have hnotWeak : ¬ IsWeakOn (largeBlocksOf P) q r Y := by
        intro hw
        apply hYnotbad
        exact Finset.mem_biUnion.mpr ⟨P, hPinLog, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hw⟩⟩
      unfold IsWeakOn at hnotWeak
      have h2r_le : 2 * r ≤ (P.blocks.filter fun p => decide (Δ ≤ p.1.card)).length := by
        have : 2 * r ≤ logSteps (2 * m) Δ := by dsimp only [r, rParam, Δ]; omega
        exact this.trans hlog
      have hlenB : (largeBlocksOf P).length = 2 * r := by
        simp only [largeBlocksOf, List.length_map, List.length_take]
        exact Nat.min_eq_left h2r_le
      have hpart_len :
          ((largeBlocksOf P).filter fun B => decide (Y ∩ B ∈ balancedSubsets B q)).length +
          ((largeBlocksOf P).filter fun B => !decide (Y ∩ B ∈ balancedSubsets B q)).length =
          (largeBlocksOf P).length := by
        have haux : ∀ (l : List (Finset (Fin (2 * m)))) (f : Finset (Fin (2 * m)) → Bool),
            (l.filter f).length + (l.filter fun x => !f x).length = l.length := by
          intro l f
          induction l with
          | nil => simp
          | cons a tl ih =>
              simp only [List.filter_cons, List.length_cons]
              cases f a <;> simp <;> omega
        exact haux (largeBlocksOf P) _
      have hunbal_B : r ≤ ((largeBlocksOf P).filter fun B =>
          decide (2 * q ≤ blockUnbalance Y Z B)).length := by
        have hge : r ≤ ((largeBlocksOf P).filter fun B =>
            !decide (Y ∩ B ∈ balancedSubsets B q)).length := by omega
        refine hge.trans ?_
        have hmono : ∀ (l : List (Finset (Fin (2 * m)))) (f g : Finset (Fin (2 * m)) → Bool),
            (∀ B ∈ l, f B = true → g B = true) →
            (l.filter f).length ≤ (l.filter g).length := by
          intro l f g hfg
          induction l with
          | nil => simp
          | cons a tl ih =>
              simp only [List.filter_cons]
              cases hfa : f a with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have ih' := ih (fun B hB => hfg B (List.mem_cons_of_mem a hB))
                  cases g a <;> simp <;> omega
              | true =>
                  have hga : g a = true := hfg a List.mem_cons_self hfa
                  simp only [hga, ↓reduceIte, List.length_cons]
                  exact Nat.succ_le_succ (ih fun B hB => hfg B (List.mem_cons_of_mem a hB))
        refine hmono (largeBlocksOf P) _ _ fun B _ hnotB => ?_
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hnotB ⊢
        have hZB : Z ∩ B = B \ (Y ∩ B) := by
          ext i
          simp only [Z, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        unfold balancedSubsets at hnotB
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.inter_subset_right, true_and,
          not_lt] at hnotB
        unfold blockUnbalance
        rw [hZB]
        exact hnotB
      have hcount_blocks :
          ((largeBlocksOf P).filter fun B => decide (2 * q ≤ blockUnbalance Y Z B)).length ≤
          ((P.mapCoeffs ψ).blocks.filter fun p => decide (2 * q ≤ blockUnbalance Y Z p.1)).length := by
        have hmap_eq : ((P.mapCoeffs ψ).blocks.filter fun p =>
            decide (2 * q ≤ blockUnbalance Y Z p.1)).length =
            (P.blocks.filter fun p => decide (2 * q ≤ blockUnbalance Y Z p.1)).length := by
          have haux : ∀ bs : List (Finset (Fin (2 * m)) × MvPolynomial (Fin (2 * m)) R),
              ((bs.map fun p => (p.1, MvPolynomial.map ψ p.2)).filter fun p =>
                decide (2 * q ≤ blockUnbalance Y Z p.1)).length =
              (bs.filter fun p => decide (2 * q ≤ blockUnbalance Y Z p.1)).length := by
            intro bs
            induction bs with
            | nil => rfl
            | cons p tl ih =>
                simp only [List.map_cons, List.filter_cons]
                cases decide (2 * q ≤ blockUnbalance Y Z p.1) <;> simp [ih]
          exact haux P.blocks
        rw [hmap_eq]
        dsimp only [largeBlocksOf]
        rw [List.filter_map, List.length_map]
        have htake_le : ∀ {α : Type} (l : List α) (k : Nat) (f : α → Bool),
            ((l.take k).filter f).length ≤ (l.filter f).length := by
          intro α l
          induction l with
          | nil => intro k f; simp
          | cons a tl ih =>
              intro k f
              cases k with
              | zero => simp
              | succ k =>
                  simp only [List.take_succ_cons, List.filter_cons]
                  cases f a <;> simp [ih k f]
        have hflt_le : ∀ {α : Type} (l : List α) (f g : α → Bool),
            ((l.filter g).filter f).length ≤ (l.filter f).length := by
          intro α l f g
          induction l with
          | nil => simp
          | cons a tl ih =>
              simp only [List.filter_cons]
              cases hga : g a with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hfa : f a with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
                  | true => simp only [↓reduceIte, List.length_cons]; omega
              | true =>
                  simp only [↓reduceIte, List.filter_cons]
                  cases hfa : f a with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
                  | true => simp only [↓reduceIte, List.length_cons]; omega
        exact (htake_le _ _ _).trans (hflt_le _ _ _)
      exact logProduct_rank_deficiency_unbalanced hdisj hcov (P.mapCoeffs ψ)
        (hunbal_B.trans hcount_blocks)
  have hrank_le : (partMatrix Y Z (MvPolynomial.map ψ Φ.toMvPoly)).rank ≤
      Φ.size * 2 ^ (m - r * q) := by
    rw [hmap_sum]
    have hsum_le := partMatrix_rank_list_sum_le Y Z (terms.map fun P => (P.mapCoeffs ψ).eval)
    have hlist_le :
        ((terms.map fun P => (P.mapCoeffs ψ).eval).map fun Q => (partMatrix Y Z Q).rank).sum ≤
          terms.length * 2 ^ (m - r * q) := by
      rw [List.map_map]
      have haux : ∀ (ts : List (BlockProd R (2 * m))),
          (∀ P ∈ ts, (partMatrix Y Z (P.mapCoeffs ψ).eval).rank ≤ 2 ^ (m - r * q)) →
          (ts.map fun P => (partMatrix Y Z (P.mapCoeffs ψ).eval).rank).sum ≤
            ts.length * 2 ^ (m - r * q) := by
        intro ts
        induction ts with
        | nil => intro _; simp
        | cons P tl ih =>
            intro hts
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have h1 := hts P List.mem_cons_self
            have h2 := ih fun Q hQ => hts Q (List.mem_cons_of_mem P hQ)
            omega
      exact haux terms hterm_rank
    exact hsum_le.trans (hlist_le.trans (Nat.mul_le_mul_right _ hlen))
  have hsz_lt_pow : Φ.size < 2 ^ (r * q) := by
    have h1 : Φ.size ≤ Φ.size * 4 ^ r * (2 * m + 1) := by
      have hpos : 1 ≤ 4 ^ r * (2 * m + 1) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      calc Φ.size = Φ.size * 1 := (Nat.mul_one _).symm
        _ ≤ Φ.size * (4 ^ r * (2 * m + 1)) := Nat.mul_le_mul_left _ hpos
        _ = Φ.size * 4 ^ r * (2 * m + 1) := by ring
    have hq_le : q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
    have hqr : q ^ r ≤ 2 ^ (r * q) := by
      calc q ^ r ≤ (2 ^ q) ^ r := Nat.pow_le_pow_left hq_le r
        _ = 2 ^ (r * q) := by rw [← Nat.pow_mul, Nat.mul_comm]
    exact (h1.trans_lt hsmall).trans_le hqr
  calc (partMatrix Y Z (MvPolynomial.map ψ Φ.toMvPoly)).rank
      ≤ Φ.size * 2 ^ (m - r * q) := hrank_le
    _ < 2 ^ (r * q) * 2 ^ (m - r * q) :=
        Nat.mul_lt_mul_of_pos_right hsz_lt_pow (Nat.pow_pos (by omega))
    _ = 2 ^ (r * q + (m - r * q)) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ m := by rw [Nat.add_sub_of_le hrq_le_m]

/-! ## Section 3: Block-Diagonal Pairing Substitutions for `Perm_n` and `Det_n` -/

/-- Construct a permutation `π : Equiv.Perm (Fin (2 * m))` sending even indices `2k` into `Y`
and odd indices `2k + 1` into `Z` for any balanced bipartition `(Y, Z)` of `Fin (2 * m)`. -/
theorem exists_perm_of_balanced_partition {m : Nat}
    {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z) (_hcov : Y ∪ Z = Finset.univ)
    (hY : Y.card = m) (hZ : Z.card = m) :
    ∃ π : Equiv.Perm (Fin (2 * m)),
      Finset.univ.image (fun k : Fin m => π ⟨2 * k.val, by omega⟩) = Y ∧
      Finset.univ.image (fun k : Fin m => π ⟨2 * k.val + 1, by omega⟩) = Z := by
  have hYcard : Fintype.card (Fin m) = Fintype.card ↥Y := by
    rw [Fintype.card_fin, Fintype.card_coe, hY]
  have hZcard : Fintype.card (Fin m) = Fintype.card ↥Z := by
    rw [Fintype.card_fin, Fintype.card_coe, hZ]
  let eY : Fin m ≃ ↥Y := Fintype.equivOfCardEq hYcard
  let eZ : Fin m ≃ ↥Z := Fintype.equivOfCardEq hZcard
  let f : Fin (2 * m) → Fin (2 * m) := fun r =>
    if r.val % 2 = 0 then (eY ⟨r.val / 2, by omega⟩).1 else (eZ ⟨r.val / 2, by omega⟩).1
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · simp only [ha, hb, ↓reduceIte] at hab
      have hEq : (⟨a.val / 2, by omega⟩ : Fin m) = ⟨b.val / 2, by omega⟩ :=
        eY.injective (Subtype.ext hab)
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at hab
      exact absurd ((eY _).2) (Finset.disjoint_right.mp hdisj (hab ▸ (eZ _).2))
    · simp only [ha, hb, ↓reduceIte] at hab
      exact absurd ((eZ _).2) (Finset.disjoint_left.mp hdisj (hab ▸ (eY _).2))
    · simp only [ha, hb, ↓reduceIte] at hab
      have hEq : (⟨a.val / 2, by omega⟩ : Fin m) = ⟨b.val / 2, by omega⟩ :=
        eZ.injective (Subtype.ext hab)
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin (2 * m)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨π, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, π, Equiv.ofBijective_apply, f]
    constructor
    · rintro ⟨k, rfl⟩
      have hev : (2 * k.val) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      exact (eY _).2
    · intro hx
      let k := eY.symm ⟨x, hx⟩
      refine ⟨k, ?_⟩
      have hev : (2 * k.val) % 2 = 0 := by omega
      have hdiv : (⟨2 * k.val / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      simp only [hev, ↓reduceIte, hdiv, k, Equiv.apply_symm_apply]
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, π, Equiv.ofBijective_apply, f]
    constructor
    · rintro ⟨k, rfl⟩
      have hodd : ¬ (2 * k.val + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte]
      exact (eZ _).2
    · intro hx
      let k := eZ.symm ⟨x, hx⟩
      refine ⟨k, ?_⟩
      have hodd : ¬ (2 * k.val + 1) % 2 = 0 := by omega
      have hdiv : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      simp only [hodd, ↓reduceIte, hdiv, k, Equiv.apply_symm_apply]

/-- Diagonal-embedding map from `Fin (2 * (n / 2))` into the top-left diagonal entries of
`Fin (n * n)`. -/
def diagEmb (n : Nat) (i : Fin (2 * (n / 2))) : Fin (n * n) :=
  flatMatIdx ⟨i.val, by omega⟩ ⟨i.val, by omega⟩

/-- Partial inverse to `diagEmb n`: returns `some i` on top-left diagonal entries `i < 2 * (n / 2)`
and `none` elsewhere. -/
def diagInv (n : Nat) (v : Fin (n * n)) : Option (Fin (2 * (n / 2))) :=
  if _h : 0 < n then
    let r := v.val / n
    let c := v.val % n
    if hrc : r = c ∧ r < 2 * (n / 2) then some ⟨r, hrc.2⟩ else none
  else
    none

/-- Left-inverse property `diagInv n (diagEmb n i) = some i`. -/
theorem diagInv_diagEmb (n : Nat) (i : Fin (2 * (n / 2))) :
    diagInv n (diagEmb n i) = some i := by
  have hi_lt : i.val < n := by have := i.isLt; omega
  have hn : 0 < n := by omega
  unfold diagInv diagEmb flatMatIdx
  have hr : (i.val * n + i.val) / n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt hi_lt, Nat.add_zero]
  have hc : (i.val * n + i.val) % n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
  simp only [hn, ↓reduceDIte, hr, hc, i.isLt, and_self, Fin.eta]

/-- Right-inverse property `diagInv n v = some i → diagEmb n i = v`. -/
theorem diagEmb_of_diagInv_some (n : Nat) (v : Fin (n * n)) (i : Fin (2 * (n / 2)))
    (h : diagInv n v = some i) : diagEmb n i = v := by
  dsimp only [diagInv] at h
  split_ifs at h with hn hrc
  · have hi : i = ⟨v.val / n, hrc.2⟩ := (Option.some.inj h).symm
    subst hi
    apply Fin.ext
    dsimp only [diagEmb, flatMatIdx]
    have hdm := Nat.div_add_mod v.val n
    rw [Nat.mul_comm] at hdm
    omega

/-- Off-diagonal `{0, 1}` assignment `blockDiagAssign n π F` placing `1` at paired `2 × 2`
off-diagonal entries `(π(2k), π(2k+1))` and `(π(2k+1), π(2k))`, plus `1` at the corner `(n-1, n-1)`
when `n` is odd, and `0` everywhere else. -/
def blockDiagAssign (n : Nat) (π : Equiv.Perm (Fin (2 * (n / 2))))
    (F : Type) [CommSemiring F] (v : Fin (n * n)) : F :=
  if _h : 0 < n then
    let r := v.val / n
    let c := v.val % n
    if hlt : r < 2 * (n / 2) ∧ c < 2 * (n / 2) then
      let pr := π.symm ⟨r, hlt.1⟩
      let pc := π.symm ⟨c, hlt.2⟩
      if pr ≠ pc ∧ pr.val / 2 = pc.val / 2 then 1 else 0
    else if r = c then 1 else 0
  else
    0

/-- Substituted variable map `Fin (n * n) → MvPolynomial (Fin (2 * (n / 2))) F` associated with
`diagInv n` and `blockDiagAssign n π F`. -/
noncomputable def blockDiagSubst (n : Nat) (π : Equiv.Perm (Fin (2 * (n / 2))))
    (F : Type) [CommSemiring F] (v : Fin (n * n)) : MvPolynomial (Fin (2 * (n / 2))) F :=
  match diagInv n v with
  | some j => MvPolynomial.X j
  | none => MvPolynomial.C (blockDiagAssign n π F v)

private def blockSwap {m : Nat} (I : Finset (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun r :=
    if (⟨r.val / 2, by omega⟩ : Fin m) ∈ I then r
    else if _hr : r.val % 2 = 0 then ⟨r.val + 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  invFun r :=
    if (⟨r.val / 2, by omega⟩ : Fin m) ∈ I then r
    else if _hr : r.val % 2 = 0 then ⟨r.val + 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  left_inv r := by
    dsimp only
    by_cases hI : (⟨r.val / 2, by omega⟩ : Fin m) ∈ I
    · simp [hI]
    · simp only [hI, ↓reduceIte]
      by_cases hev : r.val % 2 = 0
      · have hdiv : (⟨(r.val + 1) / 2, by omega⟩ : Fin m) = ⟨r.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hodd : ¬ (r.val + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceDIte, hdiv, hI, ↓reduceIte, hodd]
        exact Fin.ext rfl
      · have hdiv : (⟨(r.val - 1) / 2, by omega⟩ : Fin m) = ⟨r.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hev' : (r.val - 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceDIte, hdiv, hI, ↓reduceIte, hev']
        exact Fin.ext (by dsimp only; omega)
  right_inv r := by
    dsimp only
    by_cases hI : (⟨r.val / 2, by omega⟩ : Fin m) ∈ I
    · simp [hI]
    · simp only [hI, ↓reduceIte]
      by_cases hev : r.val % 2 = 0
      · have hdiv : (⟨(r.val + 1) / 2, by omega⟩ : Fin m) = ⟨r.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hodd : ¬ (r.val + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceDIte, hdiv, hI, ↓reduceIte, hodd]
        exact Fin.ext rfl
      · have hdiv : (⟨(r.val - 1) / 2, by omega⟩ : Fin m) = ⟨r.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hev' : (r.val - 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceDIte, hdiv, hI, ↓reduceIte, hev']
        exact Fin.ext (by dsimp only; omega)

private theorem blockSwap_injective (m : Nat) :
    Function.Injective (blockSwap (m := m)) := by
  intro I₁ I₂ hEq
  ext k
  have h := congrArg (fun τ : Equiv.Perm (Fin (2 * m)) => τ ⟨2 * k.val, by omega⟩) hEq
  dsimp only [blockSwap, Equiv.coe_fn_mk] at h
  have hdiv : (⟨2 * k.val / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
  have hev : (2 * k.val) % 2 = 0 := by omega
  simp only [hdiv, hev, ↓reduceDIte] at h
  by_cases h1 : k ∈ I₁ <;> by_cases h2 : k ∈ I₂
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte] at h
    have hv := congrArg Fin.val h; dsimp at hv; omega
  · simp only [h1, h2, ↓reduceIte] at h
    have hv := congrArg Fin.val h; dsimp at hv; omega
  · simp [h1, h2]

private theorem blockSwap_sign {m : Nat} (I : Finset (Fin m)) :
    Equiv.Perm.sign (blockSwap I) = (-1 : ℤˣ) ^ (Finset.univ \ I).card := by
  classical
  have haux : ∀ (S : Finset (Fin m)),
      Equiv.Perm.sign (blockSwap (Finset.univ \ S)) = (-1 : ℤˣ) ^ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
        have hid : blockSwap (Finset.univ \ (∅ : Finset (Fin m))) = 1 := by
          ext r; simp [blockSwap]
        rw [hid, map_one, Finset.card_empty, pow_zero]
    | insert k S hk ih =>
        let e0 : Fin (2 * m) := ⟨2 * k.val, by omega⟩
        let e1 : Fin (2 * m) := ⟨2 * k.val + 1, by omega⟩
        have hne : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
        have hmul : blockSwap (Finset.univ \ insert k S) =
            Equiv.swap e0 e1 * blockSwap (Finset.univ \ S) := by
          ext r
          simp only [Equiv.Perm.mul_apply, blockSwap, Equiv.coe_fn_mk, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          by_cases hrk : (⟨r.val / 2, by omega⟩ : Fin m) = k
          · have hr_or : r = e0 ∨ r = e1 := by
              have hrv := congrArg Fin.val hrk; dsimp at hrv
              by_cases hev : r.val % 2 = 0
              · exact Or.inl (Fin.ext (by dsimp [e0]; omega))
              · exact Or.inr (Fin.ext (by dsimp [e1]; omega))
            rcases hr_or with rfl | rfl
            · have hev : e0.val % 2 = 0 := by dsimp [e0]; omega
              simp only [hrk, not_true_eq_false, false_and, ↓reduceIte, hk, not_false_eq_true,
                hev, ↓reduceDIte, Equiv.swap_apply_left]
              rfl
            · have hodd : ¬ e1.val % 2 = 0 := by dsimp [e1]; omega
              simp only [hrk, not_true_eq_false, false_and, ↓reduceIte, hk, not_false_eq_true,
                hodd, ↓reduceDIte, Equiv.swap_apply_right]
              rfl
          · simp only [hrk, not_false_eq_true, true_and]
            have hne0 : ∀ r' : Fin (2 * m), (⟨r'.val / 2, by omega⟩ : Fin m) ≠ k →
                r' ≠ e0 ∧ r' ≠ e1 := fun r' h' =>
              ⟨fun h => h' (Fin.ext (by have := congrArg Fin.val h; dsimp [e0] at this; dsimp; omega)),
               fun h => h' (Fin.ext (by have := congrArg Fin.val h; dsimp [e1] at this; dsimp; omega))⟩
            by_cases hrS : (⟨r.val / 2, by omega⟩ : Fin m) ∈ S
            · simp only [hrS, not_true_eq_false, ↓reduceIte]
              by_cases hev : r.val % 2 = 0
              · simp only [hev, ↓reduceDIte]
                have hd : (⟨(r.val + 1) / 2, by omega⟩ : Fin m) ≠ k := by
                  intro h; apply hrk; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; dsimp; omega
                have hne' := hne0 ⟨r.val + 1, by omega⟩ hd
                rw [Equiv.swap_apply_of_ne_of_ne hne'.1 hne'.2]
              · simp only [hev, ↓reduceDIte]
                have hd : (⟨(r.val - 1) / 2, by omega⟩ : Fin m) ≠ k := by
                  intro h; apply hrk; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; dsimp; omega
                have hne' := hne0 ⟨r.val - 1, by omega⟩ hd
                rw [Equiv.swap_apply_of_ne_of_ne hne'.1 hne'.2]
            · simp only [hrS, not_false_eq_true, ↓reduceIte]
              have hne' := hne0 r hrk
              rw [Equiv.swap_apply_of_ne_of_ne hne'.1 hne'.2]
        rw [hmul, map_mul, Equiv.Perm.sign_swap hne, ih, Finset.card_insert_of_notMem hk, pow_succ']
  have hcomp : Finset.univ \ (Finset.univ \ I) = I := by
    ext k; simp
  simpa [hcomp] using haux (Finset.univ \ I)

private theorem perm_eq_blockSwap_of_block_preserving {m : Nat} (σ : Equiv.Perm (Fin (2 * m)))
    (hpres : ∀ r : Fin (2 * m), (σ r).val / 2 = r.val / 2) :
    ∃ I : Finset (Fin m), σ = blockSwap I := by
  let I : Finset (Fin m) := Finset.univ.filter fun k => σ ⟨2 * k.val, by omega⟩ = ⟨2 * k.val, by omega⟩
  refine ⟨I, ?_⟩
  ext r
  let k : Fin m := ⟨r.val / 2, by omega⟩
  let e0 : Fin (2 * m) := ⟨2 * k.val, by omega⟩
  let e1 : Fin (2 * m) := ⟨2 * k.val + 1, by omega⟩
  have hrange : ∀ x : Fin (2 * m), x.val / 2 = k.val → x = e0 ∨ x = e1 := fun x hx => by
    by_cases hev : x.val % 2 = 0
    · exact Or.inl (Fin.ext (by dsimp [e0]; omega))
    · exact Or.inr (Fin.ext (by dsimp [e1]; omega))
  have hσ0 : σ e0 = e0 ∨ σ e0 = e1 := hrange (σ e0) (by rw [hpres e0]; dsimp [e0]; omega)
  have hσ1 : σ e1 = e0 ∨ σ e1 = e1 := hrange (σ e1) (by rw [hpres e1]; dsimp [e1]; omega)
  have hne01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  have hr_or : r = e0 ∨ r = e1 := hrange r rfl
  simp only [blockSwap, Equiv.coe_fn_mk]
  change (σ r).val =
    (if k ∈ I then r else if _hr : r.val % 2 = 0 then ⟨r.val + 1, by omega⟩ else ⟨r.val - 1, by omega⟩).val
  by_cases hkI : k ∈ I
  · have hfix0 : σ e0 = e0 := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hkI; exact hkI
    have hfix1 : σ e1 = e1 := hσ1.resolve_left fun h => hne01 (σ.injective (h.trans hfix0.symm)).symm
    simp only [hkI, ↓reduceIte]
    rcases hr_or with hr_eq | hr_eq
    · rw [hr_eq, hfix0]
    · rw [hr_eq, hfix1]
  · have hnot0 : σ e0 ≠ e0 := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hkI; exact hkI
    have hsw0 : σ e0 = e1 := hσ0.resolve_left hnot0
    have hsw1 : σ e1 = e0 := hσ1.resolve_right fun h => hne01 (σ.injective (hsw0.trans h.symm))
    simp only [hkI, ↓reduceIte]
    rcases hr_or with hr_eq | hr_eq
    · rw [hr_eq]
      have hev : e0.val % 2 = 0 := by dsimp [e0]; omega
      simp only [hev, ↓reduceDIte, hsw0]; rfl
    · rw [hr_eq]
      have hodd : ¬ e1.val % 2 = 0 := by dsimp [e1]; omega
      simp only [hodd, ↓reduceDIte, hsw1]; rfl

private def liftPermToN (n : Nat) (τ : Equiv.Perm (Fin (2 * (n / 2)))) : Equiv.Perm (Fin n) where
  toFun r :=
    if h : r.val < 2 * (n / 2) then ⟨(τ ⟨r.val, h⟩).val, by omega⟩ else r
  invFun r :=
    if h : r.val < 2 * (n / 2) then ⟨(τ.symm ⟨r.val, h⟩).val, by omega⟩ else r
  left_inv r := by
    dsimp only
    by_cases h : r.val < 2 * (n / 2)
    · simp only [h, ↓reduceDIte, (τ ⟨r.val, h⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv r := by
    dsimp only
    by_cases h : r.val < 2 * (n / 2)
    · simp only [h, ↓reduceDIte, (τ.symm ⟨r.val, h⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

private theorem liftPermToN_mul (n : Nat) (τ₁ τ₂ : Equiv.Perm (Fin (2 * (n / 2)))) :
    liftPermToN n (τ₁ * τ₂) = liftPermToN n τ₁ * liftPermToN n τ₂ := by
  ext r
  simp only [liftPermToN, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
  by_cases h : r.val < 2 * (n / 2)
  · simp only [h, ↓reduceDIte, (τ₂ ⟨r.val, h⟩).isLt, Fin.eta]
  · simp only [h, ↓reduceDIte]

private theorem liftPermToN_sign (n : Nat) (τ : Equiv.Perm (Fin (2 * (n / 2)))) :
    Equiv.Perm.sign (liftPermToN n τ) = Equiv.Perm.sign τ := by
  have hswap : ∀ a b : Fin (2 * (n / 2)),
      liftPermToN n (Equiv.swap a b) =
        Equiv.swap (⟨a.val, by omega⟩ : Fin n) ⟨b.val, by omega⟩ := by
    intro a b
    ext r
    simp only [liftPermToN, Equiv.coe_fn_mk]
    by_cases h : r.val < 2 * (n / 2)
    · simp only [h, ↓reduceDIte]
      by_cases ha : r.val = a.val
      · have hr1 : (⟨r.val, h⟩ : Fin (2 * (n / 2))) = a := Fin.ext ha
        have hr2 : r = ⟨a.val, by omega⟩ := Fin.ext ha
        rw [hr1, hr2, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hb : r.val = b.val
        · have hr1 : (⟨r.val, h⟩ : Fin (2 * (n / 2))) = b := Fin.ext hb
          have hr2 : r = ⟨b.val, by omega⟩ := Fin.ext hb
          rw [hr1, hr2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have hne1 : (⟨r.val, h⟩ : Fin (2 * (n / 2))) ≠ a := fun e => ha (congrArg Fin.val e)
          have hne2 : (⟨r.val, h⟩ : Fin (2 * (n / 2))) ≠ b := fun e => hb (congrArg Fin.val e)
          have hne1' : r ≠ ⟨a.val, by omega⟩ := fun e => ha (congrArg Fin.val e)
          have hne2' : r ≠ ⟨b.val, by omega⟩ := fun e => hb (congrArg Fin.val e)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
    · simp only [h, ↓reduceDIte]
      have hne1 : r ≠ ⟨a.val, by omega⟩ := fun e => h (by rw [e]; exact a.isLt)
      have hne2 : r ≠ ⟨b.val, by omega⟩ := fun e => h (by rw [e]; exact b.isLt)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  refine Equiv.Perm.swap_induction_on τ ?_ ?_
  · have h1 : liftPermToN n 1 = 1 := by
      ext r; simp only [liftPermToN, Equiv.coe_fn_mk, Equiv.Perm.one_apply]; split_ifs <;> rfl
    rw [h1, map_one, map_one]
  · intro f x y hxy ih
    rw [liftPermToN_mul, map_mul, map_mul, hswap, Equiv.Perm.sign_swap hxy, ih]
    have hxy' : (⟨x.val, by omega⟩ : Fin n) ≠ ⟨y.val, by omega⟩ :=
      fun e => hxy (Fin.ext (congrArg (Fin.val : Fin n → Nat) e))
    rw [Equiv.Perm.sign_swap hxy']

private theorem blockDiagSubst_eval_entry (n : Nat) (π : Equiv.Perm (Fin (2 * (n / 2))))
    (F : Type) [CommSemiring F] (r c : Fin n) :
    blockDiagSubst n π F (flatMatIdx r c) =
      if h : r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2) then
        if r = c then MvPolynomial.X ⟨r.val, h.1⟩
        else if (π.symm ⟨r.val, h.1⟩).val / 2 = (π.symm ⟨c.val, h.2⟩).val / 2 then 1 else 0
      else if r = c then 1 else 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  have hdiv : (flatMatIdx r c).val / n = r.val := by
    dsimp only [flatMatIdx]
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (flatMatIdx r c).val % n = c.val := by
    dsimp only [flatMatIdx]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  unfold blockDiagSubst
  by_cases hlt : r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2)
  · rw [dite_eq_left hlt]
    by_cases hrc : r = c
    · subst hrc
      have hinv : diagInv n (flatMatIdx r r) = some ⟨r.val, hlt.1⟩ := by
        unfold diagInv; simp only [hn, ↓reduceDIte, hdiv, hmod, hlt.1, and_self]
      simp [hinv]
    · have hinv : diagInv n (flatMatIdx r c) = none := by
        unfold diagInv
        simp only [hn, ↓reduceDIte, hdiv, hmod]
        have hne : ¬ (r.val = c.val ∧ r.val < 2 * (n / 2)) :=
          fun h => hrc (Fin.ext h.1)
        simp [hne]
      rw [hinv]
      simp only [hrc, ↓reduceIte]
      unfold blockDiagAssign
      simp only [hn, ↓reduceDIte, hdiv, hmod, hlt, and_self]
      have hne_p : π.symm ⟨r.val, hlt.1⟩ ≠ π.symm ⟨c.val, hlt.2⟩ :=
        fun h => hrc (Fin.ext (congrArg (Fin.val : Fin (2 * (n / 2)) → Nat) (π.symm.injective h)))
      simp only [hne_p, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp
  · rw [dite_eq_right hlt]
    have hinv : diagInv n (flatMatIdx r c) = none := by
      unfold diagInv
      simp only [hn, ↓reduceDIte, hdiv, hmod]
      have hnot : ¬ (r.val = c.val ∧ r.val < 2 * (n / 2)) := by
        rintro ⟨h1, h2⟩; exact hlt ⟨h2, h1 ▸ h2⟩
      simp [hnot]
    rw [hinv]
    unfold blockDiagAssign
    simp only [hn, ↓reduceDIte, hdiv, hmod, hlt]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
      simp [hrc, hne]

private theorem eval_blockDiag_weighted_perm (n : Nat) (π : Equiv.Perm (Fin (2 * (n / 2))))
    (F : Type) [CommSemiring F] (sgnWeight : Equiv.Perm (Fin n) → F)
    (hconj : ∀ σ τ : Equiv.Perm (Fin n), sgnWeight (τ * σ * τ⁻¹) = sgnWeight σ)
    (c : F)
    (hblock : ∀ I : Finset (Fin (n / 2)),
      sgnWeight (liftPermToN n (blockSwap I)) = c ^ (Finset.univ \ I).card) :
    (∑ σ : Equiv.Perm (Fin n),
      MvPolynomial.C (sgnWeight σ) *
        ∏ r : Fin n, blockDiagSubst n π F (flatMatIdx r (σ r))) =
      pairedProdPoly
        (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩)
        (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) c := by
  classical
  let m := n / 2
  let y : Fin m → Fin (2 * m) := fun k => π ⟨2 * k.val, by omega⟩
  let z : Fin m → Fin (2 * m) := fun k => π ⟨2 * k.val + 1, by omega⟩
  let πN : Equiv.Perm (Fin n) := liftPermToN n π
  let conjEquiv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => πN * σ * πN⁻¹
      invFun := fun σ => πN⁻¹ * σ * πN
      left_inv := fun σ => by group
      right_inv := fun σ => by group }
  rw [← Equiv.sum_comp conjEquiv]
  let B : Fin n → Fin n → MvPolynomial (Fin (2 * m)) F := fun r col =>
    blockDiagSubst n π F (flatMatIdx (πN r) (πN col))
  have hB_eq : ∀ r col : Fin n,
      B r col =
        if h : r.val < 2 * m ∧ col.val < 2 * m then
          if r = col then MvPolynomial.X (π ⟨r.val, h.1⟩)
          else if r.val / 2 = col.val / 2 then 1 else 0
        else if r = col then 1 else 0 := by
    intro r col
    dsimp only [B]
    rw [blockDiagSubst_eval_entry]
    by_cases hlt : r.val < 2 * m ∧ col.val < 2 * m
    · have hπr : πN r = ⟨(π ⟨r.val, hlt.1⟩).val, by omega⟩ := by
        dsimp only [πN, liftPermToN, Equiv.coe_fn_mk]; exact dite_eq_left hlt.1
      have hπc : πN col = ⟨(π ⟨col.val, hlt.2⟩).val, by omega⟩ := by
        dsimp only [πN, liftPermToN, Equiv.coe_fn_mk]; exact dite_eq_left hlt.2
      have hlt' : (πN r).val < 2 * m ∧ (πN col).val < 2 * m := by
        rw [hπr, hπc]; exact ⟨(π _).isLt, (π _).isLt⟩
      rw [dite_eq_left hlt', dite_eq_left hlt]
      have hsym_r : π.symm ⟨(πN r).val, hlt'.1⟩ = ⟨r.val, hlt.1⟩ := by
        have hEq : (⟨(πN r).val, hlt'.1⟩ : Fin (2 * m)) = π ⟨r.val, hlt.1⟩ :=
          Fin.ext (congrArg (Fin.val : Fin n → Nat) hπr)
        rw [hEq, Equiv.symm_apply_apply]
      have hsym_c : π.symm ⟨(πN col).val, hlt'.2⟩ = ⟨col.val, hlt.2⟩ := by
        have hEq : (⟨(πN col).val, hlt'.2⟩ : Fin (2 * m)) = π ⟨col.val, hlt.2⟩ :=
          Fin.ext (congrArg (Fin.val : Fin n → Nat) hπc)
        rw [hEq, Equiv.symm_apply_apply]
      rw [hsym_r, hsym_c]
      by_cases hrc : r = col
      · subst hrc
        have hX : (⟨(πN r).val, hlt'.1⟩ : Fin (2 * m)) = π ⟨r.val, hlt.1⟩ :=
          Fin.ext (congrArg (Fin.val : Fin n → Nat) hπr)
        simp [hX]
      · have hne : πN r ≠ πN col := fun h => hrc (πN.injective h)
        simp [hrc, hne]
    · have hlt' : ¬ ((πN r).val < 2 * m ∧ (πN col).val < 2 * m) := by
        rintro ⟨hr', hc'⟩
        apply hlt
        constructor
        · by_contra hr
          have : πN r = r := by dsimp only [πN, liftPermToN, Equiv.coe_fn_mk]; exact dite_eq_right hr
          rw [this] at hr'; exact hr hr'
        · by_contra hc
          have : πN col = col := by dsimp only [πN, liftPermToN, Equiv.coe_fn_mk]; exact dite_eq_right hc
          rw [this] at hc'; exact hc hc'
      rw [dite_eq_right hlt', dite_eq_right hlt]
      by_cases hrc : r = col
      · subst hrc; simp
      · have hne : πN r ≠ πN col := fun h => hrc (πN.injective h)
        simp [hrc, hne]
  have hsum_B :
      (∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C (sgnWeight (conjEquiv σ)) *
          ∏ r : Fin n, blockDiagSubst n π F (flatMatIdx r ((conjEquiv σ) r))) =
      ∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C (sgnWeight σ) * ∏ r : Fin n, B r (σ r) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show sgnWeight (conjEquiv σ) = sgnWeight σ from hconj σ πN]
    congr 1
    rw [← Equiv.prod_comp πN]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hconj_r : (conjEquiv σ) (πN r) = πN (σ r) := by
      simp [conjEquiv, Equiv.Perm.mul_apply]
    rw [hconj_r]
  rw [hsum_B]
  let blockPerms : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.image fun I : Finset (Fin m) => liftPermToN n (blockSwap I)
  have hzero_out : ∀ σ : Equiv.Perm (Fin n), σ ∉ blockPerms →
      MvPolynomial.C (sgnWeight σ) * ∏ r : Fin n, B r (σ r) = 0 := by
    intro σ hnot
    suffices hprod : ∏ r : Fin n, B r (σ r) = 0 by rw [hprod, mul_zero]
    by_contra hnz
    have hall : ∀ r : Fin n, B r (σ r) ≠ 0 := fun r hr =>
      hnz (Finset.prod_eq_zero (Finset.mem_univ r) hr)
    have hfix_tail : ∀ r : Fin n, ¬ r.val < 2 * m → σ r = r := by
      intro r hr
      have h1 := hall r
      rw [hB_eq] at h1
      have hnotlt : ¬ (r.val < 2 * m ∧ (σ r).val < 2 * m) := fun h => hr h.1
      simp only [hnotlt, ↓reduceDIte] at h1
      by_contra hne
      have hne' : r ≠ σ r := Ne.symm hne
      simp [hne'] at h1
    have hlt_pres : ∀ r : Fin n, r.val < 2 * m → (σ r).val < 2 * m ∧ r.val / 2 = (σ r).val / 2 := by
      intro r hr
      have h1 := hall r
      rw [hB_eq] at h1
      by_cases hσlt : (σ r).val < 2 * m
      · refine ⟨hσlt, ?_⟩
        simp only [hr, hσlt, and_self, ↓reduceDIte] at h1
        by_cases hEq : r = σ r
        · rw [← hEq]
        · simp only [hEq, ↓reduceIte] at h1
          by_contra hdiv
          simp [hdiv] at h1
      · exfalso
        have htail := hfix_tail (σ r) hσlt
        have heq := σ.injective htail
        exact hσlt (by rw [heq]; exact hr)
    let τ : Equiv.Perm (Fin (2 * m)) :=
      { toFun := fun r => ⟨(σ ⟨r.val, by omega⟩).val, (hlt_pres ⟨r.val, by omega⟩ r.isLt).1⟩
        invFun := fun r =>
          ⟨(σ.symm ⟨r.val, by omega⟩).val, by
            by_contra hge
            have := hfix_tail (σ.symm ⟨r.val, by omega⟩) hge
            rw [Equiv.apply_symm_apply] at this
            exact hge (by rw [← this]; exact r.isLt)⟩
        left_inv := fun r => Fin.ext (by simp)
        right_inv := fun r => Fin.ext (by simp) }
    have hτ_pres : ∀ r : Fin (2 * m), (τ r).val / 2 = r.val / 2 := fun r =>
      (hlt_pres ⟨r.val, by omega⟩ r.isLt).2.symm
    obtain ⟨I, hI⟩ := perm_eq_blockSwap_of_block_preserving τ hτ_pres
    apply hnot
    refine Finset.mem_image.mpr ⟨I, Finset.mem_univ I, ?_⟩
    rw [← hI]
    ext r
    simp only [liftPermToN, Equiv.coe_fn_mk]
    by_cases hr : r.val < 2 * (n / 2)
    · simp only [hr, ↓reduceDIte]; rfl
    · simp only [hr, ↓reduceDIte, hfix_tail r hr]
  rw [← Finset.sum_subset (Finset.subset_univ blockPerms) (fun σ _ hnot => hzero_out σ hnot)]
  have hinj_lift : Function.Injective (fun I : Finset (Fin m) => liftPermToN n (blockSwap I)) := by
    intro I₁ I₂ hEq
    refine blockSwap_injective m ?_
    ext r
    have h := congrArg (fun τ : Equiv.Perm (Fin n) => (τ ⟨r.val, by omega⟩).val) hEq
    have hr : r.val < 2 * (n / 2) := r.isLt
    simp only [liftPermToN, Equiv.coe_fn_mk, hr, ↓reduceDIte] at h
    exact h
  rw [Finset.sum_image (fun _ _ _ _ h => hinj_lift h)]
  unfold pairedProdPoly
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hblock I, Finset.prod_const, ← map_pow]
  rw [mul_comm (MvPolynomial.C (c ^ (Finset.univ \ I).card))]
  congr 1
  have hprod_split : (∏ r : Fin n, B r ((liftPermToN n (blockSwap I)) r)) =
      ∏ r : Fin (2 * m), B ⟨r.val, by omega⟩ ⟨(blockSwap I r).val, by omega⟩ := by
    have hsplit : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter fun r : Fin n => r.val < 2 * m) ∪
          (Finset.univ.filter fun r : Fin n => ¬ r.val < 2 * m) := by
      ext r; simp; omega
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have htail1 : (∏ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.val < 2 * m),
        B r ((liftPermToN n (blockSwap I)) r)) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hge : ¬ r.val < 2 * m := (Finset.mem_filter.mp hr).2
      have hfix : liftPermToN n (blockSwap I) r = r := by
        dsimp only [liftPermToN, Equiv.coe_fn_mk]; exact dite_eq_right hge
      rw [hfix, hB_eq]
      have hnotlt : ¬ (r.val < 2 * m ∧ r.val < 2 * m) := fun h => hge h.1
      rw [dite_eq_right hnotlt]; simp
    rw [htail1, mul_one]
    refine (Finset.prod_bij (fun (r : Fin (2 * m)) _ => (⟨r.val, by omega⟩ : Fin n))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → Nat) h))
      (fun r hr => ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ => ?_)).symm
    have hlift : liftPermToN n (blockSwap I) ⟨r.val, by omega⟩ =
        ⟨(blockSwap I r).val, by omega⟩ := by
      dsimp only [liftPermToN, Equiv.coe_fn_mk]; exact dite_eq_left r.isLt
    rw [hlift]
  rw [hprod_split]
  let pairEquiv : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun r => (⟨r.val / 2, by omega⟩, ⟨r.val % 2, by omega⟩)
      left_inv := fun ⟨k, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun r => Fin.ext (by dsimp; omega) }
  rw [← Equiv.prod_comp pairEquiv, Fintype.prod_prod_type]
  have hpair_prod : ∀ k : Fin m,
      (∏ b : Fin 2,
        B ⟨(pairEquiv (k, b)).val, by omega⟩
          ⟨(blockSwap I (pairEquiv (k, b))).val, by omega⟩) =
      if k ∈ I then MvPolynomial.X (y k) * MvPolynomial.X (z k) else 1 := by
    intro k
    rw [Fin.prod_univ_two]
    dsimp only [pairEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Nat.add_zero]
    have hdiv0 : (⟨2 * k.val / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    have hdiv1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hodd : ¬ (2 * k.val + 1) % 2 = 0 := by omega
    by_cases hk : k ∈ I
    · simp only [hk, ↓reduceIte, blockSwap, Equiv.coe_fn_mk, hdiv0, hdiv1]
      rw [hB_eq, hB_eq]
      have h0 : 2 * k.val < 2 * m := by omega
      have h1 : 2 * k.val + 1 < 2 * m := by omega
      simp only [h0, h1, and_self, ↓reduceDIte, ↓reduceIte]
      rfl
    · simp only [hk, ↓reduceIte, blockSwap, Equiv.coe_fn_mk, hdiv0, hdiv1, hev, hodd, ↓reduceDIte]
      rw [hB_eq, hB_eq]
      have h0 : 2 * k.val < 2 * m := by omega
      have h1 : 2 * k.val + 1 < 2 * m := by omega
      have h1m : 2 * k.val + 1 - 1 < 2 * m := by omega
      have hne01 : (⟨2 * k.val, by omega⟩ : Fin n) ≠ ⟨2 * k.val + 1, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne10 : (⟨2 * k.val + 1, by omega⟩ : Fin n) ≠ ⟨2 * k.val + 1 - 1, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hd01 : (2 * k.val) / 2 = (2 * k.val + 1) / 2 := by omega
      have hd10 : (2 * k.val + 1) / 2 = (2 * k.val + 1 - 1) / 2 := by omega
      simp only [h0, h1, h1m, and_self, ↓reduceDIte, hne01, hne10, ↓reduceIte, hd01, hd10, mul_one]
  simp_rw [hpair_prod]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext k; simp

/-- Under `blockDiagSubst n π F`, `permPoly F n` restricts identically to `pairedProdPoly y z 1`. -/
theorem eval₂_blockDiagSubst_permPoly (n : Nat) (π : Equiv.Perm (Fin (2 * (n / 2))))
    (F : Type) [CommSemiring F] :
    MvPolynomial.eval₂ MvPolynomial.C (blockDiagSubst n π F) (permPoly F n) =
      pairedProdPoly
        (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩)
        (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) (1 : F) := by
  change MvPolynomial.eval₂Hom MvPolynomial.C (blockDiagSubst n π F) (permPoly F n) = _
  unfold permPoly
  rw [map_sum]
  have heq : (∑ σ : Equiv.Perm (Fin n),
      MvPolynomial.eval₂Hom MvPolynomial.C (blockDiagSubst n π F)
        (∏ r : Fin n, MvPolynomial.X (flatMatIdx r (σ r)))) =
      ∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C (1 : F) * ∏ r : Fin n, blockDiagSubst n π F (flatMatIdx r (σ r)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [map_prod, MvPolynomial.eval₂Hom_X']
  rw [heq]
  exact eval_blockDiag_weighted_perm n π F (fun _ => 1) (fun _ _ => rfl) 1 (fun _ => by simp)

/-- Under `blockDiagSubst n π F`, `detPoly F n` restricts identically to `pairedProdPoly y z (-1)`. -/
theorem eval₂_blockDiagSubst_detPoly (n : Nat) (π : Equiv.Perm (Fin (2 * (n / 2))))
    (F : Type) [CommRing F] :
    MvPolynomial.eval₂ MvPolynomial.C (blockDiagSubst n π F) (detPoly F n) =
      pairedProdPoly
        (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩)
        (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) (-1 : F) := by
  change MvPolynomial.eval₂Hom MvPolynomial.C (blockDiagSubst n π F) (detPoly F n) = _
  rw [detPoly_eq_sum_perm, map_sum]
  have heq : (∑ σ : Equiv.Perm (Fin n),
      MvPolynomial.eval₂Hom MvPolynomial.C (blockDiagSubst n π F)
        ((Equiv.Perm.sign σ : Int) • ∏ r : Fin n, MvPolynomial.X (flatMatIdx r (σ r)))) =
      ∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C (((Equiv.Perm.sign σ : Int) : F)) *
          ∏ r : Fin n, blockDiagSubst n π F (flatMatIdx r (σ r)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, map_prod]
    simp [MvPolynomial.eval₂Hom_X']
  rw [heq]
  refine eval_blockDiag_weighted_perm n π F (fun σ => ((Equiv.Perm.sign σ : Int) : F))
    (fun σ τ => by
      have hs : Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
        rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign τ) (Equiv.Perm.sign σ),
          mul_assoc, mul_inv_cancel, mul_one]
      rw [hs])
    (-1 : F) (fun I => ?_)
  rw [liftPermToN_sign, blockSwap_sign]
  simp

private theorem map_eval_project_permPoly {F : Type} [CommSemiring F] {n : Nat}
    (π : Equiv.Perm (Fin (2 * (n / 2)))) (Φ : MultilinearFormula F (n * n))
    (hΦ : Φ.toMvPoly = permPoly F n) :
    MvPolynomial.map (MvPolynomial.eval (blockDiagAssign n π F))
      (Φ.project (diagEmb n) (diagInv n) (diagInv_diagEmb n) (diagEmb_of_diagInv_some n)).toMvPoly =
      pairedProdPoly
        (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩)
        (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) (1 : F) := by
  change MvPolynomial.map (MvPolynomial.eval (blockDiagAssign n π F))
    (Φ.raw.project (diagInv n)).toMvPoly = _
  rw [RawMLFormula.map_eval_project_toMvPoly]
  have hΦ' : Φ.raw.toMvPoly = permPoly F n := hΦ
  rw [hΦ']
  convert eval₂_blockDiagSubst_permPoly n π F using 2
  funext v
  unfold blockDiagSubst
  cases diagInv n v <;> rfl

private theorem map_eval_project_detPoly {F : Type} [CommRing F] {n : Nat}
    (π : Equiv.Perm (Fin (2 * (n / 2)))) (Φ : MultilinearFormula F (n * n))
    (hΦ : Φ.toMvPoly = detPoly F n) :
    MvPolynomial.map (MvPolynomial.eval (blockDiagAssign n π F))
      (Φ.project (diagEmb n) (diagInv n) (diagInv_diagEmb n) (diagEmb_of_diagInv_some n)).toMvPoly =
      pairedProdPoly
        (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩)
        (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) (-1 : F) := by
  change MvPolynomial.map (MvPolynomial.eval (blockDiagAssign n π F))
    (Φ.raw.project (diagInv n)).toMvPoly = _
  rw [RawMLFormula.map_eval_project_toMvPoly]
  have hΦ' : Φ.raw.toMvPoly = detPoly F n := hΦ
  rw [hΦ']
  convert eval₂_blockDiagSubst_detPoly n π F using 2
  funext v
  unfold blockDiagSubst
  cases diagInv n v <;> rfl

/-! ## Section 4: Main `n^{Ω(log n)}` and Super-Polynomial Lower Bounds for `Perm` and `Det` -/

/-- **Explicit Raz Lower Bound for `Perm_n` (`raz_perm_multilinear_formula_lb_explicit`):**
Over every field `F` and every `n` with `4 ≤ qParam (n / 2)`, every syntactic multilinear formula
`Φ : MultilinearFormula F (n * n)` computing `permPoly F n` satisfies
`(qParam (n / 2)) ^ (rParam (n / 2)) ≤ Φ.size * 4 ^ (rParam (n / 2)) * (2 * (n / 2) + 1)`. -/
theorem raz_perm_multilinear_formula_lb_explicit {F : Type} [Field F] {n : Nat}
    (hq : 4 ≤ qParam (n / 2)) (Φ : MultilinearFormula F (n * n))
    (hΦ : Φ.toMvPoly = permPoly F n) :
    (qParam (n / 2)) ^ (rParam (n / 2)) ≤
      Φ.size * 4 ^ (rParam (n / 2)) * (2 * (n / 2) + 1) := by
  by_contra hlt
  have hsmall : Φ.size * 4 ^ (rParam (n / 2)) * (2 * (n / 2) + 1) <
      (qParam (n / 2)) ^ (rParam (n / 2)) := Nat.lt_of_not_ge hlt
  let Φproj := Φ.project (diagEmb n) (diagInv n) (diagInv_diagEmb n) (diagEmb_of_diagInv_some n)
  have hsz : Φproj.size = Φ.size := MultilinearFormula.project_size _ _ _ _ Φ
  obtain ⟨Y, Z, hdisj, hcov, hY, hZ, hrank_lt⟩ :=
    exists_unbalanced_balanced_partition hq Φproj (hsz.symm ▸ hsmall)
  obtain ⟨π, hπY, hπZ⟩ := exists_perm_of_balanced_partition hdisj hcov hY hZ
  have hlow := hrank_lt F (MvPolynomial.eval (blockDiagAssign n π F))
  have hmap_eq := map_eval_project_permPoly π Φ hΦ
  have hy_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hz_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hfull := pairedProd_partMatrix_rank_eq hdisj hy_inj hz_inj hπY hπZ (one_ne_zero (α := F))
  rw [hmap_eq, hfull] at hlow
  exact Nat.lt_irrefl _ hlow

/-- **Explicit Raz Lower Bound for `Det_n` (`raz_det_multilinear_formula_lb_explicit`):**
Over every field `F` and every `n` with `4 ≤ qParam (n / 2)`, every syntactic multilinear formula
`Φ : MultilinearFormula F (n * n)` computing `detPoly F n` satisfies
`(qParam (n / 2)) ^ (rParam (n / 2)) ≤ Φ.size * 4 ^ (rParam (n / 2)) * (2 * (n / 2) + 1)`. -/
theorem raz_det_multilinear_formula_lb_explicit {F : Type} [Field F] {n : Nat}
    (hq : 4 ≤ qParam (n / 2)) (Φ : MultilinearFormula F (n * n))
    (hΦ : Φ.toMvPoly = detPoly F n) :
    (qParam (n / 2)) ^ (rParam (n / 2)) ≤
      Φ.size * 4 ^ (rParam (n / 2)) * (2 * (n / 2) + 1) := by
  by_contra hlt
  have hsmall : Φ.size * 4 ^ (rParam (n / 2)) * (2 * (n / 2) + 1) <
      (qParam (n / 2)) ^ (rParam (n / 2)) := Nat.lt_of_not_ge hlt
  let Φproj := Φ.project (diagEmb n) (diagInv n) (diagInv_diagEmb n) (diagEmb_of_diagInv_some n)
  have hsz : Φproj.size = Φ.size := MultilinearFormula.project_size _ _ _ _ Φ
  obtain ⟨Y, Z, hdisj, hcov, hY, hZ, hrank_lt⟩ :=
    exists_unbalanced_balanced_partition hq Φproj (hsz.symm ▸ hsmall)
  obtain ⟨π, hπY, hπZ⟩ := exists_perm_of_balanced_partition hdisj hcov hY hZ
  have hlow := hrank_lt F (MvPolynomial.eval (blockDiagAssign n π F))
  have hmap_eq := map_eval_project_detPoly π Φ hΦ
  have hy_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hz_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hfull := pairedProd_partMatrix_rank_eq hdisj hy_inj hz_inj hπY hπZ
    (neg_ne_zero.mpr (one_ne_zero (α := F)))
  rw [hmap_eq, hfull] at hlow
  exact Nat.lt_irrefl _ hlow

/-- Explicit threshold `(2 ^ 256) ^ 8 = 2 ^ 2048` used for the clean `n ^ (Nat.log 2 n / 256)`
lower bound. -/
def razThreshold : Nat := (2 ^ 256) ^ 8

private theorem log_two_pow_pow (a b : Nat) : Nat.log 2 ((2 ^ a) ^ b) = a * b := by
  rw [← Nat.pow_mul, Nat.log_pow (by decide : 1 < 2)]

private theorem two_pow_pow_le_two_pow (a b L : Nat) (h : a * b ≤ L) :
    (2 ^ a) ^ b ≤ 2 ^ L := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem two_pow_le_two_pow_pow (k a b : Nat) (hb : 1 ≤ b) (h : k ≤ a) :
    2 ^ k ≤ (2 ^ a) ^ b := by
  have h1 : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have h2 : 2 ^ a ≤ (2 ^ a) ^ b := Nat.le_self_pow (by omega : b ≠ 0) (2 ^ a)
  exact h1.trans h2

/-- Pure-integer growth bridge from the explicit `q ^ r` bound to `n ^ (Nat.log 2 n / 256)`. -/
theorem n_pow_log_n_of_explicit_raz_lb {n S : Nat} (hn : razThreshold ≤ n)
    (hbound : (qParam (n / 2)) ^ (rParam (n / 2)) ≤
      S * 4 ^ (rParam (n / 2)) * (2 * (n / 2) + 1)) :
    n ^ (Nat.log 2 n / 256) ≤ S := by
  let m := n / 2
  let q := qParam m
  let r := rParam m
  have hm_ge : (2 ^ 255) ^ 8 ≤ m := by
    have h2le : 2 * (2 ^ 255) ^ 8 ≤ razThreshold := by
      have h256 : 2 * 2 ^ 255 = 2 ^ 256 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      have h1 : 2 ≤ 2 ^ 8 := by decide
      calc 2 * (2 ^ 255) ^ 8 ≤ 2 ^ 8 * (2 ^ 255) ^ 8 := Nat.mul_le_mul_right _ h1
        _ = (2 * 2 ^ 255) ^ 8 := (Nat.mul_pow 2 (2 ^ 255) 8).symm
        _ = (2 ^ 256) ^ 8 := by rw [h256]
        _ = razThreshold := rfl
    have hdiv := Nat.div_le_div_right (c := 2) (h2le.trans hn)
    rw [Nat.mul_div_right _ (by decide : 0 < 2)] at hdiv
    exact hdiv
  have hq_ge : 2 ^ 255 ≤ q := by
    by_contra hlt
    have h1 : q + 1 ≤ 2 ^ 255 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
    have h2 : m < (q + 1) ^ 8 := lt_qParam_succ_pow_eight m
    have h3 : (q + 1) ^ 8 ≤ (2 ^ 255) ^ 8 := Nat.pow_le_pow_left h1 8
    exact Nat.not_le_of_lt (h2.trans_le h3) hm_ge
  have hq16 : 16 ≤ q :=
    ((by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 4 ≤ 255))).trans
      hq_ge
  have hn_lt_q9 : n < q ^ 9 := by
    have h1 : 2 * (q + 1) ^ 8 < 24 * q ^ 8 := two_mul_succ_pow_eight_lt_24_pow_eight q (by omega)
    have hm_lt : m < (q + 1) ^ 8 := lt_qParam_succ_pow_eight m
    have hn_le : n ≤ 2 * m + 1 := by dsimp only [m]; omega
    have h25 : 24 * q ^ 8 + 1 ≤ q ^ 9 := by
      have hq25 : 25 ≤ q :=
        ((by decide : 25 ≤ 2 ^ 5).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 255))).trans hq_ge
      have hq8pos : 1 ≤ q ^ 8 := Nat.one_le_pow 8 q (by omega)
      calc 24 * q ^ 8 + 1 ≤ 24 * q ^ 8 + q ^ 8 := Nat.add_le_add_left hq8pos _
        _ = 25 * q ^ 8 := by ring
        _ ≤ q * q ^ 8 := Nat.mul_le_mul_right _ hq25
        _ = q ^ 9 := by ring
    have h2m : 2 * m + 1 < 24 * q ^ 8 + 1 := by
      have := Nat.mul_lt_mul_of_pos_left hm_lt (by decide : 0 < 2)
      omega
    exact (hn_le.trans_lt h2m).trans_le h25
  have hlogq_ge : 255 ≤ Nat.log 2 q := by
    have := Nat.log_mono_right (b := 2) hq_ge
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have hlogn_ge : 2048 ≤ Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) hn
    unfold razThreshold at this
    rw [log_two_pow_pow 256 8] at this
    exact this
  have hlogn_le : Nat.log 2 n ≤ 10 * Nat.log 2 q := by
    have hq_lt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    have hn_lt : n < 2 ^ (9 * (Nat.log 2 q + 1)) := by
      calc n < q ^ 9 := hn_lt_q9
        _ < (2 ^ (Nat.log 2 q + 1)) ^ 9 := Nat.pow_lt_pow_left hq_lt (by decide : 9 ≠ 0)
        _ = 2 ^ (9 * (Nat.log 2 q + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hle := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hn_lt
    omega
  have hr_ge : Nat.log 2 q - 1 ≤ r := by
    have hq4 := qParam_pow_four_lt_twelve_mul_three_pow m (by omega)
    have h2q : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hpow_lt : 2 ^ (4 * Nat.log 2 q) < 2 ^ (4 * r + 6) := by
      calc 2 ^ (4 * Nat.log 2 q)
          = (2 ^ Nat.log 2 q) ^ 4 := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ q ^ 4 := Nat.pow_le_pow_left h2q 4
        _ < 12 * 3 ^ (2 * r + 1) := hq4
        _ < 16 * 4 ^ (2 * r + 1) := by
            have h34 : 3 ^ (2 * r + 1) ≤ 4 ^ (2 * r + 1) := Nat.pow_le_pow_left (by decide) _
            have h4pos : 0 < 4 ^ (2 * r + 1) := Nat.pow_pos (by decide)
            calc 12 * 3 ^ (2 * r + 1) ≤ 12 * 4 ^ (2 * r + 1) := Nat.mul_le_mul_left 12 h34
              _ < 16 * 4 ^ (2 * r + 1) := Nat.mul_lt_mul_of_pos_right (by decide) h4pos
        _ = 2 ^ 4 * (2 ^ 2) ^ (2 * r + 1) := by norm_num
        _ = 2 ^ (4 * r + 6) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  have h4r : 4 ^ r * q ^ (r / 2) ≤ 4 * q ^ r := by
    have h16q : 16 * q ≤ q ^ 2 := by
      calc 16 * q ≤ q * q := Nat.mul_le_mul_right q hq16
        _ = q ^ 2 := by ring
    have hpow : (16 * q) ^ (r / 2) ≤ (q ^ 2) ^ (r / 2) := Nat.pow_le_pow_left h16q (r / 2)
    have h16 : 16 ^ (r / 2) = 4 ^ (2 * (r / 2)) := by
      rw [show (16 : Nat) = 4 ^ 2 by norm_num, ← Nat.pow_mul]
    rw [Nat.mul_pow, h16, ← Nat.pow_mul] at hpow
    have hr1 : r ≤ 2 * (r / 2) + 1 := by omega
    have hr2 : 2 * (r / 2) ≤ r := by omega
    calc 4 ^ r * q ^ (r / 2)
        ≤ 4 ^ (2 * (r / 2) + 1) * q ^ (r / 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr1)
      _ = 4 * (4 ^ (2 * (r / 2)) * q ^ (r / 2)) := by rw [Nat.pow_succ]; ring
      _ ≤ 4 * q ^ (2 * (r / 2)) := Nat.mul_le_mul_left 4 hpow
      _ ≤ 4 * q ^ r := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hr2)
  have hqr2 : q ^ (r / 2) ≤ 4 * (2 * m + 1) * S := by
    have h4pos : 0 < 4 ^ r := Nat.pow_pos (by decide)
    have hmul : 4 ^ r * q ^ (r / 2) ≤ 4 ^ r * (4 * (2 * m + 1) * S) := by
      calc 4 ^ r * q ^ (r / 2)
          ≤ 4 * q ^ r := h4r
        _ ≤ 4 * (S * 4 ^ r * (2 * m + 1)) := Nat.mul_le_mul_left 4 hbound
        _ = 4 ^ r * (4 * (2 * m + 1) * S) := by ring
    exact Nat.le_of_mul_le_mul_left hmul h4pos
  have hn10 : 10 ≤ n :=
    ((by decide : 10 ≤ 2 ^ 4).trans (two_pow_le_two_pow_pow 4 256 8 (by decide) (by decide))).trans
      hn
  have h4n : 4 * (2 * m + 1) ≤ n ^ 2 := by
    have hmle : 2 * m + 1 ≤ n + 1 := by dsimp only [m]; omega
    calc 4 * (2 * m + 1) ≤ 4 * (n + 1) := Nat.mul_le_mul_left 4 hmle
      _ ≤ 8 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      _ = n ^ 2 := by ring
  have hn_pow : n ^ (r / 18) ≤ q ^ (r / 2) := by
    calc n ^ (r / 18)
        ≤ (q ^ 9) ^ (r / 18) := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt_q9) _
      _ = q ^ (9 * (r / 18)) := (Nat.pow_mul q 9 _).symm
      _ ≤ q ^ (r / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp_ge : Nat.log 2 n / 256 + 2 ≤ r / 18 := by omega
  have hfinal : n ^ 2 * n ^ (Nat.log 2 n / 256) ≤ n ^ 2 * S := by
    calc n ^ 2 * n ^ (Nat.log 2 n / 256)
        = n ^ (Nat.log 2 n / 256 + 2) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ n ^ (r / 18) := Nat.pow_le_pow_right (by omega) hexp_ge
      _ ≤ q ^ (r / 2) := hn_pow
      _ ≤ 4 * (2 * m + 1) * S := hqr2
      _ ≤ n ^ 2 * S := Nat.mul_le_mul_right S h4n
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by omega : 0 < n))

/-- Pure-integer super-polynomiality bridge from `n ^ (Nat.log 2 n / 256) ≤ S`: beats every
polynomial `c * (n + 2) ^ k` for all sufficiently large `n`. -/
theorem superpoly_of_n_pow_log_n (c k : Nat) :
    ∃ n₀ : Nat, razThreshold ≤ n₀ ∧
      ∀ n : Nat, n₀ ≤ n → c * (n + 2) ^ k < n ^ (Nat.log 2 n / 256) := by
  let L : Nat := max 2048 (256 * (2 * k + 3) + 256 * (Nat.log 2 (c + 1) + 1))
  have hthr_le : razThreshold ≤ 2 ^ L :=
    two_pow_pow_le_two_pow 256 8 L (by dsimp only [L]; omega)
  refine ⟨2 ^ L, hthr_le, fun n hn => ?_⟩
  have hlog : L ≤ Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have hn2 : 2 ≤ n :=
    ((by decide : 2 ≤ 2 ^ 1).trans
      (two_pow_le_two_pow_pow 1 256 8 (by decide) (by decide))).trans (hthr_le.trans hn)
  have hadd : n + 2 ≤ n ^ 2 := by
    calc n + 2 ≤ n + n := by omega
      _ = 2 * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hn2
      _ = n ^ 2 := by ring
  have hc_lt : c < n := by
    have hc1 : c < 2 ^ (Nat.log 2 (c + 1) + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c + 1)
      omega
    have hL_ge : Nat.log 2 (c + 1) + 1 ≤ L := by dsimp only [L]; omega
    exact hc1.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) hL_ge).trans hn)
  have hexp : 2 * k + 2 ≤ Nat.log 2 n / 256 := by dsimp only [L] at hlog; omega
  calc c * (n + 2) ^ k
      < n * (n + 2) ^ k := Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by omega))
    _ ≤ n * (n ^ 2) ^ k := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hadd k)
    _ = n ^ (2 * k + 1) := by rw [← Nat.pow_mul, Nat.mul_comm n, ← Nat.pow_succ]
    _ ≤ n ^ (Nat.log 2 n / 256) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem four_le_qParam_half_of_ge {n : Nat} (hn : razThreshold ≤ n) :
    4 ≤ qParam (n / 2) := by
  by_contra hlt
  have h1 : qParam (n / 2) + 1 ≤ 4 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  have h2 : n / 2 < (qParam (n / 2) + 1) ^ 8 := lt_qParam_succ_pow_eight (n / 2)
  have h3 : (qParam (n / 2) + 1) ^ 8 ≤ 4 ^ 8 := Nat.pow_le_pow_left h1 8
  have hhalf : n / 2 < 4 ^ 8 := h2.trans_le h3
  have hn_lt : n < 2 * 4 ^ 8 := by omega
  have h4 : 2 * 4 ^ 8 < razThreshold :=
    (by decide : 2 * 4 ^ 8 < 2 ^ 18).trans_le
      (two_pow_le_two_pow_pow 18 256 8 (by decide) (by decide))
  exact Nat.not_le_of_lt (hn_lt.trans h4) hn

/-- **Ran Raz's `n^{Ω(log n)}` Lower Bound for the Permanent (`raz_perm_multilinear_formula_n_pow_log_n`):**
Over every field `F` and every `n ≥ razThreshold`, every syntactic multilinear formula computing
`permPoly F n` has size at least `n ^ (Nat.log 2 n / 256)`. -/
theorem raz_perm_multilinear_formula_n_pow_log_n {F : Type} [Field F] {n : Nat}
    (hn : razThreshold ≤ n) (Φ : MultilinearFormula F (n * n))
    (hΦ : Φ.toMvPoly = permPoly F n) :
    n ^ (Nat.log 2 n / 256) ≤ Φ.size :=
  n_pow_log_n_of_explicit_raz_lb hn
    (raz_perm_multilinear_formula_lb_explicit (four_le_qParam_half_of_ge hn) Φ hΦ)

/-- **Ran Raz's `n^{Ω(log n)}` Lower Bound for the Determinant (`raz_det_multilinear_formula_n_pow_log_n`):**
Over every field `F` and every `n ≥ razThreshold`, every syntactic multilinear formula computing
`detPoly F n` has size at least `n ^ (Nat.log 2 n / 256)`. -/
theorem raz_det_multilinear_formula_n_pow_log_n {F : Type} [Field F] {n : Nat}
    (hn : razThreshold ≤ n) (Φ : MultilinearFormula F (n * n))
    (hΦ : Φ.toMvPoly = detPoly F n) :
    n ^ (Nat.log 2 n / 256) ≤ Φ.size :=
  n_pow_log_n_of_explicit_raz_lb hn
    (raz_det_multilinear_formula_lb_explicit (four_le_qParam_half_of_ge hn) Φ hΦ)

/-- **Ran Raz (STOC 2004 / JACM 2009) Super-Polynomial Lower Bound for the Permanent
(`raz_perm_multilinear_formula_superpoly_lb`):** over every field `F`, no polynomial-size family
of syntactic multilinear formulas computes `permPoly F n`. -/
theorem raz_perm_multilinear_formula_superpoly_lb (F : Type) [Field F] (c k : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∀ Φ : MultilinearFormula F (n * n), Φ.toMvPoly = permPoly F n →
        c * (n + 2) ^ k < Φ.size := by
  obtain ⟨n₀, hn₀, hgt⟩ := superpoly_of_n_pow_log_n c k
  exact ⟨n₀, fun n hn Φ hΦ =>
    (hgt n hn).trans_le (raz_perm_multilinear_formula_n_pow_log_n (hn₀.trans hn) Φ hΦ)⟩

/-- **Ran Raz (STOC 2004 / JACM 2009) Super-Polynomial Lower Bound for the Determinant
(`raz_det_multilinear_formula_superpoly_lb`):** over every field `F`, no polynomial-size family
of syntactic multilinear formulas computes `detPoly F n`. -/
theorem raz_det_multilinear_formula_superpoly_lb (F : Type) [Field F] (c k : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∀ Φ : MultilinearFormula F (n * n), Φ.toMvPoly = detPoly F n →
        c * (n + 2) ^ k < Φ.size := by
  obtain ⟨n₀, hn₀, hgt⟩ := superpoly_of_n_pow_log_n c k
  exact ⟨n₀, fun n hn Φ hΦ =>
    (hgt n hn).trans_le (raz_det_multilinear_formula_n_pow_log_n (hn₀.trans hn) Φ hΦ)⟩

end PNP.RazPermanentDeterminantMultilinearLB
