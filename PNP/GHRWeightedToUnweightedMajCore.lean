/-
Copyright (c) 2026 Josh Liebow-Feeser.
-/

import PNP.GHRWeightBoundMurogaCore
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Goldmann–Håstad–Razborov (1992): Weighted-to-Unweighted Majority Collapse

This module formalizes the core depth-2 collapse theorems of Mikael Goldmann, Johan Håstad, and
Alexander Razborov, *Majority Gates vs. General Weighted Threshold Gates*, *Computational
Complexity* 2(4):277–300, 1992 (`doi:10.1007/bf01200426`):

1. **Chebyshev Prime-Counting Lower Bound (`exists_distinct_primes_gt_bound`):** using the
   central binomial coefficient factorization, for any `B, T` there are at least `T` distinct
   primes in `(B, 2 * (T + B + 8)^2]`.
2. **Signed-Binary Carry-Window Decomposition (`exists_unique_carry_window`):** combining
   Muroga's `2^{O(n log n)}` integer weight bound with a signed binary expansion of the scaled
   linear form `(n + 1)(2 (∑ w_i x_i - θ) + 1)`, every input `x` has a unique bit position `k*`
   where the suffix tail crosses the `±(n + 1)` threshold.
3. **Small-Weight Modular LTF Packing (`ltf_pointwise_small_weight_approx`):** reducing each
   suffix tail modulo `T` distinct primes `p_t > 2n + 1` and packing each `(k, c, r)` congruence
   interval into the difference of two polynomial-weight `LTFGate n` gates produces an explicit
   linear combination `Σ(x)` of polynomial-weight threshold gates satisfying
   `T * [g(x)] ≤ Σ(x) ≤ T * [g(x)] + E_max` pointwise for every `x ∈ {0, 1}^n`.
4. **GHR Theorems 3 & 4 (`lt1_subset_hat_lt2`, `hat_lt1_comp_lt1_subset_hat_lt2`):** choosing
   `T = 2 W E_max + 1` yields both `LT_1 ⊆ \widehat{LT}_2` and the key collapse lemma
   `\widehat{LT}_1 ∘ LT_1 ⊆ \widehat{LT}_2` with explicit polynomial gate-count and weight bounds,
   and compiles directly to exact-depth unweighted `MAJ ∘ MAJ` circuits.
5. **Concrete `O(n²)`-Gate Witness for `Comparison_n` (`comparison_in_hat_lt2_quadratic`):**
   while `Comparison_n` requires weights `≥ 2^{n-1}` at depth 1, a finite counting argument over
   random linear hash weights mod a Bertrand prime `12n < p ≤ 24n` yields a depth-2 `MAJ ∘ MAJ`
   circuit with exactly `2 n² + 1` gates and maximum integer weight `≤ 96 n + 2`.
-/

namespace PNP.GHRWeightedToUnweightedMajCore

open PNP.ConstructiveKarpLipton
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.GHRWeightBoundMurogaCore
open scoped BigOperators

/-! ## Section 1: Elementary Chebyshev Prime-Counting Lower Bound -/

/-- Elementary exponential-vs-quadratic bound: `2 * k^2 ≤ 2 ^ k` for all `k ≥ 8`. -/
theorem two_mul_sq_le_two_pow {k : Nat} (hk : 8 ≤ k) : 2 * (k * k) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    nlinarith

/-- Central-binomial lower bound on the prime counting function: for `4 ≤ M`,
`4 ^ M < M * (2 * M) ^ π(2 * M)`. -/
theorem four_pow_lt_mul_prime_pow_card {M : Nat} (hM : 4 ≤ M) :
    4 ^ M < M * (2 * M) ^ ((Finset.range (2 * M + 1)).filter Nat.Prime).card := by
  have hcb : 4 ^ M < M * M.centralBinom := Nat.four_pow_lt_mul_centralBinom M hM
  let P : Finset Nat := (Finset.range (2 * M + 1)).filter Nat.Prime
  have hprod_eq :
      M.centralBinom = ∏ p ∈ P, p ^ M.centralBinom.factorization p := by
    conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom M]
    symm
    refine Finset.prod_filter_of_ne fun p _ hne => ?_
    by_contra hnp
    apply hne
    rw [Nat.factorization_eq_zero_of_not_prime M.centralBinom hnp, pow_zero]
  have hprod_le : M.centralBinom ≤ (2 * M) ^ P.card := by
    rw [hprod_eq]
    calc (∏ p ∈ P, p ^ M.centralBinom.factorization p)
        ≤ ∏ _p ∈ P, (2 * M) := by
          refine Finset.prod_le_prod fun p _ => ?_
          simpa [Nat.centralBinom] using
            (Nat.pow_factorization_choose_le (n := 2 * M) (k := M) (p := p) (by omega))
      _ = (2 * M) ^ P.card := Finset.prod_const _
  exact lt_of_lt_of_le hcb (Nat.mul_le_mul_left M hprod_le)

/-- **Chebyshev Prime-Counting Lower Bound (`exists_distinct_primes_gt_bound`):**
for any lower bound `B` and count `T`, there exists an injective family of `T` distinct primes
strictly larger than `B` and bounded above by `2 * (T + B + 8) ^ 2`. -/
theorem exists_distinct_primes_gt_bound (B T : Nat) :
    ∃ ps : Fin T → Nat,
      Function.Injective ps ∧
      ∀ t : Fin T, (ps t).Prime ∧ B < ps t ∧ ps t ≤ 2 * (T + B + 8) ^ 2 := by
  let K : Nat := T + B + 8
  let M : Nat := K * K
  have hK8 : 8 ≤ K := by omega
  have hM4 : 4 ≤ M := by dsimp only [M]; nlinarith
  let P : Finset Nat := (Finset.range (2 * M + 1)).filter Nat.Prime
  have hcardP : T + B + 1 ≤ P.card := by
    by_contra hlt
    have hle : P.card + 1 ≤ K := by omega
    have h1 := four_pow_lt_mul_prime_pow_card hM4
    have h2K : 2 * M ≤ 2 ^ K := two_mul_sq_le_two_pow hK8
    have hM_le_2M : M ≤ 2 * M := by omega
    have hupper : M * (2 * M) ^ P.card ≤ 4 ^ M := by
      calc M * (2 * M) ^ P.card
          ≤ (2 * M) * (2 * M) ^ P.card := Nat.mul_le_mul_right _ hM_le_2M
        _ = (2 * M) ^ (P.card + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (2 * M) ^ K := Nat.pow_le_pow_right (by omega) hle
        _ ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left h2K K
        _ = 2 ^ M := (Nat.pow_mul 2 K K).symm
        _ ≤ 4 ^ M := Nat.pow_le_pow_left (by decide) M
    exact not_lt_of_ge hupper h1
  let Pgt : Finset Nat := P.filter fun p => B < p
  let Ple : Finset Nat := P.filter fun p => ¬ (B < p)
  have hsplit : P.card = Pgt.card + Ple.card := by
    have hdisj : Disjoint Pgt Ple := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Pgt ∪ Ple = P := by
      ext p
      simp only [Pgt, Ple, Finset.mem_union, Finset.mem_filter]
      by_cases h : B < p <;> simp [h]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hPle_sub : Ple ⊆ Finset.Icc 1 B := by
    intro p hp
    simp only [Ple, P, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1.2.one_lt.le, by omega⟩
  have hPle_card : Ple.card ≤ B := by
    calc Ple.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card hPle_sub
      _ = B := by rw [Nat.card_Icc]; omega
  have hPgt_card : T ≤ Pgt.card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hPgt_card
  let e : Fin T ≃ S := (S.equivFinOfCardEq hS_card).symm
  refine ⟨fun t => (e t).val, ?_, fun t => ?_⟩
  · intro t1 t2 h
    exact e.injective (Subtype.ext h)
  · have hmem : (e t).val ∈ Pgt := hS_sub (e t).property
    simp only [Pgt, P, Finset.mem_filter, Finset.mem_range] at hmem
    refine ⟨hmem.1.2, hmem.2, ?_⟩
    have hsq : M = (T + B + 8) ^ 2 := by dsimp only [M, K]; ring
    dsimp only
    omega

/-- At most `B` distinct primes can divide a positive natural number strictly below `2 ^ B`. -/
theorem card_primes_dvd_le_of_lt_two_pow {T B N : Nat} (ps : Fin T → Nat)
    (hinj : Function.Injective ps) (hprime : ∀ t, (ps t).Prime)
    (hNpos : 0 < N) (hNlt : N < 2 ^ B) :
    (Finset.univ.filter fun t : Fin T => ps t ∣ N).card ≤ B := by
  let S : Finset (Fin T) := Finset.univ.filter fun t : Fin T => ps t ∣ N
  change S.card ≤ B
  have hdvd : (∏ t ∈ S, ps t) ∣ N := by
    have hgen : ∀ (U : Finset (Fin T)), (∀ t ∈ U, ps t ∣ N) → (∏ t ∈ U, ps t) ∣ N := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hU
        rw [Finset.prod_insert ha]
        have hcop : Nat.Coprime (ps a) (∏ t ∈ s, ps t) :=
          Nat.Coprime.prod_right fun t ht =>
            (Nat.coprime_primes (hprime a) (hprime t)).mpr fun h => ha (hinj h ▸ ht)
        exact hcop.mul_dvd_of_dvd_of_dvd (hU a (Finset.mem_insert_self a s))
          (ih fun t ht => hU t (Finset.mem_insert_of_mem ht))
    exact hgen S fun t ht => (Finset.mem_filter.mp ht).2
  have hle : ∏ t ∈ S, ps t ≤ N := Nat.le_of_dvd hNpos hdvd
  have h2pow : 2 ^ S.card ≤ ∏ t ∈ S, ps t := by
    calc 2 ^ S.card = ∏ _t ∈ S, (2 : Nat) := (Finset.prod_const _).symm
      _ ≤ ∏ t ∈ S, ps t := Finset.prod_le_prod fun t _ => (hprime t).two_le
  have hlt : 2 ^ S.card < 2 ^ B := lt_of_le_of_lt (le_trans h2pow hle) hNlt
  by_contra hgt
  have hge : 2 ^ B ≤ 2 ^ S.card := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ## Section 2: Signed-Binary Decomposition and Monotone Carry-Window Formula -/

/-- The `k`-th signed binary digit of an integer `z` (`∈ {-1, 0, 1}`): matches the sign of `z`
and the `k`-th binary bit of `z.natAbs`. -/
def signedBit (z : Int) (k : Nat) : Int :=
  if 0 ≤ z then
    if z.natAbs.testBit k then 1 else 0
  else
    if z.natAbs.testBit k then -1 else 0

/-- Every signed binary digit lies in `[-1, 1]`. -/
theorem signedBit_bounds (z : Int) (k : Nat) :
    -(1 : Int) ≤ signedBit z k ∧ signedBit z k ≤ 1 := by
  unfold signedBit
  split_ifs <;> omega

/-- Every signed binary digit has `natAbs ≤ 1`. -/
theorem signedBit_natAbs_le_one (z : Int) (k : Nat) : (signedBit z k).natAbs ≤ 1 := by
  unfold signedBit
  split_ifs <;> decide

/-- Binary reconstruction of a natural number `u < 2 ^ m` from its `m` low bits. -/
theorem sum_testBit_two_pow : ∀ (m u : Nat), u < 2 ^ m →
    (∑ k ∈ Finset.range m, (if u.testBit k then 1 else 0) * 2 ^ k) = u
  | 0, u, hu => by
      simp only [pow_zero] at hu
      have : u = 0 := by omega
      simp [this]
  | m + 1, u, hu => by
      rw [Finset.sum_range_succ']
      have hhalf : u / 2 < 2 ^ m := by
        rw [Nat.pow_succ] at hu
        omega
      have ih := sum_testBit_two_pow m (u / 2) hhalf
      have hshift :
          (∑ k ∈ Finset.range m, (if u.testBit (k + 1) then 1 else 0) * 2 ^ (k + 1)) =
          2 * ∑ k ∈ Finset.range m, (if (u / 2).testBit k then 1 else 0) * 2 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.testBit_succ, Nat.pow_succ]
        ring
      rw [hshift, ih]
      have hbit0 : (if u.testBit 0 then 1 else 0) = u % 2 := by
        rw [Nat.testBit_zero]
        by_cases hmod : u % 2 = 1
        · simp [hmod]
        · have h0 : u % 2 = 0 := by omega
          simp [h0]
      rw [pow_zero, mul_one, hbit0]
      omega

/-- Exact signed-binary reconstruction of any integer `z` with `z.natAbs < 2 ^ m`. -/
theorem sum_signedBit_two_pow (z : Int) (m : Nat) (hz : z.natAbs < 2 ^ m) :
    (∑ k ∈ Finset.range m, signedBit z k * (2 : Int) ^ k) = z := by
  have hnat := sum_testBit_two_pow m z.natAbs hz
  by_cases hnn : 0 ≤ z
  · have hcast :
        (∑ k ∈ Finset.range m, signedBit z k * (2 : Int) ^ k) =
        ((∑ k ∈ Finset.range m, (if z.natAbs.testBit k then 1 else 0) * 2 ^ k : Nat) : Int) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold signedBit
      simp only [hnn, ↓reduceIte]
    rw [hcast, hnat, Int.natAbs_of_nonneg hnn]
  · have hneg : z < 0 := not_le.mp hnn
    have hcast :
        (∑ k ∈ Finset.range m, signedBit z k * (2 : Int) ^ k) =
        -((∑ k ∈ Finset.range m, (if z.natAbs.testBit k then 1 else 0) * 2 ^ k : Nat) : Int) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold signedBit
      simp only [hnn, ↓reduceIte]
      cases z.natAbs.testBit k <;> simp
    rw [hcast, hnat]
    omega

/-- Bit width `m = L + ⌊log₂(n + 1)⌋ + 4` sufficient to represent all scaled weights and constant
term of an `L`-bit `LTFGate n` in signed binary. -/
def ghrBitWidth (n L : Nat) : Nat :=
  L + Nat.log 2 (n + 1) + 4

/-- Scaled input weight `(n + 1) * 2 * w_i` for the carry-window decomposition of `g`. -/
def scaledWeight {n : Nat} (g : LTFGate n) (i : Fin n) : Int :=
  ((n + 1 : Nat) : Int) * (2 * g.weights i)

/-- Scaled constant term `(n + 1) * (1 - 2 * θ)` for the carry-window decomposition of `g`. -/
def scaledConst {n : Nat} (g : LTFGate n) : Int :=
  ((n + 1 : Nat) : Int) * (1 - 2 * g.threshold)

/-- Scaled affine form `S'(x) = (n + 1) * (2 * (∑ w_i x_i - θ) + 1)`. -/
def scaledSum {n : Nat} (g : LTFGate n) (x : BoolVec n) : Int :=
  scaledConst g + ∑ i : Fin n, scaledWeight g i * bitInt (x i)

/-- Exact algebraic identity `scaledSum g x = (n + 1) * (2 * (g.weightedSum x - g.threshold) + 1)`. -/
theorem scaledSum_eq {n : Nat} (g : LTFGate n) (x : BoolVec n) :
    scaledSum g x = ((n + 1 : Nat) : Int) * (2 * (g.weightedSum x - g.threshold) + 1) := by
  unfold scaledSum scaledConst scaledWeight
  rw [ltfGate_weightedSum_eq_sum]
  have hsum :
      (∑ i : Fin n, ((n + 1 : Nat) : Int) * (2 * g.weights i) * bitInt (x i)) =
      ((n + 1 : Nat) : Int) * (2 * ∑ i : Fin n, g.weights i * bitInt (x i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- `scaledSum g x` always has magnitude at least `n + 1`, with sign matching `g.eval x`. -/
theorem scaledSum_sign_margin {n : Nat} (g : LTFGate n) (x : BoolVec n) :
    (g.eval x = true → ((n + 1 : Nat) : Int) ≤ scaledSum g x) ∧
    (g.eval x = false → scaledSum g x ≤ -((n + 1 : Nat) : Int)) := by
  rw [scaledSum_eq]
  have hn1 : (0 : Int) < ((n + 1 : Nat) : Int) := by positivity
  constructor
  · intro hT
    have hge : g.threshold ≤ g.weightedSum x := of_decide_eq_true hT
    have h1 : (1 : Int) ≤ 2 * (g.weightedSum x - g.threshold) + 1 := by omega
    nlinarith
  · intro hF
    have hlt : g.weightedSum x < g.threshold := lt_of_not_ge (of_decide_eq_false hF)
    have h1 : 2 * (g.weightedSum x - g.threshold) + 1 ≤ -1 := by omega
    nlinarith

/-- Magnitude bound on scaled weights and constant term when `ltfMaxWeight g ≤ 2 ^ L`. -/
theorem scaledCoeff_natAbs_lt {n L : Nat} (g : LTFGate n) (hW : ltfMaxWeight g ≤ 2 ^ L) :
    (∀ i : Fin n, (scaledWeight g i).natAbs < 2 ^ ghrBitWidth n L) ∧
    (scaledConst g).natAbs < 2 ^ ghrBitWidth n L := by
  have hlog : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have hpow_big : 4 * (n + 1) * 2 ^ L < 2 ^ ghrBitWidth n L := by
    have h1 : 2 ^ ghrBitWidth n L = 8 * 2 ^ (Nat.log 2 (n + 1) + 1) * 2 ^ L := by
      unfold ghrBitWidth
      rw [show L + Nat.log 2 (n + 1) + 4 = 3 + (Nat.log 2 (n + 1) + 1) + L by omega,
        Nat.pow_add, Nat.pow_add]
    rw [h1]
    have h2 : 4 * (n + 1) < 8 * 2 ^ (Nat.log 2 (n + 1) + 1) := by omega
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
  constructor
  · intro i
    have hwi : (g.weights i).natAbs ≤ 2 ^ L :=
      le_trans (ltf_weight_natAbs_le_maxWeight g i) hW
    have habs : (scaledWeight g i).natAbs = (n + 1) * (2 * (g.weights i).natAbs) := by
      unfold scaledWeight
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]
      rfl
    rw [habs]
    have hle : (n + 1) * (2 * (g.weights i).natAbs) ≤ 4 * (n + 1) * 2 ^ L := by
      calc (n + 1) * (2 * (g.weights i).natAbs)
          = 2 * (n + 1) * (g.weights i).natAbs := by ring
        _ ≤ 4 * (n + 1) * 2 ^ L := Nat.mul_le_mul (by omega) hwi
    exact lt_of_le_of_lt hle hpow_big
  · have hth : g.threshold.natAbs ≤ 2 ^ L :=
      le_trans (ltf_threshold_natAbs_le_maxWeight g) hW
    have habs : (scaledConst g).natAbs = (n + 1) * (1 - 2 * g.threshold).natAbs := by
      unfold scaledConst
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [habs]
    have h2t : (1 - 2 * g.threshold).natAbs ≤ 2 * g.threshold.natAbs + 1 := by omega
    have hposL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hle : (n + 1) * (1 - 2 * g.threshold).natAbs ≤ 4 * (n + 1) * 2 ^ L := by
      calc (n + 1) * (1 - 2 * g.threshold).natAbs
          ≤ (n + 1) * (2 * g.threshold.natAbs + 1) := Nat.mul_le_mul_left _ h2t
        _ ≤ (n + 1) * (4 * 2 ^ L) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (n + 1) * 2 ^ L := by ring
    exact lt_of_le_of_lt hle hpow_big

/-- Bit-slice linear form `D_k(x) = s_k(a_const) + ∑_i s_k(a_i) x_i` at binary position `k`. -/
def digitSlice {n : Nat} (g : LTFGate n) (k : Nat) (x : BoolVec n) : Int :=
  signedBit (scaledConst g) k + ∑ i : Fin n, signedBit (scaledWeight g i) k * bitInt (x i)

/-- Every bit slice `D_k(x)` satisfies `-(n + 1) ≤ D_k(x) ≤ n + 1`. -/
theorem digitSlice_bounds {n : Nat} (g : LTFGate n) (k : Nat) (x : BoolVec n) :
    -((n + 1 : Nat) : Int) ≤ digitSlice g k x ∧ digitSlice g k x ≤ ((n + 1 : Nat) : Int) := by
  unfold digitSlice
  have hc := signedBit_bounds (scaledConst g) k
  have hsum_lo : -(n : Int) ≤ ∑ i : Fin n, signedBit (scaledWeight g i) k * bitInt (x i) := by
    calc -(n : Int) = ∑ _i : Fin n, (-1 : Int) := by simp
      _ ≤ ∑ i : Fin n, signedBit (scaledWeight g i) k * bitInt (x i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hb := signedBit_bounds (scaledWeight g i) k
          cases x i
          · simp [bitInt]
          · simp [bitInt]; omega
  have hsum_hi : ∑ i : Fin n, signedBit (scaledWeight g i) k * bitInt (x i) ≤ (n : Int) := by
    calc ∑ i : Fin n, signedBit (scaledWeight g i) k * bitInt (x i)
        ≤ ∑ _i : Fin n, (1 : Int) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hb := signedBit_bounds (scaledWeight g i) k
          cases x i
          · simp [bitInt]
          · simp [bitInt]; omega
      _ = (n : Int) := by simp
  push_cast
  constructor <;> omega

/-- Binary suffix tail `P_k(x) = ∑_{j = k}^{m - 1} D_j(x) * 2^{j - k}`. -/
def tailSum {n : Nat} (g : LTFGate n) (m k : Nat) (x : BoolVec n) : Int :=
  ∑ j ∈ Finset.Ico k m, digitSlice g j x * (2 : Int) ^ (j - k)

/-- At `k = m`, the suffix tail is `0`. -/
theorem tailSum_self {n : Nat} (g : LTFGate n) (m : Nat) (x : BoolVec n) :
    tailSum g m m x = 0 := by
  simp [tailSum]

/-- Horner recurrence: `P_k(x) = 2 * P_{k + 1}(x) + D_k(x)` for every `k < m`. -/
theorem tailSum_succ {n : Nat} (g : LTFGate n) {m k : Nat} (hk : k < m) (x : BoolVec n) :
    tailSum g m k x = 2 * tailSum g m (k + 1) x + digitSlice g k x := by
  unfold tailSum
  rw [Finset.sum_eq_sum_Ico_succ_bot hk]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hsub : j - k = (j - (k + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- At `k = 0`, `tailSum g (ghrBitWidth n L) 0 x = scaledSum g x`. -/
theorem tailSum_zero {n L : Nat} (g : LTFGate n) (hW : ltfMaxWeight g ≤ 2 ^ L) (x : BoolVec n) :
    tailSum g (ghrBitWidth n L) 0 x = scaledSum g x := by
  let m := ghrBitWidth n L
  obtain ⟨hwi, hco⟩ := scaledCoeff_natAbs_lt g hW
  unfold tailSum digitSlice scaledSum
  simp only [Nat.Ico_zero_eq_range, Nat.sub_zero]
  have hdist :
      (∑ j ∈ Finset.range m,
        (signedBit (scaledConst g) j +
          ∑ i : Fin n, signedBit (scaledWeight g i) j * bitInt (x i)) * (2 : Int) ^ j) =
      (∑ j ∈ Finset.range m, signedBit (scaledConst g) j * (2 : Int) ^ j) +
      ∑ i : Fin n, (∑ j ∈ Finset.range m, signedBit (scaledWeight g i) j * (2 : Int) ^ j) *
        bitInt (x i) := by
    have h1 : ∀ j ∈ Finset.range m,
        (signedBit (scaledConst g) j +
          ∑ i : Fin n, signedBit (scaledWeight g i) j * bitInt (x i)) * (2 : Int) ^ j =
        signedBit (scaledConst g) j * (2 : Int) ^ j +
          ∑ i : Fin n, signedBit (scaledWeight g i) j * (2 : Int) ^ j * bitInt (x i) := by
      intro j _
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  rw [hdist, sum_signedBit_two_pow (scaledConst g) m hco]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_signedBit_two_pow (scaledWeight g i) m (hwi i)]

/-- Downward sign monotonicity of `tailSum`: once `P_r(x) ≥ n + 1`, every `k ≤ r` also has
`P_k(x) ≥ n + 1` (and symmetrically for `≤ -(n + 1)`). -/
theorem tailSum_sign_down {n : Nat} (g : LTFGate n) {m : Nat} (x : BoolVec n) :
    ∀ {k r : Nat}, k ≤ r → r ≤ m →
      ((((n + 1 : Nat) : Int) ≤ tailSum g m r x → ((n + 1 : Nat) : Int) ≤ tailSum g m k x) ∧
       (tailSum g m r x ≤ -((n + 1 : Nat) : Int) → tailSum g m k x ≤ -((n + 1 : Nat) : Int))) := by
  intro k r hkr hrm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : k + d < m := by omega
    have hadd : k + (d + 1) = k + d + 1 := by omega
    have hrec := tailSum_succ g hlt x
    have hD := digitSlice_bounds g (k + d) x
    have hprev := ih (by omega) (by omega)
    rw [hadd]
    constructor
    · intro hpos
      have h1 : ((n + 1 : Nat) : Int) ≤ tailSum g m (k + d) x := by omega
      exact hprev.1 h1
    · intro hneg
      have h1 : tailSum g m (k + d) x ≤ -((n + 1 : Nat) : Int) := by omega
      exact hprev.2 h1

/-- Magnitude bound on `tailSum g m k x`: `(tailSum g m k x).natAbs ≤ (n + 1) * 2 ^ m`. -/
theorem tailSum_natAbs_le {n : Nat} (g : LTFGate n) (m k : Nat) (x : BoolVec n) :
    (tailSum g m k x).natAbs ≤ (n + 1) * 2 ^ m := by
  unfold tailSum
  have habs_le : ∀ j ∈ Finset.Ico k m,
      (digitSlice g j x * (2 : Int) ^ (j - k)).natAbs ≤ (n + 1) * 2 ^ j := by
    intro j _
    have hD := digitSlice_bounds g j x
    have hDn : (digitSlice g j x).natAbs ≤ n + 1 := by omega
    have hpow : ((2 : Int) ^ (j - k)).natAbs = 2 ^ (j - k) := by
      have : ((2 : Int) ^ (j - k)) = ((2 ^ (j - k) : Nat) : Int) := by norm_cast
      rw [this, Int.natAbs_natCast]
    rw [Int.natAbs_mul, hpow]
    exact Nat.mul_le_mul hDn (Nat.pow_le_pow_right (by decide) (Nat.sub_le j k))
  have htri : ∀ (S : Finset Nat) (F : Nat → Int),
      (∑ j ∈ S, F j).natAbs ≤ ∑ j ∈ S, (F j).natAbs := by
    intro S F
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  calc (∑ j ∈ Finset.Ico k m, digitSlice g j x * (2 : Int) ^ (j - k)).natAbs
      ≤ ∑ j ∈ Finset.Ico k m, (digitSlice g j x * (2 : Int) ^ (j - k)).natAbs := htri _ _
    _ ≤ ∑ j ∈ Finset.Ico k m, (n + 1) * 2 ^ j := Finset.sum_le_sum habs_le
    _ ≤ ∑ j ∈ Finset.range m, (n + 1) * 2 ^ j := by
        refine Finset.sum_le_sum_of_subset fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    _ = (n + 1) * ∑ j ∈ Finset.range m, 2 ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (n + 1) * 2 ^ m := by
        refine Nat.mul_le_mul_left (n + 1) ?_
        clear * -
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Nat.pow_succ]
          omega

/-- **Unique Carry-Window Crossing Theorem (`exists_unique_carry_window`):**
for any `g : LTFGate n` with `ltfMaxWeight g ≤ 2 ^ L` and `m = ghrBitWidth n L`, every input
`x : BoolVec n` has a unique bit index `kStar < m` at which `|P_k(x)|` crosses from `≤ n` to
`≥ n + 1`, and the sign of `g.eval x` is decided locally by `2 * P_{k*+1}(x) + D_{k*}(x) ≥ n + 1`. -/
theorem exists_unique_carry_window {n L : Nat} (g : LTFGate n) (hW : ltfMaxWeight g ≤ 2 ^ L)
    (x : BoolVec n) :
    ∃ kStar < ghrBitWidth n L,
      (tailSum g (ghrBitWidth n L) (kStar + 1) x).natAbs ≤ n ∧
      n + 1 ≤ (tailSum g (ghrBitWidth n L) kStar x).natAbs ∧
      (g.eval x = true ↔
        ((n + 1 : Nat) : Int) ≤
          2 * tailSum g (ghrBitWidth n L) (kStar + 1) x + digitSlice g kStar x) ∧
      (∀ k, kStar < k → k < ghrBitWidth n L →
        (tailSum g (ghrBitWidth n L) (k + 1) x).natAbs ≤ n ∧
        (tailSum g (ghrBitWidth n L) k x).natAbs ≤ n) ∧
      (∀ k, k < kStar → n + 1 ≤ (tailSum g (ghrBitWidth n L) (k + 1) x).natAbs) := by
  let m := ghrBitWidth n L
  have hm0 : 0 < m := by unfold m ghrBitWidth; omega
  have hP0_abs : n + 1 ≤ (tailSum g m 0 x).natAbs := by
    rw [tailSum_zero g hW x]
    have hsm := scaledSum_sign_margin g x
    cases hgx : g.eval x
    · have := hsm.2 hgx; omega
    · have := hsm.1 hgx; omega
  let S : Finset Nat := (Finset.range m).filter fun k => n + 1 ≤ (tailSum g m k x).natAbs
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm0, hP0_abs⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let kStar := S.max' hSne
  have hkStar_mem : kStar ∈ S := Finset.max'_mem S hSne
  have hkStar_lt : kStar < m := Finset.mem_range.mp (Finset.mem_filter.mp hkStar_mem).1
  have hkStar_ge : n + 1 ≤ (tailSum g m kStar x).natAbs := (Finset.mem_filter.mp hkStar_mem).2
  have habove : ∀ k, kStar < k → k ≤ m → (tailSum g m k x).natAbs ≤ n := by
    intro k hgt hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [tailSum_self]
    · by_contra hnot
      have hge : n + 1 ≤ (tailSum g m k x).natAbs := by omega
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hge⟩
      have hmax : k ≤ kStar := Finset.le_max' S k hmem
      omega
  have hkStar_succ_le : (tailSum g m (kStar + 1) x).natAbs ≤ n :=
    habove (kStar + 1) (by omega) (by omega)
  refine ⟨kStar, hkStar_lt, hkStar_succ_le, hkStar_ge, ?_, ?_, ?_⟩
  · rw [← tailSum_succ g hkStar_lt x]
    have hdown := tailSum_sign_down g x (Nat.zero_le kStar) (le_of_lt hkStar_lt)
    have hP0 := tailSum_zero g hW x
    have hsm := scaledSum_sign_margin g x
    constructor
    · intro hT
      have hpos0 : ((n + 1 : Nat) : Int) ≤ tailSum g m 0 x := by rw [hP0]; exact hsm.1 hT
      by_contra hnot
      have hneg : tailSum g m kStar x ≤ -((n + 1 : Nat) : Int) := by omega
      have hneg0 := hdown.2 hneg
      omega
    · intro hpos
      have hpos0 := hdown.1 hpos
      cases hgx : g.eval x
      · have hneg0 : tailSum g m 0 x ≤ -((n + 1 : Nat) : Int) := by rw [hP0]; exact hsm.2 hgx
        omega
      · rfl
  · intro k hgt hlt
    exact ⟨habove (k + 1) (by omega) (by omega), habove k hgt (le_of_lt hlt)⟩
  · intro k hlt
    have hdown := tailSum_sign_down g x (show k + 1 ≤ kStar by omega) (le_of_lt hkStar_lt)
    dsimp only [m] at hdown hkStar_ge ⊢
    rcases le_or_gt ((n + 1 : Nat) : Int) (tailSum g (ghrBitWidth n L) kStar x) with hpos | hlt'
    · have := hdown.1 hpos; omega
    · have hneg : tailSum g (ghrBitWidth n L) kStar x ≤ -((n + 1 : Nat) : Int) := by omega
      have := hdown.2 hneg; omega

/-! ## Section 3: Small-Weight Modular LTF Packing and Pointwise Approximation -/

/-- Exact integer constant coefficient of `tailSum g m (k + 1) x`. -/
def tailConstCoeff {n : Nat} (g : LTFGate n) (m k : Nat) : Int :=
  ∑ j ∈ Finset.Ico (k + 1) m, signedBit (scaledConst g) j * (2 : Int) ^ (j - (k + 1))

/-- Exact integer weight on variable `i` in `tailSum g m (k + 1) x`. -/
def tailVarCoeff {n : Nat} (g : LTFGate n) (m k : Nat) (i : Fin n) : Int :=
  ∑ j ∈ Finset.Ico (k + 1) m, signedBit (scaledWeight g i) j * (2 : Int) ^ (j - (k + 1))

/-- Linear expansion of `tailSum g m (k + 1) x` into constant plus `x_i`-weighted sum. -/
theorem tailSum_eq_linear {n : Nat} (g : LTFGate n) (m k : Nat) (x : BoolVec n) :
    tailSum g m (k + 1) x =
      tailConstCoeff g m k + ∑ i : Fin n, tailVarCoeff g m k i * bitInt (x i) := by
  unfold tailSum tailConstCoeff tailVarCoeff digitSlice
  have h1 : ∀ j ∈ Finset.Ico (k + 1) m,
      (signedBit (scaledConst g) j +
        ∑ i : Fin n, signedBit (scaledWeight g i) j * bitInt (x i)) * (2 : Int) ^ (j - (k + 1)) =
      signedBit (scaledConst g) j * (2 : Int) ^ (j - (k + 1)) +
        ∑ i : Fin n, signedBit (scaledWeight g i) j * (2 : Int) ^ (j - (k + 1)) * bitInt (x i) := by
    intro j _
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

/-- Constant term of `tailSum g m (k + 1)` reduced modulo `p` into `[0, p)`. -/
def modTailConst {n : Nat} (g : LTFGate n) (m k p : Nat) : Int :=
  tailConstCoeff g m k % (p : Int)

/-- Weight of variable `i` in `tailSum g m (k + 1)` reduced modulo `p` into `[0, p)`. -/
def modTailWeight {n : Nat} (g : LTFGate n) (m k p : Nat) (i : Fin n) : Int :=
  tailVarCoeff g m k i % (p : Int)

/-- Modularly reduced suffix tail `Q_{k, p}(x) ∈ [0, (n + 1) * p)` congruent to
`tailSum g m (k + 1) x (mod p)`. -/
def modTailSum {n : Nat} (g : LTFGate n) (m k p : Nat) (x : BoolVec n) : Int :=
  modTailConst g m k p + ∑ i : Fin n, modTailWeight g m k p i * bitInt (x i)

/-- `modTailSum g m k p x` is congruent to `tailSum g m (k + 1) x` modulo `p` and satisfies
`0 ≤ modTailSum g m k p x < (n + 1) * p`. -/
theorem modTailSum_modEq_and_bounds {n : Nat} (g : LTFGate n) (m k p : Nat) (hp : 0 < p)
    (x : BoolVec n) :
    modTailSum g m k p x ≡ tailSum g m (k + 1) x [ZMOD (p : Int)] ∧
    0 ≤ modTailSum g m k p x ∧ modTailSum g m k p x < (((n + 1) * p : Nat) : Int) := by
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast hp
  have hc_nn : 0 ≤ modTailConst g m k p := Int.emod_nonneg _ (ne_of_gt hpI)
  have hc_lt : modTailConst g m k p < (p : Int) := Int.emod_lt_of_pos _ hpI
  have hw_nn : ∀ i : Fin n, 0 ≤ modTailWeight g m k p i :=
    fun i => Int.emod_nonneg _ (ne_of_gt hpI)
  have hw_lt : ∀ i : Fin n, modTailWeight g m k p i < (p : Int) :=
    fun i => Int.emod_lt_of_pos _ hpI
  refine ⟨?_, ?_, ?_⟩
  · rw [tailSum_eq_linear]
    unfold modTailSum modTailConst modTailWeight
    apply Int.ModEq.add
    · exact Int.mod_modEq _ _
    · have hsum : ∀ (S : Finset (Fin n)),
          (∑ i ∈ S, tailVarCoeff g m k i % (p : Int) * bitInt (x i)) ≡
          (∑ i ∈ S, tailVarCoeff g m k i * bitInt (x i)) [ZMOD (p : Int)] := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp [Int.ModEq.refl]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact Int.ModEq.add ((Int.mod_modEq _ _).mul_right _) ih
      exact hsum Finset.univ
  · unfold modTailSum
    have hsum_nn : 0 ≤ ∑ i : Fin n, modTailWeight g m k p i * bitInt (x i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      cases x i <;> simp [bitInt, hw_nn i]
    omega
  · unfold modTailSum
    have hsum_le : ∑ i : Fin n, modTailWeight g m k p i * bitInt (x i) ≤ (n : Int) * (p : Int) := by
      calc ∑ i : Fin n, modTailWeight g m k p i * bitInt (x i)
          ≤ ∑ _i : Fin n, (p : Int) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hlt := hw_lt i
            cases x i
            · simp [bitInt]
            · simp [bitInt]; omega
        _ = (n : Int) * (p : Int) := by simp
    push_cast
    nlinarith

/-- Packing scale constant `K = 4 * n + 5` separating consecutive values of `modTailSum`
from `digitSlice ∈ [-(n + 1), n + 1]`. -/
def packScale (n : Nat) : Int :=
  ((4 * n + 5 : Nat) : Int)

/-- Lower-endpoint small-weight `LTFGate n` for the packed congruence interval `(k, p, c, r)`. -/
def packedGateLo {n : Nat} (g : LTFGate n) (m k p c r : Nat) : LTFGate n where
  weights i := packScale n * modTailWeight g m k p i + signedBit (scaledWeight g i) k
  threshold :=
    packScale n * ((c : Int) + (r : Int) * (p : Int)) +
      (((n + 1 : Nat) : Int) - 2 * (c : Int)) -
      (packScale n * modTailConst g m k p + signedBit (scaledConst g) k)

/-- Upper-endpoint small-weight `LTFGate n` for the packed congruence interval `(k, p, c, r)`. -/
def packedGateHi {n : Nat} (g : LTFGate n) (m k p c r : Nat) : LTFGate n where
  weights i := packScale n * modTailWeight g m k p i + signedBit (scaledWeight g i) k
  threshold :=
    packScale n * ((c : Int) + (r : Int) * (p : Int)) +
      ((n + 2 : Nat) : Int) -
      (packScale n * modTailConst g m k p + signedBit (scaledConst g) k)

/-- Common weighted-sum identity for `packedGateLo` and `packedGateHi`. -/
theorem packedGate_weightedSum_eq {n : Nat} (g : LTFGate n) (m k p c r : Nat) (x : BoolVec n) :
    (packedGateLo g m k p c r).weightedSum x +
        (packScale n * modTailConst g m k p + signedBit (scaledConst g) k) =
      packScale n * modTailSum g m k p x + digitSlice g k x := by
  rw [ltfGate_weightedSum_eq_sum]
  unfold packedGateLo modTailSum digitSlice
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- **Exact Interval Indicator Identity (`packedGate_diff_eq`):**
for `c ≤ n`, `bitInt (packedGateLo.eval x) - bitInt (packedGateHi.eval x)` equals `1` iff
`modTailSum g m k p x = c + r * p` AND `n + 1 ≤ 2 * c + digitSlice g k x`, and `0` otherwise. -/
theorem packedGate_diff_eq {n : Nat} (g : LTFGate n) (m k p c r : Nat) (hc : c ≤ n)
    (x : BoolVec n) :
    bitInt ((packedGateLo g m k p c r).eval x) - bitInt ((packedGateHi g m k p c r).eval x) =
      if modTailSum g m k p x = (c : Int) + (r : Int) * (p : Int) ∧
          ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x
      then 1 else 0 := by
  let q : Int := modTailSum g m k p x
  let d : Int := digitSlice g k x
  let q0 : Int := (c : Int) + (r : Int) * (p : Int)
  let K : Int := packScale n
  let gC : Int := K * modTailConst g m k p + signedBit (scaledConst g) k
  have hd : -((n + 1 : Nat) : Int) ≤ d ∧ d ≤ ((n + 1 : Nat) : Int) := digitSlice_bounds g k x
  have hsumLo : (packedGateLo g m k p c r).weightedSum x + gC = K * q + d :=
    packedGate_weightedSum_eq g m k p c r x
  have hsumHi : (packedGateHi g m k p c r).weightedSum x = (packedGateLo g m k p c r).weightedSum x := by
    rw [ltfGate_weightedSum_eq_sum, ltfGate_weightedSum_eq_sum]
    rfl
  have hlo_iff : (packedGateLo g m k p c r).eval x = true ↔
      K * q0 + (((n + 1 : Nat) : Int) - 2 * (c : Int)) ≤ K * q + d := by
    unfold LTFGate.eval
    rw [decide_eq_true_eq]
    have hth : (packedGateLo g m k p c r).threshold =
        K * q0 + (((n + 1 : Nat) : Int) - 2 * (c : Int)) - gC := rfl
    rw [hth]
    constructor <;> intro h <;> linarith
  have hhi_iff : (packedGateHi g m k p c r).eval x = true ↔
      K * q0 + ((n + 2 : Nat) : Int) ≤ K * q + d := by
    unfold LTFGate.eval
    rw [decide_eq_true_eq, hsumHi]
    have hth : (packedGateHi g m k p c r).threshold =
        K * q0 + ((n + 2 : Nat) : Int) - gC := rfl
    rw [hth]
    constructor <;> intro h <;> linarith
  have hlt_th : K * q0 + (((n + 1 : Nat) : Int) - 2 * (c : Int)) < K * q0 + ((n + 2 : Nat) : Int) := by
    push_cast; omega
  have hboth :
      (K * q0 + (((n + 1 : Nat) : Int) - 2 * (c : Int)) ≤ K * q + d ∧
        ¬ (K * q0 + ((n + 2 : Nat) : Int) ≤ K * q + d)) ↔
      (q = q0 ∧ ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + d) := by
    have hKdef : K = 4 * (n : Int) + 5 := by unfold K packScale; push_cast; ring
    constructor
    · rintro ⟨h1, h2⟩
      have hq_eq : q = q0 := by
        rcases lt_trichotomy q q0 with hlt | heq | hgt
        · have hle1 : q ≤ q0 - 1 := by omega
          have hmul : K * q ≤ K * (q0 - 1) := by nlinarith
          push_cast at hd h1
          nlinarith
        · exact heq
        · have hge1 : q0 + 1 ≤ q := by omega
          have hmul : K * (q0 + 1) ≤ K * q := by nlinarith
          push_cast at hd h2
          nlinarith
      refine ⟨hq_eq, ?_⟩
      rw [hq_eq] at h1
      push_cast at h1 ⊢
      omega
    · rintro ⟨hq_eq, hge⟩
      rw [hq_eq]
      push_cast at hd hge ⊢
      omega
  cases hlo : (packedGateLo g m k p c r).eval x <;> cases hhi : (packedGateHi g m k p c r).eval x
  · have hno : ¬ (modTailSum g m k p x = (c : Int) + (r : Int) * (p : Int) ∧
        ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x) := by
      intro h; have := hboth.mpr h; exact Bool.false_ne_true (hlo ▸ hlo_iff.mpr this.1)
    simp only [hno, ↓reduceIte, bitInt]
    rfl
  · exfalso
    have h1 := hhi_iff.mp hhi
    have h2 : (packedGateLo g m k p c r).eval x = true := hlo_iff.mpr (by linarith)
    exact Bool.false_ne_true (hlo ▸ h2)
  · have h1 := hlo_iff.mp hlo
    have h2 : ¬ (K * q0 + ((n + 2 : Nat) : Int) ≤ K * q + d) :=
      fun h => Bool.false_ne_true (hhi ▸ hhi_iff.mpr h)
    have hyes : modTailSum g m k p x = (c : Int) + (r : Int) * (p : Int) ∧
        ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x := hboth.mp ⟨h1, h2⟩
    simp only [hyes, ↓reduceIte, bitInt]
    rfl
  · have h2 := hhi_iff.mp hhi
    have hno : ¬ (modTailSum g m k p x = (c : Int) + (r : Int) * (p : Int) ∧
        ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x) := by
      intro h; exact (hboth.mpr h).2 h2
    simp only [hno, ↓reduceIte, bitInt]
    rfl

/-- Explicit small-weight bound for both `packedGateLo` and `packedGateHi`. -/
theorem packedGate_maxWeight_le {n : Nat} (g : LTFGate n) (m k p c r : Nat)
    (hp : n < p) (hc : c ≤ n) (hr : r ≤ n) :
    ltfMaxWeight (packedGateLo g m k p c r) ≤ (4 * n + 5) * (n + 2) * p + 3 * n + 6 ∧
    ltfMaxWeight (packedGateHi g m k p c r) ≤ (4 * n + 5) * (n + 2) * p + 3 * n + 6 := by
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast (show 0 < p by omega)
  have hwt : ∀ i : Fin n,
      ((packScale n * modTailWeight g m k p i + signedBit (scaledWeight g i) k).natAbs) ≤
        (4 * n + 5) * (n + 2) * p + 3 * n + 6 := by
    intro i
    have h1 : 0 ≤ modTailWeight g m k p i := Int.emod_nonneg _ (ne_of_gt hpI)
    have h2 : modTailWeight g m k p i < (p : Int) := Int.emod_lt_of_pos _ hpI
    have h3 := signedBit_bounds (scaledWeight g i) k
    have h4 : (packScale n * modTailWeight g m k p i + signedBit (scaledWeight g i) k).natAbs ≤
        (4 * n + 5) * p + 1 := by
      have htri := Int.natAbs_add_le (packScale n * modTailWeight g m k p i)
        (signedBit (scaledWeight g i) k)
      have hs1 := signedBit_natAbs_le_one (scaledWeight g i) k
      have hm1 : (packScale n * modTailWeight g m k p i).natAbs ≤ (4 * n + 5) * p := by
        unfold packScale
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hmw : (modTailWeight g m k p i).natAbs ≤ p := by omega
        exact Nat.mul_le_mul_left _ hmw
      omega
    have h5 : (4 * n + 5) * p ≤ (4 * n + 5) * (n + 2) * p := by
      have : (4 * n + 5) * 1 * p ≤ (4 * n + 5) * (n + 2) * p :=
        Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ (by omega))
      simpa using this
    omega
  have hc_nn : 0 ≤ modTailConst g m k p := Int.emod_nonneg _ (ne_of_gt hpI)
  have hc_lt : modTailConst g m k p < (p : Int) := Int.emod_lt_of_pos _ hpI
  have hcr_nat : c + r * p ≤ (n + 1) * p := by
    have h1 : r * p ≤ n * p := Nat.mul_le_mul_right p hr
    have h2 : c ≤ p := by omega
    calc c + r * p ≤ p + n * p := Nat.add_le_add h2 h1
      _ = (n + 1) * p := by ring
  have hcr_le : (packScale n * ((c : Int) + (r : Int) * (p : Int))).natAbs ≤
      (4 * n + 5) * (n + 1) * p := by
    unfold packScale
    have hcast : ((c : Int) + (r : Int) * (p : Int)) = ((c + r * p : Nat) : Int) := by
      push_cast; rfl
    rw [hcast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    calc (4 * n + 5) * (c + r * p)
        ≤ (4 * n + 5) * ((n + 1) * p) := Nat.mul_le_mul_left _ hcr_nat
      _ = (4 * n + 5) * (n + 1) * p := by ring
  have hgc_le : (packScale n * modTailConst g m k p + signedBit (scaledConst g) k).natAbs ≤
      (4 * n + 5) * p + 1 := by
    have htri := Int.natAbs_add_le (packScale n * modTailConst g m k p)
      (signedBit (scaledConst g) k)
    have hs1 := signedBit_natAbs_le_one (scaledConst g) k
    have hm1 : (packScale n * modTailConst g m k p).natAbs ≤ (4 * n + 5) * p := by
      unfold packScale
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hmc : (modTailConst g m k p).natAbs ≤ p := by omega
      exact Nat.mul_le_mul_left _ hmc
    omega
  have hdist_nat : (4 * n + 5) * (n + 1) * p + (4 * n + 5) * p = (4 * n + 5) * (n + 2) * p := by
    ring
  constructor
  · rw [ltfMaxWeight_le_iff]
    refine ⟨hwt, ?_⟩
    unfold packedGateLo
    dsimp only
    have hmid : (((n + 1 : Nat) : Int) - 2 * (c : Int)).natAbs ≤ 2 * n + 1 := by omega
    have htri1 := Int.natAbs_sub_le
      (packScale n * ((c : Int) + (r : Int) * (p : Int)) + (((n + 1 : Nat) : Int) - 2 * (c : Int)))
      (packScale n * modTailConst g m k p + signedBit (scaledConst g) k)
    have htri2 := Int.natAbs_add_le
      (packScale n * ((c : Int) + (r : Int) * (p : Int)))
      (((n + 1 : Nat) : Int) - 2 * (c : Int))
    omega
  · rw [ltfMaxWeight_le_iff]
    refine ⟨hwt, ?_⟩
    unfold packedGateHi
    dsimp only
    have htri1 := Int.natAbs_sub_le
      (packScale n * ((c : Int) + (r : Int) * (p : Int)) + ((n + 2 : Nat) : Int))
      (packScale n * modTailConst g m k p + signedBit (scaledConst g) k)
    have htri2 := Int.natAbs_add_le
      (packScale n * ((c : Int) + (r : Int) * (p : Int)))
      ((n + 2 : Nat) : Int)
    have hmid : (((n + 2 : Nat) : Int)).natAbs = n + 2 := Int.natAbs_natCast _
    omega

/-- Summing `packedGateLo - packedGateHi` over `r : Fin (n + 1)` recovers the exact modular
congruence indicator `[tailSum g m (k + 1) x ≡ c [ZMOD p] ∧ n + 1 ≤ 2 * c + D_k(x)]`. -/
theorem sum_r_packedGate_diff {n : Nat} (g : LTFGate n) (m k p c : Nat)
    (hp : 2 * n + 1 < p) (hc : c ≤ n) (x : BoolVec n) :
    (∑ r : Fin (n + 1),
      (bitInt ((packedGateLo g m k p c r.val).eval x) -
        bitInt ((packedGateHi g m k p c r.val).eval x))) =
      if tailSum g m (k + 1) x ≡ (c : Int) [ZMOD (p : Int)] ∧
          ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x
      then 1 else 0 := by
  have hp0 : 0 < p := by omega
  obtain ⟨hmod, hq_nn, hq_lt⟩ := modTailSum_modEq_and_bounds g m k p hp0 x
  have hpt : ∀ r : Fin (n + 1),
      bitInt ((packedGateLo g m k p c r.val).eval x) -
        bitInt ((packedGateHi g m k p c r.val).eval x) =
      if modTailSum g m k p x = (c : Int) + (r.val : Int) * (p : Int) ∧
          ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x
      then 1 else 0 := fun r => packedGate_diff_eq g m k p c r.val hc x
  rw [Finset.sum_congr rfl fun r _ => hpt r]
  by_cases hcond :
      tailSum g m (k + 1) x ≡ (c : Int) [ZMOD (p : Int)] ∧
        ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x
  · simp only [hcond]
    have hqmod : modTailSum g m k p x ≡ (c : Int) [ZMOD (p : Int)] := hmod.trans hcond.1
    have hdvd : (p : Int) ∣ modTailSum g m k p x - (c : Int) :=
      (Int.modEq_iff_dvd.mp hqmod.symm)
    obtain ⟨qI, hqI⟩ := hdvd
    have hqI_nn : 0 ≤ qI := by
      by_contra hlt
      have hle : qI ≤ -1 := by omega
      have hmul : (p : Int) * qI ≤ -(p : Int) := by nlinarith
      have hc_lt_p : (c : Int) < (p : Int) := by exact_mod_cast (show c < p by omega)
      omega
    have hqI_lt : qI < ((n + 1 : Nat) : Int) := by
      by_contra hge
      have hmul : ((n + 1 : Nat) : Int) * (p : Int) ≤ (p : Int) * qI := by nlinarith
      have hq_lt' : modTailSum g m k p x < ((n + 1 : Nat) : Int) * (p : Int) := by
        push_cast at hq_lt; exact hq_lt
      omega
    let r0 : Fin (n + 1) := ⟨qI.toNat, by omega⟩
    have hr0_eq : modTailSum g m k p x = (c : Int) + (r0.val : Int) * (p : Int) := by
      have : (r0.val : Int) = qI := Int.toNat_of_nonneg hqI_nn
      rw [this]; linarith
    rw [Finset.sum_eq_single r0]
    · simp only [hr0_eq, and_self, ↓reduceIte]
    · intro r _ hne
      have hne_val : (r.val : Int) ≠ (r0.val : Int) := by
        intro heq
        apply hne
        exact Fin.ext (by exact_mod_cast heq)
      have hneq : modTailSum g m k p x ≠ (c : Int) + (r.val : Int) * (p : Int) := by
        rw [hr0_eq]
        intro heq
        have hp_ne : (p : Int) ≠ 0 := by omega
        have : ((r0.val : Int) - (r.val : Int)) * (p : Int) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact hne_val (by linarith)
        · exact hp_ne h0
      simp only [hneq, false_and, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ r0) hnot
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hnot : ¬ (modTailSum g m k p x = (c : Int) + (r.val : Int) * (p : Int) ∧
        ((n + 1 : Nat) : Int) ≤ 2 * (c : Int) + digitSlice g k x) := by
      rintro ⟨heq, hD⟩
      apply hcond
      refine ⟨?_, hD⟩
      have hqm : modTailSum g m k p x ≡ (c : Int) [ZMOD (p : Int)] := by
        rw [heq]
        have : (c : Int) + (r.val : Int) * (p : Int) ≡ (c : Int) + 0 [ZMOD (p : Int)] :=
          Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
        simp only [add_zero] at this
        exact this
      exact hmod.symm.trans hqm
    simp only [hnot, ↓reduceIte]

/-- Single-prime sum `J(g, m, p, x)` over all `k < m` and `c ≤ n`. -/
def primeCarrySum {n : Nat} (g : LTFGate n) (m p : Nat) (x : BoolVec n) : Int :=
  ∑ k : Fin m, ∑ c : Fin (n + 1),
    if tailSum g m (k.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
        ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k.val x
    then (1 : Int) else 0

/-- Exact per-prime decomposition: for `p > 2 * n + 1`, `primeCarrySum g m p x` equals
`bitInt (g.eval x)` plus the false-positive sum strictly below `kStar`. -/
theorem primeCarrySum_ge_and_error {n L : Nat} (g : LTFGate n) (hW : ltfMaxWeight g ≤ 2 ^ L)
    (p : Nat) (hp : 2 * n + 1 < p) (x : BoolVec n) :
    let m := ghrBitWidth n L
    bitInt (g.eval x) ≤ primeCarrySum g m p x ∧
      primeCarrySum g m p x ≤
        bitInt (g.eval x) +
          ∑ k : Fin m, ∑ c : Fin (n + 1),
            if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
                (p : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
            then (1 : Int) else 0 := by
  intro m
  obtain ⟨kStar, hkStar_lt, hkStar_succ, hkStar_ge, hkStar_iff, habove, hbelow⟩ :=
    exists_unique_carry_window g hW x
  have hsmall_inner : ∀ (k : Fin m),
      (tailSum g m (k.val + 1) x).natAbs ≤ n →
      (∑ c : Fin (n + 1),
        if tailSum g m (k.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
            ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k.val x
        then (1 : Int) else 0) =
      if ((n + 1 : Nat) : Int) ≤
          2 * tailSum g m (k.val + 1) x + digitSlice g k.val x
      then 1 else 0 := by
    intro k hk_le
    let P1 := tailSum g m (k.val + 1) x
    have hmod_eq : ∀ c : Fin (n + 1), P1 ≡ (c.val : Int) [ZMOD (p : Int)] → P1 = (c.val : Int) := by
      intro c hmod
      have hdvd : (p : Int) ∣ (c.val : Int) - P1 := Int.modEq_iff_dvd.mp hmod
      have habs : ((c.val : Int) - P1).natAbs < p := by omega
      have hzero : (c.val : Int) - P1 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        by_contra hne
        have hqne : q ≠ 0 := fun h0 => hne (by simp [hq, h0])
        have hge : p ≤ ((c.val : Int) - P1).natAbs := by
          rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
          have : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
          nlinarith
        omega
      omega
    by_cases hP1_nn : 0 ≤ P1
    · let c0 : Fin (n + 1) := ⟨P1.toNat, by omega⟩
      have hc0_eq : (c0.val : Int) = P1 := Int.toNat_of_nonneg hP1_nn
      rw [Finset.sum_eq_single c0]
      · simp only [P1, hc0_eq, Int.ModEq.refl, true_and]
      · intro c _ hne
        have hne_val : P1 ≠ (c.val : Int) := by
          rw [← hc0_eq]
          intro heq
          apply hne
          exact Fin.ext (by exact_mod_cast heq.symm)
        have hnot : ¬ (P1 ≡ (c.val : Int) [ZMOD (p : Int)]) := fun hm => hne_val (hmod_eq c hm)
        simp only [P1, hnot, false_and, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_univ c0) hnot
    · have hP1_neg : P1 ≤ -1 := by omega
      have hD := digitSlice_bounds g k.val x
      have hfalse : ¬ (((n + 1 : Nat) : Int) ≤ 2 * P1 + digitSlice g k.val x) := by omega
      simp only [P1] at hfalse
      simp only [hfalse, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnot : ¬ (P1 ≡ (c.val : Int) [ZMOD (p : Int)]) := fun hm => by
        have := hmod_eq c hm; omega
      simp only [P1] at hnot
      simp only [hnot, false_and, ↓reduceIte]
  let k0 : Fin m := ⟨kStar, hkStar_lt⟩
  have hterm_k0 :
      (∑ c : Fin (n + 1),
        if tailSum g m (k0.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
            ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k0.val x
        then (1 : Int) else 0) = bitInt (g.eval x) := by
    rw [hsmall_inner k0 hkStar_succ]
    cases hgx : g.eval x
    · have hnot : ¬ (((n + 1 : Nat) : Int) ≤
          2 * tailSum g m (kStar + 1) x + digitSlice g kStar x) :=
        fun h => Bool.false_ne_true (hgx ▸ hkStar_iff.mpr h)
      simp only [k0, hnot, ↓reduceIte, bitInt, Bool.false_eq_true]
    · have hyes : ((n + 1 : Nat) : Int) ≤
          2 * tailSum g m (kStar + 1) x + digitSlice g kStar x := hkStar_iff.mp hgx
      simp only [k0, hyes, ↓reduceIte, bitInt]
  have hterm_gt : ∀ k : Fin m, kStar < k.val →
      (∑ c : Fin (n + 1),
        if tailSum g m (k.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
            ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k.val x
        then (1 : Int) else 0) = 0 := by
    intro k hgt
    have hab := habove k.val hgt k.isLt
    rw [hsmall_inner k hab.1, ← tailSum_succ g k.isLt x]
    have hnot : ¬ (((n + 1 : Nat) : Int) ≤ tailSum g m k.val x) := by
      dsimp only [m]; omega
    simp only [hnot, ↓reduceIte]
  have hterm_lt : ∀ k : Fin m, k.val < kStar →
      (∑ c : Fin (n + 1),
        if tailSum g m (k.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
            ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k.val x
        then (1 : Int) else 0) ≤
      ∑ c : Fin (n + 1),
        if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
            (p : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
        then (1 : Int) else 0 := by
    intro k hlt
    have hbig := hbelow k.val hlt
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs with h1 h2
    · exact le_refl 1
    · exfalso
      apply h2
      exact ⟨hbig, Int.modEq_iff_dvd.mp h1.1.symm⟩
    · exact zero_le_one
    · exact le_refl 0
  unfold primeCarrySum
  constructor
  · rw [← hterm_k0]
    refine Finset.single_le_sum
      (f := fun k : Fin m => ∑ c : Fin (n + 1),
        if tailSum g m (k.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
            ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k.val x
        then (1 : Int) else 0)
      (fun k _ => Finset.sum_nonneg fun c _ => by split_ifs <;> omega)
      (Finset.mem_univ k0)
  · have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
      (fun k : Fin m => ∑ c : Fin (n + 1),
        if tailSum g m (k.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
            ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k.val x
        then (1 : Int) else 0)
      (Finset.mem_univ k0)
    rw [← hsplit, hterm_k0]
    refine add_le_add (le_refl _) ?_
    have hsum_er :
        (∑ k ∈ Finset.univ.erase k0, ∑ c : Fin (n + 1),
          if tailSum g m (k.val + 1) x ≡ (c.val : Int) [ZMOD (p : Int)] ∧
              ((n + 1 : Nat) : Int) ≤ 2 * (c.val : Int) + digitSlice g k.val x
          then (1 : Int) else 0) ≤
        ∑ k ∈ Finset.univ.erase k0, ∑ c : Fin (n + 1),
          if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
              (p : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
          then (1 : Int) else 0 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hne : k.val ≠ kStar := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hterm_lt k hlt
      · rw [hterm_gt k hgt]
        exact Finset.sum_nonneg fun c _ => by split_ifs <;> omega
    exact le_trans hsum_er (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun k _ _ => Finset.sum_nonneg fun c _ => by split_ifs <;> omega))

/-- Error-budget parameter `B_div = m + log₂(n + 2) + 2` bounding the number of primes dividing
any nonzero difference `tailSum g m (k + 1) x - c`. -/
def ghrDivisorBound (n m : Nat) : Nat :=
  m + Nat.log 2 (n + 2) + 2

/-- Total false-positive error bound `E_max = m * (n + 1) * ghrDivisorBound n m` across all
`(k, c, t)` for any family of distinct primes `> 2n + 1`. -/
def ghrErrorBound (n m : Nat) : Nat :=
  m * (n + 1) * ghrDivisorBound n m

/-- Summing `primeCarrySum` over `T` distinct primes `> 2 * n + 1` concentrates inside
`[T * bitInt (g.eval x), T * bitInt (g.eval x) + ghrErrorBound n m]`. -/
theorem sum_primeCarrySum_bounds {n L T : Nat} (g : LTFGate n) (hW : ltfMaxWeight g ≤ 2 ^ L)
    (ps : Fin T → Nat) (hinj : Function.Injective ps)
    (hprime : ∀ t, (ps t).Prime ∧ 2 * n + 1 < ps t) (x : BoolVec n) :
    let m := ghrBitWidth n L
    (T : Int) * bitInt (g.eval x) ≤ ∑ t : Fin T, primeCarrySum g m (ps t) x ∧
      (∑ t : Fin T, primeCarrySum g m (ps t) x) ≤
        (T : Int) * bitInt (g.eval x) + (ghrErrorBound n m : Int) := by
  intro m
  have hper := fun t : Fin T => primeCarrySum_ge_and_error g hW (ps t) (hprime t).2 x
  constructor
  · calc (T : Int) * bitInt (g.eval x)
        = ∑ _t : Fin T, bitInt (g.eval x) := by simp
      _ ≤ ∑ t : Fin T, primeCarrySum g m (ps t) x := Finset.sum_le_sum fun t _ => (hper t).1
  · calc (∑ t : Fin T, primeCarrySum g m (ps t) x)
        ≤ ∑ t : Fin T, (bitInt (g.eval x) +
            ∑ k : Fin m, ∑ c : Fin (n + 1),
              if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
                  ((ps t : Nat) : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
              then (1 : Int) else 0) := Finset.sum_le_sum fun t _ => (hper t).2
      _ = (T : Int) * bitInt (g.eval x) +
            ∑ k : Fin m, ∑ c : Fin (n + 1), ∑ t : Fin T,
              if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
                  ((ps t : Nat) : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
              then (1 : Int) else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ ≤ (T : Int) * bitInt (g.eval x) + (ghrErrorBound n m : Int) := by
          refine add_le_add (le_refl _) ?_
          have hinner : ∀ (k : Fin m) (c : Fin (n + 1)),
              (∑ t : Fin T,
                if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
                    ((ps t : Nat) : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
                then (1 : Int) else 0) ≤ (ghrDivisorBound n m : Int) := by
            intro k c
            by_cases hbig : n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs
            · let N : Nat := (tailSum g m (k.val + 1) x - (c.val : Int)).natAbs
              have hNpos : 0 < N := by
                dsimp only [N]
                have hc_le : c.val ≤ n := Nat.lt_succ_iff.mp c.isLt
                omega
              have hNlt : N < 2 ^ ghrDivisorBound n m := by
                have hts := tailSum_natAbs_le g m (k.val + 1) x
                have hNle : N ≤ (n + 1) * 2 ^ m + n := by
                  have htri := Int.natAbs_sub_le (tailSum g m (k.val + 1) x) (c.val : Int)
                  have hc_le : c.val ≤ n := Nat.lt_succ_iff.mp c.isLt
                  have hcn : ((c.val : Int)).natAbs = c.val := Int.natAbs_natCast _
                  omega
                have hlog : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
                  Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
                have hn_lt_2m : n < 2 ^ m := by
                  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
                    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
                  have h2 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 ^ m :=
                    Nat.pow_le_pow_right (by decide) (by dsimp only [m, ghrBitWidth]; omega)
                  omega
                have hle2 : (n + 1) * 2 ^ m + n < (n + 2) * 2 ^ m := by nlinarith
                calc N < (n + 2) * 2 ^ m := lt_of_le_of_lt hNle hle2
                  _ < 2 ^ (Nat.log 2 (n + 2) + 1) * 2 ^ m :=
                      Nat.mul_lt_mul_of_pos_right hlog (Nat.pow_pos (by decide))
                  _ = 2 ^ (m + Nat.log 2 (n + 2) + 1) := by
                      rw [← Nat.pow_add, show Nat.log 2 (n + 2) + 1 + m =
                        m + Nat.log 2 (n + 2) + 1 by omega]
                  _ ≤ 2 ^ ghrDivisorBound n m :=
                      Nat.pow_le_pow_right (by decide) (by unfold ghrDivisorBound; omega)
              have hcard := card_primes_dvd_le_of_lt_two_pow ps hinj (fun t => (hprime t).1)
                hNpos hNlt
              have hsum_eq :
                  (∑ t : Fin T,
                    if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
                        ((ps t : Nat) : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
                    then (1 : Int) else 0) =
                  ((Finset.univ.filter fun t : Fin T => ps t ∣ N).card : Int) := by
                rw [Finset.card_filter]
                push_cast
                refine Finset.sum_congr rfl fun t _ => ?_
                have hdvd_iff : ((ps t : Nat) : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int) ↔
                    ps t ∣ N := Int.ofNat_dvd_left
                simp [hbig, hdvd_iff]
              rw [hsum_eq]
              exact_mod_cast hcard
            · simp [hbig]
          calc (∑ k : Fin m, ∑ c : Fin (n + 1), ∑ t : Fin T,
                  if n + 1 ≤ (tailSum g m (k.val + 1) x).natAbs ∧
                      ((ps t : Nat) : Int) ∣ tailSum g m (k.val + 1) x - (c.val : Int)
                  then (1 : Int) else 0)
              ≤ ∑ _k : Fin m, ∑ _c : Fin (n + 1), (ghrDivisorBound n m : Int) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun c _ => hinner k c
            _ = (ghrErrorBound n m : Int) := by
                unfold ghrErrorBound
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                ring

/-- Canonical `Bool ≃ Fin 2` helper (self-contained so we avoid version-specific names). -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Explicit size `M_block(n, m, T) = T * (m * ((n + 1) * ((n + 1) * 2)))` of the small-weight
gate block approximating one `RealLTF n`. -/
def ghrApproxBlockSize (n m T : Nat) : Nat :=
  T * (m * ((n + 1) * ((n + 1) * 2)))

/-- Equivalence indexing the `ghrApproxBlockSize n m T` gates by `(t, k, c, r, isHi)`. -/
def ghrApproxIndexEquiv (n m T : Nat) :
    Fin T × Fin m × Fin (n + 1) × Fin (n + 1) × Bool ≃ Fin (ghrApproxBlockSize n m T) :=
  let e1 : Fin (n + 1) × Bool ≃ Fin ((n + 1) * 2) :=
    (Equiv.prodCongrRight fun _ => boolEquivFin2).trans finProdFinEquiv
  let e2 : Fin (n + 1) × (Fin (n + 1) × Bool) ≃ Fin ((n + 1) * ((n + 1) * 2)) :=
    (Equiv.prodCongrRight fun _ => e1).trans finProdFinEquiv
  let e3 : Fin m × (Fin (n + 1) × (Fin (n + 1) × Bool)) ≃
      Fin (m * ((n + 1) * ((n + 1) * 2))) :=
    (Equiv.prodCongrRight fun _ => e2).trans finProdFinEquiv
  (Equiv.prodCongrRight fun _ => e3).trans finProdFinEquiv

/-- **GHR Pointwise Small-Weight Linear Approximation (`ltf_pointwise_small_weight_approx`):**
for every real threshold gate `g : RealLTF n` and accuracy parameter `T ≥ 1`, letting
`m = ghrBitWidth n (murogaBitBound n)` and `E = ghrErrorBound n m`, there exist
`M = ghrApproxBlockSize n m T` small-weight integer threshold gates `hs : Fin M → LTFGate n` and
signs `σ : Fin M → Int` (`σ j ∈ {-1, 1}`) such that:
1. every `ltfMaxWeight (hs j) ≤ (4 * n + 5) * (n + 2) * (2 * (T + 2 * n + 9) ^ 2) + 3 * n + 6`,
2. for every `x : BoolVec n`,
   `T * bitInt (g.eval x) ≤ ∑ j, σ j * bitInt ((hs j).eval x) ≤ T * bitInt (g.eval x) + E`. -/
theorem ltf_pointwise_small_weight_approx {n : Nat} (g : RealLTF n) (T : Nat) :
    let m := ghrBitWidth n (murogaBitBound n)
    let M := ghrApproxBlockSize n m T
    ∃ (hs : Fin M → LTFGate n) (σ : Fin M → Int),
      (∀ j, σ j = 1 ∨ σ j = -1) ∧
      (∀ j, ltfMaxWeight (hs j) ≤
        (4 * n + 5) * (n + 2) * (2 * (T + 2 * n + 9) ^ 2) + 3 * n + 6) ∧
      (∀ x : BoolVec n,
        (T : Int) * bitInt (g.eval x) ≤ (∑ j : Fin M, σ j * bitInt ((hs j).eval x)) ∧
        (∑ j : Fin M, σ j * bitInt ((hs j).eval x)) ≤
          (T : Int) * bitInt (g.eval x) + (ghrErrorBound n m : Int)) := by
  intro m M
  obtain ⟨gInt, hgW, hgev⟩ := muroga_weight_bound_two_pow g
  obtain ⟨ps, hinj, hps⟩ := exists_distinct_primes_gt_bound (2 * n + 1) T
  let e := ghrApproxIndexEquiv n m T
  let hs : Fin M → LTFGate n := fun j =>
    let ⟨t, k, c, r, isHi⟩ := e.symm j
    if isHi then packedGateHi gInt m k.val (ps t) c.val r.val
    else packedGateLo gInt m k.val (ps t) c.val r.val
  let σ : Fin M → Int := fun j =>
    let ⟨_, _, _, _, isHi⟩ := e.symm j
    if isHi then -1 else 1
  refine ⟨hs, σ, ?_, ?_, ?_⟩
  · intro j
    dsimp only [σ]
    split_ifs <;> simp
  · intro j
    dsimp only [hs]
    rcases e.symm j with ⟨t, k, c, r, isHi⟩
    have hpt := hps t
    have hpb := packedGate_maxWeight_le gInt m k.val (ps t) c.val r.val
      (by omega : n < ps t) (Nat.lt_succ_iff.mp c.isLt) (Nat.lt_succ_iff.mp r.isLt)
    have hps_le : ps t ≤ 2 * (T + 2 * n + 9) ^ 2 := by
      have : T + (2 * n + 1) + 8 = T + 2 * n + 9 := by omega
      rw [← this]
      exact hpt.2.2
    have hmul : (4 * n + 5) * (n + 2) * ps t ≤
        (4 * n + 5) * (n + 2) * (2 * (T + 2 * n + 9) ^ 2) :=
      Nat.mul_le_mul_left _ hps_le
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact le_trans hpb.1 (by omega)
    · exact le_trans hpb.2 (by omega)
  · intro x
    have hsum_eq :
        (∑ j : Fin M, σ j * bitInt ((hs j).eval x)) =
        ∑ t : Fin T, primeCarrySum gInt m (ps t) x := by
      rw [← Fintype.sum_equiv e (fun idx => σ (e idx) * bitInt ((hs (e idx)).eval x))
        (fun j => σ j * bitInt ((hs j).eval x)) (fun _ => rfl)]
      simp only [hs, σ, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold primeCarrySum
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← sum_r_packedGate_diff gInt m k.val (ps t) c.val (hps t).2.1
        (Nat.lt_succ_iff.mp c.isLt) x]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_bool]
      simp [sub_eq_add_neg, add_comm]
    rw [hsum_eq, ← hgev x]
    exact sum_primeCarrySum_bounds gInt hgW ps hinj (fun t => ⟨(hps t).1, (hps t).2.1⟩) x

/-! ## Section 4: GHR Theorems 3 & 4 (`LT_1 ⊆ \widehat{LT}_2` and `\widehat{LT}_1 ∘ LT_1 ⊆ \widehat{LT}_2`) -/

/-- Explicit polynomial-bound helper for `ghrBitWidth n (murogaBitBound n) ≤ (n + 2)^2`. -/
theorem ghrBitWidth_muroga_le (n : Nat) :
    ghrBitWidth n (murogaBitBound n) ≤ 4 * (n + 2) ^ 2 := by
  unfold ghrBitWidth murogaBitBound
  have hlog : Nat.log 2 (n + 1) ≤ n + 1 := Nat.log_le_self 2 (n + 1)
  have h1 : (n + 1) * (Nat.log 2 (n + 1) + 1) ≤ (n + 1) * (n + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : ((n + 1) * (Nat.log 2 (n + 1) + 1) + 1) / 2 ≤ (n + 1) * (n + 2) := by omega
  nlinarith

/-- Explicit polynomial bound for `ghrErrorBound n (ghrBitWidth n (murogaBitBound n))`. -/
theorem ghrErrorBound_muroga_le (n : Nat) :
    ghrErrorBound n (ghrBitWidth n (murogaBitBound n)) ≤ 80 * (n + 2) ^ 5 := by
  set m := ghrBitWidth n (murogaBitBound n)
  have hm : m ≤ 4 * (n + 2) ^ 2 := ghrBitWidth_muroga_le n
  have hlog : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
  have hdiv : ghrDivisorBound n m ≤ 5 * (n + 2) ^ 2 := by
    unfold ghrDivisorBound
    nlinarith
  unfold ghrErrorBound
  calc m * (n + 1) * ghrDivisorBound n m
      ≤ (4 * (n + 2) ^ 2) * (n + 2) * (5 * (n + 2) ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm (by omega)) hdiv
    _ = 20 * (n + 2) ^ 5 := by ring
    _ ≤ 80 * (n + 2) ^ 5 := by nlinarith [Nat.one_le_pow 5 (n + 2) (by omega)]

/-- Explicit size bound function for GHR Theorem 4 collapsing `top : LTFGate s` over `s` gates
in `RealLTF n` with `W = ltfMaxWeight top`. -/
def ghrCollapseSizeBound (n s W : Nat) : Nat :=
  s * (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) * (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2 + 1

/-- Explicit weight bound function for GHR Theorem 4 collapsing `top : LTFGate s` over `s` gates
in `RealLTF n` with `W = ltfMaxWeight top`. -/
def ghrCollapseWeightBound (n s W : Nat) : Nat :=
  let Tmax := 2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1
  (4 * n + 5) * (n + 2) * (2 * (Tmax + 2 * n + 9) ^ 2) + 3 * n + 6 +
    Tmax * (W + 1) + (s * W + 1) * 80 * (n + 2) ^ 5

/-- **GHR Theorem 4 (Key Collapse Lemma, Circuit Form: `\widehat{LT}_1 ∘ LT_1 ⊆ \widehat{LT}_2`):**
any integer-weighted threshold gate `top : LTFGate s` fed by `s` arbitrary real-weighted
threshold gates `bottom : Fin s → RealLTF n` is computed identically by a depth-2 integer
threshold circuit `C : IntThreshCircuit n 1` (and hence an exact-depth `UnweightedMajCircuit n 1`)
with size `≤ ghrCollapseSizeBound n s (ltfMaxWeight top)` and maximum weight
`≤ ghrCollapseWeightBound n s (ltfMaxWeight top)` (both explicit polynomials in `n, s, W`). -/
theorem ghr_theorem4_circuit {n s : Nat} (top : LTFGate s) (bottom : Fin s → RealLTF n) :
    ∃ C : IntThreshCircuit n 1,
      (∀ x : BoolVec n, C.eval x = top.eval (fun a => (bottom a).eval x)) ∧
      C.size ≤ ghrCollapseSizeBound n s (ltfMaxWeight top) ∧
      C.maxWeight ≤ ghrCollapseWeightBound n s (ltfMaxWeight top) := by
  classical
  let W : Nat := ltfMaxWeight top
  let Wsum : Nat := top.weightSum
  have hWsum_le : Wsum ≤ s * W := by
    dsimp only [Wsum, W]
    rw [ltfGate_weightSum_eq_sum]
    calc ∑ a : Fin s, (top.weights a).natAbs
        ≤ ∑ _a : Fin s, ltfMaxWeight top :=
          Finset.sum_le_sum fun a _ => ltf_weight_natAbs_le_maxWeight top a
      _ = s * ltfMaxWeight top := by simp
  let m : Nat := ghrBitWidth n (murogaBitBound n)
  let E : Nat := ghrErrorBound n m
  let Wcap : Nat := s * W + 1
  let T : Nat := 2 * Wcap * E + 1
  let M : Nat := ghrApproxBlockSize n m T
  have happrox : ∀ a : Fin s,
      ∃ (hs : Fin M → LTFGate n) (σ : Fin M → Int),
        (∀ j, σ j = 1 ∨ σ j = -1) ∧
        (∀ j, ltfMaxWeight (hs j) ≤
          (4 * n + 5) * (n + 2) * (2 * (T + 2 * n + 9) ^ 2) + 3 * n + 6) ∧
        (∀ x : BoolVec n,
          (T : Int) * bitInt ((bottom a).eval x) ≤ (∑ j : Fin M, σ j * bitInt ((hs j).eval x)) ∧
          (∑ j : Fin M, σ j * bitInt ((hs j).eval x)) ≤
            (T : Int) * bitInt ((bottom a).eval x) + (E : Int)) :=
    fun a => ltf_pointwise_small_weight_approx (bottom a) T
  choose hs σ hσ hhsW hsumB using happrox
  let eFlat : Fin s × Fin M ≃ Fin (s * M) := finProdFinEquiv
  let layer1 : Fin (s * M) → LTFGate n := fun idx =>
    let ⟨a, j⟩ := eFlat.symm idx
    hs a j
  let baseC : LayeredIntTC n 1 (n + s * M) :=
    LayeredIntTC.addLayer LayeredIntTC.inputs (s * M) layer1
  let topC : LTFGate (n + s * M) :=
    { weights := fun wire =>
        if h : wire.val < n then 0
        else
          let idx : Fin (s * M) := ⟨wire.val - n, by omega⟩
          let ⟨a, j⟩ := eFlat.symm idx
          top.weights a * σ a j
      threshold := (T : Int) * top.threshold - ((Wcap * E : Nat) : Int) }
  let C : IntThreshCircuit n 1 := ⟨n + s * M, baseC, topC⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x
    have htopSum :
        topC.weightedSum (baseC.evalWires x) =
        ∑ a : Fin s, top.weights a * (∑ j : Fin M, σ a j * bitInt ((hs a j).eval x)) := by
      rw [ltfGate_weightedSum_eq_sum]
      rw [Fin.sum_univ_add]
      have hleft : (∑ i : Fin n,
          topC.weights (Fin.castAdd (s * M) i) * bitInt (baseC.evalWires x (Fin.castAdd (s * M) i))) =
          0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [topC, i.isLt]
      rw [hleft, zero_add]
      have hright :
          (∑ idx : Fin (s * M),
            topC.weights (Fin.natAdd n idx) * bitInt (baseC.evalWires x (Fin.natAdd n idx))) =
          ∑ idx : Fin (s * M),
            (let ⟨a, j⟩ := eFlat.symm idx; top.weights a * σ a j * bitInt ((hs a j).eval x)) := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hge : ¬ (n + idx.val < n) := by omega
        have hsub : n + idx.val - n = idx.val := by omega
        have hidx : (⟨n + idx.val - n, by omega⟩ : Fin (s * M)) = idx := Fin.ext hsub
        have hw : topC.weights (Fin.natAdd n idx) =
            (let ⟨a, j⟩ := eFlat.symm idx; top.weights a * σ a j) := by
          unfold topC
          simp only [Fin.val_natAdd, hge, ↓reduceDIte, hidx]
        have hev : baseC.evalWires x (Fin.natAdd n idx) = (layer1 idx).eval x := by
          simp [baseC, LayeredIntTC.evalWires, appendBoolVec, hge]
        rw [hw, hev]
      rw [hright]
      rw [← Fintype.sum_equiv eFlat
        (fun p => top.weights p.1 * σ p.1 p.2 * bitInt ((hs p.1 p.2).eval x))
        (fun idx => let ⟨a, j⟩ := eFlat.symm idx; top.weights a * σ a j * bitInt ((hs a j).eval x))
        (fun p => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    let err : Int :=
      ∑ a : Fin s, top.weights a *
        ((∑ j : Fin M, σ a j * bitInt ((hs a j).eval x)) - (T : Int) * bitInt ((bottom a).eval x))
    have hdecomp :
        topC.weightedSum (baseC.evalWires x) =
          (T : Int) * top.weightedSum (fun a => (bottom a).eval x) + err := by
      rw [htopSum, ltfGate_weightedSum_eq_sum, Finset.mul_sum]
      dsimp only [err]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have herr_abs : -((Wsum * E : Nat) : Int) ≤ err ∧ err ≤ ((Wsum * E : Nat) : Int) := by
      have hterm : ∀ a : Fin s,
          -((top.weights a).natAbs : Int) * (E : Int) ≤
            top.weights a * ((∑ j : Fin M, σ a j * bitInt ((hs a j).eval x)) -
              (T : Int) * bitInt ((bottom a).eval x)) ∧
          top.weights a * ((∑ j : Fin M, σ a j * bitInt ((hs a j).eval x)) -
              (T : Int) * bitInt ((bottom a).eval x)) ≤
            ((top.weights a).natAbs : Int) * (E : Int) := by
        intro a
        have hb := hsumB a x
        set δ : Int := (∑ j : Fin M, σ a j * bitInt ((hs a j).eval x)) -
          (T : Int) * bitInt ((bottom a).eval x)
        have hδ0 : 0 ≤ δ := by omega
        have hδE : δ ≤ (E : Int) := by omega
        by_cases hw : 0 ≤ top.weights a
        · have habs : ((top.weights a).natAbs : Int) = top.weights a := Int.natAbs_of_nonneg hw
          rw [habs]
          exact ⟨by nlinarith, by nlinarith⟩
        · have habs : ((top.weights a).natAbs : Int) = -top.weights a := by omega
          rw [habs]
          exact ⟨by nlinarith, by nlinarith⟩
      have hWsum_eq : ((Wsum * E : Nat) : Int) =
          ∑ a : Fin s, ((top.weights a).natAbs : Int) * (E : Int) := by
        dsimp only [Wsum]
        rw [ltfGate_weightSum_eq_sum]
        push_cast
        rw [Finset.sum_mul]
      constructor
      · rw [hWsum_eq, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun a _ => by
          have := (hterm a).1; linarith
      · rw [hWsum_eq]
        exact Finset.sum_le_sum fun a _ => (hterm a).2
    have hWE_le : ((Wsum * E : Nat) : Int) ≤ ((Wcap * E : Nat) : Int) := by
      exact_mod_cast (Nat.mul_le_mul_right E (show Wsum ≤ Wcap by omega))
    unfold IntThreshCircuit.eval LTFGate.eval
    dsimp only [C]
    rw [hdecomp]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    dsimp only [topC]
    have hTdef : (T : Int) = 2 * ((Wcap * E : Nat) : Int) + 1 := by
      dsimp only [T]; push_cast; ring
    constructor
    · intro hge
      by_contra hlt
      have hle : top.weightedSum (fun a => (bottom a).eval x) ≤ top.threshold - 1 := by omega
      have hTpos : (0 : Int) < (T : Int) := by omega
      have hmul : (T : Int) * top.weightedSum (fun a => (bottom a).eval x) ≤
          (T : Int) * (top.threshold - 1) := by nlinarith
      linarith
    · intro hge
      have hTpos : (0 : Int) < (T : Int) := by omega
      have hmul : (T : Int) * top.threshold ≤
          (T : Int) * top.weightedSum (fun a => (bottom a).eval x) := by nlinarith
      linarith
  · have hm : m ≤ 4 * (n + 2) ^ 2 := ghrBitWidth_muroga_le n
    have hE : E ≤ 80 * (n + 2) ^ 5 := ghrErrorBound_muroga_le n
    have hT : T ≤ 2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1 := by
      dsimp only [T, Wcap]
      have : 2 * (s * W + 1) * E ≤ 2 * (s * W + 1) * (80 * (n + 2) ^ 5) :=
        Nat.mul_le_mul_left _ hE
      linarith
    have hsz : C.size = s * M + 1 := by
      simp [C, IntThreshCircuit.size, baseC, LayeredIntTC.gateCount]
    rw [hsz]
    unfold ghrCollapseSizeBound
    dsimp only [M, ghrApproxBlockSize]
    have hM_le : T * (m * ((n + 1) * ((n + 1) * 2))) ≤
        (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) * (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2 := by
      calc T * (m * ((n + 1) * ((n + 1) * 2)))
          ≤ (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) *
              ((4 * (n + 2) ^ 2) * ((n + 1) * ((n + 1) * 2))) :=
            Nat.mul_le_mul hT (Nat.mul_le_mul_right _ hm)
        _ = (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) *
              (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2 := by ring
    calc s * (T * (m * ((n + 1) * ((n + 1) * 2)))) + 1
        ≤ s * ((2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) *
            (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left s hM_le) 1
      _ = s * (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) *
            (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2 + 1 := by ring
  · have hE : E ≤ 80 * (n + 2) ^ 5 := ghrErrorBound_muroga_le n
    let Tmax := 2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1
    have hT : T ≤ Tmax := by
      dsimp only [T, Tmax, Wcap]
      have : 2 * (s * W + 1) * E ≤ 2 * (s * W + 1) * (80 * (n + 2) ^ 5) :=
        Nat.mul_le_mul_left _ hE
      linarith
    have hbaseW : baseC.maxWeight ≤ ghrCollapseWeightBound n s W := by
      simp only [baseC, LayeredIntTC.maxWeight, Nat.zero_max]
      refine Finset.sup_le fun idx _ => ?_
      dsimp only [layer1]
      rcases eFlat.symm idx with ⟨a, j⟩
      have h1 := hhsW a j
      have hsq : (T + 2 * n + 9) ^ 2 ≤ (Tmax + 2 * n + 9) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h2 : (4 * n + 5) * (n + 2) * (2 * (T + 2 * n + 9) ^ 2) ≤
          (4 * n + 5) * (n + 2) * (2 * (Tmax + 2 * n + 9) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hsq)
      unfold ghrCollapseWeightBound
      dsimp only [Tmax] at h2 ⊢
      omega
    have htopW : ltfMaxWeight topC ≤ ghrCollapseWeightBound n s W := by
      rw [ltfMaxWeight_le_iff]
      constructor
      · intro wire
        unfold topC
        dsimp only
        split_ifs with hlt
        · simp
        · rcases eFlat.symm ⟨wire.val - n, by omega⟩ with ⟨a, j⟩
          have hσ1 : (σ a j).natAbs = 1 := by
            rcases hσ a j with h1 | h1 <;> simp [h1]
          rw [Int.natAbs_mul, hσ1, mul_one]
          have hwa : (top.weights a).natAbs ≤ W := ltf_weight_natAbs_le_maxWeight top a
          have hTmax1 : 1 ≤ Tmax := by dsimp only [Tmax]; omega
          have hle1 : W ≤ Tmax * (W + 1) := by
            calc W ≤ 1 * (W + 1) := by omega
              _ ≤ Tmax * (W + 1) := Nat.mul_le_mul_right _ hTmax1
          unfold ghrCollapseWeightBound
          dsimp only [Tmax] at hle1 ⊢
          omega
      · unfold topC
        dsimp only
        have htri := Int.natAbs_sub_le ((T : Int) * top.threshold) ((Wcap * E : Nat) : Int)
        have hmul1 : ((T : Int) * top.threshold).natAbs = T * top.threshold.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hth : top.threshold.natAbs ≤ W := ltf_threshold_natAbs_le_maxWeight top
        have h1 : T * top.threshold.natAbs ≤ Tmax * (W + 1) :=
          Nat.mul_le_mul hT (by omega)
        have h2 : (((Wcap * E : Nat) : Int)).natAbs ≤ (s * W + 1) * 80 * (n + 2) ^ 5 := by
          rw [Int.natAbs_natCast]
          dsimp only [Wcap]
          calc (s * W + 1) * E ≤ (s * W + 1) * (80 * (n + 2) ^ 5) := Nat.mul_le_mul_left _ hE
            _ = (s * W + 1) * 80 * (n + 2) ^ 5 := by ring
        unfold ghrCollapseWeightBound
        dsimp only [Tmax] at h1 ⊢
        omega
    unfold IntThreshCircuit.maxWeight
    exact max_le hbaseW htopW

/-- **GHR Theorem 3 (Circuit Form: `LT_1 ⊆ \widehat{LT}_2`):**
every arbitrary real-weighted linear threshold gate `g : RealLTF n` is computed identically by
a depth-2 polynomial-weight threshold circuit `C : IntThreshCircuit n 1` with size
`≤ ghrCollapseSizeBound n 1 1` and max weight `≤ ghrCollapseWeightBound n 1 1`. -/
theorem ghr_theorem3_circuit {n : Nat} (g : RealLTF n) :
    ∃ C : IntThreshCircuit n 1,
      (∀ x : BoolVec n, C.eval x = g.eval x) ∧
      C.size ≤ ghrCollapseSizeBound n 1 1 ∧
      C.maxWeight ≤ ghrCollapseWeightBound n 1 1 := by
  let idGate : LTFGate 1 := ⟨fun _ => 1, 1⟩
  have hidW : ltfMaxWeight idGate = 1 := by
    apply le_antisymm
    · exact (ltfMaxWeight_le_iff idGate 1).mpr ⟨fun _ => by simp [idGate], by simp [idGate]⟩
    · exact ltf_threshold_natAbs_le_maxWeight idGate
  obtain ⟨C, hev, hsz, hW⟩ := ghr_theorem4_circuit idGate (fun _ : Fin 1 => g)
  rw [hidW] at hsz hW
  refine ⟨C, fun x => ?_, hsz, hW⟩
  rw [hev x]
  unfold LTFGate.eval idGate
  rw [ltfGate_weightedSum_eq_sum]
  cases g.eval x <;> decide

/-- Polynomial upper bound on `ghrCollapseSizeBound n s W` in terms of `n`, `s`, `W`. -/
theorem ghrCollapseSizeBound_le (n s W : Nat) :
    ghrCollapseSizeBound n s W ≤ 2000 * (s + 1) ^ 2 * (W + 1) * (n + 2) ^ 9 := by
  unfold ghrCollapseSizeBound
  have hsw : s * W + 1 ≤ (s + 1) * (W + 1) := by nlinarith
  have hp5 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hbase5 : 1 ≤ (s + 1) * (W + 1) * (n + 2) ^ 5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos W)) hp5
  have h1 : 2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1 ≤
      200 * (s + 1) * (W + 1) * (n + 2) ^ 5 := by
    have ha : 160 * (s * W + 1) * (n + 2) ^ 5 ≤ 160 * ((s + 1) * (W + 1)) * (n + 2) ^ 5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 160 hsw)
    calc 2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1
        = 160 * (s * W + 1) * (n + 2) ^ 5 + 1 := by ring
      _ ≤ 160 * ((s + 1) * (W + 1)) * (n + 2) ^ 5 + (s + 1) * (W + 1) * (n + 2) ^ 5 :=
          Nat.add_le_add ha hbase5
      _ = 161 * ((s + 1) * (W + 1) * (n + 2) ^ 5) := by ring
      _ ≤ 200 * ((s + 1) * (W + 1) * (n + 2) ^ 5) := Nat.mul_le_mul_right _ (by decide)
      _ = 200 * (s + 1) * (W + 1) * (n + 2) ^ 5 := by ring
  have h2 : s * (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) ≤
      200 * (s + 1) ^ 2 * (W + 1) * (n + 2) ^ 5 := by
    calc s * (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1)
        ≤ (s + 1) * (200 * (s + 1) * (W + 1) * (n + 2) ^ 5) := Nat.mul_le_mul (by omega) h1
      _ = 200 * (s + 1) ^ 2 * (W + 1) * (n + 2) ^ 5 := by ring
  have h3 : (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2 ≤ 8 * (n + 2) ^ 4 := by
    have hnn : (n + 1) * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
    calc (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2
        = 8 * (n + 2) ^ 2 * ((n + 1) * (n + 1)) := by ring
      _ ≤ 8 * (n + 2) ^ 2 * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hnn
      _ = 8 * (n + 2) ^ 4 := by ring
  have hp9 : 1 ≤ (s + 1) ^ 2 * (W + 1) * (n + 2) ^ 9 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos s)) (Nat.succ_pos W))
      (Nat.pow_pos (by omega))
  calc s * (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1) * (4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2 + 1
      = (s * (2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1)) *
          ((4 * (n + 2) ^ 2) * (n + 1) * (n + 1) * 2) + 1 := by ring
    _ ≤ (200 * (s + 1) ^ 2 * (W + 1) * (n + 2) ^ 5) * (8 * (n + 2) ^ 4) +
          (s + 1) ^ 2 * (W + 1) * (n + 2) ^ 9 :=
        Nat.add_le_add (Nat.mul_le_mul h2 h3) hp9
    _ = 1601 * ((s + 1) ^ 2 * (W + 1) * (n + 2) ^ 9) := by ring
    _ ≤ 2000 * ((s + 1) ^ 2 * (W + 1) * (n + 2) ^ 9) := Nat.mul_le_mul_right _ (by decide)
    _ = 2000 * (s + 1) ^ 2 * (W + 1) * (n + 2) ^ 9 := by ring

/-- Polynomial upper bound on `ghrCollapseWeightBound n s W` in terms of `n`, `s`, `W`. -/
theorem ghrCollapseWeightBound_le (n s W : Nat) :
    ghrCollapseWeightBound n s W ≤ 1000000 * (s + 1) ^ 2 * (W + 1) ^ 2 * (n + 2) ^ 12 := by
  unfold ghrCollapseWeightBound
  set Tmax := 2 * (s * W + 1) * 80 * (n + 2) ^ 5 + 1
  set B5 := (s + 1) * (W + 1) * (n + 2) ^ 5
  set B12 := (s + 1) ^ 2 * (W + 1) ^ 2 * (n + 2) ^ 12
  have hsw : s * W + 1 ≤ (s + 1) * (W + 1) := by nlinarith
  have hB5_pos : 1 ≤ B5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos W)) (Nat.pow_pos (by omega))
  have hB12_pos : 1 ≤ B12 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos s)) (Nat.pow_pos (Nat.succ_pos W)))
      (Nat.pow_pos (by omega))
  have hTmax : Tmax ≤ 161 * B5 := by
    have ha : 160 * (s * W + 1) * (n + 2) ^ 5 ≤ 160 * ((s + 1) * (W + 1)) * (n + 2) ^ 5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 160 hsw)
    calc Tmax = 160 * (s * W + 1) * (n + 2) ^ 5 + 1 := by dsimp only [Tmax]; ring
      _ ≤ 160 * ((s + 1) * (W + 1)) * (n + 2) ^ 5 + B5 := Nat.add_le_add ha hB5_pos
      _ = 161 * B5 := by dsimp only [B5]; ring
  have hn_le_B5 : n + 2 ≤ B5 := by
    have h1 : n + 2 ≤ (n + 2) ^ 5 := Nat.le_self_pow (by decide : 5 ≠ 0) (n + 2)
    have h2 : 1 ≤ (s + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos W)
    calc n + 2 = 1 * (n + 2) := (Nat.one_mul _).symm
      _ ≤ ((s + 1) * (W + 1)) * (n + 2) ^ 5 := Nat.mul_le_mul h2 h1
      _ = B5 := rfl
  have hTplus : Tmax + 2 * n + 9 ≤ 170 * B5 := by
    have h2n9 : 2 * n + 9 ≤ 9 * B5 := by omega
    omega
  have hTsq : (Tmax + 2 * n + 9) ^ 2 ≤ 28900 * (s + 1) ^ 2 * (W + 1) ^ 2 * (n + 2) ^ 10 := by
    calc (Tmax + 2 * n + 9) ^ 2
        ≤ (170 * B5) ^ 2 := Nat.pow_le_pow_left hTplus 2
      _ = 28900 * (s + 1) ^ 2 * (W + 1) ^ 2 * (n + 2) ^ 10 := by dsimp only [B5]; ring
  have h4n : (4 * n + 5) * (n + 2) ≤ 4 * (n + 2) ^ 2 := by nlinarith
  have hterm1 : (4 * n + 5) * (n + 2) * (2 * (Tmax + 2 * n + 9) ^ 2) ≤ 231200 * B12 := by
    calc (4 * n + 5) * (n + 2) * (2 * (Tmax + 2 * n + 9) ^ 2)
        ≤ (4 * (n + 2) ^ 2) * (2 * (28900 * (s + 1) ^ 2 * (W + 1) ^ 2 * (n + 2) ^ 10)) :=
          Nat.mul_le_mul h4n (Nat.mul_le_mul_left 2 hTsq)
      _ = 231200 * B12 := by dsimp only [B12]; ring
  have hpow5_12 : (n + 2) ^ 5 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB5_le_B12 : B5 ≤ B12 := by
    have hs2 : s + 1 ≤ (s + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (s + 1)
    have hw2 : W + 1 ≤ (W + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (W + 1)
    exact Nat.mul_le_mul (Nat.mul_le_mul hs2 hw2) hpow5_12
  have hterm2 : 3 * n + 6 ≤ 3 * B12 := by
    have : n + 2 ≤ B12 := le_trans hn_le_B5 hB5_le_B12
    omega
  have hterm3 : Tmax * (W + 1) ≤ 161 * B12 := by
    have hs2 : s + 1 ≤ (s + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (s + 1)
    calc Tmax * (W + 1)
        ≤ (161 * B5) * (W + 1) := Nat.mul_le_mul_right _ hTmax
      _ = 161 * ((s + 1) * (W + 1) ^ 2 * (n + 2) ^ 5) := by dsimp only [B5]; ring
      _ ≤ 161 * ((s + 1) ^ 2 * (W + 1) ^ 2 * (n + 2) ^ 12) :=
          Nat.mul_le_mul_left 161 (Nat.mul_le_mul (Nat.mul_le_mul_right _ hs2) hpow5_12)
      _ = 161 * B12 := rfl
  have hterm4 : (s * W + 1) * 80 * (n + 2) ^ 5 ≤ 80 * B12 := by
    calc (s * W + 1) * 80 * (n + 2) ^ 5
        = 80 * ((s * W + 1) * (n + 2) ^ 5) := by ring
      _ ≤ 80 * B5 := Nat.mul_le_mul_left 80 (Nat.mul_le_mul_right _ hsw)
      _ ≤ 80 * B12 := Nat.mul_le_mul_left 80 hB5_le_B12
  have hgoal : 1000000 * (s + 1) ^ 2 * (W + 1) ^ 2 * (n + 2) ^ 12 = 1000000 * B12 := by
    dsimp only [B12]; ring
  rw [hgoal]
  dsimp only
  omega

/-- **GHR Theorem 3 (Language Form: `LT_1 ⊆ \widehat{LT}_2`):**
every language in `InLT1` lies in both `InHatLTd 1` (depth-2 polynomial-weight threshold
circuits) and `InUnweightedMajDepth 1` (depth-2 polynomial-wire unweighted `MAJ ∘ MAJ`
circuits). -/
theorem lt1_subset_hat_lt2 {L : Word → Bool} (h : InLT1 L) :
    InHatLTd 1 L ∧ InUnweightedMajDepth 1 L := by
  have hhat : InHatLTd 1 L := by
    refine ⟨16000000, 12, fun n => ?_⟩
    obtain ⟨g, hev⟩ := h n
    obtain ⟨C, hCev, hCsz, hCW⟩ := ghr_theorem3_circuit g
    refine ⟨C, ?_, ?_, fun x hx => by rw [hCev, hev x hx]⟩
    · have h1 := le_trans hCsz (ghrCollapseSizeBound_le n 1 1)
      have hpow : (n + 2) ^ 9 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      calc C.size ≤ 2000 * (1 + 1) ^ 2 * (1 + 1) * (n + 2) ^ 9 := h1
        _ = 16000 * (n + 2) ^ 9 := by ring
        _ ≤ 16000000 * (n + 2) ^ 12 := Nat.mul_le_mul (by decide) hpow
    · have h1 := le_trans hCW (ghrCollapseWeightBound_le n 1 1)
      calc C.maxWeight ≤ 1000000 * (1 + 1) ^ 2 * (1 + 1) ^ 2 * (n + 2) ^ 12 := h1
        _ = 16000000 * (n + 2) ^ 12 := by ring
  exact ⟨hhat, inHatLTd_implies_inUnweightedMajDepth hhat⟩

/-- Language class `\widehat{LT}_1 ∘ LT_1`: a polynomial-size, polynomial-weight top threshold
gate fed by polynomially many arbitrary real-weighted `LT_1` gates. -/
def InHatLT1CompLT1 (L : Word → Bool) : Prop :=
  ∃ (A k : Nat), ∀ n : Nat,
    ∃ (s : Nat) (top : LTFGate s) (bottom : Fin s → RealLTF n),
      s ≤ A * (n + 2) ^ k ∧ ltfMaxWeight top ≤ A * (n + 2) ^ k ∧
      ∀ x ∈ wordsOfLen n, top.eval (fun a => (bottom a).eval (wordAssignment x)) = L x

/-- **GHR Theorem 4 (Language Form: `\widehat{LT}_1 ∘ LT_1 ⊆ \widehat{LT}_2`):**
every language computed by a polynomial-weight threshold gate of arbitrary real-weighted `LT_1`
gates collapses to a depth-2 polynomial-weight threshold circuit (`InHatLTd 1`) and to a depth-2
unweighted `MAJ ∘ MAJ` circuit (`InUnweightedMajDepth 1`). -/
theorem hat_lt1_comp_lt1_subset_hat_lt2 {L : Word → Bool} (h : InHatLT1CompLT1 L) :
    InHatLTd 1 L ∧ InUnweightedMajDepth 1 L := by
  obtain ⟨A, k, hcomp⟩ := h
  have hhat : InHatLTd 1 L := by
    refine ⟨1000000 * (A + 1) ^ 4, 4 * k + 12, fun n => ?_⟩
    obtain ⟨s, top, bottom, hs, hW, hev⟩ := hcomp n
    obtain ⟨C, hCev, hCsz, hCW⟩ := ghr_theorem4_circuit top bottom
    set P := (n + 2) ^ k with hPdef
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hs1 : s + 1 ≤ (A + 1) * P := by nlinarith
    have hW1 : ltfMaxWeight top + 1 ≤ (A + 1) * P := by nlinarith
    have hpow4 : P ^ 4 * (n + 2) ^ 12 = (n + 2) ^ (4 * k + 12) := by
      rw [hPdef, Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm k 4]
    refine ⟨C, ?_, ?_, fun x hx => by rw [hCev, hev x hx]⟩
    · have h1 := le_trans hCsz (ghrCollapseSizeBound_le n s (ltfMaxWeight top))
      have hpow9 : (n + 2) ^ 9 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      have hW2 : ltfMaxWeight top + 1 ≤ (A + 1) ^ 2 * P ^ 2 := by
        have hA1 : A + 1 ≤ (A + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (A + 1)
        have hP2 : P ≤ P ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) P
        exact le_trans hW1 (Nat.mul_le_mul hA1 hP2)
      calc C.size ≤ 2000 * (s + 1) ^ 2 * (ltfMaxWeight top + 1) * (n + 2) ^ 9 := h1
        _ ≤ 1000000 * ((A + 1) * P) ^ 2 * ((A + 1) ^ 2 * P ^ 2) * (n + 2) ^ 12 := by
            have hA : 2000 * (s + 1) ^ 2 ≤ 1000000 * ((A + 1) * P) ^ 2 :=
              Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hs1 2)
            exact Nat.mul_le_mul (Nat.mul_le_mul hA hW2) hpow9
        _ = 1000000 * (A + 1) ^ 4 * (P ^ 4 * (n + 2) ^ 12) := by ring
        _ = 1000000 * (A + 1) ^ 4 * (n + 2) ^ (4 * k + 12) := by rw [hpow4]
    · have h1 := le_trans hCW (ghrCollapseWeightBound_le n s (ltfMaxWeight top))
      calc C.maxWeight
          ≤ 1000000 * (s + 1) ^ 2 * (ltfMaxWeight top + 1) ^ 2 * (n + 2) ^ 12 := h1
        _ ≤ 1000000 * ((A + 1) * P) ^ 2 * ((A + 1) * P) ^ 2 * (n + 2) ^ 12 := by
            have hA : (s + 1) ^ 2 ≤ ((A + 1) * P) ^ 2 := Nat.pow_le_pow_left hs1 2
            have hB : (ltfMaxWeight top + 1) ^ 2 ≤ ((A + 1) * P) ^ 2 := Nat.pow_le_pow_left hW1 2
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hB)
        _ = 1000000 * (A + 1) ^ 4 * (P ^ 4 * (n + 2) ^ 12) := by ring
        _ = 1000000 * (A + 1) ^ 4 * (n + 2) ^ (4 * k + 12) := by rw [hpow4]
  exact ⟨hhat, inHatLTd_implies_inUnweightedMajDepth hhat⟩

/-! ## Section 5: Concrete `O(n²)`-Gate Depth-2 Unweighted Majority Witness for `Comparison_n` -/

/-- Elementary factorial lower bound: `2 ^ (j - 1) ≤ j!` for all `j : Nat`. -/
theorem two_pow_pred_le_factorial (j : Nat) : 2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.pow_succ, Nat.factorial_succ]
      have h1 : 2 ^ j * 2 ≤ (j + 1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      have h2 : (j + 1).factorial * 2 ≤ (j + 2) * (j + 1).factorial := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      exact le_trans h1 h2

/-- Elementary binomial growth bound: `(n + 1) ^ n ≤ 3 * n ^ n` for all `n ≥ 1`. -/
theorem succ_pow_le_three_mul_pow {n : Nat} (_hn : 1 ≤ n) : (n + 1) ^ n ≤ 3 * n ^ n := by
  have h2n_pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  suffices h : 2 ^ n * (1 + n) ^ n ≤ 2 ^ n * (3 * n ^ n) by
    rw [add_comm 1 n] at h
    exact Nat.le_of_mul_le_mul_left h h2n_pos
  rw [add_pow, Finset.mul_sum, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero, Nat.cast_id, mul_one]
  have htail :
      (∑ j ∈ Finset.range n, 2 ^ n * (1 ^ (j + 1) * n ^ (n - (j + 1)) * n.choose (j + 1))) ≤
      (∑ j ∈ Finset.range n, 2 ^ (n - j)) * n ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hdesc : n.choose (j + 1) * (j + 1).factorial ≤ n ^ (j + 1) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n (j + 1)
    have h2j : 2 ^ j ≤ (j + 1).factorial := by
      simpa using two_pow_pred_le_factorial (j + 1)
    have hmul1 : 2 ^ j * n.choose (j + 1) ≤ n ^ (j + 1) :=
      le_trans (Nat.mul_le_mul_right _ h2j) (by rw [Nat.mul_comm]; exact hdesc)
    have hpow2 : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt hjn)]
    have hpowN : n ^ (n - (j + 1)) * n ^ (j + 1) = n ^ n := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    calc 2 ^ n * (1 ^ (j + 1) * n ^ (n - (j + 1)) * n.choose (j + 1))
        = 2 ^ (n - j) * (n ^ (n - (j + 1)) * (2 ^ j * n.choose (j + 1))) := by
            rw [hpow2, one_pow, one_mul]; ring
      _ ≤ 2 ^ (n - j) * (n ^ (n - (j + 1)) * n ^ (j + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmul1)
      _ = 2 ^ (n - j) * n ^ n := by rw [hpowN]
  have hgeo : ∑ j ∈ Finset.range n, 2 ^ (n - j) ≤ 2 * 2 ^ n := by
    have hrew : ∑ j ∈ Finset.range n, 2 ^ (n - j) = ∑ i ∈ Finset.range n, 2 ^ (i + 1) := by
      have hrev := Finset.sum_range_reflect (fun i => 2 ^ (i + 1)) n
      rw [← hrev]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      congr 1
      omega
    rw [hrew]
    clear * -
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ 2 n]
      have h1 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
  have htail2 : (∑ j ∈ Finset.range n, 2 ^ (n - j)) * n ^ n ≤ 2 * 2 ^ n * n ^ n :=
    Nat.mul_le_mul_right _ hgeo
  calc (∑ j ∈ Finset.range n, 2 ^ n * (1 ^ (j + 1) * n ^ (n - (j + 1)) * n.choose (j + 1))) +
        2 ^ n * n ^ n
      ≤ 2 * 2 ^ n * n ^ n + 2 ^ n * n ^ n := Nat.add_le_add_right (le_trans htail htail2) _
    _ = 2 ^ n * (3 * n ^ n) := by ring

/-- Elementary Stirling-free upper bound: `n ^ n ≤ 3 ^ n * n!` for all `n : Nat`. -/
theorem nat_pow_self_le_three_pow_mul_factorial (n : Nat) : n ^ n ≤ 3 ^ n * n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hpos : 1 ≤ m + 1 := by omega
      have h1 := succ_pow_le_three_mul_pow hpos
      rw [Nat.pow_succ (m + 2) (m + 1), Nat.pow_succ 3 (m + 1), Nat.factorial_succ (m + 1)]
      calc (m + 2) ^ (m + 1) * (m + 2)
          ≤ (3 * (m + 1) ^ (m + 1)) * (m + 2) := Nat.mul_le_mul_right _ h1
        _ ≤ (3 * (3 ^ (m + 1) * (m + 1).factorial)) * (m + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
        _ = 3 ^ (m + 1) * 3 * ((m + 2) * (m + 1).factorial) := by ring

/-- Binary-comparison characterization via the highest differing bit position:
`binVal y < binVal x` iff there exists `k : Fin n` with `x k = true`, `y k = false`, and
`∀ j > k, x j = y j`. -/
theorem comparisonFn_iff_highest_diff_bit {n : Nat} (x y : BoolVec n) :
    binVal y < binVal x ↔
      ∃ k : Fin n, x k = true ∧ y k = false ∧ ∀ j : Fin n, k.val < j.val → x j = y j := by
  constructor
  · intro hlt
    let D : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
    have hDne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hxy : x = y := by
        funext i
        by_contra hne
        have : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      rw [hxy] at hlt
      exact lt_irrefl _ hlt
    let k := D.max' hDne
    have hk_mem : k ∈ D := Finset.max'_mem D hDne
    have hk_ne : x k ≠ y k := (Finset.mem_filter.mp hk_mem).2
    have habove : ∀ j : Fin n, k.val < j.val → x j = y j := by
      intro j hgt
      by_contra hne
      have hj : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hle : j ≤ k := Finset.le_max' D j hj
      exact not_lt_of_ge hle hgt
    have hxk : x k = true ∧ y k = false := by
      by_contra hnot
      have hfx : x k = false ∧ y k = true := by
        cases hx : x k <;> cases hy : y k <;> simp_all
      have hge : binVal x ≤ binVal y := by
        unfold binVal
        have hsplit : ∀ f : Fin n → Nat,
            (∑ i : Fin n, f i) =
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), f i) + f k +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => k.val < i.val), f i) := by
          intro f
          let sL := Finset.univ.filter (fun i : Fin n => i.val < k.val)
          let sR := Finset.univ.filter (fun i : Fin n => k.val < i.val)
          have hdisj1 : Disjoint sL {k} := by
            rw [Finset.disjoint_singleton_right]
            simp [sL]
          have hdisj2 : Disjoint (sL ∪ {k}) sR := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_union, Finset.mem_singleton, sL, sR, Finset.mem_filter,
              Finset.mem_univ, true_and] at hi1 hi2
            rcases hi1 with h1 | rfl <;> omega
          have hunion : (sL ∪ {k}) ∪ sR = Finset.univ := by
            ext i
            simp only [Finset.mem_union, Finset.mem_singleton, sL, sR, Finset.mem_filter,
              Finset.mem_univ, iff_true, true_and]
            rcases lt_trichotomy i.val k.val with h1 | h2 | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Fin.ext h2))
            · exact Or.inr h3
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
        rw [hsplit (fun i => if x i then 2 ^ i.val else 0),
            hsplit (fun i => if y i then 2 ^ i.val else 0)]
        have hR : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k.val < i.val),
              if x i then 2 ^ i.val else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.val < i.val),
              if y i then 2 ^ i.val else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [habove i (Finset.mem_filter.mp hi).2]
        have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
              if x i then 2 ^ i.val else 0) < 2 ^ k.val := by
          calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
                  if x i then 2 ^ i.val else 0)
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), 2 ^ i.val :=
                Finset.sum_le_sum fun i _ => by cases x i <;> simp
            _ = ∑ i : Fin n, if decide (i.val < k.val) = true then 2 ^ i.val else 0 := by
                rw [← Finset.sum_filter]
                congr 1
                ext i; simp
            _ = binVal (prefixOnes (n := n) k.val) := rfl
            _ = 2 ^ k.val - 1 := binVal_prefixOnes (le_of_lt k.isLt)
            _ < 2 ^ k.val := by have : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow; omega
        rw [hR, hfx.1, hfx.2]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
      omega
    exact ⟨k, hxk.1, hxk.2, habove⟩
  · rintro ⟨k, hxk, hyk, habove⟩
    unfold binVal
    have hsplit : ∀ f : Fin n → Nat,
        (∑ i : Fin n, f i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), f i) + f k +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => k.val < i.val), f i) := by
      intro f
      let sL := Finset.univ.filter (fun i : Fin n => i.val < k.val)
      let sR := Finset.univ.filter (fun i : Fin n => k.val < i.val)
      have hdisj1 : Disjoint sL {k} := by rw [Finset.disjoint_singleton_right]; simp [sL]
      have hdisj2 : Disjoint (sL ∪ {k}) sR := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_union, Finset.mem_singleton, sL, sR, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi1 hi2
        rcases hi1 with h1 | rfl <;> omega
      have hunion : (sL ∪ {k}) ∪ sR = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_singleton, sL, sR, Finset.mem_filter,
          Finset.mem_univ, iff_true, true_and]
        rcases lt_trichotomy i.val k.val with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Fin.ext h2))
        · exact Or.inr h3
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    rw [hsplit (fun i => if x i then 2 ^ i.val else 0),
        hsplit (fun i => if y i then 2 ^ i.val else 0)]
    have hR : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k.val < i.val),
          if x i then 2 ^ i.val else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.val < i.val),
          if y i then 2 ^ i.val else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [habove i (Finset.mem_filter.mp hi).2]
    have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          if y i then 2 ^ i.val else 0) < 2 ^ k.val := by
      calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
              if y i then 2 ^ i.val else 0)
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), 2 ^ i.val :=
            Finset.sum_le_sum fun i _ => by cases y i <;> simp
        _ = ∑ i : Fin n, if decide (i.val < k.val) = true then 2 ^ i.val else 0 := by
            rw [← Finset.sum_filter]
            congr 1
            ext i; simp
        _ = binVal (prefixOnes (n := n) k.val) := rfl
        _ = 2 ^ k.val - 1 := binVal_prefixOnes (le_of_lt k.isLt)
        _ < 2 ^ k.val := by have : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow; omega
    rw [hR, hxk, hyk]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    omega

/-- Linear hash form `∑_{j > k} r_j * (x_j - y_j)` used to test prefix equality `x_{>k} = y_{>k}`
in a depth-2 `Comparison_n` circuit. -/
def cmpHashSum {n p : Nat} (k : Fin n) (r : Fin n → Fin p) (x y : BoolVec n) : Int :=
  ∑ j : Fin n, if k.val < j.val then ((r j).val : Int) * (bitInt (x j) - bitInt (y j)) else 0

/-- Lower-endpoint `LTFGate (2 * n)` testing `4 * cmpHashSum k r x y + (x_k - y_k) ≥ 1`. -/
def cmpGateLo {n p : Nat} (k : Fin n) (r : Fin n → Fin p) : LTFGate (2 * n) where
  weights j :=
    if h : j.val < n then
      if j.val = k.val then 1
      else if k.val < j.val then 4 * ((r ⟨j.val, h⟩).val : Int) else 0
    else
      if j.val - n = k.val then -1
      else if k.val < j.val - n then -4 * ((r ⟨j.val - n, by omega⟩).val : Int) else 0
  threshold := 1

/-- Upper-endpoint `LTFGate (2 * n)` testing `4 * cmpHashSum k r x y + (x_k - y_k) ≥ 2`. -/
def cmpGateHi {n p : Nat} (k : Fin n) (r : Fin n → Fin p) : LTFGate (2 * n) where
  weights := (cmpGateLo k r).weights
  threshold := 2

/-- Exact difference identity: `bitInt (cmpGateLo.eval (x,y)) - bitInt (cmpGateHi.eval (x,y))`
equals `1` iff `cmpHashSum k r x y = 0 ∧ x k = true ∧ y k = false`, and `0` otherwise. -/
theorem cmpGate_diff_eq {n p : Nat} (k : Fin n) (r : Fin n → Fin p) (x y : BoolVec n) :
    bitInt ((cmpGateLo k r).eval (pairVec x y)) -
        bitInt ((cmpGateHi k r).eval (pairVec x y)) =
      if cmpHashSum k r x y = 0 ∧ x k = true ∧ y k = false then 1 else 0 := by
  have hsum :
      (cmpGateLo k r).weightedSum (pairVec x y) =
        4 * cmpHashSum k r x y + (bitInt (x k) - bitInt (y k)) := by
    rw [ltfGate_weightedSum_pairVec, ← Finset.sum_add_distrib]
    unfold cmpHashSum
    rw [Finset.mul_sum]
    have hpt : ∀ i : Fin n,
        (cmpGateLo k r).weights ⟨i.val, by omega⟩ * bitInt (x i) +
          (cmpGateLo k r).weights ⟨n + i.val, by omega⟩ * bitInt (y i) =
        (4 * if k.val < i.val then ((r i).val : Int) * (bitInt (x i) - bitInt (y i)) else 0) +
          if i = k then bitInt (x i) - bitInt (y i) else 0 := by
      intro i
      unfold cmpGateLo
      dsimp only
      have hge : ¬ (n + i.val < n) := by omega
      have hsub : n + i.val - n = i.val := by omega
      simp only [i.isLt, hge, ↓reduceDIte, hsub]
      by_cases hik : i = k
      · subst hik
        simp
        ring
      · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
        by_cases hgt : k.val < i.val
        · simp only [hik, hne, hgt, ↓reduceIte]; ring
        · simp only [hik, hne, hgt, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsumHi : (cmpGateHi k r).weightedSum (pairVec x y) =
      (cmpGateLo k r).weightedSum (pairVec x y) := by
    rw [ltfGate_weightedSum_eq_sum, ltfGate_weightedSum_eq_sum]; rfl
  have hiff :
      (1 ≤ 4 * cmpHashSum k r x y + (bitInt (x k) - bitInt (y k)) ∧
        ¬ (2 ≤ 4 * cmpHashSum k r x y + (bitInt (x k) - bitInt (y k)))) ↔
      (cmpHashSum k r x y = 0 ∧ x k = true ∧ y k = false) := by
    cases hx : x k <;> cases hy : y k <;> simp [bitInt] <;> omega
  have hlo_iff : (cmpGateLo k r).eval (pairVec x y) = true ↔
      1 ≤ 4 * cmpHashSum k r x y + (bitInt (x k) - bitInt (y k)) := by
    unfold LTFGate.eval; rw [decide_eq_true_eq, hsum]; rfl
  have hhi_iff : (cmpGateHi k r).eval (pairVec x y) = true ↔
      2 ≤ 4 * cmpHashSum k r x y + (bitInt (x k) - bitInt (y k)) := by
    unfold LTFGate.eval; rw [decide_eq_true_eq, hsumHi, hsum]; rfl
  cases hlo : (cmpGateLo k r).eval (pairVec x y) <;> cases hhi : (cmpGateHi k r).eval (pairVec x y)
  · have hno : ¬ (cmpHashSum k r x y = 0 ∧ x k = true ∧ y k = false) := by
      intro h; exact Bool.false_ne_true (hlo ▸ hlo_iff.mpr (hiff.mpr h).1)
    simp only [hno, ↓reduceIte, bitInt]; rfl
  · exfalso
    have h2 := hhi_iff.mp hhi
    exact Bool.false_ne_true (hlo ▸ hlo_iff.mpr (by omega))
  · have h1 := hlo_iff.mp hlo
    have h2 : ¬ (2 ≤ 4 * cmpHashSum k r x y + (bitInt (x k) - bitInt (y k))) :=
      fun h => Bool.false_ne_true (hhi ▸ hhi_iff.mpr h)
    have hyes : cmpHashSum k r x y = 0 ∧ x k = true ∧ y k = false := hiff.mp ⟨h1, h2⟩
    simp only [hyes, ↓reduceIte, bitInt]; rfl
  · have h2 := hhi_iff.mp hhi
    have hno : ¬ (cmpHashSum k r x y = 0 ∧ x k = true ∧ y k = false) :=
      fun h => (hiff.mpr h).2 h2
    simp only [hno, ↓reduceIte, bitInt]; rfl

/-- Small-weight bound for `cmpGateLo` and `cmpGateHi`: max weight `≤ 4 * p + 2`. -/
theorem cmpGate_maxWeight_le {n p : Nat} (k : Fin n) (r : Fin n → Fin p) :
    ltfMaxWeight (cmpGateLo k r) ≤ 4 * p + 2 ∧ ltfMaxWeight (cmpGateHi k r) ≤ 4 * p + 2 := by
  have hwt : ∀ j : Fin (2 * n), ((cmpGateLo k r).weights j).natAbs ≤ 4 * p + 2 := by
    intro j
    unfold cmpGateLo
    dsimp only
    split_ifs with h1 h2 h3 h4 h5
    · simp
    · have hlt := (r ⟨j.val, h1⟩).isLt
      have habs : (4 * ((r ⟨j.val, h1⟩).val : Int)).natAbs = 4 * (r ⟨j.val, h1⟩).val := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
      omega
    · simp
    · simp
    · have hlt := (r ⟨j.val - n, by omega⟩).isLt
      have habs : (-4 * ((r ⟨j.val - n, by omega⟩).val : Int)).natAbs =
          4 * (r ⟨j.val - n, by omega⟩).val := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
      omega
    · simp
  exact ⟨(ltfMaxWeight_le_iff _ _).mpr ⟨hwt, by simp [cmpGateLo]⟩,
    (ltfMaxWeight_le_iff _ _).mpr ⟨hwt, by simp [cmpGateHi]⟩⟩

/-- **Single-Coordinate Hash Collision Bound (`card_cmpHashSum_zero_le`):**
if `p` is prime and `x, y` disagree at some bit `j_0 > k`, then at most `p ^ (n - 1)` weight
vectors `r : Fin n → Fin p` satisfy `cmpHashSum k r x y = 0`. -/
theorem card_cmpHashSum_zero_le {n p : Nat} (_hp : p.Prime) (k : Fin n) (x y : BoolVec n)
    (hdiff : ∃ j0 : Fin n, k.val < j0.val ∧ x j0 ≠ y j0) :
    (Finset.univ.filter fun r : Fin n → Fin p => cmpHashSum k r x y = 0).card ≤ p ^ (n - 1) := by
  classical
  obtain ⟨j0, hj0_gt, hj0_ne⟩ := hdiff
  let S := Finset.univ.filter fun r : Fin n → Fin p => cmpHashSum k r x y = 0
  let proj : (Fin n → Fin p) → ({j : Fin n // j ≠ j0} → Fin p) := fun r j => r j.val
  have hinj : Set.InjOn proj (S : Set (Fin n → Fin p)) := by
    intro r1 hr1 r2 hr2 heq
    have h1 : cmpHashSum k r1 x y = 0 := (Finset.mem_filter.mp hr1).2
    have h2 : cmpHashSum k r2 x y = 0 := (Finset.mem_filter.mp hr2).2
    have hother : ∀ j : Fin n, j ≠ j0 → r1 j = r2 j := fun j hj => congrFun heq ⟨j, hj⟩
    have hdiff_sum :
        cmpHashSum k r1 x y - cmpHashSum k r2 x y =
          (((r1 j0).val : Int) - ((r2 j0).val : Int)) * (bitInt (x j0) - bitInt (y j0)) := by
      unfold cmpHashSum
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j0]
      · simp only [hj0_gt, ↓reduceIte]; ring
      · intro j _ hne
        rw [hother j hne]; simp
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    rw [h1, h2, sub_self] at hdiff_sum
    have hbit_ne : bitInt (x j0) - bitInt (y j0) ≠ 0 := by
      cases hx : x j0 <;> cases hy : y j0
      · exact absurd (hx.trans hy.symm) hj0_ne
      · decide
      · decide
      · exact absurd (hx.trans hy.symm) hj0_ne
    have hr_eq : ((r1 j0).val : Int) - ((r2 j0).val : Int) = 0 :=
      (mul_eq_zero.mp hdiff_sum.symm).resolve_right hbit_ne
    funext j
    by_cases hj : j = j0
    · subst hj
      exact Fin.ext (by omega)
    · exact hother j hj
  have hcard_le : S.card ≤ Fintype.card ({j : Fin n // j ≠ j0} → Fin p) := by
    calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({j : Fin n // j ≠ j0} → Fin p)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card ({j : Fin n // j ≠ j0} → Fin p) := Finset.card_univ
  have hcard_sub : Fintype.card {j : Fin n // j ≠ j0} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [Fintype.card_fun, Fintype.card_fin, hcard_sub] at hcard_le
  exact hcard_le

/-- **Concrete `O(n²)`-Gate Depth-2 Witness for `Comparison_n` (`comparison_in_hat_lt2_quadratic`):**
for every `n ≥ 1`, `comparisonFn n` (which requires weights `≥ 2^{n-1}` at depth 1) is computed
by an explicit depth-2 `IntThreshCircuit (2 * n) 1` (and exact-depth `UnweightedMajCircuit`)
with strictly `2 * n ^ 2 + 1` gates and maximum integer weight `≤ 96 * n + 2`. -/
theorem comparison_in_hat_lt2_quadratic {n : Nat} (hn : 1 ≤ n) :
    ∃ C : IntThreshCircuit (2 * n) 1,
      (∀ z : BoolVec (2 * n), C.eval z = comparisonFn n z) ∧
      C.size = 2 * n * n + 1 ∧
      C.maxWeight ≤ 96 * n + 2 := by
  classical
  obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (12 * n) (by omega)
  let Ω := Fin n × Fin n → Fin n → Fin p
  let badAt (x y : BoolVec n) (ω : Ω) : Prop :=
    ¬ (binVal y < binVal x) ∧
      n ≤ (Finset.univ.filter fun kt : Fin n × Fin n =>
        cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false).card
  have hcard_bad_pair : ∀ (x y : BoolVec n),
      (Finset.univ.filter fun ω : Ω => badAt x y ω).card ≤
        (n * n).choose n * p ^ (n * n * n - n) := by
    intro x y
    by_cases hlt : binVal y < binVal x
    · have hempty : (Finset.univ.filter fun ω : Ω => badAt x y ω) = ∅ := by
        ext ω; simp [badAt, hlt]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · let badSet : Finset Ω := Finset.univ.filter fun ω : Ω => badAt x y ω
      let subsets := (Finset.univ : Finset (Fin n × Fin n)).powersetCard n
      have hcov : badSet ⊆ subsets.biUnion fun S =>
          Finset.univ.filter fun ω : Ω =>
            ∀ kt ∈ S, cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false := by
        intro ω hω
        have hba := (Finset.mem_filter.mp hω).2
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hba.2
        rw [Finset.mem_biUnion]
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ ω, fun kt hkt => (Finset.mem_filter.mp (hS_sub hkt)).2⟩
      have hperS : ∀ S ∈ subsets,
          (Finset.univ.filter fun ω : Ω =>
            ∀ kt ∈ S, cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false).card ≤
            p ^ (n * n * n - n) := by
        intro S hS
        have hScard : S.card = n := (Finset.mem_powersetCard.mp hS).2
        let F (kt : Fin n × Fin n) : Finset (Fin n → Fin p) :=
          if kt ∈ S then
            Finset.univ.filter fun r =>
              cmpHashSum kt.1 r x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false
          else Finset.univ
        have hfilt_eq :
            (Finset.univ.filter fun ω : Ω =>
              ∀ kt ∈ S, cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false) =
            Fintype.piFinset F := by
          ext ω
          dsimp only [Ω] at ω ⊢
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          simp only [Finset.mem_univ, true_and]
          constructor
          · intro h kt
            by_cases hkt : kt ∈ S
            · simp [F, hkt, h kt hkt]
            · simp [F, hkt]
          · intro h kt hkt
            have := h kt
            simp only [F, hkt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
        rw [hfilt_eq, Fintype.card_piFinset]
        have hfactor : ∀ kt : Fin n × Fin n,
            (F kt).card ≤ if kt ∈ S then p ^ (n - 1) else p ^ n := by
          intro kt
          by_cases hkt : kt ∈ S
          · simp only [F, hkt, ↓reduceIte]
            by_cases hxyk : x kt.1 = true ∧ y kt.1 = false
            · have hdiff : ∃ j0 : Fin n, kt.1.val < j0.val ∧ x j0 ≠ y j0 := by
                by_contra hno
                push Not at hno
                exact hlt ((comparisonFn_iff_highest_diff_bit x y).mpr ⟨kt.1, hxyk.1, hxyk.2, hno⟩)
              have hsub :
                  (Finset.univ.filter fun r : Fin n → Fin p =>
                    cmpHashSum kt.1 r x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false) ⊆
                  (Finset.univ.filter fun r : Fin n → Fin p => cmpHashSum kt.1 r x y = 0) := by
                intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1⟩
              exact le_trans (Finset.card_le_card hsub) (card_cmpHashSum_zero_le hp kt.1 x y hdiff)
            · have hempty :
                  (Finset.univ.filter fun r : Fin n → Fin p =>
                    cmpHashSum kt.1 r x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false) = ∅ := by
                ext r; simp [hxyk]
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
          · simp [F, hkt]
        calc (∏ kt : Fin n × Fin n, (F kt).card)
            ≤ ∏ kt : Fin n × Fin n, (if kt ∈ S then p ^ (n - 1) else p ^ n) :=
              Finset.prod_le_prod fun kt _ => hfactor kt
          _ = (∏ _kt ∈ S, p ^ (n - 1)) * (∏ _kt ∈ Finset.univ \ S, p ^ n) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun kt => kt ∈ S)]
              have h1 : Finset.univ.filter (fun kt => kt ∈ S) = S := by ext kt; simp
              have h2 : Finset.univ.filter (fun kt => kt ∉ S) = Finset.univ \ S := by
                ext kt; simp
              rw [h1, h2]
              congr 1
              · refine Finset.prod_congr rfl fun kt hkt => by simp [hkt]
              · refine Finset.prod_congr rfl fun kt hkt => by
                  have : kt ∉ S := (Finset.mem_sdiff.mp hkt).2
                  simp [this]
          _ = (p ^ (n - 1)) ^ S.card * (p ^ n) ^ (Finset.univ \ S).card := by
              simp [Finset.prod_const]
          _ = p ^ (n * n * n - n) := by
              have hcompl : (Finset.univ \ S).card = n * n - n := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                  Fintype.card_prod, Fintype.card_fin, hScard]
              rw [hScard, hcompl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
              congr 1
              have hnn : n ≤ n * n := Nat.le_mul_self n
              zify [hn, hnn, show n ≤ n * n * n by nlinarith]
              ring
      calc badSet.card
          ≤ (subsets.biUnion fun S => Finset.univ.filter fun ω : Ω =>
              ∀ kt ∈ S, cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ S ∈ subsets, (Finset.univ.filter fun ω : Ω =>
              ∀ kt ∈ S, cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ subsets, p ^ (n * n * n - n) := Finset.sum_le_sum hperS
        _ = subsets.card * p ^ (n * n * n - n) := by simp
        _ = (n * n).choose n * p ^ (n * n * n - n) := by
            simp [subsets, Finset.card_powersetCard]
  have hex_good : ∃ ω : Ω, ∀ x y : BoolVec n, ¬ badAt x y ω := by
    let allBad : Finset Ω := Finset.univ.filter fun ω => ∃ x y : BoolVec n, badAt x y ω
    have hcov : allBad ⊆ (Finset.univ : Finset (BoolVec n × BoolVec n)).biUnion fun xy =>
        Finset.univ.filter fun ω : Ω => badAt xy.1 xy.2 ω := by
      intro ω hω
      obtain ⟨x, y, hxy⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
    have hstrict : (2 ^ (2 * n)) * ((n * n).choose n) < p ^ n := by
      have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
      suffices h : (2 ^ (2 * n)) * ((n * n).choose n) * n.factorial < p ^ n * n.factorial from
        Nat.lt_of_mul_lt_mul_right h
      have hch : (n * n).choose n * n.factorial ≤ (n * n) ^ n := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (n * n) n
      have hst := nat_pow_self_le_three_pow_mul_factorial n
      calc (2 ^ (2 * n)) * ((n * n).choose n) * n.factorial
          = 4 ^ n * ((n * n).choose n * n.factorial) := by
              rw [Nat.pow_mul]; norm_num; ring
        _ ≤ 4 ^ n * (n * n) ^ n := Nat.mul_le_mul_left _ hch
        _ = (4 * n) ^ n * n ^ n := by rw [Nat.mul_pow, Nat.mul_pow]; ring
        _ ≤ (4 * n) ^ n * (3 ^ n * n.factorial) := Nat.mul_le_mul_left _ hst
        _ = (12 * n) ^ n * n.factorial := by
            rw [← mul_assoc, ← Nat.mul_pow]; ring_nf
        _ < p ^ n * n.factorial :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp_gt (by omega)) hfac_pos
    have hcard_lt : allBad.card < Fintype.card Ω := by
      have hΩ : Fintype.card Ω = p ^ (n * n * n) := by
        simp [Ω, Fintype.card_prod, Fintype.card_fin, ← Nat.pow_mul, mul_assoc]
      have hsplitP : p ^ n * p ^ (n * n * n - n) = p ^ (n * n * n) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by nlinarith)]
      calc allBad.card
          ≤ ((Finset.univ : Finset (BoolVec n × BoolVec n)).biUnion fun xy =>
              Finset.univ.filter fun ω : Ω => badAt xy.1 xy.2 ω).card := Finset.card_le_card hcov
        _ ≤ ∑ xy : BoolVec n × BoolVec n,
              (Finset.univ.filter fun ω : Ω => badAt xy.1 xy.2 ω).card := Finset.card_biUnion_le
        _ ≤ ∑ _xy : BoolVec n × BoolVec n, (n * n).choose n * p ^ (n * n * n - n) :=
            Finset.sum_le_sum fun xy _ => hcard_bad_pair xy.1 xy.2
        _ = 2 ^ (2 * n) * ((n * n).choose n) * p ^ (n * n * n - n) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
            rw [← Nat.pow_add, show n + n = 2 * n by omega, ← mul_assoc]
        _ < p ^ n * p ^ (n * n * n - n) :=
            Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos hp.pos)
        _ = Fintype.card Ω := by rw [hsplitP, hΩ]
    have hcompl_ne : (Finset.univ \ allBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset Ω) ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hge := Finset.card_le_card hsub
      rw [Finset.card_univ] at hge
      omega
    obtain ⟨ω, hω⟩ := hcompl_ne
    refine ⟨ω, fun x y hbad => ?_⟩
    exact (Finset.mem_sdiff.mp hω).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, x, y, hbad⟩)
  obtain ⟨ω, hω_good⟩ := hex_good
  let eIdx : (Fin n × Fin n) × Bool ≃ Fin (2 * n * n) :=
    ((Equiv.prodCongr finProdFinEquiv boolEquivFin2).trans finProdFinEquiv).trans
      (Fin.castOrderIso (by ring)).toEquiv
  let layer1 : Fin (2 * n * n) → LTFGate (2 * n) := fun idx =>
    let ⟨kt, isHi⟩ := eIdx.symm idx
    if isHi then cmpGateHi kt.1 (ω kt) else cmpGateLo kt.1 (ω kt)
  let baseC : LayeredIntTC (2 * n) 1 (2 * n + 2 * n * n) :=
    LayeredIntTC.addLayer LayeredIntTC.inputs (2 * n * n) layer1
  let topC : LTFGate (2 * n + 2 * n * n) :=
    { weights := fun wire =>
        if h : wire.val < 2 * n then 0
        else
          let idx : Fin (2 * n * n) := ⟨wire.val - 2 * n, by omega⟩
          if (eIdx.symm idx).2 then -1 else 1
      threshold := (n : Int) }
  let C : IntThreshCircuit (2 * n) 1 := ⟨2 * n + 2 * n * n, baseC, topC⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro z
    let x : BoolVec n := fun i => z ⟨i.val, by omega⟩
    let y : BoolVec n := fun i => z ⟨n + i.val, by omega⟩
    have hz : z = pairVec x y := by
      funext j
      unfold pairVec
      split_ifs with hj
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    rw [hz, comparisonFn_pairVec]
    have hsum :
        topC.weightedSum (baseC.evalWires (pairVec x y)) =
        ((Finset.univ.filter fun kt : Fin n × Fin n =>
          cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false).card : Int) := by
      rw [ltfGate_weightedSum_eq_sum, Fin.sum_univ_add]
      have hleft : (∑ i : Fin (2 * n),
          topC.weights (Fin.castAdd (2 * n * n) i) *
            bitInt (baseC.evalWires (pairVec x y) (Fin.castAdd (2 * n * n) i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [topC, i.isLt]
      rw [hleft, zero_add]
      have hright :
          (∑ idx : Fin (2 * n * n),
            topC.weights (Fin.natAdd (2 * n) idx) *
              bitInt (baseC.evalWires (pairVec x y) (Fin.natAdd (2 * n) idx))) =
          ∑ idx : Fin (2 * n * n),
            (let ⟨kt, isHi⟩ := eIdx.symm idx
             (if isHi then (-1 : Int) else 1) *
               bitInt ((if isHi then cmpGateHi kt.1 (ω kt) else cmpGateLo kt.1 (ω kt)).eval
                 (pairVec x y))) := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hge : ¬ (2 * n + idx.val < 2 * n) := by omega
        have hsub : 2 * n + idx.val - 2 * n = idx.val := by omega
        have hidx : (⟨2 * n + idx.val - 2 * n, by omega⟩ : Fin (2 * n * n)) = idx := Fin.ext hsub
        have hw : topC.weights (Fin.natAdd (2 * n) idx) =
            if (eIdx.symm idx).2 then (-1 : Int) else 1 := by
          unfold topC; simp only [Fin.val_natAdd, hge, ↓reduceDIte, hidx]
        have hev : baseC.evalWires (pairVec x y) (Fin.natAdd (2 * n) idx) =
            (layer1 idx).eval (pairVec x y) := by
          simp [baseC, LayeredIntTC.evalWires, appendBoolVec, hge]
        rw [hw, hev]
      rw [hright]
      rw [← Fintype.sum_equiv eIdx
        (fun p => (if p.2 then (-1 : Int) else 1) *
          bitInt ((if p.2 then cmpGateHi p.1.1 (ω p.1) else cmpGateLo p.1.1 (ω p.1)).eval
            (pairVec x y)))
        (fun idx => let ⟨kt, isHi⟩ := eIdx.symm idx
          (if isHi then (-1 : Int) else 1) *
            bitInt ((if isHi then cmpGateHi kt.1 (ω kt) else cmpGateLo kt.1 (ω kt)).eval
              (pairVec x y)))
        (fun p => by simp)]
      rw [Fintype.sum_prod_type, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun kt _ => ?_
      rw [Fintype.sum_bool]
      have hd := cmpGate_diff_eq kt.1 (ω kt) x y
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
      linarith
    unfold IntThreshCircuit.eval LTFGate.eval
    dsimp only [C]
    rw [hsum]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    dsimp only [topC]
    constructor
    · intro hge
      by_contra hnot
      exact hω_good x y ⟨hnot, by exact_mod_cast hge⟩
    · intro hlt
      obtain ⟨k0, hxk0, hyk0, habove⟩ := (comparisonFn_iff_highest_diff_bit x y).mp hlt
      have hsub :
          (Finset.univ.image fun t : Fin n => (k0, t)) ⊆
          (Finset.univ.filter fun kt : Fin n × Fin n =>
            cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false) := by
        intro kt hkt
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hkt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxk0, hyk0⟩
        unfold cmpHashSum
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hgt
        · rw [habove j hgt, sub_self, mul_zero]
        · rfl
      have hcard_img : (Finset.univ.image fun t : Fin n => (k0, t)).card = n := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_univ,
          Fintype.card_fin]
      have hgeN : n ≤ (Finset.univ.filter fun kt : Fin n × Fin n =>
          cmpHashSum kt.1 (ω kt) x y = 0 ∧ x kt.1 = true ∧ y kt.1 = false).card :=
        le_trans (le_of_eq hcard_img.symm) (Finset.card_le_card hsub)
      exact_mod_cast hgeN
  · simp [C, IntThreshCircuit.size, baseC, LayeredIntTC.gateCount]
  · unfold IntThreshCircuit.maxWeight
    dsimp only [C]
    apply max_le
    · simp only [baseC, LayeredIntTC.maxWeight, Nat.zero_max]
      refine Finset.sup_le fun idx _ => ?_
      dsimp only [layer1]
      rcases eIdx.symm idx with ⟨kt, isHi⟩
      have hb := cmpGate_maxWeight_le kt.1 (ω kt)
      cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact le_trans hb.1 (by omega)
      · exact le_trans hb.2 (by omega)
    · rw [ltfMaxWeight_le_iff]
      refine ⟨fun wire => ?_, by dsimp only [topC]; rw [Int.natAbs_natCast]; omega⟩
      unfold topC
      dsimp only
      split_ifs <;> simp

/-- **`Comparison` Depth-1 vs. Depth-2 Unweighted Majority Witness (`comparisonWord_in_hat_lt2`):**
`comparisonWord` lies outside `\widehat{LT}_1` (exponential `≥ 2^{n-1}` weight barrier at depth 1)
yet lies inside `\widehat{LT}_2` and `UnweightedMajDepth 1` with `O(n²)` gates and `O(n)` weights. -/
theorem comparisonWord_in_hat_lt2 :
    InHatLTd 1 comparisonWord ∧ InUnweightedMajDepth 1 comparisonWord ∧
      ¬ InHatLT1 comparisonWord := by
  have hhat : InHatLTd 1 comparisonWord := by
    refine ⟨97, 2, fun m => ?_⟩
    let n := m / 2
    by_cases hn0 : n = 0
    · let C0 : IntThreshCircuit m 1 :=
        ⟨m + 0, LayeredIntTC.addLayer LayeredIntTC.inputs 0 (fun i => Fin.elim0 i),
          ⟨fun _ => 0, 1⟩⟩
      refine ⟨C0, ?_, ?_, fun x hx => ?_⟩
      · simp only [C0, IntThreshCircuit.size, LayeredIntTC.gateCount]
        have : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · have hmw : C0.maxWeight ≤ 1 := by
          unfold IntThreshCircuit.maxWeight
          dsimp only [C0]
          refine max_le ?_ ((ltfMaxWeight_le_iff _ 1).mpr ⟨fun _ => by simp, by simp⟩)
          simp [LayeredIntTC.maxWeight]
        have : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · have hlen : x.length = m := (mem_wordsOfLen_iff m x).mp hx
        unfold comparisonWord
        rw [hlen]
        have hfalse : comparisonFn n (wordAssignment (m := 2 * n) x) = false := by
          unfold comparisonFn binVal
          have h0 : ∀ f : Fin n → Nat, (∑ i : Fin n, f i) = 0 := fun f => by
            refine Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
          rw [h0, h0]
          decide
        change C0.eval (wordAssignment x) = comparisonFn n (wordAssignment (m := 2 * n) x)
        rw [hfalse]
        unfold IntThreshCircuit.eval LTFGate.eval
        rw [ltfGate_weightedSum_eq_sum]
        simp [C0]
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨C2, hC2ev, hC2sz, hC2W⟩ := comparison_in_hat_lt2_quadratic hn1
      have h2n : 2 * n ≤ m := by omega
      let padGate : LTFGate (2 * n) → LTFGate m := fun g =>
        { weights := fun i => if h : i.val < 2 * n then g.weights ⟨i.val, h⟩ else 0
          threshold := g.threshold }
      have hpad_ev : ∀ (g : LTFGate (2 * n)) (x : BoolVec m),
          (padGate g).eval x = g.eval (fun j : Fin (2 * n) => x ⟨j.val, lt_of_lt_of_le j.isLt h2n⟩) := by
        intro g x
        unfold LTFGate.eval
        have hsum :
            (padGate g).weightedSum x =
              g.weightedSum (fun j : Fin (2 * n) => x ⟨j.val, lt_of_lt_of_le j.isLt h2n⟩) := by
          rw [ltfGate_weightedSum_eq_sum, ltfGate_weightedSum_eq_sum]
          have hL : (∑ i : Fin m, (padGate g).weights i * bitInt (x i)) =
              ∑ i ∈ Finset.range m,
                if hm : i < m then (padGate g).weights ⟨i, hm⟩ * bitInt (x ⟨i, hm⟩) else 0 := by
            rw [← Fin.sum_univ_eq_sum_range (fun i =>
              if hm : i < m then (padGate g).weights ⟨i, hm⟩ * bitInt (x ⟨i, hm⟩) else 0) m]
            refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
          have hR : (∑ j : Fin (2 * n), g.weights j * bitInt (x ⟨j.val, lt_of_lt_of_le j.isLt h2n⟩)) =
              ∑ j ∈ Finset.range (2 * n),
                if h : j < 2 * n then g.weights ⟨j, h⟩ * bitInt (x ⟨j, lt_of_lt_of_le h h2n⟩) else 0 := by
            rw [← Fin.sum_univ_eq_sum_range (fun j =>
              if h : j < 2 * n then g.weights ⟨j, h⟩ * bitInt (x ⟨j, lt_of_lt_of_le h h2n⟩) else 0)
              (2 * n)]
            refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
          rw [hL, hR]
          have hsplit : Finset.range m = Finset.range (2 * n) ∪ Finset.Ico (2 * n) m := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range (2 * n)) (Finset.Ico (2 * n) m) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
          rw [hsplit, Finset.sum_union hdisj]
          have hzero : (∑ i ∈ Finset.Ico (2 * n) m,
              if hm : i < m then (padGate g).weights ⟨i, hm⟩ * bitInt (x ⟨i, hm⟩) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hge : ¬ (i < 2 * n) := by have := (Finset.mem_Ico.mp hi).1; omega
            split_ifs <;> simp [padGate, hge]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi2 : i < 2 * n := Finset.mem_range.mp hi
          have him : i < m := lt_of_lt_of_le hi2 h2n
          simp [padGate, hi2, him]
        rw [hsum]
      have hpad_W : ∀ g : LTFGate (2 * n), ltfMaxWeight (padGate g) ≤ ltfMaxWeight g := by
        intro g
        rw [ltfMaxWeight_le_iff]
        refine ⟨fun i => ?_, ltf_threshold_natAbs_le_maxWeight g⟩
        dsimp only [padGate]
        split_ifs with h
        · exact ltf_weight_natAbs_le_maxWeight g ⟨i.val, h⟩
        · simp
      rcases C2 with ⟨tw2, base2, top2⟩
      cases base2 with
      | addLayer prev w gates =>
        cases prev with
        | inputs =>
          let baseM : LayeredIntTC m 1 (m + w) :=
            LayeredIntTC.addLayer LayeredIntTC.inputs w (fun j => padGate (gates j))
          let topM : LTFGate (m + w) :=
            { weights := fun wire =>
                if h : wire.val < m then
                  if h2 : wire.val < 2 * n then top2.weights ⟨wire.val, by omega⟩ else 0
                else top2.weights ⟨2 * n + (wire.val - m), by omega⟩
              threshold := top2.threshold }
          let CM : IntThreshCircuit m 1 := ⟨m + w, baseM, topM⟩
          have hw_eq : w = 2 * n * n := by
            have : (IntThreshCircuit.mk (2 * n + w)
                (LayeredIntTC.addLayer LayeredIntTC.inputs w gates) top2).size = w + 1 := by
              simp [IntThreshCircuit.size, LayeredIntTC.gateCount]
            omega
          refine ⟨CM, ?_, ?_, fun x hx => ?_⟩
          · simp only [CM, IntThreshCircuit.size, baseM, LayeredIntTC.gateCount, zero_add, hw_eq]
            nlinarith
          · have hbaseW : baseM.maxWeight ≤
                (IntThreshCircuit.mk (2 * n + w)
                  (LayeredIntTC.addLayer LayeredIntTC.inputs w gates) top2).maxWeight := by
              have hC2b : (LayeredIntTC.addLayer LayeredIntTC.inputs w gates).maxWeight ≤
                  (IntThreshCircuit.mk (2 * n + w)
                    (LayeredIntTC.addLayer LayeredIntTC.inputs w gates) top2).maxWeight :=
                Nat.le_max_left _ _
              simp only [baseM, LayeredIntTC.maxWeight, Nat.zero_max] at hC2b ⊢
              refine Finset.sup_le fun j _ => le_trans (hpad_W (gates j)) ?_
              exact le_trans (Finset.le_sup (f := fun k => ltfMaxWeight (gates k)) (Finset.mem_univ j)) hC2b
            have htopW : ltfMaxWeight topM ≤
                (IntThreshCircuit.mk (2 * n + w)
                  (LayeredIntTC.addLayer LayeredIntTC.inputs w gates) top2).maxWeight := by
              have hC2t : ltfMaxWeight top2 ≤
                  (IntThreshCircuit.mk (2 * n + w)
                    (LayeredIntTC.addLayer LayeredIntTC.inputs w gates) top2).maxWeight :=
                Nat.le_max_right _ _
              refine le_trans ?_ hC2t
              rw [ltfMaxWeight_le_iff]
              refine ⟨fun wire => ?_, ltf_threshold_natAbs_le_maxWeight top2⟩
              unfold topM; dsimp only
              split_ifs with h1 h2
              · exact ltf_weight_natAbs_le_maxWeight top2 ⟨wire.val, by omega⟩
              · simp
              · exact ltf_weight_natAbs_le_maxWeight top2 ⟨2 * n + (wire.val - m), by omega⟩
            have hCMW : CM.maxWeight ≤ 96 * n + 2 :=
              le_trans (max_le hbaseW htopW) hC2W
            nlinarith
          · have hlen : x.length = m := (mem_wordsOfLen_iff m x).mp hx
            unfold comparisonWord
            rw [hlen]
            change CM.eval (wordAssignment x) = comparisonFn n (wordAssignment x)
            rw [← hC2ev (wordAssignment x)]
            unfold IntThreshCircuit.eval LTFGate.eval
            dsimp only [CM]
            have hsumEq :
                topM.weightedSum (baseM.evalWires (wordAssignment x)) =
                top2.weightedSum ((LayeredIntTC.addLayer LayeredIntTC.inputs w gates).evalWires
                  (wordAssignment x)) := by
              rw [ltfGate_weightedSum_eq_sum, ltfGate_weightedSum_eq_sum]
              rw [Fin.sum_univ_add, Fin.sum_univ_add]
              have hsub_in :
                  (∑ i : Fin m, topM.weights (Fin.castAdd w i) *
                    bitInt (baseM.evalWires (wordAssignment x) (Fin.castAdd w i))) =
                  ∑ j : Fin (2 * n), top2.weights (Fin.castAdd w j) *
                    bitInt ((LayeredIntTC.addLayer LayeredIntTC.inputs w gates).evalWires
                      (wordAssignment x) (Fin.castAdd w j)) := by
                have hL :
                    (∑ i : Fin m, topM.weights (Fin.castAdd w i) *
                      bitInt (baseM.evalWires (wordAssignment x) (Fin.castAdd w i))) =
                    ∑ i ∈ Finset.range m,
                      if hm : i < m then
                        (if h2 : i < 2 * n then top2.weights ⟨i, by omega⟩ else 0) *
                          bitInt (wordAssignment (m := m) x ⟨i, hm⟩)
                      else 0 := by
                  rw [← Fin.sum_univ_eq_sum_range (fun i =>
                    if hm : i < m then
                      (if h2 : i < 2 * n then top2.weights ⟨i, by omega⟩ else 0) *
                        bitInt (wordAssignment (m := m) x ⟨i, hm⟩)
                    else 0) m]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp [topM, baseM, LayeredIntTC.evalWires, appendBoolVec, i.isLt]
                have hR :
                    (∑ j : Fin (2 * n), top2.weights (Fin.castAdd w j) *
                      bitInt ((LayeredIntTC.addLayer LayeredIntTC.inputs w gates).evalWires
                        (wordAssignment x) (Fin.castAdd w j))) =
                    ∑ j ∈ Finset.range (2 * n),
                      if h2 : j < 2 * n then
                        top2.weights ⟨j, by omega⟩ *
                          bitInt (wordAssignment (m := 2 * n) x ⟨j, h2⟩)
                      else 0 := by
                  rw [← Fin.sum_univ_eq_sum_range (fun j =>
                    if h2 : j < 2 * n then
                      top2.weights ⟨j, by omega⟩ *
                        bitInt (wordAssignment (m := 2 * n) x ⟨j, h2⟩)
                    else 0) (2 * n)]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hca : Fin.castAdd w j = ⟨j.val, by omega⟩ := rfl
                  rw [hca]
                  simp [LayeredIntTC.evalWires, appendBoolVec, j.isLt]
                rw [hL, hR]
                have hsplit : Finset.range m = Finset.range (2 * n) ∪ Finset.Ico (2 * n) m := by
                  ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
                have hdisj : Disjoint (Finset.range (2 * n)) (Finset.Ico (2 * n) m) := by
                  rw [Finset.disjoint_left]; intro i h1 h2
                  rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
                rw [hsplit, Finset.sum_union hdisj]
                have hzero : (∑ i ∈ Finset.Ico (2 * n) m,
                    if hm : i < m then
                      (if h2 : i < 2 * n then top2.weights ⟨i, by omega⟩ else 0) *
                        bitInt (wordAssignment (m := m) x ⟨i, hm⟩)
                    else 0) = 0 := by
                  refine Finset.sum_eq_zero fun i hi => ?_
                  have hge : ¬ (i < 2 * n) := by have := (Finset.mem_Ico.mp hi).1; omega
                  split_ifs <;> simp
                rw [hzero, add_zero]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hi2 : i < 2 * n := Finset.mem_range.mp hi
                have him : i < m := lt_of_lt_of_le hi2 h2n
                simp only [him, hi2, ↓reduceDIte]
              have hsub_gate :
                  (∑ j : Fin w, topM.weights (Fin.natAdd m j) *
                    bitInt (baseM.evalWires (wordAssignment x) (Fin.natAdd m j))) =
                  ∑ j : Fin w, top2.weights (Fin.natAdd (2 * n) j) *
                    bitInt ((LayeredIntTC.addLayer LayeredIntTC.inputs w gates).evalWires
                      (wordAssignment x) (Fin.natAdd (2 * n) j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hgem : ¬ (m + j.val < m) := by omega
                have hgen : ¬ (2 * n + j.val < 2 * n) := by omega
                have hsubm : m + j.val - m = j.val := by omega
                have hsubn : 2 * n + j.val - 2 * n = j.val := by omega
                have hwt : topM.weights (Fin.natAdd m j) = top2.weights (Fin.natAdd (2 * n) j) := by
                  unfold topM
                  simp only [Fin.val_natAdd, hgem, ↓reduceDIte, hsubm]
                  congr 1
                have hev : baseM.evalWires (wordAssignment x) (Fin.natAdd m j) =
                    (LayeredIntTC.addLayer LayeredIntTC.inputs w gates).evalWires
                      (wordAssignment x) (Fin.natAdd (2 * n) j) := by
                  simp only [baseM, LayeredIntTC.evalWires, appendBoolVec, Fin.val_natAdd,
                    hgem, hgen, ↓reduceDIte, hsubm, hsubn]
                  rw [hpad_ev]
                rw [hwt, hev]
              rw [hsub_in, hsub_gate]
            rw [hsumEq]
  exact ⟨hhat, inHatLTd_implies_inUnweightedMajDepth hhat, comparisonWord_not_in_HatLT1⟩

end PNP.GHRWeightedToUnweightedMajCore
