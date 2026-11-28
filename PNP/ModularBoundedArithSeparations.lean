/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularBoundedArithCore
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Central

/-!
# Smolensky Lower Bounds, Pairwise Incomparability `V⁰[p] ⊬ MOD_q`, and `V⁰ ⊊ V⁰[2] ⊊ VTC⁰`

Building on `PNP.ModularBoundedArithCore` (`V⁰[p]`, `AC⁰[p]` witnessing, and Razborov–Smolensky
polynomial approximation over `ZMod p`) and `PNP.ParisWilkieAC0FregeIndependence` (`V⁰` and
`V⁰ ⊊ V⁰[2]`), this module establishes the full unconditional modular bounded-arithmetic separation
suite (Razborov 1987, Smolensky 1987, Cook–Nguyen 2010 Chapters VII & IX):

## Main Components

1. **Primitive `q`-th Roots of Unity & Elementary Central Binomial Bounds (`Section 1`):**
   - Constructs a nontrivial `q`-th root of unity `ω` (`ω ^ q = 1`, `ω ≠ 1`) in
     `AlgebraicClosure (ZMod p)` for all distinct primes `p ≠ q` via `IsAlgClosed.exists_root` on
     `∑ i < q, X^i`.
   - Proves the pure `Nat` central binomial inequality `n * (n.choose (n / 2)) ^ 2 ≤ 2 ^ (2 * n)`
     and the tail bound `4 * ∑_{k ≤ n/2 + D} C(n, k) < 3 * 2 ^ n` whenever `4 * (2 * D + 1)^2 < n`.

2. **Smolensky's Algebraic Lower Bounds (`Section 2`):**
   - Proves Smolensky's dimension bound (`smolensky_modQ_dimension_bound`): if degree-`≤ D`
     multilinear polynomials over `ZMod p` compute the `q` residue indicators of `MOD_q` on a set
     `G ⊆ {0, 1}^n`, then `G.card ≤ ∑_{k ≤ n/2 + D} C(n, k)`.
   - Combines this with `ac0ModP_approximated_by_low_deg_poly` to prove explicit exponential
     `2^{Ω(n^{1/(2d)})}` lower bounds and polynomial-size impossibility `MOD_q ∉ AC⁰[p]`
     (`modQ_ac0ModP_exp_lower_bound`, `modQ_not_in_ac0ModP`) for all distinct primes `p ≠ q`.
   - Uses the constant-depth reduction `MOD_q ≤_{AC⁰} MAJ` to deduce `MAJ ∉ AC⁰[p]`
     (`maj_ac0ModP_exp_lower_bound`, `maj_not_in_ac0ModP`) for every prime `p`.

3. **Pairwise Incomparability `V⁰[p] ⊬ MOD_q`, `V⁰[p] ⊬ MAJ`, and `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` (`Section 3`):**
   - Encodes running `MOD_q` residue prefixes (`isModQPrefixForm q`) and the Cook–Nguyen `NUMONES`
     table (`isNumOnesTableForm`) as pure `Σ^B_0` formulas.
   - Proves unconditionally for all distinct primes `p ≠ q` that `V⁰[p]` cannot prove `MOD_q`
     comprehension (`v0_modp_cannot_prove_modq_comprehension`) while `V⁰[q]` directly witnesses it
     (`v0_modq_witnesses_modq_prefix`), establishing pairwise incomparability
     (`v0_modp_modq_pairwise_incomparable`).
   - Proves unconditionally for every prime `p` that `V⁰[p]` cannot prove `NUMONES`/`MAJ`
     comprehension (`v0_modp_cannot_prove_majority_comprehension`).
   - Formalizes `VTC⁰` (`SigmaB0TC0Form` with bounded threshold counting `bCountGe` and
     `VTC0SigmaB1Proof` extending `V0SigmaB1Proof` with `NUMONES`), embeds `V⁰[p] ⊆ VTC⁰` for all
     `p ≥ 1`, proves `VTC⁰ ⊢ NUMONES`, and establishes the unconditional 3-level strict chain
     `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` (`v0_strictly_below_v0_mod2_strictly_below_vtc0`) and grand synthesis
     (`modular_bounded_arith_separations_synthesis`).
-/

namespace PNP.ModularBoundedArith

open PNP.ParisWilkieAC0FregeIndependence
open scoped BigOperators

/-! ## Section 1: Primitive `q`-th Roots of Unity & Pure `Nat` Central Binomial Bounds -/

/-- For any distinct primes `p ≠ q`, the algebraic closure `AlgebraicClosure (ZMod p)` contains a
nontrivial `q`-th root of unity `ω` satisfying `ω ^ q = 1` and `ω ≠ 1`. -/
theorem exists_qth_root_of_unity_modP (p q : Nat) [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q) :
    ∃ ω : AlgebraicClosure (ZMod p), ω ^ q = 1 ∧ ω ≠ 1 := by
  let K := AlgebraicClosure (ZMod p)
  have hqK : (q : K) ≠ 0 := by
    intro h0
    have hmap : (algebraMap (ZMod p) K) (q : ZMod p) = 0 := by simpa using h0
    have hz : (q : ZMod p) = 0 := (RingHom.injective (algebraMap (ZMod p) K)) (by simpa using hmap)
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hz
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp hdvd)
  let g : Polynomial K := ∑ i ∈ Finset.range q, Polynomial.X ^ i
  have hq2 : 2 ≤ q := hq.two_le
  have hdeg_pos : 0 < g.natDegree := by
    have hcoeff : g.coeff (q - 1) = 1 := by
      dsimp only [g]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (q - 1)]
      · simp
      · intro b _ hne_b
        simp [Polynomial.coeff_X_pow, Ne.symm hne_b]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hge : q - 1 ≤ g.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    omega
  have hdeg_ne : g.degree ≠ 0 := by
    intro h0
    have hnat : g.natDegree = 0 := by
      rw [Polynomial.natDegree, h0]; rfl
    omega
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root g hdeg_ne
  have hsum0 : ∑ i ∈ Finset.range q, ω ^ i = 0 := by
    have hev : Polynomial.eval ω g = 0 := hω
    dsimp only [g] at hev
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] using hev
  refine ⟨ω, ?_, ?_⟩
  · have hgeom : (∑ i ∈ Finset.range q, ω ^ i) * (ω - 1) = ω ^ q - 1 := geom_sum_mul ω q
    rw [hsum0, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  · intro h1
    subst h1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum0
    exact hqK hsum0

private theorem succ_mul_choose_eq (n k : Nat) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
      cases k with
      | zero => simp [Nat.choose_one_right]
      | succ k =>
          have h1 := ih (k + 1)
          have h2 := ih k
          calc (n + 2) * Nat.choose (n + 1) (k + 1)
                = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) +
                    Nat.choose (n + 1) (k + 1) := by
                  rw [← Nat.choose_succ_succ n k]; ring
            _ = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) +
                  Nat.choose (n + 1) (k + 1) := by ring
            _ = Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 2) * (k + 2) +
                  Nat.choose (n + 1) (k + 1) := by rw [h2, h1]
            _ = (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) * (k + 2) := by ring
            _ = Nat.choose (n + 2) (k + 2) * (k + 2) := by
                  rw [Nat.choose_succ_succ (n + 1) (k + 1)]

private theorem centralBinom_step (m : Nat) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = (4 * m + 2) * Nat.choose (2 * m) m := by
  have h1 := succ_mul_choose_eq (2 * m + 1) m
  have h2 : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have hs := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at hs
    exact hs.symm
  have h3 := succ_mul_choose_eq (2 * m) m
  calc (m + 1) * Nat.choose (2 * m + 2) (m + 1)
        = Nat.choose (2 * m + 2) (m + 1) * (m + 1) := Nat.mul_comm _ _
    _ = (2 * m + 2) * Nat.choose (2 * m + 1) m := h1.symm
    _ = 2 * (Nat.choose (2 * m + 1) (m + 1) * (m + 1)) := by rw [h2]; ring
    _ = 2 * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [← h3]
    _ = (4 * m + 2) * Nat.choose (2 * m) m := by ring

/-- Elementary central binomial square bound: `(2m + 1) · C(2m, m)² ≤ 4^(2m)` for all `m`. -/
theorem centralBinom_sq_le (m : Nat) :
    (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := centralBinom_step m
      have hmul : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) ≤
          (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
        have hlhs : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) =
            4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by
          have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h2m]
          calc (m + 1) ^ 2 * ((2 * m + 2 + 1) * (Nat.choose (2 * m + 2) (m + 1)) ^ 2)
                = (2 * m + 3) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) ^ 2 := by ring
            _ = (2 * m + 3) * ((4 * m + 2) * Nat.choose (2 * m) m) ^ 2 := by rw [hstep]
            _ = 4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by ring
        have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
        rw [hlhs, hpow]
        calc 4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2)
              ≤ 4 * (2 * m + 3) * (2 * m + 1) * 4 ^ (2 * m) :=
                Nat.mul_le_mul_left _ ih
          _ ≤ 4 * (2 * m + 2) ^ 2 * 4 ^ (2 * m) := by
                have : 4 * (2 * m + 3) * (2 * m + 1) ≤ 4 * (2 * m + 2) ^ 2 := by nlinarith
                exact Nat.mul_le_mul_right _ this
          _ = (m + 1) ^ 2 * (16 * 4 ^ (2 * m)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Uniform central binomial bound: `n · C(n, n / 2)² ≤ 2^(2n)` for every `n : Nat`. -/
theorem choose_middle_sq_le (n : Nat) :
    n * (Nat.choose n (n / 2)) ^ 2 ≤ 2 ^ (2 * n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    have h4 : 4 ^ (2 * m) = 2 ^ (2 * (2 * m)) := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [← h4]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 * m ≤ 2 * m + 1))
      (centralBinom_sq_le m)
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hle2 : Nat.choose (2 * m + 1) m ≤ 2 * Nat.choose (2 * m) m := by
      cases m with
      | zero => simp
      | succ k =>
          rw [Nat.choose_succ_succ]
          have hm1 : Nat.choose (2 * k + 2) k ≤ Nat.choose (2 * k + 2) ((2 * k + 2) / 2) :=
            Nat.choose_le_middle k (2 * k + 2)
          have hdk : (2 * k + 2) / 2 = k + 1 := by omega
          rw [hdk] at hm1
          have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [h2k]
          simp only [Nat.succ_eq_add_one]
          omega
    have h4 : 4 * 4 ^ (2 * m) = 2 ^ (2 * (2 * m + 1)) := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1; omega
    rw [← h4]
    calc (2 * m + 1) * (Nat.choose (2 * m + 1) m) ^ 2
          ≤ (2 * m + 1) * (2 * Nat.choose (2 * m) m) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle2 2)
      _ = 4 * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by ring
      _ ≤ 4 * 4 ^ (2 * m) := Nat.mul_le_mul_left 4 (centralBinom_sq_le m)

/-- Pure `Nat` binomial tail upper bound around the middle:
`2 · ∑_{k ≤ n/2 + D} C(n, k) ≤ 2^n + (2D + 1) · C(n, n/2)`. -/
theorem sum_choose_le_half_plus (n D : Nat) :
    2 * (∑ k ∈ Finset.range (n / 2 + D + 1), Nat.choose n k) ≤
      2 ^ n + (2 * D + 1) * Nat.choose n (n / 2) := by
  have hsplit : ∑ k ∈ Finset.range (n / 2 + D + 1), Nat.choose n k =
      (∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n k) +
      (∑ k ∈ Finset.Ico (n / 2 + 1) (n / 2 + D + 1), Nat.choose n k) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n / 2 + D + 1)]
  have hhalf : 2 * (∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n k) ≤
      2 ^ n + Nat.choose n (n / 2) := by
    have hsym : ∑ k ∈ Finset.range (n / 2), Nat.choose n k ≤
        ∑ j ∈ Finset.Ico (n / 2 + 1) (n + 1), Nat.choose n j := by
      have hcard_map : ∑ k ∈ Finset.range (n / 2), Nat.choose n k =
          ∑ k ∈ Finset.range (n / 2), Nat.choose n (n - k) :=
        Finset.sum_congr rfl fun k hk => (Nat.choose_symm (by have := Finset.mem_range.mp hk; omega)).symm
      rw [hcard_map]
      have hinj : Set.InjOn (fun k => n - k) (Finset.range (n / 2) : Set Nat) := by
        intro a ha b hb hab
        have ha' : a < n / 2 := Finset.mem_range.mp ha
        have hb' : b < n / 2 := Finset.mem_range.mp hb
        dsimp only at hab
        omega
      have himg : (Finset.range (n / 2)).image (fun k => n - k) ⊆ Finset.Ico (n / 2 + 1) (n + 1) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        have hk' : k < n / 2 := Finset.mem_range.mp hk
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_image (f := fun j => Nat.choose n j) (g := fun k => n - k) hinj]
      exact Finset.sum_le_sum_of_subset himg
    have htot := Nat.sum_range_choose n
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n + 1)] at htot
    have hr := Finset.sum_range_succ (fun k => Nat.choose n k) (n / 2)
    omega
  have hmid : ∑ k ∈ Finset.Ico (n / 2 + 1) (n / 2 + D + 1), Nat.choose n k ≤
      D * Nat.choose n (n / 2) := by
    calc ∑ k ∈ Finset.Ico (n / 2 + 1) (n / 2 + D + 1), Nat.choose n k
          ≤ ∑ _k ∈ Finset.Ico (n / 2 + 1) (n / 2 + D + 1), Nat.choose n (n / 2) :=
            Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
      _ = (Finset.Ico (n / 2 + 1) (n / 2 + D + 1)).card * Nat.choose n (n / 2) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = D * Nat.choose n (n / 2) := by rw [Nat.card_Ico]; congr 1; omega
  rw [hsplit]
  linarith

/-- Whenever `4 · (2D + 1)² < n`, the degree-`≤ n/2 + D` binomial sum is strictly less than
`(3 / 4) · 2^n` (expressed division-free as `4 · ∑ ≤ ... < 3 · 2^n`). -/
theorem sum_choose_lt_three_quarters {n D : Nat} (hn : 4 * (2 * D + 1) ^ 2 < n) :
    4 * (∑ k ∈ Finset.range (n / 2 + D + 1), Nat.choose n k) < 3 * 2 ^ n := by
  have hcpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
  have hsq : (2 * (2 * D + 1) * Nat.choose n (n / 2)) ^ 2 < (2 ^ n) ^ 2 := by
    calc (2 * (2 * D + 1) * Nat.choose n (n / 2)) ^ 2
          = 4 * (2 * D + 1) ^ 2 * (Nat.choose n (n / 2)) ^ 2 := by ring
      _ < n * (Nat.choose n (n / 2)) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos hcpos)
      _ ≤ 2 ^ (2 * n) := choose_middle_sq_le n
      _ = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  have hlin : 2 * (2 * D + 1) * Nat.choose n (n / 2) < 2 ^ n := by
    by_contra h
    push Not at h
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_left h 2) hsq
  have hhalf := sum_choose_le_half_plus n D
  linarith

/-! ## Section 2: Smolensky's Algebraic Lower Bounds (`MOD_q ∉ AC⁰[p]` & `MAJ ∉ AC⁰[p]`) -/

/-- Hamming weight (number of `true` coordinates) of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Modular-`q` indicator function `MOD_q(x) = [hammingWeight x ≡ 0 (mod q)]`. -/
def modQFin (q n : Nat) (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x % q = 0)

/-- Majority function `MAJ_n(x) = [n ≤ 2 · hammingWeight x]` (at least half of inputs are `true`). -/
def majFin (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (n ≤ 2 * hammingWeight x)

/-- Hamming weight of `wordToFin w hw` equals `w.countP id`. -/
theorem hammingWeight_wordToFin {n : Nat} (w : Word) (hw : w.length = n) :
    hammingWeight (wordToFin w hw) = w.countP id := by
  subst hw
  induction w with
  | nil => simp [hammingWeight, wordToFin]
  | cons b ws ih =>
      rw [List.countP_cons, ← ih]
      dsimp only [hammingWeight]
      rw [Finset.card_filter, Finset.card_filter]
      let xs : Word := b :: ws
      have hsucc := Fin.sum_univ_succ
        (fun i : Fin (ws.length + 1) => if xs[i.val]'i.isLt = true then 1 else 0)
      change (∑ i : Fin (ws.length + 1), if xs[i.val]'i.isLt = true then 1 else 0) = _
      rw [hsucc]
      change (if b = true then 1 else 0) +
          (∑ i : Fin ws.length, if wordToFin ws rfl i = true then 1 else 0) = _
      cases b <;> simp [Nat.add_comm]

private noncomputable def prodAffine {K : Type*} [CommRing K] {n : Nat} (a : K)
    (S : Finset (Fin n)) : MultilinearPoly K n :=
  MultilinearPoly.prod01List (S.toList.map fun i =>
    MultilinearPoly.add (MultilinearPoly.const 1)
      (MultilinearPoly.smul (a - 1) (MultilinearPoly.var i)))

private theorem prodAffine_degLe {K : Type*} [CommRing K] {n : Nat} (a : K) (S : Finset (Fin n)) :
    (prodAffine a S).degLe S.card := by
  dsimp only [prodAffine]
  have h := MultilinearPoly.degLe_prod01List (D := 1)
    (S.toList.map fun i =>
      MultilinearPoly.add (MultilinearPoly.const 1)
        (MultilinearPoly.smul (a - 1) (MultilinearPoly.var i))) (by
      intro P hP
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
      have hd := MultilinearPoly.degLe_add (MultilinearPoly.degLe_const (n := n) (1 : K))
        (MultilinearPoly.degLe_smul (a - 1) (MultilinearPoly.degLe_var (R := K) i))
      simpa using hd)
  simpa [List.length_map, Finset.length_toList] using h

private theorem prodAffine_eval {K : Type*} [CommRing K] {n : Nat} (a : K) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    MultilinearPoly.eval (prodAffine a S) (MultilinearPoly.boolVecToRing x) =
      ∏ i ∈ S, (if x i then a else (1 : K)) := by
  dsimp only [prodAffine]
  rw [MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x), List.map_map]
  have hmap : List.map ((fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
      fun i : Fin n => MultilinearPoly.add (MultilinearPoly.const 1)
        (MultilinearPoly.smul (a - 1) (MultilinearPoly.var i))) S.toList =
      S.toList.map (fun i => if x i then a else (1 : K)) := by
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def, MultilinearPoly.eval_add, MultilinearPoly.eval_const,
      MultilinearPoly.eval_smul, MultilinearPoly.eval_var, MultilinearPoly.boolVecToRing,
      MultilinearPoly.boolToRing]
    cases x i <;> simp
  rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- **Smolensky's (`1987`) Algebraic Dimension Bound (`smolensky_modQ_dimension_bound`):**
For distinct primes `p ≠ q`, if degree-`≤ D` multilinear polynomials `Ps : Fin q → MultilinearPoly (ZMod p) n`
simultaneously compute the `q` residue indicators `[hammingWeight x % q = r]` on every `x ∈ G`,
then `G.card ≤ ∑_{k ≤ n/2 + D} n.choose k`. -/
theorem smolensky_modQ_dimension_bound {p q n D : Nat} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q)
    (Ps : Fin q → MultilinearPoly (ZMod p) n)
    (hdeg : ∀ r : Fin q, (Ps r).degLe D)
    (G : Finset (Fin n → Bool))
    (hagree : ∀ x ∈ G, ∀ r : Fin q,
      MultilinearPoly.eval (Ps r) (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing (decide (hammingWeight x % q = r.val))) :
    G.card ≤ ∑ k ∈ Finset.range (n / 2 + D + 1), Nat.choose n k := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  obtain ⟨ω, hωq, hω1⟩ := exists_qth_root_of_unity_modP p q hq hne
  have hω0 : ω ≠ 0 := by
    intro hz
    have hqpos : q ≠ 0 := hq.ne_zero
    rw [hz, zero_pow hqpos] at hωq
    exact zero_ne_one hωq
  have hωsub1 : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
  have h1subω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  let y : (Fin n → Bool) → Fin n → K := fun x i => if x i then ω else 1
  have hprod_all : ∀ x : Fin n → Bool, ∏ i : Fin n, y x i = ω ^ (hammingWeight x % q) := by
    intro x
    have h1 : ∏ i : Fin n, y x i = ω ^ hammingWeight x := by
      dsimp only [y, hammingWeight]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [h1]
    conv_lhs => rw [← Nat.div_add_mod (hammingWeight x) q]
    rw [pow_add, pow_mul, hωq, one_pow, one_mul]
  let Qfull : MultilinearPoly K n :=
    MultilinearPoly.sumFin (Finset.univ : Finset (Fin q)) fun r : Fin q =>
      MultilinearPoly.smul (ω ^ r.val) (MultilinearPoly.mapRingHom ι (Ps r))
  have hQfull_deg : Qfull.degLe D :=
    MultilinearPoly.degLe_sumFin _ _ fun r _ =>
      MultilinearPoly.degLe_smul _ (MultilinearPoly.degLe_mapRingHom ι (hdeg r))
  have hQfull_eval : ∀ x ∈ G,
      MultilinearPoly.eval Qfull (MultilinearPoly.boolVecToRing x) = ∏ i : Fin n, y x i := by
    intro x hx
    rw [hprod_all x]
    dsimp only [Qfull]
    rw [MultilinearPoly.eval_sumFin]
    have hterm : ∀ r : Fin q,
        MultilinearPoly.eval (MultilinearPoly.smul (ω ^ r.val) (MultilinearPoly.mapRingHom ι (Ps r)))
          (MultilinearPoly.boolVecToRing x) =
        if hammingWeight x % q = r.val then ω ^ r.val else 0 := by
      intro r
      rw [MultilinearPoly.eval_smul]
      have hvec : MultilinearPoly.boolVecToRing (R := K) x =
          fun i => ι (MultilinearPoly.boolVecToRing (R := ZMod p) x i) := by
        funext i; dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
        cases x i <;> simp
      rw [hvec, MultilinearPoly.eval_mapRingHom, hagree x hx r]
      by_cases hr : hammingWeight x % q = r.val
      · simp [hr, MultilinearPoly.boolToRing]
      · simp [hr, MultilinearPoly.boolToRing]
    simp_rw [hterm]
    let r₀ : Fin q := ⟨hammingWeight x % q, Nat.mod_lt _ hq.pos⟩
    rw [Finset.sum_eq_single r₀]
    · simp [r₀]
    · intro r _ hne_r
      have hnv : hammingWeight x % q ≠ r.val := fun h => hne_r (Fin.ext h.symm)
      simp [hnv]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  let M := n / 2 + D
  let MonIdx := { S : Finset (Fin n) // S.card ≤ M }
  let evalOnG : (MonIdx → K) →ₗ[K] (G → K) :=
    { toFun := fun c x =>
        ∑ S : MonIdx, c S * ∏ i ∈ S.1, MultilinearPoly.boolToRing (R := K) (x.1 i)
      map_add' := fun c₁ c₂ => by
        funext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        rw [← Finset.mul_sum] }
  have hpoly_in_range : ∀ P : MultilinearPoly K n, P.degLe M →
      (fun x : G => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x.1)) ∈
        LinearMap.range evalOnG := by
    intro P hP
    refine ⟨fun S => P S.1, ?_⟩
    funext x
    dsimp only [evalOnG, LinearMap.coe_mk, AddHom.coe_mk, MultilinearPoly.eval,
      MultilinearPoly.boolVecToRing]
    have hsub : (∑ S : MonIdx, P S.1 * ∏ i ∈ S.1, MultilinearPoly.boolToRing (R := K) (x.1 i)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ M),
          P S * ∏ i ∈ S, MultilinearPoly.boolToRing (R := K) (x.1 i) :=
      (Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ M)
        (p := fun S => S.card ≤ M)
        (fun S => by simp)
        (fun S => P S * ∏ i ∈ S, MultilinearPoly.boolToRing (R := K) (x.1 i))).symm
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
    have hgt : M < S.card := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    rw [hP S hgt, zero_mul]
  have hmon_in_range : ∀ S : Finset (Fin n),
      (fun x : G => ∏ i ∈ S, y x.1 i) ∈ LinearMap.range evalOnG := by
    intro S
    by_cases hS : S.card ≤ n / 2
    · have hmem := hpoly_in_range (prodAffine ω S)
        (MultilinearPoly.degLe_mono (prodAffine_degLe ω S) (by omega))
      convert hmem using 1
      funext x; exact (prodAffine_eval ω S x.1).symm
    · have hSc : Sᶜ.card ≤ n / 2 := by
        have hcomp : S.card + Sᶜ.card = n := by
          rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega
      let P_S := MultilinearPoly.mul01 Qfull (prodAffine ω⁻¹ Sᶜ)
      have hP_deg : P_S.degLe M :=
        MultilinearPoly.degLe_mono (MultilinearPoly.degLe_mul01 hQfull_deg (prodAffine_degLe ω⁻¹ Sᶜ))
          (by dsimp only [M]; omega)
      have hmem := hpoly_in_range P_S hP_deg
      convert hmem using 1
      funext x
      dsimp only [P_S]
      rw [MultilinearPoly.eval_mul01 _ _ _ (MultilinearPoly.boolVecToRing_idempotent x.1),
        hQfull_eval x.1 x.2, prodAffine_eval]
      have hsplit : ∏ i : Fin n, y x.1 i = (∏ i ∈ S, y x.1 i) * ∏ i ∈ Sᶜ, y x.1 i := by
        have hunion : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
        rw [← hunion, Finset.prod_union disjoint_compl_right]
      rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
      have hcancel : ∏ i ∈ Sᶜ, y x.1 i * (if x.1 i then ω⁻¹ else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        dsimp only [y]
        cases x.1 i
        · simp
        · simp [mul_inv_cancel₀ hω0]
      rw [hcancel, mul_one]
  have hdelta_in_range : ∀ a : Fin n → Bool,
      (fun x : G => if x.1 = a then (1 : K) else 0) ∈ LinearMap.range evalOnG := by
    intro a
    let c : Fin n → K := fun i => if a i then (ω - 1)⁻¹ else (1 - ω)⁻¹
    let d : Fin n → K := fun i => if a i then -(ω - 1)⁻¹ else -ω * (1 - ω)⁻¹
    have hfactor : ∀ (x : Fin n → Bool) (i : Fin n),
        c i * y x i + d i = if x i = a i then (1 : K) else 0 := by
      intro x i
      dsimp only [c, d, y]
      cases ha : a i <;> cases hx : x i
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        have : (1 - ω)⁻¹ + -ω * (1 - ω)⁻¹ = (1 - ω) * (1 - ω)⁻¹ := by ring
        rw [this, mul_inv_cancel₀ h1subω]
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; ring
      · simp only [↓reduceIte]
        have : (ω - 1)⁻¹ * ω + -(ω - 1)⁻¹ = (ω - 1) * (ω - 1)⁻¹ := by ring
        rw [this, mul_inv_cancel₀ hωsub1]
    have hprod_delta : ∀ x : Fin n → Bool,
        (if x = a then (1 : K) else 0) = ∏ i : Fin n, (c i * y x i + d i) := by
      intro x
      simp_rw [hfactor x]
      by_cases hxa : x = a
      · subst hxa; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hxa]
        have hex : ∃ i : Fin n, x i ≠ a i := by
          by_contra hall; push Not at hall; exact hxa (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    have hexpand : ∀ x : Fin n → Bool,
        ∏ i : Fin n, (c i * y x i + d i) =
          ∑ S : Finset (Fin n), ((∏ i ∈ S, c i) * ∏ i ∈ Sᶜ, d i) * ∏ i ∈ S, y x i := by
      intro x
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    have hfun_eq : (fun x : G => if x.1 = a then (1 : K) else 0) =
        ∑ S : Finset (Fin n), ((∏ i ∈ S, c i) * ∏ i ∈ Sᶜ, d i) • (fun x : G => ∏ i ∈ S, y x.1 i) := by
      funext x
      rw [hprod_delta x.1, hexpand x.1, Finset.sum_apply]
      refine Finset.sum_congr rfl fun S _ => rfl
    rw [hfun_eq]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (hmon_in_range S)
  have hsurj : Function.Surjective evalOnG := by
    intro g
    have hg_eq : g = ∑ a : G, g a • (fun x : G => if x.1 = a.1 then (1 : K) else 0) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single x]
      · simp
      · intro a _ hne_a
        simp [hne_a.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hg_mem : g ∈ LinearMap.range evalOnG := by
      rw [hg_eq]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hdelta_in_range a.1)
    exact hg_mem
  have hrank := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hrank
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrank
  have hcardG : Fintype.card G = G.card := Fintype.card_coe G
  have hcardM : Fintype.card MonIdx = ∑ k ∈ Finset.range (M + 1), Nat.choose n k := by
    dsimp only [MonIdx]
    rw [Fintype.card_subtype, MultilinearPoly.dim_multilinear_deg_le]
  rw [hcardG, hcardM] at hrank
  exact hrank

/-- Substitute each input wire `j : Fin m` of an `AC0ModPCircuit p m` by a circuit `f j`. -/
def AC0ModPCircuit.substWires {p m n : Nat} (f : Fin m → AC0ModPCircuit p n) :
    AC0ModPCircuit p m → AC0ModPCircuit p n
  | .var j => f j
  | .const b => .const b
  | .neg c => .neg (c.substWires f)
  | .bigOr cs => .bigOr (substWiresList f cs)
  | .bigAnd cs => .bigAnd (substWiresList f cs)
  | .modPGate r cs => .modPGate r (substWiresList f cs)
where
  -- Helper substituting wires across a list of child circuits.
  substWiresList (f : Fin m → AC0ModPCircuit p n) :
      List (AC0ModPCircuit p m) → List (AC0ModPCircuit p n)
    | [] => []
    | c :: cs => c.substWires f :: substWiresList f cs

private theorem substWiresList_eq_map {p m n : Nat} (f : Fin m → AC0ModPCircuit p n) :
    ∀ cs : List (AC0ModPCircuit p m),
      AC0ModPCircuit.substWires.substWiresList f cs = cs.map (AC0ModPCircuit.substWires f)
  | [] => rfl
  | _ :: cs => by simp [AC0ModPCircuit.substWires.substWiresList, substWiresList_eq_map f cs]

/-- Semantic evaluation of `substWires`: evaluating `C.substWires f` at `x` equals evaluating `C`
at `fun j => (f j).eval x`. -/
theorem AC0ModPCircuit.eval_substWires {p m n : Nat} (f : Fin m → AC0ModPCircuit p n)
    (x : Fin n → Bool) (C : AC0ModPCircuit p m) :
    (C.substWires f).eval x = C.eval (fun j => (f j).eval x) := by
  have hgo : ∀ k : Nat, ∀ D : AC0ModPCircuit p m, D.size ≤ k →
      (D.substWires f).eval x = D.eval (fun j => (f j).eval x) := by
    intro k
    induction k with
    | zero => intro D h; exact False.elim (Nat.not_lt_of_ge h D.size_pos)
    | succ k ih =>
        have hlist : ∀ cs : List (AC0ModPCircuit p m),
            AC0ModPCircuit.size.listSumSize cs ≤ k →
            (∀ c ∈ cs, (c.substWires f).eval x = c.eval (fun j => (f j).eval x)) := by
          intro cs
          induction cs with
          | nil => intro _ _ h; cases h
          | cons c cs ihc =>
              intro hsum d hd
              dsimp only [AC0ModPCircuit.size.listSumSize] at hsum
              rcases List.mem_cons.mp hd with rfl | hr
              · exact ih d (by omega)
              · exact ihc (by omega) d hr
        intro D hD
        cases D with
        | var _ | const _ => rfl
        | neg c =>
            dsimp only [AC0ModPCircuit.size] at hD
            dsimp only [AC0ModPCircuit.substWires, AC0ModPCircuit.eval]
            rw [ih c (by omega)]
        | bigOr cs =>
            dsimp only [AC0ModPCircuit.size] at hD
            dsimp only [AC0ModPCircuit.substWires, AC0ModPCircuit.eval]
            rw [substWiresList_eq_map, AC0ModPCircuit.evalListAny_eq, AC0ModPCircuit.evalListAny_eq,
              List.any_map]
            have hm := hlist cs (by omega)
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Function.comp_def]
            constructor
            · rintro ⟨c, hc, hct⟩; exact ⟨c, hc, by rwa [← hm c hc]⟩
            · rintro ⟨c, hc, hct⟩; exact ⟨c, hc, by rwa [hm c hc]⟩
        | bigAnd cs =>
            dsimp only [AC0ModPCircuit.size] at hD
            dsimp only [AC0ModPCircuit.substWires, AC0ModPCircuit.eval]
            rw [substWiresList_eq_map, AC0ModPCircuit.evalListAll_eq, AC0ModPCircuit.evalListAll_eq,
              List.all_map]
            have hm := hlist cs (by omega)
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, Function.comp_def]
            constructor
            · intro h c hc; rw [← hm c hc]; exact h c hc
            · intro h c hc; rw [hm c hc]; exact h c hc
        | modPGate r cs =>
            dsimp only [AC0ModPCircuit.size] at hD
            dsimp only [AC0ModPCircuit.substWires, AC0ModPCircuit.eval]
            rw [substWiresList_eq_map, AC0ModPCircuit.evalListCount_eq,
              AC0ModPCircuit.evalListCount_eq, List.countP_map]
            have hm := hlist cs (by omega)
            have hcnt : cs.countP (fun c => (c.substWires f).eval x) =
                cs.countP (fun c => c.eval (fun j => (f j).eval x)) := by
              clear hD
              induction cs with
              | nil => rfl
              | cons c cs ihc =>
                  simp only [List.countP_cons, hm c List.mem_cons_self,
                    ihc (fun d hd => hm d (List.mem_cons_of_mem _ hd))]
            simp only [Function.comp_def, hcnt]
  exact hgo C.size C (Nat.le_refl _)

/-- Substituting depth-`0`, size-`1` wire circuits (variables or constants) preserves both `depth`
and `size`. -/
theorem AC0ModPCircuit.depth_size_substWires_leaf {p m n : Nat} (f : Fin m → AC0ModPCircuit p n)
    (hdepth : ∀ j, (f j).depth = 0) (hsize : ∀ j, (f j).size = 1) (C : AC0ModPCircuit p m) :
    (C.substWires f).depth = C.depth ∧ (C.substWires f).size = C.size := by
  have hgo : ∀ k : Nat, ∀ D : AC0ModPCircuit p m, D.size ≤ k →
      (D.substWires f).depth = D.depth ∧ (D.substWires f).size = D.size := by
    intro k
    induction k with
    | zero => intro D h; exact False.elim (Nat.not_lt_of_ge h D.size_pos)
    | succ k ih =>
        have hlist : ∀ cs : List (AC0ModPCircuit p m),
            AC0ModPCircuit.size.listSumSize cs ≤ k →
            AC0ModPCircuit.depth.listMaxDepth (cs.map (AC0ModPCircuit.substWires f)) =
              AC0ModPCircuit.depth.listMaxDepth cs ∧
            AC0ModPCircuit.size.listSumSize (cs.map (AC0ModPCircuit.substWires f)) =
              AC0ModPCircuit.size.listSumSize cs := by
          intro cs
          induction cs with
          | nil => intro _; exact ⟨rfl, rfl⟩
          | cons c cs ihc =>
              intro hsum
              dsimp only [AC0ModPCircuit.size.listSumSize] at hsum
              have h1 := ih c (by omega)
              have h2 := ihc (by omega)
              simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth,
                AC0ModPCircuit.size.listSumSize, h1.1, h1.2, h2.1, h2.2, and_self]
        intro D hD
        cases D with
        | var j => exact ⟨hdepth j, hsize j⟩
        | const _ => exact ⟨rfl, rfl⟩
        | neg c =>
            dsimp only [AC0ModPCircuit.size] at hD
            have hc := ih c (by omega)
            dsimp only [AC0ModPCircuit.substWires, AC0ModPCircuit.depth, AC0ModPCircuit.size]
            exact ⟨hc.1, by rw [hc.2]⟩
        | bigOr cs | bigAnd cs | modPGate _ cs =>
            dsimp only [AC0ModPCircuit.size] at hD
            have hcs := hlist cs (by omega)
            dsimp only [AC0ModPCircuit.substWires, AC0ModPCircuit.depth, AC0ModPCircuit.size]
            rw [substWiresList_eq_map, hcs.1, hcs.2]
            exact ⟨rfl, rfl⟩
  exact hgo C.size C (Nat.le_refl _)

/-- **Theorem 2a (Explicit Exponential Smolensky Lower Bound for `MOD_q` in `AC⁰[p]`):**
For all distinct primes `p ≠ q`, any `AC0ModPCircuit p (n + q)` computing `MOD_q` on `n + q` bits
with depth `≤ d` and size `≤ S` must satisfy `4 * q * S > p ^ r` for every `r ≥ 1` with
`4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n` (yielding `S = 2^{Ω(n^{1/(2d)})}`). -/
theorem modQ_ac0ModP_exp_lower_bound {p q n d r S : Nat} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q)
    (hr : 1 ≤ r) (hn : 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n)
    (C : AC0ModPCircuit p (n + q))
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ S)
    (hcomp : ∀ z : Fin (n + q) → Bool, C.eval z = modQFin q (n + q) z) :
    p ^ r < 4 * q * S := by
  classical
  by_contra hle
  push Not at hle
  -- Build shifted padded circuits `C_rem` computing `[hammingWeight x % q = rem]` for each `rem : Fin q`.
  let padWire (rem : Fin q) (j : Fin (n + q)) : AC0ModPCircuit p n :=
    if hj : j.val < n then .var ⟨j.val, hj⟩
    else .const (decide (j.val - n < q - rem.val))
  let Crem (rem : Fin q) : AC0ModPCircuit p n := C.substWires (padWire rem)
  have hCrem_ds : ∀ rem : Fin q, (Crem rem).depth = C.depth ∧ (Crem rem).size = C.size := fun rem =>
    AC0ModPCircuit.depth_size_substWires_leaf (padWire rem)
      (fun j => by dsimp only [padWire]; split_ifs <;> rfl)
      (fun j => by dsimp only [padWire]; split_ifs <;> rfl) C
  have hCrem_eval : ∀ (rem : Fin q) (x : Fin n → Bool),
      (Crem rem).eval x = decide (hammingWeight x % q = rem.val) := by
    intro rem x
    dsimp only [Crem]
    rw [AC0ModPCircuit.eval_substWires, hcomp]
    dsimp only [modQFin]
    have hwt : hammingWeight (fun j : Fin (n + q) => (padWire rem j).eval x) =
        hammingWeight x + (q - rem.val) := by
      dsimp only [hammingWeight]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [padWire, AC0ModPCircuit.eval]
      · have hpad : (∑ i : Fin q, if (padWire rem (Fin.natAdd n i)).eval x = true then 1 else 0) =
            ∑ i : Fin q, if i.val < q - rem.val then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [padWire, AC0ModPCircuit.eval]
        rw [hpad, ← Finset.card_filter]
        have himg : (Finset.univ.filter fun i : Fin q => i.val < q - rem.val).image Fin.val =
            Finset.range (q - rem.val) := by
          ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
        calc (Finset.univ.filter fun i : Fin q => i.val < q - rem.val).card
              = ((Finset.univ.filter fun i : Fin q => i.val < q - rem.val).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ = (Finset.range (q - rem.val)).card := by rw [himg]
          _ = q - rem.val := Finset.card_range _
    rw [hwt]
    have hiff : (hammingWeight x + (q - rem.val)) % q = 0 ↔ hammingWeight x % q = rem.val := by
      have hrem : rem.val < q := rem.isLt
      have hmod : hammingWeight x % q < q := Nat.mod_lt _ hq.pos
      constructor
      · intro h0
        have h1 : (hammingWeight x % q + (q - rem.val)) % q = 0 := by
          simpa [Nat.add_mod] using h0
        have h2 : hammingWeight x % q + (q - rem.val) = q ∨
            hammingWeight x % q + (q - rem.val) = 0 := by
          have hlt2q : hammingWeight x % q + (q - rem.val) < 2 * q := by omega
          have hdvd : q ∣ hammingWeight x % q + (q - rem.val) := Nat.dvd_of_mod_eq_zero h1
          obtain ⟨t, ht⟩ := hdvd
          have ht2 : t < 2 := by
            by_contra hge; push Not at hge
            have : 2 * q ≤ q * t := by nlinarith
            omega
          interval_cases t <;> omega
        rcases h2 with heq | heq <;> omega
      · intro heq
        calc (hammingWeight x + (q - rem.val)) % q
              = (hammingWeight x % q + (q - rem.val) % q) % q := Nat.add_mod _ _ _
          _ = (rem.val % q + (q - rem.val) % q) % q := by rw [heq, Nat.mod_eq_of_lt hrem]
          _ = (rem.val + (q - rem.val)) % q := (Nat.add_mod _ _ _).symm
          _ = q % q := by rw [Nat.add_sub_of_le (Nat.le_of_lt hrem)]
          _ = 0 := Nat.mod_self q
    exact decide_eq_decide.mpr hiff
  -- Approximate each `Crem rem` over `ZMod p`.
  have hbase_pos : 1 ≤ r * (p - 1) :=
    Nat.mul_pos hr (Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le)
  let D := (r * (p - 1)) ^ d
  have hexP : ∀ rem : Fin q, ∃ P : MultilinearPoly (ZMod p) n,
      P.degLe D ∧
      p ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
        MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (decide (hammingWeight x % q = rem.val))).card ≤
        S * 2 ^ n := by
    intro rem
    obtain ⟨P, hPdeg, _, _, hPerr, _⟩ := ac0ModP_approximated_by_low_deg_poly (p := p) hr (Crem rem)
    have hd_eq : (Crem rem).depth ≤ d := by rw [(hCrem_ds rem).1]; exact hdepth
    have hs_eq : (Crem rem).size ≤ S := by rw [(hCrem_ds rem).2]; exact hsize
    refine ⟨P, MultilinearPoly.degLe_mono hPdeg (Nat.pow_le_pow_right hbase_pos hd_eq), ?_⟩
    have hfeq : (Finset.univ.filter fun x : Fin n → Bool =>
        MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (decide (hammingWeight x % q = rem.val))) =
        Finset.univ.filter fun x : Fin n → Bool =>
          MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing ((Crem rem).eval x) := by
      ext x; simp [hCrem_eval rem x]
    rw [hfeq]
    exact Nat.le_trans hPerr (Nat.mul_le_mul_right _ hs_eq)
  choose Ps hPs_deg hPs_err using hexP
  let bad : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool =>
      ∃ rem : Fin q, MultilinearPoly.eval (Ps rem) (MultilinearPoly.boolVecToRing x) ≠
        MultilinearPoly.boolToRing (decide (hammingWeight x % q = rem.val))
  let G : Finset (Fin n → Bool) := Finset.univ \ bad
  have hbad_sub : bad ⊆ Finset.univ.biUnion fun rem : Fin q =>
      Finset.univ.filter fun x : Fin n → Bool =>
        MultilinearPoly.eval (Ps rem) (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (decide (hammingWeight x % q = rem.val)) := by
    intro x hx
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    obtain ⟨rem, hne_x⟩ := hx
    exact ⟨rem, hne_x⟩
  have hbad_card : p ^ r * bad.card ≤ q * S * 2 ^ n := by
    have hcard_le : bad.card ≤ ∑ rem : Fin q,
        (Finset.univ.filter fun x : Fin n → Bool =>
          MultilinearPoly.eval (Ps rem) (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing (decide (hammingWeight x % q = rem.val))).card :=
      Nat.le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    calc p ^ r * bad.card
          ≤ p ^ r * ∑ rem : Fin q, _ := Nat.mul_le_mul_left _ hcard_le
      _ = ∑ rem : Fin q, p ^ r * _ := Finset.mul_sum _ _ _
      _ ≤ ∑ _rem : Fin q, S * 2 ^ n := Finset.sum_le_sum fun rem _ => hPs_err rem
      _ = q * S * 2 ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have h4bad : 4 * bad.card ≤ 2 ^ n := by
    have hpr_pos : 0 < p ^ r := Nat.pow_pos (Fact.out : p.Prime).pos
    have hmul : p ^ r * (4 * bad.card) ≤ p ^ r * 2 ^ n := by
      calc p ^ r * (4 * bad.card)
            = 4 * (p ^ r * bad.card) := by ring
        _ ≤ 4 * (q * S * 2 ^ n) := Nat.mul_le_mul_left 4 hbad_card
        _ = (4 * q * S) * 2 ^ n := by ring
        _ ≤ p ^ r * 2 ^ n := Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_left hmul hpr_pos
  have hG_card : 3 * 2 ^ n ≤ 4 * G.card := by
    have htot : G.card + bad.card = 2 ^ n := by
      dsimp only [G]
      rw [Finset.card_sdiff, Finset.inter_univ]
      have hcard_u : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hcard_u]
      have hle_b : bad.card ≤ 2 ^ n := by
        rw [← hcard_u]; exact Finset.card_le_univ bad
      omega
    omega
  have hG_agree : ∀ x ∈ G, ∀ rem : Fin q,
      MultilinearPoly.eval (Ps rem) (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing (decide (hammingWeight x % q = rem.val)) := by
    intro x hx rem
    have hnot : x ∉ bad := (Finset.mem_sdiff.mp hx).2
    by_contra hne_x
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨rem, hne_x⟩⟩)
  have hdim := smolensky_modQ_dimension_bound (p := p) hq hne Ps hPs_deg G hG_agree
  have htail := sum_choose_lt_three_quarters (n := n) (D := D) hn
  omega

private theorem exists_exp_beats_poly (A E : Nat) :
    ∃ m : Nat, 1 ≤ m ∧ (A * m + 1) ^ E < 2 ^ m := by
  let c := A + 2
  have hlin_lt_pow : ∀ K : Nat, ∃ t : Nat, 1 ≤ t ∧ K * t < 2 ^ t := by
    intro K
    refine ⟨2 * K + 5, by omega, ?_⟩
    have hsq : ∀ u : Nat, 3 ≤ u → u ^ 2 < 2 ^ (u + 2) := by
      intro u hu
      induction u with
      | zero => omega
      | succ u ih =>
          by_cases hu3 : u < 3
          · interval_cases u <;> norm_num
          · have ih' := ih (by omega)
            have h1 : (u + 1) ^ 2 ≤ 2 * u ^ 2 := by nlinarith
            calc (u + 1) ^ 2 ≤ 2 * u ^ 2 := h1
              _ < 2 * 2 ^ (u + 2) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
              _ = 2 ^ (u + 1 + 2) := by rw [pow_succ]; ring
    have hge3 : 3 ≤ 2 * K + 3 := by omega
    have h1 := hsq (2 * K + 3) hge3
    have h2 : K * (2 * K + 5) ≤ (2 * K + 3) ^ 2 := by nlinarith
    exact Nat.lt_of_le_of_lt h2 (by simpa [show 2 * K + 3 + 2 = 2 * K + 5 by omega] using h1)
  obtain ⟨t, ht1, hKt⟩ := hlin_lt_pow ((c + 1) * E + 1)
  let m := 2 ^ t
  have hm1 : 1 ≤ m := Nat.one_le_pow t 2 (by omega)
  refine ⟨m, hm1, ?_⟩
  have hAm : A * m + 1 ≤ c * m := by
    have : 1 ≤ m := hm1
    dsimp only [c]; nlinarith
  have hc_le : c ≤ 2 ^ c := Nat.le_of_lt (Nat.lt_two_pow_self (n := c))
  have hcm : c * m ≤ 2 ^ (c + t) := by
    calc c * m ≤ 2 ^ c * 2 ^ t := Nat.mul_le_mul_right m hc_le
      _ = 2 ^ (c + t) := (pow_add 2 c t).symm
  have hexp : (c + t) * E < m := by
    have hct : c + t ≤ (c + 1) * t := by
      have : c ≤ c * t := Nat.le_mul_of_pos_right c ht1
      nlinarith
    calc (c + t) * E ≤ ((c + 1) * t) * E := Nat.mul_le_mul_right E hct
      _ = ((c + 1) * E) * t := by ring
      _ ≤ ((c + 1) * E + 1) * t := Nat.mul_le_mul_right t (by omega)
      _ < 2 ^ t := hKt
  calc (A * m + 1) ^ E
        ≤ (c * m) ^ E := Nat.pow_le_pow_left hAm E
    _ ≤ (2 ^ (c + t)) ^ E := Nat.pow_le_pow_left hcm E
    _ = 2 ^ ((c + t) * E) := (pow_mul 2 (c + t) E).symm
    _ < 2 ^ m := Nat.pow_lt_pow_right (by omega) hexp

/-- **Theorem 2b (Smolensky `1987`: `MOD_q ∉ AC⁰[p]` for All Distinct Primes `p ≠ q`):**
No constant-depth, polynomial-size family of `AC0ModPCircuit p n` circuits computes `MOD_q` on all
input lengths `n`. -/
theorem modQ_not_in_ac0ModP {p q : Nat} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q)
    (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n)
    (hdepth : ∀ n, (C n).depth ≤ d)
    (hsize : ∀ n, (C n).size ≤ (n + 2) ^ k) :
    ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x := by
  intro hcomp
  let B := (k + k * (q + 3) + 4 * q + 3) * (p - 1) + 4
  obtain ⟨m, hm1, hbeat⟩ := exists_exp_beats_poly (4 * B) (2 * d + 3)
  let n := 2 ^ m
  let r := k * (m + q + 3) + 4 * q + 3
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hBm : 4 ≤ B * m := by
    have hB4 : 4 ≤ B := by dsimp only [B]; omega
    exact Nat.le_trans hB4 (Nat.le_mul_of_pos_right B hm1)
  have hr_bd : r * (p - 1) ≤ B * m + 1 := by
    have hrm : r ≤ (k + k * (q + 3) + 4 * q + 3) * m := by
      dsimp only [r]
      have h1 : k * (q + 3) + 4 * q + 3 ≤ (k * (q + 3) + 4 * q + 3) * m :=
        Nat.le_mul_of_pos_right _ hm1
      nlinarith
    have := Nat.mul_le_mul_right (p - 1) hrm
    dsimp only [B]; nlinarith
  have hn_gt : 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n := by
    have h4B : 4 ≤ 4 * B * m + 1 := by
      have : 4 * B * m = 4 * (B * m) := by ring
      omega
    have hpow_le : (r * (p - 1)) ^ d ≤ (4 * B * m + 1) ^ d := by
      have hle1 : B * m + 1 ≤ 4 * B * m + 1 := by
        have : 4 * B * m = 4 * (B * m) := by ring
        omega
      exact Nat.pow_le_pow_left (Nat.le_trans hr_bd hle1) d
    have hpos_d : 1 ≤ (4 * B * m + 1) ^ d := Nat.pow_pos (by omega)
    have hstep1 : 2 * (r * (p - 1)) ^ d + 1 ≤ (4 * B * m + 1) ^ (d + 1) := by
      calc 2 * (r * (p - 1)) ^ d + 1
            ≤ 3 * (4 * B * m + 1) ^ d := by omega
        _ ≤ (4 * B * m + 1) * (4 * B * m + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
        _ = (4 * B * m + 1) ^ (d + 1) := (pow_succ' _ d).symm
    calc 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2
          ≤ (4 * B * m + 1) * ((4 * B * m + 1) ^ (d + 1)) ^ 2 :=
            Nat.mul_le_mul h4B (Nat.pow_le_pow_left hstep1 2)
      _ = (4 * B * m + 1) ^ (2 * d + 3) := by
            rw [← pow_mul, ← pow_succ']
            congr 1; omega
      _ < n := hbeat
  have hlb := modQ_ac0ModP_exp_lower_bound (p := p) hq hne hr1 hn_gt
    (C (n + q)) (hdepth (n + q)) (hsize (n + q)) (hcomp (n + q))
  have hub : 4 * q * (n + q + 2) ^ k ≤ p ^ r := by
    have hq2 : q + 2 ≤ 2 ^ (q + 2) := Nat.le_of_lt (Nat.lt_two_pow_self (n := q + 2))
    have hbase : n + q + 2 ≤ 2 ^ (m + q + 3) := by
      have hm_le : 2 ^ m ≤ 2 ^ (m + q + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hq_le : 2 ^ (q + 2) ≤ 2 ^ (m + q + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      calc n + q + 2 = 2 ^ m + (q + 2) := by dsimp only [n]; omega
        _ ≤ 2 ^ (m + q + 2) + 2 ^ (m + q + 2) := Nat.add_le_add hm_le (Nat.le_trans hq2 hq_le)
        _ = 2 ^ (m + q + 3) := by rw [show m + q + 3 = (m + q + 2) + 1 by omega, pow_succ]; ring
    have h4q : 4 * q ≤ 2 ^ (4 * q + 3) := by
      have := Nat.lt_two_pow_self (n := 4 * q + 3)
      omega
    have h2r : 4 * q * (n + q + 2) ^ k ≤ 2 ^ r := by
      calc 4 * q * (n + q + 2) ^ k
            ≤ 2 ^ (4 * q + 3) * (2 ^ (m + q + 3)) ^ k :=
              Nat.mul_le_mul h4q (Nat.pow_le_pow_left hbase k)
        _ = 2 ^ (4 * q + 3) * 2 ^ (k * (m + q + 3)) := by rw [← pow_mul, mul_comm (m + q + 3) k]
        _ = 2 ^ r := by rw [← pow_add]; congr 1; dsimp only [r]; omega
    exact Nat.le_trans h2r (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r)
  omega

private def modQFromMajThresh {p n : Nat} (M : AC0ModPCircuit p (2 * n)) (k : Nat) :
    AC0ModPCircuit p n :=
  if k ≤ n then
    M.substWires fun j =>
      if hj : j.val < n then .var ⟨j.val, hj⟩
      else .const (decide (j.val - n < n - k))
  else .const false

/-- Constant-depth `AC⁰` reduction from `MOD_q` to `MAJ`: given a circuit `M : AC0ModPCircuit p (2 * n)`
computing `MAJ_{2n}`, produces a circuit of depth `≤ M.depth + 2` and size
`≤ 1 + (n + 1) * (2 * M.size + 2)` computing `MOD_q` on `n` bits. -/
def modQFromMaj {p q n : Nat} (M : AC0ModPCircuit p (2 * n)) : AC0ModPCircuit p n :=
  .bigOr (((List.range (n + 1)).filter fun k => decide (k % q = 0)).map fun k =>
    .bigAnd [modQFromMajThresh M k, .neg (modQFromMajThresh M (k + 1))])

/-- Correctness, depth bound, and size bound of the `MOD_q ≤_{AC⁰} MAJ` reduction `modQFromMaj`. -/
theorem modQFromMaj_spec {p q n : Nat} (M : AC0ModPCircuit p (2 * n))
    (hM : ∀ z : Fin (2 * n) → Bool, M.eval z = majFin (2 * n) z) :
    (modQFromMaj (q := q) M).depth ≤ M.depth + 2 ∧
    (modQFromMaj (q := q) M).size ≤ 1 + (n + 1) * (2 * M.size + 2) ∧
    ∀ x : Fin n → Bool, (modQFromMaj (q := q) M).eval x = modQFin q n x := by
  have hthresh_ds : ∀ k, (modQFromMajThresh M k).depth ≤ M.depth ∧ (modQFromMajThresh M k).size ≤ M.size := fun k => by
    dsimp only [modQFromMajThresh]
    split_ifs
    · have hds := AC0ModPCircuit.depth_size_substWires_leaf
        (fun j : Fin (2 * n) => if hj : j.val < n then (.var ⟨j.val, hj⟩ : AC0ModPCircuit p n)
          else .const (decide (j.val - n < n - k)))
        (fun j => by split_ifs <;> rfl) (fun j => by split_ifs <;> rfl) M
      exact ⟨Nat.le_of_eq hds.1, Nat.le_of_eq hds.2⟩
    · exact ⟨Nat.zero_le _, M.size_pos⟩
  have hthresh_eval : ∀ k (x : Fin n → Bool),
      (modQFromMajThresh M k).eval x = decide (k ≤ hammingWeight x) := by
    intro k x
    dsimp only [modQFromMajThresh]
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceIte]
      rw [AC0ModPCircuit.eval_substWires, hM]
      dsimp only [majFin]
      have hwt : hammingWeight (fun j : Fin (2 * n) =>
          (if hj : j.val < n then (AC0ModPCircuit.var (p := p) ⟨j.val, hj⟩)
           else .const (decide (j.val - n < n - k))).eval x) =
          hammingWeight x + (n - k) := by
        dsimp only [hammingWeight]
        rw [Finset.card_filter, Finset.card_filter]
        have h2n : 2 * n = n + n := by omega
        let e : Fin (n + n) ≃ Fin (2 * n) := (Fin.castOrderIso h2n.symm).toEquiv
        rw [← Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ)
            (fun _ => by simp) (fun _ _ => rfl), Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [e, AC0ModPCircuit.eval]
        · have hpad : (∑ i : Fin n, if (if hj : (e (Fin.natAdd n i)).val < n
              then (AC0ModPCircuit.var (p := p) ⟨(e (Fin.natAdd n i)).val, hj⟩)
              else .const (decide ((e (Fin.natAdd n i)).val - n < n - k))).eval x = true then 1 else 0) =
              ∑ i : Fin n, if i.val < n - k then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [e, AC0ModPCircuit.eval]
          rw [hpad, ← Finset.card_filter]
          have himg : (Finset.univ.filter fun i : Fin n => i.val < n - k).image Fin.val =
              Finset.range (n - k) := by
            ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
          calc (Finset.univ.filter fun i : Fin n => i.val < n - k).card
                = ((Finset.univ.filter fun i : Fin n => i.val < n - k).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ = (Finset.range (n - k)).card := by rw [himg]
            _ = n - k := Finset.card_range _
      rw [hwt]
      exact decide_eq_decide.mpr (by omega)
    · simp only [hk, ↓reduceIte, AC0ModPCircuit.eval]
      have hwle : hammingWeight x ≤ n := by
        dsimp only [hammingWeight]
        calc (Finset.univ.filter fun i : Fin n => x i = true).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      exact (decide_eq_false (by omega)).symm
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [modQFromMaj, AC0ModPCircuit.depth]
    have hchild : ∀ c ∈ (((List.range (n + 1)).filter fun k => decide (k % q = 0)).map fun k =>
        AC0ModPCircuit.bigAnd [modQFromMajThresh M k, .neg (modQFromMajThresh M (k + 1))]),
        c.depth ≤ M.depth + 1 := by
      intro c hc
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
      have h1 := (hthresh_ds k).1
      have h2 := (hthresh_ds (k + 1)).1
      omega
    have hm := AC0ModPCircuit.listMaxDepth_le (M.depth + 1) _ hchild
    omega
  · dsimp only [modQFromMaj, AC0ModPCircuit.size]
    have hchild : ∀ c ∈ (((List.range (n + 1)).filter fun k => decide (k % q = 0)).map fun k =>
        AC0ModPCircuit.bigAnd [modQFromMajThresh M k, .neg (modQFromMajThresh M (k + 1))]),
        c.size ≤ 2 * M.size + 2 := by
      intro c hc
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
      have h1 := (hthresh_ds k).2
      have h2 := (hthresh_ds (k + 1)).2
      omega
    have hsum := AC0ModPCircuit.listSumSize_le (2 * M.size + 2) _ hchild
    have hlen : (((List.range (n + 1)).filter fun k => decide (k % q = 0)).map fun k =>
        AC0ModPCircuit.bigAnd [modQFromMajThresh M k, .neg (modQFromMajThresh M (k + 1))]).length ≤
        n + 1 := by
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have hmul := Nat.mul_le_mul_right (2 * M.size + 2) hlen
    omega
  · intro x
    dsimp only [modQFromMaj, AC0ModPCircuit.eval]
    rw [AC0ModPCircuit.evalListAny_eq, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_def,
      AC0ModPCircuit.eval, AC0ModPCircuit.evalListAll_eq, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', hthresh_eval, decide_eq_true_eq,
      decide_eq_false_iff_not, modQFin]
    constructor
    · rintro ⟨k, ⟨_, hkmod⟩, ⟨hge, hnot⟩⟩
      have heq : hammingWeight x = k := by omega
      rwa [heq]
    · intro hmod
      have hwle : hammingWeight x ≤ n := by
        dsimp only [hammingWeight]
        calc (Finset.univ.filter fun i : Fin n => x i = true).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      exact ⟨hammingWeight x, ⟨by omega, hmod⟩, ⟨Nat.le_refl _, by omega⟩⟩

/-- Every prime `p` admits an explicit distinct prime `q ≠ p` (`3` if `p = 2`, else `2`). -/
def distinctPrime (p : Nat) : Nat :=
  if p = 2 then 3 else 2

/-- `distinctPrime p` is prime and differs from `p`. -/
theorem distinctPrime_spec (p : Nat) : (distinctPrime p).Prime ∧ p ≠ distinctPrime p := by
  dsimp only [distinctPrime]
  split_ifs with h
  · subst h; exact ⟨by decide, by decide⟩
  · exact ⟨by decide, h⟩

/-- **Theorem 2c (Explicit Exponential Smolensky Lower Bound for `MAJ` in `AC⁰[p]`):**
For every prime `p`, any `AC0ModPCircuit p (2 * (n + q))` (with `q = distinctPrime p`) computing
`MAJ` of depth `≤ d` and size `≤ S` must satisfy
`p ^ r < 4 * q * (1 + (n + q + 1) * (2 * S + 2))` for every `r ≥ 1` with
`4 * (2 * (r * (p - 1)) ^ (d + 2) + 1) ^ 2 < n`. -/
theorem maj_ac0ModP_exp_lower_bound {p n d r S : Nat} [Fact p.Prime] (hr : 1 ≤ r)
    (hn : 4 * (2 * (r * (p - 1)) ^ (d + 2) + 1) ^ 2 < n)
    (M : AC0ModPCircuit p (2 * (n + distinctPrime p)))
    (hdepth : M.depth ≤ d) (hsize : M.size ≤ S)
    (hcomp : ∀ z : Fin (2 * (n + distinctPrime p)) → Bool, M.eval z = majFin (2 * (n + distinctPrime p)) z) :
    p ^ r < 4 * distinctPrime p * (1 + (n + distinctPrime p + 1) * (2 * S + 2)) := by
  obtain ⟨hq, hne⟩ := distinctPrime_spec p
  have hspec := modQFromMaj_spec (q := distinctPrime p) M hcomp
  refine modQ_ac0ModP_exp_lower_bound (p := p) hq hne hr hn (modQFromMaj M)
    (Nat.le_trans hspec.1 (Nat.add_le_add_right hdepth 2))
    (Nat.le_trans hspec.2.1 (by
      have h1 : 2 * M.size + 2 ≤ 2 * S + 2 := by omega
      have h2 := Nat.mul_le_mul_left (n + distinctPrime p + 1) h1
      omega))
    hspec.2.2

/-- **Theorem 2d (Smolensky `1987`: `MAJ ∉ AC⁰[p]` for Every Prime `p`):**
No constant-depth, polynomial-size family of `AC0ModPCircuit p n` circuits computes `MAJ` on all
input lengths `n`. -/
theorem maj_not_in_ac0ModP {p : Nat} [Fact p.Prime] (d k : Nat)
    (M : (n : Nat) → AC0ModPCircuit p n)
    (hdepth : ∀ n, (M n).depth ≤ d)
    (hsize : ∀ n, (M n).size ≤ (n + 2) ^ k) :
    ¬ ∀ (n : Nat) (x : Fin n → Bool), (M n).eval x = majFin n x := by
  intro hcomp
  obtain ⟨hq, hne⟩ := distinctPrime_spec p
  let q := distinctPrime p
  let C : (n : Nat) → AC0ModPCircuit p n := fun n => modQFromMaj (q := q) (M (2 * n))
  refine modQ_not_in_ac0ModP (p := p) hq hne (d + 2) (2 * k + 4) C ?_ ?_ ?_
  · intro n
    have hspec := modQFromMaj_spec (q := q) (M (2 * n)) (hcomp (2 * n))
    exact Nat.le_trans hspec.1 (Nat.add_le_add_right (hdepth (2 * n)) 2)
  · intro n
    have hspec := modQFromMaj_spec (q := q) (M (2 * n)) (hcomp (2 * n))
    have hMsz : (M (2 * n)).size ≤ (2 * n + 2) ^ k := hsize (2 * n)
    have h2n : 2 * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
    have hpow : (2 * n + 2) ^ k ≤ (n + 2) ^ (2 * k) := by
      calc (2 * n + 2) ^ k ≤ ((n + 2) ^ 2) ^ k := Nat.pow_le_pow_left h2n k
        _ = (n + 2) ^ (2 * k) := (pow_mul (n + 2) 2 k).symm
    have hpos : 1 ≤ (n + 2) ^ (2 * k) := Nat.pow_pos (by omega)
    have hn2 : 2 ≤ n + 2 := by omega
    calc (C n).size
          ≤ 1 + (n + 1) * (2 * (M (2 * n)).size + 2) := hspec.2.1
      _ ≤ 1 + (n + 2) * (4 * (n + 2) ^ (2 * k)) := by
            have h1 : 2 * (M (2 * n)).size + 2 ≤ 4 * (n + 2) ^ (2 * k) := by omega
            have h2 := Nat.mul_le_mul (by omega : n + 1 ≤ n + 2) h1
            omega
      _ ≤ (n + 2) ^ 4 * (n + 2) ^ (2 * k) := by
            have h4 : 5 * (n + 2) ≤ (n + 2) ^ 4 := by
              have hsq : 4 ≤ (n + 2) ^ 2 := by nlinarith
              nlinarith
            have hstep : 1 + (n + 2) * (4 * (n + 2) ^ (2 * k)) ≤ 5 * (n + 2) * (n + 2) ^ (2 * k) := by
              nlinarith
            exact Nat.le_trans hstep (Nat.mul_le_mul_right _ h4)
      _ = (n + 2) ^ (2 * k + 4) := by rw [← pow_add]; congr 1; omega
  · intro n x
    exact (modQFromMaj_spec (q := q) (M (2 * n)) (hcomp (2 * n))).2.2 x

/-! ## Section 3: Pairwise Incomparability `V⁰[p] ⊬ MOD_q`, `V⁰[p] ⊬ MAJ`, & `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` -/

/-- Pure `Σ^B_0` specification `IsModQPrefix_q(X₀, X₁)` asserting that string `X₁` (of length
`q · |X₀|`) is the one-hot running modular-`q` count table:
`X₁[i · q + r] = true ↔ count(X₀[0..i]) % q = r` for all `i < |X₀|, r < q`. -/
def isModQPrefixForm (q : Nat) : SigmaB0Form :=
  let Q := numConst q
  let idx (i r : NumTerm) : NumTerm := .add (.mul i Q) r
  -- Base row `i = 0` when `0 < |X₀|`.
  let baseRow : SigmaB0Form :=
    .imp (.lt .zero (.len 0))
      (.bAll 3 Q
        (.and
          (.imp (.mem .zero 0) (.iff (.mem (idx .zero (.var 3)) 1) (.eq (.var 3) .one)))
          (.imp (.neg (.mem .zero 0)) (.iff (.mem (idx .zero (.var 3)) 1) (.eq (.var 3) .zero)))))
  -- Step `i → i + 1` when `i + 1 < |X₀|`.
  let stepRow : SigmaB0Form :=
    .bAll 2 (.len 0)
      (.imp (.lt (.add (.var 2) .one) (.len 0))
        (.bAll 3 Q
          (.and
            (.imp (.neg (.mem (.add (.var 2) .one) 0))
              (.iff (.mem (idx (.add (.var 2) .one) (.var 3)) 1)
                    (.mem (idx (.var 2) (.var 3)) 1)))
            (.imp (.mem (.add (.var 2) .one) 0)
              (.and
                (.imp (.lt (.add (.var 3) .one) Q)
                  (.iff (.mem (idx (.add (.var 2) .one) (.add (.var 3) .one)) 1)
                        (.mem (idx (.var 2) (.var 3)) 1)))
                (.imp (.eq (.add (.var 3) .one) Q)
                  (.iff (.mem (idx (.add (.var 2) .one) .zero) 1)
                        (.mem (idx (.var 2) (.var 3)) 1))))))))
  .and baseRow stepRow

private theorem list_take_succ_countP (w : Word) (i : Nat) (hi : i < w.length) :
    (w.take (i + 1)).countP id = (w.take i).countP id + (if w[i]'hi then 1 else 0) := by
  have htake : w.take (i + 1) = w.take i ++ [w[i]'hi] := by
    induction w generalizing i with
    | nil => exact absurd hi (Nat.not_lt_zero _)
    | cons b ws ih =>
        cases i with
        | zero => rfl
        | succ i =>
            simp only [List.length_cons] at hi
            simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ,
              ih i (Nat.lt_of_succ_lt_succ hi)]
  rw [htake, List.countP_append]
  cases w[i]'hi <;> simp

/-- Any string `y` satisfying `isModQPrefixForm q` (`2 ≤ q`) on input `w` encodes the exact running
modular-`q` residue `decide ((w.take (i + 1)).countP id % q = r)` at index `i * q + r`. -/
theorem isModQPrefixForm_bit_eq {q : Nat} (hq2 : 2 ≤ q) (w y : Word)
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true) :
    ∀ i < w.length, ∀ r < q,
      OracleCircuit.lookup y (i * q + r) = decide ((w.take (i + 1)).countP id % q = r) := by
  dsimp only [isModQPrefixForm, satSigmaB0] at hsat
  simp only [Bool.and_eq_true, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0,
    NumTerm.eval, NumTerm.evalLen, numConst_evalLen, updateEnv_same,
    updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1), singleStr, ↓reduceIte,
    List.all_eq_true] at hsat
  intro i
  induction i with
  | zero =>
      intro h0 r hr
      have hb := hsat.1
      rw [decide_eq_true h0] at hb
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hb
      have hbr := hb r (List.mem_range.mpr hr)
      simp only [Bool.and_eq_true, Nat.zero_mul, Nat.zero_add] at hbr
      rw [list_take_succ_countP w 0 h0, List.take_zero, List.countP_nil, Nat.zero_add]
      cases hw0 : w[0]'h0 with
      | true =>
          have hmem0 : OracleCircuit.lookup w 0 = true := by
            dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h0, Option.getD_some, hw0]
          have h1 := hbr.1
          rw [hmem0] at h1
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h1
          rw [Nat.zero_mul, Nat.zero_add, h1]
          simp only [↓reduceIte, Nat.mod_eq_of_lt (by omega : 1 < q)]
          exact decide_eq_decide.mpr eq_comm
      | false =>
          have hmem0 : OracleCircuit.lookup w 0 = false := by
            dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h0, Option.getD_some, hw0]
          have h2 := hbr.2
          rw [hmem0] at h2
          simp only [Bool.not_false, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
          rw [Nat.zero_mul, Nat.zero_add, h2]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
          exact decide_eq_decide.mpr eq_comm
  | succ i ih =>
      intro hi r hr
      have hi0 : i < w.length := Nat.lt_of_succ_lt hi
      have hstep := hsat.2 i (List.mem_range.mpr hi0)
      simp only [decide_eq_true hi, Bool.not_true, Bool.false_or, List.all_eq_true] at hstep
      rw [list_take_succ_countP w (i + 1) hi]
      cases hw : w[i + 1]'hi with
      | false =>
          have hsr := hstep r (List.mem_range.mpr hr)
          simp only [Bool.and_eq_true, updateEnv_same,
            updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3)] at hsr
          have hmem : OracleCircuit.lookup w (i + 1) = false := by
            dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi, Option.getD_some, hw]
          have h1 := hsr.1
          rw [hmem] at h1
          simp only [Bool.not_false, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
          rw [h1, ih hi0 r hr]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      | true =>
          have hmem : OracleCircuit.lookup w (i + 1) = true := by
            dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi, Option.getD_some, hw]
          by_cases hr0 : r = 0
          · subst hr0
            have hsr := hstep (q - 1) (List.mem_range.mpr (by omega))
            simp only [Bool.and_eq_true, updateEnv_same,
              updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3)] at hsr
            have h2 := hsr.2
            rw [hmem] at h2
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
            have heq_q : q - 1 + 1 = q := by omega
            have h2b := h2.2
            rw [decide_eq_true heq_q] at h2b
            simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h2b
            rw [h2b, ih hi0 (q - 1) (by omega)]
            simp only [↓reduceIte]
            apply decide_eq_decide.mpr
            have hcmod : (w.take (i + 1)).countP id % q < q := Nat.mod_lt _ (by omega)
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
            constructor
            · intro hq1; rw [hq1, heq_q, Nat.mod_self]
            · intro h0
              by_cases hlt : (w.take (i + 1)).countP id % q + 1 < q
              · rw [Nat.mod_eq_of_lt hlt] at h0; omega
              · omega
          · have hsr := hstep (r - 1) (List.mem_range.mpr (by omega))
            simp only [Bool.and_eq_true, updateEnv_same,
              updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3)] at hsr
            have h2 := hsr.2
            rw [hmem] at h2
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
            have hr_eq : r - 1 + 1 = r := by omega
            have h2a := h2.1
            rw [hr_eq, decide_eq_true hr] at h2a
            simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h2a
            rw [h2a, ih hi0 (r - 1) (by omega)]
            simp only [↓reduceIte]
            apply decide_eq_decide.mpr
            have hcmod : (w.take (i + 1)).countP id % q < q := Nat.mod_lt _ (by omega)
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
            constructor
            · intro hr1; rw [hr1, hr_eq, Nat.mod_eq_of_lt hr]
            · intro hmod
              by_cases hlt : (w.take (i + 1)).countP id % q + 1 < q
              · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
              · have heq : (w.take (i + 1)).countP id % q + 1 = q := by omega
                rw [heq, Nat.mod_self] at hmod; omega

/-- **No `Σ^B_0[p]` Formula Defines `MOD_q` (`p ≠ q` Distinct Primes):** -/
theorem v0ModP_sigmaB0_cannot_define_modQ {p q : Nat} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q)
    (φ : SigmaB0ModPForm p) :
    ¬ ∀ w : Word, satSigmaB0ModP (fun _ => 0) (singleStr w) φ = decide (w.countP id % q = 0) := by
  intro hdef
  obtain ⟨d, k, hC⟩ := v0ModP_sigmaB0_to_ac0ModP (Fact.out : p.Prime).pos φ
  refine modQ_not_in_ac0ModP (p := p) hq hne d k
    (fun n => pwTranslateModP (Fact.out : p.Prime).pos n (fun _ => 0) φ)
    (fun n => (hC n).1) (fun n => (hC n).2.1) ?_
  intro n x
  let w : Word := List.ofFn x
  have hw : w.length = n := List.length_ofFn
  have hwf : wordToFin w hw = x := by
    funext i; dsimp only [wordToFin, w]; simp
  rw [← hwf, (hC n).2.2 w hw, hdef w]
  dsimp only [modQFin]
  rw [hammingWeight_wordToFin w hw]

/-- **Theorem 3 (`V⁰[p] ⊬ MOD_q` for All Distinct Primes `p ≠ q`):**
Unconditionally, `V⁰[p]` cannot prove `MOD_q` prefix comprehension
`∀X₀, ∃Y` (of length `q · |X₀|`), `IsModQPrefix_q(X₀, Y)`. -/
theorem v0_modp_cannot_prove_modq_comprehension (p q : Nat) [Fact p.Prime] (hq : q.Prime)
    (hne : p ≠ q) :
    IsEmpty (V0ModPSigmaB1Proof p [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) := by
  refine ⟨fun π => ?_⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, hFlen, hFsat, d, k, hAC0⟩ :=
    v0ModP_sigmaB1_witnessing_in_ac0ModP hp (.mul (numConst q) (.len 0))
      (toModP p (isModQPrefixForm q)) π
  let C : (n : Nat) → AC0ModPCircuit p n := fun n =>
    if n = 0 then .const true
    else pwTranslateModP hp n (updateEnv (fun _ => 0) F.bitVar ((n - 1) * q)) F.bitForm
  refine modQ_not_in_ac0ModP (p := p) hq hne d k C ?_ ?_ ?_
  · intro n
    dsimp only [C]; split_ifs with h0
    · exact Nat.zero_le d
    · have hi : (n - 1) * q < (NumTerm.mul (numConst q) (.len 0)).evalLen (fun _ => 0) (singleLen n) := by
        simp only [NumTerm.evalLen, numConst_evalLen, singleLen, ↓reduceIte]
        have hqpos : 0 < q := hq.pos
        have : (n - 1) * q + q = n * q := by
          cases n with | zero => omega | succ m => simp [Nat.succ_mul]
        nlinarith
      exact (hAC0 n ((n - 1) * q) hi).1
  · intro n
    dsimp only [C]; split_ifs with h0
    · exact Nat.pow_pos (by omega)
    · have hi : (n - 1) * q < (NumTerm.mul (numConst q) (.len 0)).evalLen (fun _ => 0) (singleLen n) := by
        simp only [NumTerm.evalLen, numConst_evalLen, singleLen, ↓reduceIte]
        have hqpos : 0 < q := hq.pos
        cases n with | zero => omega | succ m => simp; nlinarith
      exact (hAC0 n ((n - 1) * q) hi).2.1
  · intro n x
    let w : Word := List.ofFn x
    have hw : w.length = n := List.length_ofFn
    have hwf : wordToFin w hw = x := by
      funext i; dsimp only [wordToFin, w]; simp
    dsimp only [C]
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte, AC0ModPCircuit.eval, modQFin, hammingWeight]
      simp
    · simp only [h0, ↓reduceIte]
      have hi : (n - 1) * q < (NumTerm.mul (numConst q) (.len 0)).evalLen (fun _ => 0) (singleLen n) := by
        simp only [NumTerm.evalLen, numConst_evalLen, singleLen, ↓reduceIte]
        have hqpos : 0 < q := hq.pos
        cases n with | zero => omega | succ m => simp; nlinarith
      rw [← hwf, (hAC0 n ((n - 1) * q) hi).2.2 w hw]
      have hsat0 : satSigmaB0 (fun _ => 0)
          (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w)))
          (isModQPrefixForm q) = true := by
        rw [← satSigmaB0ModP_toModP p]; exact hFsat w
      have hbit := isModQPrefixForm_bit_eq hq.two_le w (F.eval (fun _ => 0) (singleStr w)) hsat0
        (n - 1) (by omega) 0 hq.pos
      rw [Nat.add_zero] at hbit
      rw [hbit, show n - 1 + 1 = w.length by omega, List.take_length, ← hammingWeight_wordToFin w hw]
      rfl

/-- Explicit `Σ^B_0[q]` formula defining `MOD_q` on the input string `X₀`. -/
def modQSigmaB0Form (q : Nat) : SigmaB0ModPForm q :=
  .modP_zero 0 (.len 0) (.mem (.var 0) 0)

/-- `modQSigmaB0Form q` computes `MOD_q` on every input word `w`. -/
theorem satSigmaB0ModP_modQSigmaB0Form (q : Nat) (w : Word) :
    satSigmaB0ModP (fun _ => 0) (singleStr w) (modQSigmaB0Form q) =
      decide (w.countP id % q = 0) := by
  dsimp only [modQSigmaB0Form, satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen]
  simp only [singleStr, ↓reduceIte, updateEnv_same]
  have hcnt : ((List.range w.length).countP fun i => OracleCircuit.lookup w i) = w.countP id := by
    have hmap : w = (List.range w.length).map (fun i => OracleCircuit.lookup w i) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup,
        List.getElem?_eq_getElem hi1, Option.getD_some]
    conv_rhs => rw [hmap]
    simp [List.countP_map]
  simp only [hcnt]

/-- Explicit `Σ^B_0[q]`-definable string function witnessing `isModQPrefixForm q` in `V⁰[q]`. -/
def modQPrefixStrDef (q : Nat) : SigmaB0ModPStrDef q :=
  let Q := numConst q
  { lenTerm := .mul Q (.len 0)
    bitVar := 5
    bitForm :=
      .bEx 6 (.len 0)
        (.bEx 7 Q
          (.and
            (.eq (.var 5) (.add (.mul (.var 6) Q) (.var 7)))
            (.modP_zero 8 (.add (.add (.var 6) .one) Q)
              (.or
                (.and (.lt (.var 8) (.add (.var 6) .one)) (.mem (.var 8) 0))
                (.le (.add (.add (.var 6) .one) (.var 7)) (.var 8)))))) }

private theorem list_countP_range_add_sep (m k : Nat) (f : Nat → Bool) :
    (List.range (m + k)).countP f =
      (List.range m).countP f + (List.range k).countP (fun j => f (m + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.countP_append, List.countP_append,
        ih, Nat.add_assoc]
      simp

/-- `V⁰[q]` directly witnesses `isModQPrefixForm q` via `modQPrefixStrDef q` for every `q ≥ 2`. -/
theorem v0_modq_witnesses_modq_prefix {q : Nat} (hq2 : 2 ≤ q) (w : Word) :
    let y := (modQPrefixStrDef q).eval (fun _ => 0) (singleStr w)
    y.length = q * w.length ∧
    satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true := by
  intro y
  have hylen : y.length = q * w.length := by
    dsimp only [y, modQPrefixStrDef]
    rw [SigmaB0ModPStrDef.eval_length]
    simp [NumTerm.eval, NumTerm.evalLen, singleStr]
  have hybit : ∀ i < w.length, ∀ r < q,
      OracleCircuit.lookup y (i * q + r) = decide ((w.take (i + 1)).countP id % q = r) := by
    intro i hi r hr
    dsimp only [y]
    rw [SigmaB0ModPStrDef.eval_lookup]
    have hlen_eval : (modQPrefixStrDef q).lenTerm.eval (fun _ => 0) (singleStr w) = q * w.length := by
      simp [modQPrefixStrDef, NumTerm.eval, NumTerm.evalLen, singleStr]
    have hlt_len : i * q + r < q * w.length := by
      have : (i + 1) * q ≤ w.length * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi)
      nlinarith
    rw [hlen_eval, decide_eq_true hlt_len, Bool.true_and]
    dsimp only [modQPrefixStrDef, satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen]
    simp only [numConst_evalLen, singleStr, ↓reduceIte, updateEnv_same]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    have hcount_calc : ∀ (i₀ r₀ : Nat), i₀ < w.length → r₀ < q →
        ((List.range (i₀ + 1 + q)).countP fun j =>
          (decide (j < i₀ + 1) && OracleCircuit.lookup w j) || decide (i₀ + 1 + r₀ ≤ j)) =
          (w.take (i₀ + 1)).countP id + (q - r₀) := by
      intro i₀ r₀ hi₀ hr₀
      rw [list_countP_range_add_sep]
      congr 1
      · have h1 : ((List.range (i₀ + 1)).countP fun j =>
            (decide (j < i₀ + 1) && OracleCircuit.lookup w j) || decide (i₀ + 1 + r₀ ≤ j)) =
            (List.range (i₀ + 1)).countP (fun j => OracleCircuit.lookup w j) := by
          have hcongr : ∀ l : List Nat, (∀ j ∈ l, j < i₀ + 1) →
              l.countP (fun j => (decide (j < i₀ + 1) && OracleCircuit.lookup w j) || decide (i₀ + 1 + r₀ ≤ j)) =
              l.countP (fun j => OracleCircuit.lookup w j) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a as ih =>
                intro ha
                have ha0 : a < i₀ + 1 := ha a List.mem_cons_self
                have hnot : ¬ (i₀ + 1 + r₀ ≤ a) := by omega
                simp only [List.countP_cons, decide_eq_true ha0, decide_eq_false hnot,
                  Bool.true_and, Bool.or_false, ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))]
          exact hcongr _ fun j hj => List.mem_range.mp hj
        rw [h1]
        have hmap : w.take (i₀ + 1) = (List.range (i₀ + 1)).map (fun j => OracleCircuit.lookup w j) := by
          apply List.ext_getElem (by simp [Nat.min_eq_left (Nat.succ_le_of_lt hi₀)])
          intro j hj1 _
          simp only [List.length_take] at hj1
          have hjw : j < w.length := by omega
          simp only [List.getElem_take, List.getElem_map, List.getElem_range, OracleCircuit.lookup,
            List.getElem?_eq_getElem hjw, Option.getD_some]
        conv_rhs => rw [hmap]
        simp [List.countP_map]
      · have h2 : ((List.range q).countP fun j =>
            (decide (i₀ + 1 + j < i₀ + 1) && OracleCircuit.lookup w (i₀ + 1 + j)) ||
              decide (i₀ + 1 + r₀ ≤ i₀ + 1 + j)) =
            (List.range q).countP (fun j => decide (r₀ ≤ j)) := by
          have hcongr : ∀ l : List Nat,
              l.countP (fun j => (decide (i₀ + 1 + j < i₀ + 1) && OracleCircuit.lookup w (i₀ + 1 + j)) ||
                decide (i₀ + 1 + r₀ ≤ i₀ + 1 + j)) =
              l.countP (fun j => decide (r₀ ≤ j)) := by
            intro l; induction l with
            | nil => rfl
            | cons a as ih =>
                have hnf : ¬ (i₀ + 1 + a < i₀ + 1) := by omega
                have hiff : decide (i₀ + 1 + r₀ ≤ i₀ + 1 + a) = decide (r₀ ≤ a) :=
                  decide_eq_decide.mpr (by omega)
                simp only [List.countP_cons, decide_eq_false hnf, Bool.false_and, Bool.false_or,
                  hiff, ih]
          exact hcongr _
        rw [h2]
        have hsplit : q = r₀ + (q - r₀) := by omega
        conv_lhs => rw [hsplit]
        rw [list_countP_range_add_sep]
        have hzero : ((List.range r₀).countP fun j => decide (r₀ ≤ j)) = 0 := by
          rw [List.countP_eq_zero]
          intro j hj; have := List.mem_range.mp hj; simp; omega
        have hall : ((List.range (q - r₀)).countP fun j => decide (r₀ ≤ r₀ + j)) = q - r₀ := by
          rw [List.countP_eq_length.mpr (fun j _ => decide_eq_true (Nat.le_add_right r₀ j)),
            List.length_range]
        rw [hzero, hall, Nat.zero_add]
    have hmod_iff : ∀ (c r₀ : Nat), r₀ < q → ((c + (q - r₀)) % q = 0 ↔ c % q = r₀) := by
      intro c r₀ hr₀
      have hc : c % q < q := Nat.mod_lt c (by omega)
      constructor
      · intro h0
        have h1 : (c % q + (q - r₀)) % q = 0 := by simpa [Nat.add_mod] using h0
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h1
        have ht2 : t < 2 := by
          by_contra hge; push Not at hge
          have : 2 * q ≤ q * t := by nlinarith
          omega
        interval_cases t <;> omega
      · intro heq
        calc (c + (q - r₀)) % q
              = (c % q + (q - r₀) % q) % q := Nat.add_mod _ _ _
          _ = (r₀ % q + (q - r₀) % q) % q := by rw [heq, Nat.mod_eq_of_lt hr₀]
          _ = (r₀ + (q - r₀)) % q := (Nat.add_mod _ _ _).symm
          _ = q % q := by rw [Nat.add_sub_of_le (Nat.le_of_lt hr₀)]
          _ = 0 := Nat.mod_self q
    constructor
    · rintro ⟨i₀, hi₀, r₀, hr₀, heq, hmod⟩
      simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 6),
        updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 7),
        updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 7)] at heq hmod
      have hi_eq : i₀ = i ∧ r₀ = r := by
        have h1 : (i₀ * q + r₀) / q = i₀ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr₀, Nat.zero_add]
        have h2 : (i * q + r) / q = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
        have hi' : i₀ = i := by rw [← h1, ← heq, h2]
        exact ⟨hi', by subst hi'; omega⟩
      obtain ⟨hi', hr'⟩ := hi_eq
      subst i₀; subst r₀
      simp only [updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 7),
        updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 8),
        updateEnv_ne _ _ (by decide : (7 : Nat) ≠ 8), updateEnv_same] at hmod
      rw [hcount_calc i r hi hr] at hmod
      exact (hmod_iff _ r hr).mp hmod
    · intro hmod
      refine ⟨i, hi, r, hr, ?_, ?_⟩
      · simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 6),
          updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 7),
          updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 7)]
      · simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 7),
          updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 8),
          updateEnv_ne _ _ (by decide : (7 : Nat) ≠ 8)]
        rw [hcount_calc i r hi hr]
        exact (hmod_iff _ r hr).mpr hmod
  refine ⟨hylen, ?_⟩
  dsimp only [isModQPrefixForm, satSigmaB0]
  simp only [Bool.and_eq_true, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0,
    NumTerm.eval, NumTerm.evalLen, numConst_evalLen, updateEnv_same,
    updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1), singleStr, ↓reduceIte,
    List.all_eq_true]
  constructor
  · cases h0 : decide (0 < w.length) with
    | false => rfl
    | true =>
        have hpos : 0 < w.length := of_decide_eq_true h0
        simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
        intro r hr
        have hr_lt : r < q := List.mem_range.mp hr
        simp only [Bool.and_eq_true, Nat.zero_mul, Nat.zero_add]
        have hy0 : OracleCircuit.lookup y r = decide ((w.take 1).countP id % q = r) := by
          simpa using hybit 0 hpos r hr_lt
        rw [hy0, list_take_succ_countP w 0 hpos, List.take_zero, List.countP_nil,
          Nat.zero_add]
        cases hw0 : w[0]'hpos with
        | true =>
            have hmem0 : OracleCircuit.lookup w 0 = true := by
              dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hpos, Option.getD_some, hw0]
            rw [hmem0]
            simp only [Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, and_true,
              beq_iff_eq, ↓reduceIte, Nat.mod_eq_of_lt (by omega : 1 < q)]
            exact decide_eq_decide.mpr eq_comm
        | false =>
            have hmem0 : OracleCircuit.lookup w 0 = false := by
              dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hpos, Option.getD_some, hw0]
            rw [hmem0]
            simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or, true_and,
              beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
            exact decide_eq_decide.mpr eq_comm
  · intro i hi
    have hi_lt : i < w.length := List.mem_range.mp hi
    cases h1 : decide (i + 1 < w.length) with
    | false => rfl
    | true =>
        have hlt1 : i + 1 < w.length := of_decide_eq_true h1
        simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
        intro r hr
        have hr_lt : r < q := List.mem_range.mp hr
        simp only [Bool.and_eq_true, updateEnv_same, updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3)]
        cases hw : w[i + 1]'hlt1 with
        | false =>
            have hmem : OracleCircuit.lookup w (i + 1) = false := by
              dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hlt1, Option.getD_some, hw]
            rw [hmem]
            simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, and_true, beq_iff_eq]
            rw [hybit (i + 1) hlt1 r hr_lt, hybit i hi_lt r hr_lt,
              list_take_succ_countP w (i + 1) hlt1, hw]
            simp
        | true =>
            have hmem : OracleCircuit.lookup w (i + 1) = true := by
              dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hlt1, Option.getD_some, hw]
            rw [hmem]
            simp only [Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, true_and,
              Bool.and_eq_true]
            constructor
            · cases hr1 : decide (r + 1 < q) with
              | false => rfl
              | true =>
                  have hr1_lt : r + 1 < q := of_decide_eq_true hr1
                  simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
                  rw [hybit (i + 1) hlt1 (r + 1) hr1_lt, hybit i hi_lt r hr_lt,
                    list_take_succ_countP w (i + 1) hlt1, hw]
                  simp only [↓reduceIte]
                  apply decide_eq_decide.mpr
                  have hc : (w.take (i + 1)).countP id % q < q := Nat.mod_lt _ (by omega)
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
                  constructor
                  · intro hmod
                    by_cases hlt : (w.take (i + 1)).countP id % q + 1 < q
                    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
                    · have heq : (w.take (i + 1)).countP id % q + 1 = q := by omega
                      rw [heq, Nat.mod_self] at hmod; omega
                  · intro heq; rw [heq, Nat.mod_eq_of_lt hr1_lt]
            · cases hrq : decide (r + 1 = q) with
              | false => rfl
              | true =>
                  have hrq_eq : r + 1 = q := of_decide_eq_true hrq
                  simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
                  rw [hybit (i + 1) hlt1 0 (by omega), hybit i hi_lt r hr_lt,
                    list_take_succ_countP w (i + 1) hlt1, hw]
                  simp only [↓reduceIte]
                  apply decide_eq_decide.mpr
                  have hc : (w.take (i + 1)).countP id % q < q := Nat.mod_lt _ (by omega)
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
                  constructor
                  · intro h0
                    by_cases hlt : (w.take (i + 1)).countP id % q + 1 < q
                    · rw [Nat.mod_eq_of_lt hlt] at h0; omega
                    · omega
                  · intro heq; rw [heq, hrq_eq, Nat.mod_self]

/-- **Pairwise Incomparability of `V⁰[p]` and `V⁰[q]` (`p ≠ q` Distinct Primes):**
`V⁰[p]` cannot prove `MOD_q` comprehension (directly witnessed by `V⁰[q]`), and symmetrically
`V⁰[q]` cannot prove `MOD_p` comprehension (directly witnessed by `V⁰[p]`). -/
theorem v0_modp_modq_pairwise_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    IsEmpty (V0ModPSigmaB1Proof p [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
    (∀ w : Word,
      let y := (modQPrefixStrDef q).eval (fun _ => 0) (singleStr w)
      y.length = q * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true) ∧
    IsEmpty (V0ModPSigmaB1Proof q [] []
      [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))]) ∧
    (∀ w : Word,
      let y := (modQPrefixStrDef p).eval (fun _ => 0) (singleStr w)
      y.length = p * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true) :=
  ⟨v0_modp_cannot_prove_modq_comprehension p q Fact.out hne,
   v0_modq_witnesses_modq_prefix (Fact.out : q.Prime).two_le,
   v0_modp_cannot_prove_modq_comprehension q p Fact.out hne.symm,
   v0_modq_witnesses_modq_prefix (Fact.out : p.Prime).two_le⟩

/-! ### `NUMONES` / Majority Comprehension, `V⁰[p] ⊬ MAJ`, and `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` -/

/-- Pure `Σ^B_0` Cook–Nguyen `NUMONES` table specification `IsNumOnesTable(X₀, X₁)` asserting that
string `X₁` of length `(|X₀| + 1)²` satisfies `X₁[i · (|X₀| + 1) + c] ↔ count(X₀[0..i-1]) = c`
for all `i ≤ |X₀|, c ≤ |X₀|`. -/
def isNumOnesTableForm : SigmaB0Form :=
  let N1 : NumTerm := .add (.len 0) .one
  let idx (i c : NumTerm) : NumTerm := .add (.mul i N1) c
  let baseRow : SigmaB0Form :=
    .bAll 3 N1 (.iff (.mem (idx .zero (.var 3)) 1) (.eq (.var 3) .zero))
  let stepRow : SigmaB0Form :=
    .bAll 2 (.len 0)
      (.and
        (.imp (.neg (.mem (.var 2) 0))
          (.bAll 3 N1
            (.iff (.mem (idx (.add (.var 2) .one) (.var 3)) 1)
                  (.mem (idx (.var 2) (.var 3)) 1))))
        (.imp (.mem (.var 2) 0)
          (.and
            (.neg (.mem (idx (.add (.var 2) .one) .zero) 1))
            (.bAll 3 (.len 0)
              (.iff (.mem (idx (.add (.var 2) .one) (.add (.var 3) .one)) 1)
                    (.mem (idx (.var 2) (.var 3)) 1))))))
  .and baseRow stepRow

/-- Length bounding term `(|X₀| + 1) · (|X₀| + 1)` for `isNumOnesTableForm`. -/
def numOnesLenTerm : NumTerm :=
  .mul (.add (.len 0) .one) (.add (.len 0) .one)

/-- Any string `y` satisfying `isNumOnesTableForm` on input `w` encodes the exact prefix Hamming
weight indicator `decide ((w.take i).countP id = c)` at index `i * (w.length + 1) + c`. -/
theorem isNumOnesTableForm_bit_eq (w y : Word)
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isNumOnesTableForm = true) :
    ∀ i ≤ w.length, ∀ c ≤ w.length,
      OracleCircuit.lookup y (i * (w.length + 1) + c) = decide ((w.take i).countP id = c) := by
  dsimp only [isNumOnesTableForm, satSigmaB0] at hsat
  simp only [Bool.and_eq_true, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0,
    NumTerm.eval, NumTerm.evalLen, updateEnv_same,
    updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1), singleStr, ↓reduceIte,
    List.all_eq_true] at hsat
  intro i
  induction i with
  | zero =>
      intro _ c hc
      have hb := hsat.1 c (List.mem_range.mpr (Nat.lt_succ_of_le hc))
      simp only [Nat.zero_mul, Nat.zero_add, beq_iff_eq] at hb
      rw [Nat.zero_mul, Nat.zero_add, hb, List.take_zero, List.countP_nil]
      exact decide_eq_decide.mpr eq_comm
  | succ i ih =>
      intro hi c hc
      have hi_lt : i < w.length := Nat.lt_of_succ_le hi
      have hstep := hsat.2 i (List.mem_range.mpr hi_lt)
      rw [list_take_succ_countP w i hi_lt]
      cases hw : w[i]'hi_lt with
      | false =>
          have hmem : OracleCircuit.lookup w i = false := by
            dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hw]
          have h1 := hstep.1
          rw [hmem] at h1
          simp only [Bool.not_false, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
          have h1c := h1 c (List.mem_range.mpr (Nat.lt_succ_of_le hc))
          simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3), beq_iff_eq] at h1c
          rw [h1c, ih (Nat.le_of_lt hi_lt) c hc]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      | true =>
          have hmem : OracleCircuit.lookup w i = true := by
            dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hw]
          have h2 := hstep.2
          rw [hmem] at h2
          simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h2
          cases c with
          | zero =>
              have h2a := h2.1
              have hf : OracleCircuit.lookup y ((i + 1) * (w.length + 1) + 0) = false := by
                cases hv : OracleCircuit.lookup y ((i + 1) * (w.length + 1) + 0) with
                | false => rfl
                | true => rw [hv] at h2a; cases h2a
              rw [hf]
              simp only [↓reduceIte]
              exact (decide_eq_false (by omega)).symm
          | succ c =>
              have h2b := h2.2 c (List.mem_range.mpr (by omega))
              simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3),
                beq_iff_eq] at h2b
              rw [h2b, ih (Nat.le_of_lt hi_lt) c (by omega)]
              simp only [↓reduceIte]
              exact decide_eq_decide.mpr (by omega)

/-- **No `Σ^B_0[p]` Formula Defines `MAJ` (for Every Prime `p`):** -/
theorem v0ModP_sigmaB0_cannot_define_maj {p : Nat} [Fact p.Prime] (φ : SigmaB0ModPForm p) :
    ¬ ∀ w : Word, satSigmaB0ModP (fun _ => 0) (singleStr w) φ = decide (w.length ≤ 2 * w.countP id) := by
  intro hdef
  obtain ⟨d, k, hC⟩ := v0ModP_sigmaB0_to_ac0ModP (Fact.out : p.Prime).pos φ
  refine maj_not_in_ac0ModP (p := p) d k
    (fun n => pwTranslateModP (Fact.out : p.Prime).pos n (fun _ => 0) φ)
    (fun n => (hC n).1) (fun n => (hC n).2.1) ?_
  intro n x
  let w : Word := List.ofFn x
  have hw : w.length = n := List.length_ofFn
  have hwf : wordToFin w hw = x := by
    funext i; dsimp only [wordToFin, w]; simp
  rw [← hwf, (hC n).2.2 w hw, hdef w, hw]
  dsimp only [majFin]
  rw [hammingWeight_wordToFin w hw]

/-- **Theorem 4 (`V⁰[p] ⊬ MAJ` / `NUMONES` for Every Prime `p`):**
Unconditionally, `V⁰[p]` cannot prove `NUMONES` / majority table comprehension
`∀X₀, ∃Y` (of length `(|X₀| + 1)²`), `IsNumOnesTable(X₀, Y)`. -/
theorem v0_modp_cannot_prove_majority_comprehension (p : Nat) [Fact p.Prime] :
    IsEmpty (V0ModPSigmaB1Proof p [] []
      [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) := by
  refine ⟨fun π => ?_⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, _, hFsat, d, k, hAC0⟩ :=
    v0ModP_sigmaB1_witnessing_in_ac0ModP hp numOnesLenTerm (toModP p isNumOnesTableForm) π
  let bitC (n c : Nat) : AC0ModPCircuit p n :=
    pwTranslateModP hp n (updateEnv (fun _ => 0) F.bitVar (n * (n + 1) + c)) F.bitForm
  let majC (n : Nat) : AC0ModPCircuit p n :=
    .bigOr (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n))
  refine maj_not_in_ac0ModP (p := p) (d + 1) (k + 2) majC ?_ ?_ ?_
  · intro n
    dsimp only [majC, AC0ModPCircuit.depth]
    have hchild : ∀ C ∈ (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n)),
        C.depth ≤ d := by
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      have hclt : c < n + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      have hi : n * (n + 1) + c < numOnesLenTerm.evalLen (fun _ => 0) (singleLen n) := by
        simp only [numOnesLenTerm, NumTerm.evalLen, singleLen, ↓reduceIte]; nlinarith
      exact (hAC0 n (n * (n + 1) + c) hi).1
    have hm := AC0ModPCircuit.listMaxDepth_le d _ hchild
    omega
  · intro n
    dsimp only [majC, AC0ModPCircuit.size]
    have hchild : ∀ C ∈ (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n)),
        C.size ≤ (n + 2) ^ k := by
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      have hclt : c < n + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      have hi : n * (n + 1) + c < numOnesLenTerm.evalLen (fun _ => 0) (singleLen n) := by
        simp only [numOnesLenTerm, NumTerm.evalLen, singleLen, ↓reduceIte]; nlinarith
      exact (hAC0 n (n * (n + 1) + c) hi).2.1
    have hsum := AC0ModPCircuit.listSumSize_le ((n + 2) ^ k) _ hchild
    have hlen : (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n)).length ≤
        n + 1 := by
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    calc 1 + AC0ModPCircuit.size.listSumSize _
          ≤ 1 + (n + 1) * (n + 2) ^ k := by
            have := Nat.mul_le_mul_right ((n + 2) ^ k) hlen; omega
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ k := by
            have h1 : 1 + (n + 1) * (n + 2) ^ k ≤ (n + 2) * (n + 2) ^ k := by nlinarith
            have h2 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
            exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
      _ = (n + 2) ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  · intro n x
    let w : Word := List.ofFn x
    have hw : w.length = n := List.length_ofFn
    have hwf : wordToFin w hw = x := by
      funext i; dsimp only [wordToFin, w]; simp
    dsimp only [majC, AC0ModPCircuit.eval]
    rw [AC0ModPCircuit.evalListAny_eq, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_def,
      decide_eq_true_eq, majFin]
    have hsat0 : satSigmaB0 (fun _ => 0)
        (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w)))
        isNumOnesTableForm = true := by
      rw [← satSigmaB0ModP_toModP p]; exact hFsat w
    have hbit_eq : ∀ c < n + 1,
        (bitC n c).eval x = decide (hammingWeight x = c) := by
      intro c hc
      have hi : n * (n + 1) + c < numOnesLenTerm.evalLen (fun _ => 0) (singleLen n) := by
        simp only [numOnesLenTerm, NumTerm.evalLen, singleLen, ↓reduceIte]; nlinarith
      dsimp only [bitC]
      rw [← hwf, (hAC0 n (n * (n + 1) + c) hi).2.2 w hw]
      have htb := isNumOnesTableForm_bit_eq w (F.eval (fun _ => 0) (singleStr w)) hsat0
        n (by omega) c (by omega)
      rw [hw] at htb
      rw [htb, show w.take n = w by rw [← hw]; exact List.take_length,
        ← hammingWeight_wordToFin w hw, hwf]
    constructor
    · rintro ⟨c, ⟨hclt, hmaj⟩, hct⟩
      rw [hbit_eq c hclt, decide_eq_true_eq] at hct
      rwa [hct]
    · intro hmaj
      have hwle : hammingWeight x ≤ n := by
        dsimp only [hammingWeight]
        calc (Finset.univ.filter fun i : Fin n => x i = true).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      refine ⟨hammingWeight x, ⟨Nat.lt_succ_of_le hwle, hmaj⟩, ?_⟩
      rw [hbit_eq (hammingWeight x) (Nat.lt_succ_of_le hwle)]
      exact decide_eq_true rfl

/-! ### `VTC⁰` (`SigmaB0TC0Form`, `VTC0SigmaB1Proof`) & 3-Level Strict Chain `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` -/

/-- Two-sorted `Σ^B_0(TC⁰)` formulas extending `SigmaB0Form` with bounded threshold counting
`bCountGe x bound thresh φ` ("at least `thresh` values of `x < bound` satisfy `φ`"). -/
inductive SigmaB0TC0Form where
  | eq (t₁ t₂ : NumTerm)
  | le (t₁ t₂ : NumTerm)
  | lt (t₁ t₂ : NumTerm)
  | mem (t : NumTerm) (X : Nat)
  | const (b : Bool)
  | neg (φ : SigmaB0TC0Form)
  | and (φ ψ : SigmaB0TC0Form)
  | or (φ ψ : SigmaB0TC0Form)
  | bAll (x : Nat) (bound : NumTerm) (φ : SigmaB0TC0Form)
  | bEx (x : Nat) (bound : NumTerm) (φ : SigmaB0TC0Form)
  | bCountGe (x : Nat) (bound thresh : NumTerm) (φ : SigmaB0TC0Form)
  deriving DecidableEq, Repr

/-- Computable truth evaluation of a `SigmaB0TC0Form` under two-sorted assignment `(ρ, σ)`. -/
def satSigmaB0TC0 (ρ : Nat → Nat) (σ : Nat → Word) : SigmaB0TC0Form → Bool
  | .eq t₁ t₂ => decide (t₁.eval ρ σ = t₂.eval ρ σ)
  | .le t₁ t₂ => decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)
  | .lt t₁ t₂ => decide (t₁.eval ρ σ < t₂.eval ρ σ)
  | .mem t X => OracleCircuit.lookup (σ X) (t.eval ρ σ)
  | .const b => b
  | .neg φ => !satSigmaB0TC0 ρ σ φ
  | .and φ ψ => satSigmaB0TC0 ρ σ φ && satSigmaB0TC0 ρ σ ψ
  | .or φ ψ => satSigmaB0TC0 ρ σ φ || satSigmaB0TC0 ρ σ ψ
  | .bAll x bound φ =>
      (List.range (bound.eval ρ σ)).all fun i => satSigmaB0TC0 (updateEnv ρ x i) σ φ
  | .bEx x bound φ =>
      (List.range (bound.eval ρ σ)).any fun i => satSigmaB0TC0 (updateEnv ρ x i) σ φ
  | .bCountGe x bound thresh φ =>
      decide (thresh.eval ρ σ ≤
        (List.range (bound.eval ρ σ)).countP fun i => satSigmaB0TC0 (updateEnv ρ x i) σ φ)

/-- Maximum number variable occurring in a `SigmaB0TC0Form`. -/
def SigmaB0TC0Form.maxVar : SigmaB0TC0Form → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .mem t _ => t.maxVar
  | .const _ => 0
  | .neg φ => φ.maxVar
  | .and φ ψ | .or φ ψ => max φ.maxVar ψ.maxVar
  | .bAll x b φ | .bEx x b φ => max x (max b.maxVar φ.maxVar)
  | .bCountGe x b k φ => max x (max (max b.maxVar k.maxVar) φ.maxVar)

/-- Faithful semantic embedding of `SigmaB0ModPForm p` (`V⁰[p]`) into `SigmaB0TC0Form` (`VTC⁰`)
for every `p ≥ 1`, translating `modP_zero x bound φ` into exact threshold counting
`∃m < bound + 1, (count ≥ m · p) ∧ ¬(count ≥ m · p + 1)`. -/
def modPToTC0 (p : Nat) : SigmaB0ModPForm p → SigmaB0TC0Form
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .mem t X => .mem t X
  | .const b => .const b
  | .neg φ => .neg (modPToTC0 p φ)
  | .and φ ψ => .and (modPToTC0 p φ) (modPToTC0 p ψ)
  | .or φ ψ => .or (modPToTC0 p φ) (modPToTC0 p ψ)
  | .bAll x b φ => .bAll x b (modPToTC0 p φ)
  | .bEx x b φ => .bEx x b (modPToTC0 p φ)
  | .modP_zero x b φ =>
      let m := max x (max b.maxVar φ.maxVar) + 1
      let φ' := modPToTC0 p φ
      .bEx m (.add b .one)
        (.and
          (.bCountGe x b (.mul (.var m) (numConst p)) φ')
          (.neg (.bCountGe x b (.add (.mul (.var m) (numConst p)) .one) φ')))

/-- `modPToTC0 p` preserves exact two-sorted semantics for every `p ≥ 1` (`V⁰[p] ⊆ VTC⁰`). -/
theorem satSigmaB0TC0_modPToTC0 {p : Nat} (hp : 1 ≤ p) (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat),
      satSigmaB0TC0 ρ σ (modPToTC0 p φ) = satSigmaB0ModP ρ σ φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, ρ => by
      dsimp only [modPToTC0, satSigmaB0TC0, satSigmaB0ModP]; rw [satSigmaB0TC0_modPToTC0 hp σ φ ρ]
  | .and φ ψ, ρ => by
      dsimp only [modPToTC0, satSigmaB0TC0, satSigmaB0ModP]
      rw [satSigmaB0TC0_modPToTC0 hp σ φ ρ, satSigmaB0TC0_modPToTC0 hp σ ψ ρ]
  | .or φ ψ, ρ => by
      dsimp only [modPToTC0, satSigmaB0TC0, satSigmaB0ModP]
      rw [satSigmaB0TC0_modPToTC0 hp σ φ ρ, satSigmaB0TC0_modPToTC0 hp σ ψ ρ]
  | .bAll x b φ, ρ => by
      dsimp only [modPToTC0, satSigmaB0TC0, satSigmaB0ModP]
      congr 1; funext i; exact satSigmaB0TC0_modPToTC0 hp σ φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [modPToTC0, satSigmaB0TC0, satSigmaB0ModP]
      congr 1; funext i; exact satSigmaB0TC0_modPToTC0 hp σ φ (updateEnv ρ x i)
  | .modP_zero x b φ, ρ => by
      let m := max x (max b.maxVar φ.maxVar) + 1
      have hmx : x ≠ m := by dsimp only [m]; omega
      have hmb : b.maxVar < m := by dsimp only [m]; omega
      have hmφ : φ.maxVar < m := by dsimp only [m]; omega
      dsimp only [modPToTC0, satSigmaB0TC0, satSigmaB0ModP]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, NumTerm.eval, NumTerm.evalLen,
        numConst_evalLen, updateEnv_same]
      have hcnt_eq : ∀ k : Nat,
          ((List.range (b.evalLen (updateEnv ρ m k) fun X => (σ X).length)).countP fun i =>
            satSigmaB0TC0 (updateEnv (updateEnv ρ m k) x i) σ (modPToTC0 p φ)) =
          ((List.range (b.evalLen ρ fun X => (σ X).length)).countP fun i =>
            satSigmaB0ModP (updateEnv ρ x i) σ φ) := by
        intro k
        rw [evalLen_update_above b ρ _ m k hmb]
        have hf : (fun i => satSigmaB0TC0 (updateEnv (updateEnv ρ m k) x i) σ (modPToTC0 p φ)) =
            (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) := by
          funext i
          rw [satSigmaB0TC0_modPToTC0 hp σ φ (updateEnv (updateEnv ρ m k) x i)]
          refine satSigmaB0ModP_congr_env σ φ _ _ fun y hy => ?_
          by_cases hyx : y = x
          · subst hyx; simp
          · have hym : y ≠ m := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hmφ)
            simp [updateEnv, hyx, hym]
        rw [hf]
      let cnt := (List.range (b.evalLen ρ fun X => (σ X).length)).countP fun i =>
        satSigmaB0ModP (updateEnv ρ x i) σ φ
      have hcnt_le : cnt ≤ b.evalLen ρ (fun X => (σ X).length) := by
        dsimp only [cnt]
        exact Nat.le_trans List.countP_le_length (by rw [List.length_range])
      constructor
      · rintro ⟨k, _, hge, hnot⟩
        rw [hcnt_eq k] at hge hnot
        have heq : cnt = k * p := by dsimp only [cnt] at *; omega
        exact decide_eq_true (by change cnt % p = 0; rw [heq]; exact Nat.mul_mod_left k p)
      · intro hmod
        have hmod' : cnt % p = 0 := of_decide_eq_true hmod
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod'
        have hk_le : k ≤ cnt := by
          calc k = k * 1 := (Nat.mul_one k).symm
            _ ≤ k * p := Nat.mul_le_mul_left k hp
            _ = cnt := by rw [Nat.mul_comm, ← hk]
        refine ⟨k, by omega, ?_, ?_⟩
        · rw [hcnt_eq k]; dsimp only [cnt] at hk; rw [hk, Nat.mul_comm]
        · rw [hcnt_eq k]; dsimp only [cnt] at hk; rw [hk, Nat.mul_comm]; omega

/-- Explicit `VTC⁰` (`SigmaB0TC0Form`) formula defining `MAJ` on the input string `X₀`. -/
def majTC0Form : SigmaB0TC0Form :=
  .bEx 1 (.add (.len 0) .one)
    (.and
      (.le (.len 0) (.add (.var 1) (.var 1)))
      (.bCountGe 2 (.len 0) (.var 1) (.mem (.var 2) 0)))

/-- `majTC0Form` defines `MAJ` on every input word `w`. -/
theorem vtc0_defines_maj (w : Word) :
    satSigmaB0TC0 (fun _ => 0) (singleStr w) majTC0Form =
      decide (w.length ≤ 2 * w.countP id) := by
  dsimp only [majTC0Form, satSigmaB0TC0, NumTerm.eval, NumTerm.evalLen]
  simp only [singleStr, ↓reduceIte, updateEnv_same]
  have hcnt : ((List.range w.length).countP fun i => OracleCircuit.lookup w i) = w.countP id := by
    have hmap : w = (List.range w.length).map (fun i => OracleCircuit.lookup w i) := by
      apply List.ext_getElem (by simp)
      intro i hi1 _
      simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup,
        List.getElem?_eq_getElem hi1, Option.getD_some]
    conv_rhs => rw [hmap]
    simp [List.countP_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  rw [hcnt]
  constructor
  · rintro ⟨c, _, hle, hc⟩; omega
  · intro hmaj
    exact ⟨w.countP id, Nat.lt_succ_of_le List.countP_le_length, by omega, Nat.le_refl _⟩

/-- Explicit `VTC⁰` (`SigmaB0TC0Form`) bit predicate witnessing `isNumOnesTableForm` (`NUMONES`). -/
def numOnesBitTC0Form : SigmaB0TC0Form :=
  let N1 : NumTerm := .add (.len 0) .one
  .bEx 6 N1
    (.bEx 7 N1
      (.and
        (.eq (.var 5) (.add (.mul (.var 6) N1) (.var 7)))
        (.and
          (.bCountGe 8 (.var 6) (.var 7) (.mem (.var 8) 0))
          (.neg (.bCountGe 8 (.var 6) (.add (.var 7) .one) (.mem (.var 8) 0))))))

/-- `VTC⁰` directly witnesses `isNumOnesTableForm` (`NUMONES`) on every input word `w`. -/
theorem vtc0_witnesses_numOnes (w : Word) :
    let y : Word := (List.range ((w.length + 1) * (w.length + 1))).map fun idx =>
      satSigmaB0TC0 (updateEnv (fun _ => 0) 5 idx) (singleStr w) numOnesBitTC0Form
    y.length = (w.length + 1) * (w.length + 1) ∧
    satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isNumOnesTableForm = true := by
  intro y
  have hylen : y.length = (w.length + 1) * (w.length + 1) := by simp [y]
  have hybit : ∀ i ≤ w.length, ∀ c ≤ w.length,
      OracleCircuit.lookup y (i * (w.length + 1) + c) = decide ((w.take i).countP id = c) := by
    intro i hi c hc
    have hlt : i * (w.length + 1) + c < (w.length + 1) * (w.length + 1) := by nlinarith
    dsimp only [y, OracleCircuit.lookup]
    rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_map,
      List.getElem_range]
    dsimp only [numOnesBitTC0Form, satSigmaB0TC0, NumTerm.eval, NumTerm.evalLen]
    simp only [singleStr, ↓reduceIte, updateEnv_same]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, updateEnv_same,
      updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 6),
      updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 7),
      updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 7)]
    have hcnt_take : ∀ i₀ ≤ w.length,
        ((List.range i₀).countP fun j => OracleCircuit.lookup w j) = (w.take i₀).countP id := by
      intro i₀ hi₀
      have hmap : w.take i₀ = (List.range i₀).map (fun j => OracleCircuit.lookup w j) := by
        apply List.ext_getElem (by simp [Nat.min_eq_left hi₀])
        intro j hj1 _
        simp only [List.length_take] at hj1
        have hjw : j < w.length := by omega
        simp only [List.getElem_take, List.getElem_map, List.getElem_range, OracleCircuit.lookup,
          List.getElem?_eq_getElem hjw, Option.getD_some]
      conv_rhs => rw [hmap]
      simp [List.countP_map]
    constructor
    · rintro ⟨i₀, hi₀, c₀, hc₀, heq, hge, hnot⟩
      have hdiv1 : (i₀ * (w.length + 1) + c₀) / (w.length + 1) = i₀ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hc₀, Nat.zero_add]
      have hdiv2 : (i * (w.length + 1) + c) / (w.length + 1) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _),
          Nat.div_eq_of_lt (Nat.lt_succ_of_le hc), Nat.zero_add]
      have hi_eq : i₀ = i := by rw [← hdiv1, ← heq, hdiv2]
      subst i₀
      have hc_eq : c₀ = c := by omega
      subst c₀
      rw [hcnt_take i hi] at hge hnot
      omega
    · intro heq
      refine ⟨i, Nat.lt_succ_of_le hi, c, Nat.lt_succ_of_le hc, rfl, ?_, ?_⟩
      · rw [hcnt_take i hi, heq]
      · rw [hcnt_take i hi, heq]; omega
  refine ⟨hylen, ?_⟩
  dsimp only [isNumOnesTableForm, satSigmaB0]
  simp only [Bool.and_eq_true, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0,
    NumTerm.eval, NumTerm.evalLen, updateEnv_same,
    updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1), singleStr, ↓reduceIte,
    List.all_eq_true]
  constructor
  · intro c hc
    have hcle : c ≤ w.length := Nat.le_of_lt_succ (List.mem_range.mp hc)
    simp only [Nat.zero_mul, Nat.zero_add, beq_iff_eq]
    have hy0 : OracleCircuit.lookup y c = decide ((w.take 0).countP id = c) := by
      simpa using hybit 0 (Nat.zero_le _) c hcle
    rw [hy0, List.take_zero, List.countP_nil]
    exact decide_eq_decide.mpr eq_comm
  · intro i hi
    have hi_lt : i < w.length := List.mem_range.mp hi
    cases hw : w[i]'hi_lt with
    | false =>
        have hmem : OracleCircuit.lookup w i = false := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hw]
        rw [hmem]
        simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, and_true,
          List.all_eq_true]
        intro c hc
        have hcle : c ≤ w.length := Nat.le_of_lt_succ (List.mem_range.mp hc)
        simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3), beq_iff_eq]
        rw [hybit (i + 1) (Nat.succ_le_of_lt hi_lt) c hcle, hybit i (Nat.le_of_lt hi_lt) c hcle,
          list_take_succ_countP w i hi_lt, hw]
        simp
    | true =>
        have hmem : OracleCircuit.lookup w i = true := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hw]
        rw [hmem]
        simp only [Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, true_and,
          Bool.and_eq_true, List.all_eq_true]
        constructor
        · rw [hybit (i + 1) (Nat.succ_le_of_lt hi_lt) 0 (Nat.zero_le _),
            list_take_succ_countP w i hi_lt, hw]
          simp only [↓reduceIte]
          have hf : decide ((w.take i).countP id + 1 = 0) = false := decide_eq_false (by omega)
          rw [hf]; rfl
        · intro c hc
          have hclt : c < w.length := List.mem_range.mp hc
          simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3), beq_iff_eq]
          rw [hybit (i + 1) (Nat.succ_le_of_lt hi_lt) (c + 1) (Nat.succ_le_of_lt hclt),
            hybit i (Nat.le_of_lt hi_lt) c (Nat.le_of_lt hclt),
            list_take_succ_countP w i hi_lt, hw]
          simp only [↓reduceIte]
          exact decide_eq_decide.mpr (by omega)

/-- Cook–Nguyen (`2010`, Chapter IX) bounded arithmetic `VTC⁰ = V⁰ + NUMONES` sequent calculus
(`VTC0SigmaB1Proof L Γ Δ`), extending `V0SigmaB1Proof` with the `NUMONES` table axiom. -/
inductive VTC0SigmaB1Proof :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0 {L Γ Δ} : V0SigmaB1Proof L Γ Δ → VTC0SigmaB1Proof L Γ Δ
  | numOnes (L : List (Nat × NumTerm)) :
      VTC0SigmaB1Proof L [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm]
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      VTC0SigmaB1Proof L Γ Δ → VTC0SigmaB1Proof L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) :
      VTC0SigmaB1Proof L Γ Δ → VTC0SigmaB1Proof L Γ (δ :: Δ)
  | cutSigmaB1 {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form)
      (htY : t.hasStrVar Y = false)
      (hLY : ∀ q ∈ L, q.1 ≠ Y ∧ q.2.hasStrVar Y = false)
      (hΓY : ∀ γ ∈ Γ, γ.hasStrVar Y = false)
      (hΔY : ∀ δ ∈ Δ, δ.hasStrVar Y = false) :
      VTC0SigmaB1Proof L Γ (.bExStr Y t ψ :: Δ) →
      VTC0SigmaB1Proof ((Y, t) :: L) (ψ :: Γ) Δ →
      VTC0SigmaB1Proof L Γ Δ

/-- `VTC⁰` syntactically proves `NUMONES` / majority table comprehension. -/
def vtc0_proves_numOnes :
    VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm] :=
  .numOnes []

/-- **Theorem 5 (Unconditional 3-Level Strict Chain `V⁰ ⊊ V⁰[2] ⊊ VTC⁰`):**
Composes `V⁰ ⊊ V⁰[2]` (Paris–Wilkie / Håstad parity separation) with `V⁰[2] ⊊ VTC⁰`
(Razborov–Smolensky majority separation and `VTC⁰` `NUMONES` provability):
1. `V⁰ ⊆ V⁰[2]`: faithful semantic and syntactic embedding of `V⁰` into `V⁰[2]`.
2. `V⁰ ⊊ V⁰[2]`: `V⁰` cannot prove parity comprehension (`IsEmpty (V0SigmaB1Proof ...)`), while
   `V⁰[2]` defines `PARITY` and witnesses parity comprehension.
3. `V⁰[2] ⊆ VTC⁰`: faithful semantic embedding `modPToTC0 2` of `V⁰[2]` into `VTC⁰` (and
   `V⁰[p] ⊆ VTC⁰` for every `p ≥ 1`).
4. `V⁰[2] ⊊ VTC⁰`: `V⁰[2]` cannot prove `NUMONES` / majority comprehension
   (`IsEmpty (V0ModPSigmaB1Proof 2 ...)`), while `VTC⁰` syntactically proves `NUMONES`, defines
   `MAJ`, and witnesses `isNumOnesTableForm`. -/
theorem v0_strictly_below_v0_mod2_strictly_below_vtc0 :
    (∀ φ : SigmaB0Form, ∀ ρ σ, satSigmaB0ModP ρ σ (toModP 2 φ) = satSigmaB0 ρ σ φ) ∧
    (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef 2).eval (fun _ => 0) (singleStr w)
        y.length = 2 * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm 2) = true)) ∧
    (∀ (p : Nat), 1 ≤ p → ∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0TC0 ρ σ (modPToTC0 p φ) = satSigmaB0ModP ρ σ φ) ∧
    (IsEmpty (V0ModPSigmaB1Proof 2 [] [] [.bExStr 1 numOnesLenTerm (toModP 2 isNumOnesTableForm)]) ∧
      Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm]) ∧
      (∀ w : Word,
        satSigmaB0TC0 (fun _ => 0) (singleStr w) majTC0Form =
          decide (w.length ≤ 2 * w.countP id)) ∧
      (∀ w : Word,
        let y : Word := (List.range ((w.length + 1) * (w.length + 1))).map fun idx =>
          satSigmaB0TC0 (updateEnv (fun _ => 0) 5 idx) (singleStr w) numOnesBitTC0Form
        y.length = (w.length + 1) * (w.length + 1) ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isNumOnesTableForm = true)) :=
  ⟨fun φ ρ σ => satSigmaB0ModP_toModP 2 ρ σ φ,
   ⟨v0_cannot_prove_parity_comprehension, v0_modq_witnesses_modq_prefix (by decide)⟩,
   fun _ hp φ ρ σ => satSigmaB0TC0_modPToTC0 hp σ φ ρ,
   ⟨v0_modp_cannot_prove_majority_comprehension 2,
    ⟨vtc0_proves_numOnes⟩,
    vtc0_defines_maj,
    vtc0_witnesses_numOnes⟩⟩

/-- **Grand Synthesis (`modular_bounded_arith_separations_synthesis`):**
Bundles all five unconditional pillars of the Razborov–Smolensky / Cook–Nguyen modular bounded
arithmetic separation hierarchy:
1. `V⁰[p]` `Σ^B_1` witnessing in uniform constant-depth polynomial-size `AC⁰[p]`.
2. Smolensky `MOD_q ∉ AC⁰[p]` for all distinct primes `p ≠ q` and `MAJ ∉ AC⁰[p]` for every prime `p`.
3. Unconditional pairwise incomparability `V⁰[p] ⊬ MOD_q` and `V⁰[q] ⊬ MOD_p` (`p ≠ q` primes).
4. Unconditional `V⁰[p] ⊬ MAJ` / `NUMONES` for every prime `p`.
5. Unconditional 3-level strict chain `V⁰ ⊊ V⁰[2] ⊊ VTC⁰`. -/
theorem modular_bounded_arith_separations_synthesis :
    (∀ (p : Nat) (hp : 0 < p) (t : NumTerm) (φ : SigmaB0ModPForm p),
      V0ModPSigmaB1Proof p [] [] [.bExStr 1 t φ] →
      ∃ F : SigmaB0ModPStrDef p, F.lenTerm = t ∧
        (∀ w : Word,
          satSigmaB0ModP (fun _ => 0)
            (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w))) φ = true) ∧
        ∃ d k : Nat, ∀ (n i : Nat), i < t.evalLen (fun _ => 0) (singleLen n) →
          let C := pwTranslateModP hp n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm
          C.depth ≤ d ∧ C.size ≤ (n + 2) ^ k ∧
          ∀ (w : Word) (hw : w.length = n),
            C.eval (wordToFin w hw) = OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) i) ∧
    (∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
      ∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
    (∀ (p : Nat) [Fact p.Prime] (d k : Nat) (M : (n : Nat) → AC0ModPCircuit p n),
      (∀ n, (M n).depth ≤ d) → (∀ n, (M n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (M n).eval x = majFin n x) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
      IsEmpty (V0ModPSigmaB1Proof q [] []
        [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))])) ∧
    (∀ (p : Nat) [Fact p.Prime],
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)])) ∧
    (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     IsEmpty (V0ModPSigmaB1Proof 2 [] [] [.bExStr 1 numOnesLenTerm (toModP 2 isNumOnesTableForm)]) ∧
     Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) :=
  ⟨fun _ hp t φ π => v0ModP_sigmaB1_witnessing_in_ac0ModP hp t φ π,
   fun _ _ _ hq hne d k C hd hs => modQ_not_in_ac0ModP hq hne d k C hd hs,
   fun _ _ d k M hd hs => maj_not_in_ac0ModP d k M hd hs,
   fun p q _ _ hne =>
     ⟨v0_modp_cannot_prove_modq_comprehension p q Fact.out hne,
      v0_modp_cannot_prove_modq_comprehension q p Fact.out hne.symm⟩,
   fun p _ => v0_modp_cannot_prove_majority_comprehension p,
   ⟨v0_cannot_prove_parity_comprehension,
    v0_modp_cannot_prove_majority_comprehension 2,
    ⟨vtc0_proves_numOnes⟩⟩⟩

end PNP.ModularBoundedArith
