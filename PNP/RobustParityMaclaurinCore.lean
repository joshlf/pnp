/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Noise-Robust Parity Polynomials via the Maclaurin Series

This module formalizes Section 2 (`Eq. 2.1`) and Section 3 (`Lemma 3.1`, `Eq. 3.6`, and
`Theorem 3.2`) of Alexander A. Sherstov, *"Making Polynomials Robust to Noise"*, *Theory of
Computing* **9**(18):593–615 (2013), `doi:10.4086/toc.2013.v009a018` (preliminary version in
*STOC 2012*, pp. 747–758, `doi:10.1145/2213977.2214044`):

1. **Generalized Binomial Identity (`Eq. 2.1`) & Tuple-Degree Combinatorics:**
   - Defines `maclaurinParityCoeff i = (-1 / 4) ^ i * (2 * i choose i)` and proves exact equality
     with `Ring.choose (-1 / 2 : ℝ) i` (`ringChoose_neg_half`) along with `|c_i| ≤ 1`.
   - Counts nonnegative integer tuples `v : Fin n → ℕ` of total weight `d` (`card_tupleDegEq`)
     and establishes the shared geometric-binomial tail bound (`sum_tail_choose_geom_le`) used
     both in `Theorem 3.2` and in the homogeneous cancellation proof later.
2. **Univariate and Multivariate Maclaurin Parity Series (`Lemma 3.1`, `Eq. 3.1`, `Eq. 3.6`):**
   - Proves `realSgn (∏ j, x j) = (∏ j, x j) * ∑ v, ∏ j, (-1/4)^{v j} (2 v_j choose v_j)
     (x_j^2 - 1)^{v j}` whenever `x_j ∈ (-√2, 0) ∪ (0, √2)` (`hasSum_maclaurin_parity_prod`).
   - Groups the absolutely convergent series by total degree `d = ∑ j, v j` (`hasSum_xiPoly`).
3. **Explicit Noise-Robust Parity Polynomial & `[-4/3, -2/3] ∪ [2/3, 4/3]` Error Bound (`Theorem 3.2`):**
   - Explicitly constructs `robustParityTruncPoly n N : MvPolynomial (Fin n) ℝ` of total degree
     at most `2 * N + n`, proves `theorem_3_2_robust_parity_poly` for all `ε ∈ [0, 1)` and
     `N ≥ 1`, and specializes `ε = 7 / 9, N = 22 * n` to achieve error `< 2^{-n}` on
     `([-4/3, -2/3] ∪ [2/3, 4/3])^n` in degree `≤ 45 * n` (`robustParityPoly_one_third_cube_exp_error`).
-/

set_option autoImplicit false

namespace PNP.RobustParityMaclaurinCore

open scoped BigOperators

/-! ## Section 1: Generalized Binomial Coefficients (`Eq. 2.1`) & Combinatorial Bounds -/

/-- Exact Maclaurin coefficient `(-1/4)^i * C(2i, i)` for `(1 + t)^(-1/2)` (`Eq. 2.1`). -/
noncomputable def maclaurinParityCoeff (i : ℕ) : ℝ :=
  (-1 / 4 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℕ) : ℝ)

/-- `maclaurinParityCoeff 0 = 1`. -/
@[simp] theorem maclaurinParityCoeff_zero : maclaurinParityCoeff 0 = 1 := by
  simp [maclaurinParityCoeff]

/-- Step ratio for `Nat.choose (2 * (i + 1)) (i + 1)`. -/
private theorem choose_two_mul_succ (i : ℕ) :
    ((Nat.choose (2 * (i + 1)) (i + 1) : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) =
      2 * ((2 * i + 1 : ℕ) : ℝ) * ((Nat.choose (2 * i) i : ℕ) : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ 2 * (i + 1) by omega)
  have hsub1 : 2 * i - i = i := by omega
  have hsub2 : 2 * (i + 1) - (i + 1) = i + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac2 : (2 * (i + 1)).factorial = (2 * i + 2) * (2 * i + 1) * (2 * i).factorial := by
    have heq : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hpos : 0 < (i + 1).factorial * i.factorial := by positivity
  have hnat : (2 * (i + 1)).choose (i + 1) * (i + 1) = 2 * (2 * i + 1) * (2 * i).choose i := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (2 * (i + 1)).choose (i + 1) * (i + 1) * ((i + 1).factorial * i.factorial)
        = (2 * (i + 1)).choose (i + 1) * (i + 1).factorial * (i + 1) * i.factorial := by ring
      _ = ((2 * (i + 1)).choose (i + 1) * (i + 1).factorial * (i + 1).factorial) := by
          rw [Nat.factorial_succ i]; ring
      _ = (2 * (i + 1)).factorial := h2
      _ = (2 * i + 2) * (2 * i + 1) * (2 * i).factorial := hfac2
      _ = 2 * (i + 1) * (2 * i + 1) * ((2 * i).choose i * i.factorial * i.factorial) := by
          rw [← h1]; ring
      _ = 2 * (2 * i + 1) * (2 * i).choose i * ((i + 1).factorial * i.factorial) := by
          rw [Nat.factorial_succ i]; ring
  exact_mod_cast hnat

/-- Recurrence for `maclaurinParityCoeff`:
`c_{i+1} = (-(2i + 1) / (2 * (i + 1))) * c_i`. -/
theorem maclaurinParityCoeff_succ (i : ℕ) :
    maclaurinParityCoeff (i + 1) =
      ((-1 / 2 : ℝ) - (i : ℝ)) / ((i + 1 : ℕ) : ℝ) * maclaurinParityCoeff i := by
  dsimp only [maclaurinParityCoeff]
  have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hstep := choose_two_mul_succ i
  have hnum : (-1 / 2 : ℝ) - (i : ℝ) = -(((2 * i + 1 : ℕ) : ℝ)) / 2 := by
    push_cast
    ring
  rw [hnum, pow_succ]
  apply mul_right_cancel₀ hi1
  calc (-1 / 4 : ℝ) ^ i * (-1 / 4) * ((Nat.choose (2 * (i + 1)) (i + 1) : ℕ) : ℝ) *
        ((i + 1 : ℕ) : ℝ)
      = (-1 / 4 : ℝ) ^ i * (-1 / 4) *
          (((Nat.choose (2 * (i + 1)) (i + 1) : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ)) := by ring
    _ = (-1 / 4 : ℝ) ^ i * (-1 / 4) *
          (2 * ((2 * i + 1 : ℕ) : ℝ) * ((Nat.choose (2 * i) i : ℕ) : ℝ)) := by rw [hstep]
    _ = (-(((2 * i + 1 : ℕ) : ℝ)) / 2 / ((i + 1 : ℕ) : ℝ) *
          ((-1 / 4 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℕ) : ℝ))) * ((i + 1 : ℕ) : ℝ) := by
        field_simp [hi1]
        ring

/-- **`Eq. 2.1` (`ringChoose_neg_half`):** for every `i : ℕ`,
`Ring.choose (-1 / 2 : ℝ) i = (-1 / 4) ^ i * (2 * i choose i)`. -/
theorem ringChoose_neg_half (i : ℕ) :
    Ring.choose (-1 / 2 : ℝ) i = maclaurinParityCoeff i := by
  induction i with
  | zero => rw [Ring.choose_zero_right, maclaurinParityCoeff_zero]
  | succ i ih =>
      have hdesc : (descPochhammer ℤ (i + 1)).smeval (-1 / 2 : ℝ) =
          ((-1 / 2 : ℝ) - (i : ℝ)) *
            (descPochhammer ℤ i).smeval (-1 / 2 : ℝ) := by
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, mul_comm]
        simp
      rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, Nat.factorial_succ,
        Nat.cast_mul, mul_assoc] at hdesc
      have hdesc_i := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℝ) i
      rw [nsmul_eq_mul] at hdesc_i
      rw [hdesc_i, ih] at hdesc
      have hfac_ne : ((i.factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi1_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      rw [maclaurinParityCoeff_succ]
      apply mul_right_cancel₀ hfac_ne
      apply mul_right_cancel₀ hi1_ne
      calc Ring.choose (-1 / 2 : ℝ) (i + 1) * ((i.factorial : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ)
          = ((i + 1 : ℕ) : ℝ) * ((i.factorial : ℕ) : ℝ) * Ring.choose (-1 / 2 : ℝ) (i + 1) := by
            ring
        _ = ((-1 / 2 : ℝ) - (i : ℝ)) * (((i.factorial : ℕ) : ℝ) * maclaurinParityCoeff i) := by
            rw [mul_assoc]; exact hdesc
        _ = ((-1 / 2 : ℝ) - (i : ℝ)) / ((i + 1 : ℕ) : ℝ) * maclaurinParityCoeff i *
              ((i.factorial : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
            field_simp [hi1_ne]

/-- Standard middle-binomial bound `Nat.choose (2 * i) i ≤ 4 ^ i`. -/
theorem choose_two_mul_le_four_pow (i : ℕ) : Nat.choose (2 * i) i ≤ 4 ^ i := by
  have hle : Nat.choose (2 * i) i ≤ ∑ k ∈ Finset.range (2 * i + 1), Nat.choose (2 * i) k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at hle
  have h4 : 2 ^ (2 * i) = 4 ^ i := by
    rw [pow_mul]
    norm_num
  omega

/-- Magnitude bound `|maclaurinParityCoeff i| ≤ 1` for all `i : ℕ`. -/
theorem abs_maclaurinParityCoeff_le_one (i : ℕ) : |maclaurinParityCoeff i| ≤ 1 := by
  dsimp only [maclaurinParityCoeff]
  rw [abs_mul, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    Nat.abs_cast]
  have hch : ((Nat.choose (2 * i) i : ℕ) : ℝ) ≤ (4 : ℝ) ^ i := by
    exact_mod_cast choose_two_mul_le_four_pow i
  have hpow : (1 / 4 : ℝ) ^ i = ((4 : ℝ) ^ i)⁻¹ := by
    rw [one_div, inv_pow]
  rw [hpow]
  calc ((4 : ℝ) ^ i)⁻¹ * ((Nat.choose (2 * i) i : ℕ) : ℝ)
      ≤ ((4 : ℝ) ^ i)⁻¹ * (4 : ℝ) ^ i := mul_le_mul_of_nonneg_left hch (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Explicit finite set of `Fin n → ℕ` tuples with coordinate sum equal to `d`. -/
def tupleDegEq (n d : ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin (d + 1))).map
    ⟨fun f i => (f i).val, fun _ _ h => funext fun i => Fin.ext (congrFun h i)⟩).filter
    fun v => ∑ i : Fin n, v i = d

/-- Membership characterization for `tupleDegEq n d`. -/
@[simp] theorem mem_tupleDegEq {n d : ℕ} {v : Fin n → ℕ} :
    v ∈ tupleDegEq n d ↔ ∑ i : Fin n, v i = d := by
  dsimp only [tupleDegEq]
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨_, hsum⟩; exact hsum
  · intro hsum
    refine ⟨⟨fun i => ⟨v i, ?_⟩, Finset.mem_univ _, ?_⟩, hsum⟩
    · have hle : v i ≤ ∑ j : Fin n, v j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · ext i; rfl

/-- Explicit finite set of `Fin n → ℕ` tuples with coordinate sum at most `N`. -/
def tupleDegLe (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.range (N + 1)).biUnion fun d => tupleDegEq n d

/-- Membership characterization for `tupleDegLe n N`. -/
@[simp] theorem mem_tupleDegLe {n N : ℕ} {v : Fin n → ℕ} :
    v ∈ tupleDegLe n N ↔ ∑ i : Fin n, v i ≤ N := by
  dsimp only [tupleDegLe]
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_tupleDegEq]
  constructor
  · rintro ⟨d, hd, rfl⟩; omega
  · intro hsum; exact ⟨∑ i : Fin n, v i, Nat.lt_succ_of_le hsum, rfl⟩

/-- Hockey-stick binomial identity `∑ j < d + 1, C(j + m, j) = C(d + m + 1, d)`. -/
theorem sum_choose_add_eq (d m : ℕ) :
    ∑ j ∈ Finset.range (d + 1), Nat.choose (j + m) j = Nat.choose (d + m + 1) d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, ih, add_comm (Nat.choose (d + m + 1) d)]
      have h1 : d + 1 + m + 1 = (d + m + 1) + 1 := by omega
      have h2 : d + 1 + m = d + m + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ' (d + m + 1) d, add_comm]

/-- Helper `Fin (n + 1) → ℕ` cons avoiding dependent-motive `Fin.cons` unification issues. -/
private def consNat {n : ℕ} (k : ℕ) (v : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  i.cases k v

@[simp] private theorem consNat_zero {n : ℕ} (k : ℕ) (v : Fin n → ℕ) : consNat k v 0 = k := rfl

@[simp] private theorem consNat_succ {n : ℕ} (k : ℕ) (v : Fin n → ℕ) (i : Fin n) :
    consNat k v i.succ = v i := rfl

/-- Stars-and-bars count of `tupleDegEq n d`: for `1 ≤ n`,
`(tupleDegEq n d).card = Nat.choose (d + n - 1) d`. -/
theorem card_tupleDegEq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (tupleDegEq n d).card = Nat.choose (d + n - 1) d := by
  induction n, hn using Nat.le_induction generalizing d with
  | base =>
      have hsub : tupleDegEq 1 d = {fun _ => d} := by
        ext v
        simp only [mem_tupleDegEq, Fin.sum_univ_one, Finset.mem_singleton]
        constructor
        · intro h; ext i; fin_cases i; exact h
        · rintro rfl; rfl
      rw [hsub, Finset.card_singleton]
      simp
  | succ n hn ih =>
      let embK : ℕ → (Fin n → ℕ) ↪ (Fin (n + 1) → ℕ) := fun k =>
        ⟨fun v => consNat k v, fun _ _ h => funext fun i => by
          simpa [consNat_succ] using congrFun h i.succ⟩
      have heq : tupleDegEq (n + 1) d =
          (Finset.range (d + 1)).biUnion (fun k => (tupleDegEq n (d - k)).map (embK k)) := by
        ext w
        simp only [mem_tupleDegEq, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
        constructor
        · intro hsum
          rw [Fin.sum_univ_succ] at hsum
          refine ⟨w 0, by omega, Fin.tail w, ?_, ?_⟩
          · change ∑ i : Fin n, w i.succ = d - w 0
            omega
          · ext i
            refine Fin.cases rfl (fun j => rfl) i
        · rintro ⟨k, hk, v, hv, rfl⟩
          change ∑ i : Fin (n + 1), consNat k v i = d
          rw [Fin.sum_univ_succ, consNat_zero]
          have hsum_v : ∑ i : Fin n, consNat k v i.succ = d - k := by
            simpa [consNat_succ] using hv
          rw [hsum_v]
          omega
      have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1))
          (fun k => (tupleDegEq n (d - k)).map (embK k)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_map] at hw₁ hw₂
        obtain ⟨v₁, _, rfl⟩ := hw₁
        obtain ⟨v₂, _, hcons⟩ := hw₂
        have h0 : consNat k₂ v₂ 0 = consNat k₁ v₁ 0 := congrFun hcons 0
        simp only [consNat_zero] at h0
        exact hne h0.symm
      rw [heq, Finset.card_biUnion hdisj]
      have hcard : ∑ k ∈ Finset.range (d + 1), ((tupleDegEq n (d - k)).map (embK k)).card =
          ∑ k ∈ Finset.range (d + 1), Nat.choose ((d - k) + n - 1) (d - k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_map, ih (d - k)]
      rw [hcard]
      have href : (∑ k ∈ Finset.range (d + 1), Nat.choose (d - k + n - 1) (d - k)) =
          ∑ j ∈ Finset.range (d + 1), Nat.choose (j + n - 1) j := by
        simpa [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun j => Nat.choose (j + n - 1) j) (d + 1)
      rw [href]
      obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, n - 1 = m ∧ n = m + 1 := ⟨n - 1, rfl, by omega⟩
      have hrew2 : ∀ j ∈ Finset.range (d + 1),
          Nat.choose (j + n - 1) j = Nat.choose (j + m) j := by
        intro j _; congr 1; omega
      rw [Finset.sum_congr rfl hrew2, sum_choose_add_eq d m]
      congr 1
      omega

/-- Elementary binomial inequality `(N / (N + n))^N * C(N + n, n) ≥ 1` (`1 ≤ N`). -/
theorem choose_add_mul_pow_ge_one {N n : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) ≤ ((N : ℝ) / ((N + n : ℕ) : ℝ)) ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ) := by
  have hmul : (N + n) ^ N ≤ N ^ N * Nat.choose (N + n) n := by
    have hsym : Nat.choose (N + n) n = Nat.choose (N + n) N := by
      rw [← Nat.choose_symm (by omega : N ≤ N + n)]
      congr 1
      omega
    rw [hsym]
    have hbound : (N + n) ^ N * N.descFactorial N ≤ N ^ N * (N + n).descFactorial N := by
      have hind : ∀ k : ℕ, k ≤ N →
          (N + n) ^ k * N.descFactorial k ≤ N ^ k * (N + n).descFactorial k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            have hk' : k ≤ N := by omega
            have ih' := ih hk'
            rw [pow_succ, Nat.descFactorial_succ, pow_succ, Nat.descFactorial_succ]
            have hstep : (N + n) * (N - k) ≤ N * (N + n - k) := by
              have hle1 : k ≤ N := hk'
              have hle2 : k ≤ N + n := by omega
              zify [hle1, hle2]
              nlinarith
            calc (N + n) ^ k * (N + n) * ((N - k) * N.descFactorial k)
                = ((N + n) ^ k * N.descFactorial k) * ((N + n) * (N - k)) := by ring
              _ ≤ (N ^ k * (N + n).descFactorial k) * (N * (N + n - k)) :=
                  Nat.mul_le_mul ih' hstep
              _ = N ^ k * N * ((N + n - k) * (N + n).descFactorial k) := by ring
      exact hind N le_rfl
    rw [Nat.descFactorial_self] at hbound
    have hfac_pos : 0 < N.factorial := Nat.factorial_pos N
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hbound
    have hbound' : (N + n) ^ N * N.factorial ≤ N ^ N * Nat.choose (N + n) N * N.factorial := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right hbound' hfac_pos
  have hreal : ((N + n : ℕ) : ℝ) ^ N ≤ (N : ℝ) ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ) := by
    exact_mod_cast hmul
  have hpos : (0 : ℝ) < ((N + n : ℕ) : ℝ) ^ N := by positivity
  calc (1 : ℝ)
      = ((N + n : ℕ) : ℝ) ^ N / ((N + n : ℕ) : ℝ) ^ N := (div_self hpos.ne').symm
    _ ≤ ((N : ℝ) ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ)) / ((N + n : ℕ) : ℝ) ^ N :=
        div_le_div_of_nonneg_right hreal hpos.le
    _ = ((N : ℝ) / ((N + n : ℕ) : ℝ)) ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div]

/-- Monotone binomial-ratio lemma:
`C(N + n + i, N + 1 + i) * (N + 1) ^ i ≤ C(N + n, N + 1) * (N + n) ^ i` (`1 ≤ n`). -/
private theorem choose_add_tail_le (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    Nat.choose (N + n + i) (N + 1 + i) * (N + 1) ^ i ≤
      Nat.choose (N + n) (N + 1) * (N + n) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hstep : Nat.choose (N + n + (i + 1)) (N + 1 + (i + 1)) * (N + 1 + (i + 1)) =
          Nat.choose (N + n + i) (N + 1 + i) * (N + n + (i + 1)) := by
        have h1 : N + n + (i + 1) = (N + n + i) + 1 := by omega
        have h2 : N + 1 + (i + 1) = (N + 1 + i) + 1 := by omega
        rw [h1, h2]
        have hm := Nat.choose_mul_succ_eq (N + n + i) (N + 1 + i)
        have hsub : N + n + i + 1 - (N + 1 + i) = n := by omega
        have hs := Nat.choose_succ_right_eq (N + n + i + 1) (N + 1 + i)
        have hsub2 : N + n + i + 1 - (N + 1 + i) = n := by omega
        rw [hsub] at hm
        rw [hsub2] at hs
        nlinarith
      have hcmp : (N + n + (i + 1)) * (N + 1) ≤ (N + n) * (N + 1 + (i + 1)) := by
        nlinarith
      have hpos : 0 < N + 1 + (i + 1) := by omega
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc Nat.choose (N + n + (i + 1)) (N + 1 + (i + 1)) * (N + 1) ^ (i + 1) *
            (N + 1 + (i + 1))
          = (Nat.choose (N + n + (i + 1)) (N + 1 + (i + 1)) * (N + 1 + (i + 1))) *
              (N + 1) ^ (i + 1) := by ring
        _ = Nat.choose (N + n + i) (N + 1 + i) * (N + n + (i + 1)) * (N + 1) *
              (N + 1) ^ i := by
            rw [hstep, pow_succ]; ring
        _ = Nat.choose (N + n + i) (N + 1 + i) * ((N + n + (i + 1)) * (N + 1)) *
              (N + 1) ^ i := by ring
        _ ≤ Nat.choose (N + n + i) (N + 1 + i) * ((N + n) * (N + 1 + (i + 1))) *
              (N + 1) ^ i := by
            gcongr
        _ = (Nat.choose (N + n + i) (N + 1 + i) * (N + 1) ^ i) *
              (N + n) * (N + 1 + (i + 1)) := by ring
        _ ≤ (Nat.choose (N + n) (N + 1) * (N + n) ^ i) * (N + n) * (N + 1 + (i + 1)) := by
            gcongr
        _ = Nat.choose (N + n) (N + 1) * (N + n) ^ (i + 1) * (N + 1 + (i + 1)) := by
            rw [pow_succ]; ring

/-- Shared Sherstov geometric-binomial tail bound (used in `Theorem 3.2` and `Theorem 5.2`):
when `0 ≤ ε`, `1 ≤ n`, and `ε ≤ N / (N + n)`,
`∑' i, ε ^ (N + 1 + i) * C(N + 1 + i + n - 1, N + 1 + i) ≤ ε ^ (N + 1) * C(N + n, n) * n`. -/
theorem sum_tail_choose_geom_le {N n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεN : ε ≤ (N : ℝ) / ((N + n : ℕ) : ℝ)) :
    Summable (fun i : ℕ => ε ^ (N + 1 + i) *
        ((Nat.choose (N + 1 + i + n - 1) (N + 1 + i) : ℕ) : ℝ)) ∧
      (∑' i : ℕ, ε ^ (N + 1 + i) *
        ((Nat.choose (N + 1 + i + n - 1) (N + 1 + i) : ℕ) : ℝ)) ≤
        ε ^ (N + 1) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
  let r : ℝ := ε * ((N + n : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [r]
    have hNn_pos : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by positivity
    calc ε * ((N + n : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ ((N : ℝ) / ((N + n : ℕ) : ℝ)) * ((N + n : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by gcongr
      _ = (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by field_simp [hNn_pos.ne']
  have hr_lt : r < 1 := by
    have h1 : (N : ℝ) / ((N + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.lt_succ_self N
    exact lt_of_le_of_lt hr_le h1
  let C0 : ℝ := ε ^ (N + 1) * ((Nat.choose (N + n) (N + 1) : ℕ) : ℝ)
  have hterm_le : ∀ i : ℕ,
      ε ^ (N + 1 + i) * ((Nat.choose (N + 1 + i + n - 1) (N + 1 + i) : ℕ) : ℝ) ≤
        C0 * r ^ i := by
    intro i
    have hidx : N + 1 + i + n - 1 = N + n + i := by omega
    rw [hidx]
    have hch : ((Nat.choose (N + n + i) (N + 1 + i) : ℕ) : ℝ) ≤
        ((Nat.choose (N + n) (N + 1) : ℕ) : ℝ) *
          (((N + n : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ i := by
      have hnat : ((Nat.choose (N + n + i) (N + 1 + i) : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ i ≤
          ((Nat.choose (N + n) (N + 1) : ℕ) : ℝ) * ((N + n : ℕ) : ℝ) ^ i := by
        exact_mod_cast choose_add_tail_le N hn i
      rw [div_pow, mul_div_assoc']
      exact (le_div_iff₀ (by positivity)).mpr hnat
    have hpow : ε ^ (N + 1 + i) = ε ^ (N + 1) * ε ^ i := by rw [pow_add]
    rw [hpow]
    calc ε ^ (N + 1) * ε ^ i * ((Nat.choose (N + n + i) (N + 1 + i) : ℕ) : ℝ)
        ≤ ε ^ (N + 1) * ε ^ i * (((Nat.choose (N + n) (N + 1) : ℕ) : ℝ) *
            (((N + n : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ i) := by gcongr
      _ = C0 * r ^ i := by
          dsimp only [C0, r]
          rw [mul_div_assoc, mul_pow]
          ring
  have hgeom : Summable (fun i : ℕ => C0 * r ^ i) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left C0
  have hsum : Summable (fun i : ℕ => ε ^ (N + 1 + i) *
      ((Nat.choose (N + 1 + i + n - 1) (N + 1 + i) : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hgeom
  refine ⟨hsum, ?_⟩
  have htsum_le := Summable.tsum_le_tsum hterm_le hsum hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt] at htsum_le
  have h1r : (1 - r)⁻¹ ≤ ((N + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 - r := by
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have : (1 : ℝ) - (N : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
        field_simp [hN1.ne']
        push_cast
        ring
      linarith
    have hpos1 : 0 < (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
    simpa [one_div] using inv_anti₀ hpos1 h1
  have hchoose_id : ((Nat.choose (N + n) (N + 1) : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) =
      ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
    have hnat : Nat.choose (N + n) (N + 1) * (N + 1) = Nat.choose (N + n) n * n := by
      have hs := Nat.choose_succ_right_eq (N + n) N
      have hsym1 : Nat.choose (N + n) N = Nat.choose (N + n) n := by
        rw [← Nat.choose_symm (by omega : N ≤ N + n)]
        congr 1; omega
      have hsub : N + n - N = n := by omega
      rw [hsub, hsym1] at hs
      exact hs
    exact_mod_cast hnat
  calc ∑' i : ℕ, ε ^ (N + 1 + i) *
        ((Nat.choose (N + 1 + i + n - 1) (N + 1 + i) : ℕ) : ℝ)
      ≤ C0 * (1 - r)⁻¹ := htsum_le
    _ ≤ C0 * ((N + 1 : ℕ) : ℝ) := by gcongr
    _ = ε ^ (N + 1) * (((Nat.choose (N + n) (N + 1) : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
        dsimp only [C0]; ring
    _ = ε ^ (N + 1) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
        rw [hchoose_id]; ring

/-! ## Section 2: Maclaurin Parity Series (`Lemma 3.1`, `Eq. 3.1`, & `Eq. 3.6`) -/

/-- Standard real sign function (`-1` if `< 0`, `0` if `= 0`, `+1` if `> 0`). -/
noncomputable def realSgn (t : ℝ) : ℝ :=
  if t < 0 then -1 else if t = 0 then 0 else 1

/-- `realSgn` is multiplicative on `ℝ`. -/
theorem realSgn_mul (a b : ℝ) : realSgn (a * b) = realSgn a * realSgn b := by
  dsimp only [realSgn]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    simp [ha, hb, not_lt_of_gt hab, ne_of_gt hab]
  · simp
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
    simp [ha, not_lt_of_gt hb, ne_of_gt hb, hab]
  · simp
  · simp
  · simp
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
    simp [not_lt_of_gt ha, ne_of_gt ha, hb, hab]
  · simp
  · have hab : 0 < a * b := mul_pos ha hb
    simp [not_lt_of_gt ha, ne_of_gt ha, not_lt_of_gt hb, ne_of_gt hb,
      not_lt_of_gt hab, ne_of_gt hab]

/-- `realSgn` is multiplicative over finite products. -/
theorem realSgn_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    realSgn (∏ i ∈ s, f i) = ∏ i ∈ s, realSgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realSgn]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, realSgn_mul, ih]

/-- For nonzero `t : ℝ`, `t * |t|⁻¹ = realSgn t`. -/
theorem mul_inv_abs_eq_realSgn {t : ℝ} (ht : t ≠ 0) : t * |t|⁻¹ = realSgn t := by
  dsimp only [realSgn]
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [h, abs_of_neg h]
    field_simp [ht]
  · exact absurd rfl ht
  · simp [not_lt_of_gt h, ht, abs_of_pos h]

/-- **`Eq. 3.2`:** for `|t| < 1`, the Maclaurin series `∑ c_i t^i` converges to `(√(1 + t))⁻¹`
and is absolutely summable. -/
theorem hasSum_maclaurin_inv_sqrt {t : ℝ} (ht : |t| < 1) :
    HasSum (fun i : ℕ => maclaurinParityCoeff i * t ^ i) ((Real.sqrt (1 + t))⁻¹) ∧
      Summable (fun i : ℕ => |maclaurinParityCoeff i * t ^ i|) := by
  have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr ht
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℝ))).hasSum hball
  rw [zero_add] at hs
  have hterm : ∀ i : ℕ, binomialSeries ℝ (-1 / 2 : ℝ) i (fun _ : Fin i => t) =
      maclaurinParityCoeff i * t ^ i := fun i => by
    rw [binomialSeries_apply, smul_eq_mul, ringChoose_neg_half]
    simp [List.ofFn_const]
  have hval : (1 + t) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + t))⁻¹ := by
    have h1t : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
    rw [show (-1 / 2 : ℝ) = -(2 : ℝ)⁻¹ by norm_num, Real.rpow_neg h1t.le,
      ← one_div 2, ← Real.sqrt_eq_rpow]
  simp_rw [hterm] at hs
  rw [hval] at hs
  refine ⟨hs, ?_⟩
  have hgeom : Summable (fun i : ℕ => |t| ^ i) :=
    summable_geometric_of_lt_one (abs_nonneg t) ht
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) hgeom
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (abs_maclaurinParityCoeff_le_one i)

/-- **`Eq. 3.3`:** for `t ≠ 0` and `|t ^ 2 - 1| < 1`,
`HasSum (fun i => t * maclaurinParityCoeff i * (t ^ 2 - 1) ^ i) (realSgn t)`. -/
theorem hasSum_maclaurin_sgn {t : ℝ} (ht0 : t ≠ 0) (ht2 : |t ^ 2 - 1| < 1) :
    HasSum (fun i : ℕ => t * maclaurinParityCoeff i * (t ^ 2 - 1) ^ i) (realSgn t) := by
  obtain ⟨hs, _⟩ := hasSum_maclaurin_inv_sqrt ht2
  have h1 : 1 + (t ^ 2 - 1) = t ^ 2 := by ring
  rw [h1, Real.sqrt_sq_eq_abs] at hs
  have hs' := hs.mul_left t
  rw [mul_inv_abs_eq_realSgn ht0] at hs'
  simpa [mul_assoc] using hs'

/-- Multivariate Maclaurin product term `∏ j, (-1/4)^{v j} C(2 v_j, v_j) (x_j^2 - 1)^{v j}`. -/
noncomputable def maclaurinTerm {n : ℕ} (v : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, maclaurinParityCoeff (v j) * (x j ^ 2 - 1) ^ (v j)

/-- Absolute value bound `|maclaurinTerm v x| ≤ ε ^ (∑ j, v j)` when `|x j ^ 2 - 1| ≤ ε`. -/
theorem abs_maclaurinTerm_le {n : ℕ} (v : Fin n → ℕ) {x : Fin n → ℝ} {ε : ℝ}
    (_hε : 0 ≤ ε) (hx : ∀ j : Fin n, |x j ^ 2 - 1| ≤ ε) :
    |maclaurinTerm v x| ≤ ε ^ (∑ j : Fin n, v j) := by
  dsimp only [maclaurinTerm]
  rw [Finset.abs_prod]
  calc ∏ j : Fin n, |maclaurinParityCoeff (v j) * (x j ^ 2 - 1) ^ (v j)|
      ≤ ∏ j : Fin n, ε ^ (v j) := by
        gcongr with j
        rw [abs_mul, abs_pow]
        calc |maclaurinParityCoeff (v j)| * |x j ^ 2 - 1| ^ v j
            ≤ 1 * ε ^ v j := mul_le_mul (abs_maclaurinParityCoeff_le_one (v j))
                (pow_le_pow_left₀ (abs_nonneg _) (hx j) (v j)) (by positivity) zero_le_one
          _ = ε ^ v j := one_mul _
    _ = ε ^ (∑ j : Fin n, v j) := by rw [Finset.prod_pow_eq_pow_sum]

/-- Finite product of absolutely summable `ℕ → ℝ` series over `Fin n → ℕ`. -/
private theorem hasSum_pi_fin_nat_prod :
    ∀ {n : ℕ} (f : Fin n → ℕ → ℝ) (a : Fin n → ℝ),
      (∀ j, HasSum (f j) (a j)) → (∀ j, Summable (fun i => |f j i|)) →
      Summable (fun v : Fin n → ℕ => |∏ j, f j (v j)|) ∧
        HasSum (fun v : Fin n → ℕ => ∏ j, f j (v j)) (∏ j, a j) := by
  intro n
  induction n with
  | zero =>
      intro f a _ _
      have h0 : HasSum (fun v : Fin 0 → ℕ => ∏ j : Fin 0, f j (v j)) (∏ j : Fin 0, a j) := by
        simp only [Fin.prod_univ_zero]
        have heq : (fun _ : Fin 0 → ℕ => (1 : ℝ)) =
            fun v => if v = (Fin.elim0 : Fin 0 → ℕ) then 1 else 0 := by
          ext v
          have hv : v = (Fin.elim0 : Fin 0 → ℕ) := funext fun i => i.elim0
          simp [hv]
        rw [heq]
        exact hasSum_ite_eq (Fin.elim0 : Fin 0 → ℕ) (1 : ℝ)
      have habs0 : HasSum (fun v : Fin 0 → ℕ => |∏ j : Fin 0, f j (v j)|) 1 := by
        simp only [Fin.prod_univ_zero, abs_one]
        have heq : (fun _ : Fin 0 → ℕ => (1 : ℝ)) =
            fun v => if v = (Fin.elim0 : Fin 0 → ℕ) then 1 else 0 := by
          ext v
          have hv : v = (Fin.elim0 : Fin 0 → ℕ) := funext fun i => i.elim0
          simp [hv]
        rw [heq]
        exact hasSum_ite_eq (Fin.elim0 : Fin 0 → ℕ) (1 : ℝ)
      exact ⟨habs0.summable, h0⟩
  | succ n ih =>
      intro f a hf hsum
      obtain ⟨ih_sum, ih_has⟩ := ih (fun j => f j.succ) (fun j => a j.succ)
        (fun j => hf j.succ) (fun j => hsum j.succ)
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
        { toFun := fun p => consNat p.1 p.2
          invFun := fun v => (v 0, Fin.tail v)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun _ => funext (Fin.cases rfl (fun _ => rfl)) }
      have hprod_abs : Summable (fun p : ℕ × (Fin n → ℕ) =>
          |f 0 p.1| * |∏ j : Fin n, f j.succ (p.2 j)|) := by
        simpa only using Summable.mul_of_nonneg
          (f := fun i : ℕ => |f 0 i|)
          (g := fun v : Fin n → ℕ => |∏ j : Fin n, f j.succ (v j)|)
          (hsum 0) ih_sum (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      have hprod_abs' : Summable (fun v : Fin (n + 1) → ℕ => |∏ j, f j (v j)|) := by
        refine (e.summable_iff).mp ?_
        refine hprod_abs.congr fun p => ?_
        change |f 0 p.1| * |∏ j : Fin n, f j.succ (p.2 j)| =
          |∏ j : Fin (n + 1), f j (consNat p.1 p.2 j)|
        rw [Fin.prod_univ_succ, consNat_zero, abs_mul]
        simp only [consNat_succ]
      have hprod_summable : Summable (fun p : ℕ × (Fin n → ℕ) =>
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) := by
        refine Summable.of_norm ?_
        refine hprod_abs.congr fun p => ?_
        rw [Real.norm_eq_abs, abs_mul]
      have hmul := (hf 0).mul ih_has hprod_summable
      have hhas : HasSum (fun v : Fin (n + 1) → ℕ => ∏ j, f j (v j)) (∏ j, a j) := by
        refine (e.hasSum_iff).mp ?_
        rw [Fin.prod_univ_succ]
        refine hmul.congr_fun fun p => ?_
        change ∏ j : Fin (n + 1), f j (consNat p.1 p.2 j) =
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
        rw [Fin.prod_univ_succ, consNat_zero]
        simp only [consNat_succ]
      exact ⟨hprod_abs', hhas⟩

/-- **`Lemma 3.1` / `Eq. 3.1` (`hasSum_maclaurin_parity_prod`):**
for `x_1, ..., x_n ∈ (-√2, 0) ∪ (0, √2)`, the product series `maclaurinTerm` is absolutely
summable and sums (multiplied by `∏ j, x j`) to `realSgn (∏ j, x j)`. -/
theorem hasSum_maclaurin_parity_prod {n : ℕ} {x : Fin n → ℝ}
    (hx0 : ∀ j : Fin n, x j ≠ 0) (hx2 : ∀ j : Fin n, |x j ^ 2 - 1| < 1) :
    Summable (fun v : Fin n → ℕ => |maclaurinTerm v x|) ∧
      HasSum (fun v : Fin n → ℕ => (∏ j, x j) * maclaurinTerm v x)
        (realSgn (∏ j, x j)) := by
  have hcoord : ∀ j : Fin n,
      HasSum (fun i => maclaurinParityCoeff i * (x j ^ 2 - 1) ^ i) ((Real.sqrt (x j ^ 2))⁻¹) ∧
        Summable (fun i => |maclaurinParityCoeff i * (x j ^ 2 - 1) ^ i|) := fun j => by
    have h := hasSum_maclaurin_inv_sqrt (hx2 j)
    have h1 : 1 + (x j ^ 2 - 1) = x j ^ 2 := by ring
    rw [h1] at h
    exact h
  obtain ⟨habs, hprod⟩ := hasSum_pi_fin_nat_prod
    (fun j i => maclaurinParityCoeff i * (x j ^ 2 - 1) ^ i)
    (fun j => (Real.sqrt (x j ^ 2))⁻¹)
    (fun j => (hcoord j).1) (fun j => (hcoord j).2)
  refine ⟨habs, ?_⟩
  have hval : (∏ j : Fin n, x j) * (∏ j : Fin n, (Real.sqrt (x j ^ 2))⁻¹) =
      realSgn (∏ j : Fin n, x j) := by
    rw [← Finset.prod_mul_distrib, realSgn_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.sqrt_sq_eq_abs, mul_inv_abs_eq_realSgn (hx0 j)]
  rw [← hval]
  exact hprod.mul_left (∏ j : Fin n, x j)

/-- Homogeneous degree-`2d` Maclaurin layer polynomial `ξ_d(x_1, ..., x_n)` (`Eq. 3.6`). -/
noncomputable def xiPoly (n d : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ v ∈ tupleDegEq n d,
    ∏ j : Fin n, MvPolynomial.C (maclaurinParityCoeff (v j)) * (MvPolynomial.X j ^ 2 - 1) ^ (v j)

/-- Evaluation of `xiPoly n d` equals `∑_{v ∈ I_d} maclaurinTerm v x`. -/
theorem xiPoly_eval {n d : ℕ} (x : Fin n → ℝ) :
    (xiPoly n d).eval x = ∑ v ∈ tupleDegEq n d, maclaurinTerm v x := by
  dsimp only [xiPoly, maclaurinTerm]
  simp only [map_sum, map_prod, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X]

/-- Total degree of `xiPoly n d` is at most `2 * d`. -/
theorem xiPoly_totalDegree_le (n d : ℕ) : (xiPoly n d).totalDegree ≤ 2 * d := by
  dsimp only [xiPoly]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun v hv => ?_)
  rw [mem_tupleDegEq] at hv
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : Fin n,
        (MvPolynomial.C (maclaurinParityCoeff (v j)) *
          (MvPolynomial.X j ^ 2 - 1) ^ (v j)).totalDegree
      ≤ ∑ j : Fin n, 2 * v j := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have hsub : (MvPolynomial.X j ^ 2 - 1 : MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := by
          rw [sub_eq_add_neg, show -(1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (-1) by simp]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
          · rw [MvPolynomial.totalDegree_C]
            omega
        rw [mul_comm]
        exact Nat.mul_le_mul_right (v j) hsub
    _ = 2 * ∑ j : Fin n, v j := by rw [← Finset.mul_sum]
    _ = 2 * d := by rw [hv]

/-- **`Eq. 3.6` (`hasSum_xiPoly`):** grouping the parity Maclaurin series by total degree `d`. -/
theorem hasSum_xiPoly {n : ℕ} {x : Fin n → ℝ}
    (hx0 : ∀ j : Fin n, x j ≠ 0) (hx2 : ∀ j : Fin n, |x j ^ 2 - 1| < 1) :
    HasSum (fun d : ℕ => (∏ j, x j) * (xiPoly n d).eval x) (realSgn (∏ j, x j)) := by
  obtain ⟨_, hprod⟩ := hasSum_maclaurin_parity_prod hx0 hx2
  let e : (Σ d : ℕ, { v : Fin n → ℕ // v ∈ tupleDegEq n d }) ≃ (Fin n → ℕ) :=
    { toFun := fun p => p.2.1
      invFun := fun v => ⟨∑ j, v j, ⟨v, mem_tupleDegEq.mpr rfl⟩⟩
      left_inv := fun ⟨d, ⟨v, hv⟩⟩ => by
        have hd : ∑ j, v j = d := mem_tupleDegEq.mp hv
        subst hd
        rfl
      right_inv := fun _ => rfl }
  have hsig := ((e.hasSum_iff).mpr hprod).sigma fun d =>
    hasSum_fintype (fun v : { v : Fin n → ℕ // v ∈ tupleDegEq n d } =>
      (∏ j, x j) * maclaurinTerm v.1 x)
  refine hsig.congr_fun fun d => ?_
  rw [xiPoly_eval, Finset.mul_sum, ← Finset.sum_coe_sort (tupleDegEq n d)
    (fun v => (∏ j, x j) * maclaurinTerm v x)]

/-! ## Section 3: Explicit Robust Parity Polynomial (`Theorem 3.2`) -/

/-- Explicit truncated Sherstov noise-robust parity polynomial of degree `≤ 2 * N + n`. -/
noncomputable def robustParityTruncPoly (n N : ℕ) : MvPolynomial (Fin n) ℝ :=
  (∏ j : Fin n, MvPolynomial.X j) * ∑ d ∈ Finset.range (N + 1), xiPoly n d

/-- Total degree of `robustParityTruncPoly n N` is at most `2 * N + n`. -/
theorem robustParityTruncPoly_totalDegree_le (n N : ℕ) :
    (robustParityTruncPoly n N).totalDegree ≤ 2 * N + n := by
  dsimp only [robustParityTruncPoly]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ _j : Fin n, (MvPolynomial.X _j : MvPolynomial (Fin n) ℝ).totalDegree
        ≤ ∑ _j : Fin n, (1 : ℕ) :=
          Finset.sum_le_sum fun j _ => by simp [MvPolynomial.totalDegree_X]
      _ = n := by simp
  have h2 : (∑ d ∈ Finset.range (N + 1), xiPoly n d).totalDegree ≤ 2 * N := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    exact (xiPoly_totalDegree_le n d).trans (by omega)
  omega

/-- Auxiliary evaluation of `robustParityTruncPoly n N` as the truncated tuple sum. -/
theorem robustParityTruncPoly_eval {n N : ℕ} (x : Fin n → ℝ) :
    (robustParityTruncPoly n N).eval x =
      (∏ j, x j) * ∑ v ∈ tupleDegLe n N, maclaurinTerm v x := by
  dsimp only [robustParityTruncPoly, tupleDegLe]
  rw [MvPolynomial.eval_mul, map_prod, map_sum]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => MvPolynomial.eval_X j
  · simp_rw [xiPoly_eval]
    rw [Finset.sum_biUnion]
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_tupleDegEq] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- Bound `|∏ j, x j| ≤ (1 + ε) ^ ((n : ℝ) / 2)` when `|x j ^ 2 - 1| ≤ ε` (`0 ≤ ε`). -/
theorem abs_prod_le_one_add_rpow {n : ℕ} {x : Fin n → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hx : ∀ j : Fin n, |x j ^ 2 - 1| ≤ ε) :
    |∏ j : Fin n, x j| ≤ (1 + ε) ^ ((n : ℝ) / 2) := by
  have h1e : 0 ≤ 1 + ε := by linarith
  have hsq : |∏ j : Fin n, x j| ^ 2 ≤ (1 + ε) ^ n := by
    rw [Finset.abs_prod, ← Finset.prod_pow]
    calc ∏ j : Fin n, |x j| ^ 2
        = ∏ j : Fin n, x j ^ 2 := Finset.prod_congr rfl fun j _ => sq_abs (x j)
      _ ≤ ∏ _j : Fin n, (1 + ε) := by
          gcongr with j
          linarith [(abs_le.mp (hx j)).2]
      _ = (1 + ε) ^ n := by simp
  have hrpow : ((1 + ε) ^ ((n : ℝ) / 2)) ^ 2 = (1 + ε) ^ n := by
    rw [← Real.rpow_natCast ((1 + ε) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul h1e,
      show ((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hle := sq_le_sq.mp (hsq.trans_eq hrpow.symm)
  rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg h1e _)] at hle

/-- Membership in `[-√(1+ε), -√(1-ε)] ∪ [√(1-ε), √(1+ε)]` implies `|t^2 - 1| ≤ ε`. -/
theorem abs_sq_sub_one_le_of_mem_noiseInterval {t ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ht : t ∈ Set.Icc (-Real.sqrt (1 + ε)) (-Real.sqrt (1 - ε)) ∪
      Set.Icc (Real.sqrt (1 - ε)) (Real.sqrt (1 + ε))) :
    |t ^ 2 - 1| ≤ ε := by
  have h1m : 0 ≤ 1 - ε := by linarith
  have h1p : 0 ≤ 1 + ε := by linarith
  rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · have ht_nonpos : t ≤ 0 := by linarith [Real.sqrt_nonneg (1 - ε)]
    have hlo : 1 - ε ≤ t ^ 2 := by
      calc 1 - ε = (-Real.sqrt (1 - ε)) ^ 2 := by rw [neg_sq, Real.sq_sqrt h1m]
        _ ≤ t ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonpos (by linarith [Real.sqrt_nonneg (1 - ε)]),
              abs_of_nonpos ht_nonpos]; linarith)
    have hhi : t ^ 2 ≤ 1 + ε := by
      calc t ^ 2 ≤ (-Real.sqrt (1 + ε)) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonpos ht_nonpos,
              abs_of_nonpos (by linarith [Real.sqrt_nonneg (1 + ε)])]; linarith)
        _ = 1 + ε := by rw [neg_sq, Real.sq_sqrt h1p]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have ht_nonneg : 0 ≤ t := by linarith [Real.sqrt_nonneg (1 - ε)]
    have hlo : 1 - ε ≤ t ^ 2 := by
      calc 1 - ε = (Real.sqrt (1 - ε)) ^ 2 := (Real.sq_sqrt h1m).symm
        _ ≤ t ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg (1 - ε)), abs_of_nonneg ht_nonneg]; exact ht1)
    have hhi : t ^ 2 ≤ 1 + ε := by
      calc t ^ 2 ≤ (Real.sqrt (1 + ε)) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg ht_nonneg, abs_of_nonneg (Real.sqrt_nonneg (1 + ε))]; exact ht2)
        _ = 1 + ε := Real.sq_sqrt h1p
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Explicit truncation error bound for `robustParityTruncPoly n N` when `1 ≤ n` and
`ε ≤ N / (N + n)`. -/
theorem robustParityTruncPoly_error_le {n N : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεN : ε ≤ (N : ℝ) / ((N + n : ℕ) : ℝ))
    {x : Fin n → ℝ} (hx : ∀ j : Fin n, |x j ^ 2 - 1| ≤ ε) :
    |realSgn (∏ j, x j) - (robustParityTruncPoly n N).eval x| ≤
      (1 + ε) ^ ((n : ℝ) / 2) * ε ^ (N + 1) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
  have hx0 : ∀ j : Fin n, x j ≠ 0 := fun j hxj => by
    have h1 : |x j ^ 2 - 1| = 1 := by simp [hxj]
    linarith [hx j]
  have hx2 : ∀ j : Fin n, |x j ^ 2 - 1| < 1 := fun j => lt_of_le_of_lt (hx j) hε1
  obtain ⟨habs, hprod⟩ := hasSum_maclaurin_parity_prod hx0 hx2
  rw [robustParityTruncPoly_eval]
  let g : (Fin n → ℕ) → ℝ := fun v => if v ∈ tupleDegLe n N then 0 else maclaurinTerm v x
  let fS : (Fin n → ℕ) → ℝ := fun v => if v ∈ tupleDegLe n N then maclaurinTerm v x else 0
  have hfS : HasSum fS (∑ v ∈ tupleDegLe n N, maclaurinTerm v x) := by
    have hsum_single : HasSum (fun v : Fin n → ℕ =>
        ∑ a ∈ tupleDegLe n N, if v = a then maclaurinTerm a x else 0)
        (∑ a ∈ tupleDegLe n N, maclaurinTerm a x) :=
      hasSum_sum fun a _ => hasSum_ite_eq a (maclaurinTerm a x)
    refine hsum_single.congr_fun fun v => ?_
    dsimp only [fS]
    have heq_ite : (∑ a ∈ tupleDegLe n N, if v = a then maclaurinTerm a x else 0) =
        ∑ a ∈ tupleDegLe n N, if a = v then maclaurinTerm a x else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [eq_comm]
    rw [heq_ite, Finset.sum_ite_eq' (tupleDegLe n N) v (fun a => maclaurinTerm a x)]
  have hprod_unscaled : HasSum (fun v : Fin n → ℕ => maclaurinTerm v x)
      ((∏ j : Fin n, x j)⁻¹ * realSgn (∏ j, x j)) := by
    have hne : (∏ j : Fin n, x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hx0 j
    simpa [hne] using hprod.mul_left (∏ j : Fin n, x j)⁻¹
  have hg_has : HasSum g ((∏ j : Fin n, x j)⁻¹ * realSgn (∏ j, x j) -
      ∑ v ∈ tupleDegLe n N, maclaurinTerm v x) := by
    have heq : g = fun v => maclaurinTerm v x - fS v := by
      ext v; dsimp only [g, fS]; split_ifs <;> ring
    rw [heq]
    exact hprod_unscaled.sub hfS
  have hg_abs_sum : Summable (fun v => |g v|) := by
    refine habs.of_nonneg_of_le (fun _ => abs_nonneg _) fun v => ?_
    dsimp only [g]; split_ifs <;> simp
  have htail_abs : |(∏ j : Fin n, x j)⁻¹ * realSgn (∏ j, x j) -
      ∑ v ∈ tupleDegLe n N, maclaurinTerm v x| ≤ ∑' v : Fin n → ℕ, |g v| := by
    rw [← hg_has.tsum_eq]
    have hg_norm : Summable (fun v : Fin n → ℕ => ‖g v‖) :=
      hg_abs_sum.congr fun v => (Real.norm_eq_abs (g v)).symm
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg_norm
  obtain ⟨htail_sum, htail_le⟩ := sum_tail_choose_geom_le (N := N) hn hε0 hεN
  have hgroup : (∑' v : Fin n → ℕ, |g v|) ≤
      ε ^ (N + 1) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
    refine hg_abs_sum.tsum_le_of_sum_le fun F => ?_
    let M : ℕ := F.sup (fun v => ∑ j : Fin n, v j)
    have hsub : F ⊆ tupleDegLe n M := fun v hv =>
      mem_tupleDegLe.mpr (Finset.le_sup (f := fun v => ∑ j : Fin n, v j) hv)
    have hle_M : ∑ v ∈ F, |g v| ≤ ∑ v ∈ tupleDegLe n M, |g v| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hbi : ∑ v ∈ tupleDegLe n M, |g v| =
        ∑ d ∈ Finset.range (M + 1), ∑ v ∈ tupleDegEq n d, |g v| := by
      dsimp only [tupleDegLe]
      rw [Finset.sum_biUnion]
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [mem_tupleDegEq] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
    have hd_bound : ∀ d ∈ Finset.range (M + 1), ∑ v ∈ tupleDegEq n d, |g v| ≤
        if d ≤ N then 0 else ε ^ d * ((Nat.choose (d + n - 1) d : ℕ) : ℝ) := by
      intro d _
      split_ifs with hdN
      · exact (Finset.sum_eq_zero fun v hv => by
          have hvle : v ∈ tupleDegLe n N := mem_tupleDegLe.mpr
            ((mem_tupleDegEq.mp hv).le.trans hdN)
          change |if v ∈ tupleDegLe n N then 0 else maclaurinTerm v x| = 0
          simp only [hvle, ↓reduceIte, abs_zero]).le
      · have hcard := card_tupleDegEq hn d
        calc ∑ v ∈ tupleDegEq n d, |g v|
            ≤ ∑ _v ∈ tupleDegEq n d, ε ^ d := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hv_sum : ∑ j, v j = d := mem_tupleDegEq.mp hv
              have hnot : v ∉ tupleDegLe n N := by rw [mem_tupleDegLe]; omega
              dsimp only [g]
              simp only [hnot, ↓reduceIte, ← hv_sum]
              exact abs_maclaurinTerm_le v hε0 hx
          _ = ((tupleDegEq n d).card : ℝ) * ε ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ε ^ d * ((Nat.choose (d + n - 1) d : ℕ) : ℝ) := by rw [hcard, mul_comm]
    have hsum_ite : (∑ d ∈ Finset.range (M + 1),
          if d ≤ N then (0 : ℝ) else ε ^ d * ((Nat.choose (d + n - 1) d : ℕ) : ℝ)) ≤
        ∑' i : ℕ, ε ^ (N + 1 + i) * ((Nat.choose (N + 1 + i + n - 1) (N + 1 + i) : ℕ) : ℝ) := by
      by_cases hMN : M ≤ N
      · have hz : ∀ d ∈ Finset.range (M + 1),
            (if d ≤ N then (0 : ℝ) else ε ^ d * ((Nat.choose (d + n - 1) d : ℕ) : ℝ)) = 0 :=
          fun d hd => by
            have hdN : d ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans hMN
            simp only [hdN, ↓reduceIte]
        rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
        exact tsum_nonneg fun _ => by positivity
      · have hsplit : Finset.range (M + 1) =
            Finset.range (N + 1) ∪ Finset.Ico (N + 1) (M + 1) := by
          ext d; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) (M + 1)) :=
          Finset.disjoint_left.mpr fun d h1 h2 => by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hz : ∑ d ∈ Finset.range (N + 1),
            (if d ≤ N then (0 : ℝ) else ε ^ d * ((Nat.choose (d + n - 1) d : ℕ) : ℝ)) = 0 :=
          Finset.sum_eq_zero fun d hd => by
            have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            simp only [hdN, ↓reduceIte]
        rw [hz, zero_add]
        let embI : ℕ ↪ ℕ := ⟨fun i => N + 1 + i, fun _ _ h => by dsimp only at h; omega⟩
        have hico : Finset.Ico (N + 1) (M + 1) = (Finset.range (M - N)).map embI := by
          ext d
          simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨d - (N + 1), by omega, ?_⟩
            change N + 1 + (d - (N + 1)) = d
            omega
          · rintro ⟨i, hi, hid⟩
            have hi_lt : i < M - N := hi
            have hval : d = N + 1 + i := hid.symm
            rw [hval]
            exact ⟨by omega, by omega⟩
        rw [hico, Finset.sum_map]
        have hcongr : ∀ i ∈ Finset.range (M - N),
            (if embI i ≤ N then (0 : ℝ) else
              ε ^ (embI i) * ((Nat.choose (embI i + n - 1) (embI i) : ℕ) : ℝ)) =
              ε ^ (N + 1 + i) * ((Nat.choose (N + 1 + i + n - 1) (N + 1 + i) : ℕ) : ℝ) :=
          fun i _ => by
            have hemb : embI i = N + 1 + i := rfl
            rw [hemb]
            have hgt : ¬ N + 1 + i ≤ N := by omega
            simp only [hgt, ↓reduceIte]
        rw [Finset.sum_congr rfl hcongr]
        exact sum_le_hasSum _ (fun _ _ => by positivity) htail_sum.hasSum
    exact hle_M.trans (hbi.le.trans ((Finset.sum_le_sum hd_bound).trans (hsum_ite.trans htail_le)))
  have hprod_ne : (∏ j : Fin n, x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hx0 j
  have hfac : realSgn (∏ j, x j) - (∏ j, x j) * ∑ v ∈ tupleDegLe n N, maclaurinTerm v x =
      (∏ j, x j) * ((∏ j, x j)⁻¹ * realSgn (∏ j, x j) -
        ∑ v ∈ tupleDegLe n N, maclaurinTerm v x) := by
    field_simp [hprod_ne]
  rw [hfac, abs_mul]
  calc |∏ j : Fin n, x j| * |(∏ j : Fin n, x j)⁻¹ * realSgn (∏ j, x j) -
        ∑ v ∈ tupleDegLe n N, maclaurinTerm v x|
      ≤ (1 + ε) ^ ((n : ℝ) / 2) *
          (ε ^ (N + 1) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ)) :=
        mul_le_mul (abs_prod_le_one_add_rpow hε0 hx) (htail_abs.trans hgroup)
          (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
    _ = (1 + ε) ^ ((n : ℝ) / 2) * ε ^ (N + 1) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
        ring

/-- **`Theorem 3.2` (`theorem_3_2_robust_parity_poly`):**
for any `ε ∈ [0, 1)` and `N ≥ 1`, there is an explicit polynomial `p : MvPolynomial (Fin n) ℝ`
of total degree at most `2 * N + n` approximating `sgn(x_1 ... x_n)` on `X^n` within
`ε ^ N * (1 + ε) ^ (n / 2) * C(N + n, n) * n` (for `1 ≤ n`, and exact `0` error for `n = 0`). -/
theorem theorem_3_2_robust_parity_poly {n N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 2 * N + n ∧
      ∀ x : Fin n → ℝ,
        (∀ j : Fin n, x j ∈ Set.Icc (-Real.sqrt (1 + ε)) (-Real.sqrt (1 - ε)) ∪
          Set.Icc (Real.sqrt (1 - ε)) (Real.sqrt (1 + ε))) →
        |realSgn (∏ j, x j) - p.eval x| ≤
          ε ^ N * (1 + ε) ^ ((n : ℝ) / 2) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, by simp, fun x _ => ?_⟩
    norm_num [realSgn]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hle : ε ≤ (N : ℝ) / ((N + n : ℕ) : ℝ)
    · refine ⟨robustParityTruncPoly n N, robustParityTruncPoly_totalDegree_le n N, fun x hx => ?_⟩
      have hx_sq : ∀ j : Fin n, |x j ^ 2 - 1| ≤ ε := fun j =>
        abs_sq_sub_one_le_of_mem_noiseInterval hε0 hε1.le (hx j)
      have herr := robustParityTruncPoly_error_le hn hε0 hε1 hle hx_sq
      have hε_pow : ε ^ (N + 1) ≤ ε ^ N := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hε0 N) hε1.le
      calc |realSgn (∏ j, x j) - (robustParityTruncPoly n N).eval x|
          ≤ (1 + ε) ^ ((n : ℝ) / 2) * ε ^ (N + 1) *
              ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := herr
        _ ≤ (1 + ε) ^ ((n : ℝ) / 2) * ε ^ N *
              ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by gcongr
        _ = ε ^ N * (1 + ε) ^ ((n : ℝ) / 2) *
              ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by ring
    · refine ⟨0, by simp, fun x _ => ?_⟩
      have hgt : (N : ℝ) / ((N + n : ℕ) : ℝ) < ε := lt_of_not_ge hle
      have hpow1 : (1 : ℝ) ≤ ε ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ) := by
        calc (1 : ℝ)
            ≤ ((N : ℝ) / ((N + n : ℕ) : ℝ)) ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ) :=
              choose_add_mul_pow_ge_one hN
          _ ≤ ε ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ) := by
              gcongr
      have hrpow1 : (1 : ℝ) ≤ (1 + ε) ^ ((n : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsg : |realSgn (∏ j, x j) - (0 : MvPolynomial (Fin n) ℝ).eval x| ≤ 1 := by
        rw [map_zero, sub_zero]
        dsimp only [realSgn]
        split_ifs <;> norm_num
      calc |realSgn (∏ j, x j) - (0 : MvPolynomial (Fin n) ℝ).eval x|
          ≤ 1 := hsg
        _ = 1 * 1 * 1 := by ring
        _ ≤ (ε ^ N * ((Nat.choose (N + n) n : ℕ) : ℝ)) * (1 + ε) ^ ((n : ℝ) / 2) * (n : ℝ) := by
            gcongr
        _ = ε ^ N * (1 + ε) ^ ((n : ℝ) / 2) * ((Nat.choose (N + n) n : ℕ) : ℝ) * (n : ℝ) := by
            ring

/-- Specialization to the standard `[-4/3, -2/3] ∪ [2/3, 4/3]` noise interval (`ε = 7/9`,
`N = 22 * n`): `robustParityTruncPoly n (22 * n)` has total degree `≤ 45 * n` and pointwise
error `< 2^{-n}` for every `1 ≤ n`. -/
theorem robustParityPoly_one_third_cube_exp_error {n : ℕ} (hn : 1 ≤ n) :
    (robustParityTruncPoly n (22 * n)).totalDegree ≤ 45 * n ∧
      ∀ x : Fin n → ℝ,
        (∀ j : Fin n, x j ∈ Set.Icc (-4 / 3 : ℝ) (-2 / 3) ∪ Set.Icc (2 / 3 : ℝ) (4 / 3)) →
        |realSgn (∏ j, x j) - (robustParityTruncPoly n (22 * n)).eval x| < (2 : ℝ)⁻¹ ^ n := by
  refine ⟨(robustParityTruncPoly_totalDegree_le n (22 * n)).trans (by omega), fun x hx => ?_⟩
  have hx_sq : ∀ j : Fin n, |x j ^ 2 - 1| ≤ (7 / 9 : ℝ) := fun j => by
    rcases hx j with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have h1 : (4 / 9 : ℝ) ≤ x j ^ 2 := by nlinarith
      have h2 : x j ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · have h1 : (4 / 9 : ℝ) ≤ x j ^ 2 := by nlinarith
      have h2 : x j ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hεN : (7 / 9 : ℝ) ≤ ((22 * n : ℕ) : ℝ) / (((22 * n + n : ℕ) : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (by push_cast; positivity)]
    push_cast
    linarith
  have herr := robustParityTruncPoly_error_le (N := 22 * n) hn (by norm_num) (by norm_num) hεN hx_sq
  have hrpow : (1 + (7 / 9 : ℝ)) ^ ((n : ℝ) / 2) = (4 / 3 : ℝ) ^ n := by
    have h16 : (1 + (7 / 9 : ℝ)) = (4 / 3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (4 / 3 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hbinom : ((Nat.choose (22 * n + n) n : ℕ) : ℝ) ≤ (22 : ℝ) ^ n * (23 / 22 : ℝ) ^ (23 * n) := by
    have heq23 : 22 * n + n = 23 * n := by omega
    rw [heq23]
    have hle : ((Nat.choose (23 * n) n : ℕ) : ℝ) * (1 / 22 : ℝ) ^ n ≤
        (1 + 1 / 22 : ℝ) ^ (23 * n) := by
      rw [add_comm (1 : ℝ) (1 / 22 : ℝ), add_pow]
      have hmem : n ∈ Finset.range (23 * n + 1) := Finset.mem_range.mpr (by omega)
      calc ((Nat.choose (23 * n) n : ℕ) : ℝ) * (1 / 22 : ℝ) ^ n
          = (1 / 22 : ℝ) ^ n * (1 : ℝ) ^ (23 * n - n) * ((Nat.choose (23 * n) n : ℕ) : ℝ) := by
            ring
        _ ≤ ∑ k ∈ Finset.range (23 * n + 1),
              (1 / 22 : ℝ) ^ k * (1 : ℝ) ^ (23 * n - k) * ((Nat.choose (23 * n) k : ℕ) : ℝ) :=
            Finset.single_le_sum
              (f := fun k => (1 / 22 : ℝ) ^ k * (1 : ℝ) ^ (23 * n - k) *
                ((Nat.choose (23 * n) k : ℕ) : ℝ))
              (fun _ _ => by positivity) hmem
    have h22 : (1 / 22 : ℝ) ^ n = ((22 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    have h23 : (1 + 1 / 22 : ℝ) = 23 / 22 := by norm_num
    rw [h22, h23] at hle
    calc ((Nat.choose (23 * n) n : ℕ) : ℝ)
        = (22 : ℝ) ^ n * (((Nat.choose (23 * n) n : ℕ) : ℝ) * ((22 : ℝ) ^ n)⁻¹) := by
          field_simp
      _ ≤ (22 : ℝ) ^ n * (23 / 22 : ℝ) ^ (23 * n) := by gcongr
  have hbase : (7 / 9 : ℝ) ^ 22 * (4 / 3) * 22 * (23 / 22) ^ 23 * (3 / 2) < (1 / 2 : ℝ) := by
    norm_num
  have hpow_le_2 : ((7 / 9 : ℝ) ^ (22 * n + 1) * (4 / 3 : ℝ) ^ n *
      (22 : ℝ) ^ n * (23 / 22 : ℝ) ^ (23 * n) * (n : ℝ)) < (2 : ℝ)⁻¹ ^ n := by
    have hn_le_32_all : ∀ k : ℕ, (k : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
          rcases m with _ | _ | m
          · norm_num
          · norm_num
          · have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
            calc ((m + 3 : ℕ) : ℝ)
                = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
              _ ≤ (3 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) := by linarith
              _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 1 + 1) := by gcongr
              _ = (3 / 2 : ℝ) ^ (m + 3) := by ring
    have hn_le_32 : (n : ℝ) ≤ (3 / 2 : ℝ) ^ n := hn_le_32_all n
    have hlt_pow : ((7 / 9 : ℝ) ^ 22 * (4 / 3) * 22 * (23 / 22) ^ 23 * (3 / 2)) ^ n <
        (1 / 2 : ℝ) ^ n := pow_lt_pow_left₀ hbase (by positivity) (Nat.ne_of_gt hn)
    calc (7 / 9 : ℝ) ^ (22 * n + 1) * (4 / 3 : ℝ) ^ n * (22 : ℝ) ^ n * (23 / 22 : ℝ) ^ (23 * n) *
          (n : ℝ)
        ≤ (7 / 9 : ℝ) ^ (22 * n) * (4 / 3 : ℝ) ^ n * (22 : ℝ) ^ n * (23 / 22 : ℝ) ^ (23 * n) *
            (3 / 2 : ℝ) ^ n := by
          have hpow1 : (7 / 9 : ℝ) ^ (22 * n + 1) ≤ (7 / 9 : ℝ) ^ (22 * n) := by
            rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
          gcongr
      _ = ((7 / 9 : ℝ) ^ 22 * (4 / 3) * 22 * (23 / 22) ^ 23 * (3 / 2)) ^ n := by
          simp only [mul_pow, ← pow_mul]
      _ < (1 / 2 : ℝ) ^ n := hlt_pow
      _ = (2 : ℝ)⁻¹ ^ n := by rw [one_div]
  calc |realSgn (∏ j, x j) - (robustParityTruncPoly n (22 * n)).eval x|
      ≤ (1 + (7 / 9 : ℝ)) ^ ((n : ℝ) / 2) * (7 / 9 : ℝ) ^ (22 * n + 1) *
          ((Nat.choose (22 * n + n) n : ℕ) : ℝ) * (n : ℝ) := herr
    _ = (7 / 9 : ℝ) ^ (22 * n + 1) * (4 / 3 : ℝ) ^ n *
          ((Nat.choose (22 * n + n) n : ℕ) : ℝ) * (n : ℝ) := by rw [hrpow]; ring
    _ ≤ (7 / 9 : ℝ) ^ (22 * n + 1) * (4 / 3 : ℝ) ^ n *
          ((22 : ℝ) ^ n * (23 / 22 : ℝ) ^ (23 * n)) * (n : ℝ) := by gcongr
    _ = (7 / 9 : ℝ) ^ (22 * n + 1) * (4 / 3 : ℝ) ^ n * (22 : ℝ) ^ n *
          (23 / 22 : ℝ) ^ (23 * n) * (n : ℝ) := by ring
    _ < (2 : ℝ)⁻¹ ^ n := hpow_le_2

end PNP.RobustParityMaclaurinCore
