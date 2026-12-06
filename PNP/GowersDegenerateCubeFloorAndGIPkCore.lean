/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GowersCubeSumF2Core
import PNP.GowersRandomPolyFirstMomentCore
import PNP.BPSNOFDiscrepancyAndGIPBounds
import Mathlib.Data.Nat.Log

/-!
# Degenerate-Cube Floor for Raw `Q_k` and Exact `GIP_k` Gowers `U^k` Norms

This module establishes the two complementary walls on the Gowers `U^k` hierarchy:

1. **Degenerate-Cube Lower Floor & Empty Raw Predicate `Q_k` (`Section 1`, W2):**
   - Proves the unconditional integer degenerate-cube floor (`cubeSum_succ_ge_degenerate_floor`):
     for every `m, n : Nat` and EVERY Boolean function `f : F2Vec n → Bool`,
     `depTupleCount n m · (2^n)^2 ≤ cubeSum (m + 1) f`,
     i.e. normalized `Pr[h₁, …, h_{k-1} dep] ≤ ‖f‖_{U^k}^{2^k}`.
   - Proves the exact power-of-two gap inequality (`depTupleCount_mul_two_pow_gt_of_cond`):
     whenever `(2^(k - 1) - 1) · 2^(2^k) > 2^n`, we have
     `(2^n)^(k - 1) < depTupleCount n (k - 1) · 2^(2^k)`.
   - Deduces **strictly on the raw predicate `gowersRawProp k` (`Q_k`)** (with NO `n < n₀(k) ∨ ...`
     bypass disjunction) that `uniformHits (gowersRawProp k) n = 0` whenever
     `2^n < (2^(k - 1) - 1) · 2^(2^k)` (`uniformHits_gowersRawProp_eq_zero_of_cond`), and in
     particular for every `k ≥ Nat.log 2 n + 2` (`uniformHits_gowersRawProp_eq_zero_of_log_le`).
2. **Multiplicative Block Factorization & Exact `AND_k` / `GIP_k` Norms (`Section 2`, W3):**
   - Proves exact disjoint-variable XOR multiplicativity (`cubeSum_disjXor`):
     `cubeSum k (disjXor f g) = cubeSum k f · cubeSum k g`.
   - Proves the exact `AND_k` cube sum (`cubeSum_andFn_eq`, `cubeSum_andFn_rat_eq`):
     `‖AND_k‖_{U^k}^{2^k} = c_k = 1 - 2 · ∏_{j = 1}^{k} (1 - 2^{-j})`,
     with `0 ≤ c_k < 1` for all `k ≥ 1`.
   - Proves the exact `GIP_{k, m}` norm (`cubeSum_gipBlock_rat_eq`, `cubeSum_gipOnN_rat_eq`):
     `‖GIP_{k, m}‖_{U^k}^{2^k} = c_k^m` and `‖GIP_k^{(n)}‖_{U^k}^{2^k} = c_k^{⌊n/k⌋}`,
     bridging directly to `PNP.BPSNOFDiscrepancyAndGIPBounds.gip k m` (`gipBlock_eq_bps_gip`).
   - Deduces that for every `k ≥ 1`, `GIP_{k, m}` passes `Q_k` for all sufficiently large `m`
     (with explicit `k = 3, m = 6` on `n = 18` variables), giving an explicit deterministic
     `⊕ ∘ AND_k` witness breaking `Q_k`.
3. **Exact `decide` Witnesses (`Section 3`):**
   - Verifies `AND_2 = 1/4`, `AND_3 = 11/32`, `AND_4 = 197/512`, `GIP_2(m = 2) = 1/16`,
     `GIP_3(m = 2) = 121/1024 = c_3^2`, direct `F1` cube-sum witnesses (`16`, `1408`, `256`),
     and `W2` boundary witnesses.

## References & Prior-Art Credits

- W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11(3):465–588, 2001,
  `doi:10.1007/s00039-001-0332-9`.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992,
  `doi:10.1016/0022-0000(92)90047-M`.
- Emanuele Viola and Avi Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and
  Protocols*, Theory Comput. 4(1):137–168, 2008, `doi:10.4086/toc.2008.v004a007`.
- Credits `https://github.com/cslib-community/cslib-frontier` (`Fourier/GowersNorm`) and
  `https://github.com/facebookresearch/atlas-lean` (`Additive/GowersNorm`).
-/

namespace PNP.GowersDegenerateCubeFloorAndGIPkCore

open scoped BigOperators
open PNP.NaturalProofsBarrier
open PNP.GowersCubeSumF2Core
open PNP.GowersRandomPolyFirstMomentCore
open PNP.MultipartyNOFAndLSProtocolCore (NOFDomain)
open PNP.BPSNOFDiscrepancyAndGIPBounds (gip xorFinset)

/-! ## Section 1: Degenerate-Cube Lower Floor and Empty Raw `Q_k` (`uniformHits = 0`) -/

/-- **W2 Degenerate-Cube Floor (Exact Integer Form):**
For every `m, n : Nat` and EVERY Boolean function `f : F2Vec n → Bool`,
`depTupleCount n m · (2^n)^2 ≤ cubeSum (m + 1) f`. -/
theorem cubeSum_succ_ge_degenerate_floor (m n : Nat) (f : F2Vec n → Bool) :
    (depTupleCount n m : Int) * ((2 ^ n : Int) ^ 2) ≤ cubeSum (m + 1) f := by
  rw [cubeSum_succ_eq_sum_sq]
  have hsub : (∑ h ∈ Finset.univ.filter (fun h : Fin m → F2Vec n => ¬IsLinIndepF2 h),
        (∑ x : F2Vec n, cubeProd f x h) ^ 2) ≤
      ∑ h : Fin m → F2Vec n, (∑ x : F2Vec n, cubeProd f x h) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hdep_eval : (∑ h ∈ Finset.univ.filter (fun h : Fin m → F2Vec n => ¬IsLinIndepF2 h),
        (∑ x : F2Vec n, cubeProd f x h) ^ 2) =
      (depTupleCount n m : Int) * ((2 ^ n : Int) ^ 2) := by
    have hpt : ∀ h ∈ Finset.univ.filter (fun h : Fin m → F2Vec n => ¬IsLinIndepF2 h),
        (∑ x : F2Vec n, cubeProd f x h) ^ 2 = (2 ^ n : Int) ^ 2 := by
      intro h hh
      have hdep : ¬IsLinIndepF2 h := (Finset.mem_filter.mp hh).2
      have h1 : ∀ x : F2Vec n, cubeProd f x h = 1 :=
        fun x => cubeProd_eq_one_of_not_isLinIndepF2 f x hdep
      simp [h1]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, depTupleCount]
  exact hdep_eval ▸ hsub

/-- **W2 Degenerate-Cube Floor (Normalized Rational Form):**
For every `m, n : Nat` and EVERY `f : F2Vec n → Bool`,
`Pr[h₁, …, h_m dep] ≤ ‖f‖_{U^{m+1}}^{2^{m+1}}`. -/
theorem cubeSum_succ_rat_ge_dep_prob (m n : Nat) (f : F2Vec n → Bool) :
    (depTupleCount n m : ℚ) / ((2 ^ n : ℚ) ^ m) ≤
      (cubeSum (m + 1) f : ℚ) / ((2 ^ n : ℚ) ^ (m + 2)) := by
  have hpos1 : (0 : ℚ) < (2 ^ n : ℚ) ^ m := by positivity
  have hpos2 : (0 : ℚ) < (2 ^ n : ℚ) ^ (m + 2) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hint : ((depTupleCount n m : ℚ) * ((2 ^ n : ℚ) ^ 2)) ≤ (cubeSum (m + 1) f : ℚ) := by
    exact_mod_cast cubeSum_succ_ge_degenerate_floor m n f
  have hpow : (2 ^ n : ℚ) ^ (m + 2) = (2 ^ n : ℚ) ^ m * (2 ^ n : ℚ) ^ 2 := by
    rw [pow_add]
  calc
    (depTupleCount n m : ℚ) * (2 ^ n : ℚ) ^ (m + 2)
      = ((depTupleCount n m : ℚ) * (2 ^ n : ℚ) ^ 2) * (2 ^ n : ℚ) ^ m := by rw [hpow]; ring
    _ ≤ (cubeSum (m + 1) f : ℚ) * (2 ^ n : ℚ) ^ m :=
      mul_le_mul_of_nonneg_right hint (le_of_lt hpos1)

private theorem indepCountFormula_eq_zero_of_lt {n m : Nat} (hnm : n < m) :
    indepCountFormula n m = 0 := by
  unfold indepCountFormula
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hnm) (Nat.sub_self (2 ^ n))

private theorem indepCountFormula_lt_sub_of_ge_two {n m : Nat} (hm : 2 ≤ m) (hmn : m ≤ n) :
    indepCountFormula n m < (2 ^ n - 2 ^ (m - 1)) * (2 ^ n) ^ (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  unfold indepCountFormula
  have hsplit : ∏ i ∈ Finset.range (r + 2), (2 ^ n - 2 ^ i) =
      (2 ^ n - 1) * (∏ i ∈ Finset.range r, (2 ^ n - 2 ^ (i + 1))) * (2 ^ n - 2 ^ (r + 1)) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    simp [mul_comm]
  rw [hsplit]
  have hmid_le : (∏ i ∈ Finset.range r, (2 ^ n - 2 ^ (i + 1))) ≤ (2 ^ n) ^ r := by
    calc
      ∏ i ∈ Finset.range r, (2 ^ n - 2 ^ (i + 1))
        ≤ ∏ _i ∈ Finset.range r, (2 ^ n) :=
          Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)
      _ = (2 ^ n) ^ r := by simp
  have hNpos : 0 < 2 ^ n := Nat.one_le_two_pow
  have hsub_pos : 0 < 2 ^ n - 2 ^ (r + 1) := by
    have hlt : r + 1 < n := by omega
    have hpow : 2 ^ (r + 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) hlt
    omega
  have hlt1 : (2 ^ n - 1) * (2 ^ n - 2 ^ (r + 1)) < 2 ^ n * (2 ^ n - 2 ^ (r + 1)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hNpos Nat.zero_lt_one) hsub_pos
  have hrpos : 0 < (2 ^ n) ^ r := Nat.pow_pos hNpos
  calc
    (2 ^ n - 1) * (∏ i ∈ Finset.range r, (2 ^ n - 2 ^ (i + 1))) * (2 ^ n - 2 ^ (r + 1))
      = ((2 ^ n - 1) * (2 ^ n - 2 ^ (r + 1))) * (∏ i ∈ Finset.range r, (2 ^ n - 2 ^ (i + 1))) := by
        ring
    _ ≤ ((2 ^ n - 1) * (2 ^ n - 2 ^ (r + 1))) * (2 ^ n) ^ r := Nat.mul_le_mul_left _ hmid_le
    _ < (2 ^ n * (2 ^ n - 2 ^ (r + 1))) * (2 ^ n) ^ r := Nat.mul_lt_mul_of_pos_right hlt1 hrpos
    _ = (2 ^ n - 2 ^ (r + 2 - 1)) * (2 ^ n) ^ (r + 2 - 1) := by
        have hsub_eq : r + 2 - 1 = r + 1 := by omega
        rw [hsub_eq, pow_succ]
        ring

/-- **Exact Power-of-Two Gap Lemma:**
For every `k ≥ 1` and `n : Nat`, whenever `(2^(k - 1) - 1) · 2^(2^k) > 2^n`, the exact
dependent-tuple count satisfies `(2^n)^(k - 1) < depTupleCount n (k - 1) · 2^(2^k)`. -/
theorem depTupleCount_mul_two_pow_gt_of_cond {k n : Nat} (hk : 1 ≤ k)
    (hcond : 2 ^ n < (2 ^ (k - 1) - 1) * 2 ^ (2 ^ k)) :
    (2 ^ n) ^ (k - 1) < depTupleCount n (k - 1) * 2 ^ (2 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm_eq : m + 1 - 1 = m := by omega
  rw [hm_eq] at hcond ⊢
  rw [depTupleCount_eq_formula]
  match m with
  | 0 =>
      simp at hcond
  | 1 =>
      have hdep1 : depCountFormula n 1 = 1 := by
        unfold depCountFormula indepCountFormula
        have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        simp; omega
      rw [hdep1]
      simpa using hcond
  | r + 2 =>
      set m := r + 2
      have hm2 : 2 ≤ m := by omega
      by_cases hnm : n < m
      · have h0 : indepCountFormula n m = 0 := indepCountFormula_eq_zero_of_lt hnm
        have hdep : depCountFormula n m = (2 ^ n) ^ m := by
          simp [depCountFormula, h0]
        rw [hdep]
        have hpos : 0 < (2 ^ n) ^ m := Nat.pow_pos Nat.one_le_two_pow
        have h2gt1 : 1 < 2 ^ (2 ^ (m + 1)) := by
          have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
          exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
        calc
          (2 ^ n) ^ m = (2 ^ n) ^ m * 1 := (Nat.mul_one _).symm
          _ < (2 ^ n) ^ m * 2 ^ (2 ^ (m + 1)) := Nat.mul_lt_mul_of_pos_left h2gt1 hpos
      · have hmn : m ≤ n := Nat.le_of_not_lt hnm
        have hlt_pow : 2 ^ n < 2 ^ (m + 2 ^ (m + 1)) := by
          have hsub : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt Nat.one_le_two_pow Nat.zero_lt_one
          have hmul : (2 ^ m - 1) * 2 ^ (2 ^ (m + 1)) < 2 ^ m * 2 ^ (2 ^ (m + 1)) :=
            Nat.mul_lt_mul_of_pos_right hsub Nat.one_le_two_pow
          rw [← pow_add] at hmul
          exact Nat.lt_trans hcond hmul
        have hn_lt : n < m + 2 ^ (m + 1) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
        have hn_le : n ≤ (m - 1) + 2 ^ (m + 1) := by omega
        have hN_le : 2 ^ n ≤ 2 ^ (m - 1) * 2 ^ (2 ^ (m + 1)) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) hn_le
        have hind_lt := indepCountFormula_lt_sub_of_ge_two hm2 hmn
        have hdep_gt : 2 ^ (m - 1) * (2 ^ n) ^ (m - 1) < depCountFormula n m := by
          unfold depCountFormula
          have hle_sub : 2 ^ (m - 1) ≤ 2 ^ n :=
            Nat.pow_le_pow_right (by decide) (by omega : m - 1 ≤ n)
          have hsplit_pow : (2 ^ n - 2 ^ (m - 1)) * (2 ^ n) ^ (m - 1) +
              2 ^ (m - 1) * (2 ^ n) ^ (m - 1) = (2 ^ n) ^ m := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle_sub]
            have hm_succ : m = (m - 1) + 1 := by omega
            conv_rhs => rw [hm_succ, pow_succ, mul_comm]
          omega
        have hpow_m : (2 ^ n) ^ m = 2 ^ n * (2 ^ n) ^ (m - 1) := by
          have hm_succ : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_succ, pow_succ, mul_comm]
        calc
          (2 ^ n) ^ m = 2 ^ n * (2 ^ n) ^ (m - 1) := hpow_m
          _ ≤ (2 ^ (m - 1) * 2 ^ (2 ^ (m + 1))) * (2 ^ n) ^ (m - 1) :=
              Nat.mul_le_mul_right _ hN_le
          _ = (2 ^ (m - 1) * (2 ^ n) ^ (m - 1)) * 2 ^ (2 ^ (m + 1)) := by ring
          _ < depCountFormula n m * 2 ^ (2 ^ (m + 1)) :=
              Nat.mul_lt_mul_of_pos_right hdep_gt Nat.one_le_two_pow

/-- **W2 Pointwise Emptiness of Raw `Q_k`:**
Whenever `1 ≤ k` and `2^n < (2^(k - 1) - 1) · 2^(2^k)`, EVERY Boolean function `f : F2Vec n → Bool`
fails the raw Gowers threshold `gowersRawThresholdFn k n f = false`. -/
theorem gowersRawThresholdFn_false_of_deg_floor {k n : Nat} (hk : 1 ≤ k)
    (hcond : 2 ^ n < (2 ^ (k - 1) - 1) * 2 ^ (2 ^ k)) (f : F2Vec n → Bool) :
    gowersRawThresholdFn k n f = false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfloor := cubeSum_succ_ge_degenerate_floor m n f
  have hgt_nat := depTupleCount_mul_two_pow_gt_of_cond (k := m + 1) (by omega) hcond
  have hm_eq : m + 1 - 1 = m := by omega
  rw [hm_eq] at hgt_nat
  have hgt_int : ((2 ^ n : Int) ^ m) < (depTupleCount n m : Int) * (2 ^ (2 ^ (m + 1)) : Int) := by
    exact_mod_cast hgt_nat
  have hsq_pos : (0 : Int) < (2 ^ n : Int) ^ 2 := by positivity
  have h2k_nn : (0 : Int) ≤ (2 ^ (2 ^ (m + 1)) : Int) := by positivity
  have hstrict : (2 ^ n : Int) ^ (m + 2) < (2 ^ (2 ^ (m + 1)) : Int) * cubeSum (m + 1) f := by
    calc
      (2 ^ n : Int) ^ (m + 2) = (2 ^ n : Int) ^ m * (2 ^ n : Int) ^ 2 := by rw [pow_add]
      _ < ((depTupleCount n m : Int) * (2 ^ (2 ^ (m + 1)) : Int)) * (2 ^ n : Int) ^ 2 :=
          mul_lt_mul_of_pos_right hgt_int hsq_pos
      _ = (2 ^ (2 ^ (m + 1)) : Int) * ((depTupleCount n m : Int) * (2 ^ n : Int) ^ 2) := by ring
      _ ≤ (2 ^ (2 ^ (m + 1)) : Int) * cubeSum (m + 1) f :=
          mul_le_mul_of_nonneg_left hfloor h2k_nn
  simp only [gowersRawThresholdFn, decide_eq_false_iff_not, not_le]
  exact hstrict

/-- **W2 Flagship (`uniformHits Q_k n = 0` Strictly on Raw `Q_k`):**
Whenever `1 ≤ k` and `2^n < (2^(k - 1) - 1) · 2^(2^k)`, the raw Gowers `U^k` predicate
`gowersRawProp k` accepts ZERO truth tables on slice `n`. -/
theorem uniformHits_gowersRawProp_eq_zero_of_cond {k n : Nat} (hk : 1 ≤ k)
    (hcond : 2 ^ n < (2 ^ (k - 1) - 1) * 2 ^ (2 ^ k)) :
    uniformHits (gowersRawProp k) n = 0 := by
  rw [uniformHits_gowersRawProp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _
  rw [gowersRawThresholdFn_false_of_deg_floor hk hcond f]
  decide

/-- Every `k ≥ Nat.log 2 n + 2` satisfies the degenerate-cube emptiness inequality
`2^n < (2^(k - 1) - 1) · 2^(2^k)` unconditionally for all `n : Nat`. -/
theorem log_regime_implies_deg_floor_cond {n k : Nat} (hk : Nat.log 2 n + 2 ≤ k) :
    2 ^ n < (2 ^ (k - 1) - 1) * 2 ^ (2 ^ k) := by
  have hk2 : 2 ≤ k := by omega
  have h1le : 1 ≤ 2 ^ (k - 1) - 1 := by
    have h2 : 2 ≤ 2 ^ (k - 1) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hn_lt_2k : n < 2 ^ k := by
    by_cases hn0 : n = 0
    · subst hn0; exact Nat.one_le_two_pow
    · have hlog : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      exact Nat.lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow_lt : 2 ^ n < 2 ^ (2 ^ k) := Nat.pow_lt_pow_right (by decide) hn_lt_2k
  calc
    2 ^ n < 2 ^ (2 ^ k) := hpow_lt
    _ = 1 * 2 ^ (2 ^ k) := (Nat.one_mul _).symm
    _ ≤ (2 ^ (k - 1) - 1) * 2 ^ (2 ^ k) := Nat.mul_le_mul_right _ h1le

/-- **W2 Logarithmic-Order Collapse (`k ≥ ⌊log₂ n⌋ + 2 ⇒ uniformHits Q_k n = 0`):**
For EVERY `n : Nat` and EVERY `k ≥ Nat.log 2 n + 2`, the raw Gowers `U^k` predicate
`gowersRawProp k` is identically empty on slice `n` (`uniformHits (gowersRawProp k) n = 0`). -/
theorem uniformHits_gowersRawProp_eq_zero_of_log_le {n k : Nat} (hk : Nat.log 2 n + 2 ≤ k) :
    uniformHits (gowersRawProp k) n = 0 :=
  uniformHits_gowersRawProp_eq_zero_of_cond (by omega) (log_regime_implies_deg_floor_cond hk)

/-! ## Section 2: Multiplicative Block Factorization and Exact `AND_k` / `GIP_k` Norms (`W3`) -/

/-- Disjoint-variable XOR `(f ⊕_disj g)(x, y) = f(x) ⊕ g(y)` on `F2Vec (n₁ + n₂)`. -/
def disjXor {n₁ n₂ : Nat} (f : F2Vec n₁ → Bool) (g : F2Vec n₂ → Bool) :
    F2Vec (n₁ + n₂) → Bool :=
  fun z => xor (f (fun i => z (Fin.castAdd n₂ i))) (g (fun j => z (Fin.natAdd n₁ j)))

/-- Canonical additive equivalence `F2Vec (n₁ + n₂) ≃+ F2Vec n₁ × F2Vec n₂`. -/
def f2VecAddEquivProd (n₁ n₂ : Nat) : F2Vec (n₁ + n₂) ≃+ F2Vec n₁ × F2Vec n₂ where
  toFun z := (fun i => z (Fin.castAdd n₂ i), fun j => z (Fin.natAdd n₁ j))
  invFun p := Fin.addCases p.1 p.2
  left_inv z := by
    ext i
    refine Fin.addCases (fun a => by simp) (fun b => by simp) i
  right_inv p := by
    ext i
    · simp
    · simp
  map_add' z₁ z₂ := by
    ext i <;> rfl

/-- **W3 Block-Factorization Lemma:**
`cubeSum k (disjXor f g) = cubeSum k f · cubeSum k g` for all `k, n₁, n₂`. -/
theorem cubeSum_disjXor (k : Nat) {n₁ n₂ : Nat} (f : F2Vec n₁ → Bool) (g : F2Vec n₂ → Bool) :
    cubeSum k (disjXor f g) = cubeSum k f * cubeSum k g := by
  unfold cubeSum
  let e := f2VecAddEquivProd n₁ n₂
  let eTuple : (Fin k → F2Vec (n₁ + n₂)) ≃ (Fin k → F2Vec n₁) × (Fin k → F2Vec n₂) :=
    { toFun := fun h => (fun r => (e (h r)).1, fun r => (e (h r)).2)
      invFun := fun p r => e.symm (p.1 r, p.2 r)
      left_inv := fun h => by ext r i; exact congrFun (e.left_inv (h r)) i
      right_inv := fun ⟨h₁, h₂⟩ => by
        ext r i
        · exact congrFun (congrArg Prod.fst (e.right_inv (h₁ r, h₂ r))) i
        · exact congrFun (congrArg Prod.snd (e.right_inv (h₁ r, h₂ r))) i }
  have hprod_split : ∀ (x : F2Vec (n₁ + n₂)) (h : Fin k → F2Vec (n₁ + n₂)),
      cubeProd (disjXor f g) x h =
        cubeProd f (e x).1 (eTuple h).1 * cubeProd g (e x).2 (eTuple h).2 := by
    intro x h
    unfold cubeProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have h1 : (fun i : Fin n₁ => cubeCorner x h ω (Fin.castAdd n₂ i)) =
        cubeCorner (e x).1 (eTuple h).1 ω := by
      ext i
      simp only [cubeCorner, Pi.add_apply, Finset.sum_apply, e, eTuple, f2VecAddEquivProd,
        AddEquiv.coe_mk, Equiv.coe_fn_mk]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      cases ω r <;> rfl
    have h2 : (fun j : Fin n₂ => cubeCorner x h ω (Fin.natAdd n₁ j)) =
        cubeCorner (e x).2 (eTuple h).2 ω := by
      ext j
      simp only [cubeCorner, Pi.add_apply, Finset.sum_apply, e, eTuple, f2VecAddEquivProd,
        AddEquiv.coe_mk, Equiv.coe_fn_mk]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      cases ω r <;> rfl
    simp only [disjXor, h1, h2, sgnBool_xor]
  calc
    (∑ x : F2Vec (n₁ + n₂), ∑ h : Fin k → F2Vec (n₁ + n₂), cubeProd (disjXor f g) x h)
      = ∑ x : F2Vec (n₁ + n₂), ∑ h : Fin k → F2Vec (n₁ + n₂),
          cubeProd f (e x).1 (eTuple h).1 * cubeProd g (e x).2 (eTuple h).2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => hprod_split x h
    _ = ∑ px : F2Vec n₁ × F2Vec n₂, ∑ ph : (Fin k → F2Vec n₁) × (Fin k → F2Vec n₂),
          cubeProd f px.1 ph.1 * cubeProd g px.2 ph.2 := by
        refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
        exact Fintype.sum_equiv eTuple _ _ fun h => rfl
    _ = (∑ x₁ : F2Vec n₁, ∑ h₁ : Fin k → F2Vec n₁, cubeProd f x₁ h₁) *
        (∑ x₂ : F2Vec n₂, ∑ h₂ : Fin k → F2Vec n₂, cubeProd g x₂ h₂) := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        calc
          (∑ x₂ : F2Vec n₂, ∑ h₁ : Fin k → F2Vec n₁, ∑ h₂ : Fin k → F2Vec n₂,
              cubeProd f x₁ h₁ * cubeProd g x₂ h₂)
            = ∑ h₁ : Fin k → F2Vec n₁, ∑ x₂ : F2Vec n₂, ∑ h₂ : Fin k → F2Vec n₂,
                cubeProd f x₁ h₁ * cubeProd g x₂ h₂ := Finset.sum_comm
          _ = ∑ h₁ : Fin k → F2Vec n₁,
                cubeProd f x₁ h₁ * ∑ x₂ : F2Vec n₂, ∑ h₂ : Fin k → F2Vec n₂, cubeProd g x₂ h₂ := by
              refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.mul_sum]
          _ = (∑ h₁ : Fin k → F2Vec n₁, cubeProd f x₁ h₁) *
              (∑ x₂ : F2Vec n₂, ∑ h₂ : Fin k → F2Vec n₂, cubeProd g x₂ h₂) := by
              rw [Finset.sum_mul]

/-- The constant-`false` function on `r` variables achieves maximal cube sum `(2^r)^(k + 1)`. -/
theorem cubeSum_const_false (k r : Nat) :
    cubeSum k (fun _ : F2Vec r => false) = (2 ^ r : Int) ^ (k + 1) := by
  rw [cubeSum_eq_max_iff_forall_cubeProd_eq_one]
  intro _ _
  simp [cubeProd, sgnBool]

/-- `k`-variable Boolean conjunction `AND_k(x) = ∏_{i < k} x_i` on `F2Vec k`. -/
def andFn (k : Nat) (x : F2Vec k) : Bool :=
  zmod2ToBool (monomialF2 Finset.univ x)

/-- `andFn k x = true` iff every coordinate `x i` equals `1`. -/
theorem andFn_eq_true_iff (k : Nat) (x : F2Vec k) :
    andFn k x = true ↔ ∀ i : Fin k, x i = 1 := by
  unfold andFn monomialF2
  constructor
  · intro h i
    have hm1 : (∏ j : Fin k, x j) = 1 := by
      have hb := congrArg boolToZMod2 h
      rwa [boolToZMod2_zmod2ToBool] at hb
    by_contra hne
    have h0 : x i = 0 := (zmod2_eq_zero_or_one (x i)).resolve_right hne
    have hprod0 : (∏ j : Fin k, x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hprod0] at hm1
    exact absurd hm1 (by decide)
  · intro hall
    simp [hall]

/-- Exact integer numerator `2^(k^2) - 2 · |GL_k(𝔽₂)|` of the `AND_k` Gowers `U^k` norm. -/
def andCubeNum (k : Nat) : Int :=
  (2 ^ k : Int) ^ k - 2 * (indepCountFormula k k : Int)

/-- Exact rational constant `c_k = 1 - 2 · ∏_{j = 1}^k (1 - 2^{-j})` for `‖AND_k‖_{U^k}^{2^k}`. -/
def andGowersConst (k : Nat) : ℚ :=
  1 - 2 * (indepCountFormula k k : ℚ) / ((2 ^ k : ℚ) ^ k)

/-- Product-form characterization `c_k = 1 - 2 · ∏_{i < k} (1 - 2^i / 2^k)`. -/
theorem andGowersConst_eq_prod (k : Nat) :
    andGowersConst k = 1 - 2 * ∏ i ∈ Finset.range k, (1 - (2 : ℚ) ^ i / (2 : ℚ) ^ k) := by
  unfold andGowersConst indepCountFormula
  congr 2
  have hprod : ((∏ i ∈ Finset.range k, (2 ^ k - 2 ^ i) : Nat) : ℚ) / ((2 ^ k : ℚ) ^ k) =
      ∏ i ∈ Finset.range k, (1 - (2 : ℚ) ^ i / (2 : ℚ) ^ k) := by
    have hden : ((2 ^ k : ℚ) ^ k) = ∏ _i ∈ Finset.range k, (2 ^ k : ℚ) := by simp
    rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hik)
    rw [Nat.cast_sub hle]
    have h2k_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
    push_cast
    field_simp
  rw [mul_div_assoc, hprod]

/-- Reindexed product-form characterization `c_k = 1 - 2 · ∏_{j < k} (1 - 1 / 2^{j + 1})`. -/
theorem andGowersConst_eq_inv_pow_prod (k : Nat) :
    andGowersConst k = 1 - 2 * ∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 1)) := by
  rw [andGowersConst_eq_prod]
  congr 2
  refine Finset.prod_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hik := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp hi₁
    have h2 := Finset.mem_range.mp hi₂
    omega
  · intro j hj
    have hjk := Finset.mem_range.mp hj
    exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hik := Finset.mem_range.mp hi
    have hexp : k = i + (k - 1 - i + 1) := by omega
    have hratio : (2 : ℚ) ^ i / (2 : ℚ) ^ k = 1 / (2 : ℚ) ^ (k - 1 - i + 1) := by
      conv_lhs => rw [hexp, pow_add]
      have h2i : (2 : ℚ) ^ i ≠ 0 := by positivity
      field_simp
    rw [hratio]

/-- **W3 Exact `AND_k` Cube-Sum Theorem:**
For every `k : Nat`, `cubeSum k (andFn k) = 2^k · (2^(k^2) - 2 · ∏_{i < k} (2^k - 2^i))`. -/
theorem cubeSum_andFn_eq (k : Nat) :
    cubeSum k (andFn k) = (2 ^ k : Int) * andCubeNum k := by
  have hprod : ∀ (x : F2Vec k) (h : Fin k → F2Vec k),
      cubeProd (andFn k) x h = if IsLinIndepF2 h then -1 else 1 := by
    intro x h
    rw [cubeProd_eq_sgn_iterDeriv, ← sgnZMod2_boolToZMod2, ← iterDerivZ2_boolToZMod2]
    have hfn : (fun y : F2Vec k => boolToZMod2 (andFn k y)) = monomialF2 Finset.univ := by
      ext y; simp [andFn]
    rw [hfn]
    have hmap : Finset.univ.map (Function.Embedding.refl (Fin k)) = (Finset.univ : Finset (Fin k)) := by
      simp
    have hdet_eq : iterDerivZ2 h (monomialF2 Finset.univ) x =
        (dirSubmatrixEmb h (Function.Embedding.refl (Fin k))).det := by
      rw [← hmap, iterDerivZ2_monomial_emb_eq_det]
    rw [hdet_eq]
    have hiff : (dirSubmatrixEmb h (Function.Embedding.refl (Fin k))).det ≠ 0 ↔ IsLinIndepF2 h := by
      rw [← exists_det_ne_zero_iff_isLinIndepF2]
      constructor
      · intro hne
        refine ⟨Finset.univ, Fintype.card_fin k, ?_⟩
        have hsame : (dirSubmatrix h Finset.univ (Fintype.card_fin k)).det =
            (dirSubmatrixEmb h (Function.Embedding.refl (Fin k))).det := by
          rw [← iterDerivZ2_monomial_eq_det h Finset.univ (Fintype.card_fin k) x, hdet_eq]
        rwa [hsame]
      · rintro ⟨S, hS, hne⟩
        have hSuniv : S = Finset.univ :=
          Finset.eq_univ_of_card S (by rw [hS, Fintype.card_fin])
        subst hSuniv
        have hsame : (dirSubmatrix h Finset.univ hS).det =
            (dirSubmatrixEmb h (Function.Embedding.refl (Fin k))).det := by
          rw [← iterDerivZ2_monomial_eq_det h Finset.univ hS x, hdet_eq]
        rwa [← hsame]
    by_cases hind : IsLinIndepF2 h
    · have hne : (dirSubmatrixEmb h (Function.Embedding.refl (Fin k))).det ≠ 0 := hiff.mpr hind
      have h1 : (dirSubmatrixEmb h (Function.Embedding.refl (Fin k))).det = 1 :=
        (zmod2_eq_zero_or_one _).resolve_left hne
      simp [hind, h1, sgnZMod2, sgnBool]
    · have h0 : (dirSubmatrixEmb h (Function.Embedding.refl (Fin k))).det = 0 :=
        not_not.mp (mt hiff.mp hind)
      simp [hind, h0, sgnZMod2, sgnBool]
  unfold cubeSum
  simp_rw [hprod]
  have hinner : (∑ h : Fin k → F2Vec k, if IsLinIndepF2 h then (-1 : Int) else 1) =
      andCubeNum k := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_neg_one, mul_one]
    change -(indepTupleCount k k : Int) + (depTupleCount k k : Int) = andCubeNum k
    have hsum := indepTupleCount_add_depTupleCount k k
    have hind := indepTupleCount_eq_prod k k
    unfold andCubeNum
    have hsum_int : (indepTupleCount k k : Int) + (depTupleCount k k : Int) = (2 ^ k : Int) ^ k := by
      exact_mod_cast hsum
    have hind_int : (indepTupleCount k k : Int) = (indepCountFormula k k : Int) := by
      exact_mod_cast hind
    omega
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, card_f2Vec, nsmul_eq_mul]
  push_cast
  rfl

/-- **W3 Exact Rational `AND_k` Norm:**
`(cubeSum k (andFn k) : ℚ) / (2^k)^(k + 1) = andGowersConst k`. -/
theorem cubeSum_andFn_rat_eq (k : Nat) :
    (cubeSum k (andFn k) : ℚ) / ((2 ^ k : ℚ) ^ (k + 1)) = andGowersConst k := by
  rw [cubeSum_andFn_eq]
  unfold andCubeNum andGowersConst
  push_cast
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

/-- Positivity of `|GL_k(𝔽₂)| = indepCountFormula k k` for every `k : Nat`. -/
theorem indepCountFormula_self_pos (k : Nat) : 0 < indepCountFormula k k := by
  unfold indepCountFormula
  refine Finset.prod_pos fun i hi => ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hlt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by decide) hik
  omega

/-- Strict sub-unity `andGowersConst k < 1` for every `k : Nat`, and non-negativity
`0 ≤ andGowersConst k` for every `k ≥ 1`. -/
theorem andGowersConst_bounds {k : Nat} (hk : 1 ≤ k) :
    0 ≤ andGowersConst k ∧ andGowersConst k < 1 := by
  constructor
  · rw [← cubeSum_andFn_rat_eq]
    exact div_nonneg (by exact_mod_cast cubeSum_nonneg hk (andFn k)) (by positivity)
  · unfold andGowersConst
    have hpos : (0 : ℚ) < 2 * (indepCountFormula k k : ℚ) / ((2 ^ k : ℚ) ^ k) := by
      have hgl : (0 : ℚ) < (indepCountFormula k k : ℚ) := by
        exact_mod_cast indepCountFormula_self_pos k
      positivity
    linarith

/-- `m`-block Generalized Inner Product `GIP_{k, m}` on `k * m` variables:
XOR of `m` disjoint `k`-variable `AND_k` blocks. -/
def gipBlock (k : Nat) : (m : Nat) → F2Vec (k * m) → Bool
  | 0 => fun _ => false
  | m + 1 => disjXor (gipBlock k m) (andFn k)

/-- **W3 Exact Integer `GIP_{k, m}` Cube Sum:**
`cubeSum k (gipBlock k m) = (cubeSum k (andFn k))^m = (2^k · andCubeNum k)^m`. -/
theorem cubeSum_gipBlock_eq (k : Nat) :
    ∀ m : Nat, cubeSum k (gipBlock k m) = ((2 ^ k : Int) * andCubeNum k) ^ m
  | 0 => by
      simp [gipBlock, cubeSum_const_false]
  | m + 1 => by
      simp only [gipBlock]
      rw [cubeSum_disjXor, cubeSum_gipBlock_eq k m, cubeSum_andFn_eq, pow_succ]

/-- **W3 Exact Rational `GIP_{k, m}` Norm:**
`‖GIP_{k, m}‖_{U^k}^{2^k} = c_k^m`. -/
theorem cubeSum_gipBlock_rat_eq (k m : Nat) :
    (cubeSum k (gipBlock k m) : ℚ) / ((2 ^ (k * m) : ℚ) ^ (k + 1)) = (andGowersConst k) ^ m := by
  rw [cubeSum_gipBlock_eq, ← cubeSum_andFn_eq]
  push_cast
  have hden : ((2 ^ (k * m) : ℚ) ^ (k + 1)) = ((2 ^ k : ℚ) ^ (k + 1)) ^ m := by
    rw [pow_mul, ← pow_mul, mul_comm m (k + 1), pow_mul]
  rw [hden, ← div_pow, cubeSum_andFn_rat_eq]

/-- `GIP_k` on an arbitrary `n`-bit input `F2Vec n`: takes `⌊n / k⌋` disjoint `AND_k` blocks
and ignores the `n % k` trailing bits. -/
def gipOnN (k n : Nat) (x : F2Vec n) : Bool :=
  disjXor (gipBlock k (n / k)) (fun _ : F2Vec (n % k) => false)
    (fun i => x (Fin.cast (Nat.div_add_mod n k) i))

/-- **W3 Exact `GIP_k` Norm on Arbitrary `n` Bits (`‖GIP_k^{(n)}‖_{U^k}^{2^k} = c_k^{⌊n/k⌋}`):** -/
theorem cubeSum_gipOnN_rat_eq (k n : Nat) :
    (cubeSum k (gipOnN k n) : ℚ) / ((2 ^ n : ℚ) ^ (k + 1)) = (andGowersConst k) ^ (n / k) := by
  have heq_n : k * (n / k) + n % k = n := Nat.div_add_mod n k
  let e : F2Vec n ≃+ F2Vec (k * (n / k) + n % k) :=
    { toFun := fun x i => x (Fin.cast heq_n i)
      invFun := fun y j => y (Fin.cast heq_n.symm j)
      left_inv := fun x => by ext j; simp
      right_inv := fun y => by ext i; simp
      map_add' := fun _ _ => rfl }
  have hcs : cubeSum k (gipOnN k n) =
      cubeSum k (disjXor (gipBlock k (n / k)) (fun _ : F2Vec (n % k) => false)) :=
    cubeSum_comp_addEquiv e _
  rw [hcs, cubeSum_disjXor, cubeSum_const_false]
  push_cast
  have hden : ((2 ^ n : ℚ) ^ (k + 1)) =
      ((2 ^ (k * (n / k)) : ℚ) ^ (k + 1)) * ((2 ^ (n % k) : ℚ) ^ (k + 1)) := by
    have h2 : (2 : ℚ) ^ n = (2 : ℚ) ^ (k * (n / k)) * (2 : ℚ) ^ (n % k) := by
      rw [← pow_add, heq_n]
    rw [h2, mul_pow]
  rw [hden]
  have hrem_ne : ((2 ^ (n % k) : ℚ) ^ (k + 1)) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hrem_ne]
  exact cubeSum_gipBlock_rat_eq k (n / k)

/-- Coordinate embedding from `NOFDomain k (fun _ => Fin m → Bool)` into `F2Vec (k * m)`
mapping party `j : Fin k`, block `r : Fin m` to bit `r * k + j`. -/
def nofToF2Vec (k m : Nat) (x : NOFDomain k (fun _ => Fin m → Bool)) : F2Vec (k * m) :=
  fun idx =>
    have hk : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have h0m : k * m = 0 := by rw [hk0, Nat.zero_mul]
      have hlt : idx.val < k * m := idx.isLt
      omega
    boolToZMod2 (x ⟨idx.val % k, Nat.mod_lt _ hk⟩ ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩)

private theorem xorFinset_fin_succ (m : Nat) (f : Fin (m + 1) → Bool) :
    xorFinset (Finset.univ : Finset (Fin (m + 1))) f =
      xor (xorFinset (Finset.univ : Finset (Fin m)) (fun r => f r.castSucc)) (f (Fin.last m)) := by
  have hsgn : PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (xorFinset (Finset.univ : Finset (Fin (m + 1))) f) =
      PNP.BPSNOFDiscrepancyAndGIPBounds.sgn
        (xor (xorFinset (Finset.univ : Finset (Fin m)) (fun r => f r.castSucc)) (f (Fin.last m))) := by
    rw [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn_xor, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn_xorFinset,
      PNP.BPSNOFDiscrepancyAndGIPBounds.sgn_xorFinset, Fin.prod_univ_castSucc]
  generalize hx : xorFinset (Finset.univ : Finset (Fin (m + 1))) f = a at hsgn
  generalize hy : xor (xorFinset (Finset.univ : Finset (Fin m)) (fun r => f r.castSucc)) (f (Fin.last m)) = b at hsgn
  cases a <;> cases b <;> simp [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn] at hsgn ⊢

/-- **Exact Bridge to `PNP.BPSNOFDiscrepancyAndGIPBounds.gip`:**
Under the canonical coordinate packing `nofToF2Vec k m`, `gipBlock k m` computes the exact
same Boolean function as `BPSNOFDiscrepancyAndGIPBounds.gip k m`. -/
theorem gipBlock_eq_bps_gip (k : Nat) :
    ∀ (m : Nat) (x : NOFDomain k (fun _ => Fin m → Bool)),
      gipBlock k m (nofToF2Vec k m x) = gip k m x
  | 0, x => by
      simp [gipBlock, gip, xorFinset]
  | m + 1, x => by
      have hk0_or_pos : k = 0 ∨ 0 < k := Nat.eq_zero_or_pos k
      rcases hk0_or_pos with rfl | hk
      · change xor (gipBlock 0 m (fun i : Fin (0 * m) => nofToF2Vec 0 (m + 1) x (Fin.castAdd 0 i)))
            (andFn 0 (fun j : Fin 0 => nofToF2Vec 0 (m + 1) x (Fin.natAdd (0 * m) j))) =
          gip 0 (m + 1) x
        have hih := gipBlock_eq_bps_gip 0 m (fun j r => x j r.castSucc)
        have hlhs : (fun i : Fin (0 * m) => nofToF2Vec 0 (m + 1) x (Fin.castAdd 0 i)) =
            nofToF2Vec 0 m (fun j r => x j r.castSucc) := by
          ext i; exact absurd i.isLt (by simp)
        have hand0 : andFn 0 (fun j : Fin 0 => nofToF2Vec 0 (m + 1) x (Fin.natAdd (0 * m) j)) = true := by
          simp [andFn, monomialF2]
        rw [hlhs, hih, hand0, gip, gip, xorFinset_fin_succ]
        simp
      · change xor (gipBlock k m (fun i : Fin (k * m) => nofToF2Vec k (m + 1) x (Fin.castAdd k i)))
            (andFn k (fun j : Fin k => nofToF2Vec k (m + 1) x (Fin.natAdd (k * m) j))) =
          gip k (m + 1) x
        let x' : NOFDomain k (fun _ => Fin m → Bool) := fun j r => x j r.castSucc
        have hleft : (fun i : Fin (k * m) => nofToF2Vec k (m + 1) x (Fin.castAdd k i)) =
            nofToF2Vec k m x' := by
          ext i
          simp [nofToF2Vec, x']
        have hval_last : ∀ j : Fin k,
            nofToF2Vec k (m + 1) x (Fin.natAdd (k * m) j) = boolToZMod2 (x j (Fin.last m)) := by
          intro j
          have hmod : (k * m + j.val) % k = j.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          have hdiv : (k * m + j.val) / k = m := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hk,
              Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          simp only [nofToF2Vec]
          congr 1
          have hfin1 : (⟨(k * m + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
          have hfin2 : (⟨(k * m + j.val) / k, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hdiv
          change x ⟨(k * m + j.val) % k, Nat.mod_lt _ hk⟩ ⟨(k * m + j.val) / k, _⟩ = x j (Fin.last m)
          rw [hfin1, hfin2]
        have hright : andFn k (fun j : Fin k => nofToF2Vec k (m + 1) x (Fin.natAdd (k * m) j)) =
            (List.finRange k).all (fun j => x j (Fin.last m)) := by
          apply Bool.eq_iff_iff.mpr
          rw [andFn_eq_true_iff, List.all_eq_true]
          constructor
          · intro h j _
            have hj := h j
            rw [hval_last j] at hj
            cases hx : x j (Fin.last m)
            · rw [hx] at hj; exact absurd hj (by decide)
            · rfl
          · intro hall j
            rw [hval_last j, hall j (List.mem_finRange j)]
            rfl
        rw [hleft, gipBlock_eq_bps_gip k m x', hright, gip, gip, xorFinset_fin_succ]

/-- `GIP_{k, m}` passes the raw Gowers threshold `Q_k` whenever `2^(2^k) · c_k^m ≤ 1`. -/
theorem gipBlock_passes_gowersRawThresholdFn {k m : Nat}
    (hle : (2 ^ (2 ^ k) : ℚ) * (andGowersConst k) ^ m ≤ 1) :
    gowersRawThresholdFn k (k * m) (gipBlock k m) = true := by
  simp only [gowersRawThresholdFn, decide_eq_true_eq]
  have hrat : (2 ^ (2 ^ k) : ℚ) * (cubeSum k (gipBlock k m) : ℚ) ≤
      (2 ^ (k * m) : ℚ) ^ (k + 1) := by
    have hden_pos : (0 : ℚ) < (2 ^ (k * m) : ℚ) ^ (k + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
    rw [one_mul, ← cubeSum_gipBlock_rat_eq k m, mul_div_assoc',
      div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
    exact hmul
  exact_mod_cast hrat

/-- Explicit deterministic `⊕ ∘ AND_3` witness passing `Q_3`:
`GIP_{3, 6}` on `n = 18` variables satisfies `(11/32)^6 ≤ 2^{-8} < (11/32)^5`, so
`gowersRawThresholdFn 3 18 (gipBlock 3 6) = true`. -/
theorem gip3_m6_passes_gowersRawProp :
    gowersRawThresholdFn 3 18 (gipBlock 3 6) = true ∧
    (2 ^ (2 ^ 3) : ℚ) * (andGowersConst 3) ^ 6 ≤ 1 ∧
    1 < (2 ^ (2 ^ 3) : ℚ) * (andGowersConst 3) ^ 5 := by
  have hc3 : andGowersConst 3 = 11 / 32 := by
    unfold andGowersConst indepCountFormula
    norm_num [Finset.prod_range_succ]
  have h6 : (2 ^ (2 ^ 3) : ℚ) * (andGowersConst 3) ^ 6 ≤ 1 := by rw [hc3]; norm_num
  have h5 : 1 < (2 ^ (2 ^ 3) : ℚ) * (andGowersConst 3) ^ 5 := by rw [hc3]; norm_num
  exact ⟨gipBlock_passes_gowersRawThresholdFn h6, h6, h5⟩

/-- **Deterministic `GIP_k` Wall Across Every `k ≥ 1`:**
Since `0 ≤ c_k < 1`, for every `k ≥ 1` there exists `m₀` such that for all `m ≥ m₀`,
`GIP_{k, m}` (a depth-2 `⊕ ∘ AND_k` function of size `m`) passes the raw Gowers threshold `Q_k`. -/
theorem exists_gipBlock_passes_gowersRawThresholdFn {k : Nat} (hk : 1 ≤ k) :
    ∃ m₀ : Nat, ∀ m ≥ m₀, gowersRawThresholdFn k (k * m) (gipBlock k m) = true := by
  obtain ⟨hc_nn, hc_lt1⟩ := andGowersConst_bounds hk
  by_cases hc0 : andGowersConst k = 0
  · refine ⟨1, fun m hm => gipBlock_passes_gowersRawThresholdFn ?_⟩
    rw [hc0, zero_pow (by omega : m ≠ 0), mul_zero]
    norm_num
  · have hc_pos : 0 < andGowersConst k := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have hinv_gt1 : 1 < (andGowersConst k)⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt1
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (((2 ^ (2 ^ k) : ℚ) - 1) / ((andGowersConst k)⁻¹ - 1))
    refine ⟨m₀, fun m hm => gipBlock_passes_gowersRawThresholdFn ?_⟩
    have hinv_sub_pos : 0 < (andGowersConst k)⁻¹ - 1 := sub_pos.mpr hinv_gt1
    have hbern : 1 + (m : ℚ) * ((andGowersConst k)⁻¹ - 1) ≤ ((andGowersConst k)⁻¹) ^ m := by
      have h := one_add_mul_le_pow (a := (andGowersConst k)⁻¹ - 1) (by linarith) m
      simpa using h
    have hm_ge : (m₀ : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hge_2k : (2 ^ (2 ^ k) : ℚ) ≤ ((andGowersConst k)⁻¹) ^ m := by
      have h1 : (2 ^ (2 ^ k) : ℚ) - 1 < (m₀ : ℚ) * ((andGowersConst k)⁻¹ - 1) :=
        (div_lt_iff₀ hinv_sub_pos).mp hm₀
      have h2 : (m₀ : ℚ) * ((andGowersConst k)⁻¹ - 1) ≤ (m : ℚ) * ((andGowersConst k)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_right hm_ge (le_of_lt hinv_sub_pos)
      linarith
    have hpow_pos : 0 < (andGowersConst k) ^ m := pow_pos hc_pos m
    have hmul := mul_le_mul_of_nonneg_right hge_2k (le_of_lt hpow_pos)
    rwa [inv_pow, inv_mul_cancel₀ (ne_of_gt hpow_pos)] at hmul

/-! ## Section 3: Exact `decide` Witnesses for `AND_{2,3,4}`, `GIP_{2,3}`, and `W2` Boundaries -/

/-- Exact rational values of `c_2, c_3, c_4` (`1/4, 11/32, 197/512`) and `GIP_2(m=2), GIP_3(m=2)`
(`1/16, 121/1024 = c_3^2`). -/
theorem gip_and_exact_rat_witnesses :
    andGowersConst 2 = 1 / 4 ∧
    andGowersConst 3 = 11 / 32 ∧
    andGowersConst 4 = 197 / 512 ∧
    (cubeSum 2 (gipBlock 2 2) : ℚ) / ((2 ^ (2 * 2) : ℚ) ^ 3) = 1 / 16 ∧
    (cubeSum 3 (gipBlock 3 2) : ℚ) / ((2 ^ (3 * 2) : ℚ) ^ 4) = 121 / 1024 := by
  have hc2 : andGowersConst 2 = 1 / 4 := by
    unfold andGowersConst indepCountFormula; norm_num [Finset.prod_range_succ]
  have hc3 : andGowersConst 3 = 11 / 32 := by
    unfold andGowersConst indepCountFormula; norm_num [Finset.prod_range_succ]
  have hc4 : andGowersConst 4 = 197 / 512 := by
    unfold andGowersConst indepCountFormula; norm_num [Finset.prod_range_succ]
  refine ⟨hc2, hc3, hc4, ?_, ?_⟩
  · rw [cubeSum_gipBlock_rat_eq, hc2]; norm_num
  · rw [cubeSum_gipBlock_rat_eq, hc3]; norm_num

/-- Exact integer cube-sum values for `AND_{2,3,4}` and `GIP_{2,3}(m = 2)` verified from
`cubeSum_andFn_eq` and `cubeSum_gipBlock_eq`. -/
theorem decide_and_gip_integer_witnesses :
    cubeSum 2 (andFn 2) = 16 ∧
    cubeSum 3 (andFn 3) = 1408 ∧
    cubeSum 4 (andFn 4) = 403456 ∧
    cubeSum 2 (gipBlock 2 2) = 256 ∧
    cubeSum 3 (gipBlock 3 2) = 1982464 := by
  rw [cubeSum_andFn_eq, cubeSum_andFn_eq, cubeSum_andFn_eq,
    cubeSum_gipBlock_eq, cubeSum_gipBlock_eq]
  decide

/-- Direct kernel `decide` evaluation of the raw `F1` sum-of-squares cube sum on `AND_2` (`16`)
and `GIP_2(m = 2)` (`256`), plus `W2` boundary checks (`k = 2..4`). -/
theorem decide_direct_f1_and_w2_boundary_witnesses :
    (∑ h : Fin 1 → F2Vec 2, (∑ x : F2Vec 2, cubeProd (andFn 2) x h) ^ 2) = 16 ∧
    (∑ h : Fin 1 → F2Vec 4, (∑ x : F2Vec 4, cubeProd (gipBlock 2 2) x h) ^ 2) = 256 ∧
    2 ^ 3 < (2 ^ 1 - 1) * 2 ^ (2 ^ 2) ∧
    2 ^ 9 < (2 ^ 2 - 1) * 2 ^ (2 ^ 3) ∧
    2 ^ 18 < (2 ^ 3 - 1) * 2 ^ (2 ^ 4) := by
  decide

end PNP.GowersDegenerateCubeFloorAndGIPkCore
