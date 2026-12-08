/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.CKRST20FiniteFieldHittingSetEquationCore
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log

/-!
# Characteristic-Zero Bounded-Coefficient Algebraically Natural Equations (`CKRST '20`)

This module formalizes the characteristic-zero bounded-coefficient equations from:

- P. Chatterjee, M. Kumar, C. Ramya, R. Saptharishi, and A. Tengse, *On the Existence of
  Algebraically Natural Proofs*, *FOCS 2020*, `doi:10.1109/FOCS46700.2020.00085`
  (`arXiv:2004.14147v4`, 2025, Sections 3.1 & 4.2).

## Contents

1. **Prime-Power LCM Lower Bound & CRT Proxy Evaluations (`Claim 4.4`, `Section 1`):**
   - Proves via Kummer's theorem (`padicValNat_choose`) and `Nat.centralBinom` that
     `2 ^ m ≤ Finset.lcm (Finset.Icc 1 (2 * m)) id` for every `m ≥ 1`,
   - Deduces Claim 4.4: any nonzero integer `|v| ≤ M` fails to be divisible by some
     modulus `r` with `2 ≤ r ≤ 2 * (Nat.log 2 M + 1)`, hence every nonzero bounded-coefficient
     polynomial with `f(a) ≠ 0` has non-divisible CRT proxy inner product
     `⟨coeff f, eval̃_r(a)⟩ ≢ 0 (mod r)` with `|⟨coeff f, eval̃_r(a)⟩| ≤ N * L`.
2. **Explicit CRT Equation `P_N` & Constructive `ArithDAG` Compilation (`Theorem 4.3`,
   `Section 2`):**
   - Constructs `ckrstCRTEqPoly n d H L R := OR_ℚ(z) · ∏_{a ∈ H} ∏_{r=2}^L Q_r(⟨z, eval̃_r(a)⟩)`
     where `OR_ℚ(z) = 1 - ∏_m (1 - z_m^2)` and `Q_r(x) = ∏_{i ∈ [-R, R], ¬ (r ∣ i)} (x - i)`,
   - Proves exact soundness on `{-1, 0, 1}`-coefficient polynomials (`P_N(coeff f) = 0` for all
     `f ∈ C'`, and `P_N(coeff g) ≠ 0` for every nonzero `{-1, 0, 1}`-coeff `g` vanishing on `H`),
   - Compiles `P_N` into an explicit well-formed `ArithDAG ℚ (monomialDim n d)` of polynomial
     size and degree `O(t · L · R · N)`.
3. **Siegel's Lemma Witness Nontriviality & Quantitative `{0, 1}^N` Largeness (`Section 3`):**
   - Invokes Mathlib's `Int.Matrix.exists_ne_zero_int_vec_norm_le` (`Mathlib.NumberTheory.SiegelsLemma`)
     to produce a nonzero `{-1, 0, 1}`-coefficient witness `h` with `h|_H ≡ 0` whenever
     `(N * max 1 (B^d))^t < 2^(N - t)`,
   - Proves the companion `{0, 1}^N` pigeonhole fiber count (`2^N ≤ (2 * N * B^d + 1)^t * (hits + 1)`),
     establishing witness nontriviality (`IsNontrivialEquation`) and exponential largeness,
   - Assembles Theorem 4.3 (`ckrst20_thm4_3_bounded_coeff_equation`), Theorems 1.6 & 1.8 via
     Heintz–Schnorr box hitting sets, and a concrete `n = 2, d = 2` verification witness.

## Attribution and Partitioning

Heintz–Schnorr hitting sets (*STOC 1980*, `doi:10.1145/800141.804674`) are independently
mechanized in `https://github.com/google-deepmind/formal-papers`
(`PaperLib/Computability/Circuit/HeintzSchnorr.lean`), and the algebraic natural-proof barrier
framework appears in `PNP.AlgebraicNaturalProofsBarrier` and
`https://github.com/cslib-community/cslib-frontier` (`Arithmetic/NaturalProof.lean`).
This module contributes the `CKRST '20` CRT proxy equation, Siegel largeness, and Theorems
4.3, 1.6, and 1.8.
-/

set_option autoImplicit false

namespace PNP.CKRST20BoundedCoeffCRTEquationCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.AlgebraicNaturalProofs
open PNP.CKRST20FiniteFieldHittingSetEquationCore

/-! ## Section 1: Prime-Power LCM Bound and CRT Proxy Evaluations (`Claim 4.4`) -/

/-- Kummer's valuation bound on the central binomial coefficient: for every prime `p` and `m ≥ 1`,
`p ^ padicValNat p (Nat.centralBinom m) ≤ 2 * m`. -/
theorem prime_pow_padicValNat_centralBinom_le {p m : Nat} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    p ^ padicValNat p (Nat.centralBinom m) ≤ 2 * m := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hlog : Nat.log p (2 * m) < Nat.log p (2 * m) + 1 := Nat.lt_succ_self _
  have hkum := padicValNat_choose (p := p) (n := 2 * m) (k := m) (by omega) hlog
  have hcard_le : padicValNat p (Nat.choose (2 * m) m) ≤ Nat.log p (2 * m) := by
    rw [hkum]
    calc ((Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter fun i =>
            p ^ i ≤ m % p ^ i + (2 * m - m) % p ^ i).card
        ≤ (Finset.Ico 1 (Nat.log p (2 * m) + 1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.log p (2 * m) := by simp
  calc p ^ padicValNat p (Nat.choose (2 * m) m)
      ≤ p ^ Nat.log p (2 * m) := Nat.pow_le_pow_right hp.out.pos hcard_le
    _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)

/-- Divisibility of the LCM: `Nat.centralBinom m ∣ (Finset.Icc 1 (2 * m)).lcm id` for every
`m ≥ 1`. -/
theorem centralBinom_dvd_lcm_Icc {m : Nat} (hm : 1 ≤ m) :
    Nat.centralBinom m ∣ (Finset.Icc 1 (2 * m)).lcm id := by
  have hcb_ne : Nat.centralBinom m ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hlcm_ne : (Finset.Icc 1 (2 * m)).lcm id ≠ 0 := by
    intro h0
    have h1 : (1 : Nat) ∣ (Finset.Icc 1 (2 * m)).lcm id :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
    have h2 : (2 : Nat) ∣ (Finset.Icc 1 (2 * m)).lcm id :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    -- Use `Nat.lcm` positivity via divisibility from every positive element
    have hpos : 0 < (Finset.Icc 1 (2 * m)).lcm id := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      have := Finset.lcm_eq_zero_iff.mp hz
      rcases this with ⟨x, hx, hx0⟩
      have hx1 := (Finset.mem_Icc.mp hx).1
      simp only [id_eq] at hx0
      omega
    exact hpos.ne' h0
  rw [← Nat.factorization_le_iff_dvd hcb_ne hlcm_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hle := prime_pow_padicValNat_centralBinom_le (p := p) hm
    have hpow_pos : 1 ≤ p ^ padicValNat p (Nat.centralBinom m) := Nat.one_le_pow _ _ hp.pos
    have hdvd : p ^ padicValNat p (Nat.centralBinom m) ∣ (Finset.Icc 1 (2 * m)).lcm id :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpow_pos, hle⟩)
    have hfac_eq : (Nat.centralBinom m).factorization p = padicValNat p (Nat.centralBinom m) :=
      Nat.factorization_def (Nat.centralBinom m) hp
    rw [hfac_eq]
    exact (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hdvd
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Elementary Exponential LCM Lower Bound (`two_pow_le_lcm_Icc`):**
For every `m ≥ 1`, `2 ^ m ≤ (Finset.Icc 1 (2 * m)).lcm id`. -/
theorem two_pow_le_lcm_Icc {m : Nat} (hm : 1 ≤ m) :
    2 ^ m ≤ (Finset.Icc 1 (2 * m)).lcm id := by
  by_cases hm3 : 3 ≤ m
  · have hlin : 2 * m + 1 ≤ 2 ^ m := by
      induction m with
      | zero => omega
      | succ k ih =>
          by_cases hk : 3 ≤ k
          · have h1 := ih (by omega) hk
            rw [Nat.pow_succ]
            omega
          · have hk2 : k = 2 := by omega
            subst hk2
            decide
    have h4 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
    have hdvd := centralBinom_dvd_lcm_Icc hm
    have hlcm_pos : 0 < (Finset.Icc 1 (2 * m)).lcm id := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      rcases Finset.lcm_eq_zero_iff.mp hz with ⟨x, hx, hx0⟩
      have hx1 := (Finset.mem_Icc.mp hx).1
      simp only [id_eq] at hx0
      omega
    have hcb_le : Nat.centralBinom m ≤ (Finset.Icc 1 (2 * m)).lcm id :=
      Nat.le_of_dvd hlcm_pos hdvd
    have hmul : 2 ^ m * 2 ^ m ≤ 2 ^ m * (Finset.Icc 1 (2 * m)).lcm id := by
      calc 2 ^ m * 2 ^ m = 4 ^ m := by rw [← Nat.mul_pow]
        _ ≤ (2 * m + 1) * Nat.centralBinom m := h4
        _ ≤ 2 ^ m * (Finset.Icc 1 (2 * m)).lcm id := Nat.mul_le_mul hlin hcb_le
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))
  · have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · have h2 : (2 : Nat) ∣ (Finset.Icc 1 2).lcm id :=
        Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
      have hlcm_pos : 0 < (Finset.Icc 1 2).lcm id := by
        rw [Nat.pos_iff_ne_zero]
        intro hz
        rcases Finset.lcm_eq_zero_iff.mp hz with ⟨x, hx, hx0⟩
        have hx1 := (Finset.mem_Icc.mp hx).1
        simp only [id_eq] at hx0
        omega
      exact Nat.le_of_dvd hlcm_pos h2
    · have h4 : (4 : Nat) ∣ (Finset.Icc 1 4).lcm id :=
        Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
      have hlcm_pos : 0 < (Finset.Icc 1 4).lcm id := by
        rw [Nat.pos_iff_ne_zero]
        intro hz
        rcases Finset.lcm_eq_zero_iff.mp hz with ⟨x, hx, hx0⟩
        have hx1 := (Finset.mem_Icc.mp hx).1
        simp only [id_eq] at hx0
        omega
      exact Nat.le_of_dvd hlcm_pos h4

/-- **CRT Small Non-Divisor Lemma (`exists_small_nondivisor`):**
For every nonzero integer `v` with `v.natAbs ≤ M`, there exists an integer modulus `r` with
`2 ≤ r ≤ 2 * (Nat.log 2 M + 1)` such that `¬ ((r : Int) ∣ v)`. -/
theorem exists_small_nondivisor {v : Int} {M : Nat} (hv : v ≠ 0) (hM : v.natAbs ≤ M) :
    ∃ r : Nat, 2 ≤ r ∧ r ≤ 2 * (Nat.log 2 M + 1) ∧ ¬ ((r : Int) ∣ v) := by
  let k := Nat.log 2 M + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hM_lt : M < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have h2_le : 2 ^ k ≤ (Finset.Icc 1 (2 * k)).lcm id := two_pow_le_lcm_Icc hk1
  have hv_lt : v.natAbs < (Finset.Icc 1 (2 * k)).lcm id :=
    lt_of_le_of_lt hM (lt_of_lt_of_le hM_lt h2_le)
  have hv_pos : 0 < v.natAbs := Int.natAbs_pos.mpr hv
  have hnot_dvd_lcm : ¬ ((Finset.Icc 1 (2 * k)).lcm id ∣ v.natAbs) := fun hd =>
    Nat.not_le_of_lt hv_lt (Nat.le_of_dvd hv_pos hd)
  have hex : ∃ r ∈ Finset.Icc 1 (2 * k), ¬ (r ∣ v.natAbs) := by
    by_contra hall
    push Not at hall
    exact hnot_dvd_lcm (Finset.lcm_dvd hall)
  obtain ⟨r, hr_mem, hr_ndvd⟩ := hex
  have hr_bounds := Finset.mem_Icc.mp hr_mem
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have hr1 : r = 1 := by omega
    subst hr1
    exact hr_ndvd (one_dvd _)
  refine ⟨r, hr2, hr_bounds.2, fun hd => hr_ndvd ?_⟩
  exact Int.natCast_dvd.mp hd

/-- Integer monomial evaluation `m(a) = ∏_{k < n} a_k^{e_k}` at an integer point `a : Fin n → ℤ`. -/
def evalMonomialInt {n d : Nat} (a : Fin n → Int) (m : MonomialBound n d) : Int :=
  ∏ k : Fin n, a k ^ monomialExp m k

/-- CRT proxy monomial evaluation `eval̃_r(a)_m := m(a) mod r ∈ [0, r - 1]` (`CKRST '20` §4.2). -/
def evalProxyInt {n d : Nat} (r : Nat) (a : Fin n → Int) (m : MonomialBound n d) : Int :=
  evalMonomialInt a m % (r : Int)

/-- Congruence between exact integer inner product and CRT proxy inner product modulo `r`. -/
theorem sum_mul_evalProxyInt_modEq {n d : Nat} (r : Nat) (a : Fin n → Int)
    (c : MonomialBound n d → Int) :
    (r : Int) ∣
      ((∑ m : MonomialBound n d, c m * evalMonomialInt a m) -
        ∑ m : MonomialBound n d, c m * evalProxyInt r a m) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ => ?_
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ (c m)
  unfold evalProxyInt
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]

/-- **Claim 4.4 (`CKRST '20`, CRT Proxy Non-Divisibility):**
For any integer-coefficient polynomial `f` (`c : MonomialBound n d → ℤ`) evaluated at
`a : Fin n → ℤ`, if `∑_m c_m m(a) ≠ 0` and `|∑_m c_m m(a)| ≤ M`, then there exists a modulus
`2 ≤ r ≤ 2 * (Nat.log 2 M + 1)` such that `¬ ((r : ℤ) ∣ ∑_m c_m · eval̃_r(a)_m)`. -/
theorem ckrst20_claim4_4_crt_proxy {n d M : Nat} (a : Fin n → Int)
    (c : MonomialBound n d → Int)
    (hnz : ∑ m : MonomialBound n d, c m * evalMonomialInt a m ≠ 0)
    (hbound : (∑ m : MonomialBound n d, c m * evalMonomialInt a m).natAbs ≤ M) :
    ∃ r : Nat, 2 ≤ r ∧ r ≤ 2 * (Nat.log 2 M + 1) ∧
      ¬ ((r : Int) ∣ ∑ m : MonomialBound n d, c m * evalProxyInt r a m) := by
  obtain ⟨r, hr2, hrle, hndvd⟩ := exists_small_nondivisor hnz hbound
  refine ⟨r, hr2, hrle, fun hd_proxy => hndvd ?_⟩
  have hdiff := sum_mul_evalProxyInt_modEq r a c
  have hsum := dvd_add hdiff hd_proxy
  simpa [sub_add_cancel] using hsum

/-- Predicate asserting that `f : MvPolynomial (Fin n) ℚ` has degree `≤ d` and all coefficients
in `Δ = {-1, 0, 1}`. -/
def IsUnitCoeffPoly (n d : Nat) (f : MvPolynomial (Fin n) ℚ) : Prop :=
  f.totalDegree ≤ d ∧
    ∀ m : MonomialBound n d,
      coeffVec n d f m = -1 ∨ coeffVec n d f m = 0 ∨ coeffVec n d f m = 1

/-- Bounded `{-1, 0, 1}`-coefficient subclass `C' ⊆ C` at degree `≤ d`. -/
def UnitCoeffSubclass (n d : Nat) (C : PolyClass ℚ n) : PolyClass ℚ n :=
  { f | f ∈ C ∧ IsUnitCoeffPoly n d f }

/-- Integer coefficient vector extracted from a `{-1, 0, 1}`-coefficient polynomial. -/
noncomputable def unitCoeffInt {n d : Nat} (f : MvPolynomial (Fin n) ℚ) :
    MonomialBound n d → Int :=
  fun m =>
    if coeffVec n d f m = 1 then 1
    else if coeffVec n d f m = -1 then -1
    else 0

/-- Exact cast and `|c m| ≤ 1` properties of `unitCoeffInt` on `IsUnitCoeffPoly`. -/
theorem unitCoeffInt_spec {n d : Nat} {f : MvPolynomial (Fin n) ℚ}
    (hf : IsUnitCoeffPoly n d f) :
    (∀ m : MonomialBound n d, ((unitCoeffInt f m : Int) : ℚ) = coeffVec n d f m) ∧
    (∀ m : MonomialBound n d, (unitCoeffInt f m).natAbs ≤ 1) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · unfold unitCoeffInt
    rcases hf.2 m with h1 | h0 | hpos
    · have hne : (-1 : ℚ) ≠ 1 := by norm_num
      simp [h1, hne]
    · have hne1 : (0 : ℚ) ≠ 1 := by norm_num
      have hne2 : (0 : ℚ) ≠ -1 := by norm_num
      simp [h0, hne1, hne2]
    · simp [hpos]
  · unfold unitCoeffInt
    split_ifs <;> decide

private theorem natAbs_prod_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Int) :
    (∏ k ∈ s, f k).natAbs = ∏ k ∈ s, (f k).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private theorem natAbs_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Int) :
    (∑ k ∈ s, f k).natAbs ≤ ∑ k ∈ s, (f k).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Box bound on `|evalMonomialInt a m|`: if `|a_k| ≤ B` for every `k`, then
`(evalMonomialInt a m).natAbs ≤ B ^ d`. -/
theorem natAbs_evalMonomialInt_le {n d B : Nat} (hB : 1 ≤ B) {a : Fin n → Int}
    (ha : ∀ k : Fin n, (a k).natAbs ≤ B) (m : MonomialBound n d) :
    (evalMonomialInt a m).natAbs ≤ B ^ d := by
  unfold evalMonomialInt
  have hprod : (∏ k : Fin n, a k ^ monomialExp m k).natAbs =
      ∏ k : Fin n, (a k).natAbs ^ monomialExp m k := by
    rw [natAbs_prod_eq]
    refine Finset.prod_congr rfl fun k _ => Int.natAbs_pow _ _
  rw [hprod]
  calc ∏ k : Fin n, (a k).natAbs ^ monomialExp m k
      ≤ ∏ k : Fin n, B ^ monomialExp m k :=
        Finset.prod_le_prod fun k _ => Nat.pow_le_pow_left (ha k) _
    _ = B ^ (∑ k : Fin n, monomialExp m k) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ B ^ d := by
        have hsum : ∑ k : Fin n, monomialExp m k = expSum (monomialExp m) := by
          have h : ∀ {p : Nat} (e : Fin p → Nat), ∑ k : Fin p, e k = expSum e := by
            intro p
            induction p with
            | zero => intro _; simp [expSum]
            | succ p ih =>
                intro e
                rw [Fin.sum_univ_succ, expSum]
                exact congrArg (e 0 + ·) (ih (Fin.tail e))
          exact h (monomialExp m)
        rw [hsum]
        exact Nat.pow_le_pow_right hB (monomialExp_sum_le m)

/-- Absolute-value bound on exact evaluation of a `{-1, 0, 1}`-coefficient polynomial on `[−B, B]^n`:
`|∑_m c_m · m(a)| ≤ N · B^d`. -/
theorem natAbs_sum_unitCoeff_evalMonomial_le {n d B : Nat} (hB : 1 ≤ B)
    {a : Fin n → Int} (ha : ∀ k : Fin n, (a k).natAbs ≤ B)
    {c : MonomialBound n d → Int} (hc : ∀ m, (c m).natAbs ≤ 1) :
    (∑ m : MonomialBound n d, c m * evalMonomialInt a m).natAbs ≤ monomialDim n d * B ^ d := by
  calc (∑ m : MonomialBound n d, c m * evalMonomialInt a m).natAbs
      ≤ ∑ m : MonomialBound n d, (c m * evalMonomialInt a m).natAbs :=
        natAbs_sum_le _ _
    _ ≤ ∑ _m : MonomialBound n d, B ^ d := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Int.natAbs_mul]
        calc (c m).natAbs * (evalMonomialInt a m).natAbs
            ≤ 1 * B ^ d := Nat.mul_le_mul (hc m) (natAbs_evalMonomialInt_le hB ha m)
          _ = B ^ d := Nat.one_mul _
    _ = monomialDim n d * B ^ d := by simp

/-- Absolute-value bound on the CRT proxy inner product for `{-1, 0, 1}` coefficients:
`|∑_m c_m · eval̃_r(a)_m| ≤ N · r`. -/
theorem natAbs_sum_unitCoeff_evalProxy_le {n d r : Nat} (hr : 1 ≤ r)
    (a : Fin n → Int) {c : MonomialBound n d → Int} (hc : ∀ m, (c m).natAbs ≤ 1) :
    (∑ m : MonomialBound n d, c m * evalProxyInt r a m).natAbs ≤ monomialDim n d * r := by
  calc (∑ m : MonomialBound n d, c m * evalProxyInt r a m).natAbs
      ≤ ∑ m : MonomialBound n d, (c m * evalProxyInt r a m).natAbs :=
        natAbs_sum_le _ _
    _ ≤ ∑ _m : MonomialBound n d, r := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Int.natAbs_mul]
        have hmod_nn : 0 ≤ evalProxyInt r a m :=
          Int.emod_nonneg _ (by omega : (r : Int) ≠ 0)
        have hmod_lt : evalProxyInt r a m < (r : Int) :=
          Int.emod_lt_of_pos _ (by omega : (0 : Int) < (r : Int))
        have habs : (evalProxyInt r a m).natAbs ≤ r := by omega
        calc (c m).natAbs * (evalProxyInt r a m).natAbs
            ≤ 1 * r := Nat.mul_le_mul (hc m) habs
          _ = r := Nat.one_mul _
    _ = monomialDim n d * r := by simp

/-! ## Section 2: Explicit CRT Equation `P_N` and Constructive `ArithDAG` (`Theorem 4.3`) -/

/-- Characteristic-zero `OR` polynomial `1 - ∏_m (1 - z_m^2)` on `MonomialBound n d`. -/
noncomputable def orPolyRat (n d : Nat) : MvPolynomial (MonomialBound n d) ℚ :=
  1 - ∏ m : MonomialBound n d, (1 - MvPolynomial.X m ^ 2)

/-- Exact evaluation of `orPolyRat` on `{-1, 0, 1}`-coefficient vectors: `0` at `c = 0` and
`1` at every nonzero `c ∈ {-1, 0, 1}^N`. -/
theorem eval_orPolyRat_unitCoeff {n d : Nat} {c : MonomialBound n d → Int}
    (hc : ∀ m, (c m).natAbs ≤ 1) :
    (c = 0 → MvPolynomial.eval (fun m => (c m : ℚ)) (orPolyRat n d) = 0) ∧
    (c ≠ 0 → MvPolynomial.eval (fun m => (c m : ℚ)) (orPolyRat n d) = 1) := by
  unfold orPolyRat
  constructor
  · intro hc0
    subst hc0
    simp
  · intro hcnz
    have hex : ∃ m : MonomialBound n d, c m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcnz (funext hall)
    obtain ⟨m₀, hm₀⟩ := hex
    have hsq : ((c m₀ : Int) : ℚ) ^ 2 = 1 := by
      have habs : (c m₀).natAbs = 1 := by
        have hle := hc m₀
        have hpos : 0 < (c m₀).natAbs := Int.natAbs_pos.mpr hm₀
        omega
      rcases Int.natAbs_eq (c m₀) with hpos | hneg
      · rw [hpos, habs]; norm_num
      · rw [hneg, habs]; norm_num
    rw [map_sub, map_one, map_prod]
    have hprod0 : ∏ m : MonomialBound n d,
        MvPolynomial.eval (fun k => (c k : ℚ)) (1 - MvPolynomial.X m ^ 2) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
      simp [hsq]
    rw [hprod0, sub_zero]

/-- Set of integers in `[-R, R]` not divisible by `r`. -/
def nonDivInts (r R : Nat) : Finset Int :=
  (Finset.Icc (-(R : Int)) (R : Int)).filter fun i => ¬ ((r : Int) ∣ i)

/-- Cardinality upper bound: `(nonDivInts r R).card ≤ 2 * R + 1`. -/
theorem card_nonDivInts_le (r R : Nat) : (nonDivInts r R).card ≤ 2 * R + 1 := by
  unfold nonDivInts
  calc ((Finset.Icc (-(R : Int)) (R : Int)).filter fun i => ¬ ((r : Int) ∣ i)).card
      ≤ (Finset.Icc (-(R : Int)) (R : Int)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = ((R : Int) + 1 - (-(R : Int))).toNat := Int.card_Icc (-(R : Int)) (R : Int)
    _ = 2 * R + 1 := by omega

/-- Linear CRT proxy form `∑_m eval̃_r(a)_m · z_m` over `ℚ`. -/
noncomputable def proxyLinearForm (n d r : Nat) (a : Fin n → Int) :
    MvPolynomial (MonomialBound n d) ℚ :=
  ∑ m : MonomialBound n d, MvPolynomial.C (evalProxyInt r a m : ℚ) * MvPolynomial.X m

/-- CRT proxy factor `Q_r(⟨z, eval̃_r(a)⟩) = ∏_{i ∈ [-R, R], r ∤ i} (⟨z, eval̃_r(a)⟩ - i)`. -/
noncomputable def qModFactor (n d r R : Nat) (a : Fin n → Int) :
    MvPolynomial (MonomialBound n d) ℚ :=
  ∏ i ∈ nonDivInts r R, (proxyLinearForm n d r a - MvPolynomial.C (i : ℚ))

/-- Exact evaluation characterization of `qModFactor`: for any integer vector `c` whose proxy
inner product `u = ∑_m c_m · eval̃_r(a)_m` satisfies `|u| ≤ R`, `qModFactor` vanishes at `c`
if and only if `¬ ((r : ℤ) ∣ u)`. -/
theorem eval_qModFactor_eq_zero_iff {n d r R : Nat} (a : Fin n → Int)
    (c : MonomialBound n d → Int)
    (hR : (∑ m : MonomialBound n d, c m * evalProxyInt r a m).natAbs ≤ R) :
    MvPolynomial.eval (fun m => (c m : ℚ)) (qModFactor n d r R a) = 0 ↔
      ¬ ((r : Int) ∣ ∑ m : MonomialBound n d, c m * evalProxyInt r a m) := by
  set u : Int := ∑ m : MonomialBound n d, c m * evalProxyInt r a m
  have hlin : MvPolynomial.eval (fun m => (c m : ℚ)) (proxyLinearForm n d r a) = (u : ℚ) := by
    unfold proxyLinearForm
    rw [map_sum]
    push_cast [u]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mul_comm]
  unfold qModFactor
  rw [map_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi_mem, hi_zero⟩
    simp only [map_sub, hlin, MvPolynomial.eval_C, sub_eq_zero] at hi_zero
    have hui : u = i := Int.cast_injective hi_zero
    rw [hui]
    exact (Finset.mem_filter.mp hi_mem).2
  · intro hndvd
    have hu_mem : u ∈ nonDivInts r R := by
      rw [nonDivInts, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hndvd⟩ <;> omega
    refine ⟨u, hu_mem, ?_⟩
    simp [hlin]

/-- **Explicit `CKRST '20` Bounded-Coefficient CRT Equation Polynomial (`ckrstCRTEqPoly`,
Theorem 4.3):**
`P_N(z) = OR_ℚ(z) · ∏_{a ∈ H} ∏_{r ∈ [2, L]} Q_r(⟨z, eval̃_r(a)⟩)`. -/
noncomputable def ckrstCRTEqPoly (n d : Nat) (H : Finset (Fin n → Int)) (L R : Nat) :
    MvPolynomial (MonomialBound n d) ℚ :=
  orPolyRat n d * ∏ a ∈ H, ∏ r ∈ Finset.Icc 2 L, qModFactor n d r R a

/-- Evaluation identity linking `MvPolynomial.eval` over `ℚ` to exact integer inner product. -/
theorem eval_rat_eq_int_sum {n d : Nat} (a : Fin n → Int)
    {f : MvPolynomial (Fin n) ℚ} (hf : IsUnitCoeffPoly n d f) :
    MvPolynomial.eval (fun k => (a k : ℚ)) f =
      ((∑ m : MonomialBound n d, unitCoeffInt f m * evalMonomialInt a m : Int) : ℚ) := by
  have hev := eval₂_eq_sum_coeffVec (F := ℚ) (K := ℚ) (fun k => (a k : ℚ)) hf.1
  have hcast : MvPolynomial.eval₂ (algebraMap ℚ ℚ) (fun k => (a k : ℚ)) f =
      MvPolynomial.eval (fun k => (a k : ℚ)) f := rfl
  rw [← hcast, hev]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← (unitCoeffInt_spec hf).1 m]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  unfold evalMonomialAt evalMonomialInt
  push_cast
  rfl

/-- **Soundness of `ckrstCRTEqPoly` on Hit `{-1, 0, 1}` Polynomials:**
For any `f` with `IsUnitCoeffPoly n d f`, if `f` is hit by some `a ∈ H ⊆ [-B, B]^n` (or `f = 0`),
then `ckrstCRTEqPoly n d H L R` vanishes on `coeffVec n d f` whenever
`2 * (Nat.log 2 (N * B^d) + 1) ≤ L` and `N * L ≤ R`. -/
theorem eval_ckrstCRTEqPoly_eq_zero_of_hit {n d B L R : Nat} (hB : 1 ≤ B)
    {H : Finset (Fin n → Int)} (hH_box : ∀ a ∈ H, ∀ k : Fin n, (a k).natAbs ≤ B)
    (hL : 2 * (Nat.log 2 (monomialDim n d * B ^ d) + 1) ≤ L)
    (hR : monomialDim n d * L ≤ R)
    {f : MvPolynomial (Fin n) ℚ} (hf : IsUnitCoeffPoly n d f)
    (hzero_or_hit : f = 0 ∨ ∃ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) f ≠ 0) :
    MvPolynomial.eval (coeffVec n d f) (ckrstCRTEqPoly n d H L R) = 0 := by
  have hc_eq : coeffVec n d f = fun m => (unitCoeffInt f m : ℚ) :=
    funext fun m => ((unitCoeffInt_spec hf).1 m).symm
  rw [hc_eq]
  unfold ckrstCRTEqPoly
  rw [map_mul]
  rcases hzero_or_hit with rfl | ⟨a, haH, hanz⟩
  · have hc0 : unitCoeffInt (0 : MvPolynomial (Fin n) ℚ) (n := n) (d := d) = 0 := by
      funext m; simp [unitCoeffInt]
    rw [hc0, (eval_orPolyRat_unitCoeff (fun _ => by simp)).1 rfl, zero_mul]
  · rw [eval_rat_eq_int_sum a hf] at hanz
    have hsum_nz : ∑ m : MonomialBound n d, unitCoeffInt f m * evalMonomialInt a m ≠ 0 :=
      fun h0 => hanz (by simp [h0])
    have hsum_bd := natAbs_sum_unitCoeff_evalMonomial_le hB (hH_box a haH) (unitCoeffInt_spec hf).2
    obtain ⟨r, hr2, hrle, hndvd⟩ := ckrst20_claim4_4_crt_proxy a (unitCoeffInt f) hsum_nz hsum_bd
    have hr_mem : r ∈ Finset.Icc 2 L := Finset.mem_Icc.mpr ⟨hr2, hrle.trans hL⟩
    have hproxy_bd :
        (∑ m : MonomialBound n d, unitCoeffInt f m * evalProxyInt r a m).natAbs ≤ R := by
      have h1 := natAbs_sum_unitCoeff_evalProxy_le (by omega : 1 ≤ r) a (unitCoeffInt_spec hf).2
      exact h1.trans ((Nat.mul_le_mul_left _ (hrle.trans hL)).trans hR)
    have hq0 : MvPolynomial.eval (fun m => (unitCoeffInt f m : ℚ)) (qModFactor n d r R a) = 0 :=
      (eval_qModFactor_eq_zero_iff a (unitCoeffInt f) hproxy_bd).mpr hndvd
    have hinner0 : MvPolynomial.eval (fun m => (unitCoeffInt f m : ℚ))
        (∏ r' ∈ Finset.Icc 2 L, qModFactor n d r' R a) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero hr_mem hq0
    have houter0 : MvPolynomial.eval (fun m => (unitCoeffInt f m : ℚ))
        (∏ a' ∈ H, ∏ r' ∈ Finset.Icc 2 L, qModFactor n d r' R a') = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero haH hinner0
    rw [houter0, mul_zero]

/-- **Non-Vanishing on Vanishing Nonzero `{-1, 0, 1}` Polynomials:**
Any nonzero `{-1, 0, 1}`-coefficient polynomial `g` of degree `≤ d` that vanishes on every
point `a ∈ H` evaluates `ckrstCRTEqPoly n d H L R` to a nonzero rational whenever
`monomialDim n d * L ≤ R`. -/
theorem eval_ckrstCRTEqPoly_ne_zero_of_vanish {n d L R : Nat}
    {H : Finset (Fin n → Int)} (hR : monomialDim n d * L ≤ R)
    {g : MvPolynomial (Fin n) ℚ} (hg : IsUnitCoeffPoly n d g) (hgnz : g ≠ 0)
    (hvan : ∀ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) g = 0) :
    MvPolynomial.eval (coeffVec n d g) (ckrstCRTEqPoly n d H L R) ≠ 0 := by
  have hc_eq : coeffVec n d g = fun m => (unitCoeffInt g m : ℚ) :=
    funext fun m => ((unitCoeffInt_spec hg).1 m).symm
  have hcnz : unitCoeffInt g (n := n) (d := d) ≠ 0 := by
    intro h0
    apply hgnz
    rw [← polyOfCoeffVec_coeffVec_of_totalDegree_le hg.1, hc_eq, h0]
    simp [polyOfCoeffVec]
  rw [hc_eq]
  unfold ckrstCRTEqPoly
  rw [map_mul, (eval_orPolyRat_unitCoeff (unitCoeffInt_spec hg).2).2 hcnz, one_mul, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
  have hr_bounds := Finset.mem_Icc.mp hr
  have hproxy_bd :
      (∑ m : MonomialBound n d, unitCoeffInt g m * evalProxyInt r a m).natAbs ≤ R :=
    (natAbs_sum_unitCoeff_evalProxy_le (by omega) a (unitCoeffInt_spec hg).2).trans
      ((Nat.mul_le_mul_left _ hr_bounds.2).trans hR)
  rw [Ne, eval_qModFactor_eq_zero_iff a (unitCoeffInt g) hproxy_bd, not_not]
  have hev0 := hvan a ha
  rw [eval_rat_eq_int_sum a hg] at hev0
  have hsum0 : ∑ m : MonomialBound n d, unitCoeffInt g m * evalMonomialInt a m = 0 :=
    Int.cast_injective (α := ℚ) (hev0.trans Int.cast_zero.symm)
  have hdiff := sum_mul_evalProxyInt_modEq (n := n) (d := d) r a (unitCoeffInt g)
  rw [hsum0, zero_sub] at hdiff
  exact dvd_neg.mp hdiff

/-- Explicit formula `ArithCirc ℚ (monomialDim n d)` compiling `ckrstCRTEqPoly n d H L R`. -/
noncomputable def ckrstCRTEqCirc (n d : Nat) (H : Finset (Fin n → Int)) (L R : Nat) :
    ArithCirc ℚ (monomialDim n d) :=
  let N := monomialDim n d
  let orTerms : List (ArithCirc ℚ N) :=
    (List.finRange N).map fun m => circOneSub (circPow (.var m) 2)
  let orCirc := circOneSub (circProd orTerms)
  let qFactors : List (ArithCirc ℚ N) :=
    H.toList.flatMap fun a =>
      (Finset.Icc 2 L).toList.map fun r =>
        let linSum := circSum ((List.finRange N).map fun m =>
          .mul (.const (evalProxyInt r a m : ℚ)) (.var m))
        let terms := (nonDivInts r R).toList.map fun (i : Int) =>
          .add linSum (.const (-(i : ℚ)))
        circProd terms
  .mul orCirc (circProd qFactors)

/-- **Constructibility of `ckrstCRTEqPoly` (`ckrstCRTEqPoly_hasAlgCircuitSize`):**
Compiles `ckrstCRTEqPoly n d H L R` into a well-formed `ArithDAG ℚ (monomialDim n d)` of
syntactic degree `≤ 2 * N + |H| * L * (2 * R + 1)` and gate size
`≤ 12 * (|H| + 1) * (L + 1) * (2 * R + 1) * N + 20 * N`. -/
theorem ckrstCRTEqPoly_hasAlgCircuitSize (n d : Nat) (H : Finset (Fin n → Int)) (L R : Nat) :
    HasAlgCircuitSize ℚ (monomialDim n d) (ckrstCRTEqPoly n d H L R)
      (12 * (H.card + 1) * (L + 1) * (2 * R + 1) * monomialDim n d + 20 * monomialDim n d)
      (2 * monomialDim n d + H.card * L * (2 * R + 1)) := by
  let N := monomialDim n d
  have hN1 : 1 ≤ N := monomialDim_pos n d
  have hlen_fr : (List.finRange N).length = N := List.length_finRange
  let orTerms : List (ArithCirc ℚ N) :=
    (List.finRange N).map fun m => circOneSub (circPow (.var m) 2)
  have horTerms_len : orTerms.length = N := by simp [orTerms, hlen_fr]
  have horTerms_sz : ∀ x ∈ orTerms, x.size ≤ 8 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
    simp [circOneSub, circPow, ArithCirc.size]
  have horTerms_deg : ∀ x ∈ orTerms, x.degree ≤ 2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
    simp [circOneSub, circPow, ArithCirc.degree]
  let qFactors : List (ArithCirc ℚ N) :=
    H.toList.flatMap fun a =>
      (Finset.Icc 2 L).toList.map fun r =>
        let linSum := circSum ((List.finRange N).map fun m =>
          .mul (.const (evalProxyInt r a m : ℚ)) (.var m))
        let terms := (nonDivInts r R).toList.map fun (i : Int) =>
          .add linSum (.const (-(i : ℚ)))
        circProd terms
  have hIcc_len : (Finset.Icc 2 L).toList.length ≤ L := by
    rw [Finset.length_toList, Nat.card_Icc]
    omega
  have hqFactors_len : qFactors.length ≤ H.card * L := by
    have hlen : qFactors.length = H.card * (Finset.Icc 2 L).toList.length := by
      simp [qFactors, List.length_flatMap, List.map_const']
    rw [hlen]
    exact Nat.mul_le_mul_left H.card hIcc_len
  have hqFactors_sz : ∀ x ∈ qFactors, x.size ≤ (2 * R + 1) * (4 * N + 4) + 1 := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨a, _, hx1⟩
    rcases List.mem_map.mp hx1 with ⟨r, _, rfl⟩
    let ms := (List.finRange N).map fun m =>
      (ArithCirc.mul (.const (evalProxyInt r a m : ℚ)) (.var m) : ArithCirc ℚ N)
    have hsum_sz : (circSum ms).size ≤ 4 * N + 1 := by
      have h1 := (circSum_spec ms).2.1 3 (fun t ht => by
        rcases List.mem_map.mp ht with ⟨m, _, rfl⟩; simp [ArithCirc.size])
      rw [List.length_map, hlen_fr] at h1
      omega
    let terms := (nonDivInts r R).toList.map fun (i : Int) =>
      (ArithCirc.add (circSum ms) (.const (-(i : ℚ))) : ArithCirc ℚ N)
    have hterms_sz : ∀ t ∈ terms, t.size ≤ 4 * N + 3 := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      simp only [ArithCirc.size]
      omega
    have hp := (circProd_spec terms).2.1 (4 * N + 3) hterms_sz
    have htlen : terms.length ≤ 2 * R + 1 := by
      simp only [terms, List.length_map, Finset.length_toList]
      exact card_nonDivInts_le r R
    dsimp only
    calc (circProd terms).size
        ≤ terms.length * (4 * N + 3 + 1) + 1 := hp
      _ ≤ (2 * R + 1) * (4 * N + 4) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ htlen) 1
  have hqFactors_deg : ∀ x ∈ qFactors, x.degree ≤ 2 * R + 1 := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨a, _, hx1⟩
    rcases List.mem_map.mp hx1 with ⟨r, _, rfl⟩
    let ms := (List.finRange N).map fun m =>
      (ArithCirc.mul (.const (evalProxyInt r a m : ℚ)) (.var m) : ArithCirc ℚ N)
    have hsum_deg : (circSum ms).degree ≤ 1 := (circSum_spec ms).2.2 1 (fun t ht => by
      rcases List.mem_map.mp ht with ⟨m, _, rfl⟩; simp [ArithCirc.degree])
    let terms := (nonDivInts r R).toList.map fun (i : Int) =>
      (ArithCirc.add (circSum ms) (.const (-(i : ℚ))) : ArithCirc ℚ N)
    have hterms_deg : ∀ t ∈ terms, t.degree ≤ 1 := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      simp only [ArithCirc.degree]
      exact max_le hsum_deg (Nat.zero_le 1)
    have hp := (circProd_spec terms).2.2 1 hterms_deg
    have htlen : terms.length ≤ 2 * R + 1 := by
      simp only [terms, List.length_map, Finset.length_toList]
      exact card_nonDivInts_le r R
    dsimp only
    calc (circProd terms).degree
        ≤ terms.length * 1 := hp
      _ ≤ 2 * R + 1 := by omega
  have hC_poly : (ckrstCRTEqCirc n d H L R).toMvPoly = ckrstCRTEqPoly n d H L R := by
    change (circOneSub (circProd orTerms)).toMvPoly * (circProd qFactors).toMvPoly =
      ckrstCRTEqPoly n d H L R
    rw [(circOneSub_spec _).1, (circProd_spec orTerms).1, (circProd_spec qFactors).1]
    have hor_eq : 1 - (orTerms.map ArithCirc.toMvPoly).prod = orPolyRat n d := by
      unfold orPolyRat
      congr 1
      have hmap : orTerms.map ArithCirc.toMvPoly =
          (List.finRange N).map fun m => (1 - MvPolynomial.X m ^ 2 : MvPolynomial (Fin N) ℚ) := by
        simp only [orTerms, List.map_map]
        refine List.map_congr_left fun m _ => ?_
        simp [circOneSub, circPow, ArithCirc.toMvPoly, ArithCirc.evalRing, pow_two]
        ring
      rw [hmap, ← Fin.prod_univ_def]
    have hq_eq : (qFactors.map ArithCirc.toMvPoly).prod =
        ∏ a ∈ H, ∏ r ∈ Finset.Icc 2 L, qModFactor n d r R a := by
      have h1 : ∀ (a : Fin n → Int) (r : Nat),
          (circProd ((nonDivInts r R).toList.map fun (i : Int) =>
            ArithCirc.add (circSum ((List.finRange N).map fun m =>
              .mul (.const (evalProxyInt r a m : ℚ)) (.var m))) (.const (-(i : ℚ))))).toMvPoly =
          qModFactor n d r R a := by
        intro a r
        rw [(circProd_spec _).1, List.map_map]
        have hsum_eq : (circSum ((List.finRange N).map fun m =>
            (ArithCirc.mul (.const (evalProxyInt r a m : ℚ)) (.var m) : ArithCirc ℚ N))).toMvPoly =
            proxyLinearForm n d r a := by
          rw [(circSum_spec _).1, List.map_map, ← Fin.sum_univ_def]
          rfl
        have hmap :
            (nonDivInts r R).toList.map (ArithCirc.toMvPoly ∘ fun (i : Int) =>
              ArithCirc.add (circSum ((List.finRange N).map fun m =>
                .mul (.const (evalProxyInt r a m : ℚ)) (.var m))) (.const (-(i : ℚ)))) =
            (nonDivInts r R).toList.map fun (i : Int) =>
              proxyLinearForm n d r a - MvPolynomial.C (i : ℚ) := by
          refine List.map_congr_left fun i _ => ?_
          change (circSum _).toMvPoly + MvPolynomial.C (-(i : ℚ)) = _
          rw [hsum_eq, map_neg, sub_eq_add_neg]
        rw [hmap]
        unfold qModFactor
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.prod_eq_multiset_prod]
      have h2 : ∀ a : Fin n → Int,
          (((Finset.Icc 2 L).toList.map fun r =>
            circProd ((nonDivInts r R).toList.map fun (i : Int) =>
              ArithCirc.add (circSum ((List.finRange N).map fun m =>
                .mul (.const (evalProxyInt r a m : ℚ)) (.var m))) (.const (-(i : ℚ))))).map
            ArithCirc.toMvPoly).prod =
          ∏ r ∈ Finset.Icc 2 L, qModFactor n d r R a := by
        intro a
        rw [List.map_map]
        have hmap :
            (Finset.Icc 2 L).toList.map (fun r =>
              (circProd ((nonDivInts r R).toList.map fun (i : Int) =>
                ArithCirc.add (circSum ((List.finRange N).map fun m =>
                  .mul (.const (evalProxyInt r a m : ℚ)) (.var m)))
                  (.const (-(i : ℚ))))).toMvPoly) =
            (Finset.Icc 2 L).toList.map fun r => qModFactor n d r R a :=
          List.map_congr_left fun r _ => h1 a r
        change ((Finset.Icc 2 L).toList.map (fun r =>
          (circProd ((nonDivInts r R).toList.map fun (i : Int) =>
            ArithCirc.add (circSum ((List.finRange N).map fun m =>
              .mul (.const (evalProxyInt r a m : ℚ)) (.var m)))
              (.const (-(i : ℚ))))).toMvPoly)).prod = _
        rw [hmap]
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.prod_eq_multiset_prod]
      have hflat : ∀ (xs : List (Fin n → Int)),
          ((xs.flatMap fun a => (Finset.Icc 2 L).toList.map fun r =>
            circProd ((nonDivInts r R).toList.map fun (i : Int) =>
              ArithCirc.add (circSum ((List.finRange N).map fun m =>
                .mul (.const (evalProxyInt r a m : ℚ)) (.var m))) (.const (-(i : ℚ))))).map
            ArithCirc.toMvPoly).prod =
          (xs.map fun a => ∏ r ∈ Finset.Icc 2 L, qModFactor n d r R a).prod := by
        intro xs
        induction xs with
        | nil => simp
        | cons a xs ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
              List.prod_cons, h2 a, ih]
      change ((H.toList.flatMap fun a => (Finset.Icc 2 L).toList.map fun r =>
        circProd ((nonDivInts r R).toList.map fun (i : Int) =>
          ArithCirc.add (circSum ((List.finRange N).map fun m =>
            .mul (.const (evalProxyInt r a m : ℚ)) (.var m))) (.const (-(i : ℚ))))).map
        ArithCirc.toMvPoly).prod = _
      rw [hflat H.toList]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.prod_eq_multiset_prod]
    rw [hor_eq, hq_eq]
    rfl
  have hC_sz : (ckrstCRTEqCirc n d H L R).size ≤
      12 * (H.card + 1) * (L + 1) * (2 * R + 1) * N + 20 * N := by
    have hs1 : (circOneSub (circProd orTerms)).size ≤ 9 * N + 5 := by
      have hp1 := (circProd_spec orTerms).2.1 8 horTerms_sz
      rw [horTerms_len] at hp1
      rw [(circOneSub_spec _).2.1]
      omega
    have hs2 : (circProd qFactors).size ≤
        (H.card * L) * ((2 * R + 1) * (4 * N + 4) + 2) + 1 := by
      have hp2 := (circProd_spec qFactors).2.1 ((2 * R + 1) * (4 * N + 4) + 1) hqFactors_sz
      exact hp2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hqFactors_len) 1)
    have hC_def : (ckrstCRTEqCirc n d H L R).size =
        1 + (circOneSub (circProd orTerms)).size + (circProd qFactors).size := rfl
    have hfactor : (2 * R + 1) * (4 * N + 4) + 2 ≤ 12 * (2 * R + 1) * N := by nlinarith
    have hHL : H.card * L ≤ (H.card + 1) * (L + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have hprod_le :
        (H.card * L) * ((2 * R + 1) * (4 * N + 4) + 2) ≤
          12 * (H.card + 1) * (L + 1) * (2 * R + 1) * N := by
      calc (H.card * L) * ((2 * R + 1) * (4 * N + 4) + 2)
          ≤ ((H.card + 1) * (L + 1)) * (12 * (2 * R + 1) * N) := Nat.mul_le_mul hHL hfactor
        _ = 12 * (H.card + 1) * (L + 1) * (2 * R + 1) * N := by ring
    have hbase : 1 + (9 * N + 5) + 1 ≤ 20 * N := by omega
    omega
  have hC_deg : (ckrstCRTEqCirc n d H L R).degree ≤ 2 * N + H.card * L * (2 * R + 1) := by
    have hd1 : (circOneSub (circProd orTerms)).degree ≤ 2 * N := by
      rw [(circOneSub_spec _).2.2]
      have hp1 := (circProd_spec orTerms).2.2 2 horTerms_deg
      rw [horTerms_len] at hp1
      omega
    have hd2 : (circProd qFactors).degree ≤ H.card * L * (2 * R + 1) :=
      ((circProd_spec qFactors).2.2 (2 * R + 1) hqFactors_deg).trans
        (Nat.mul_le_mul_right _ hqFactors_len)
    have hC_def : (ckrstCRTEqCirc n d H L R).degree =
        (circOneSub (circProd orTerms)).degree + (circProd qFactors).degree := rfl
    omega
  obtain ⟨D, hwf, hsz, hdeg, hpoly⟩ := (ckrstCRTEqCirc n d H L R).hasAlgCircuitSize
  exact ⟨D, hwf, hsz.trans hC_sz, hdeg.trans hC_deg, hpoly.trans hC_poly⟩

/-! ## Section 3: Siegel's Lemma, `{0, 1}^N` Largeness, and Theorems 4.3, 1.6, 1.8 -/

/-- **Siegel's Lemma Witness Existence (`exists_unitCoeff_vanishing_of_siegel`):**
Invoking Mathlib's `Int.Matrix.exists_ne_zero_int_vec_norm_le`, for any nonempty box hitting set
`H ⊆ [-B, B]^n` (`1 ≤ B`) with `0 < |H| < N` and `(N * B^d)^|H| < 2^(N - |H|)`, there exists a
nonzero `{-1, 0, 1}`-coefficient polynomial `h` of degree `≤ d` vanishing identically on `H`. -/
theorem exists_unitCoeff_vanishing_of_siegel {n d B : Nat} (hB : 1 ≤ B)
    {H : Finset (Fin n → Int)} (hH_pos : 0 < H.card) (hH_lt : H.card < monomialDim n d)
    (hH_box : ∀ a ∈ H, ∀ k : Fin n, (a k).natAbs ≤ B)
    (hSiegel : (monomialDim n d * B ^ d) ^ H.card < 2 ^ (monomialDim n d - H.card)) :
    ∃ h : MvPolynomial (Fin n) ℚ,
      IsUnitCoeffPoly n d h ∧ h ≠ 0 ∧ ∀ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) h = 0 := by
  let _ := Matrix.seminormedAddCommGroup (m := { a // a ∈ H }) (n := MonomialBound n d) (α := ℤ)
  let A : Matrix { a // a ∈ H } (MonomialBound n d) ℤ :=
    fun a m => evalMonomialInt a.val m
  have hm_pos : 0 < Fintype.card { a // a ∈ H } := by simpa using hH_pos
  have hmn : Fintype.card { a // a ∈ H } < Fintype.card (MonomialBound n d) := by
    simpa using hH_lt
  obtain ⟨c, hcnz, hAc, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hmn hm_pos
  have hA_le : ‖A‖ ≤ ((B ^ d : Nat) : ℝ) := by
    rw [Matrix.norm_le_iff (by positivity)]
    intro a m
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    have hnat := natAbs_evalMonomialInt_le hB (hH_box a.val a.property) m
    have habs : |A a m| = ((A a m).natAbs : ℤ) := Int.abs_eq_natAbs _
    rw [habs]
    exact_mod_cast hnat
  have hBd_ge1 : (1 : ℝ) ≤ ((B ^ d : Nat) : ℝ) := by
    exact_mod_cast Nat.one_le_pow d B hB
  have hmax_le : max (1 : ℝ) ‖A‖ ≤ ((B ^ d : Nat) : ℝ) := max_le hBd_ge1 hA_le
  have hN_eq : Fintype.card (MonomialBound n d) = monomialDim n d := by simp
  have ht_eq : Fintype.card { a // a ∈ H } = H.card := by simp
  have hdiff_pos : (0 : ℝ) < (monomialDim n d : ℝ) - (H.card : ℝ) := by
    have : (H.card : ℝ) < (monomialDim n d : ℝ) := by exact_mod_cast hH_lt
    linarith
  have hexp_nonneg : 0 ≤ (H.card : ℝ) / ((monomialDim n d : ℝ) - (H.card : ℝ)) := by positivity
  have hbase_le : (Fintype.card (MonomialBound n d) : ℝ) * max 1 ‖A‖ ≤
      ((monomialDim n d * B ^ d : Nat) : ℝ) := by
    rw [hN_eq, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hmax_le (by positivity)
  have hrpow_lt : ((monomialDim n d * B ^ d : Nat) : ℝ) ^
      ((H.card : ℝ) / ((monomialDim n d : ℝ) - (H.card : ℝ))) < 2 := by
    have hpow_real : (((monomialDim n d * B ^ d : Nat) : ℝ)) ^ H.card <
        (2 : ℝ) ^ (monomialDim n d - H.card) := by exact_mod_cast hSiegel
    have hsub_cast : ((monomialDim n d - H.card : Nat) : ℝ) =
        (monomialDim n d : ℝ) - (H.card : ℝ) := Nat.cast_sub (le_of_lt hH_lt)
    have hpos_lhs : (0 : ℝ) < ((monomialDim n d * B ^ d : Nat) : ℝ) := by
      have : 0 < monomialDim n d * B ^ d :=
        Nat.mul_pos (monomialDim_pos n d) (Nat.pow_pos hB)
      exact_mod_cast this
    have hpow_inv :
        (((monomialDim n d * B ^ d : Nat) : ℝ) ^
          ((H.card : ℝ) / ((monomialDim n d : ℝ) - (H.card : ℝ)))) ^
          ((monomialDim n d : ℝ) - (H.card : ℝ)) <
        (2 : ℝ) ^ ((monomialDim n d : ℝ) - (H.card : ℝ)) := by
      rw [← Real.rpow_mul hpos_lhs.le, div_mul_cancel₀ _ hdiff_pos.ne',
        Real.rpow_natCast, ← hsub_cast, Real.rpow_natCast]
      exact hpow_real
    by_contra hge
    push Not at hge
    have hmono : (2 : ℝ) ^ ((monomialDim n d : ℝ) - (H.card : ℝ)) ≤
        (((monomialDim n d * B ^ d : Nat) : ℝ) ^
          ((H.card : ℝ) / ((monomialDim n d : ℝ) - (H.card : ℝ)))) ^
          ((monomialDim n d : ℝ) - (H.card : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hge hdiff_pos.le
    linarith
  have hnorm_lt2 : ‖c‖ < 2 := by
    have h1 : ‖c‖ ≤ (((monomialDim n d * B ^ d : Nat) : ℝ)) ^
        ((H.card : ℝ) / ((monomialDim n d : ℝ) - (H.card : ℝ))) := by
      rw [hN_eq, ht_eq] at hnorm
      rw [hN_eq] at hbase_le
      exact hnorm.trans (Real.rpow_le_rpow (by positivity) hbase_le hexp_nonneg)
    linarith
  have hc_unit : ∀ m : MonomialBound n d, (c m).natAbs ≤ 1 := by
    intro m
    have hcm : ‖c m‖ ≤ ‖c‖ := norm_le_pi_norm c m
    have hcm_lt : ‖c m‖ < 2 := lt_of_le_of_lt hcm hnorm_lt2
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at hcm_lt
    have hnat : ((c m).natAbs : ℝ) < (2 : Nat) := by simpa using hcm_lt
    have hlt2 : (c m).natAbs < 2 := Nat.cast_lt.mp hnat
    omega
  let h : MvPolynomial (Fin n) ℚ := polyOfCoeffVec n d (fun m => (c m : ℚ))
  have hh_unit : IsUnitCoeffPoly n d h := by
    refine ⟨totalDegree_polyOfCoeffVec_le n d _, fun m => ?_⟩
    rw [coeffVec_polyOfCoeffVec]
    have hle := hc_unit m
    rcases Int.natAbs_eq (c m) with hpos | hneg
    · have h01 : (c m).natAbs = 0 ∨ (c m).natAbs = 1 := by omega
      rcases h01 with h0 | h1
      · right; left; rw [hpos, h0]; norm_num
      · right; right; rw [hpos, h1]; norm_num
    · have h01 : (c m).natAbs = 0 ∨ (c m).natAbs = 1 := by omega
      rcases h01 with h0 | h1
      · right; left; rw [hneg, h0]; norm_num
      · left; rw [hneg, h1]; norm_num
  have hh_nz : h ≠ 0 := by
    intro h0
    apply hcnz
    funext m
    have hm := congrFun (congrArg (coeffVec n d) h0) m
    rw [coeffVec_polyOfCoeffVec, coeffVec_zero] at hm
    exact Int.cast_injective (α := ℚ) (hm.trans Int.cast_zero.symm)
  have hh_van : ∀ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) h = 0 := by
    intro a ha
    have hev := eval₂_polyOfCoeffVec (F := ℚ) (K := ℚ) (fun k => (a k : ℚ)) (fun m => (c m : ℚ))
    have hcast : MvPolynomial.eval₂ (algebraMap ℚ ℚ) (fun k => (a k : ℚ)) h =
        MvPolynomial.eval (fun k => (a k : ℚ)) h := rfl
    rw [← hcast, hev]
    have hrow : ∑ m : MonomialBound n d, evalMonomialInt a m * c m = 0 := by
      have := congrFun hAc ⟨a, ha⟩
      simpa [A, Matrix.mulVec, dotProduct] using this
    have hsum_cast :
        ∑ m : MonomialBound n d, algebraMap ℚ ℚ (c m : ℚ) * evalMonomialAt (fun k => (a k : ℚ)) m =
        ((∑ m : MonomialBound n d, evalMonomialInt a m * c m : Int) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      unfold evalMonomialAt evalMonomialInt
      push_cast
      ring
    rw [hsum_cast, hrow, Int.cast_zero]
  exact ⟨h, hh_unit, hh_nz, hh_van⟩

/-- **Quantitative `{0, 1}^N` Pigeonhole Fiber Largeness (`ckrstCRTEqPoly_pigeonhole_largeness`):**
With `M = N * B^d`, the number of `{-1, 0, 1}`-coefficient vectors on which
`ckrstCRTEqPoly n d H L R` is nonzero satisfies
`2 ^ N ≤ (2 * M + 1) ^ |H| * (hits + 1)` whenever `N * L ≤ R`. -/
theorem ckrstCRTEqPoly_pigeonhole_largeness {n d B L R : Nat} (hB : 1 ≤ B)
    {H : Finset (Fin n → Int)} (hH_box : ∀ a ∈ H, ∀ k : Fin n, (a k).natAbs ≤ B)
    (hR : monomialDim n d * L ≤ R) :
    let M := monomialDim n d * B ^ d
    let box3 : Finset (MonomialBound n d → Int) :=
      Fintype.piFinset fun _ => ({-1, 0, 1} : Finset Int)
    2 ^ monomialDim n d ≤
      (2 * M + 1) ^ H.card *
        ((box3.filter fun c =>
          MvPolynomial.eval (fun m => (c m : ℚ)) (ckrstCRTEqPoly n d H L R) ≠ 0).card + 1) := by
  intro M box3
  let rangeBox : Finset ({ a // a ∈ H } → Int) :=
    Fintype.piFinset fun _ => Finset.Icc (-(M : Int)) (M : Int)
  let boolVecs : Finset (MonomialBound n d → Bool) := Finset.univ
  let gamma : (MonomialBound n d → Bool) → ({ a // a ∈ H } → Int) :=
    fun v a => ∑ m : MonomialBound n d, (if v m then (1 : Int) else 0) * evalMonomialInt a.val m
  have hmaps : ∀ v ∈ boolVecs, gamma v ∈ rangeBox := by
    intro v _
    rw [Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_Icc]
    have habs := natAbs_sum_unitCoeff_evalMonomial_le hB (hH_box a.val a.property)
      (c := fun m => if v m then (1 : Int) else 0) (fun m => by cases v m <;> decide)
    have hle : (gamma v a).natAbs ≤ M := habs
    constructor <;> omega
  have hrange_card : rangeBox.card = (2 * M + 1) ^ H.card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    congr 1
    rw [Int.card_Icc]
    omega
  have hbool_card : boolVecs.card = 2 ^ monomialDim n d := by
    simp [boolVecs]
  have hsum_fibers :
      boolVecs.card = ∑ y ∈ rangeBox, (boolVecs.filter fun v => gamma v = y).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    simpa only [Finset.filter_congr_decidable] using hpart
  have hsum_le :
      ∑ y ∈ rangeBox, (boolVecs.filter fun v => gamma v = y).card ≤
        rangeBox.card *
          ((box3.filter fun c =>
            MvPolynomial.eval (fun m => (c m : ℚ)) (ckrstCRTEqPoly n d H L R) ≠ 0).card + 1) := by
    have hfiber_le : ∀ y ∈ rangeBox,
        (boolVecs.filter fun v => gamma v = y).card ≤
          (box3.filter fun c =>
            MvPolynomial.eval (fun m => (c m : ℚ)) (ckrstCRTEqPoly n d H L R) ≠ 0).card + 1 := by
      intro y _
      let fy := boolVecs.filter fun v => gamma v = y
      by_cases hemp : fy.Nonempty
      · obtain ⟨v₀, hv₀⟩ := hemp
        have hv₀_eq : gamma v₀ = y := (Finset.mem_filter.mp hv₀).2
        let diffMap : (MonomialBound n d → Bool) → (MonomialBound n d → Int) :=
          fun v m => (if v m then (1 : Int) else 0) - (if v₀ m then (1 : Int) else 0)
        have hinj : Set.InjOn diffMap (fy.erase v₀ : Set (MonomialBound n d → Bool)) := by
          intro v₁ _ v₂ _ heq
          funext m
          have hm := congrFun heq m
          dsimp only [diffMap] at hm
          cases hv1 : v₁ m <;> cases hv2 : v₂ m <;> cases hv0 : v₀ m <;>
            simp [hv1, hv2, hv0] at hm ⊢
        have hsub : (fy.erase v₀).image diffMap ⊆
            box3.filter (fun c =>
              MvPolynomial.eval (fun m => (c m : ℚ)) (ckrstCRTEqPoly n d H L R) ≠ 0) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨v, hv_er, rfl⟩
          have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv_er).1
          have hv_eq : gamma v = y := (Finset.mem_filter.mp (Finset.mem_erase.mp hv_er).2).2
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro m
            dsimp only [diffMap]
            cases v m <;> cases v₀ m <;> decide
          · let g : MvPolynomial (Fin n) ℚ := polyOfCoeffVec n d (fun m => (diffMap v m : ℚ))
            have hg_unit : IsUnitCoeffPoly n d g := by
              refine ⟨totalDegree_polyOfCoeffVec_le n d _, fun m => ?_⟩
              rw [coeffVec_polyOfCoeffVec]
              dsimp only [diffMap]
              cases v m <;> cases v₀ m <;> norm_num
            have hg_nz : g ≠ 0 := by
              intro h0
              apply hv_ne
              funext m
              have hm := congrFun (congrArg (coeffVec n d) h0) m
              rw [coeffVec_polyOfCoeffVec, coeffVec_zero] at hm
              have hdm : diffMap v m = 0 := Int.cast_injective (α := ℚ) (hm.trans Int.cast_zero.symm)
              dsimp only [diffMap] at hdm
              cases hv1 : v m <;> cases hv0 : v₀ m <;> simp [hv1, hv0] at hdm ⊢
            have hg_van : ∀ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) g = 0 := by
              intro a ha
              have hev := eval₂_polyOfCoeffVec (F := ℚ) (K := ℚ)
                (fun k => (a k : ℚ)) (fun m => (diffMap v m : ℚ))
              have hcast : MvPolynomial.eval₂ (algebraMap ℚ ℚ) (fun k => (a k : ℚ)) g =
                  MvPolynomial.eval (fun k => (a k : ℚ)) g := rfl
              rw [← hcast, hev]
              have hdiff0 :
                  ∑ m : MonomialBound n d, diffMap v m * evalMonomialInt a m = 0 := by
                have hg1 := congrFun (hv_eq.trans hv₀_eq.symm) ⟨a, ha⟩
                dsimp only [gamma] at hg1
                have hsub_eq :
                    ∑ m : MonomialBound n d, diffMap v m * evalMonomialInt a m =
                      (∑ m : MonomialBound n d,
                        (if v m then (1 : Int) else 0) * evalMonomialInt a m) -
                      (∑ m : MonomialBound n d,
                        (if v₀ m then (1 : Int) else 0) * evalMonomialInt a m) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  dsimp only [diffMap]; ring
                rw [hsub_eq, hg1, sub_self]
              have hsum_cast :
                  ∑ m : MonomialBound n d,
                    algebraMap ℚ ℚ (diffMap v m : ℚ) * evalMonomialAt (fun k => (a k : ℚ)) m =
                  ((∑ m : MonomialBound n d, diffMap v m * evalMonomialInt a m : Int) : ℚ) := by
                push_cast
                refine Finset.sum_congr rfl fun m _ => ?_
                simp only [Algebra.algebraMap_self, RingHom.id_apply]
                unfold evalMonomialAt evalMonomialInt
                push_cast
                rfl
              rw [hsum_cast, hdiff0, Int.cast_zero]
            have hne := eval_ckrstCRTEqPoly_ne_zero_of_vanish hR hg_unit hg_nz hg_van
            simpa [g, coeffVec_polyOfCoeffVec] using hne
        have her_card : fy.card = (fy.erase v₀).card + 1 :=
          (Finset.card_erase_add_one hv₀).symm
        rw [her_card, ← Finset.card_image_of_injOn hinj]
        exact Nat.add_le_add_right (Finset.card_le_card hsub) 1
      · change fy.card ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
        exact Nat.zero_le _
    calc ∑ y ∈ rangeBox, (boolVecs.filter fun v => gamma v = y).card
        ≤ ∑ _y ∈ rangeBox,
            ((box3.filter fun c =>
              MvPolynomial.eval (fun m => (c m : ℚ)) (ckrstCRTEqPoly n d H L R) ≠ 0).card + 1) :=
          Finset.sum_le_sum hfiber_le
      _ = rangeBox.card *
            ((box3.filter fun c =>
              MvPolynomial.eval (fun m => (c m : ℚ)) (ckrstCRTEqPoly n d H L R) ≠ 0).card + 1) := by
          simp
  rw [← hbool_card, ← hrange_card, hsum_fibers]
  exact hsum_le

/-- **Theorem 4.3 (`CKRST '20`, Box Hitting Sets Yield `VP_ℚ`-Natural Equations for Bounded
Coefficients):**
Given any hitting set `H ⊆ [-B, B]^n` (`1 ≤ B`, `0 < |H| < N`) for `C ⊆ ℚ[x₁,…,xₙ]` satisfying
Siegel's condition `(N * B^d)^|H| < 2^(N - |H|)`, setting `L = 2 * (Nat.log 2 (N * B^d) + 1)`
and `R = N * L` produces an explicit polynomial `P := ckrstCRTEqPoly n d H L R` that is a
witness-nontrivial equation (`IsNontrivialEquation`) for `UnitCoeffSubclass n d C` with a
`{-1, 0, 1}`-coefficient witness `h`, computable by a polynomial-size `ArithDAG ℚ N`, yielding a
certified `AlgNaturalProof`. -/
theorem ckrst20_thm4_3_bounded_coeff_equation {n d B : Nat} (hB : 1 ≤ B)
    {C : PolyClass ℚ n} {H : Finset (Fin n → Int)}
    (hH_pos : 0 < H.card) (hH_lt : H.card < monomialDim n d)
    (hH_box : ∀ a ∈ H, ∀ k : Fin n, (a k).natAbs ≤ B)
    (hHit : ∀ f ∈ C, f ≠ 0 → ∃ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) f ≠ 0)
    (hSiegel : (monomialDim n d * B ^ d) ^ H.card < 2 ^ (monomialDim n d - H.card)) :
    let L := 2 * (Nat.log 2 (monomialDim n d * B ^ d) + 1)
    let R := monomialDim n d * L
    let P := ckrstCRTEqPoly n d H L R
    let S_bd := 12 * (H.card + 1) * (L + 1) * (2 * R + 1) * monomialDim n d + 20 * monomialDim n d
    let D_bd := 2 * monomialDim n d + H.card * L * (2 * R + 1)
    IsNontrivialEquation ℚ n d (UnitCoeffSubclass n d C) P ∧
    HasAlgCircuitSize ℚ (monomialDim n d) P S_bd D_bd ∧
    Nonempty (AlgNaturalProof ℚ n d (UnitCoeffSubclass n d C)
      (AlgCircuitClass ℚ (monomialDim n d) S_bd D_bd)) ∧
    (∃ h : MvPolynomial (Fin n) ℚ, IsUnitCoeffPoly n d h ∧
      MvPolynomial.eval (coeffVec n d h) P ≠ 0) := by
  intro L R P S_bd D_bd
  have hEq : IsEquationFor ℚ n d (UnitCoeffSubclass n d C) P := by
    intro f hf _
    have hzh : f = 0 ∨ ∃ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) f ≠ 0 := by
      by_cases hf0 : f = 0
      · exact Or.inl hf0
      · exact Or.inr (hHit f hf.1 hf0)
    exact eval_ckrstCRTEqPoly_eq_zero_of_hit hB hH_box (le_refl L) (le_refl R) hf.2 hzh
  obtain ⟨h, hh_unit, hh_nz, hh_van⟩ :=
    exists_unitCoeff_vanishing_of_siegel hB hH_pos hH_lt hH_box hSiegel
  have hh_eval_nz : MvPolynomial.eval (coeffVec n d h) P ≠ 0 :=
    eval_ckrstCRTEqPoly_ne_zero_of_vanish (le_refl R) hh_unit hh_nz hh_van
  have hNontriv : IsNontrivialEquation ℚ n d (UnitCoeffSubclass n d C) P :=
    ⟨hEq, h, hh_unit.1, hh_eval_nz⟩
  have hCirc : HasAlgCircuitSize ℚ (monomialDim n d) P S_bd D_bd :=
    ckrstCRTEqPoly_hasAlgCircuitSize n d H L R
  exact ⟨hNontriv, hCirc, ⟨hNontriv.toAlgNaturalProof hCirc⟩, ⟨h, hh_unit, hh_eval_nz⟩⟩

/-- Explicit Heintz–Schnorr integer-box hitting-set witness (`HeintzSchnorrBoxHittingSet`,
Heintz–Schnorr *STOC 1980* `doi:10.1145/800141.804674`; foundational existence mechanized in
`google-deepmind/formal-papers` `HeintzSchnorr.lean`). -/
structure HeintzSchnorrBoxHittingSet (n B t : Nat) (C : PolyClass ℚ n) where
  -- Explicit finite set of integer grid points in `[-B, B]^n`.
  points : Finset (Fin n → Int)
  -- Nonempty hitting set (`0 < |H|`).
  card_pos : 0 < points.card
  -- Size upper bound `|H| ≤ t`.
  card_le : points.card ≤ t
  -- Coordinate box bound `|a_k| ≤ B`.
  in_box : ∀ a ∈ points, ∀ k : Fin n, (a k).natAbs ≤ B
  -- Hitting guarantee on every nonzero polynomial in `C`.
  hits : ∀ f ∈ C, f ≠ 0 → ∃ a ∈ points, MvPolynomial.eval (fun k => (a k : ℚ)) f ≠ 0

/-- Inline Schwartz–Zippel box hitting-set existence over `ℚ` for any finite set `C` of
nonzero degree-`≤ d` polynomials with `C.card * d^t < B^t`. -/
theorem exists_box_hittingSet_of_finset {n d B t : Nat} (hB : 1 ≤ B) (ht : 1 ≤ t)
    (C : Finset (MvPolynomial (Fin n) ℚ))
    (hC_nz : ∀ f ∈ C, f ≠ 0) (hC_deg : ∀ f ∈ C, f.totalDegree ≤ d)
    (hcard : C.card * d ^ t < B ^ t) :
    Nonempty (HeintzSchnorrBoxHittingSet n B t (C : Set (MvPolynomial (Fin n) ℚ))) := by
  let S : Finset ℚ := (Finset.Icc (1 : Int) (B : Int)).image (fun z : Int => (z : ℚ))
  have hS_card : S.card = B := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  let boxPts : Finset (Fin n → ℚ) := Fintype.piFinset fun _ : Fin n => S
  have hbox_card : boxPts.card = B ^ n := by
    simp [boxPts, hS_card]
  let tuples : Finset (Fin t → Fin n → ℚ) := Fintype.piFinset fun _ : Fin t => boxPts
  have htuples_card : tuples.card = (B ^ n) ^ t := by
    simp [tuples, hbox_card]
  let badTuple (f : MvPolynomial (Fin n) ℚ) : Finset (Fin t → Fin n → ℚ) :=
    tuples.filter fun T => ∀ j : Fin t, MvPolynomial.eval (T j) f = 0
  have hbad_card : ∀ f ∈ C, (badTuple f).card * B ^ t ≤ d ^ t * (B ^ n) ^ t := by
    intro f hf
    let Z : Finset (Fin n → ℚ) := boxPts.filter fun a => MvPolynomial.eval a f = 0
    have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := ℚ) (hC_nz f hf) S
    have hZ_mul : Z.card * B ≤ d * B ^ n := by
      have hB_pos : (0 : ℚ≥0) < (B : ℚ≥0) := by exact_mod_cast hB
      have hBn_pos : (0 : ℚ≥0) < ((B ^ n : Nat) : ℚ≥0) := by exact_mod_cast Nat.pow_pos hB
      have hsz' : (Z.card : ℚ≥0) / ((B ^ n : Nat) : ℚ≥0) ≤ (f.totalDegree : ℚ≥0) / (B : ℚ≥0) := by
        simpa only [Z, boxPts, hS_card, Nat.cast_pow] using hsz
      have hmul : (Z.card : ℚ≥0) * (B : ℚ≥0) ≤ (f.totalDegree : ℚ≥0) * ((B ^ n : Nat) : ℚ≥0) :=
        (div_le_div_iff₀ hBn_pos hB_pos).mp hsz'
      have hnat : Z.card * B ≤ f.totalDegree * B ^ n := by exact_mod_cast hmul
      exact hnat.trans (Nat.mul_le_mul_right _ (hC_deg f hf))
    have hbad_eq : badTuple f = Fintype.piFinset fun _ : Fin t => Z := by
      ext T
      simp only [badTuple, tuples, Z, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hT, h0⟩ j; exact ⟨hT j, h0 j⟩
      · intro h; exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    rw [hbad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc Z.card ^ t * B ^ t = (Z.card * B) ^ t := (Nat.mul_pow _ _ _).symm
      _ ≤ (d * B ^ n) ^ t := Nat.pow_le_pow_left hZ_mul t
      _ = d ^ t * (B ^ n) ^ t := Nat.mul_pow _ _ _
  let badUnion := C.biUnion badTuple
  have hlt : badUnion.card < tuples.card := by
    have hunion_mul : badUnion.card * B ^ t ≤ C.card * d ^ t * (B ^ n) ^ t := by
      calc badUnion.card * B ^ t
          ≤ (∑ f ∈ C, (badTuple f).card) * B ^ t := Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ f ∈ C, (badTuple f).card * B ^ t := Finset.sum_mul ..
        _ ≤ ∑ _f ∈ C, d ^ t * (B ^ n) ^ t := Finset.sum_le_sum fun f hf => hbad_card f hf
        _ = C.card * d ^ t * (B ^ n) ^ t := by simp [mul_assoc]
    have hpow_pos : 0 < (B ^ n) ^ t := Nat.pow_pos (Nat.pow_pos hB)
    have hlt_mul : badUnion.card * B ^ t < tuples.card * B ^ t := by
      rw [htuples_card]
      calc badUnion.card * B ^ t
          ≤ C.card * d ^ t * (B ^ n) ^ t := hunion_mul
        _ < B ^ t * (B ^ n) ^ t := Nat.mul_lt_mul_of_pos_right hcard hpow_pos
        _ = (B ^ n) ^ t * B ^ t := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hne : (tuples \ badUnion).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact Nat.not_lt_of_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)) hlt
  obtain ⟨T, hT⟩ := hne
  have hT_tup := (Finset.mem_sdiff.mp hT).1
  have hT_not := (Finset.mem_sdiff.mp hT).2
  have hex_int : ∀ j : Fin t, ∃ a : Fin n → Int,
      (∀ k : Fin n, (a k).natAbs ≤ B) ∧ (fun k => (a k : ℚ)) = T j := by
    intro j
    have hTj : T j ∈ boxPts := (Fintype.mem_piFinset.mp hT_tup) j
    have hcoord : ∀ k : Fin n, ∃ z : Int, z ∈ Finset.Icc (1 : Int) (B : Int) ∧ (z : ℚ) = T j k :=
      fun k => Finset.mem_image.mp ((Fintype.mem_piFinset.mp hTj) k)
    choose a ha_mem ha_eq using hcoord
    refine ⟨a, fun k => ?_, funext ha_eq⟩
    have hbd := Finset.mem_Icc.mp (ha_mem k)
    omega
  choose aFn haFn_box haFn_eq using hex_int
  let H : Finset (Fin n → Int) := Finset.univ.image aFn
  refine ⟨{
    points := H
    card_pos := Finset.card_pos.mpr
      ⟨aFn ⟨0, ht⟩, Finset.mem_image_of_mem aFn (Finset.mem_univ _)⟩
    card_le := Finset.card_image_le.trans (by simp)
    in_box := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      exact haFn_box j
    hits := fun f hf _ => by
      have hnot_bad : T ∉ badTuple f := fun hm =>
        hT_not (Finset.mem_biUnion.mpr ⟨f, hf, hm⟩)
      simp only [badTuple, Finset.mem_filter, hT_tup, true_and, not_forall] at hnot_bad
      obtain ⟨j, hj⟩ := hnot_bad
      refine ⟨aFn j, Finset.mem_image_of_mem aFn (Finset.mem_univ j), ?_⟩
      rwa [haFn_eq j]
  }⟩

/-- **Theorem 1.6 (`CKRST '20`, Existence of `VP_ℚ`-Natural Equations for Bounded-Coefficient
`VP_ℚ`):**
Given a Heintz–Schnorr box hitting set `HS` for `AlgCircuitClass ℚ n s d` with `|H| ≤ t < N` and
`(N * B^d)^t < 2^(N - t)`, produces an explicit `VP_ℚ`-computable witness-nontrivial equation for
`UnitCoeffSubclass n d (AlgCircuitClass ℚ n s d)` together with a `{-1, 0, 1}` witness `h`. -/
theorem ckrst20_thm1_6_vp_rat_bounded_coeff_equations {n s d B t : Nat} (hB : 1 ≤ B)
    (HS : HeintzSchnorrBoxHittingSet n B t (AlgCircuitClass ℚ n s d))
    (ht_lt : t < monomialDim n d)
    (hSiegel : (monomialDim n d * B ^ d) ^ t < 2 ^ (monomialDim n d - t)) :
    let L := 2 * (Nat.log 2 (monomialDim n d * B ^ d) + 1)
    let R := monomialDim n d * L
    ∃ P : MvPolynomial (MonomialBound n d) ℚ,
      IsNontrivialEquation ℚ n d (UnitCoeffSubclass n d (AlgCircuitClass ℚ n s d)) P ∧
      HasAlgCircuitSize ℚ (monomialDim n d) P
        (12 * (t + 1) * (L + 1) * (2 * R + 1) * monomialDim n d + 20 * monomialDim n d)
        (2 * monomialDim n d + t * L * (2 * R + 1)) := by
  intro L R
  have hH_lt : HS.points.card < monomialDim n d := lt_of_le_of_lt HS.card_le ht_lt
  have hbase_pos : 1 ≤ monomialDim n d * B ^ d :=
    Nat.mul_pos (monomialDim_pos n d) (Nat.pow_pos hB)
  have hSiegelH : (monomialDim n d * B ^ d) ^ HS.points.card <
      2 ^ (monomialDim n d - HS.points.card) := by
    calc (monomialDim n d * B ^ d) ^ HS.points.card
        ≤ (monomialDim n d * B ^ d) ^ t := Nat.pow_le_pow_right hbase_pos HS.card_le
      _ < 2 ^ (monomialDim n d - t) := hSiegel
      _ ≤ 2 ^ (monomialDim n d - HS.points.card) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left HS.card_le _)
  have h43 := ckrst20_thm4_3_bounded_coeff_equation hB HS.card_pos hH_lt HS.in_box HS.hits hSiegelH
  refine ⟨ckrstCRTEqPoly n d HS.points L R, h43.1, ?_⟩
  obtain ⟨C, hwf, hsz, hdeg, hpoly⟩ := h43.2.1
  refine ⟨C, hwf, hsz.trans ?_, hdeg.trans ?_, hpoly⟩
  · refine Nat.add_le_add_right ?_ _
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
    exact Nat.mul_le_mul_left 12 (Nat.add_le_add_right HS.card_le 1)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L HS.card_le)) _

/-- **Theorem 1.8 (`CKRST '20`, Existence of `VP_ℚ`-Natural Equations for Bounded-Coefficient
`VNP_ℚ`):**
Given a Heintz–Schnorr box hitting set `HS` for `ExpSumClass ℚ n s d` with `|H| ≤ t < N` and
`(N * B^d)^t < 2^(N - t)`, produces an explicit `VP_ℚ`-computable witness-nontrivial equation for
`UnitCoeffSubclass n d (ExpSumClass ℚ n s d)`. -/
theorem ckrst20_thm1_8_vnp_rat_bounded_coeff_equations {n s d B t : Nat} (hB : 1 ≤ B)
    (HS : HeintzSchnorrBoxHittingSet n B t (ExpSumClass ℚ n s d))
    (ht_lt : t < monomialDim n d)
    (hSiegel : (monomialDim n d * B ^ d) ^ t < 2 ^ (monomialDim n d - t)) :
    let L := 2 * (Nat.log 2 (monomialDim n d * B ^ d) + 1)
    let R := monomialDim n d * L
    ∃ P : MvPolynomial (MonomialBound n d) ℚ,
      IsNontrivialEquation ℚ n d (UnitCoeffSubclass n d (ExpSumClass ℚ n s d)) P ∧
      HasAlgCircuitSize ℚ (monomialDim n d) P
        (12 * (t + 1) * (L + 1) * (2 * R + 1) * monomialDim n d + 20 * monomialDim n d)
        (2 * monomialDim n d + t * L * (2 * R + 1)) := by
  intro L R
  have hH_lt : HS.points.card < monomialDim n d := lt_of_le_of_lt HS.card_le ht_lt
  have hbase_pos : 1 ≤ monomialDim n d * B ^ d :=
    Nat.mul_pos (monomialDim_pos n d) (Nat.pow_pos hB)
  have hSiegelH : (monomialDim n d * B ^ d) ^ HS.points.card <
      2 ^ (monomialDim n d - HS.points.card) := by
    calc (monomialDim n d * B ^ d) ^ HS.points.card
        ≤ (monomialDim n d * B ^ d) ^ t := Nat.pow_le_pow_right hbase_pos HS.card_le
      _ < 2 ^ (monomialDim n d - t) := hSiegel
      _ ≤ 2 ^ (monomialDim n d - HS.points.card) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left HS.card_le _)
  have h43 := ckrst20_thm4_3_bounded_coeff_equation hB HS.card_pos hH_lt HS.in_box HS.hits hSiegelH
  refine ⟨ckrstCRTEqPoly n d HS.points L R, h43.1, ?_⟩
  obtain ⟨C, hwf, hsz, hdeg, hpoly⟩ := h43.2.1
  refine ⟨C, hwf, hsz.trans ?_, hdeg.trans ?_, hpoly⟩
  · refine Nat.add_le_add_right ?_ _
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
    exact Nat.mul_le_mul_left 12 (Nat.add_le_add_right HS.card_le 1)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L HS.card_le)) _

/-- **Concrete `ℚ` Degree-2 Witness (`ckrst20_rat_deg2_witness`):**
For `n = 2`, `d = 2`, `B = 2`, and `H = {(1, 1), (1, 2), (2, 1)}`, the explicit CRT equation
`ckrstCRTEqPoly 2 2 H L R` vanishes on every `{-1, 0, 1}`-coefficient degree-`≤ 1` polynomial and
is nonzero on the explicit `{-1, 0, 1}`-coefficient polynomial `(x₀ - 1)(x₁ - 1)`. -/
theorem ckrst20_rat_deg2_witness :
    let H : Finset (Fin 2 → Int) :=
      { ![1, 1], ![1, 2], ![2, 1] }
    let L := 2 * (Nat.log 2 (monomialDim 2 2 * 2 ^ 2) + 1)
    let R := monomialDim 2 2 * L
    let P := ckrstCRTEqPoly 2 2 H L R
    let hWitness : MvPolynomial (Fin 2) ℚ :=
      (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1)
    IsNontrivialEquation ℚ 2 2 (UnitCoeffSubclass 2 2 { f | f.totalDegree ≤ 1 }) P ∧
    MvPolynomial.eval (coeffVec 2 2 hWitness) P ≠ 0 := by
  let H : Finset (Fin 2 → Int) := { ![1, 1], ![1, 2], ![2, 1] }
  let L := 2 * (Nat.log 2 (monomialDim 2 2 * 2 ^ 2) + 1)
  let R := monomialDim 2 2 * L
  let P := ckrstCRTEqPoly 2 2 H L R
  let hWitness : MvPolynomial (Fin 2) ℚ := (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1)
  have hH_box : ∀ a ∈ H, ∀ k : Fin 2, (a k).natAbs ≤ 2 := by
    intro a ha k
    have ha' : a = ![1, 1] ∨ a = ![1, 2] ∨ a = ![2, 1] := by simpa [H] using ha
    rcases ha' with rfl | rfl | rfl <;> fin_cases k <;> decide
  have hW_expand : hWitness =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) +
      MvPolynomial.monomial (Finsupp.single 0 1) (-1 : ℚ) +
      MvPolynomial.monomial (Finsupp.single 1 1) (-1 : ℚ) +
      MvPolynomial.monomial 0 (1 : ℚ) := by
    unfold hWitness
    simp only [MvPolynomial.monomial_zero', MvPolynomial.X]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, MvPolynomial.monomial_mul_monomial]
    simp only [mul_one, MvPolynomial.C_1, map_neg]
    ring
  have hW_deg : hWitness.totalDegree ≤ 2 := by
    rw [hW_expand]
    have hd1 : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
        (1 : ℚ)).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      simp
    have hd2 : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (-1 : ℚ)).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      simp
    have hd3 : (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (-1 : ℚ)).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      simp
    have hd4 : (MvPolynomial.monomial (0 : Fin 2 →₀ Nat) (1 : ℚ)).totalDegree ≤ 2 := by
      simp
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le hd1 hd2)) hd3)) hd4)
  have hW_unit : IsUnitCoeffPoly 2 2 hWitness := by
    refine ⟨hW_deg, fun m => ?_⟩
    have hcoeff_add : ∀ (p q : MvPolynomial (Fin 2) ℚ) (s : Fin 2 →₀ Nat),
        (p + q).coeff s = p.coeff s + q.coeff s := fun p q s =>
      (MvPolynomial.lcoeff ℚ s).map_add p q
    rw [coeffVec, hW_expand, hcoeff_add, hcoeff_add, hcoeff_add]
    simp only [MvPolynomial.coeff_monomial]
    have h01 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f => f 1) h; simp at this
    have h02 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f => f 0) h; simp at this
    have h03 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ 0 := by
      intro h; have := congrArg (fun f => f 0) h; simp at this
    have h12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f => f 0) h; simp at this
    have h13 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := by
      intro h; have := congrArg (fun f => f 0) h; simp at this
    have h23 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := by
      intro h; have := congrArg (fun f => f 1) h; simp at this
    set e := expToFinsupp (monomialExp m)
    by_cases c1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = e
    · rw [← c1]; simp [h01.symm, h02.symm, h03.symm]
    · by_cases c2 : Finsupp.single (0 : Fin 2) 1 = e
      · rw [← c2]; simp [h01, h12.symm, h13.symm]
      · by_cases c3 : Finsupp.single (1 : Fin 2) 1 = e
        · rw [← c3]; simp [h02, h12, h23.symm]
        · by_cases c4 : (0 : Fin 2 →₀ Nat) = e
          · rw [← c4]; simp [h03, h13, h23]
          · simp [c1, c2, c3, c4]
  have hW_nz : hWitness ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) h0
    simp [hWitness] at hev
  have hW_van : ∀ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) hWitness = 0 := by
    intro a ha
    have ha' : a = ![1, 1] ∨ a = ![1, 2] ∨ a = ![2, 1] := by simpa [H] using ha
    rcases ha' with rfl | rfl | rfl <;> simp [hWitness]
  have hW_eval_nz : MvPolynomial.eval (coeffVec 2 2 hWitness) P ≠ 0 :=
    eval_ckrstCRTEqPoly_ne_zero_of_vanish (le_refl R) hW_unit hW_nz hW_van
  have hHit : ∀ f ∈ ({ g : MvPolynomial (Fin 2) ℚ | g.totalDegree ≤ 1 }), f ≠ 0 →
      ∃ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) f ≠ 0 := by
    intro f hf hfnz
    by_contra hnone
    push Not at hnone
    have h11 := hnone ![1, 1] (by simp [H])
    have h12 := hnone ![1, 2] (by simp [H])
    have h21 := hnone ![2, 1] (by simp [H])
    have h_lin : ∀ s ∈ f.support, s 0 + s 1 ≤ 1 := by
      intro s hs
      have hle : (s.sum fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
      have hsum : (s.sum fun _ e => e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hfd : f.totalDegree ≤ 1 := hf
      omega
    have hf_eq : f = MvPolynomial.C (f.coeff 0) +
        MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 := by
      ext s
      by_cases hsum : s 0 + s 1 ≤ 1
      · have hcases : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hs : s = 0 := Finsupp.ext fun i => by fin_cases i <;> assumption
          subst hs
          have hn0 : (0 : Fin 2 →₀ Nat) ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun g => g 0) h; simp at this
          have hn1 : (0 : Fin 2 →₀ Nat) ≠ Finsupp.single 1 1 := by
            intro h; have := congrArg (fun g => g 1) h; simp at this
          simp [MvPolynomial.coeff_X, hn0.symm, hn1.symm]
        · have hs : s = Finsupp.single 0 1 := Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1]
          subst hs
          have hn0 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
            intro h; have := congrArg (fun g => g 0) h; simp at this
          have hn1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
            intro h; have := congrArg (fun g => g 0) h; simp at this
          simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, hn0.symm, hn1.symm]
        · have hs : s = Finsupp.single 1 1 := Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1]
          subst hs
          have hn0 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
            intro h; have := congrArg (fun g => g 1) h; simp at this
          have hn1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun g => g 1) h; simp at this
          simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, hn0.symm, hn1.symm]
      · have hnot : s ∉ f.support := fun hm => hsum (h_lin s hm)
        have hcf0 : f.coeff s = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hnot
        have hn0 : s ≠ 0 := fun h => hsum (by simp [h])
        have hn1 : s ≠ Finsupp.single 0 1 := fun h => hsum (by simp [h])
        have hn2 : s ≠ Finsupp.single 1 1 := fun h => hsum (by simp [h])
        simp [hcf0, MvPolynomial.coeff_C, MvPolynomial.coeff_X, hn0.symm, hn1.symm, hn2.symm]
    rw [hf_eq] at h11 h12 h21
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_ofNat] at h11 h12 h21
    have hc0 : f.coeff 0 = 0 := by linarith
    have hc1 : f.coeff (Finsupp.single 0 1) = 0 := by linarith
    have hc2 : f.coeff (Finsupp.single 1 1) = 0 := by linarith
    apply hfnz
    rw [hf_eq, hc0, hc1, hc2]
    simp
  have hEq : IsEquationFor ℚ 2 2 (UnitCoeffSubclass 2 2 { f | f.totalDegree ≤ 1 }) P := by
    intro f hf _
    have hzh : f = 0 ∨ ∃ a ∈ H, MvPolynomial.eval (fun k => (a k : ℚ)) f ≠ 0 := by
      by_cases hf0 : f = 0
      · exact Or.inl hf0
      · exact Or.inr (hHit f hf.1 hf0)
    exact eval_ckrstCRTEqPoly_eq_zero_of_hit (by decide : 1 ≤ 2) hH_box
      (le_refl L) (le_refl R) hf.2 hzh
  exact ⟨⟨hEq, hWitness, hW_deg, hW_eval_nz⟩, hW_eval_nz⟩

end PNP.CKRST20BoundedCoeffCRTEquationCore
