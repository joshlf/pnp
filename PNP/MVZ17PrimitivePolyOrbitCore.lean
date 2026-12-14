/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Ideal.Quotient.Operations
import PNP.MVZ17SVXNFACore

/-!
# Primitive Polynomials, CRT Decomposition, and Witness Orbits (Marais–van Zijl 2017)

Constructs primitive polynomials over `GF(2)` in every degree `d ≥ 1` directly from
`Mathlib.FieldTheory.Finite.GaloisField` (with zero black boxes), proves the Chinese Remainder
Theorem decomposition `GF(2)[X] / ((X + 1) φ(X)) ≅ GF(2) × GF(2^{n-1})`, and establishes
Lemma 3, Theorem 2, Lemma 4, Example 2, and the `n = 2` and Figure 11 errata of:

- Laurette Marais and Lynette van Zijl, *"Descriptional Complexity of Non-Unary Self-Verifying
  Symmetric Difference Automata"*, *EPTCS* 252:157–169, 2017 (`doi:10.4204/EPTCS.252.16`,
  `https://arxiv.org/abs/1708.06466`; journal version *IJFCS* 33(06n07):667–685, 2022,
  `doi:10.1142/S0129054122410076`).

## Main Contents

1. **Inline `GF(2)` Primitive Polynomial Existence (`exists_primitivePoly`):** For every `d ≥ 1`,
   a generator `u` of `(GaloisField 2 d)ˣ` has minimal polynomial `φ = minpoly (ZMod 2) u.val`,
   which is monic, irreducible of degree `d`, divides `X^(2^d - 1) + 1`, and divides no
   `X^k + 1` for `0 < k < 2^d - 1`.
2. **Lemma 3 (`mvz17_lemma3_dphi_fixed_point`):** For `c_a = (X + 1) φ`, the state `d_φ` is a
   fixed point (1-cycle) of `M_a`.
3. **CRT Isomorphism (`mvz17_crt_quotient_equiv`) & Theorem 2 (`mvz17_theorem2_a_cycle`,
   `mvz17_theorem2_unary_svxnfa`):** For `n ≥ 3`, `GF(2)[X] / ((X + 1) φ(X)) ≃+* ZMod 2 ×
   GaloisField 2 (n - 1)`, and `{q_0}` generates an `a`-cycle of exact length `2^{n-1} - 1`
   hitting every odd-weight subset except `d_φ`; plus the `n = 2` unary witness giving `2^{n-1} - 1`
   for all `n ≥ 2`.
4. **Lemma 4 (`mvz17_lemma4_witness_reachability`) & Errata:** For all `n ≥ 3`, the binary
   witness `SVXNFA` (`c_a = (X + 1) φ`, `c_b = X^n + φ`) reaches `d_φ` via `b^n` and therefore
   reaches all `2^{n-1}` odd-weight subsets and no others. Includes an explicit refutation of
   Lemma 4 at `n = 2` (where the unique degree-1 primitive polynomial `φ = X + 1` yields even
   `|d_φ| = 2` and `(X + 1) ∤ c_b`), plus Example 2 (`n = 4`, `φ = X^3 + X + 1`) and
   verification of the `b`-2-cycle `{q_0, q_1, q_2} ↔ {q_1, q_2, q_3}` omitted in Figure 11.
-/

namespace PNP.MVZ17PrimitivePolyOrbitCore

open Polynomial Matrix
open PNP.RS59FiniteAutomataCore
open PNP.MVZ17SVXNFACore

/-! ## Section 1: Binary Alphabet and Primitive Polynomials over `ZMod 2` -/

/-- Explicit two-letter alphabet `{a, b}` for binary automata in Marais–van Zijl (2017). -/
inductive BinSym : Type
  | a
  | b
  deriving DecidableEq, Repr

instance : Fintype BinSym where
  elems := {BinSym.a, BinSym.b}
  complete := fun x => by cases x <;> simp

/-- `BinSym` has cardinality `2`. -/
theorem card_binSym : Fintype.card BinSym = 2 := rfl

/-- A polynomial `φ ∈ GF(2)[X]` is a *primitive polynomial of degree `d`* if it is monic,
irreducible of degree `d`, divides `X^(2^d - 1) + 1`, and divides no `X^k + 1` for
`0 < k < 2^d - 1`. -/
structure IsPrimitivePoly (d : ℕ) (φ : (ZMod 2)[X]) : Prop where
  -- `φ` is monic.
  monic : φ.Monic
  -- `φ` has degree `d`.
  natDegree_eq : φ.natDegree = d
  -- `φ` is irreducible over `GF(2)`.
  irreducible : Irreducible φ
  -- `φ` divides `X^(2^d - 1) + 1`.
  dvd_pow_add_one : φ ∣ X ^ (2 ^ d - 1) + 1
  -- `2^d - 1` is the minimal positive exponent `k` with `φ ∣ X^k + 1`.
  not_dvd_pow_add_one : ∀ k : ℕ, 0 < k → k < 2 ^ d - 1 → ¬ (φ ∣ X ^ k + 1)

/-- An irreducible polynomial of degree `≥ 2` over `ZMod 2` has no root in `ZMod 2`. -/
theorem irreducible_eval_ne_zero {d : ℕ} (hd : 2 ≤ d) {φ : (ZMod 2)[X]}
    (hdeg : φ.natDegree = d) (hirr : Irreducible φ) (r : ZMod 2) : φ.eval r ≠ 0 := by
  intro hroot
  have hdvd : (X - C r) ∣ φ := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨q, hq⟩
  have h1 : IsUnit (X - C r) ∨ IsUnit q := hirr.isUnit_or_isUnit hq
  rcases h1 with hu | hu
  · have hdeg0 : (X - C r).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg0
    omega
  · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hqne : q ≠ 0 := hu.ne_zero
    have hXne : (X - C r : (ZMod 2)[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hdsum := Polynomial.natDegree_mul hXne hqne
    rw [← hq, hdeg, Polynomial.natDegree_X_sub_C, hq0] at hdsum
    omega

/-- Any primitive polynomial of degree `d ≥ 2` has `φ.eval 0 = 1` (hence `φ.coeff 0 = 1`). -/
theorem IsPrimitivePoly.eval_zero_eq_one {d : ℕ} (hd : 2 ≤ d) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly d φ) : φ.eval 0 = 1 :=
  (zmod2_eq_one_iff_ne_zero _).mpr (irreducible_eval_ne_zero hd hφ.natDegree_eq hφ.irreducible 0)

/-- Any primitive polynomial of degree `d ≥ 2` has `φ.coeff 0 = 1`. -/
theorem IsPrimitivePoly.coeff_zero_eq_one {d : ℕ} (hd : 2 ≤ d) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly d φ) : φ.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact hφ.eval_zero_eq_one hd

/-- Any primitive polynomial of degree `d ≥ 2` has `φ.eval 1 = 1` (odd number of nonzero terms). -/
theorem IsPrimitivePoly.eval_one_eq_one {d : ℕ} (hd : 2 ≤ d) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly d φ) : φ.eval 1 = 1 :=
  (zmod2_eq_one_iff_ne_zero _).mpr (irreducible_eval_ne_zero hd hφ.natDegree_eq hφ.irreducible 1)

/-- Any primitive polynomial of degree `d ≥ 2` is coprime to `X`. -/
theorem IsPrimitivePoly.isCoprime_X {d : ℕ} (hd : 2 ≤ d) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly d φ) : IsCoprime φ X := by
  refine ⟨1, φ.divX, ?_⟩
  have hrecon : φ.divX * X + C (φ.coeff 0) = φ := Polynomial.divX_mul_X_add φ
  rw [hφ.coeff_zero_eq_one hd, map_one] at hrecon
  have h1 : φ + φ.divX * X = 1 := by
    conv_lhs => arg 1; rw [← hrecon]
    rw [add_comm (φ.divX * X), add_assoc, zmod2_poly_add_self, add_zero]
  simpa [one_mul, mul_comm] using h1

/-- Any primitive polynomial of degree `d ≥ 2` is coprime to `X + 1`. -/
theorem IsPrimitivePoly.isCoprime_X_add_one {d : ℕ} (hd : 2 ≤ d) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly d φ) : IsCoprime (X + 1 : (ZMod 2)[X]) φ := by
  have hsub : (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
    rw [map_one, zmod2_poly_sub_eq_add]
  have hmod : φ %ₘ (X + 1 : (ZMod 2)[X]) = 1 := by
    rw [hsub, Polynomial.modByMonic_X_sub_C_eq_C_eval, hφ.eval_one_eq_one hd, map_one]
  have hdiv := Polynomial.modByMonic_add_div φ (X + 1 : (ZMod 2)[X])
  rw [hmod] at hdiv
  refine ⟨φ /ₘ (X + 1 : (ZMod 2)[X]), 1, ?_⟩
  have h1 : (X + 1) * (φ /ₘ (X + 1)) + φ = 1 := by
    conv_lhs => arg 2; rw [← hdiv]
    rw [add_comm (1 : (ZMod 2)[X]), ← add_assoc, zmod2_poly_add_self, zero_add]
  simpa [mul_comm, one_mul] using h1

/-- **Inline Existence of Primitive Polynomials over `GF(2)` (`∀ d ≥ 1`):** constructed directly
as the minimal polynomial of a cyclic generator of `(GaloisField 2 d)ˣ`, with zero black boxes. -/
theorem exists_primitivePoly {d : ℕ} (hd : 1 ≤ d) :
    ∃ φ : (ZMod 2)[X], IsPrimitivePoly d φ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 d
  let : Fintype K := Fintype.ofFinite K
  let : DecidableEq K := Classical.decEq K
  have hcardK : Fintype.card K = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d (by omega)
  have hcardU : Fintype.card Kˣ = 2 ^ d - 1 := by
    rw [Fintype.card_units, hcardK]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hord_pos : 0 < orderOf u := orderOf_pos_iff.mpr hfin
  have hpow_surj : ∀ y : Kˣ, ∃ m : ℕ, m < orderOf u ∧ u ^ m = y := by
    intro y
    have hmem : y ∈ Subgroup.zpowers u := hu y
    have hmem_nat : y ∈ Submonoid.powers u := hfin.mem_powers_iff_mem_zpowers.mpr hmem
    rcases hmem_nat with ⟨k, hk⟩
    refine ⟨k % orderOf u, Nat.mod_lt k hord_pos, ?_⟩
    rw [pow_mod_orderOf]
    exact hk
  have hord_eq : orderOf u = 2 ^ d - 1 := by
    apply le_antisymm
    · rw [← hcardU]
      exact Nat.le_of_dvd (Fintype.card_pos) (orderOf_dvd_card (x := u))
    · rw [← hcardU]
      have hsurj : Function.Surjective (fun m : Fin (orderOf u) => u ^ m.val) := by
        intro y
        obtain ⟨m, hm, hmy⟩ := hpow_surj y
        exact ⟨⟨m, hm⟩, hmy⟩
      simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
  let α : K := (u : K)
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  let φ : (ZMod 2)[X] := minpoly (ZMod 2) α
  have hmonic : φ.Monic := minpoly.monic hint
  have hirr : Irreducible φ := minpoly.irreducible hint
  have hKchar2 : ∀ x : K, x + x = 0 := by
    intro x
    have h2 : (1 + 1 : K) = 0 := by
      have hmap : algebraMap (ZMod 2) K (1 + 1) = algebraMap (ZMod 2) K 0 := by
        rw [zmod2_add_self]
      simpa [map_add, map_one, map_zero] using hmap
    calc x + x = (1 + 1 : K) * x := by ring
      _ = 0 * x := by rw [h2]
      _ = 0 := zero_mul x
  have hKeq_iff : ∀ x y : K, x = y ↔ x + y = 0 := by
    intro x y
    constructor
    · rintro rfl; exact hKchar2 x
    · intro h
      calc x = x + (y + y) := by rw [hKchar2, add_zero]
        _ = (x + y) + y := by rw [add_assoc]
        _ = y := by rw [h, zero_add]
  -- Bijection `(Fin φ.natDegree → ZMod 2) ≃ K` via `aeval α (vecToPoly v)` proves `φ.natDegree = d`.
  let evalMap : (Fin φ.natDegree → ZMod 2) → K := fun v => Polynomial.aeval α (vecToPoly v)
  have hinj : Function.Injective evalMap := by
    intro v₁ v₂ heq
    have hzero : Polynomial.aeval α (vecToPoly (v₁ + v₂)) = 0 := by
      rw [vecToPoly_add, map_add]
      exact (hKeq_iff _ _).mp heq
    have hdvd : φ ∣ vecToPoly (v₁ + v₂) := minpoly.dvd (ZMod 2) α hzero
    have hp0 : vecToPoly (v₁ + v₂) = 0 := by
      by_contra hne
      have hle : φ.degree ≤ (vecToPoly (v₁ + v₂)).degree := Polynomial.degree_le_of_dvd hdvd hne
      have hlt : (vecToPoly (v₁ + v₂)).degree < (φ.natDegree : WithBot ℕ) :=
        degree_vecToPoly_lt (v₁ + v₂)
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero] at hle
      exact not_lt_of_ge hle hlt
    ext i
    have hcoef := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) hp0
    rw [coeff_vecToPoly, coeff_zero] at hcoef
    simp only [i.isLt, ↓reduceDIte, Pi.add_apply] at hcoef
    have : v₁ i + v₂ i = 0 := hcoef
    rcases zmod2_eq_zero_or_one (v₁ i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (v₂ i) with h2 | h2 <;>
      simp_all
  have hsurj : Function.Surjective evalMap := by
    intro y
    by_cases hy : y = 0
    · refine ⟨0, ?_⟩
      simp [evalMap, hy]
    · obtain ⟨m, _, hm⟩ := hpow_surj (Units.mk0 y hy)
      have hpow : α ^ m = y := by
        have := congrArg (fun x : Kˣ => (x : K)) hm
        simpa [α] using this
      let r : (ZMod 2)[X] := (X ^ m : (ZMod 2)[X]) %ₘ φ
      have hrdeg : r.degree < (φ.natDegree : WithBot ℕ) := by
        rw [← Polynomial.degree_eq_natDegree hmonic.ne_zero]
        exact Polynomial.degree_modByMonic_lt _ hmonic
      refine ⟨polyToVec φ.natDegree r, ?_⟩
      simp only [evalMap, vecToPoly_polyToVec hrdeg, r]
      rw [minpoly.aeval_modByMonic_minpoly]
      simpa using hpow
  have hcard_eq : 2 ^ φ.natDegree = 2 ^ d := by
    have hbij := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, hcardK] at hbij
    exact hbij
  have hdeg : φ.natDegree = d := Nat.pow_right_injective (by omega : 2 ≤ 2) hcard_eq
  have hdvd_iff : ∀ k : ℕ, φ ∣ X ^ k + 1 ↔ orderOf u ∣ k := by
    intro k
    constructor
    · intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have h0 : Polynomial.aeval α (X ^ k + 1 : (ZMod 2)[X]) = 0 := by
        rw [hq, map_mul, minpoly.aeval, zero_mul]
      simp only [map_add, map_pow, aeval_X, map_one] at h0
      have hpow1 : α ^ k = 1 := (hKeq_iff _ _).mpr h0
      have hu1 : u ^ k = 1 := Units.ext (by simpa [α] using hpow1)
      exact orderOf_dvd_iff_pow_eq_one.mpr hu1
    · intro hord
      have hu1 : u ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
      have hpow1 : α ^ k = 1 := by
        have := congrArg (fun x : Kˣ => (x : K)) hu1
        simpa [α] using this
      refine minpoly.dvd (ZMod 2) α ?_
      simp only [map_add, map_pow, aeval_X, map_one, hpow1]
      exact hKchar2 1
  refine ⟨φ, ⟨hmonic, hdeg, hirr, ?_, ?_⟩⟩
  · rw [hdvd_iff, hord_eq]
  · intro k hkpos hklt
    rw [hdvd_iff, hord_eq]
    intro hdvd
    exact not_lt_of_ge (Nat.le_of_dvd hkpos hdvd) hklt

/-! ## Section 2: Lemma 3, CRT Isomorphism, and Theorem 2 -/

/-- Characteristic polynomial `c_a(X) = (X + 1) φ(X)` of the witness machine's `a`-transition. -/
noncomputable def witnessPolyA (φ : (ZMod 2)[X]) : (ZMod 2)[X] := (X + 1) * φ

/-- Characteristic polynomial `c_b(X) = X^n + φ(X)` of the witness machine's `b`-transition. -/
noncomputable def witnessPolyB (n : ℕ) (φ : (ZMod 2)[X]) : (ZMod 2)[X] := X ^ n + φ

/-- The state subset `d_φ ⊆ Fin n` corresponding to the degree-`(n - 1)` polynomial `φ`. -/
noncomputable def dPhiSet (n : ℕ) (φ : (ZMod 2)[X]) : Finset (Fin n) :=
  vecState (polyToVec n φ)

/-- `witnessPolyA φ = (X + 1) φ` is monic whenever `φ` is monic. -/
theorem witnessPolyA_monic {φ : (ZMod 2)[X]} (hmonic : φ.Monic) : (witnessPolyA φ).Monic := by
  have hX1 : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa [zmod2_poly_sub_eq_add] using Polynomial.monic_X_sub_C (1 : ZMod 2)
  exact hX1.mul hmonic

/-- `witnessPolyA φ` has `natDegree = n` when `φ` is monic of `natDegree = n - 1` (`n ≥ 2`). -/
theorem witnessPolyA_natDegree {n : ℕ} (hn : 2 ≤ n) {φ : (ZMod 2)[X]}
    (hmonic : φ.Monic) (hdeg : φ.natDegree = n - 1) : (witnessPolyA φ).natDegree = n := by
  have hX1 : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa [zmod2_poly_sub_eq_add] using Polynomial.monic_X_sub_C (1 : ZMod 2)
  have hX1deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    rw [show (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) by simp [zmod2_poly_sub_eq_add]]
    exact Polynomial.natDegree_X_sub_C (1 : ZMod 2)
  rw [witnessPolyA, hX1.natDegree_mul hmonic, hX1deg, hdeg]
  omega

/-- `(X + 1) ∣ witnessPolyA φ`. -/
theorem X_add_one_dvd_witnessPolyA (φ : (ZMod 2)[X]) :
    (X + 1 : (ZMod 2)[X]) ∣ witnessPolyA φ :=
  dvd_mul_right _ _

/-- `witnessPolyA φ` has constant term `1` when `φ` is primitive of degree `n - 1 ≥ 2`. -/
theorem witnessPolyA_coeff_zero {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) : (witnessPolyA φ).coeff 0 = 1 := by
  rw [witnessPolyA, Polynomial.mul_coeff_zero, coeff_add, coeff_X_zero, coeff_one_zero, zero_add,
    one_mul]
  exact hφ.coeff_zero_eq_one (by omega)

/-- `witnessPolyB n φ = X^n + φ` is monic of degree `n` when `φ` has degree `n - 1`
(`n ≥ 2`). -/
theorem witnessPolyB_monic_and_deg {n : ℕ} (hn : 2 ≤ n) {φ : (ZMod 2)[X]}
    (hdeg : φ.natDegree = n - 1) :
    (witnessPolyB n φ).Monic ∧ (witnessPolyB n φ).natDegree = n := by
  have hlt : φ.natDegree < (X ^ n : (ZMod 2)[X]).natDegree := by
    rw [hdeg, Polynomial.natDegree_X_pow]
    omega
  have hdegB : (witnessPolyB n φ).natDegree = n := by
    rw [witnessPolyB, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hmonicB : (witnessPolyB n φ).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegB, witnessPolyB, coeff_add, coeff_X_pow]
    have hc0 : φ.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hc0]
  exact ⟨hmonicB, hdegB⟩

/-- For `n ≥ 3` and primitive `φ` of degree `n - 1`, `(X + 1) ∣ witnessPolyB n φ` and
`(witnessPolyB n φ).coeff 0 = 1`. -/
theorem witnessPolyB_dvd_and_coeff_zero {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) :
    (X + 1 : (ZMod 2)[X]) ∣ witnessPolyB n φ ∧ (witnessPolyB n φ).coeff 0 = 1 := by
  constructor
  · rw [X_add_one_dvd_iff_eval_one, witnessPolyB, eval_add, eval_pow, eval_X, one_pow,
      hφ.eval_one_eq_one (by omega), zmod2_add_self]
  · rw [witnessPolyB, coeff_add, coeff_X_pow]
    have h0n : (0 : ℕ) ≠ n := by omega
    simp only [h0n, ↓reduceIte, zero_add]
    exact hφ.coeff_zero_eq_one (by omega)

/-- `vecToPoly (stateVec (dPhiSet n φ)) = φ` when `φ` has `natDegree = n - 1` (`n ≥ 2`). -/
theorem vecToPoly_dPhiSet {n : ℕ} (hn : 2 ≤ n) {φ : (ZMod 2)[X]}
    (hmonic : φ.Monic) (hdeg : φ.natDegree = n - 1) :
    vecToPoly (stateVec (dPhiSet n φ)) = φ := by
  rw [dPhiSet, stateVec_vecState]
  refine vecToPoly_polyToVec ?_
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
  exact Nat.cast_lt.mpr (by omega)

/-- For `n ≥ 3` and primitive `φ` of degree `n - 1`, `d_φ` has odd cardinality and contains `q_0`. -/
theorem dPhiSet_odd_and_mem_zero {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) :
    Odd (dPhiSet n φ).card ∧ (⟨0, by omega⟩ : Fin n) ∈ dPhiSet n φ := by
  constructor
  · rw [← eval_one_vecToPoly_stateVec_iff_odd, vecToPoly_dPhiSet (by omega) hφ.monic hφ.natDegree_eq]
    exact hφ.eval_one_eq_one (by omega)
  · simp only [dPhiSet, mem_vecState, polyToVec]
    exact hφ.coeff_zero_eq_one (by omega)

/-- **Lemma 3 (Marais–van Zijl 2017, Section 4):** for `c_a(X) = (X + 1) φ(X)` with `φ` monic of
degree `n - 1` (`n ≥ 2`), the state `d_φ` is a fixed point (cycle of length `1`) under `M_a`. -/
theorem mvz17_lemma3_dphi_fixed_point {n : ℕ} (hn : 2 ≤ n) {φ : (ZMod 2)[X]}
    (hmonic : φ.Monic) (hdeg : φ.natDegree = n - 1) :
    stateVec (dPhiSet n φ) ᵥ* companionMatrix n (witnessPolyA φ) = stateVec (dPhiSet n φ) := by
  apply vecToPoly_injective
  have hc_monic := witnessPolyA_monic hmonic
  have hc_deg := witnessPolyA_natDegree hn hmonic hdeg
  rw [mvz17_lemma1_companion_poly_map (by omega) hc_monic hc_deg,
    vecToPoly_dPhiSet hn hmonic hdeg]
  have heq : φ + witnessPolyA φ * 1 = X * φ := by
    rw [mul_one, witnessPolyA, add_mul, one_mul, add_comm (X * φ), ← add_assoc,
      zmod2_poly_add_self, zero_add]
  have hlt : φ.degree < (witnessPolyA φ).degree := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero,
      Polynomial.degree_eq_natDegree hc_monic.ne_zero, hdeg, hc_deg]
    exact Nat.cast_lt.mpr (by omega)
  exact (Polynomial.div_modByMonic_unique (f := X * φ) 1 φ hc_monic ⟨heq, hlt⟩).2

/-- Iterated Lemma 3: `d_φ` is fixed by every power `M_a ^ k`. -/
theorem mvz17_lemma3_dphi_fixed_pow {n : ℕ} (hn : 2 ≤ n) {φ : (ZMod 2)[X]}
    (hmonic : φ.Monic) (hdeg : φ.natDegree = n - 1) (k : ℕ) :
    stateVec (dPhiSet n φ) ᵥ* (companionMatrix n (witnessPolyA φ)) ^ k = stateVec (dPhiSet n φ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, mvz17_lemma3_dphi_fixed_point hn hmonic hdeg]

/-- **CRT Ring Isomorphism (`GF(2)[X] / ((X + 1) φ(X)) ≃+* GF(2) × GF(2^{n-1})`):**
for `n ≥ 3` and any primitive polynomial `φ` of degree `n - 1`, the quotient ring modulo
`(X + 1) φ(X)` decomposes via the Chinese Remainder Theorem into `ZMod 2 × GaloisField 2 (n - 1)`. -/
noncomputable def mvz17_crt_quotient_equiv {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) :
    ((ZMod 2)[X] ⧸ Ideal.span {witnessPolyA φ}) ≃+* ZMod 2 × GaloisField 2 (n - 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I₁ : Ideal (ZMod 2)[X] := Ideal.span {(X + 1 : (ZMod 2)[X])}
  let I₂ : Ideal (ZMod 2)[X] := Ideal.span {φ}
  have hcop : IsCoprime I₁ I₂ := by
    rcases hφ.isCoprime_X_add_one (by omega) with ⟨a, b, hab⟩
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨a * (X + 1), Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩,
      b * φ, Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩, hab⟩
  have hmul : Ideal.span {witnessPolyA φ} = I₁ * I₂ := by
    rw [witnessPolyA, Ideal.span_singleton_mul_span_singleton]
  let eCRT := (Ideal.quotEquivOfEq hmul).trans (Ideal.quotientMulEquivQuotientProd I₁ I₂ hcop)
  -- First factor: `(ZMod 2)[X] ⧸ (X + 1) ≃+* ZMod 2` via evaluation at `1`.
  let e1 : ((ZMod 2)[X] ⧸ I₁) ≃+* ZMod 2 :=
    RingEquiv.ofBijective
      (Ideal.Quotient.lift I₁ (Polynomial.evalRingHom (1 : ZMod 2)) fun p hp => by
        rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
        simp [zmod2_add_self])
      ⟨by
        intro x y hxy
        rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
        rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
        simp only [Ideal.Quotient.lift_mk, Polynomial.coe_evalRingHom] at hxy
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton, X_add_one_dvd_iff_eval_one, eval_sub, hxy, sub_self],
      by
        intro c
        refine ⟨Ideal.Quotient.mk I₁ (C c), ?_⟩
        simp⟩
  -- Second factor: `(ZMod 2)[X] ⧸ (φ) ≃+* GaloisField 2 (n - 1)` by cardinality matching.
  haveI : I₂.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hφ.irreducible
  let Qφ := (ZMod 2)[X] ⧸ I₂
  letI : Field Qφ := Ideal.Quotient.field I₂
  letI : Fintype (GaloisField 2 (n - 1)) := Fintype.ofFinite _
  let toQ : (Fin (n - 1) → ZMod 2) → Qφ := fun v => Ideal.Quotient.mk I₂ (vecToPoly v)
  have htoQ_bij : Function.Bijective toQ := by
    constructor
    · intro v₁ v₂ h
      have hdvd : φ ∣ vecToPoly v₁ - vecToPoly v₂ :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
      rw [zmod2_poly_sub_eq_add, ← vecToPoly_add] at hdvd
      have h0 : vecToPoly (v₁ + v₂) = 0 := by
        by_contra hne
        have hle := Polynomial.degree_le_of_dvd hdvd hne
        have hlt := degree_vecToPoly_lt (v₁ + v₂)
        rw [Polynomial.degree_eq_natDegree hφ.monic.ne_zero, hφ.natDegree_eq] at hle
        exact not_lt_of_ge hle hlt
      ext i
      have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) h0
      rw [coeff_vecToPoly, coeff_zero] at hc
      simp only [i.isLt, ↓reduceDIte, Pi.add_apply] at hc
      rcases zmod2_eq_zero_or_one (v₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v₂ i) with h2 | h2 <;>
        simp_all
    · intro x
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      let r := p %ₘ φ
      have hrdeg : r.degree < ((n - 1 : ℕ) : WithBot ℕ) := by
        rw [← hφ.natDegree_eq, ← Polynomial.degree_eq_natDegree hφ.monic.ne_zero]
        exact Polynomial.degree_modByMonic_lt p hφ.monic
      refine ⟨polyToVec (n - 1) r, ?_⟩
      simp only [toQ, vecToPoly_polyToVec hrdeg, r]
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      exact Polynomial.dvd_modByMonic_sub p φ
  letI : Fintype Qφ := Fintype.ofBijective toQ htoQ_bij
  have hcardQφ : Fintype.card Qφ = Fintype.card (GaloisField 2 (n - 1)) := by
    have h1 := Fintype.card_of_bijective htoQ_bij
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
    have h2 : Fintype.card (GaloisField 2 (n - 1)) = 2 ^ (n - 1) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 (n - 1) (by omega)
    rw [← h1, h2]
  let e2 : Qφ ≃+* GaloisField 2 (n - 1) := FiniteField.ringEquivOfCardEq hcardQφ
  exact eCRT.trans (RingEquiv.prodCongr e1 e2)

/-- **Theorem 2 (`a`-Cycle Structure for `n ≥ 3`):** under `M_a = companionMatrix n ((X + 1) φ)`
for any primitive polynomial `φ` of degree `n - 1` (`n ≥ 3`), starting from `{q_0}`:
1. `(v({q_0}) · M_a^(2^(n-1) - 1)) = v({q_0})` (exact period `2^(n-1) - 1`),
2. All `2^(n-1) - 1` states `v({q_0}) · M_a^k` (`0 ≤ k < 2^(n-1) - 1`) are pairwise distinct,
3. None of these `2^(n-1) - 1` states equals `d_φ`, and
4. Every odd-weight subset `S ≠ d_φ` lies on this `a`-cycle. -/
theorem mvz17_theorem2_a_cycle {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) :
    let cA := witnessPolyA φ
    let MA := companionMatrix n cA
    let q0 : Finset (Fin n) := {⟨0, by omega⟩}
    let P := 2 ^ (n - 1) - 1
    (stateVec q0 ᵥ* MA ^ P = stateVec q0) ∧
    (∀ j k : ℕ, j < P → k < P →
      stateVec q0 ᵥ* MA ^ j = stateVec q0 ᵥ* MA ^ k → j = k) ∧
    (∀ k : ℕ, vecState (stateVec q0 ᵥ* MA ^ k) ≠ dPhiSet n φ) ∧
    (∀ S : Finset (Fin n), Odd S.card → S ≠ dPhiSet n φ →
      ∃ k : ℕ, k < P ∧ vecState (stateVec q0 ᵥ* MA ^ k) = S) := by
  intro cA MA q0 P
  have hc_monic : cA.Monic := witnessPolyA_monic hφ.monic
  have hc_deg : cA.natDegree = n := witnessPolyA_natDegree (by omega) hφ.monic hφ.natDegree_eq
  have h1deg : (1 : (ZMod 2)[X]).degree < cA.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hc_monic.ne_zero, hc_deg]
    exact Nat.cast_pos.mpr (by omega)
  have hperiod : stateVec q0 ᵥ* MA ^ P = stateVec q0 := by
    apply vecToPoly_injective
    rw [mvz17_lemma1_start_q0_pow (by omega) hc_monic hc_deg, vecToPoly_stateVec_singleton, pow_zero]
    have hdvd1 : (X + 1 : (ZMod 2)[X]) ∣ X ^ P + 1 := by
      rw [X_add_one_dvd_iff_eval_one]
      simp [zmod2_add_self]
    have hdvdA : cA ∣ X ^ P + 1 :=
      (hφ.isCoprime_X_add_one (by omega)).mul_dvd hdvd1 hφ.dvd_pow_add_one
    rcases hdvdA with ⟨q, hq⟩
    have hdecomp : 1 + cA * q = X ^ P := by
      rw [← hq, add_comm (X ^ P), ← add_assoc, zmod2_poly_add_self, zero_add]
    exact (Polynomial.div_modByMonic_unique (f := X ^ P) q 1 hc_monic ⟨hdecomp, h1deg⟩).2
  have hinj : ∀ j k : ℕ, j < P → k < P →
      stateVec q0 ᵥ* MA ^ j = stateVec q0 ᵥ* MA ^ k → j = k := by
    intro j k hj hk heq
    wlog hle : j ≤ k generalizing j k
    · exact (this k j hk hj heq.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : j < k := lt_of_le_of_ne hle hne
    have hpoly : (X ^ j : (ZMod 2)[X]) %ₘ cA = (X ^ k : (ZMod 2)[X]) %ₘ cA := by
      have := congrArg vecToPoly heq
      rwa [mvz17_lemma1_start_q0_pow (by omega) hc_monic hc_deg,
        mvz17_lemma1_start_q0_pow (by omega) hc_monic hc_deg] at this
    have hdvdA : cA ∣ X ^ k + X ^ j := by
      have h1 : cA ∣ (X ^ k %ₘ cA - X ^ k) := Polynomial.dvd_modByMonic_sub (X ^ k) cA
      have h2 : cA ∣ (X ^ j %ₘ cA - X ^ j) := Polynomial.dvd_modByMonic_sub (X ^ j) cA
      have hdiff : cA ∣ (X ^ k %ₘ cA - X ^ k) - (X ^ j %ₘ cA - X ^ j) := dvd_sub h1 h2
      rw [← hpoly] at hdiff
      have hsimp : (X ^ j %ₘ cA - X ^ k) - (X ^ j %ₘ cA - X ^ j) = X ^ k + X ^ j := by
        simp only [zmod2_poly_sub_eq_add]
        let r : (ZMod 2)[X] := X ^ j %ₘ cA
        calc r + X ^ k + (r + X ^ j)
            = (r + r) + (X ^ k + X ^ j) := by ring
          _ = 0 + (X ^ k + X ^ j) := by rw [zmod2_poly_add_self]
          _ = X ^ k + X ^ j := zero_add _
      rwa [hsimp] at hdiff
    have hdvdPhi : φ ∣ X ^ k + X ^ j := dvd_trans (dvd_mul_left φ (X + 1)) hdvdA
    have hfact : (X ^ k + X ^ j : (ZMod 2)[X]) = X ^ j * (X ^ (k - j) + 1) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hle]
    rw [hfact] at hdvdPhi
    have hdvdDiff : φ ∣ X ^ (k - j) + 1 :=
      (hφ.isCoprime_X (by omega)).pow_right.dvd_of_dvd_mul_left hdvdPhi
    exact hφ.not_dvd_pow_add_one (k - j) (by omega) (by omega) hdvdDiff
  have hne_dphi : ∀ k : ℕ, vecState (stateVec q0 ᵥ* MA ^ k) ≠ dPhiSet n φ := by
    intro k heq
    have hvec : stateVec q0 ᵥ* MA ^ k = stateVec (dPhiSet n φ) := by
      have := congrArg stateVec heq
      rwa [stateVec_vecState] at this
    have hpoly : (X ^ k : (ZMod 2)[X]) %ₘ cA = φ := by
      have := congrArg vecToPoly hvec
      rwa [mvz17_lemma1_start_q0_pow (by omega) hc_monic hc_deg,
        vecToPoly_dPhiSet (by omega) hφ.monic hφ.natDegree_eq] at this
    have hsub : cA ∣ φ - X ^ k := by
      rw [← hpoly]
      exact Polynomial.dvd_modByMonic_sub (X ^ k) cA
    have hdvdPhi : φ ∣ φ - X ^ k := dvd_trans (dvd_mul_left φ (X + 1)) hsub
    have hdvdXk : φ ∣ X ^ k := by
      have := dvd_sub (dvd_refl φ) hdvdPhi
      simpa using this
    have hdvd1 : φ ∣ 1 := by
      have hcop := (hφ.isCoprime_X (by omega)).pow_right (n := k)
      rcases hcop with ⟨a, b, hab⟩
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_refl φ) a) (dvd_mul_of_dvd_right hdvdXk b)
    exact hφ.irreducible.not_isUnit (isUnit_of_dvd_one hdvd1)
  have hodd_pow : ∀ k : ℕ, Odd (vecState (stateVec q0 ᵥ* MA ^ k)).card := by
    intro k
    induction k with
    | zero =>
      simp [q0]
    | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      have h := odd_card_vecState_vecMul_companion (by omega) hc_monic hc_deg
        (X_add_one_dvd_witnessPolyA φ) ih
      simpa [stateVec_vecState] using h
  refine ⟨hperiod, hinj, hne_dphi, fun S hSodd hSne => ?_⟩
  let orbitImg : Finset (Finset (Fin n)) :=
    Finset.univ.image (fun k : Fin P => vecState (stateVec q0 ᵥ* MA ^ k.val))
  let target : Finset (Finset (Fin n)) :=
    (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).erase (dPhiSet n φ)
  have hsub : orbitImg ⊆ target := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨k, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨hne_dphi k.val,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_pow k.val⟩⟩
  have hcard_orb : orbitImg.card = P := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_fin]
    · intro j k hjk
      apply Fin.ext
      apply hinj j.val k.val j.isLt k.isLt
      have := congrArg stateVec hjk
      simpa [stateVec_vecState] using this
  have hcard_tgt : target.card = P := by
    have hdphi_mem : dPhiSet n φ ∈ Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dPhiSet_odd_and_mem_zero hn hφ).1⟩
    rw [Finset.card_erase_of_mem hdphi_mem]
    have hfilt : (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).card =
        Fintype.card { T : Finset (Fin n) // Odd T.card } := by
      rw [Fintype.card_subtype]
    rw [hfilt, card_odd_finset_eq (by omega)]
  have heq_sets : orbitImg = target := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hS_mem : S ∈ orbitImg := by
    rw [heq_sets]
    exact Finset.mem_erase.mpr ⟨hSne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSodd⟩⟩
  rcases Finset.mem_image.mp hS_mem with ⟨k, _, hk⟩
  exact ⟨k.val, k.isLt, hk⟩

/-- **Theorem 2 (Marais–van Zijl 2017, Section 4, all `n ≥ 2`):** for every `n ≥ 2`, there exists
an `n`-state unary `SV-XNFA` whose reachable `SV-XDFA` state set has exact cardinality
`2 ^ (n - 1) - 1`. -/
theorem mvz17_theorem2_unary_svxnfa {n : ℕ} (hn : 2 ≤ n) :
    ∃ (N : SVXNFA n Unit) (Q_D : Finset (Finset (Fin n))),
      (∀ S, ReachableState N.toXNFA S ↔ S ∈ Q_D) ∧ Q_D.card = 2 ^ (n - 1) - 1 := by
  by_cases hn2 : n = 2
  · subst hn2
    let N : SVXNFA 2 Unit := SVXNFA.ofMatrices (fun _ => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) <| by
        intro w
        have h1 : XNFA.wordMatrix (fun (_ : Unit) => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) w = 1 := by
          induction w with
          | nil => rfl
          | cons _ w ih => simp [ih]
        rw [h1, Matrix.vecMul_one]
        decide
    refine ⟨N, {{0}}, fun S => ?_, by decide⟩
    have hM : ∀ u : Unit, N.transMatrix u = 1 := fun u => SVXNFA.transMatrix_ofMatrices _ _ _ _ _ u
    have hev : ∀ w : List Unit, N.toXNFA.toXDFA.eval w = {0} := by
      intro w
      apply (stateVecEquiv 2).injective
      change stateVec (N.evalSubset w) = stateVec {0}
      rw [N.stateVec_evalSubset]
      have hw : N.wordMatrix w = 1 := by
        induction w with
        | nil => rfl
        | cons _ w ih =>
          change N.transMatrix () * N.wordMatrix w = 1
          rw [hM (), ih, one_mul]
      rw [hw, Matrix.vecMul_one]
      rfl
    constructor
    · rintro ⟨w, rfl⟩
      rw [hev w]
      simp
    · intro hS
      rw [Finset.mem_singleton.mp hS]
      exact ⟨[], hev []⟩
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨φ, hφ⟩ := exists_primitivePoly (d := n - 1) (by omega)
    let q0 : Finset (Fin n) := {⟨0, by omega⟩}
    let N : SVXNFA n Unit := companionPartitionSVXNFA (by omega)
      (fun _ => witnessPolyA φ) (fun _ => witnessPolyA_monic hφ.monic)
      (fun _ => witnessPolyA_natDegree (by omega) hφ.monic hφ.natDegree_eq)
      (fun _ => X_add_one_dvd_witnessPolyA φ)
      q0 (Finset.univ.erase ⟨0, by omega⟩)
      (by ext x; by_cases hx : x = ⟨0, by omega⟩ <;> simp [q0, hx])
      (by simp [q0])
    let Q_D : Finset (Finset (Fin n)) :=
      (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).erase (dPhiSet n φ)
    have hcyc := mvz17_theorem2_a_cycle hn3 hφ
    have hM : ∀ u : Unit, N.transMatrix u = companionMatrix n (witnessPolyA φ) :=
      fun u => SVXNFA.transMatrix_ofMatrices _ _ _ _ _ u
    have heval_rep : ∀ k : ℕ, N.evalSubset (List.replicate k ()) =
        vecState (stateVec q0 ᵥ* (companionMatrix n (witnessPolyA φ)) ^ k) := by
      intro k
      apply (stateVecEquiv n).injective
      change stateVec (N.evalSubset (List.replicate k ())) =
        stateVec (vecState (stateVec q0 ᵥ* (companionMatrix n (witnessPolyA φ)) ^ k))
      rw [N.stateVec_evalSubset, stateVec_vecState]
      have hstart : N.start = q0 := rfl
      rw [hstart]
      have hwm : N.wordMatrix (List.replicate k ()) =
          (companionMatrix n (witnessPolyA φ)) ^ k := by
        rw [SVXNFA.wordMatrix, XNFA.wordMatrix_replicate, hM ()]
      rw [hwm]
    refine ⟨N, Q_D, fun S => ?_, ?_⟩
    · constructor
      · rintro ⟨w, rfl⟩
        have hlen : w = List.replicate w.length () :=
          List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
        change N.evalSubset w ∈ Q_D
        rw [hlen, heval_rep]
        refine Finset.mem_erase.mpr ⟨hcyc.2.2.1 w.length, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hodd := (mvz17_theorem1_odd_weight_bound (by omega)
          (fun (_ : Unit) => witnessPolyA φ) (fun _ => witnessPolyA_monic hφ.monic)
          (fun _ => witnessPolyA_natDegree (by omega) hφ.monic hφ.natDegree_eq)
          (fun _ => X_add_one_dvd_witnessPolyA φ)
          q0 (Finset.univ.erase ⟨0, by omega⟩)
          (by ext x; by_cases hx : x = ⟨0, by omega⟩ <;> simp [q0, hx])
          (by simp [q0])).1 (List.replicate w.length ())
        rwa [heval_rep] at hodd
      · intro hS
        rcases Finset.mem_erase.mp hS with ⟨hne, hfilt⟩
        have hodd : Odd S.card := (Finset.mem_filter.mp hfilt).2
        obtain ⟨k, _, hk⟩ := hcyc.2.2.2 S hodd hne
        exact ⟨List.replicate k (), by change N.evalSubset _ = S; rw [heval_rep, hk]⟩
    · have hdphi_mem : dPhiSet n φ ∈ Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dPhiSet_odd_and_mem_zero hn3 hφ).1⟩
      rw [Finset.card_erase_of_mem hdphi_mem]
      have hfilt : (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).card =
          Fintype.card { T : Finset (Fin n) // Odd T.card } := by
        rw [Fintype.card_subtype]
      rw [hfilt, card_odd_finset_eq (by omega)]

/-! ## Section 3: Witness Machine, Lemma 4 (`n ≥ 3`), and Errata Refutations -/

/-- Characteristic polynomial assignment for the binary witness `SV-XNFA` of Lemma 4 / Theorem 3:
`a ↦ (X + 1) φ(X)`, `b ↦ X^n + φ(X)`. -/
noncomputable def witnessPoly (n : ℕ) (φ : (ZMod 2)[X]) : BinSym → (ZMod 2)[X]
  | BinSym.a => witnessPolyA φ
  | BinSym.b => witnessPolyB n φ

/-- The binary `n`-state witness `SV-XNFA` of Lemma 4 and Theorem 3 (`n ≥ 3`), with
`Q_0 = {q_0}`, `F^a = {q_0}`, and `F^r = Q \ {q_0}`. -/
noncomputable def witnessSVXNFA (n : ℕ) (hn : 3 ≤ n) (φ : (ZMod 2)[X])
    (hφ : IsPrimitivePoly (n - 1) φ) : SVXNFA n BinSym :=
  companionPartitionSVXNFA (by omega)
    (witnessPoly n φ)
    (fun s => by
      cases s
      · exact witnessPolyA_monic hφ.monic
      · exact (witnessPolyB_monic_and_deg (by omega) hφ.natDegree_eq).1)
    (fun s => by
      cases s
      · exact witnessPolyA_natDegree (by omega) hφ.monic hφ.natDegree_eq
      · exact (witnessPolyB_monic_and_deg (by omega) hφ.natDegree_eq).2)
    (fun s => by
      cases s
      · exact X_add_one_dvd_witnessPolyA φ
      · exact (witnessPolyB_dvd_and_coeff_zero hn hφ).1)
    ({⟨0, by omega⟩} : Finset (Fin n))
    (Finset.univ.erase ⟨0, by omega⟩)
    (by ext x; by_cases hx : x = ⟨0, by omega⟩ <;> simp [hx])
    (by simp)

/-- Transition matrix of `witnessSVXNFA` on symbol `s` is `companionMatrix n (witnessPoly n φ s)`. -/
theorem witnessSVXNFA_transMatrix {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) (s : BinSym) :
    (witnessSVXNFA n hn φ hφ).transMatrix s = companionMatrix n (witnessPoly n φ s) := by
  unfold witnessSVXNFA companionPartitionSVXNFA
  exact SVXNFA.transMatrix_ofMatrices _ _ _ _ _ s

/-- Reading `b^n` from `{q_0}` in `witnessSVXNFA` reaches `d_φ`. -/
theorem witnessSVXNFA_eval_bn {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) :
    (witnessSVXNFA n hn φ hφ).evalSubset (List.replicate n BinSym.b) = dPhiSet n φ := by
  have hB := witnessPolyB_monic_and_deg (by omega) hφ.natDegree_eq
  apply (stateVecEquiv n).injective
  apply vecToPoly_injective
  change vecToPoly (stateVec ((witnessSVXNFA n hn φ hφ).evalSubset (List.replicate n BinSym.b))) =
    vecToPoly (stateVec (dPhiSet n φ))
  rw [SVXNFA.stateVec_evalSubset, vecToPoly_dPhiSet (by omega) hφ.monic hφ.natDegree_eq]
  have hM : (witnessSVXNFA n hn φ hφ).transMatrix BinSym.b = companionMatrix n (witnessPolyB n φ) :=
    witnessSVXNFA_transMatrix hn hφ BinSym.b
  have hstart : (witnessSVXNFA n hn φ hφ).start = ({⟨0, by omega⟩} : Finset (Fin n)) := rfl
  rw [SVXNFA.wordMatrix, XNFA.wordMatrix_replicate, hM, hstart,
    mvz17_lemma1_start_q0_pow (by omega) hB.1 hB.2]
  have heq : φ + witnessPolyB n φ * 1 = X ^ n := by
    rw [mul_one, witnessPolyB, add_comm (X ^ n), ← add_assoc, zmod2_poly_add_self, zero_add]
  have hlt : φ.degree < (witnessPolyB n φ).degree := by
    rw [Polynomial.degree_eq_natDegree hφ.monic.ne_zero,
      Polynomial.degree_eq_natDegree hB.1.ne_zero, hφ.natDegree_eq, hB.2]
    exact Nat.cast_lt.mpr (by omega)
  exact (Polynomial.div_modByMonic_unique (f := X ^ n) 1 φ hB.1 ⟨heq, hlt⟩).2

/-- **Lemma 4 (Marais–van Zijl 2017, Section 4, repaired with `n ≥ 3`):** for every `n ≥ 3` and
primitive polynomial `φ` of degree `n - 1`, both transition matrices `M_a, M_b` of
`witnessSVXNFA n hn φ hφ` are non-singular, and the equivalent `XDFA` reaches EVERY odd-weight
subset of `Fin n` and NO even-weight subset — hence exactly `2 ^ (n - 1)` states. -/
theorem mvz17_lemma4_witness_reachability {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) :
    let N := witnessSVXNFA n hn φ hφ
    IsUnit (N.transMatrix BinSym.a).det ∧
    IsUnit (N.transMatrix BinSym.b).det ∧
    (∀ S : Finset (Fin n), ReachableState N.toXNFA S ↔ Odd S.card) ∧
    (Finset.univ.filter (fun S : Finset (Fin n) => Odd S.card)).card = 2 ^ (n - 1) := by
  intro N
  have hA_monic := witnessPolyA_monic hφ.monic
  have hA_deg := witnessPolyA_natDegree (by omega) hφ.monic hφ.natDegree_eq
  have hB := witnessPolyB_monic_and_deg (by omega) hφ.natDegree_eq
  have hMA : N.transMatrix BinSym.a = companionMatrix n (witnessPolyA φ) :=
    witnessSVXNFA_transMatrix hn hφ BinSym.a
  have hMB : N.transMatrix BinSym.b = companionMatrix n (witnessPolyB n φ) :=
    witnessSVXNFA_transMatrix hn hφ BinSym.b
  have hodd_eval : ∀ w : List BinSym, Odd (N.evalSubset w).card := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      have h0 : N.evalSubset [] = ({⟨0, by omega⟩} : Finset (Fin n)) := rfl
      rw [h0]
      simp
    | append_singleton w s ih =>
      have hstep : N.evalSubset (w ++ [s]) =
          vecState (stateVec (N.evalSubset w) ᵥ* companionMatrix n (witnessPoly n φ s)) := by
        apply (stateVecEquiv n).injective
        change stateVec (N.evalSubset (w ++ [s])) = stateVec (vecState _)
        rw [N.stateVec_evalSubset, stateVec_vecState, SVXNFA.wordMatrix, XNFA.wordMatrix_append,
          ← Matrix.vecMul_vecMul]
        have h1 : XNFA.wordMatrix N.transMatrix [s] = N.transMatrix s := by simp
        rw [h1, witnessSVXNFA_transMatrix hn hφ s, N.stateVec_evalSubset, SVXNFA.wordMatrix]
      rw [hstep]
      cases s with
      | a =>
        exact odd_card_vecState_vecMul_companion (by omega) hA_monic hA_deg
          (X_add_one_dvd_witnessPolyA φ) ih
      | b =>
        exact odd_card_vecState_vecMul_companion (by omega) hB.1 hB.2
          (witnessPolyB_dvd_and_coeff_zero hn hφ).1 ih
  refine ⟨?_, ?_, fun S => ?_, ?_⟩
  · rw [hMA, companionMatrix_isUnit_det_iff hA_monic hA_deg]
    exact witnessPolyA_coeff_zero hn hφ
  · rw [hMB, companionMatrix_isUnit_det_iff hB.1 hB.2]
    exact (witnessPolyB_dvd_and_coeff_zero hn hφ).2
  · constructor
    · rintro ⟨w, rfl⟩
      exact hodd_eval w
    · intro hSodd
      by_cases hSd : S = dPhiSet n φ
      · rw [hSd]
        exact ⟨List.replicate n BinSym.b, witnessSVXNFA_eval_bn hn hφ⟩
      · obtain ⟨k, _, hk⟩ := (mvz17_theorem2_a_cycle hn hφ).2.2.2 S hSodd hSd
        refine ⟨List.replicate k BinSym.a, ?_⟩
        apply (stateVecEquiv n).injective
        change stateVec (N.evalSubset (List.replicate k BinSym.a)) = stateVec S
        rw [N.stateVec_evalSubset, SVXNFA.wordMatrix, XNFA.wordMatrix_replicate, hMA]
        have hstart : N.start = ({⟨0, by omega⟩} : Finset (Fin n)) := rfl
        rw [hstart, ← hk, stateVec_vecState]
  · have hfilt : (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).card =
        Fintype.card { T : Finset (Fin n) // Odd T.card } := by
      rw [Fintype.card_subtype]
    rw [hfilt, card_odd_finset_eq (by omega)]

/-! ### `n = 2` Primitive-Polynomial Refutation & Example 2 Missing `b`-2-Cycle -/

/-- `X + 1` is the unique degree-1 primitive polynomial over `ZMod 2`. -/
theorem isPrimitivePoly_one_eq {φ : (ZMod 2)[X]} (hφ : IsPrimitivePoly 1 φ) :
    φ = X + 1 := by
  have hc1 : φ.coeff 1 = 1 := by
    rw [← hφ.natDegree_eq]
    exact hφ.monic.leadingCoeff
  have hdeg_le : ∀ k : ℕ, 2 ≤ k → φ.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hφ.natDegree_eq]; omega)
  rcases zmod2_eq_zero_or_one (φ.coeff 0) with hc0 | hc0
  · exfalso
    have hX : φ = X := by
      ext k
      cases k with
      | zero => simp [hc0]
      | succ k =>
        cases k with
        | zero => simp [hc1]
        | succ k => simp [hdeg_le (k + 2) (by omega), coeff_X]
    have hdvd : (X : (ZMod 2)[X]) ∣ X + 1 := by
      simpa [hX] using hφ.dvd_pow_add_one
    rcases hdvd with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (0 : ZMod 2)) hq
    simp at hev
  · ext k
    cases k with
    | zero => simp [hc0]
    | succ k =>
      cases k with
      | zero => simp [hc1, coeff_X, coeff_one]
      | succ k => simp [hdeg_le (k + 2) (by omega), coeff_X, coeff_one]

/-- **Refutation of Lemma 4 Construction at `n = 2`:** the unique degree-1 primitive polynomial
`φ(X) = X + 1` has `φ(1) = 0`, so `d_φ = {q_0, q_1}` has EVEN cardinality `2`,
`(X + 1) ∤ c_b(X) = X^2 + X + 1`, reading `b^2` from `{q_0}` reaches the even-size state
`{q_0, q_1}` (violating the SV-condition for `F^a = {q_0}, F^r = {q_1}`), and the reachable
`XDFA` has `3` states rather than `2^{2-1} = 2`. -/
theorem mvz17_e1_n2_primitive_poly_refutation :
    ∀ φ : (ZMod 2)[X], IsPrimitivePoly 1 φ →
      φ = X + 1 ∧
      φ.eval 1 = 0 ∧
      dPhiSet 2 φ = ({0, 1} : Finset (Fin 2)) ∧
      ¬ Odd (dPhiSet 2 φ).card ∧
      ¬ ((X + 1 : (ZMod 2)[X]) ∣ witnessPolyB 2 φ) ∧
      vecState (stateVec ({0} : Finset (Fin 2)) ᵥ* (companionMatrix 2 (witnessPolyB 2 φ)) ^ 2) =
        ({0, 1} : Finset (Fin 2)) ∧
      dotProduct (stateVec ({0, 1} : Finset (Fin 2))) (stateVec ({0} : Finset (Fin 2))) =
        dotProduct (stateVec ({0, 1} : Finset (Fin 2))) (stateVec ({1} : Finset (Fin 2))) := by
  intro φ hφ
  have hX1 : φ = X + 1 := isPrimitivePoly_one_eq hφ
  subst hX1
  have hdphi : dPhiSet 2 (X + 1) = ({0, 1} : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp [dPhiSet, polyToVec, coeff_X, coeff_one]
  have hMB : companionMatrix 2 (witnessPolyB 2 (X + 1)) = !![0, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [companionMatrix, witnessPolyB, coeff_X_pow, coeff_X, coeff_one]
  refine ⟨rfl, by simp [zmod2_add_self], hdphi, ?_, ?_, ?_, by decide⟩
  · rw [hdphi]; decide
  · rw [X_add_one_dvd_iff_eval_one, witnessPolyB]
    simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]
    decide
  · rw [hMB]
    decide

/-- Degree-3 primitive polynomial `φ(X) = X^3 + X + 1` of Example 2 (Section 4). -/
noncomputable def example2Phi : (ZMod 2)[X] := X ^ 3 + X + 1

/-- Kernel-checked proof that `φ(X) = X^3 + X + 1` is a primitive polynomial of degree `3` over
`ZMod 2`. -/
theorem example2Phi_isPrimitive : IsPrimitivePoly 3 example2Phi := by
  have hdeg : example2Phi.natDegree = 3 := by
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ 3 : (ZMod 2)[X]).natDegree := by
      have hX1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
        rw [show (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) by simp [zmod2_poly_sub_eq_add]]
        exact Polynomial.natDegree_X_sub_C (1 : ZMod 2)
      rw [hX1, Polynomial.natDegree_X_pow]
      omega
    rw [show example2Phi = X ^ 3 + (X + 1) by simp [example2Phi, add_assoc],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hmonic : example2Phi.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [example2Phi, coeff_X_pow, coeff_X, coeff_one]
  have hno_root : ∀ r : ZMod 2, example2Phi.eval r ≠ 0 := by
    intro r
    have hcases := zmod2_eq_zero_or_one r
    rcases hcases with rfl | rfl
    · simp [example2Phi]
    · simp only [example2Phi, eval_add, eval_pow, eval_X, eval_one, one_pow]; decide
  have hirr : Irreducible example2Phi := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmonic.ne_zero hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmonic.ne_zero hab
      have hsum : a.natDegree + b.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hno_deg1 : ∀ p : (ZMod 2)[X], p ∣ example2Phi → p.natDegree ≠ 1 := by
        intro p hp hp1
        have hp_lc : p.coeff 1 = 1 := by
          have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
            intro h0; rw [h0] at hp1; simp at hp1)
          rw [Polynomial.leadingCoeff, hp1] at hne
          exact (zmod2_eq_one_iff_ne_zero _).mpr hne
        let c0 : ZMod 2 := p.coeff 0
        have hp_eq : p = X + C c0 := by
          ext k
          cases k with
          | zero => simp [c0]
          | succ k =>
            cases k with
            | zero => simp [hp_lc]
            | succ k =>
              have h0 : p.coeff (k + 2) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [h0, coeff_X]
        rcases hp with ⟨q, hq⟩
        have hroot : example2Phi.eval c0 = 0 := by
          rw [hq, eval_mul, hp_eq, eval_add, eval_X, eval_C, zmod2_add_self, zero_mul]
        exact hno_root c0 hroot
      by_cases ha : a.natDegree = 0
      · left
        have hne : a.coeff 0 ≠ 0 := by
          intro h0; apply ha0; rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, (zmod2_eq_one_iff_ne_zero _).mpr hne, map_one]
        exact isUnit_one
      · by_cases hb : b.natDegree = 0
        · right
          have hne : b.coeff 0 ≠ 0 := by
            intro h0; apply hb0; rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, (zmod2_eq_one_iff_ne_zero _).mpr hne,
            map_one]
          exact isUnit_one
        · have : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
          rcases this with h1 | h1
          · exact absurd h1 (hno_deg1 a ⟨b, hab⟩)
          · exact absurd h1 (hno_deg1 b ⟨a, by rw [mul_comm]; exact hab⟩)
  have hdvd7 : example2Phi ∣ X ^ 7 + 1 := by
    refine ⟨X ^ 4 + X ^ 2 + X + 1, ?_⟩
    ext k
    have hcalc : example2Phi * (X ^ 4 + X ^ 2 + X + 1) =
        X ^ 7 + (1 + 1) * X ^ 5 + (1 + 1) * X ^ 4 + (1 + 1) * X ^ 3 +
        (1 + 1) * X ^ 2 + (1 + 1) * X + 1 := by
      unfold example2Phi; ring
    rw [hcalc]
    have h2 : (1 + 1 : (ZMod 2)[X]) = 0 := zmod2_poly_add_self 1
    rw [h2]
    simp
  have hnot_dvd : ∀ k : ℕ, 0 < k → k < 7 → ¬ (example2Phi ∣ X ^ k + 1) := by
    intro k hkpos hklt hdvd
    -- Evaluate modulo `example2Phi` via `companionMatrix 3 example2Phi`: `X^k %ₘ φ = 1` iff
    -- `e_0 · M_φ^k = e_0`.
    have hmod : (X ^ k : (ZMod 2)[X]) %ₘ example2Phi = 1 := by
      rcases hdvd with ⟨q, hq⟩
      have hdecomp : 1 + example2Phi * q = X ^ k := by
        rw [← hq, add_comm (X ^ k), ← add_assoc, zmod2_poly_add_self, zero_add]
      have h1deg : (1 : (ZMod 2)[X]).degree < example2Phi.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
        exact Nat.cast_pos.mpr (by omega)
      exact (Polynomial.div_modByMonic_unique (f := X ^ k) q 1 hmonic ⟨hdecomp, h1deg⟩).2
    have hvec : stateVec ({0} : Finset (Fin 3)) ᵥ* (companionMatrix 3 example2Phi) ^ k =
        stateVec ({0} : Finset (Fin 3)) := by
      apply vecToPoly_injective
      have h0 : ({0} : Finset (Fin 3)) = ({⟨0, by omega⟩} : Finset (Fin 3)) := rfl
      rw [h0, mvz17_lemma1_start_q0_pow (by omega) hmonic hdeg, hmod,
        vecToPoly_stateVec_singleton, pow_zero]
    have hM3 : companionMatrix 3 example2Phi = !![0, 1, 0; 0, 0, 1; 1, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [companionMatrix, example2Phi, coeff_X_pow, coeff_X, coeff_one]
    rw [hM3] at hvec
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd hvec (by decide)
  exact ⟨hmonic, hdeg, hirr, by simpa using hdvd7, by simpa using hnot_dvd⟩

/-- Transition matrix `M_a` of Example 2 (`c_a = X^4 + X^3 + X^2 + 1`). -/
noncomputable def example2MA : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  companionMatrix 4 (witnessPolyA example2Phi)

/-- Transition matrix `M_b` of Example 2 (`c_b = X^4 + X^3 + X + 1`). -/
noncomputable def example2MB : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  companionMatrix 4 (witnessPolyB 4 example2Phi)

/-- **Example 2 & Figure 11 Missing `b`-2-Cycle Verification:**
for Example 2 (`n = 4`, `φ = X^3 + X + 1`), verifies:
1. `M_a` and `M_b` match Figures 8 and 9 of Marais–van Zijl (2017),
2. `L_4^1` accepts `a^j` (`0 ≤ j < 7`) iff `j ∈ {0, 4, 5}`,
3. `b^4` reaches `d_φ = {q_0, q_1, q_3}` which is fixed by `a` and accepted (`L_4^2 = b^4 a^*`),
4. The `b`-transition forms a 2-cycle `{q_0, q_1, q_2} ↔ {q_1, q_2, q_3}`, confirming the two
   `b`-edges omitted in Figure 11 of the published paper. -/
theorem mvz17_e4_example2_and_missing_b_two_cycle :
    example2MA = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 1, 1] ∧
    example2MB = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 0, 1] ∧
    (∀ j : Fin 7,
      ((stateVec ({0} : Finset (Fin 4)) ᵥ* example2MA ^ j.val) 0 = 1) ↔
        j.val ∈ ({0, 4, 5} : Finset ℕ)) ∧
    vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example2MB ^ 4) = {0, 1, 3} ∧
    vecState (stateVec ({0, 1, 3} : Finset (Fin 4)) ᵥ* example2MA) = {0, 1, 3} ∧
    vecState (stateVec ({0, 1, 2} : Finset (Fin 4)) ᵥ* example2MB) = {1, 2, 3} ∧
    vecState (stateVec ({1, 2, 3} : Finset (Fin 4)) ᵥ* example2MB) = {0, 1, 2} := by
  have hCA : witnessPolyA example2Phi = X ^ 4 + X ^ 3 + X ^ 2 + 1 := by
    have hcalc : witnessPolyA example2Phi = X ^ 4 + X ^ 3 + X ^ 2 + (1 + 1) * X + 1 := by
      unfold witnessPolyA example2Phi; ring
    rw [hcalc, zmod2_poly_add_self, zero_mul, add_zero]
  have hMA : example2MA = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example2MA, hCA, companionMatrix, coeff_X_pow, coeff_one]
  have hMB : example2MB = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example2MB, witnessPolyB, example2Phi, companionMatrix, coeff_X_pow, coeff_X, coeff_one]
  refine ⟨hMA, hMB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMA]; decide
  · rw [hMB]; decide
  · rw [hMA]; decide
  · rw [hMB]; decide
  · rw [hMB]; decide

end PNP.MVZ17PrimitivePolyOrbitCore
