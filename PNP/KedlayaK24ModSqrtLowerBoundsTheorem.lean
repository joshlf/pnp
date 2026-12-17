/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KedlayaK24ZeroGapDerivativeCore
import PNP.Smol93HilbertDimensionCore

/-!
# Kedlaya–Kopparty (CCC 2024) Modular Square-Root Degree Lower Bounds (`Theorems 1, 2, 6`)

This module proves the sharp univariate degree lower bounds for polynomials computing modular
square roots over prime fields `F_p` from Kiran S. Kedlaya and Swastik Kopparty, *"On the
Degree of Polynomials Computing Square Roots Mod p"*, *39th Computational Complexity Conference
(CCC 2024)*, LIPIcs Vol. 300, Art. 25, pp. 25:1–25:14, `doi:10.4230/LIPIcs.CCC.2024.25`:

1. **Multiplicative Subgroups, Nonzero Squares & Vanishing Polynomials (`Section 1`):**
   - Defines `subgroupRoots p m := {a : ZMod p | a ^ m = 1}` and proves via cyclicity of
     `(ZMod p)ˣ` that `card (subgroupRoots p m) = m`, `∏ a ∈ subgroupRoots p m, (X - C a) =
     X ^ m - 1`, and `(X ^ m - 1) ∣ P` whenever `P` vanishes on `subgroupRoots p m`.
   - Proves `nonzeroSquares p = subgroupRoots p ((p - 1) / 2)` for every odd prime `p`.

2. **Elementary Bounds & Constant-Polynomial Boundary Analysis (`Section 2`):**
   - Defines `ComputesModSqrt p f`, `sqrtErrorSet p f`, and `ComputesModSqrtWithError p f e`.
   - Proves the sharp elementary bound `(p - 1) / 2 ≤ max (2 * f.natDegree) 1 + e`
     (`modSqrt_elementary_bound_with_error`) and explicitly refutes the unguarded `2 * d` form
     at `d = 0` (`f(X) = 1`) for every odd prime `p ≥ 5` (`refute_raw_two_d_elementary_bound`).
   - Proves the sharp `p ≡ 3 (mod 4)` lower bound `(p + 1) / 4 ≤ f.natDegree`.

3. **Sharp `p ≡ 1 (mod 4)` & Berlekamp–Welch Robust Lower Bounds (`Section 3`, `Theorems 1 & 2`):**
   - Proves `theorem2_robust_modSqrt_disj` and `theorem2_robust_modSqrt_piecewise` via the
     Berlekamp–Welch error locator `E(X) = ∏_{u ∈ U} (X - u)` and `Lemma 5`, with explicit
     `2 * (d + e) ≥ p` and `2 * e + 1 ≥ p` branch splits.
   - Derives `theorem1_uniform_mod_four_eq_one` (for all `p ≡ 1 (mod 4)`),
     `theorem1_modSqrt_degree_ge_third` (`3 * f.natDegree ≥ p - 1` for all `p ≡ 1 (mod 4)` with
     `p ≥ 13`), the exact polynomial-identity dichotomy (`f ^ 2 = X ^ ((p + 1) / 2)` for
     `3 * deg(f) < p - 1`), and the `p = 5` counterexample `f(X) = 2 * X - 1` (`deg = 1 < 4/3`).

4. **Multiplicative Subgroup Dichotomy (`Section 4`, `Theorem 6`):**
   - Proves `theorem6_subgroup_dichotomy`: on any subgroup `G` of size `m ≤ (p - 1) / 2`, if
     `3 * deg(C) ≤ m` and `f(a)^2 = C(a)` on `G`, then `f^2 = C`, `f^2 = C * X^m`, or
     `3 * deg(f) ≥ 2 * m`.
   - Proves tightness via the cube-root family `X ^ (2m/3) + X ^ (m/3) - 1/2` and concrete
     `p = 7, m = 3` witness `f(X) = X ^ 2 + X + 3`, alongside a domain-size comparison bridge
     to `PNP.Smol93HilbertDimensionCore`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KedlayaK24ModSqrtLowerBoundsTheorem

open Polynomial
open PNP.KedlayaK24ZeroGapDerivativeCore
open scoped BigOperators

/-! ## Section 1: Multiplicative Subgroups, Nonzero Squares & Vanishing Polynomials -/

section SubgroupVanishing

/-- The finite set of `m`-th roots of unity `{a : ZMod p | a ^ m = 1}` in `ZMod p`. -/
def subgroupRoots (p m : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun a : ZMod p => a ^ m = 1

/-- Membership characterization for `subgroupRoots p m`. -/
theorem mem_subgroupRoots {p m : ℕ} [NeZero p] {a : ZMod p} :
    a ∈ subgroupRoots p m ↔ a ^ m = 1 := by
  simp [subgroupRoots]

/-- Every element of `subgroupRoots p m` is nonzero when `1 ≤ m` and `p` is prime. -/
theorem ne_zero_of_mem_subgroupRoots {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) {a : ZMod p}
    (ha : a ∈ subgroupRoots p m) : a ≠ 0 := by
  intro h0
  rw [mem_subgroupRoots, h0, zero_pow (Nat.one_le_iff_ne_zero.mp hm)] at ha
  exact zero_ne_one ha

/-- Every element of `subgroupRoots p m` is a root of `X ^ m - 1`. -/
theorem eval_X_pow_sub_one_of_mem_subgroupRoots {p m : ℕ} [NeZero p] {a : ZMod p}
    (ha : a ∈ subgroupRoots p m) :
    ((X ^ m - 1 : (ZMod p)[X])).eval a = 0 := by
  rw [mem_subgroupRoots] at ha
  simp [ha]

/-- Any polynomial `P : F[X]` vanishing on a finite set `S : Finset F` is divisible by
`∏ a ∈ S, (X - C a)`. -/
theorem prod_X_sub_C_dvd_of_eval_zero {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (P : F[X]) (hzero : ∀ a ∈ S, P.eval a = 0) :
    (∏ a ∈ S, (X - C a)) ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hPa : P.eval a = 0 := hzero a (Finset.mem_insert_self a s)
    rcases dvd_iff_isRoot.mpr hPa with ⟨Q, hQ⟩
    have hQs : ∀ b ∈ s, Q.eval b = 0 := by
      intro b hbs
      have hPb : P.eval b = 0 := hzero b (Finset.mem_insert_of_mem hbs)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hPb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (heq ▸ hbs))
      exact (mul_eq_zero.mp hPb).resolve_left hba
    rcases ih Q hQs with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rw [hQ, hR]
    ring

/-- The product `∏ a ∈ S, (X - C a)` is monic. -/
theorem monic_prod_X_sub_C {F : Type*} [CommRing F] (S : Finset F) :
    (∏ a ∈ S, (X - C a)).Monic :=
  monic_prod_of_monic S _ fun a _ => monic_X_sub_C a

/-- The degree of `∏ a ∈ S, (X - C a)` equals `S.card` over any field. -/
theorem natDegree_prod_X_sub_C {F : Type*} [Field F] [DecidableEq F] (S : Finset F) :
    (∏ a ∈ S, (X - C a)).natDegree = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (X - C a : F[X]) ≠ 0 := (monic_X_sub_C a).ne_zero
    have h2 : (∏ x ∈ s, (X - C x)) ≠ 0 := (monic_prod_X_sub_C s).ne_zero
    rw [natDegree_mul h1 h2, natDegree_X_sub_C, ih, add_comm]

/-- A nonzero polynomial `P : F[X]` vanishes on at most `P.natDegree` points of any `Finset F`. -/
theorem card_filter_eval_eq_zero_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {P : F[X]} (hP : P ≠ 0) :
    (S.filter fun a => P.eval a = 0).card ≤ P.natDegree := by
  let Z := S.filter fun a => P.eval a = 0
  have hdvd : (∏ a ∈ Z, (X - C a)) ∣ P :=
    prod_X_sub_C_dvd_of_eval_zero Z P fun a ha => (Finset.mem_filter.mp ha).2
  have hle := natDegree_le_of_dvd hdvd hP
  rwa [natDegree_prod_X_sub_C] at hle

/-- The polynomial `X ^ m - 1` is monic of degree `m` whenever `1 ≤ m` over a field. -/
theorem monic_X_pow_sub_one {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    (X ^ m - 1 : F[X]).Monic := by
  have hlt : (1 : F[X]).degree < (X ^ m : F[X]).degree := by
    rw [degree_one, degree_X_pow]
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  exact (monic_X_pow m).sub_of_left hlt

/-- The `natDegree` of `X ^ m - 1` is `m` whenever `1 ≤ m` over a field. -/
theorem natDegree_X_pow_sub_one {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    (X ^ m - 1 : F[X]).natDegree = m := by
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow m
  · rw [natDegree_neg, natDegree_one, natDegree_X_pow]; omega

/-- For prime `p`, `1 ≤ m`, and `m ∣ p - 1`, `subgroupRoots p m` has exact cardinality `m`. -/
theorem card_subgroupRoots {p m : ℕ} [hp : Fact p.Prime] (hm1 : 1 ≤ m) (hmdvd : m ∣ p - 1) :
    (subgroupRoots p m).card = m := by
  have hle : (subgroupRoots p m).card ≤ m := by
    have hPne : (X ^ m - 1 : (ZMod p)[X]) ≠ 0 := (monic_X_pow_sub_one hm1).ne_zero
    have hsub : subgroupRoots p m ⊆
        Finset.univ.filter (fun a : ZMod p => (X ^ m - 1 : (ZMod p)[X]).eval a = 0) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, eval_X_pow_sub_one_of_mem_subgroupRoots ha⟩
    calc
      (subgroupRoots p m).card
          ≤ (Finset.univ.filter fun a : ZMod p => (X ^ m - 1 : (ZMod p)[X]).eval a = 0).card :=
        Finset.card_le_card hsub
      _ ≤ (X ^ m - 1 : (ZMod p)[X]).natDegree :=
        card_filter_eval_eq_zero_le_natDegree Finset.univ hPne
      _ = m := natDegree_X_pow_sub_one hm1
  have hge : m ≤ (subgroupRoots p m).card := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
    rcases hmdvd with ⟨q, hq⟩
    have hp2 : 2 ≤ p := hp.out.two_le
    have hqpos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    let φ : Fin m → ZMod p := fun i => ((g ^ (i.val * q) : (ZMod p)ˣ) : ZMod p)
    have hφ_mem : ∀ i : Fin m, φ i ∈ subgroupRoots p m := by
      intro i
      rw [mem_subgroupRoots]
      dsimp only [φ]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
      have hexp : i.val * q * m = (p - 1) * i.val := by rw [hq]; ring
      rw [hexp, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, Units.val_one]
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hu : g ^ (i.val * q) = g ^ (j.val * q) := Units.ext hij
      have hdiff : ∀ a b : Fin m, a.val ≤ b.val → g ^ (a.val * q) = g ^ (b.val * q) → a = b := by
        intro a b hab heq
        have h1 : g ^ ((b.val - a.val) * q) = 1 := by
          have hmul : g ^ (a.val * q) * g ^ ((b.val - a.val) * q) = g ^ (a.val * q) * 1 := by
            rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hab, mul_one, heq]
          exact mul_left_cancel hmul
        have hdvd_ord : p - 1 ∣ (b.val - a.val) * q := by
          rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
        rw [hq] at hdvd_ord
        have hdvd_m : m ∣ (b.val - a.val) :=
          (Nat.mul_dvd_mul_iff_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hqpos)).mp hdvd_ord
        have hsub0 : b.val - a.val = 0 := by
          by_contra hne
          have hle_m := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_m
          have hblt := b.isLt
          omega
        exact Fin.ext (by omega)
      by_cases hab : i.val ≤ j.val
      · exact hdiff i j hab hu
      · exact (hdiff j i (Nat.le_of_not_ge hab) hu.symm).symm
    have himg : Finset.univ.image φ ⊆ subgroupRoots p m := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hφ_mem i
    calc
      m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (subgroupRoots p m).card := Finset.card_le_card himg
  omega

/-- Exact factorization of `X ^ m - 1` over `ZMod p` when `1 ≤ m` and `m ∣ p - 1`:
`∏ a ∈ subgroupRoots p m, (X - C a) = X ^ m - 1`. -/
theorem prod_X_sub_C_subgroupRoots {p m : ℕ} [Fact p.Prime] (hm1 : 1 ≤ m) (hmdvd : m ∣ p - 1) :
    (∏ a ∈ subgroupRoots p m, (X - C a)) = (X ^ m - 1 : (ZMod p)[X]) := by
  let Q : (ZMod p)[X] := ∏ a ∈ subgroupRoots p m, (X - C a)
  have hdvd : Q ∣ (X ^ m - 1 : (ZMod p)[X]) :=
    prod_X_sub_C_dvd_of_eval_zero (subgroupRoots p m) (X ^ m - 1) fun a ha =>
      eval_X_pow_sub_one_of_mem_subgroupRoots ha
  rcases hdvd with ⟨R, hR⟩
  have hQmon : Q.Monic := monic_prod_X_sub_C (subgroupRoots p m)
  have hPmon : (X ^ m - 1 : (ZMod p)[X]).Monic := monic_X_pow_sub_one hm1
  have hQdeg : Q.natDegree = m := by
    dsimp only [Q]; rw [natDegree_prod_X_sub_C, card_subgroupRoots hm1 hmdvd]
  have hPdeg : (X ^ m - 1 : (ZMod p)[X]).natDegree = m := natDegree_X_pow_sub_one hm1
  have hRne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hPmon.ne_zero hR
  have hRdeg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [hPdeg, natDegree_mul hQmon.ne_zero hRne, hQdeg] at hdeg
    omega
  have hRC : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero hRdeg
  have hRlc : R.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [hPmon.leadingCoeff, leadingCoeff_mul, hQmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR1 : R = 1 := by
    rw [hRC, leadingCoeff_C] at hRlc
    rw [hRC, hRlc, map_one]
  rw [hR, hR1, mul_one]

/-- Vanishing criterion on `subgroupRoots p m`: if `P : (ZMod p)[X]` vanishes at every element
of `subgroupRoots p m`, then `(X ^ m - 1) ∣ P`. -/
theorem X_pow_sub_one_dvd_of_eval_zero_on_subgroupRoots {p m : ℕ} [Fact p.Prime]
    (hm1 : 1 ≤ m) (hmdvd : m ∣ p - 1) {P : (ZMod p)[X]}
    (hzero : ∀ a ∈ subgroupRoots p m, P.eval a = 0) :
    (X ^ m - 1 : (ZMod p)[X]) ∣ P := by
  rw [← prod_X_sub_C_subgroupRoots hm1 hmdvd]
  exact prod_X_sub_C_dvd_of_eval_zero (subgroupRoots p m) P hzero

/-- The set of nonzero quadratic residues (nonzero perfect squares) in `ZMod p`. -/
def nonzeroSquares (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ IsSquare a

/-- For every odd prime `p`, `2 ∣ p - 1` and `1 ≤ (p - 1) / 2`. -/
theorem half_pred_prime_props {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (p - 1) / 2 ∧ (p - 1) / 2 ∣ p - 1 ∧ 2 * ((p - 1) / 2) = p - 1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h1
    · exact absurd h2 hp2
    · exact h1
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  refine ⟨by omega, ⟨2, by omega⟩, h2m⟩

/-- For every odd prime `p`, `nonzeroSquares p = subgroupRoots p ((p - 1) / 2)`. -/
theorem nonzeroSquares_eq_subgroupRoots {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    nonzeroSquares p = subgroupRoots p ((p - 1) / 2) := by
  rcases half_pred_prime_props hp.out hp2 with ⟨hm1, hmdvd, h2m⟩
  have hsub : nonzeroSquares p ⊆ subgroupRoots p ((p - 1) / 2) := by
    intro a ha
    rw [nonzeroSquares, Finset.mem_filter] at ha
    rcases ha.2 with ⟨ha0, ⟨x, hxa⟩⟩
    have hx0 : x ≠ 0 := by
      intro hx; apply ha0; rw [hxa, hx, mul_zero]
    rw [mem_subgroupRoots, hxa, ← sq, ← pow_mul, h2m]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hge : (p - 1) / 2 ≤ (nonzeroSquares p).card := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
    let m := (p - 1) / 2
    let φ : Fin m → ZMod p := fun i => ((g ^ (2 * i.val) : (ZMod p)ˣ) : ZMod p)
    have hφ_mem : ∀ i : Fin m, φ i ∈ nonzeroSquares p := by
      intro i
      rw [nonzeroSquares, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Units.ne_zero _, ?_⟩
      refine ⟨((g ^ i.val : (ZMod p)ˣ) : ZMod p), ?_⟩
      dsimp only [φ]
      rw [← Units.val_mul, ← pow_add, two_mul]
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hu : g ^ (2 * i.val) = g ^ (2 * j.val) := Units.ext hij
      have hdiff : ∀ a b : Fin m, a.val ≤ b.val → g ^ (2 * a.val) = g ^ (2 * b.val) → a = b := by
        intro a b hab heq
        have h1 : g ^ (2 * (b.val - a.val)) = 1 := by
          have hmul : g ^ (2 * a.val) * g ^ (2 * (b.val - a.val)) = g ^ (2 * a.val) * 1 := by
            rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hab, mul_one, heq]
          exact mul_left_cancel hmul
        have hdvd_ord : p - 1 ∣ 2 * (b.val - a.val) := by
          rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
        have hlt : 2 * (b.val - a.val) < p - 1 := by
          have hblt := b.isLt; omega
        have hsub0 : 2 * (b.val - a.val) = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_ord
          omega
        exact Fin.ext (by omega)
      by_cases hab : i.val ≤ j.val
      · exact hdiff i j hab hu
      · exact (hdiff j i (Nat.le_of_not_ge hab) hu.symm).symm
    have himg : Finset.univ.image φ ⊆ nonzeroSquares p := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hφ_mem i
    calc
      m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (nonzeroSquares p).card := Finset.card_le_card himg
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_subgroupRoots hm1 hmdvd]; exact hge)

/-- Cardinality of `nonzeroSquares p` is `(p - 1) / 2` for every odd prime `p`. -/
theorem card_nonzeroSquares {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (nonzeroSquares p).card = (p - 1) / 2 := by
  rcases half_pred_prime_props hp.out hp2 with ⟨hm1, hmdvd, _⟩
  rw [nonzeroSquares_eq_subgroupRoots hp2, card_subgroupRoots hm1 hmdvd]

/-- Euler's criterion: for odd prime `p`, `a ∈ nonzeroSquares p ↔ a ^ ((p - 1) / 2) = 1`. -/
theorem mem_nonzeroSquares_iff_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p} :
    a ∈ nonzeroSquares p ↔ a ^ ((p - 1) / 2) = 1 := by
  rw [nonzeroSquares_eq_subgroupRoots hp2, mem_subgroupRoots]

/-- Vanishing criterion on nonzero squares: if `P : (ZMod p)[X]` vanishes on `nonzeroSquares p`,
then `(X ^ ((p - 1) / 2) - 1) ∣ P`. -/
theorem X_pow_half_sub_one_dvd_of_eval_zero_on_squares {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {P : (ZMod p)[X]} (hzero : ∀ a ∈ nonzeroSquares p, P.eval a = 0) :
    (X ^ ((p - 1) / 2) - 1 : (ZMod p)[X]) ∣ P := by
  rcases half_pred_prime_props hp.out hp2 with ⟨hm1, hmdvd, _⟩
  apply X_pow_sub_one_dvd_of_eval_zero_on_subgroupRoots hm1 hmdvd
  intro a ha
  exact hzero a ((nonzeroSquares_eq_subgroupRoots hp2).symm ▸ ha)

end SubgroupVanishing

/-! ## Section 2: Square-Root Predicates, Elementary Bounds & Constant-Degree Refutation -/

section ElementaryBounds

/-- Predicate stating that `f : (ZMod p)[X]` computes square roots on all nonzero squares in
`ZMod p`: `f(a)^2 = a` for every `a ∈ nonzeroSquares p`. -/
def ComputesModSqrt (p : ℕ) [NeZero p] (f : (ZMod p)[X]) : Prop :=
  ∀ a ∈ nonzeroSquares p, f.eval a ^ 2 = a

/-- The subset of nonzero squares in `ZMod p` where `f` fails to compute a square root. -/
def sqrtErrorSet (p : ℕ) [NeZero p] (f : (ZMod p)[X]) : Finset (ZMod p) :=
  (nonzeroSquares p).filter fun a => f.eval a ^ 2 ≠ a

/-- Predicate stating that `f : (ZMod p)[X]` computes square roots with at most `e` errors on
nonzero squares in `ZMod p`. -/
def ComputesModSqrtWithError (p : ℕ) [NeZero p] (f : (ZMod p)[X]) (e : ℕ) : Prop :=
  (sqrtErrorSet p f).card ≤ e

/-- Exact equivalence between error-free square-root computation and `0`-error computation. -/
theorem computesModSqrt_iff_error_zero {p : ℕ} [NeZero p] {f : (ZMod p)[X]} :
    ComputesModSqrt p f ↔ ComputesModSqrtWithError p f 0 := by
  unfold ComputesModSqrt ComputesModSqrtWithError sqrtErrorSet
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h a ha; exact not_not.mpr (h a ha)
  · intro h a ha; exact not_not.mp (h ha)

/-- For any polynomial `f : F[X]` over a field `F`, `f ^ 2 - X ≠ 0` (since `2 * deg(f) ≠ 1`). -/
theorem sq_sub_X_ne_zero {F : Type*} [Field F] (f : F[X]) : f ^ 2 - X ≠ 0 := by
  intro h0
  have heq : f ^ 2 = X := sub_eq_zero.mp h0
  have hdeg := congrArg Polynomial.natDegree heq
  rw [natDegree_pow, natDegree_X] at hdeg
  omega

/-- For any odd prime `p` with `p % 4 = 1`, `f ^ 2 ≠ X ^ ((p + 1) / 2)` in `(ZMod p)[X]`
(because `(p + 1) / 2` is odd while `natDegree (f ^ 2)` is even). -/
theorem sq_ne_X_pow_half_succ_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (f : (ZMod p)[X]) : f ^ 2 ≠ X ^ ((p + 1) / 2) := by
  intro heq
  have hdeg := congrArg Polynomial.natDegree heq
  rw [natDegree_pow, natDegree_X_pow] at hdeg
  omega

/-- Sharp elementary degree lower bound with errors (repaired for `d = 0`):
for any odd prime `p` and `f` computing square roots with at most `e` errors,
`(p - 1) / 2 ≤ max (2 * f.natDegree) 1 + e`. -/
theorem modSqrt_elementary_bound_with_error {p e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {f : (ZMod p)[X]} (herr : ComputesModSqrtWithError p f e) :
    (p - 1) / 2 ≤ max (2 * f.natDegree) 1 + e := by
  let P : (ZMod p)[X] := f ^ 2 - X
  have hPne : P ≠ 0 := sq_sub_X_ne_zero f
  have hPdeg : P.natDegree ≤ max (2 * f.natDegree) 1 := by
    dsimp only [P]
    calc
      (f ^ 2 - X).natDegree ≤ max (f ^ 2).natDegree X.natDegree := natDegree_sub_le _ _
      _ = max (2 * f.natDegree) 1 := by rw [natDegree_pow, natDegree_X]
  let S := nonzeroSquares p
  let Z := S.filter fun a => P.eval a = 0
  let U := sqrtErrorSet p f
  have hpart : S.card = Z.card + U.card := by
    have hdisj : Disjoint Z U := by
      refine Finset.disjoint_filter.mpr fun a _ hZ hU => ?_
      apply hU
      dsimp only [P] at hZ
      rw [eval_sub, eval_pow, eval_X, sub_eq_zero] at hZ
      exact hZ
    have hunion : Z ∪ U = S := by
      ext a
      simp only [Z, U, sqrtErrorSet, P, Finset.mem_union, Finset.mem_filter, eval_sub, eval_pow,
        eval_X, sub_eq_zero]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha
        by_cases heq : f.eval a ^ 2 = a
        · exact Or.inl ⟨ha, heq⟩
        · exact Or.inr ⟨ha, heq⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hZle : Z.card ≤ P.natDegree := card_filter_eval_eq_zero_le_natDegree S hPne
  have hScard : S.card = (p - 1) / 2 := card_nonzeroSquares hp2
  have hUle : U.card ≤ e := herr
  omega

/-- For non-constant polynomials (`1 ≤ f.natDegree`), the sharp elementary bound simplifies to
`(p - 1) / 2 ≤ 2 * f.natDegree + e`. -/
theorem modSqrt_elementary_bound_of_pos_deg {p e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {f : (ZMod p)[X]} (hpos : 1 ≤ f.natDegree) (herr : ComputesModSqrtWithError p f e) :
    (p - 1) / 2 ≤ 2 * f.natDegree + e := by
  have h := modSqrt_elementary_bound_with_error hp2 herr
  have hmax : max (2 * f.natDegree) 1 = 2 * f.natDegree := max_eq_left (by omega)
  rwa [hmax] at h

/-- **Refutation of unguarded `2 * d ≥ (p - 1) / 2 - e` at `d = 0` for every odd prime `p ≥ 5`:**
The constant polynomial `f(X) = 1` has `natDegree = 0`, agrees with square root at `a = 1`,
and thus satisfies `ComputesModSqrtWithError p 1 ((p - 1) / 2 - 1)`, yet
`2 * f.natDegree + e = (p - 1) / 2 - 1 < (p - 1) / 2`. -/
theorem refute_raw_two_d_elementary_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let e := (p - 1) / 2 - 1
    ComputesModSqrtWithError p (1 : (ZMod p)[X]) e ∧
    (1 : (ZMod p)[X]).natDegree = 0 ∧
    2 * (1 : (ZMod p)[X]).natDegree + e < (p - 1) / 2 := by
  intro e
  have hp2 : p ≠ 2 := by omega
  have h1mem : (1 : ZMod p) ∈ nonzeroSquares p := by
    rw [mem_nonzeroSquares_iff_pow_eq_one hp2, one_pow]
  have h1notU : (1 : ZMod p) ∉ sqrtErrorSet p (1 : (ZMod p)[X]) := by
    simp [sqrtErrorSet]
  have hsub : sqrtErrorSet p (1 : (ZMod p)[X]) ⊆ (nonzeroSquares p).erase 1 := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨fun h1 => h1notU (h1 ▸ ha), (Finset.mem_filter.mp ha).1⟩
  have hcard : (sqrtErrorSet p (1 : (ZMod p)[X])).card ≤ e := by
    calc
      (sqrtErrorSet p (1 : (ZMod p)[X])).card
          ≤ ((nonzeroSquares p).erase 1).card := Finset.card_le_card hsub
      _ = (nonzeroSquares p).card - 1 := Finset.card_erase_of_mem h1mem
      _ = e := by rw [card_nonzeroSquares hp2]
  refine ⟨hcard, natDegree_one, ?_⟩
  rw [natDegree_one]
  dsimp only [e]
  omega

/-- Sharp `p ≡ 3 (mod 4)` degree lower bound (`p ≥ 7`): every polynomial computing square roots
in `ZMod p` when `p % 4 = 3` and `7 ≤ p` has `natDegree ≥ (p + 1) / 4` (matched by
`X ^ ((p + 1) / 4)`). Note that at `p = 3`, `nonzeroSquares 3 = {1}`, so the constant polynomial
`f(X) = 1` achieves degree `0 < (3 + 1) / 4 = 1`. -/
theorem modSqrt_p_mod_four_eq_three_lower_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp7 : 7 ≤ p) {f : (ZMod p)[X]} (hf : ComputesModSqrt p f) :
    (p + 1) / 4 ≤ f.natDegree := by
  have hp2 : p ≠ 2 := by omega
  have h0 := modSqrt_elementary_bound_with_error hp2 (computesModSqrt_iff_error_zero.mp hf)
  by_cases hd0 : f.natDegree = 0
  · rw [hd0] at h0; omega
  · have hmax : max (2 * f.natDegree) 1 = 2 * f.natDegree := max_eq_left (by omega)
    rw [hmax] at h0
    omega

/-- At `p = 3 ≡ 3 (mod 4)`, `nonzeroSquares 3 = {1}`, so the constant polynomial `1` computes
square roots with degree `0 < (3 + 1) / 4 = 1`. -/
theorem modSqrt_p3_const_witness :
    ComputesModSqrt 3 (1 : (ZMod 3)[X]) ∧ (1 : (ZMod 3)[X]).natDegree = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, natDegree_one⟩
  intro a ha
  rw [mem_nonzeroSquares_iff_pow_eq_one (by decide)] at ha
  have ha1 : a = 1 := by simpa using ha
  simp [ha1]

end ElementaryBounds

/-! ## Section 3: Sharp `p ≡ 1 (mod 4)` & Berlekamp–Welch Robust Bounds (`Theorems 1 & 2`) -/

section Theorems1And2

/-- **Kedlaya–Kopparty Theorem 2 (Unified Berlekamp–Welch Disjunction, All `p ≡ 1 (mod 4)`):**
Let `p` be a prime with `p % 4 = 1`, and suppose `f : (ZMod p)[X]` computes square roots in
`ZMod p` with at most `e` errors. Then either:
- `p - 1 ≤ 3 * (f.natDegree + e)` (Branch 1: `d ≥ (p - 1) / 3 - e`), or
- `p - 1 ≤ 2 * (f.natDegree + 3 * e + 1)` (Branch 2: `d ≥ (p - 1) / 2 - 3 * e - 1`).

Explicitly splits off the trivial `2 * (d + e) ≥ p` and `2 * e + 1 ≥ p` regimes before invoking
`Lemma 5` on `g = E * f` where `E(X) = ∏_{u ∈ U} (X - u)` is the Berlekamp–Welch error locator. -/
theorem theorem2_robust_modSqrt_disj {p e : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    {f : (ZMod p)[X]} (herr : ComputesModSqrtWithError p f e) :
    p - 1 ≤ 3 * (f.natDegree + e) ∨ p - 1 ≤ 2 * (f.natDegree + 3 * e + 1) := by
  let d := f.natDegree
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  -- Explicit precondition splits for `Lemma 5` (`2 * (d + e) < p` and `2 * e + 1 < p`).
  by_cases hbig1 : p ≤ 2 * (d + e)
  · exact Or.inl (by omega)
  by_cases hbig2 : p ≤ 2 * e + 1
  · exact Or.inr (by omega)
  have hde_lt : 2 * (d + e) < p := Nat.lt_of_not_ge hbig1
  have he_lt : 2 * e + 1 < p := Nat.lt_of_not_ge hbig2
  -- Construct the Berlekamp–Welch error-locator polynomial `E(X) = ∏_{u ∈ U} (X - u)`.
  let U : Finset (ZMod p) := sqrtErrorSet p f
  let E : (ZMod p)[X] := ∏ u ∈ U, (X - C u)
  have hEmon : E.Monic := monic_prod_X_sub_C U
  have hEne : E ≠ 0 := hEmon.ne_zero
  have hEdeg : E.natDegree ≤ e := by
    dsimp only [E]; rw [natDegree_prod_X_sub_C]; exact herr
  have hEeval : ∀ u ∈ U, E.eval u = 0 := by
    intro u hu
    dsimp only [E]
    rw [eval_prod]
    exact Finset.prod_eq_zero hu (by simp)
  -- Show `(X ^ m - 1) ∣ E ^ 2 * (f ^ 2 - X)` where `m = (p - 1) / 2`.
  let m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hvanish : ∀ a ∈ nonzeroSquares p, (E ^ 2 * (f ^ 2 - X)).eval a = 0 := by
    intro a ha
    rw [eval_mul, eval_pow, eval_sub, eval_pow, eval_X]
    by_cases hgood : f.eval a ^ 2 = a
    · rw [hgood, sub_self, mul_zero]
    · have haU : a ∈ U := Finset.mem_filter.mpr ⟨ha, hgood⟩
      rw [hEeval a haU, zero_pow (by decide), zero_mul]
  rcases X_pow_half_sub_one_dvd_of_eval_zero_on_squares hp2 hvanish with ⟨A, hAeq⟩
  -- Rearrange as `g ^ 2 = A * X ^ m + B` with `g = E * f` and `B = E ^ 2 * X - A`.
  let g : (ZMod p)[X] := E * f
  let B : (ZMod p)[X] := E ^ 2 * X - A
  have hg2 : g ^ 2 = A * X ^ m + B := by
    dsimp only [g, B]
    have hAeq' : E ^ 2 * f ^ 2 - E ^ 2 * X = A * (X ^ m - 1) := by
      calc
        E ^ 2 * f ^ 2 - E ^ 2 * X = E ^ 2 * (f ^ 2 - X) := by ring
        _ = (X ^ m - 1) * A := hAeq
        _ = A * (X ^ m - 1) := by ring
    calc
      (E * f) ^ 2 = (E ^ 2 * f ^ 2 - E ^ 2 * X) + E ^ 2 * X := by ring
      _ = A * (X ^ m - 1) + E ^ 2 * X := by rw [hAeq']
      _ = A * X ^ m + (E ^ 2 * X - A) := by ring
  -- Verify `A ≠ 0` and `B ≠ 0`.
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, mul_zero] at hAeq
    have hE2ne : E ^ 2 ≠ 0 := pow_ne_zero 2 hEne
    exact sq_sub_X_ne_zero f ((mul_eq_zero.mp hAeq).resolve_left hE2ne)
  have hBne : B ≠ 0 := by
    intro hB0
    have hA_eq : A = E ^ 2 * X := (sub_eq_zero.mp hB0).symm
    have hfg : E ^ 2 * f ^ 2 = E ^ 2 * X ^ ((p + 1) / 2) := by
      have hm_succ : m + 1 = (p + 1) / 2 := by omega
      calc
        E ^ 2 * f ^ 2 = g ^ 2 := by dsimp only [g]; ring
        _ = A * X ^ m + B := hg2
        _ = (E ^ 2 * X) * X ^ m + 0 := by rw [hA_eq, hB0]
        _ = E ^ 2 * (X ^ m * X) := by ring
        _ = E ^ 2 * X ^ (m + 1) := by rw [← pow_succ]
        _ = E ^ 2 * X ^ ((p + 1) / 2) := by rw [hm_succ]
    have hE2ne : E ^ 2 ≠ 0 := pow_ne_zero 2 hEne
    exact sq_ne_X_pow_half_succ_of_mod_four_eq_one hp4 f (mul_left_cancel₀ hE2ne hfg)
  -- Bound `g.natDegree ≤ d + e` and `B.natDegree ≤ max (2 * e + 1) (2 * (d + e) - m)`.
  have hgdeg : g.natDegree ≤ d + e := by
    dsimp only [g]
    have := natDegree_mul_le (p := E) (q := f)
    omega
  have hE2X_deg : (E ^ 2 * X).natDegree ≤ 2 * e + 1 := by
    have h1 := natDegree_mul_le (p := E ^ 2) (q := X)
    rw [natDegree_pow, natDegree_X] at h1
    omega
  have hAdeg : A.natDegree ≤ max (2 * e + 1) (2 * (d + e) - m) := by
    have hprod_deg : ((X ^ m - 1) * A).natDegree = m + A.natDegree := by
      rw [natDegree_mul (monic_X_pow_sub_one hm1).ne_zero hAne, natDegree_X_pow_sub_one hm1]
    have hlhs_deg : (E ^ 2 * (f ^ 2 - X)).natDegree ≤ max (2 * (d + e)) (2 * e + 1) := by
      have hrew : E ^ 2 * (f ^ 2 - X) = g ^ 2 - E ^ 2 * X := by dsimp only [g]; ring
      rw [hrew]
      calc
        (g ^ 2 - E ^ 2 * X).natDegree
            ≤ max (g ^ 2).natDegree (E ^ 2 * X).natDegree := natDegree_sub_le _ _
        _ ≤ max (2 * (d + e)) (2 * e + 1) := by
          rw [natDegree_pow]; exact max_le_max (by omega) hE2X_deg
    rw [← hAeq] at hprod_deg
    omega
  let b := max (2 * e + 1) (2 * (d + e) - m)
  have hBdeg : B.natDegree ≤ b := by
    dsimp only [B, b]
    exact le_trans (natDegree_sub_le _ _) (max_le (le_trans hE2X_deg (le_max_left _ _)) hAdeg)
  have hbp : b < p := by dsimp only [b]; omega
  -- Apply `Lemma 5` (`t = 2`, `d_g = d + e`, `b`, `ℓ = m`)!
  have hgap : m ≤ (d + e) + b :=
    lemma5_zero_gap_charP (p := p) (t := 2) (d := d + e) (b := b) (ℓ := m)
      (by omega) hg2 hgdeg hBdeg hde_lt hbp hAne hBne
  by_cases hcase : 2 * e + 1 ≤ 2 * (d + e) - m
  · have hb_eq : b = 2 * (d + e) - m := max_eq_right hcase
    rw [hb_eq] at hgap
    exact Or.inl (by omega)
  · have hb_eq : b = 2 * e + 1 := max_eq_left (Nat.le_of_not_ge hcase)
    rw [hb_eq] at hgap
    exact Or.inr (by omega)

/-- **Kedlaya–Kopparty Theorem 2 (Exact Subtraction-Free Piecewise Threshold Form):**
For prime `p ≡ 1 (mod 4)` and `ComputesModSqrtWithError p f e`:
- If `12 * e + 7 ≤ p` (i.e., `e ≤ (p - 7) / 12` without `ℕ` underflow at `p = 5`), then
  `p - 1 ≤ 3 * (f.natDegree + e)`.
- If `p < 12 * e + 7`, then `p - 1 ≤ 2 * (f.natDegree + 3 * e + 1)`. -/
theorem theorem2_robust_modSqrt_piecewise {p e : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {f : (ZMod p)[X]} (herr : ComputesModSqrtWithError p f e) :
    (12 * e + 7 ≤ p → p - 1 ≤ 3 * (f.natDegree + e)) ∧
    (p < 12 * e + 7 → p - 1 ≤ 2 * (f.natDegree + 3 * e + 1)) := by
  have hdisj := theorem2_robust_modSqrt_disj hp4 herr
  constructor
  · intro hle
    rcases hdisj with h1 | h2
    · exact h1
    · omega
  · intro hgt
    rcases hdisj with h1 | h2
    · omega
    · exact h2

/-- **Kedlaya–Kopparty Theorem 1 (Uniform Form Valid for All `p ≡ 1 (mod 4)`, Including `p = 5`):**
Every polynomial `f : (ZMod p)[X]` computing square roots in `ZMod p` for `p % 4 = 1` satisfies
`p - 1 ≤ 3 * f.natDegree ∨ p - 1 ≤ 2 * (f.natDegree + 1)`, equivalently
`min ((p - 1) / 3) ((p - 1) / 2 - 1) ≤ f.natDegree`. -/
theorem theorem1_uniform_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {f : (ZMod p)[X]} (hf : ComputesModSqrt p f) :
    (p - 1 ≤ 3 * f.natDegree ∨ p - 1 ≤ 2 * (f.natDegree + 1)) ∧
    min ((p - 1) / 3) ((p - 1) / 2 - 1) ≤ f.natDegree := by
  have h0 := theorem2_robust_modSqrt_disj hp4 (computesModSqrt_iff_error_zero.mp hf)
  simp only [add_zero, mul_zero] at h0
  refine ⟨h0, ?_⟩
  rcases h0 with h1 | h2
  · exact le_trans (min_le_left _ _) (by omega)
  · exact le_trans (min_le_right _ _) (by omega)

/-- **Kedlaya–Kopparty Theorem 1 (Repaired Sharp `(p - 1) / 3` Bound for `p ≡ 1 (mod 4), p ≥ 13`):**
For every prime `p ≡ 1 (mod 4)` with `p ≥ 13`, any polynomial `f : (ZMod p)[X]` computing square
roots in `ZMod p` satisfies `3 * f.natDegree ≥ p - 1` (hence `f.natDegree ≥ (p - 1) / 3`). -/
theorem theorem1_modSqrt_degree_ge_third {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hp13 : 13 ≤ p)
    {f : (ZMod p)[X]} (hf : ComputesModSqrt p f) :
    p - 1 ≤ 3 * f.natDegree := by
  have h := (theorem2_robust_modSqrt_piecewise hp4 (computesModSqrt_iff_error_zero.mp hf)).1
    (by omega)
  simpa using h

/-- **Counterexample Falsifying Unguarded `Theorem 1` at `p = 5`:**
Over `ZMod 5` (`5 ≡ 1 (mod 4)`), `f(X) = 2 * X - 1` computes square roots on all nonzero squares
`{1, 4}` (`f(1)^2 = 1^2 = 1`, `f(4)^2 = 2^2 = 4`), yet `f.natDegree = 1` and
`3 * f.natDegree = 3 < 4 = 5 - 1`. -/
theorem theorem1_p5_counterexample :
    let f : (ZMod 5)[X] := C 2 * X - 1
    ComputesModSqrt 5 f ∧ f.natDegree = 1 ∧ 3 * f.natDegree < 5 - 1 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hdec : ∀ x : ZMod 5, x ^ 2 = 1 → (2 * x - 1) ^ 2 = x := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro f
  have hdeg : f.natDegree = 1 := by
    dsimp only [f]
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul h2, natDegree_X]
    · rw [natDegree_neg, natDegree_one, natDegree_C_mul h2, natDegree_X]
      omega
  have hcomp : ComputesModSqrt 5 f := by
    intro a ha
    rw [mem_nonzeroSquares_iff_pow_eq_one (by decide)] at ha
    dsimp only [f]
    rw [eval_sub, eval_mul, eval_C, eval_X, eval_one]
    exact hdec a ha
  exact ⟨hcomp, hdeg, by omega⟩

/-- Polynomial-identity dichotomy for arbitrary odd primes `p ≥ 13`: if `f : (ZMod p)[X]`
computes square roots and has `3 * f.natDegree < p - 1`, then `f ^ 2 = X ^ ((p + 1) / 2)` as a
polynomial identity (explaining why `p ≡ 3 (mod 4)` allows degree `(p + 1) / 4` whereas
`p ≡ 1 (mod 4)` forces `3 * deg(f) ≥ p - 1`). -/
theorem modSqrt_lt_third_implies_sq_eq_X_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hp13 : 13 ≤ p) {f : (ZMod p)[X]} (hf : ComputesModSqrt p f)
    (hdeg_lt : 3 * f.natDegree < p - 1) :
    f ^ 2 = X ^ ((p + 1) / 2) := by
  let m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := (half_pred_prime_props hp.out hp2).2.2
  have hm1 : 1 ≤ m := by omega
  have hvanish : ∀ a ∈ nonzeroSquares p, (f ^ 2 - X).eval a = 0 := by
    intro a ha
    rw [eval_sub, eval_pow, eval_X, hf a ha, sub_self]
  rcases X_pow_half_sub_one_dvd_of_eval_zero_on_squares hp2 hvanish with ⟨A, hAeq⟩
  let B : (ZMod p)[X] := X - A
  have hf2 : f ^ 2 = A * X ^ m + B := by
    dsimp only [B]
    have hAeq' : f ^ 2 - X = A * (X ^ m - 1) := by rw [hAeq]; ring
    calc
      f ^ 2 = (f ^ 2 - X) + X := by ring
      _ = A * (X ^ m - 1) + X := by rw [hAeq']
      _ = A * X ^ m + (X - A) := by ring
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, mul_zero] at hAeq
    exact sq_sub_X_ne_zero f hAeq
  by_cases hB0 : B = 0
  · have hAX : A = X := (sub_eq_zero.mp hB0).symm
    have hm_succ : m + 1 = (p + 1) / 2 := by omega
    rw [hf2, hAX, hB0, add_zero, ← pow_succ', hm_succ]
  · exfalso
    have hd_lt : 2 * f.natDegree < p := by omega
    have hAdeg : A.natDegree ≤ max 1 (2 * f.natDegree - m) := by
      have hprod_deg : ((X ^ m - 1) * A).natDegree = m + A.natDegree := by
        rw [natDegree_mul (monic_X_pow_sub_one hm1).ne_zero hAne, natDegree_X_pow_sub_one hm1]
      have hlhs_deg : (f ^ 2 - X).natDegree ≤ max (2 * f.natDegree) 1 := by
        calc
          (f ^ 2 - X).natDegree ≤ max (f ^ 2).natDegree X.natDegree := natDegree_sub_le _ _
          _ = max (2 * f.natDegree) 1 := by rw [natDegree_pow, natDegree_X]
      rw [← hAeq] at hprod_deg
      omega
    let b := max 1 (2 * f.natDegree - m)
    have hBdeg : B.natDegree ≤ b := by
      dsimp only [B, b]
      exact le_trans (natDegree_sub_le _ _) (max_le (by rw [natDegree_X]; exact le_max_left _ _) hAdeg)
    have hbp : b < p := by dsimp only [b]; omega
    have hgap := lemma5_zero_gap_charP (p := p) (t := 2) (d := f.natDegree) (b := b) (ℓ := m)
      (by omega) hf2 (le_refl _) hBdeg hd_lt hbp hAne hB0
    dsimp only [b] at hgap
    by_cases hcase : 1 ≤ 2 * f.natDegree - m
    · rw [max_eq_right hcase] at hgap; omega
    · rw [max_eq_left (Nat.le_of_not_ge hcase)] at hgap; omega

end Theorems1And2

/-! ## Section 4: Multiplicative Subgroup Dichotomy (`Theorem 6`) & `Smol93` Bridge -/

section Theorem6

/-- **Kedlaya–Kopparty Theorem 6 (Multiplicative Subgroup Dichotomy):**
Let `p` be an odd prime, `G = subgroupRoots p m` a multiplicative subgroup of size `m` with
`1 ≤ m`, `m ∣ p - 1`, and `2 * m ≤ p - 1`. Suppose `C, f : (ZMod p)[X]` satisfy
`3 * C.natDegree ≤ m` and `f(a)^2 = C(a)` for all `a ∈ G`. Then one of three alternatives holds:
1. `f ^ 2 = C`,
2. `f ^ 2 = C * X ^ m`, or
3. `2 * m ≤ 3 * f.natDegree` (i.e., `deg(f) ≥ 2m / 3`). -/
theorem theorem6_subgroup_dichotomy {p m : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2)
    (hm1 : 1 ≤ m) (hmdvd : m ∣ p - 1) (hm_le : 2 * m ≤ p - 1)
    {C f : (ZMod p)[X]} (hCdeg : 3 * C.natDegree ≤ m)
    (hagree : ∀ a ∈ subgroupRoots p m, f.eval a ^ 2 = C.eval a) :
    f ^ 2 = C ∨ f ^ 2 = C * X ^ m ∨ 2 * m ≤ 3 * f.natDegree := by
  -- Handle `f = 0` and `C = 0` cleanly before applying `Lemma 5`.
  by_cases hf0 : f = 0
  · left
    have hC0 : C = 0 := by
      by_contra hCne
      have hvan : ∀ a ∈ subgroupRoots p m, C.eval a = 0 := by
        intro a ha
        have h := hagree a ha
        rw [hf0, eval_zero, zero_pow (by decide)] at h
        exact h.symm
      have hsub : subgroupRoots p m ⊆ (subgroupRoots p m).filter fun a => C.eval a = 0 := by
        intro a ha; exact Finset.mem_filter.mpr ⟨ha, hvan a ha⟩
      have hle := le_trans (Finset.card_le_card hsub)
        (card_filter_eval_eq_zero_le_natDegree (subgroupRoots p m) hCne)
      rw [card_subgroupRoots hm1 hmdvd] at hle
      omega
    rw [hf0, hC0, zero_pow (by decide)]
  by_cases hC0 : C = 0
  · right; right
    have hvan : ∀ a ∈ subgroupRoots p m, f.eval a = 0 := by
      intro a ha
      have h := hagree a ha
      rw [hC0, eval_zero] at h
      exact eq_zero_of_pow_eq_zero h
    have hsub : subgroupRoots p m ⊆ (subgroupRoots p m).filter fun a => f.eval a = 0 := by
      intro a ha; exact Finset.mem_filter.mpr ⟨ha, hvan a ha⟩
    have hle := le_trans (Finset.card_le_card hsub)
      (card_filter_eval_eq_zero_le_natDegree (subgroupRoots p m) hf0)
    rw [card_subgroupRoots hm1 hmdvd] at hle
    omega
  -- Now assume `f ≠ 0`, `C ≠ 0`, `f ^ 2 ≠ C`, `f ^ 2 ≠ C * X ^ m`, and `3 * deg(f) < 2 * m`.
  by_cases h1 : f ^ 2 = C
  · exact Or.inl h1
  by_cases h2 : f ^ 2 = C * X ^ m
  · exact Or.inr (Or.inl h2)
  right; right
  by_contra hdeg_not
  have hdeg_lt : 3 * f.natDegree < 2 * m := Nat.lt_of_not_ge hdeg_not
  have hvan : ∀ a ∈ subgroupRoots p m, (f ^ 2 - C).eval a = 0 := by
    intro a ha; rw [eval_sub, eval_pow, hagree a ha, sub_self]
  rcases X_pow_sub_one_dvd_of_eval_zero_on_subgroupRoots hm1 hmdvd hvan with ⟨A, hAeq⟩
  let B : (ZMod p)[X] := C - A
  have hf2 : f ^ 2 = A * X ^ m + B := by
    dsimp only [B]
    have hAeq' : f ^ 2 - C = A * (X ^ m - 1) := by rw [hAeq]; ring
    calc
      f ^ 2 = (f ^ 2 - C) + C := by ring
      _ = A * (X ^ m - 1) + C := by rw [hAeq']
      _ = A * X ^ m + (C - A) := by ring
  have hAne : A ≠ 0 := by
    intro hA0; rw [hA0, mul_zero] at hAeq; exact h1 (sub_eq_zero.mp hAeq)
  have hBne : B ≠ 0 := by
    intro hB0
    have hAC : A = C := (sub_eq_zero.mp hB0).symm
    exact h2 (by rw [hf2, hAC, hB0, add_zero])
  have hAdeg : A.natDegree ≤ 2 * f.natDegree - m := by
    have hprod_deg : ((X ^ m - 1) * A).natDegree = m + A.natDegree := by
      rw [natDegree_mul (monic_X_pow_sub_one hm1).ne_zero hAne, natDegree_X_pow_sub_one hm1]
    have hlhs_deg : (f ^ 2 - C).natDegree ≤ max (2 * f.natDegree) C.natDegree := by
      calc
        (f ^ 2 - C).natDegree ≤ max (f ^ 2).natDegree C.natDegree := natDegree_sub_le _ _
        _ = max (2 * f.natDegree) C.natDegree := by rw [natDegree_pow]
    rw [← hAeq] at hprod_deg
    omega
  let b := max C.natDegree (2 * f.natDegree - m)
  have hBdeg : B.natDegree ≤ b := by
    dsimp only [B, b]
    exact le_trans (natDegree_sub_le _ _) (max_le (le_max_left _ _) (le_trans hAdeg (le_max_right _ _)))
  have h2d_lt : 2 * f.natDegree < p := by omega
  have hbp : b < p := by dsimp only [b]; omega
  have hgap := lemma5_zero_gap_charP (p := p) (t := 2) (d := f.natDegree) (b := b) (ℓ := m)
    (by omega) hf2 (le_refl _) hBdeg h2d_lt hbp hAne hBne
  dsimp only [b] at hgap
  by_cases hcase : C.natDegree ≤ 2 * f.natDegree - m
  · rw [max_eq_right hcase] at hgap; omega
  · rw [max_eq_left (Nat.le_of_not_ge hcase)] at hgap; omega

/-- Tightness family for `Theorem 6`: whenever `p` is an odd prime and `3 ∣ m`, `m ∣ p - 1`,
`f(X) = X ^ (2 * (m / 3)) + X ^ (m / 3) - C (2⁻¹ : ZMod p)` has degree `2 * (m / 3) = 2m / 3`
and satisfies `f(a)^2 = 9 / 4` for every `a ∈ subgroupRoots p m`. -/
theorem theorem6_tight_cube_root_family {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm3 : 3 ∣ m) (hm1 : 1 ≤ m) :
    let k := m / 3
    let f : (ZMod p)[X] := X ^ (2 * k) + X ^ k - C ((2 : ZMod p)⁻¹)
    f.natDegree = 2 * k ∧
    (∀ a ∈ subgroupRoots p m, f.eval a ^ 2 = 9 * (4 : ZMod p)⁻¹) := by
  intro k f
  have h3k : 3 * k = m := Nat.mul_div_cancel' hm3
  have hk1 : 1 ≤ k := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Fact.out (p := p.Prime)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have h2le := this.two_le
    omega
  have hdeg : f.natDegree = 2 * k := by
    dsimp only [f]
    have hdeg1 : (X ^ (2 * k) + X ^ k : (ZMod p)[X]).natDegree = 2 * k := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow (2 * k)
      · rw [natDegree_X_pow, natDegree_X_pow]; omega
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg1
    · rw [natDegree_neg, natDegree_C, hdeg1]; omega
  refine ⟨hdeg, ?_⟩
  intro a ha
  rw [mem_subgroupRoots] at ha
  let u : ZMod p := a ^ k
  have hu3 : u ^ 3 = 1 := by
    dsimp only [u]; rw [← pow_mul, mul_comm, h3k]; exact ha
  have hfac : (u - 1) * (u ^ 2 + u + 1) = 0 := by
    calc
      (u - 1) * (u ^ 2 + u + 1) = u ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hu3
  have heval : f.eval a = u ^ 2 + u - (2 : ZMod p)⁻¹ := by
    dsimp only [f, u]
    rw [eval_sub, eval_add, eval_pow, eval_pow, eval_X, eval_C, mul_comm 2 k, pow_mul]
  rw [heval]
  have h4eq : (4 : ZMod p)⁻¹ = ((2 : ZMod p)⁻¹) ^ 2 := by
    have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
    rw [h4, inv_pow]
  rcases mul_eq_zero.mp hfac with hu1 | hu2
  · have hu_eq : u = 1 := sub_eq_zero.mp hu1
    rw [hu_eq, h4eq]
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have hval : (1 : ZMod p) ^ 2 + 1 - (2 : ZMod p)⁻¹ = 3 * (2 : ZMod p)⁻¹ := by
      calc
        (1 : ZMod p) ^ 2 + 1 - (2 : ZMod p)⁻¹
            = 2 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) - (2 : ZMod p)⁻¹ := by rw [h2inv]; ring
        _ = 3 * (2 : ZMod p)⁻¹ := by
          have : (2 : ZMod p) * 2 = 4 := by ring
          calc
            2 * (2 * (2 : ZMod p)⁻¹) - (2 : ZMod p)⁻¹
                = (2 * 2 - 1) * (2 : ZMod p)⁻¹ := by ring
            _ = 3 * (2 : ZMod p)⁻¹ := by ring
    rw [hval]; ring
  · have hsum : u ^ 2 + u = -1 := eq_neg_of_add_eq_zero_left hu2
    rw [hsum, h4eq]
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have hval : (-1 : ZMod p) - (2 : ZMod p)⁻¹ = -(3 * (2 : ZMod p)⁻¹) := by
      calc
        (-1 : ZMod p) - (2 : ZMod p)⁻¹
            = -((2 : ZMod p) * (2 : ZMod p)⁻¹) - (2 : ZMod p)⁻¹ := by rw [h2inv]
        _ = -(3 * (2 : ZMod p)⁻¹) := by ring
    rw [hval]; ring

/-- Concrete `p = 7, m = 3` tightness witness for `Theorem 6`:
`f(X) = X ^ 2 + X + 3 ∈ (ZMod 7)[X]` satisfies `f(a)^2 = 4` for all `a ∈ subgroupRoots 7 3`
(`{1, 2, 4}`), has `f.natDegree = 2 = 2 * 3 / 3`, and avoids both degenerate identities
`f ^ 2 = 4` and `f ^ 2 = 4 * X ^ 3`. -/
theorem theorem6_tight_witness_p7_m3 :
    let f : (ZMod 7)[X] := X ^ 2 + X + C 3
    f.natDegree = 2 ∧
    (∀ a ∈ subgroupRoots 7 3, f.eval a ^ 2 = (C (4 : ZMod 7)).eval a) ∧
    f ^ 2 ≠ C (4 : ZMod 7) ∧
    f ^ 2 ≠ C (4 : ZMod 7) * X ^ 3 := by
  have hdec : ∀ x : ZMod 7, x ^ 3 = 1 → (x ^ 2 + x + 3) ^ 2 = 4 := by decide
  have h4 : (4 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro f
  have hdeg : f.natDegree = 2 := by
    dsimp only [f]
    have h1 : (X ^ 2 + X : (ZMod 7)[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · rw [natDegree_X, natDegree_X_pow]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_C, h1]; omega
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · intro a ha
    rw [mem_subgroupRoots] at ha
    dsimp only [f]
    rw [eval_add, eval_add, eval_pow, eval_X, eval_C, eval_C]
    exact hdec a ha
  · intro heq
    have h := congrArg Polynomial.natDegree heq
    rw [natDegree_pow, hdeg, natDegree_C] at h
    omega
  · intro heq
    have h := congrArg Polynomial.natDegree heq
    rw [natDegree_pow, hdeg, natDegree_C_mul_X_pow 3 (4 : ZMod 7) h4] at h
    omega

/-- Conceptual bridge to `PNP.Smol93HilbertDimensionCore`: compares the Boolean-cube function
space `FuncSpace (ZMod p) n` (cardinality `2 ^ n` of `Cube n`, spanned by `monomialFun`) with
the prime-field nonzero-square evaluation domain `nonzeroSquares p` (cardinality `(p - 1) / 2`),
certifying that every `f : (ZMod p)[X]` computing square roots for `p ≡ 1 (mod 4), p ≥ 13`
requires univariate degree at least `(p - 1) / 3`. -/
theorem smol93_univariate_vs_boolean_cube_bridge {p n : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hp13 : 13 ≤ p) {f : (ZMod p)[X]} (hf : ComputesModSqrt p f) :
    Fintype.card (PNP.Smol93HilbertDimensionCore.Cube n) = 2 ^ n ∧
    (nonzeroSquares p).card = (p - 1) / 2 ∧
    p - 1 ≤ 3 * f.natDegree ∧
    PNP.Smol93HilbertDimensionCore.monomialFun (ZMod p) (∅ : Finset (Fin n)) =
      (1 : PNP.Smol93HilbertDimensionCore.FuncSpace (ZMod p) n) := by
  refine ⟨?_, card_nonzeroSquares (by omega), theorem1_modSqrt_degree_ge_third hp4 hp13 hf,
    PNP.Smol93HilbertDimensionCore.monomialFun_empty (ZMod p) n⟩
  simp [PNP.Smol93HilbertDimensionCore.Cube]

end Theorem6

end PNP.KedlayaK24ModSqrtLowerBoundsTheorem
