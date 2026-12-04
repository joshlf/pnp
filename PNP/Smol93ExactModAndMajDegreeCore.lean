/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Smol93HilbertDimensionCore
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Characteristic-Independent `MAJ_n` & Coprime `MOD_q` Approximation Lower Bounds (Smolensky 1993)

This module proves the two central low-degree polynomial approximation lower bounds of Roman
Smolensky (*On representations by low-degree polynomials*, *Proceedings of the 34th Annual IEEE
Symposium on Foundations of Computer Science (FOCS '93)*, pp. 130–138, 1993,
`doi:10.1109/sfcs.1993.366874`) from the universal Hilbert-function engine in
`PNP.Smol93HilbertDimensionCore`:

1. **Hamming Layers & Exact Lower/Upper-Layer Interpolation (`Section 1`):**
   - Defines `hammingWeight`, bit-flip involution `flipCube`, and Hamming layers
     `lowerLayer n k = {x | |x| ≤ k}` and `upperLayer n k = {x | n - |x| ≤ k}`.
   - Proves over every field `F` of arbitrary characteristic that `PolyLe F n k` restricts
     surjectively onto both `lowerLayer n k` (`lowerLayer_interpolation`, via exact dimension
     matching `dim_F(PolyLe F n k) = |lowerLayer n k| = binomSum n k`) and `upperLayer n k`
     (`upperLayer_interpolation`, via `polyLe_comp_flipCube`).
2. **Characteristic-Independent `MAJ_n` Lower Bound Over EVERY Field `F` (`Section 2`):**
   - For any field `F` (characteristic `0` or any prime `p`, including `𝔽_2`!), if
     `P ∈ PolyLe F n d` agrees with `MAJ_n` on `S ⊆ {0, 1}^n`, then for every `g : FuncSpace F n`,
     `(1 - P) * g_L + P * g_U ∈ PolyLe F n (d + ⌊n/2⌋)` agrees with `g` on `S`.
   - Deduces `|S| ≤ binomSum n (d + ⌊n/2⌋)`, exact binomial tail error
     `|Sᶜ| ≥ binomSum n (⌈n/2⌉ - 1 - d)` for `d < ⌈n/2⌉`, quantitative error fraction
     `|Sᶜ| / 2^n ≥ 1/2 - 1/(2c)` whenever `c^2 * (2d + 1)^2 ≤ n + 1`, and exact representation
     degree `d ≥ ⌈n/2⌉` (`smol93_maj_exact_degree_lb`).
3. **Root-of-Unity Coordinate Change & `PARITY_n` over Characteristic `≠ 2` (`Section 3`):**
   - For any field `K` containing a nontrivial `q`-th root of unity `ω` (`ω^q = 1`, `ω ≠ 1`),
     proves that approximating `x ↦ ω^{|x|}` by `PolyLe K n d` on `S` satisfies
     `|S| ≤ binomSum n ((n + d) / 2)` (`smol93_rootChar_approx_lb`), using the degree-`1`
     inverse coordinates `z_i = 1 + (ω^{q-1} - 1) x_i` with `y_i * z_i = 1`.
   - Specializes directly with `ω = -1` to `PARITY_n` over every field of characteristic `≠ 2`,
     yielding exact degree `d ≥ n` and approximation error `|Sᶜ| ≥ 2^n - binomSum n ((n + d) / 2)`.
4. **General `MOD_q` Over Arbitrary Fields & Prime Fields `𝔽_p` (`Section 4`):**
   - Constructs a field extension `AdjoinRoot g` containing a nontrivial `r`-th root of unity
     whenever `2 ≤ r`, `r ∣ q`, and `(r : F) ≠ 0` (`exists_nontrivial_root_of_unity_ext`).
   - Uses a `(q - 2)`-bit shift-padding reduction (`q - 1` pairwise disjoint suffixes) to reduce
     `MOD_q` on `n` bits to `ω^{|x'|}` on `m = n - (q - 2)` bits with zero degree blowup,
     proving `|Sᶜ| ≥ 2^m - binomSum m ((m + d) / 2)` and exact degree `d ≥ n - (q - 2)` over
     every field where `q` has a divisor `r ≥ 2` with `(r : F) ≠ 0`, with explicit corollaries
     for `ZMod p` (`p ≠ q` primes, `PARITY` over `ZMod 3`, `MOD_3` over `ZMod 2`) and both
     `0/1` polarity conventions for `MOD_q`.
-/

namespace PNP.Smol93ExactModAndMajDegreeCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore

/-! ## Section 1: Hamming Weight, Layers, Bit-Flip Involution, & Layer Interpolation -/

/-- Hamming weight `|x|` of a Boolean vector `x : Cube n`. -/
def hammingWeight {n : Nat} (x : Cube n) : Nat :=
  (Finset.univ.filter (fun i => x i = true)).card

/-- The Hamming weight of `x : Cube n` is at most `n`. -/
theorem hammingWeight_le {n : Nat} (x : Cube n) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter (fun i => x i = true))

/-- The indicator vector `indicatorVec T` has Hamming weight equal to `T.card`. -/
theorem hammingWeight_indicatorVec {n : Nat} (T : Finset (Fin n)) :
    hammingWeight (indicatorVec T) = T.card := by
  dsimp only [hammingWeight, indicatorVec]
  congr 1
  ext i
  simp

/-- Bitwise complement involution `flipCube x = fun i => !(x i)` on `{0, 1}^n`. -/
def flipCube {n : Nat} (x : Cube n) : Cube n :=
  fun i => !(x i)

/-- Bit-flipping twice is the identity on `{0, 1}^n`. -/
@[simp] theorem flipCube_flipCube {n : Nat} (x : Cube n) :
    flipCube (flipCube x) = x := by
  funext i
  simp [flipCube]

/-- Bit-flipping complements Hamming weight: `|flipCube x| = n - |x|`. -/
theorem hammingWeight_flipCube {n : Nat} (x : Cube n) :
    hammingWeight (flipCube x) = n - hammingWeight x := by
  have hcompl : Finset.univ.filter (fun i : Fin n => flipCube x i = true) =
      (Finset.univ.filter (fun i : Fin n => x i = true))ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, flipCube]
    cases hx : x i <;> simp [hx]
  dsimp only [hammingWeight]
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

/-- Lower Hamming layer `{x ∈ Cube n | |x| ≤ k}`. -/
def lowerLayer (n k : Nat) : Finset (Cube n) :=
  Finset.univ.filter (fun x => hammingWeight x ≤ k)

/-- Upper Hamming layer `{x ∈ Cube n | n - |x| ≤ k}` (at most `k` zero bits). -/
def upperLayer (n k : Nat) : Finset (Cube n) :=
  Finset.univ.filter (fun x => n - hammingWeight x ≤ k)

/-- Membership in `upperLayer n k` is equivalent to `flipCube x ∈ lowerLayer n k`. -/
theorem flipCube_mem_lowerLayer_iff {n k : Nat} (x : Cube n) :
    flipCube x ∈ lowerLayer n k ↔ x ∈ upperLayer n k := by
  simp [lowerLayer, upperLayer, hammingWeight_flipCube]

/-- Exact cardinality of the lower Hamming layer: `|lowerLayer n k| = binomSum n k`. -/
theorem card_lowerLayer (n k : Nat) :
    (lowerLayer n k).card = binomSum n k := by
  rw [← card_finset_card_le n k]
  symm
  apply Finset.card_bij (fun T _ => indicatorVec T)
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lowerLayer] at hT ⊢
    rwa [hammingWeight_indicatorVec]
  · intro T₁ _ T₂ _ hEq
    ext i
    have hi := congrFun hEq i
    simpa [indicatorVec] using hi
  · intro x hx
    refine ⟨Finset.univ.filter (fun i => x i = true), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hx).2
    · funext i
      simp [indicatorVec]

/-- Every element of `PolyLe F n k` is an `F`-linear combination of monomials of degree `≤ k`. -/
theorem mem_polyLe_iff_exists_coeffs (F : Type*) [Field F] {n k : Nat} (P : FuncSpace F n) :
    P ∈ PolyLe F n k ↔
      ∃ c : Finset (Fin n) → F,
        (∀ T : Finset (Fin n), ¬ T.card ≤ k → c T = 0) ∧
        P = ∑ T : Finset (Fin n), c T • monomialFun F T := by
  constructor
  · intro hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨T, hT⟩, rfl⟩
      refine ⟨fun U => if U = T then 1 else 0, ?_, ?_⟩
      · intro U hUk
        have hne : U ≠ T := fun h => hUk (h ▸ hT)
        simp [hne]
      · rw [Finset.sum_eq_single T]
        · simp
        · intro U _ hne; simp [hne]
        · simp
    | zero =>
      exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, hc₁, rfl⟩
      rcases ih₂ with ⟨c₂, hc₂, rfl⟩
      refine ⟨fun U => c₁ U + c₂ U, ?_, ?_⟩
      · intro U hUk; simp [hc₁ U hUk, hc₂ U hUk]
      · simp [add_smul, Finset.sum_add_distrib]
    | smul a x _ ih =>
      rcases ih with ⟨c, hc, rfl⟩
      refine ⟨fun U => a * c U, ?_, ?_⟩
      · intro U hUk; simp [hc U hUk]
      · rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro U _
        rw [mul_smul]
  · rintro ⟨c, hc, rfl⟩
    apply Submodule.sum_mem
    intro T _
    by_cases hTk : T.card ≤ k
    · exact Submodule.smul_mem _ (c T) (monomialFun_mem_polyLe F hTk)
    · rw [hc T hTk, zero_smul]
      exact Submodule.zero_mem _

/-- Over every field `F`, restricting `PolyLe F n k` to `lowerLayer n k` is injective. -/
theorem lowerLayer_resMap_injective (F : Type*) [Field F] (n k : Nat) :
    Function.Injective ((resMap F (lowerLayer n k)).domRestrict (PolyLe F n k)) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨P, hP⟩ hzero
  apply Subtype.ext
  rcases (mem_polyLe_iff_exists_coeffs F P).mp hP with ⟨c, hc_out, rfl⟩
  have hvan : ∀ T : Finset (Fin n), T.card ≤ k →
      (∑ U : Finset (Fin n), c U • monomialFun F U) (indicatorVec T) = 0 := by
    intro T hTk
    have hmem : indicatorVec T ∈ lowerLayer n k := by
      simp [lowerLayer, hammingWeight_indicatorVec, hTk]
    exact congrFun hzero ⟨indicatorVec T, hmem⟩
  have hc_in := monomial_coeffs_zero_of_vanish_on_le F c hvan
  change (∑ T : Finset (Fin n), c T • monomialFun F T) = 0
  apply Finset.sum_eq_zero
  intro T _
  by_cases hTk : T.card ≤ k
  · rw [hc_in T hTk, zero_smul]
  · rw [hc_out T hTk, zero_smul]

/-- **Lower-Layer Exact Interpolation (All Fields `F`):**
Every function `g : FuncSpace F n` agrees on `lowerLayer n k = {x | |x| ≤ k}` with a
polynomial `gL ∈ PolyLe F n k`. -/
theorem lowerLayer_interpolation (F : Type*) [Field F] (n k : Nat) (g : FuncSpace F n) :
    ∃ gL ∈ PolyLe F n k, ∀ x ∈ lowerLayer n k, gL x = g x := by
  let φ : PolyLe F n k →ₗ[F] (lowerLayer n k → F) :=
    (resMap F (lowerLayer n k)).domRestrict (PolyLe F n k)
  have hdim : Module.finrank F (PolyLe F n k) = Module.finrank F (lowerLayer n k → F) := by
    rw [finrank_polyLe, finrank_resTarget, card_lowerLayer]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (lowerLayer_resMap_injective F n k)
  obtain ⟨⟨gL, hgL⟩, hEq⟩ := hsurj (resMap F (lowerLayer n k) g)
  refine ⟨gL, hgL, fun x hx => ?_⟩
  exact congrFun hEq ⟨x, hx⟩

/-- Precomposing any polynomial in `PolyLe F n k` with bit-flip `flipCube` stays in `PolyLe F n k`. -/
theorem polyLe_comp_flipCube (F : Type*) [Field F] {n k : Nat}
    {P : FuncSpace F n} (hP : P ∈ PolyLe F n k) :
    (fun x : Cube n => P (flipCube x)) ∈ PolyLe F n k := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨T, hT⟩, rfl⟩
    have hprod : (fun y : Cube n => monomialFun F T (flipCube y)) =
        ∏ i ∈ T, (fun y : Cube n => 1 + (-1 : F) * boolToField F (y i)) := by
      funext y
      rw [Finset.prod_apply]
      dsimp only [monomialFun, flipCube]
      apply Finset.prod_congr rfl
      intro i _
      rw [boolToField_not]
      ring
    rw [hprod]
    have hmem := polyLe_prod_mem F T
      (fun i => fun y : Cube n => 1 + (-1 : F) * boolToField F (y i))
      (fun _ => 1)
      (fun i _ => affine_coord_mem_polyLe F 1 (-1) i)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hmem
    exact polyLe_mono F hT hmem
  | zero =>
    have hEq : (fun x : Cube n => (0 : FuncSpace F n) (flipCube x)) = 0 := rfl
    rw [hEq]
    exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    exact Submodule.add_mem _ ih₁ ih₂
  | smul a x _ ih =>
    exact Submodule.smul_mem _ a ih

/-- **Upper-Layer Exact Interpolation (All Fields `F`):**
Every function `g : FuncSpace F n` agrees on `upperLayer n k = {x | n - |x| ≤ k}` with a
polynomial `gU ∈ PolyLe F n k`. -/
theorem upperLayer_interpolation (F : Type*) [Field F] (n k : Nat) (g : FuncSpace F n) :
    ∃ gU ∈ PolyLe F n k, ∀ x ∈ upperLayer n k, gU x = g x := by
  obtain ⟨q, hq, hq_eq⟩ := lowerLayer_interpolation F n k (fun x => g (flipCube x))
  refine ⟨fun x => q (flipCube x), polyLe_comp_flipCube F hq, fun x hx => ?_⟩
  have hfx : flipCube x ∈ lowerLayer n k := (flipCube_mem_lowerLayer_iff x).mpr hx
  simpa [flipCube_flipCube] using hq_eq (flipCube x) hfx

/-! ## Section 2: Characteristic-Independent `MAJ_n` Lower Bound Over Every Field `F` -/

/-- The Boolean majority function `MAJ_n(x) = [2 * |x| ≥ n]`. -/
def majBool (n : Nat) (x : Cube n) : Bool :=
  decide (n ≤ 2 * hammingWeight x)

/-- Field-valued majority function `MAJ_n : {0, 1}^n → {0, 1} ⊆ F`. -/
def majFun (F : Type*) [Semiring F] (n : Nat) : FuncSpace F n :=
  fun x => boolToField F (majBool n x)

/-- Every `false` input of `MAJ_n` lies in the lower layer `lowerLayer n (n / 2)`. -/
theorem mem_lowerLayer_of_majBool_false {n : Nat} {x : Cube n} (h : majBool n x = false) :
    x ∈ lowerLayer n (n / 2) := by
  simp only [majBool, decide_eq_false_iff_not, not_le] at h
  simp only [lowerLayer, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Every `true` input of `MAJ_n` lies in the upper layer `upperLayer n (n / 2)`. -/
theorem mem_upperLayer_of_majBool_true {n : Nat} {x : Cube n} (h : majBool n x = true) :
    x ∈ upperLayer n (n / 2) := by
  simp only [majBool, decide_eq_true_eq] at h
  simp only [upperLayer, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle := hammingWeight_le x
  omega

/-- **Smolensky 1993 Surjectivity Lemma for `MAJ_n` (All Fields `F`, Including `𝔽_2`):**
If `P ∈ PolyLe F n d` agrees with `MAJ_n` on `S ⊆ Cube n`, then every `g : FuncSpace F n`
agrees on `S` with `(1 - P) * gL + P * gU ∈ PolyLe F n (d + n / 2)`. -/
theorem smol93_maj_surjective_on_agreeSet (F : Type*) [Field F] {n d : Nat}
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = majFun F n x) :
    ∀ g : FuncSpace F n, ∃ u ∈ PolyLe F n (d + n / 2), ∀ x ∈ S, u x = g x := by
  intro g
  obtain ⟨gL, hgL, hgL_eq⟩ := lowerLayer_interpolation F n (n / 2) g
  obtain ⟨gU, hgU, hgU_eq⟩ := upperLayer_interpolation F n (n / 2) g
  let u : FuncSpace F n := (1 - P) * gL + P * gU
  have h1mP : (1 - P) ∈ PolyLe F n d :=
    Submodule.sub_mem _ (one_mem_polyLe F n d) hP
  have hu : u ∈ PolyLe F n (d + n / 2) :=
    Submodule.add_mem _ (polyLe_mul_mem F h1mP hgL) (polyLe_mul_mem F hP hgU)
  refine ⟨u, hu, fun x hx => ?_⟩
  have hPx : P x = boolToField F (majBool n x) := hagree x hx
  cases hmaj : majBool n x
  · have hxL : x ∈ lowerLayer n (n / 2) := mem_lowerLayer_of_majBool_false hmaj
    have hP0 : P x = 0 := by rw [hPx, hmaj, boolToField_false]
    change (1 - P x) * gL x + P x * gU x = g x
    rw [hP0, hgL_eq x hxL]
    ring
  · have hxU : x ∈ upperLayer n (n / 2) := mem_upperLayer_of_majBool_true hmaj
    have hP1 : P x = 1 := by rw [hPx, hmaj, boolToField_true]
    change (1 - P x) * gL x + P x * gU x = g x
    rw [hP1, hgU_eq x hxU]
    ring

/-- **Smolensky 1993 Universal `MAJ_n` Agreement & Error Bound (Every Field `F`):**
Over EVERY field `F` (characteristic `0` or any prime `p`, including `𝔽_2`), any
`P ∈ PolyLe F n d` agreeing with `MAJ_n` on `S ⊆ Cube n` satisfies:
`|S| ≤ binomSum n (d + n / 2)` and `2^n - binomSum n (d + n / 2) ≤ |Sᶜ|`. -/
theorem smol93_maj_agree_and_error_bound (F : Type*) [Field F] {n d : Nat}
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = majFun F n x) :
    S.card ≤ binomSum n (d + n / 2) ∧ 2 ^ n - binomSum n (d + n / 2) ≤ Sᶜ.card :=
  smol93_polyLe_surjective_res_bound F S
    (smol93_maj_surjective_on_agreeSet F P hP S hagree)

/-- Exact binomial-tail lower bound for `MAJ_n` over every field `F`: for `d < (n + 1) / 2`,
`binomSum n ((n + 1) / 2 - 1 - d) ≤ |Sᶜ|`. -/
theorem smol93_maj_error_binom_tail (F : Type*) [Field F] {n d : Nat}
    (hd : d < (n + 1) / 2)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = majFun F n x) :
    binomSum n ((n + 1) / 2 - 1 - d) ≤ Sᶜ.card := by
  have hlt : d + n / 2 < n := by omega
  have hsub := pow_two_sub_binomSum hlt
  have hidx : n - 1 - (d + n / 2) = (n + 1) / 2 - 1 - d := by omega
  rw [hidx] at hsub
  rw [← hsub]
  exact (smol93_maj_agree_and_error_bound F P hP S hagree).2

/-- Central-binomial error gap for `MAJ_n` over every field `F`:
`2^n ≤ 2 * |Sᶜ| + (2d + 1) * C(n, ⌊n/2⌋)`. -/
theorem smol93_maj_error_central_gap (F : Type*) [Field F] {n d : Nat}
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = majFun F n x) :
    2 ^ n ≤ 2 * Sᶜ.card + (2 * d + 1) * Nat.choose n (n / 2) := by
  have herr := (smol93_maj_agree_and_error_bound F P hP S hagree).2
  have hgap := two_mul_pow_sub_binomSum_ge n d
  rw [Nat.add_comm d (n / 2)] at herr
  omega

/-- Quantitative error-fraction bound for `MAJ_n` over every field `F`:
whenever `c^2 * (2d + 1)^2 ≤ n + 1`, `(c - 1) * 2^n ≤ 2 * c * |Sᶜ|` (error `≥ 1/2 - 1/(2c)`). -/
theorem smol93_maj_error_fraction_ge (F : Type*) [Field F] {n d c : Nat}
    (hc : c ^ 2 * (2 * d + 1) ^ 2 ≤ n + 1)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = majFun F n x) :
    (c - 1) * 2 ^ n ≤ 2 * c * Sᶜ.card := by
  have herr := (smol93_maj_agree_and_error_bound F P hP S hagree).2
  rw [Nat.add_comm d (n / 2)] at herr
  have hfrac := pow_sub_binomSum_ge_fraction hc
  exact le_trans hfrac (Nat.mul_le_mul_left (2 * c) herr)

/-- Constant `1/4` error lower bound for `MAJ_n` over every field `F`:
whenever `4 * (2d + 1)^2 ≤ n + 1`, `2^n ≤ 4 * |Sᶜ|`. -/
theorem smol93_maj_quarter_error (F : Type*) [Field F] {n d : Nat}
    (hn : 4 * (2 * d + 1) ^ 2 ≤ n + 1)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = majFun F n x) :
    2 ^ n ≤ 4 * Sᶜ.card := by
  simpa using smol93_maj_error_fraction_ge F (c := 2) hn P hP S hagree

/-- **Exact Degree Lower Bound for `MAJ_n` Over EVERY Field `F` (`d ≥ ⌈n / 2⌉`):**
No polynomial of degree `< (n + 1) / 2` computes `MAJ_n` exactly over any field `F`. -/
theorem smol93_maj_exact_degree_lb (F : Type*) [Field F] {n d : Nat}
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (hexact : ∀ x : Cube n, P x = majFun F n x) :
    (n + 1) / 2 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hcard := (smol93_maj_agree_and_error_bound F P hP Finset.univ
    (fun x _ => hexact x)).1
  have huniv : (Finset.univ : Finset (Cube n)).card = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [huniv] at hcard
  have hstrict : binomSum n (d + n / 2) < 2 ^ n := binomSum_lt_pow_two (by omega)
  omega

/-! ## Section 3: Root-of-Unity Coordinate Change & `PARITY_n` over Char `≠ 2` -/

/-- Multiplicative character `x ↦ ω^{|x|}` on `{0, 1}^n` for an element `ω : K`. -/
def rootCharFun {K : Type*} [CommRing K] (ω : K) (n : Nat) : FuncSpace K n :=
  fun x => ω ^ hammingWeight x

/-- Root-of-unity monomial `y_A(x) = ∏_{i ∈ A} (1 + (ω - 1) * x_i)`. -/
def rootMonomial {K : Type*} [CommRing K] (ω : K) {n : Nat}
    (A : Finset (Fin n)) : FuncSpace K n :=
  fun x => ∏ i ∈ A, (1 + (ω - 1) * boolToField K (x i))

/-- Each root-of-unity monomial `rootMonomial ω A` lies in `PolyLe K n A.card`. -/
theorem rootMonomial_mem_polyLe (K : Type*) [Field K] (ω : K) {n : Nat}
    (A : Finset (Fin n)) :
    rootMonomial ω A ∈ PolyLe K n A.card := by
  have hEq : rootMonomial ω A =
      ∏ i ∈ A, (fun x : Cube n => 1 + (ω - 1) * boolToField K (x i)) := by
    funext x
    rw [Finset.prod_apply]
    rfl
  rw [hEq]
  have hmem := polyLe_prod_mem K A
    (fun i => fun x : Cube n => 1 + (ω - 1) * boolToField K (x i))
    (fun _ => 1)
    (fun i _ => affine_coord_mem_polyLe K 1 (ω - 1) i)
  simpa using hmem

/-- The full root-of-unity monomial equals `rootCharFun ω n`:
`∏_{i : Fin n} (1 + (ω - 1) x_i) = ω^{|x|}`. -/
theorem rootMonomial_univ_eq_rootCharFun {K : Type*} [CommRing K] (ω : K)
    (n : Nat) (x : Cube n) :
    rootMonomial ω (Finset.univ : Finset (Fin n)) x = rootCharFun ω n x := by
  dsimp only [rootMonomial, rootCharFun, hammingWeight]
  have hsplit : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun i => x i = true) ∪
      Finset.univ.filter (fun i => ¬ x i = true) := by
    ext i; simp
  have hdisj : Disjoint
      (Finset.univ.filter (fun i => x i = true))
      (Finset.univ.filter (fun i => ¬ x i = true)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  have htrue : ∏ i ∈ Finset.univ.filter (fun i => x i = true),
      (1 + (ω - 1) * boolToField K (x i)) =
      ω ^ (Finset.univ.filter (fun i => x i = true)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hxi : x i = true := (Finset.mem_filter.mp hi).2
    rw [hxi, boolToField_true]; ring
  have hfalse : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i = true),
      (1 + (ω - 1) * boolToField K (x i)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hxi : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    rw [hxi, boolToField_false]; ring
  rw [htrue, hfalse, mul_one]

/-- Degree-`1` inverse identity on `{1, ω}`: whenever `ω^q = 1` (`q ≥ 1`),
`(1 + (ω - 1) * x_i) * (1 + (ω^(q - 1) - 1) * x_i) = 1`. -/
theorem root_coord_mul_inv {K : Type*} [CommRing K] {ω : K} {q : Nat}
    (hq : 1 ≤ q) (hωq : ω ^ q = 1) (b : Bool) :
    (1 + (ω - 1) * boolToField K b) * (1 + (ω ^ (q - 1) - 1) * boolToField K b) = 1 := by
  cases b
  · simp
  · simp only [boolToField_true, mul_one, add_sub_cancel]
    calc ω * ω ^ (q - 1) = ω ^ (q - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = ω ^ q := by rw [Nat.sub_add_cancel hq]
      _ = 1 := hωq

/-- Complementary root-monomial identity: when `ω^q = 1` (`q ≥ 1`),
`rootMonomial ω A x = rootMonomial (ω^(q - 1)) Aᶜ x * rootCharFun ω n x`. -/
theorem rootMonomial_eq_compl_mul_rootChar {K : Type*} [CommRing K] {ω : K} {q n : Nat}
    (hq : 1 ≤ q) (hωq : ω ^ q = 1) (A : Finset (Fin n)) (x : Cube n) :
    rootMonomial ω A x = rootMonomial (ω ^ (q - 1)) Aᶜ x * rootCharFun ω n x := by
  rw [← rootMonomial_univ_eq_rootCharFun]
  have huniv : (Finset.univ : Finset (Fin n)) = A ∪ Aᶜ := by
    ext i; simp
  have hdisj : Disjoint A Aᶜ := disjoint_compl_right
  dsimp only [rootMonomial]
  rw [huniv, Finset.prod_union hdisj]
  have hcancel : (∏ i ∈ Aᶜ, (1 + (ω ^ (q - 1) - 1) * boolToField K (x i))) *
      (∏ i ∈ Aᶜ, (1 + (ω - 1) * boolToField K (x i))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [mul_comm]
    exact root_coord_mul_inv hq hωq (x i)
  calc ∏ i ∈ A, (1 + (ω - 1) * boolToField K (x i))
      = (∏ i ∈ A, (1 + (ω - 1) * boolToField K (x i))) * 1 := (mul_one _).symm
    _ = (∏ i ∈ A, (1 + (ω - 1) * boolToField K (x i))) *
        ((∏ i ∈ Aᶜ, (1 + (ω ^ (q - 1) - 1) * boolToField K (x i))) *
         (∏ i ∈ Aᶜ, (1 + (ω - 1) * boolToField K (x i)))) := by rw [hcancel]
    _ = (∏ i ∈ Aᶜ, (1 + (ω ^ (q - 1) - 1) * boolToField K (x i))) *
        ((∏ i ∈ A, (1 + (ω - 1) * boolToField K (x i))) *
         (∏ i ∈ Aᶜ, (1 + (ω - 1) * boolToField K (x i)))) := by ring

/-- When `ω ≠ 1`, the root-of-unity monomials `rootMonomial ω A` span all of `FuncSpace K n`. -/
theorem span_rootMonomial_eq_top (K : Type*) [Field K] {ω : K} (hωne : ω ≠ 1) (n : Nat) :
    Submodule.span K (Set.range (fun A : Finset (Fin n) => rootMonomial ω A)) = ⊤ := by
  have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr hωne
  have hmon : ∀ T : Finset (Fin n),
      monomialFun K T ∈
        Submodule.span K (Set.range (fun A : Finset (Fin n) => rootMonomial ω A)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : monomialFun K (∅ : Finset (Fin n)) = rootMonomial ω ∅ := by
        funext x; simp [monomialFun, rootMonomial]
      rw [h0]
      exact Submodule.subset_span ⟨∅, rfl⟩
    | insert a T ha ih =>
      have hmul_mem : ∀ f ∈ Submodule.span K (Set.range (fun A : Finset (Fin n) => rootMonomial ω A)),
          (fun x : Cube n => boolToField K (x a) * f x) ∈
            Submodule.span K (Set.range (fun A : Finset (Fin n) => rootMonomial ω A)) := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem g hg =>
          rcases hg with ⟨A, rfl⟩
          by_cases haA : a ∈ A
          · have hdecomp : (fun x : Cube n => boolToField K (x a) * rootMonomial ω A x) =
                (ω * (ω - 1)⁻¹) • rootMonomial ω A -
                (ω * (ω - 1)⁻¹) • rootMonomial ω (A.erase a) := by
              funext x
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have hsplit : rootMonomial ω A x =
                  (1 + (ω - 1) * boolToField K (x a)) * rootMonomial ω (A.erase a) x := by
                dsimp only [rootMonomial]
                rw [← Finset.mul_prod_erase A _ haA]
              rw [hsplit]
              cases hx : x a
              · simp only [boolToField_false, zero_mul, mul_zero, add_zero, one_mul, sub_self]
              · simp only [boolToField_true, mul_one, one_mul, add_sub_cancel]
                have hinv : (ω - 1)⁻¹ * (ω - 1) = 1 := inv_mul_cancel₀ hsub
                calc ω * rootMonomial ω (A.erase a) x
                    = ω * ((ω - 1)⁻¹ * (ω - 1)) * rootMonomial ω (A.erase a) x := by
                        rw [hinv, mul_one]
                  _ = ω * (ω - 1)⁻¹ * (ω * rootMonomial ω (A.erase a) x) -
                      ω * (ω - 1)⁻¹ * rootMonomial ω (A.erase a) x := by ring
            rw [hdecomp]
            exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨A.erase a, rfl⟩))
          · have hdecomp : (fun x : Cube n => boolToField K (x a) * rootMonomial ω A x) =
                (ω - 1)⁻¹ • rootMonomial ω (insert a A) -
                (ω - 1)⁻¹ • rootMonomial ω A := by
              funext x
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have hsplit : rootMonomial ω (insert a A) x =
                  (1 + (ω - 1) * boolToField K (x a)) * rootMonomial ω A x := by
                dsimp only [rootMonomial]
                rw [Finset.prod_insert haA]
              rw [hsplit]
              have hinv : (ω - 1)⁻¹ * (ω - 1) = 1 := inv_mul_cancel₀ hsub
              calc boolToField K (x a) * rootMonomial ω A x
                  = ((ω - 1)⁻¹ * (ω - 1)) * (boolToField K (x a) * rootMonomial ω A x) := by
                      rw [hinv, one_mul]
                _ = (ω - 1)⁻¹ * ((1 + (ω - 1) * boolToField K (x a)) * rootMonomial ω A x) -
                    (ω - 1)⁻¹ * rootMonomial ω A x := by ring
            rw [hdecomp]
            exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨insert a A, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩))
        | zero =>
          have h0 : (fun x : Cube n => boolToField K (x a) * (0 : FuncSpace K n) x) = 0 := by
            funext x; simp
          rw [h0]; exact Submodule.zero_mem _
        | add g₁ g₂ _ _ ih₁ ih₂ =>
          have hadd : (fun x : Cube n => boolToField K (x a) * (g₁ + g₂) x) =
              (fun x => boolToField K (x a) * g₁ x) + (fun x => boolToField K (x a) * g₂ x) := by
            funext x; simp [mul_add]
          rw [hadd]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c g _ ihg =>
          have hsmul : (fun x : Cube n => boolToField K (x a) * (c • g) x) =
              c • (fun x => boolToField K (x a) * g x) := by
            funext x; simp [mul_left_comm]
          rw [hsmul]; exact Submodule.smul_mem _ c ihg
      have hstep : monomialFun K (insert a T) =
          (fun x : Cube n => boolToField K (x a) * monomialFun K T x) := by
        funext x; dsimp only [monomialFun]; rw [Finset.prod_insert ha]
      rw [hstep]
      exact hmul_mem _ ih
  rw [eq_top_iff, ← polyLe_eq_top_of_ge K (le_refl n)]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨T, _⟩, rfl⟩
  exact hmon T

/-- **Smolensky Root-of-Unity Character Approximation Lower Bound (`smol93_rootChar_approx_lb`):**
Over any field `K` containing a nontrivial `q`-th root of unity `ω` (`ω^q = 1`, `ω ≠ 1`), if
`P ∈ PolyLe K n d` agrees with `x ↦ ω^{|x|}` on `S ⊆ Cube n`, then:
`|S| ≤ binomSum n ((n + d) / 2)` and `2^n - binomSum n ((n + d) / 2) ≤ |Sᶜ|`. -/
theorem smol93_rootChar_approx_lb (K : Type*) [Field K] {ω : K} {q n d : Nat}
    (hq : 1 ≤ q) (hωq : ω ^ q = 1) (hωne : ω ≠ 1)
    (P : FuncSpace K n) (hP : P ∈ PolyLe K n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = rootCharFun ω n x) :
    S.card ≤ binomSum n ((n + d) / 2) ∧ 2 ^ n - binomSum n ((n + d) / 2) ≤ Sᶜ.card := by
  apply smol93_polyLe_surjective_res_bound K S
  intro g
  have hg_mem : g ∈ Submodule.span K (Set.range (fun A : Finset (Fin n) => rootMonomial ω A)) := by
    rw [span_rootMonomial_eq_top K hωne n]; trivial
  induction hg_mem using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨A, rfl⟩
    by_cases hA : A.card ≤ (n + d) / 2
    · exact ⟨rootMonomial ω A, polyLe_mono K hA (rootMonomial_mem_polyLe K ω A),
        fun _ _ => rfl⟩
    · have hAc : Aᶜ.card + d ≤ (n + d) / 2 := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
        omega
      refine ⟨rootMonomial (ω ^ (q - 1)) Aᶜ * P,
        polyLe_mono K hAc (polyLe_mul_mem K (rootMonomial_mem_polyLe K (ω ^ (q - 1)) Aᶜ) hP),
        fun x hx => ?_⟩
      change rootMonomial (ω ^ (q - 1)) Aᶜ x * P x = rootMonomial ω A x
      rw [hagree x hx]
      exact (rootMonomial_eq_compl_mul_rootChar hq hωq A x).symm
  | zero =>
    exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨u₁, hu₁, heq₁⟩
    rcases ih₂ with ⟨u₂, hu₂, heq₂⟩
    exact ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂, fun x hx => by
      simp [heq₁ x hx, heq₂ x hx]⟩
  | smul c f _ ih =>
    rcases ih with ⟨u, hu, heq⟩
    exact ⟨c • u, Submodule.smul_mem _ c hu, fun x hx => by
      simp [heq x hx]⟩

/-- Exact degree lower bound for `x ↦ ω^{|x|}`: any exact polynomial representation requires
degree `d ≥ n`. -/
theorem smol93_rootChar_exact_degree_lb (K : Type*) [Field K] {ω : K} {q n d : Nat}
    (hq : 1 ≤ q) (hωq : ω ^ q = 1) (hωne : ω ≠ 1)
    (P : FuncSpace K n) (hP : P ∈ PolyLe K n d)
    (hexact : ∀ x : Cube n, P x = rootCharFun ω n x) :
    n ≤ d := by
  by_contra hlt
  push Not at hlt
  have hcard := (smol93_rootChar_approx_lb K hq hωq hωne P hP Finset.univ
    (fun x _ => hexact x)).1
  have huniv : (Finset.univ : Finset (Cube n)).card = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [huniv] at hcard
  have hstrict : binomSum n ((n + d) / 2) < 2 ^ n := binomSum_lt_pow_two (by omega)
  omega

/-- Boolean `PARITY_n(x) = [|x| % 2 = 1]`. -/
def parityBool (n : Nat) (x : Cube n) : Bool :=
  decide (hammingWeight x % 2 = 1)

/-- Field-valued `PARITY_n : {0, 1}^n → {0, 1} ⊆ F`. -/
def parityFun (F : Type*) [Semiring F] (n : Nat) : FuncSpace F n :=
  fun x => boolToField F (parityBool n x)

/-- Over any ring `F`, `1 - 2 * parityFun F n x = (-1)^|x|`. -/
theorem one_sub_two_mul_parityFun (F : Type*) [CommRing F] (n : Nat) (x : Cube n) :
    1 - 2 * parityFun F n x = rootCharFun (-1 : F) n x := by
  dsimp only [parityFun, parityBool, rootCharFun]
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight x) with h0 | h1
  · have heven : Even (hammingWeight x) := Nat.even_iff.mpr h0
    rw [h0]
    simp [heven.neg_one_pow]
  · have hodd : Odd (hammingWeight x) := Nat.odd_iff.mpr h1
    rw [h1]
    simp [hodd.neg_one_pow]
    ring

/-- **Smolensky `PARITY_n` Approximation Lower Bound Over Every Field of Characteristic `≠ 2`:**
If `(2 : F) ≠ 0` and `P ∈ PolyLe F n d` agrees with `PARITY_n` on `S`, then
`|S| ≤ binomSum n ((n + d) / 2)` and `2^n - binomSum n ((n + d) / 2) ≤ |Sᶜ|`. -/
theorem smol93_parity_approx_lb (F : Type*) [Field F] (hchar2 : (2 : F) ≠ 0) {n d : Nat}
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = parityFun F n x) :
    S.card ≤ binomSum n ((n + d) / 2) ∧ 2 ^ n - binomSum n ((n + d) / 2) ≤ Sᶜ.card := by
  have hneg_ne : (-1 : F) ≠ 1 := by
    intro h
    apply hchar2
    have : (1 : F) + 1 = 0 := by
      calc (1 : F) + 1 = (-1) + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  let Q : FuncSpace F n := 1 - (2 : F) • P
  have hQ : Q ∈ PolyLe F n d :=
    Submodule.sub_mem _ (one_mem_polyLe F n d) (Submodule.smul_mem _ (2 : F) hP)
  apply smol93_rootChar_approx_lb F (ω := (-1 : F)) (q := 2) (by decide) (by norm_num) hneg_ne Q hQ S
  intro x hx
  change 1 - 2 * P x = rootCharFun (-1 : F) n x
  rw [hagree x hx]
  exact one_sub_two_mul_parityFun F n x

/-- Exact representation of `PARITY_n` over any field of characteristic `≠ 2` requires `d ≥ n`. -/
theorem smol93_parity_exact_degree_lb (F : Type*) [Field F] (hchar2 : (2 : F) ≠ 0) {n d : Nat}
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (hexact : ∀ x : Cube n, P x = parityFun F n x) :
    n ≤ d := by
  by_contra hlt
  push Not at hlt
  have hcard := (smol93_parity_approx_lb F hchar2 P hP Finset.univ (fun x _ => hexact x)).1
  have huniv : (Finset.univ : Finset (Cube n)).card = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [huniv] at hcard
  have hstrict : binomSum n ((n + d) / 2) < 2 ^ n := binomSum_lt_pow_two (by omega)
  omega

/-! ## Section 4: General `MOD_q` Lower Bounds Over Arbitrary Fields & Prime Fields `𝔽_p` -/

/-- Boolean `MOD_q` function (nonzero-residue polarity): `MOD_q(x) = [|x| % q ≠ 0]`. -/
def modQBool (q n : Nat) (x : Cube n) : Bool :=
  decide (hammingWeight x % q ≠ 0)

/-- Boolean `MOD_q` function (zero-residue polarity): `MOD_q^0(x) = [|x| % q = 0]`. -/
def modQZeroBool (q n : Nat) (x : Cube n) : Bool :=
  decide (hammingWeight x % q = 0)

/-- Field-valued `MOD_q(x) = boolToField F (decide (|x| % q ≠ 0))`. -/
def modQFun (F : Type*) [Semiring F] (q n : Nat) : FuncSpace F n :=
  fun x => boolToField F (modQBool q n x)

/-- Field-valued zero-residue `MOD_q^0(x) = boolToField F (decide (|x| % q = 0))`. -/
def modQZeroFun (F : Type*) [Semiring F] (q n : Nat) : FuncSpace F n :=
  fun x => boolToField F (modQZeroBool q n x)

/-- `modQBool` and `modQZeroBool` are exact Boolean negations. -/
theorem modQZeroFun_eq_one_sub_modQFun (F : Type*) [Ring F] (q n : Nat) :
    modQZeroFun F q n = 1 - modQFun F q n := by
  funext x
  dsimp only [modQZeroFun, modQFun, modQZeroBool, modQBool, Pi.sub_apply, Pi.one_apply]
  by_cases h : hammingWeight x % q = 0 <;> simp [h]

/-- Geometric sum telescoping identity in any commutative ring:
`(∑_{i < r} x^i) * (x - 1) = x^r - 1`. -/
theorem geomSum_mul_sub_one {R : Type*} [CommRing R] (x : R) (r : Nat) :
    (∑ i ∈ Finset.range r, x ^ i) * (x - 1) = x ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- **Nontrivial Root-of-Unity Field Extension Lemma:**
Over any field `F`, for any `r ≥ 2` with `(r : F) ≠ 0`, there exists a field extension `K`
(`AdjoinRoot g`), a ring homomorphism `φ : F →+* K`, and an element `ω : K` satisfying
`ω ^ r = 1` and `ω ≠ 1`. -/
theorem exists_nontrivial_root_of_unity_ext.{u} (F : Type u) [Field F] {r : Nat}
    (hr2 : 2 ≤ r) (hrF : (r : F) ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : F →+* K) (ω : K), ω ^ r = 1 ∧ ω ≠ 1 := by
  let Φ : Polynomial F := ∑ i ∈ Finset.range r, Polynomial.X ^ i
  have hΦ_eval1 : Polynomial.eval (1 : F) Φ = (r : F) := by
    simp [Φ]
  have hΦ_ne_zero : Φ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hΦ_eval1
    exact hrF hΦ_eval1.symm
  have hΦ_deg : Φ.natDegree = r - 1 := by
    have hmul : Φ * (Polynomial.X - 1) = Polynomial.X ^ r - 1 :=
      geomSum_mul_sub_one (Polynomial.X : Polynomial F) r
    have hX1_ne : (Polynomial.X - 1 : Polynomial F) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hdeg_mul : (Φ * (Polynomial.X - 1)).natDegree =
        Φ.natDegree + (Polynomial.X - 1 : Polynomial F).natDegree :=
      Polynomial.natDegree_mul hΦ_ne_zero hX1_ne
    have hdeg_rhs : (Polynomial.X ^ r - 1 : Polynomial F).natDegree = r := by
      have h1 : (1 : Polynomial F).natDegree < (Polynomial.X ^ r : Polynomial F).natDegree := by
        simp
        omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hdeg_X1 : (Polynomial.X - 1 : Polynomial F).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    rw [hmul, hdeg_rhs, hdeg_X1] at hdeg_mul
    omega
  have hΦ_not_unit : ¬ IsUnit Φ := by
    intro hu
    have hdeg0 : Φ.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irred, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hΦ_not_unit hΦ_ne_zero
  let K := AdjoinRoot g
  let φ : F →+* K := AdjoinRoot.of g
  let ω : K := AdjoinRoot.root g
  have hΦ_root : Polynomial.eval₂ φ ω Φ = 0 := by
    rcases hg_dvd with ⟨h, hh⟩
    rw [hh, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [h1] at hΦ_root
    have heval : Polynomial.eval₂ φ (1 : K) Φ = (r : K) := by
      simp [Φ]
    rw [heval] at hΦ_root
    have hmap : φ (r : F) = (r : K) := map_natCast φ r
    rw [← hmap] at hΦ_root
    have : Fact (Irreducible g) := ⟨hg_irred⟩
    have hmul1 : φ ((r : F) * (r : F)⁻¹) = 1 := by rw [mul_inv_cancel₀ hrF, map_one]
    rw [map_mul, hΦ_root, zero_mul] at hmul1
    exact one_ne_zero hmul1.symm
  have hω_pow : ω ^ r = 1 := by
    have hmul : Φ * (Polynomial.X - 1) = Polynomial.X ^ r - 1 :=
      geomSum_mul_sub_one (Polynomial.X : Polynomial F) r
    have h0 : Polynomial.eval₂ φ ω (Polynomial.X ^ r - 1) = 0 := by
      rw [← hmul, Polynomial.eval₂_mul, hΦ_root, zero_mul]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h0
    exact sub_eq_zero.mp h0
  exact ⟨K, @AdjoinRoot.instField F _ g ⟨hg_irred⟩, φ, ω, hω_pow, hω_ne⟩

/-- Suffix-padding map `padCube q n hm r : Cube m → Cube n` appending `r` ones and
`(q - 2) - r` zeros to `x' : Cube m` (where `m = n - (q - 2)` and `r < q - 1`). -/
def padCube (q n : Nat) (r : Fin (q - 1)) (x' : Cube (n - (q - 2))) : Cube n :=
  fun i => if h : i.val < n - (q - 2) then x' ⟨i.val, h⟩
           else decide (i.val - (n - (q - 2)) < r.val)

/-- Hamming weight of a suffix-padded vector increases by exactly `r.val`. -/
theorem hammingWeight_padCube {q n : Nat} (hq : 2 ≤ q) (hn : q - 2 ≤ n)
    (r : Fin (q - 1)) (x' : Cube (n - (q - 2))) :
    hammingWeight (padCube q n r x') = hammingWeight x' + r.val := by
  let m := n - (q - 2)
  have hmn : m + (q - 2) = n := by omega
  have hsplit : Finset.univ.filter (fun i : Fin n => padCube q n r x' i = true) =
      Finset.univ.filter (fun i : Fin n => i.val < m ∧ padCube q n r x' i = true) ∪
      Finset.univ.filter (fun i : Fin n => ¬ i.val < m ∧ padCube q n r x' i = true) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < m ∧ padCube q n r x' i = true))
      (Finset.univ.filter (fun i : Fin n => ¬ i.val < m ∧ padCube q n r x' i = true)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hleft : (Finset.univ.filter (fun i : Fin n => i.val < m ∧ padCube q n r x' i = true)).card =
      hammingWeight x' := by
    dsimp only [hammingWeight]
    apply Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩)
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, hpad⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [padCube, m, hlt] using hpad
    · intro i₁ _ i₂ _ hEq
      have hv : i₁.val = i₂.val := by simpa using congrArg Fin.val hEq
      exact Fin.ext hv
    · intro j hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨j.isLt, by simpa [padCube, m, j.isLt] using hj⟩
  have hright : (Finset.univ.filter (fun i : Fin n => ¬ i.val < m ∧ padCube q n r x' i = true)).card =
      r.val := by
    have hrle : r.val ≤ q - 2 := by omega
    have hcard_fin : (Finset.univ : Finset (Fin r.val)).card = r.val := by simp
    rw [← hcard_fin]
    symm
    apply Finset.card_bij (fun j _ => ⟨m + j.val, by omega⟩)
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hge : ¬ (m + j.val < m) := by omega
      refine ⟨hge, ?_⟩
      simp only [padCube, m, hge, ↓reduceDIte, Nat.add_sub_cancel_left, decide_eq_true_eq]
      exact j.isLt
    · intro j₁ _ j₂ _ hEq
      have hv : m + j₁.val = m + j₂.val := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hpad⟩
      simp only [padCube, m, hge, ↓reduceDIte, decide_eq_true_eq] at hpad
      have hm_le : m ≤ i.val := Nat.le_of_not_lt hge
      refine ⟨⟨i.val - m, hpad⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le hm_le)⟩
  dsimp only [hammingWeight]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hleft, hright]
  rfl

/-- The joint padding map `(r, x') ↦ padCube q n r x'` is injective for `q ≥ 2`, `q - 2 ≤ n`. -/
theorem padCube_injective {q n : Nat} (hq : 2 ≤ q) (hn : q - 2 ≤ n) :
    Function.Injective (fun p : Fin (q - 1) × Cube (n - (q - 2)) => padCube q n p.1 p.2) := by
  rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ hEq
  have hx : x₁ = x₂ := by
    funext j
    have hj := congrFun hEq ⟨j.val, by omega⟩
    simpa [padCube, j.isLt] using hj
  subst hx
  have hw := congrArg hammingWeight hEq
  rw [hammingWeight_padCube hq hn r₁ x₁, hammingWeight_padCube hq hn r₂ x₁] at hw
  have hr : r₁ = r₂ := Fin.ext (by omega)
  subst hr
  rfl

/-- Restricting any degree-`≤ d` polynomial along `padCube q n r` stays in `PolyLe K (n - (q - 2)) d`. -/
theorem polyLe_comp_padCube (K : Type*) [Field K] {q n d : Nat}
    (r : Fin (q - 1)) {P : FuncSpace K n} (hP : P ∈ PolyLe K n d) :
    (fun x' : Cube (n - (q - 2)) => P (padCube q n r x')) ∈ PolyLe K (n - (q - 2)) d := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨⟨T, hT⟩, rfl⟩
    let m := n - (q - 2)
    have hprod : (fun x' : Cube m => monomialFun K T (padCube q n r x')) =
        ∏ i ∈ T, (fun x' : Cube m => boolToField K (padCube q n r x' i)) := by
      funext x'
      rw [Finset.prod_apply]
      rfl
    rw [hprod]
    have hmem := polyLe_prod_mem K T
      (fun i => fun x' : Cube m => boolToField K (padCube q n r x' i))
      (fun i => if i.val < m then 1 else 0)
      (fun i _ => by
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceIte]
          have hEq : (fun x' : Cube m => boolToField K (padCube q n r x' i)) =
              (fun x' : Cube m => boolToField K (x' ⟨i.val, hi⟩)) := by
            funext x'; simp [padCube, m, hi]
          rw [hEq]
          exact coord_mem_polyLe K ⟨i.val, hi⟩
        · simp only [hi, ↓reduceIte]
          have hEq : (fun x' : Cube m => boolToField K (padCube q n r x' i)) =
              (fun _ : Cube m => boolToField K (decide (i.val - m < r.val))) := by
            funext x'; simp [padCube, m, hi]
          rw [hEq]
          exact const_mem_polyLe K m 0 _)
    have hdeg : (∑ i ∈ T, if i.val < m then 1 else 0) ≤ d := by
      calc (∑ i ∈ T, if i.val < m then 1 else 0)
          ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
        _ = T.card := by simp
        _ ≤ d := hT
    exact polyLe_mono K hdeg hmem
  | zero =>
    have h0 : (fun x' : Cube (n - (q - 2)) => (0 : FuncSpace K n) (padCube q n r x')) = 0 := rfl
    rw [h0]
    exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c f _ ih =>
    exact Submodule.smul_mem _ c ih

/-- **Shift-Padding `MOD_q` Error Bound Given a Nontrivial `q`-th Root of Unity:**
If `K` has `ω` with `ω^q = 1` and `ω ≠ 1`, `q ≥ 2`, `q - 2 ≤ n`, and `P ∈ PolyLe K n d` agrees
with `modQFun K q n` on `S`, then `2^m - binomSum m ((m + d) / 2) ≤ |Sᶜ|` where `m = n - (q - 2)`. -/
theorem smol93_modQ_approx_lb_with_root (K : Type*) [Field K] {ω : K} {q n d : Nat}
    (hq : 2 ≤ q) (hn : q - 2 ≤ n) (hωq : ω ^ q = 1) (hωne : ω ≠ 1)
    (P : FuncSpace K n) (hP : P ∈ PolyLe K n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun K q n x) :
    2 ^ (n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ Sᶜ.card := by
  let m := n - (q - 2)
  let Ir : Fin (q - 1) → FuncSpace K m := fun r x' => 1 - P (padCube q n r x')
  have hIr_mem : ∀ r : Fin (q - 1), Ir r ∈ PolyLe K m d := fun r =>
    Submodule.sub_mem _ (one_mem_polyLe K m d) (polyLe_comp_padCube K r hP)
  let Irem : FuncSpace K m := 1 - ∑ r : Fin (q - 1), Ir r
  have hIrem_mem : Irem ∈ PolyLe K m d :=
    Submodule.sub_mem _ (one_mem_polyLe K m d) (Submodule.sum_mem _ fun r _ => hIr_mem r)
  let Q : FuncSpace K m :=
    ω • Irem + ∑ r : Fin (q - 1), (ω ^ ((q - r.val) % q)) • Ir r
  have hQ_mem : Q ∈ PolyLe K m d :=
    Submodule.add_mem _ (Submodule.smul_mem _ ω hIrem_mem)
      (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hIr_mem r))
  let T : Finset (Cube m) := Finset.univ.filter (fun x' => ∀ r : Fin (q - 1), padCube q n r x' ∈ S)
  have hQ_agree : ∀ x' ∈ T, Q x' = rootCharFun ω m x' := by
    intro x' hx'
    have hall : ∀ r : Fin (q - 1), padCube q n r x' ∈ S := (Finset.mem_filter.mp hx').2
    have hIr_val : ∀ r : Fin (q - 1),
        Ir r x' = if (hammingWeight x' + r.val) % q = 0 then 1 else 0 := by
      intro r
      dsimp only [Ir]
      rw [hagree _ (hall r)]
      dsimp only [modQFun, modQBool]
      rw [hammingWeight_padCube hq hn r x']
      by_cases h0 : (hammingWeight x' + r.val) % q = 0 <;> simp [h0]
    have hω_mod : ω ^ hammingWeight x' = ω ^ (hammingWeight x' % q) := by
      conv_lhs => rw [← Nat.div_add_mod (hammingWeight x') q]
      rw [pow_add, pow_mul, hωq, one_pow, one_mul]
    dsimp only [Q, Irem, rootCharFun]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Finset.sum_apply,
      smul_eq_mul]
    rw [hω_mod]
    set w := hammingWeight x' % q with hw_def
    have hw_lt : w < q := Nat.mod_lt _ (by omega)
    have hIr_w : ∀ r : Fin (q - 1), Ir r x' = if (w + r.val) % q = 0 then 1 else 0 := by
      intro r
      rw [hIr_val r]
      have hmod : (hammingWeight x' + r.val) % q = (w + r.val) % q := by
        rw [hw_def, Nat.mod_add_mod]
      rw [hmod]
    by_cases hw0 : w = 0
    · let r0 : Fin (q - 1) := ⟨0, by omega⟩
      have huniq : ∀ r : Fin (q - 1), r ≠ r0 → Ir r x' = 0 := by
        intro r hne
        rw [hIr_w r, hw0, Nat.zero_add]
        have hpos : 0 < r.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
        have hlt : r.val < q := by omega
        rw [Nat.mod_eq_of_lt hlt]
        simp [Nat.ne_of_gt hpos]
      have hr0_val : Ir r0 x' = 1 := by rw [hIr_w r0, hw0]; simp [r0]
      have hsum1 : ∑ r : Fin (q - 1), Ir r x' = 1 := by
        rw [Finset.sum_eq_single r0 (fun r _ hne => huniq r hne) (by simp), hr0_val]
      have hsum2 : ∑ r : Fin (q - 1), ω ^ ((q - r.val) % q) * Ir r x' = 1 := by
        rw [Finset.sum_eq_single r0
          (fun r _ hne => by rw [huniq r hne, mul_zero]) (by simp), hr0_val]
        simp [r0]
      rw [hsum1, hsum2, hw0]
      ring
    · by_cases hw1 : w = 1
      · have hall0 : ∀ r : Fin (q - 1), Ir r x' = 0 := by
          intro r
          rw [hIr_w r, hw1]
          have hlt : 1 + r.val < q := by omega
          rw [Nat.mod_eq_of_lt hlt]
          simp
        have hsum1 : ∑ r : Fin (q - 1), Ir r x' = 0 := Finset.sum_eq_zero fun r _ => hall0 r
        have hsum2 : ∑ r : Fin (q - 1), ω ^ ((q - r.val) % q) * Ir r x' = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hall0 r, mul_zero]
        rw [hsum1, hsum2, hw1]
        ring
      · let rw0 : Fin (q - 1) := ⟨q - w, by omega⟩
        have huniq : ∀ r : Fin (q - 1), r ≠ rw0 → Ir r x' = 0 := by
          intro r hne
          rw [hIr_w r]
          have hne_val : w + r.val ≠ q := by
            intro heq
            exact hne (Fin.ext (by dsimp [rw0]; omega))
          have hnz : (w + r.val) % q ≠ 0 := by
            intro h0
            have hlt2q : w + r.val < 2 * q := by omega
            have hpos : 0 < w + r.val := by omega
            rcases Nat.dvd_iff_mod_eq_zero.mpr h0 with ⟨k, hk⟩
            rcases k with _ | _ | k
            · omega
            · omega
            · have : 2 * q ≤ q * (k + 1 + 1) := by
                calc 2 * q = q * 2 := by ring
                  _ ≤ q * (k + 1 + 1) := Nat.mul_le_mul_left q (by omega)
              omega
          simp [hnz]
        have hrw_val : Ir rw0 x' = 1 := by
          rw [hIr_w rw0]
          have hadd : w + rw0.val = q := by dsimp [rw0]; omega
          rw [hadd]
          simp
        have hsum1 : ∑ r : Fin (q - 1), Ir r x' = 1 := by
          rw [Finset.sum_eq_single rw0 (fun r _ hne => huniq r hne) (by simp), hrw_val]
        have hsum2 : ∑ r : Fin (q - 1), ω ^ ((q - r.val) % q) * Ir r x' = ω ^ w := by
          rw [Finset.sum_eq_single rw0
            (fun r _ hne => by rw [huniq r hne, mul_zero]) (by simp), hrw_val, mul_one]
          have hsub : (q - rw0.val) % q = w := by
            dsimp [rw0]
            rw [Nat.sub_sub_self (le_of_lt hw_lt), Nat.mod_eq_of_lt hw_lt]
          rw [hsub]
        rw [hsum1, hsum2]
        ring
  have hT_lb := (smol93_rootChar_approx_lb K (by omega) hωq hωne Q hQ_mem T hQ_agree).2
  have hT_le_S : Tᶜ.card ≤ Sᶜ.card := by
    have hex : ∀ x' ∈ Tᶜ, ∃ r : Fin (q - 1), padCube q n r x' ∈ Sᶜ := by
      intro x' hx'
      simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      push Not at hx'
      rcases hx' with ⟨r, hr⟩
      exact ⟨r, Finset.mem_compl.mpr hr⟩
    choose rfn hrfn using hex
    apply Finset.card_le_card_of_injOn
      (fun x' => if hx' : x' ∈ Tᶜ then padCube q n (rfn x' hx') x' else fun _ => false)
    · intro x' hx'
      have hx'f : x' ∈ Tᶜ := Finset.mem_coe.mp hx'
      simp only [hx'f, ↓reduceDIte]
      exact Finset.mem_coe.mpr (hrfn x' hx'f)
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hx₁f : x₁ ∈ Tᶜ := Finset.mem_coe.mp hx₁
      have hx₂f : x₂ ∈ Tᶜ := Finset.mem_coe.mp hx₂
      simp only [hx₁f, hx₂f, ↓reduceDIte] at hEq
      have hinj : (rfn x₁ hx₁f, x₁) = (rfn x₂ hx₂f, x₂) :=
        padCube_injective hq hn hEq
      exact congrArg Prod.snd hinj
  exact le_trans hT_lb hT_le_S

/-- Helper lifting `smol93_modQ_approx_lb_with_root` along a field homomorphism `φ : F →+* K`. -/
theorem smol93_modQ_approx_lb_via_ext (F K : Type*) [Field F] [Field K] {q r n d : Nat}
    (hq : 2 ≤ q) (hn : q - 2 ≤ n) (hrdvd : r ∣ q)
    (φ : F →+* K) (ω : K) (hωr : ω ^ r = 1) (hωne : ω ≠ 1)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun F q n x) :
    2 ^ (n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ Sᶜ.card := by
  have hωq : ω ^ q = 1 := by
    rcases hrdvd with ⟨k, rfl⟩
    rw [pow_mul, hωr, one_pow]
  have hPK : (fun x : Cube n => φ (P x)) ∈ PolyLe K n d := polyLe_comp_ringHom φ hP
  have hagreeK : ∀ x ∈ S, φ (P x) = modQFun K q n x := by
    intro x hx
    rw [hagree x hx]
    exact map_boolToField φ (modQBool q n x)
  exact smol93_modQ_approx_lb_with_root K hq hn hωq hωne (fun x => φ (P x)) hPK S hagreeK

/-- **Smolensky Universal `MOD_q` Approximation Lower Bound Over Arbitrary Fields `F`:**
Over any field `F`, for any `q ≥ 2` having a divisor `r ∣ q` with `2 ≤ r` and `(r : F) ≠ 0`
(for example, any `q` not divisible by `char(F)`, or any composite `q` not a power of `char(F)`),
every `P ∈ PolyLe F n d` agreeing with `modQFun F q n` on `S` (with `q - 2 ≤ n`) satisfies:
`2^(n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ |Sᶜ|`. -/
theorem smol93_modQ_approx_lb (F : Type*) [Field F] {q r n d : Nat}
    (hq : 2 ≤ q) (hn : q - 2 ≤ n) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun F q n x) :
    2 ^ (n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ Sᶜ.card := by
  obtain ⟨K, hK, φ, ω, hωr, hωne⟩ := exists_nontrivial_root_of_unity_ext F hr2 hrF
  exact @smol93_modQ_approx_lb_via_ext F K _ hK q r n d hq hn hrdvd φ ω hωr hωne P hP S hagree

/-- Exact polynomial representation of `MOD_q` over any field `F` where `q` has a divisor `r ≥ 2`
with `(r : F) ≠ 0` requires degree `d ≥ n - (q - 2)`. -/
theorem smol93_modQ_exact_degree_lb (F : Type*) [Field F] {q r n d : Nat}
    (hq : 2 ≤ q) (hn : q - 2 ≤ n) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (hexact : ∀ x : Cube n, P x = modQFun F q n x) :
    n - (q - 2) ≤ d := by
  by_contra hlt
  push Not at hlt
  have hlb := smol93_modQ_approx_lb F hq hn hr2 hrdvd hrF P hP Finset.univ (fun x _ => hexact x)
  have hcompl : (Finset.univ : Finset (Cube n))ᶜ.card = 0 := by simp
  rw [hcompl] at hlb
  have hstrict : binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) < 2 ^ (n - (q - 2)) :=
    binomSum_lt_pow_two (by omega)
  omega

/-- Quantitative error-fraction bound for `MOD_q`: whenever `c^2 * (d + 2)^2 ≤ n - (q - 2) + 1`,
`(c - 1) * 2^n ≤ 2 * c * 2^(q - 2) * |Sᶜ|`. -/
theorem smol93_modQ_error_fraction_ge (F : Type*) [Field F] {q r n d c : Nat}
    (hq : 2 ≤ q) (hn : q - 2 ≤ n) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0)
    (hc : c ^ 2 * (d + 2) ^ 2 ≤ n - (q - 2) + 1)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun F q n x) :
    (c - 1) * 2 ^ n ≤ 2 * c * 2 ^ (q - 2) * Sᶜ.card := by
  have hlb := smol93_modQ_approx_lb F hq hn hr2 hrdvd hrF P hP S hagree
  have hfrac := pow_sub_binomSum_half_add_ge_fraction hc
  have hstep : (c - 1) * 2 ^ (n - (q - 2)) ≤ 2 * c * Sᶜ.card :=
    le_trans hfrac (Nat.mul_le_mul_left (2 * c) hlb)
  have hmul := Nat.mul_le_mul_right (2 ^ (q - 2)) hstep
  have hpow : 2 ^ (n - (q - 2)) * 2 ^ (q - 2) = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  calc (c - 1) * 2 ^ n
      = (c - 1) * 2 ^ (n - (q - 2)) * 2 ^ (q - 2) := by rw [← hpow, Nat.mul_assoc]
    _ ≤ 2 * c * Sᶜ.card * 2 ^ (q - 2) := hmul
    _ = 2 * c * 2 ^ (q - 2) * Sᶜ.card := by ring

/-- Dual-polarity (`modQZeroFun`, returning `1` when `q ∣ |x|`) `MOD_q` lower bound over `F`. -/
theorem smol93_modQZero_approx_lb (F : Type*) [Field F] {q r n d : Nat}
    (hq : 2 ≤ q) (hn : q - 2 ≤ n) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQZeroFun F q n x) :
    2 ^ (n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ Sᶜ.card := by
  apply smol93_modQ_approx_lb F hq hn hr2 hrdvd hrF (1 - P)
    (Submodule.sub_mem _ (one_mem_polyLe F n d) hP) S
  intro x hx
  have h1 := congrFun (modQZeroFun_eq_one_sub_modQFun F q n) x
  change 1 - P x = modQFun F q n x
  rw [hagree x hx]
  dsimp only [Pi.sub_apply, Pi.one_apply] at h1
  rw [h1]
  ring

/-- **Prime-Field `MOD_q` Lower Bound over `ZMod p`:**
For any prime `p` and any `q ≥ 2` having a divisor `r ≥ 2` with `¬ p ∣ r` (in particular any
prime `q ≠ p`, or `q = 6` over `𝔽_2` or `𝔽_3`), any `P ∈ PolyLe (ZMod p) n d` agreeing with
`modQFun (ZMod p) q n` on `S` satisfies
`2^(n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ |Sᶜ|`. -/
theorem smol93_modQ_approx_lb_zmod {p q r n d : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hn : q - 2 ≤ n) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hndiv : ¬ p ∣ r)
    (P : FuncSpace (ZMod p) n) (hP : P ∈ PolyLe (ZMod p) n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun (ZMod p) q n x) :
    2 ^ (n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ Sᶜ.card := by
  have hrF : (r : ZMod p) ≠ 0 := by
    intro h0
    exact hndiv ((ZMod.natCast_eq_zero_iff r p).mp h0)
  exact smol93_modQ_approx_lb (ZMod p) hq hn hr2 hrdvd hrF P hP S hagree

/-- Prime-field `MOD_q` lower bound specialized to distinct primes `p ≠ q`. -/
theorem smol93_distinct_prime_modQ_approx_lb_zmod {p q n d : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (hn : q - 2 ≤ n)
    (P : FuncSpace (ZMod p) n) (hP : P ∈ PolyLe (ZMod p) n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun (ZMod p) q n x) :
    2 ^ (n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ Sᶜ.card := by
  have hndiv : ¬ p ∣ q := by
    intro hdvd
    rcases hq.eq_one_or_self_of_dvd p hdvd with hp1 | hpq
    · exact (Fact.out : p.Prime).ne_one hp1
    · exact hne hpq
  exact smol93_modQ_approx_lb_zmod hq.two_le hn hq.two_le (dvd_refl q) hndiv P hP S hagree

/-- Dedicated corollary: `PARITY_n` over `𝔽_3 = ZMod 3` satisfies
`2^n - binomSum n ((n + d) / 2) ≤ |Sᶜ|`. -/
theorem smol93_parity_approx_lb_zmod3 {n d : Nat}
    (P : FuncSpace (ZMod 3) n) (hP : P ∈ PolyLe (ZMod 3) n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = parityFun (ZMod 3) n x) :
    S.card ≤ binomSum n ((n + d) / 2) ∧ 2 ^ n - binomSum n ((n + d) / 2) ≤ Sᶜ.card :=
  smol93_parity_approx_lb (ZMod 3) (by decide) P hP S hagree

/-- Dedicated corollary: `MOD_3` over `𝔽_2 = ZMod 2` (for `n ≥ 1`) satisfies
`2^(n - 1) - binomSum (n - 1) ((n - 1 + d) / 2) ≤ |Sᶜ|`. -/
theorem smol93_mod3_approx_lb_zmod2 {n d : Nat} (hn : 1 ≤ n)
    (P : FuncSpace (ZMod 2) n) (hP : P ∈ PolyLe (ZMod 2) n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun (ZMod 2) 3 n x) :
    2 ^ (n - 1) - binomSum (n - 1) ((n - 1 + d) / 2) ≤ Sᶜ.card :=
  smol93_distinct_prime_modQ_approx_lb_zmod (p := 2) (q := 3)
    Nat.prime_three (by decide) hn P hP S hagree

end PNP.Smol93ExactModAndMajDegreeCore
