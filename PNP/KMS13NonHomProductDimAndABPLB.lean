/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KMS13MaxRankMatrixCore
import PNP.CM14AlonNogaAndLovaszShifts
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Floor

/-!
# Bounded Product-Dim Depth-3 & Partitioned ABP Lower Bounds (`KMS13` Sections 5 & 7)

This module formalizes Sections 5 and 7 of Mrinal Kumar, Gaurav Maheshwari, and Jayalal Sarma M.N.
(*Arithmetic Circuit Lower Bounds via MaxRank*, `arXiv:1302.3308v1`; *COCOON '13*,
`doi:10.1007/978-3-642-39206-1_56`; *ACM Trans. Comput. Theory* 8(3):11,
`doi:10.1145/2898437`), with zero black boxes:

1. **Fischer Polarization Identity & Small-Characteristic Witness (`Lemma 5.2`):**
   - Proves the ring-level polarization identity `fischer_identity_ring` over every `[CommRing R]`
     and derives the product-of-linear-forms power expansion `fischer_identity_field` whenever
     `ringChar F = 0 ∨ d < ringChar F` (`(d! : F) ≠ 0`).
   - Exhibits `fischer_char2_d2_failure` showing that `x₀ x₁` cannot be written as any `𝔽₂`-linear
     combination of squares `(c₀ + c₁ x₀ + c₂ x₁)²`, forcing the characteristic side condition.
2. **Depth-3 Circuits of Bounded Product Dimension & Total Dimension (`Lemmas 5.3–5.7`, `Thm 5.6`):**
   - Proves weak-composition counting `card_weakCompSet` (`Nat.choose (d + r) r`), homogeneous
     degree-`d` component extraction (`Observation 5.1`), `Lemma 5.3` (`span` of `C(d + r, r)`
     `d`-th powers), `Lemma 5.4` (`maxRank (l ^ t) ≤ t + 1`), `Lemma 5.5` (`maxRank ≤ C.size *
     (d + 1) * C(d + r, r)` for product dimension `r`), and `Lemma 5.7` (`(d + 1) * C(d + r, r)`
     for total dimension `r`).
   - Defines the explicit degree-`2k = n/2` polynomial `kms13QPoly F k` (`4 ∣ n`, `44 ≤ n`),
     establishes `kms13_binom_ineq` (alongside `kms13_n40_bound_fails` witnessing the sharp failure
     `184756 ≤ 223146` at `n = 40`), and proves `Theorem 5.6` (`2 ^ (n / 40) < C.size`) and
     `Lemma 5.7` total-dimension impossibility (`r ≤ n / 10`) when `ringChar F = 0 ∨ n / 2 < ringChar F`.
3. **Partitioned Homogeneous ABPs (`Definition 2.3`, `Theorem 7.1`):**
   - Formalizes `HomogABP`, `IsPartitionedABP`, and `Theorem 7.1` (`2 ^ ⌈α n⌉ ≤ B.levelSize i ≤ B.size`)
     for every `IsFullMaxRank` polynomial (`0 < α < 1`).
4. **Full-Rank Homogeneous Existence & Characteristic-2 Separation (`0` Black Boxes):**
   - Proves homogeneous degree-`n` `IsFullRank` and `IsFullMaxRank` existence for every field
     `|F| > Nat.choose (2 * n) n` (and any infinite field) via `alonNullstellensatz`, plus concrete
     `𝔽₅` degree-2 full-rank (`f5_deg2_homog_fullMaxRank`) vs. `𝔽₂` impossibility
     (`zmod2_deg2_homog_no_fullMaxRank`).
-/

set_option autoImplicit false

namespace PNP.KMS13NonHomProductDimAndABPLB

open scoped BigOperators
open Matrix
open PNP.KMS13MaxRankMatrixCore
open PNP.PartialDerivMatrixRankBounds
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.CM14AlonNogaAndLovaszShifts
open PNP.MultilinearFormulaAndLogProdCore

/-! ## Section 1: Fischer Identity and Characteristic Guard (`Lemma 5.2`) -/

section FischerIdentity

/-- Over any commutative field `[Field F]`, if `ringChar F = 0 ∨ d < ringChar F`, then
`(Nat.factorial d : F) ≠ 0`. -/
theorem factorial_ne_zero_of_char (F : Type) [Field F] :
    ∀ {d : Nat}, ringChar F = 0 ∨ d < ringChar F → (Nat.factorial d : F) ≠ 0
  | 0, _ => by simp
  | k + 1, hc => by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_ne_zero_iff]
      refine ⟨?_, factorial_ne_zero_of_char F (hc.elim Or.inl fun h => Or.inr (Nat.lt_of_succ_lt h))⟩
      intro hk
      rw [ringChar.spec] at hk
      rcases hc with h0 | hlt
      · rw [h0, zero_dvd_iff] at hk
        omega
      · have hle := Nat.le_of_dvd (Nat.succ_pos k) hk
        omega

/-- Sign-flip pairing helper: if `a ∉ U`, then summing `(-1)^(d - S.card)` over all subsets
`S ⊆ Finset.univ` containing `U` gives `0` in every commutative ring `R`. -/
private theorem sum_neg_one_pow_sdiff_eq_zero {R : Type} [CommRing R] {d : Nat}
    {U : Finset (Fin d)} {a : Fin d} (ha : a ∉ U) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (U ⊆ ·),
      (-1 : R) ^ (d - S.card)) = 0 := by
  let A : Finset (Finset (Fin d)) := (Finset.univ : Finset (Finset (Fin d))).filter (U ⊆ ·)
  let A0 := A.filter fun S => a ∉ S
  let A1 := A.filter fun S => a ∈ S
  have himg : A1 = A0.image (insert a) := by
    ext S
    simp only [A1, A0, A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hUS, haS⟩
      refine ⟨S.erase a, ⟨fun x hx => ?_, Finset.notMem_erase a S⟩, Finset.insert_erase haS⟩
      exact Finset.mem_erase.mpr ⟨fun hxa => ha (hxa ▸ hx), hUS hx⟩
    · rintro ⟨T, ⟨hUT, _⟩, rfl⟩
      exact ⟨hUT.trans (Finset.subset_insert a T), Finset.mem_insert_self a T⟩
  have hinj : Set.InjOn (insert a) (A0 : Set (Finset (Fin d))) := by
    intro T1 hT1 T2 hT2 heq
    have ha1 : a ∉ T1 := (Finset.mem_filter.mp hT1).2
    have ha2 : a ∉ T2 := (Finset.mem_filter.mp hT2).2
    have h1 := congrArg (fun X => X.erase a) heq
    simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
  have hpart := (Finset.sum_filter_add_sum_filter_not A (fun S => a ∈ S)
    (fun S => (-1 : R) ^ (d - S.card))).symm
  rw [hpart]
  change (∑ S ∈ A1, (-1 : R) ^ (d - S.card)) + (∑ S ∈ A0, (-1 : R) ^ (d - S.card)) = 0
  rw [himg, Finset.sum_image (fun x hx y hy heq => hinj hx hy heq), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have haT : a ∉ T := (Finset.mem_filter.mp hT).2
  have hcard : T.card < d := by
    have hlt : T ⊂ Finset.univ := (Finset.ssubset_univ_iff).2 fun h => haT (h ▸ Finset.mem_univ a)
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hlt
  rw [Finset.card_insert_of_notMem haT]
  have hstep : d - T.card = (d - (T.card + 1)) + 1 := by omega
  rw [hstep, pow_succ]
  ring

/-- **Ring-Level Fischer Polarization Identity (`Lemma 5.2`):** Over **every** commutative ring `R`,
`∑ S : Finset (Fin d), (-1)^(d - S.card) * (∑ i ∈ S, x i)^d = d! * ∏ i, x i`. -/
theorem fischer_identity_ring {R : Type} [CommRing R] (d : Nat) (x : Fin d → R) :
    (∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) * (∑ i ∈ S, x i) ^ d) =
      (Nat.factorial d : R) * ∏ i : Fin d, x i := by
  classical
  have hexp : ∀ S : Finset (Fin d),
      (∑ i ∈ S, x i) ^ d =
        ∑ f : Fin d → Fin d, if Finset.univ.image f ⊆ S then ∏ k : Fin d, x (f k) else 0 := by
    intro S
    have hs : (∑ i ∈ S, x i) = ∑ i : Fin d, if i ∈ S then x i else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    have hpow : (∑ i : Fin d, if i ∈ S then x i else 0) ^ d =
        ∏ _k : Fin d, ∑ i : Fin d, if i ∈ S then x i else 0 := by
      simp [Finset.prod_const]
    rw [hs, hpow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases himg : Finset.univ.image f ⊆ S
    · rw [ite_eq_left himg]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [ite_eq_left (himg (Finset.mem_image_of_mem f (Finset.mem_univ k)))]
    · rw [ite_eq_right himg]
      rw [Finset.not_subset] at himg
      obtain ⟨i, hi_img, hiS⟩ := himg
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi_img
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hiS)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ f : Fin d → Fin d,
      (∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
        if Finset.univ.image f ⊆ S then ∏ k : Fin d, x (f k) else 0) =
      if Function.Surjective f then ∏ i : Fin d, x i else 0 := by
    intro f
    by_cases hsurj : Function.Surjective f
    · rw [ite_eq_left hsurj]
      have huniv : Finset.univ.image f = Finset.univ := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hsurj i
      rw [huniv, Finset.sum_eq_single Finset.univ]
      · simp only [Finset.Subset.refl, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
          Nat.sub_self, pow_zero, one_mul]
        have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr
          ⟨hsurj, rfl⟩
        exact Fintype.prod_bijective f hbij _ _ fun _ => rfl
      · intro S _ hSne
        have hnsub : ¬ Finset.univ ⊆ S := fun h => hSne (Finset.eq_univ_iff_forall.mpr fun a => h (Finset.mem_univ a))
        rw [ite_eq_right hnsub, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hsurj]
      have hne_univ : Finset.univ.image f ≠ Finset.univ := by
        intro heq
        apply hsurj
        intro a
        have hm : a ∈ Finset.univ.image f := by rw [heq]; exact Finset.mem_univ a
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨k, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin d, a ∉ Finset.univ.image f := by
        by_contra hall
        push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      have hfactor :
          (∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
            if Finset.univ.image f ⊆ S then ∏ k : Fin d, x (f k) else 0) =
          (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (Finset.univ.image f ⊆ ·),
            (-1 : R) ^ (d - S.card)) * ∏ k : Fin d, x (f k) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> ring
      rw [hfactor, sum_neg_one_pow_sdiff_eq_zero ha, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  let e : Equiv.Perm (Fin d) ≃ { f : Fin d → Fin d // Function.Surjective f } :=
    { toFun := fun σ => ⟨σ, σ.surjective⟩
      invFun := fun f => Equiv.ofBijective f.1
        ((Fintype.bijective_iff_surjective_and_card f.1).mpr ⟨f.2, rfl⟩)
      left_inv := fun σ => by ext i; rfl
      right_inv := fun f => by ext i; rfl }
  have hcard : ((Finset.univ : Finset (Fin d → Fin d)).filter Function.Surjective).card =
      Nat.factorial d := by
    rw [← Fintype.card_coe]
    have hbij : ↥((Finset.univ : Finset (Fin d → Fin d)).filter Function.Surjective) ≃
        { f : Fin d → Fin d // Function.Surjective f } :=
      { toFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
        invFun := fun f => ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr hbij, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]

/-- **Lemma 5.2 (`KMS13`):** Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, any product
of `d` polynomials splits as a linear combination of `2 ^ d` `d`-th powers. -/
theorem fischer_identity_field {F : Type} [Field F] {N d : Nat}
    (hc : ringChar F = 0 ∨ d < ringChar F) (l : Fin d → MvPolynomial (Fin N) F) :
    ∏ i : Fin d, l i =
      ∑ S : Finset (Fin d),
        MvPolynomial.C ((Nat.factorial d : F)⁻¹ * (-1 : F) ^ (d - S.card)) *
          (∑ i ∈ S, l i) ^ d := by
  have hne : (Nat.factorial d : F) ≠ 0 := factorial_ne_zero_of_char F hc
  have hring := fischer_identity_ring d l
  have hring' : (∑ S : Finset (Fin d),
      MvPolynomial.C ((-1 : F) ^ (d - S.card)) * (∑ i ∈ S, l i) ^ d) =
      MvPolynomial.C (Nat.factorial d : F) * ∏ i : Fin d, l i := by
    simpa [map_neg, map_one, map_pow, map_natCast] using hring
  calc ∏ i : Fin d, l i
      = MvPolynomial.C ((Nat.factorial d : F)⁻¹) *
          (MvPolynomial.C (Nat.factorial d : F) * ∏ i : Fin d, l i) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    _ = MvPolynomial.C ((Nat.factorial d : F)⁻¹) *
          (∑ S : Finset (Fin d),
            MvPolynomial.C ((-1 : F) ^ (d - S.card)) * (∑ i ∈ S, l i) ^ d) := by
          rw [← hring']
    _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← mul_assoc, ← map_mul]

private theorem zmod2_fact_prime : Fact (Nat.Prime 2) := ⟨by decide⟩
private theorem zmod5_fact_prime : Fact (Nat.Prime 5) := ⟨by decide⟩
private theorem zmod2_neg_one_eq_one : (-1 : ZMod 2) = 1 := by decide
private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide
private theorem zmod2_fact_two_eq_zero : ((Nat.factorial 2 : Nat) : ZMod 2) = 0 := by decide
private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private theorem zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

private theorem mv_coeff_add' {F : Type} [CommSemiring F] {N : Nat}
    (p q : MvPolynomial (Fin N) F) (μ : Fin N →₀ Nat) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := rfl

/-- **Characteristic-2 Counterexample to Fischer Identity (`Lemma 5.2`):**
Over `𝔽₂ = ZMod 2` at `d = 2`: (1) the literal Fischer alternating sum vanishes (`0 ≠ X 0 * X 1`),
and (2) `X 0 * X 1` is not in the `𝔽₂`-linear span of any squares `(c₀ + c₁ X₀ + c₂ X₁)²`. -/
theorem fischer_char2_d2_failure :
    letI : Fact (Nat.Prime 2) := zmod2_fact_prime
    let X0 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
    ((∑ S : Finset (Fin 2), MvPolynomial.C ((-1 : ZMod 2) ^ (2 - S.card)) *
        (∑ i ∈ S, (![X0, X1] i)) ^ 2) = 0 ∧ X0 * X1 ≠ 0) ∧
    (∀ (k : Nat) (w : Fin k → ZMod 2) (c a b : Fin k → ZMod 2),
      (∑ j : Fin k, MvPolynomial.C (w j) *
        (MvPolynomial.C (c j) + MvPolynomial.C (a j) * X0 + MvPolynomial.C (b j) * X1) ^ 2) ≠
        X0 * X1) := by
  have : Fact (Nat.Prime 2) := zmod2_fact_prime
  dsimp only
  constructor
  · constructor
    · have hid := fischer_identity_ring (R := MvPolynomial (Fin 2) (ZMod 2)) 2
        ![MvPolynomial.X 0, MvPolynomial.X 1]
      have hC : (∑ S : Finset (Fin 2), (-1 : MvPolynomial (Fin 2) (ZMod 2)) ^ (2 - S.card) *
          (∑ i ∈ S, ![MvPolynomial.X 0, MvPolynomial.X 1] i) ^ 2) =
          ∑ S : Finset (Fin 2), MvPolynomial.C ((-1 : ZMod 2) ^ (2 - S.card)) *
          (∑ i ∈ S, ![MvPolynomial.X 0, MvPolynomial.X 1] i) ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [map_pow, map_neg, map_one]
      rw [← hC, hid]
      have h2 := zmod2_fact_two_eq_zero
      have hnat2 : (Nat.factorial 2 : MvPolynomial (Fin 2) (ZMod 2)) =
          MvPolynomial.C ((Nat.factorial 2 : Nat) : ZMod 2) := (map_natCast MvPolynomial.C _).symm
      rw [hnat2, h2, map_zero, zero_mul]
    · intro h
      have hc := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) =>
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
      have h1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (ZMod 2)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, ite_eq_left rfl]
      rw [h1] at hc
      exact one_ne_zero (hc.trans rfl)
  · intro k w c a b heq
    let μ : Fin 2 →₀ Nat := Finsupp.single 0 1 + Finsupp.single 1 1
    have hcoeff_sq : ∀ (c₀ a₀ b₀ : ZMod 2),
        ((MvPolynomial.C c₀ + MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C b₀ * MvPolynomial.X (1 : Fin 2)) ^ 2).coeff μ = 0 := by
      intro c₀ a₀ b₀
      let A : MvPolynomial (Fin 2) (ZMod 2) :=
        MvPolynomial.C c₀ + MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2)
      let B : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.C b₀ * MvPolynomial.X (1 : Fin 2)
      have h2z := zmod2_two_eq_zero
      have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
        calc (2 : MvPolynomial (Fin 2) (ZMod 2))
            = MvPolynomial.C (2 : ZMod 2) := (map_ofNat MvPolynomial.C 2).symm
          _ = MvPolynomial.C 0 := by rw [h2z]
          _ = 0 := map_zero _
      have hsq : (A + B) ^ 2 = A ^ 2 + B ^ 2 := by
        calc (A + B) ^ 2 = A ^ 2 + 2 * (A * B) + B ^ 2 := by ring
          _ = A ^ 2 + 0 * (A * B) + B ^ 2 := by rw [h2]
          _ = A ^ 2 + B ^ 2 := by simp
      have hA : A ^ 2 =
          MvPolynomial.C c₀ ^ 2 + (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2)) ^ 2 := by
        calc A ^ 2
            = (MvPolynomial.C c₀ + MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2)) ^ 2 := rfl
          _ = MvPolynomial.C c₀ ^ 2 +
                2 * (MvPolynomial.C c₀ * (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2))) +
                (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2)) ^ 2 := by ring
          _ = MvPolynomial.C c₀ ^ 2 +
                0 * (MvPolynomial.C c₀ * (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2))) +
                (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2)) ^ 2 := by rw [h2]
          _ = MvPolynomial.C c₀ ^ 2 + (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2)) ^ 2 := by ring
      change ((A + B) ^ 2).coeff μ = 0
      rw [hsq, hA, mv_coeff_add', mv_coeff_add', ← map_pow, MvPolynomial.coeff_C, ite_eq_right]
      · have h0_coeff : ((MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2)) ^ 2).coeff μ = 0 := by
          rw [mul_pow, ← map_pow, MvPolynomial.coeff_C_mul, MvPolynomial.X,
            MvPolynomial.monomial_pow, one_pow, MvPolynomial.coeff_monomial, ite_eq_right]
          · simp
          · intro h
            have h0 := DFunLike.congr_fun h 0
            simp [μ] at h0
        have h1_coeff : (B ^ 2).coeff μ = 0 := by
          dsimp only [B]
          rw [mul_pow, ← map_pow, MvPolynomial.coeff_C_mul, MvPolynomial.X,
            MvPolynomial.monomial_pow, one_pow, MvPolynomial.coeff_monomial, ite_eq_right]
          · simp
          · intro h
            have h1 := DFunLike.congr_fun h 1
            simp [μ] at h1
        rw [h0_coeff, h1_coeff, add_zero, zero_add]
      · intro h
        have h0 := DFunLike.congr_fun h 0
        simp [μ] at h0
    have hsum : (∑ j : Fin k, MvPolynomial.C (w j) *
        (MvPolynomial.C (c j) + MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2)) ^ 2).coeff μ = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, hcoeff_sq, mul_zero]
    have hprod : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) (ZMod 2)).coeff μ = 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
    have hc := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) => p.coeff μ) heq
    rw [hsum, hprod] at hc
    exact zero_ne_one hc

end FischerIdentity

/-! ## Section 2: Product Dimension, Total Dimension, and `Q(X)` Lower Bounds (`§5`) -/

section BoundedProductDim

/-- Homogeneous linear part `∑ i : Fin N, C (L.coeffs i) * X i` of an affine `LinearForm`. -/
noncomputable def linearFormHomogPart {F : Type} [CommSemiring F] {N : Nat}
    (L : LinearForm F N) : MvPolynomial (Fin N) F :=
  ∑ i : Fin N, MvPolynomial.C (L.coeffs i) * MvPolynomial.X i

/-- `L.toMvPoly = MvPolynomial.C L.const + linearFormHomogPart L`. -/
theorem linearForm_toMvPoly_eq_C_add_homogPart {F : Type} [CommSemiring F] {N : Nat}
    (L : LinearForm F N) :
    L.toMvPoly = MvPolynomial.C L.const + linearFormHomogPart L := rfl

/-- `linearFormHomogPart L` is homogeneous of degree `1`. -/
theorem linearFormHomogPart_isHomogeneous {F : Type} [CommSemiring F] {N : Nat}
    (L : LinearForm F N) : (linearFormHomogPart L).IsHomogeneous 1 := by
  unfold linearFormHomogPart
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin N) (L.coeffs i)).mul
    (MvPolynomial.isHomogeneous_X F i)

/-- Degree-1 homogeneous component of `L.toMvPoly` is `linearFormHomogPart L`. -/
theorem homogeneousComponent_one_linearForm {F : Type} [CommRing F] {N : Nat}
    (L : LinearForm F N) :
    MvPolynomial.homogeneousComponent 1 L.toMvPoly = linearFormHomogPart L := by
  rw [linearForm_toMvPoly_eq_C_add_homogPart, map_add]
  have hc : MvPolynomial.homogeneousComponent 1 (MvPolynomial.C L.const : MvPolynomial (Fin N) F) = 0 := by
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin N) L.const)]
    simp
  rw [hc, zero_add, MvPolynomial.homogeneousComponent_eq_self (linearFormHomogPart_isHomogeneous L)]

/-- A `Depth3SPS F N` circuit has **product dimension** at most `r` (`Section 5`) if for every
product gate `G ∈ C.gates`, the linear span of the affine linear forms feeding `G` has dimension
at most `r`. -/
def HasProductDim {F : Type} [Field F] {N : Nat} (C : Depth3SPS F N) (r : Nat) : Prop :=
  ∀ G ∈ C.gates,
    Module.finrank F (Submodule.span F (Set.range fun j : Fin G.factors.length =>
      G.factors[j].toMvPoly)) ≤ r

/-- A `Depth3SPS F N` circuit has **total dimension** at most `r` (`Section 5`) if the linear
span of all affine linear forms appearing across all product gates of `C` has dimension at most `r`. -/
def HasTotalDim {F : Type} [Field F] {N : Nat} (C : Depth3SPS F N) (r : Nat) : Prop :=
  Module.finrank F (Submodule.span F
    (Set.range fun p : (Σ G : {G : Depth3ProdGate F N // G ∈ C.gates}, Fin G.1.factors.length) =>
      p.1.1.factors[p.2].toMvPoly)) ≤ r

/-- Weak compositions of size at most `d` into `r` parts: `γ : Fin r → Fin (d + 1)` with
`∑ a, (γ a).val ≤ d`. -/
def weakCompSet (r d : Nat) : Finset (Fin r → Fin (d + 1)) :=
  Finset.univ.filter fun γ => ∑ a : Fin r, (γ a).val ≤ d

/-- Exact cardinality of `weakCompSet r d`: `Nat.choose (d + r) r`. -/
theorem card_weakCompSet (r d : Nat) : (weakCompSet r d).card = Nat.choose (d + r) r := by
  induction r generalizing d with
  | zero =>
      have hu : weakCompSet 0 d = Finset.univ := by
        ext γ
        simp [weakCompSet]
      rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.choose_zero_right]
      simp
  | succ r ihr =>
      induction d with
      | zero =>
          have hsub : weakCompSet (r + 1) 0 = {fun _ => 0} := by
            ext γ
            simp only [weakCompSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff]
            constructor
            · intro h
              funext a
              exact Fin.ext (h a trivial)
            · rintro rfl a _; rfl
          rw [hsub, Finset.card_singleton, Nat.add_comm 0 (r + 1), Nat.choose_self]
      | succ d ihd =>
          let W0 := (weakCompSet (r + 1) (d + 1)).filter fun γ => (γ 0).val = 0
          let W1 := (weakCompSet (r + 1) (d + 1)).filter fun γ => (γ 0).val ≠ 0
          have hsplit : (weakCompSet (r + 1) (d + 1)).card = W0.card + W1.card := by
            rw [← Finset.card_filter_add_card_filter_not (fun γ => (γ 0).val = 0)]
          let e0 : ↥W0 ≃ ↥(weakCompSet r (d + 1)) :=
            { toFun := fun γ => ⟨fun a => γ.1 a.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hmem := (Finset.mem_filter.mp γ.2).1
                have hsum := (Finset.mem_filter.mp hmem).2
                rw [Fin.sum_univ_succ] at hsum
                exact (Nat.le_add_left _ _).trans hsum⟩⟩
              invFun := fun δ => ⟨Fin.cons 0 δ.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by
                  have hsum := (Finset.mem_filter.mp δ.2).2
                  rw [Fin.sum_univ_succ]
                  simpa using hsum⟩, rfl⟩⟩
              left_inv := fun γ => Subtype.ext (funext fun a => by
                induction a using Fin.cases with
                | zero =>
                    have h0 : (γ.1 0).val = 0 := (Finset.mem_filter.mp γ.2).2
                    exact (Fin.ext h0).symm
                | succ a => rfl)
              right_inv := fun δ => Subtype.ext (funext fun a => rfl) }
          let e1 : ↥W1 ≃ ↥(weakCompSet (r + 1) d) :=
            { toFun := fun γ => ⟨fun a => if ha0 : a = 0 then ⟨(γ.1 0).val - 1, by
                  have := (γ.1 0).isLt; omega⟩ else ⟨(γ.1 a).val, by
                  have hmem := (Finset.mem_filter.mp γ.2).1
                  have hsum := (Finset.mem_filter.mp hmem).2
                  have hnz : (γ.1 0).val ≠ 0 := (Finset.mem_filter.mp γ.2).2
                  have hle : (γ.1 0).val + (γ.1 a).val ≤ d + 1 :=
                    (Finset.add_le_sum (f := fun x : Fin (r + 1) => (γ.1 x).val)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (r + 1)))
                      (Finset.mem_univ a) (Ne.symm ha0)).trans hsum
                  omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hmem := (Finset.mem_filter.mp γ.2).1
                have hsum := (Finset.mem_filter.mp hmem).2
                have hnz : (γ.1 0).val ≠ 0 := (Finset.mem_filter.mp γ.2).2
                rw [Fin.sum_univ_succ] at hsum ⊢
                simp only [↓reduceDIte, Fin.succ_ne_zero]
                omega⟩⟩
              invFun := fun δ =>
                let f : Fin (r + 1) → Fin (d + 1 + 1) := fun a =>
                  if a = 0 then ⟨(δ.1 0).val + 1, by have := (δ.1 0).isLt; omega⟩
                  else ⟨(δ.1 a).val, by have := (δ.1 a).isLt; omega⟩
                ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hsum := (Finset.mem_filter.mp δ.2).2
                  rw [Fin.sum_univ_succ] at hsum ⊢
                  change (f 0).val + ∑ i : Fin r, (f i.succ).val ≤ d + 1
                  simp only [f, ↓reduceIte, Fin.succ_ne_zero]
                  omega⟩, by simp [f]⟩⟩
              left_inv := fun γ => Subtype.ext (funext fun a => by
                have hnz : (γ.1 0).val ≠ 0 := (Finset.mem_filter.mp γ.2).2
                by_cases ha : a = 0
                · subst ha
                  simp only [↓reduceIte, ↓reduceDIte]
                  exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hnz))
                · simp [ha])
              right_inv := fun δ => Subtype.ext (funext fun a => by
                by_cases ha : a = 0
                · subst ha; simp only [↓reduceIte, ↓reduceDIte]; exact Fin.ext (by simp)
                · simp [ha]) }
          have hc0 : W0.card = Nat.choose ((d + 1) + r) r := by
            rw [← Fintype.card_coe, Fintype.card_congr e0, Fintype.card_coe, ihr (d + 1)]
          have hc1 : W1.card = Nat.choose (d + (r + 1)) (r + 1) := by
            rw [← Fintype.card_coe, Fintype.card_congr e1, Fintype.card_coe, ihd]
          rw [hsplit, hc0, hc1]
          have hadd : (d + 1) + (r + 1) = (d + (r + 1)) + 1 := by omega
          have hadd2 : d + (r + 1) = (d + 1) + r := by omega
          rw [hadd, Nat.choose_succ_succ', hadd2, add_comm]

/-- Spanning-tuple extraction: if `W : Submodule F (MvPolynomial (Fin N) F)` is the image of
`Submodule.span F (Set.range f)` under `MvPolynomial.homogeneousComponent 1` and
`Module.finrank F W ≤ r`, then there exist `v : Fin r → MvPolynomial (Fin N) F` with
`(v a).totalDegree ≤ 1` such that every `g ∈ W` is an `F`-linear combination of `v`. -/
private theorem exists_homog_basis_of_finrank_le {F : Type} [Field F] {N r : Nat}
    {ι : Type*} [Finite ι] (f : ι → MvPolynomial (Fin N) F)
    (hfin : Module.finrank F (Submodule.span F (Set.range f)) ≤ r)
    (hhom : ∀ i : ι, (f i).totalDegree ≤ 1) :
    ∃ v : Fin r → MvPolynomial (Fin N) F,
      (∀ a : Fin r, (v a).totalDegree ≤ 1) ∧
      ∀ g ∈ Submodule.span F (Set.range f),
        ∃ c : Fin r → F, g = ∑ a : Fin r, MvPolynomial.C (c a) * v a := by
  classical
  let W := Submodule.span F (Set.range f)
  have : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range f)
  let k := Module.finrank F W
  have hk : k ≤ r := hfin
  let b : Module.Basis (Fin k) F W := Module.finBasis F W
  let v : Fin r → MvPolynomial (Fin N) F := fun a =>
    if h : a.val < k then (b ⟨a.val, h⟩).1 else 0
  have hdegW : ∀ g ∈ W, g.totalDegree ≤ 1 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hhom i
    | zero => simp
    | add x y _ _ hx hy => exact (MvPolynomial.totalDegree_add x y).trans (max_le hx hy)
    | smul c x _ hx => exact (MvPolynomial.totalDegree_smul_le c x).trans hx
  refine ⟨v, fun a => ?_, fun g hg => ?_⟩
  · by_cases ha : a.val < k
    · dsimp only [v]
      rw [dite_eq_left ha]
      exact hdegW _ (b ⟨a.val, ha⟩).2
    · dsimp only [v]
      rw [dite_eq_right ha]
      simp
  · let c : Fin r → F := fun a => if h : a.val < k then b.repr ⟨g, hg⟩ ⟨a.val, h⟩ else 0
    refine ⟨c, ?_⟩
    have hrep := b.sum_repr ⟨g, hg⟩
    have hval := congrArg Subtype.val hrep
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at hval
    have hsum : (∑ a : Fin r, MvPolynomial.C (c a) * v a) =
        ∑ i : Fin k, b.repr ⟨g, hg⟩ i • (b i : MvPolynomial (Fin N) F) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
        (fun a => a.val < k)]
      have hzero : (∑ a ∈ (Finset.univ : Finset (Fin r)).filter (fun a => ¬ a.val < k),
          MvPolynomial.C (c a) * v a) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hnot : ¬ a.val < k := (Finset.mem_filter.mp ha).2
        simp [c, v, hnot]
      rw [hzero, add_zero]
      let e : ↥((Finset.univ : Finset (Fin r)).filter (fun a => a.val < k)) ≃ Fin k :=
        { toFun := fun a => ⟨a.1.val, (Finset.mem_filter.mp a.2).2⟩
          invFun := fun i => ⟨⟨i.val, i.isLt.trans_le hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
          left_inv := fun a => by ext; rfl
          right_inv := fun i => by ext; rfl }
      rw [← Finset.sum_coe_sort, Fintype.sum_equiv e _
        (fun i => b.repr ⟨g, hg⟩ i • (b i : MvPolynomial (Fin N) F)) fun a => ?_]
      have ha : a.1.val < k := (Finset.mem_filter.mp a.2).2
      simp only [c, v, e, Equiv.coe_fn_mk, dite_eq_left ha, MvPolynomial.smul_eq_C_mul]
    exact hval.symm.trans hsum.symm

/-- **Linear-Space Reduction into `weakCompSet r d` Powers (`Lemma 5.3`):**
Under `hc : ringChar F = 0 ∨ d < ringChar F`, any product of `d` elements drawn from the span of
`v : Fin r → MvPolynomial (Fin N) F` lies in the `F`-linear span of
`{(∑ a, ((γ a).val : F) • v a) ^ d | γ ∈ weakCompSet r d}`. -/
private theorem prod_linearSpan_mem_pow_span {F : Type} [Field F] {N r d : Nat}
    (hc : ringChar F = 0 ∨ d < ringChar F) (v : Fin r → MvPolynomial (Fin N) F)
    (α : Fin d → Fin r → F) :
    (∏ u : Fin d, ∑ a : Fin r, MvPolynomial.C (α u a) * v a) ∈
      Submodule.span F (Set.range fun γ : ↥(weakCompSet r d) =>
        (∑ a : Fin r, MvPolynomial.C ((γ.1 a).val : F) * v a) ^ d) := by
  classical
  let W := Submodule.span F (Set.range fun γ : ↥(weakCompSet r d) =>
    (∑ a : Fin r, MvPolynomial.C ((γ.1 a).val : F) * v a) ^ d)
  rw [Fintype.prod_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  have hprod_c : (∏ u ∈ (Finset.univ : Finset (Fin d)), MvPolynomial.C (α u (σ u))) =
      MvPolynomial.C (∏ u : Fin d, α u (σ u)) :=
    (map_prod (MvPolynomial.C : F →+* MvPolynomial (Fin N) F)
      (fun u : Fin d => α u (σ u)) Finset.univ).symm
  rw [hprod_c, ← MvPolynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [fischer_identity_field hc (fun u => v (σ u))]
  refine Submodule.sum_mem _ fun S _ => ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  let γ : Fin r → Fin (d + 1) := fun a =>
    ⟨(S.filter fun u => σ u = a).card, by
      have hcard : (S.filter fun u => σ u = a).card ≤ d :=
        ((Finset.card_filter_le S _).trans (Finset.card_le_univ S)).trans_eq (Fintype.card_fin d)
      omega⟩
  have hγ_mem : γ ∈ weakCompSet r d := by
    simp only [weakCompSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_card : (∑ a : Fin r, (S.filter fun u => σ u = a).card) = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext u
        simp
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    simpa only [γ] using hsum_card.le.trans ((Finset.card_le_univ S).trans_eq (Fintype.card_fin d))
  have hsum_eq : (∑ u ∈ S, v (σ u)) = ∑ a : Fin r, MvPolynomial.C ((γ a).val : F) * v a := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin r)))
      (g := σ) (fun _ _ => Finset.mem_univ _) (fun u => v (σ u))).symm
    have hfib' : (∑ u ∈ S, v (σ u)) = ∑ a : Fin r, ∑ _u ∈ S.filter (fun u => σ u = a), v a := by
      refine hfib.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u hu => ?_)
      rw [(Finset.mem_filter.mp hu).2]
    rw [hfib']
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [γ]
    rw [Finset.sum_const, nsmul_eq_mul, ← map_natCast MvPolynomial.C]
  rw [hsum_eq]
  exact Submodule.subset_span ⟨⟨γ, hγ_mem⟩, rfl⟩

private theorem dependsOnlyOn_pow {F : Type} [CommSemiring F] {N : Nat}
    (p : MvPolynomial (Fin N) F) (V : Finset (Fin N)) (hp : DependsOnlyOn p V) :
    ∀ t : Nat, DependsOnlyOn (p ^ t) V
  | 0 => by rw [pow_zero]; exact dependsOnlyOn_C 1 V
  | t + 1 => by
      rw [pow_succ]
      simpa using dependsOnlyOn_mul (dependsOnlyOn_pow p V hp t) hp

/-- **Lemma 5.4 (`KMS13`):** For any linear form `l` (`l.totalDegree ≤ 1`) and any `t : Nat`,
`maxRank (l ^ t) ≤ t + 1` under any `Y / Z` variable split. -/
theorem maxRank_linear_pow_le {F : Type} [Field F] {mY mZ : Nat}
    (l : MvPolynomial (Fin (mY + mZ)) F) (hl : l.totalDegree ≤ 1) (t : Nat) :
    maxRank (l ^ t) ≤ t + 1 := by
  obtain ⟨lY, lZ, rfl, hY, hZ⟩ := split_linear_form_yz l hl
  rw [add_pow]
  refine (maxRank_finset_sum_le (Finset.range (t + 1)) _).trans ?_
  have hterm : ∀ i ∈ Finset.range (t + 1),
      maxRank (lY ^ i * lZ ^ (t - i) * (t.choose i : MvPolynomial (Fin (mY + mZ)) F)) ≤ 1 := by
    intro i _
    have hC : lY ^ i * lZ ^ (t - i) * (t.choose i : MvPolynomial (Fin (mY + mZ)) F) =
        MvPolynomial.C (t.choose i : F) * (lY ^ i * lZ ^ (t - i)) := by
      rw [map_natCast, mul_comm]
    rw [hC]
    refine (maxRank_C_mul_le _ _).trans ?_
    refine (maxRank_mul_zOnly_le (lY ^ i) (lZ ^ (t - i))
      (dependsOnlyOn_pow lZ _ hZ (t - i))).trans ?_
    have h1 := maxRank_mul_yOnly_le (1 : MvPolynomial (Fin (mY + mZ)) F) (lY ^ i)
      (dependsOnlyOn_pow lY _ hY i)
    simpa using h1
  calc (∑ i ∈ Finset.range (t + 1),
        maxRank (lY ^ i * lZ ^ (t - i) * (t.choose i : MvPolynomial (Fin (mY + mZ)) F)))
      ≤ ∑ _i ∈ Finset.range (t + 1), 1 := Finset.sum_le_sum hterm
    _ = t + 1 := by simp

private theorem list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β]
    (xs : List α) (f : α → β) :
    (xs.map f).prod = ∏ j : Fin xs.length, f xs[j] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact (Fin.prod_univ_succ fun j : Fin (xs.length + 1) => f (x :: xs)[j]).symm

/-- Extract `d`-th homogeneous component of a `Depth3ProdGate` as a sum over `d`-element subsets
of its factors' homogeneous linear parts. -/
private theorem depth3ProdGate_homogeneousComponent {F : Type} [CommRing F] {N : Nat}
    (G : Depth3ProdGate F N) (d : Nat) :
    MvPolynomial.homogeneousComponent d G.toMvPoly =
      ∑ I ∈ (Finset.univ : Finset (Fin G.factors.length)).powersetCard d,
        MvPolynomial.C (G.coeff *
          ∏ j ∈ Finset.univ \ I, G.factors[j].const) *
          ∏ j ∈ I, linearFormHomogPart G.factors[j] := by
  classical
  have hlist : (G.factors.map LinearForm.toMvPoly).prod =
      ∏ j : Fin G.factors.length, G.factors[j].toMvPoly :=
    list_map_prod_eq_fin_prod G.factors LinearForm.toMvPoly
  rw [Depth3ProdGate.toMvPoly, MvPolynomial.homogeneousComponent_C_mul, hlist]
  have hfac : (∏ j : Fin G.factors.length, G.factors[j].toMvPoly) =
      ∏ j : Fin G.factors.length,
        (linearFormHomogPart G.factors[j] + MvPolynomial.C G.factors[j].const) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [linearForm_toMvPoly_eq_C_add_homogPart, add_comm]
  rw [hfac, Finset.prod_add, map_sum]
  have hterm : ∀ I : Finset (Fin G.factors.length),
      MvPolynomial.homogeneousComponent d
        ((∏ j ∈ I, linearFormHomogPart G.factors[j]) *
          ∏ j ∈ Finset.univ \ I, MvPolynomial.C G.factors[j].const) =
      if I.card = d then
        MvPolynomial.C (∏ j ∈ Finset.univ \ I, G.factors[j].const) *
          ∏ j ∈ I, linearFormHomogPart G.factors[j]
      else 0 := by
    intro I
    have hc_eq : (∏ j ∈ Finset.univ \ I,
        (MvPolynomial.C G.factors[j].const : MvPolynomial (Fin N) F)) =
        MvPolynomial.C (∏ j ∈ Finset.univ \ I, G.factors[j].const) :=
      (map_prod MvPolynomial.C (fun j => G.factors[j].const) (Finset.univ \ I)).symm
    rw [hc_eq, mul_comm, MvPolynomial.homogeneousComponent_C_mul]
    have hhomI : (∏ j ∈ I, linearFormHomogPart G.factors[j]).IsHomogeneous I.card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        MvPolynomial.IsHomogeneous.prod I (fun j => linearFormHomogPart G.factors[j]) (fun _ => 1)
          fun j _ => linearFormHomogPart_isHomogeneous G.factors[j]
    rw [MvPolynomial.homogeneousComponent_of_mem hhomI]
    by_cases hId : I.card = d
    · subst hId; simp
    · rw [ite_eq_right (Ne.symm hId), ite_eq_right hId, mul_zero]
  simp_rw [hterm]
  rw [Finset.mul_sum]
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset (Fin G.factors.length)).powerset.filter
      fun I => I.card = d) = Finset.univ.powersetCard d := by
    ext I; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← mul_assoc, ← map_mul]

/-- Any polynomial in the `F`-span of `N_s` generators of `maxRank ≤ B` has `maxRank ≤ N_s * B`. -/
private theorem maxRank_le_of_mem_span_finset {F : Type} [Field F] {mY mZ : Nat}
    {ι : Type*} (S : Finset ι) (g : ι → MvPolynomial (Fin (mY + mZ)) F) (B : Nat)
    (hB : ∀ s ∈ S, maxRank (g s) ≤ B)
    {p : MvPolynomial (Fin (mY + mZ)) F}
    (hp : p ∈ Submodule.span F (Set.range fun s : ↥S => g s.1)) :
    maxRank p ≤ S.card * B := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c, rfl⟩ := hp
  refine (maxRank_finset_sum_le Finset.univ _).trans ?_
  calc (∑ s : ↥S, maxRank (c s • g s.1))
      ≤ ∑ s : ↥S, maxRank (g s.1) := Finset.sum_le_sum fun s _ => maxRank_smul_le (c s) (g s.1)
    _ ≤ ∑ _s : ↥S, B := Finset.sum_le_sum fun s _ => hB s.1 s.2
    _ = S.card * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

private theorem depth3ProdGate_homogComponent_mem_pow_span {F : Type} [Field F] {N d mY mZ r : Nat}
    (hc : ringChar F = 0 ∨ d < ringChar F) (A : Fin N → Fin (mY + mZ))
    (G : Depth3ProdGate F N) (v : Fin r → MvPolynomial (Fin N) F)
    (hspan : ∀ j : Fin G.factors.length,
      linearFormHomogPart G.factors[j] ∈ Submodule.span F (Set.range v)) :
    MvPolynomial.rename A (MvPolynomial.homogeneousComponent d G.toMvPoly) ∈
      Submodule.span F (Set.range fun γ : ↥(weakCompSet r d) =>
        (MvPolynomial.rename A (∑ a : Fin r, MvPolynomial.C ((γ.1 a).val : F) * v a)) ^ d) := by
  classical
  let baseGen : ↥(weakCompSet r d) → MvPolynomial (Fin N) F := fun γ =>
    (∑ a : Fin r, MvPolynomial.C ((γ.1 a).val : F) * v a) ^ d
  let powGen : ↥(weakCompSet r d) → MvPolynomial (Fin (mY + mZ)) F := fun γ =>
    (MvPolynomial.rename A (∑ a : Fin r, MvPolynomial.C ((γ.1 a).val : F) * v a)) ^ d
  have hpowGen_eq : ∀ γ : ↥(weakCompSet r d),
      (MvPolynomial.rename A) (baseGen γ) = powGen γ := fun γ => by
    dsimp only [baseGen, powGen]; exact map_pow _ _ _
  rw [depth3ProdGate_homogeneousComponent G d, map_sum]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hId : I.card = d := (Finset.mem_powersetCard.mp hI).2
  rw [map_mul, MvPolynomial.rename_C, ← MvPolynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have hprod_mem : (∏ j ∈ I, linearFormHomogPart G.factors[j]) ∈
      Submodule.span F (Set.range baseGen) := by
    let eI : Fin d ≃ ↥I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hId])).symm
    have hprod_eq : (∏ j ∈ I, linearFormHomogPart G.factors[j]) =
        ∏ u : Fin d, linearFormHomogPart G.factors[(eI u).1] := by
      rw [← Finset.prod_coe_sort]
      exact (Fintype.prod_equiv eI _ _ fun _ => rfl).symm
    rw [hprod_eq]
    have hα : ∀ u : Fin d, ∃ α : Fin r → F,
        linearFormHomogPart G.factors[(eI u).1] = ∑ a : Fin r, MvPolynomial.C (α a) * v a := by
      intro u
      have hu := hspan (eI u).1
      rw [Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨α, hαeq⟩ := hu
      exact ⟨α, by simpa only [MvPolynomial.smul_eq_C_mul] using hαeq.symm⟩
    choose α hαeq using hα
    have heq_p : (∏ u : Fin d, linearFormHomogPart G.factors[(eI u).1]) =
        ∏ u : Fin d, ∑ a : Fin r, MvPolynomial.C (α u a) * v a :=
      Finset.prod_congr rfl fun u _ => hαeq u
    rw [heq_p]
    exact prod_linearSpan_mem_pow_span hc v α
  have hren := Submodule.apply_mem_span_image_of_mem_span (MvPolynomial.rename A).toLinearMap
    (s := Set.range baseGen) hprod_mem
  have himg : (MvPolynomial.rename A).toLinearMap '' (Set.range baseGen) = Set.range powGen := by
    ext y
    simp only [Set.mem_image, Set.mem_range, AlgHom.toLinearMap_apply]
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩; exact ⟨γ, (hpowGen_eq γ).symm⟩
    · rintro ⟨γ, rfl⟩; exact ⟨baseGen γ, ⟨γ, rfl⟩, hpowGen_eq γ⟩
  simpa only [himg, AlgHom.toLinearMap_apply] using hren

/-- Upper bound for the `d`-th homogeneous component of a `Depth3ProdGate` whose linear forms lie
in an `r`-dimensional subspace. -/
private theorem maxRank_homogComponent_gate_le {F : Type} [Field F] {N d mY mZ r : Nat}
    (hc : ringChar F = 0 ∨ d < ringChar F) (A : Fin N → Fin (mY + mZ))
    (G : Depth3ProdGate F N)
    (v : Fin r → MvPolynomial (Fin N) F) (hv : ∀ a : Fin r, (v a).totalDegree ≤ 1)
    (hspan : ∀ j : Fin G.factors.length,
      linearFormHomogPart G.factors[j] ∈ Submodule.span F (Set.range v)) :
    maxRank (MvPolynomial.rename A (MvPolynomial.homogeneousComponent d G.toMvPoly)) ≤
      (d + 1) * Nat.choose (d + r) r := by
  let powGen : (Fin r → Fin (d + 1)) → MvPolynomial (Fin (mY + mZ)) F := fun γ =>
    (MvPolynomial.rename A (∑ a : Fin r, MvPolynomial.C ((γ a).val : F) * v a)) ^ d
  have hmem : MvPolynomial.rename A (MvPolynomial.homogeneousComponent d G.toMvPoly) ∈
      Submodule.span F (Set.range fun γ : ↥(weakCompSet r d) => powGen γ.1) :=
    depth3ProdGate_homogComponent_mem_pow_span hc A G v hspan
  have hB : ∀ γ ∈ weakCompSet r d, maxRank (powGen γ) ≤ d + 1 := by
    intro γ _
    refine maxRank_linear_pow_le _ ?_ d
    rw [map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
    rw [map_mul, MvPolynomial.rename_C]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_rename_le A (v a)).trans (hv a)
  calc maxRank (MvPolynomial.rename A (MvPolynomial.homogeneousComponent d G.toMvPoly))
      ≤ (weakCompSet r d).card * (d + 1) :=
        maxRank_le_of_mem_span_finset (weakCompSet r d) powGen (d + 1) hB hmem
    _ = (d + 1) * Nat.choose (d + r) r := by rw [card_weakCompSet, Nat.mul_comm]

private theorem sum_maxRank_list_le {F : Type} [Field F] {N d mY mZ : Nat}
    (A : Fin N → Fin (mY + mZ)) (B : Nat) :
    ∀ gs : List (Depth3ProdGate F N),
      (∀ G ∈ gs, maxRank (MvPolynomial.rename A (MvPolynomial.homogeneousComponent d G.toMvPoly)) ≤ B) →
      ((gs.map fun G => maxRank (MvPolynomial.rename A
        (MvPolynomial.homogeneousComponent d G.toMvPoly))).sum) ≤ gs.length * B
  | [], _ => by simp
  | G :: gs, hgs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hG := hgs G (by simp)
      have ih := sum_maxRank_list_le A B gs fun G' hG' => hgs G' (by simp [hG'])
      nlinarith

/-- **Lemma 5.5 (`KMS13`):** Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, if a
depth-3 circuit `C : Depth3SPS F N` computes a degree-`d` homogeneous polynomial and has product
dimension `≤ r`, then `maxRank (rename A C.toMvPoly) ≤ C.size * (d + 1) * Nat.choose (d + r) r`. -/
theorem depth3SPS_productDim_maxRank_le {F : Type} [Field F] {N d mY mZ r : Nat}
    (hc : ringChar F = 0 ∨ d < ringChar F) (A : Fin N → Fin (mY + mZ))
    (C : Depth3SPS F N) (hhom : C.toMvPoly.IsHomogeneous d) (hprod : HasProductDim C r) :
    maxRank (MvPolynomial.rename A C.toMvPoly) ≤ C.size * (d + 1) * Nat.choose (d + r) r := by
  have hcomp : C.toMvPoly = (C.gates.map fun G => MvPolynomial.homogeneousComponent d G.toMvPoly).sum := by
    rw [← MvPolynomial.homogeneousComponent_eq_self hhom, Depth3SPS.toMvPoly, map_list_sum, List.map_map]
    rfl
  rw [hcomp, map_list_sum, List.map_map]
  refine (maxRank_list_sum_le _).trans ?_
  have hgates : ∀ G ∈ C.gates,
      maxRank (MvPolynomial.rename A (MvPolynomial.homogeneousComponent d G.toMvPoly)) ≤
        (d + 1) * Nat.choose (d + r) r := by
    intro G hG
    let homMap := (MvPolynomial.homogeneousComponent 1 : MvPolynomial (Fin N) F →ₗ[F] _)
    have hfin1 : Module.finrank F
        (Submodule.span F (Set.range fun j : Fin G.factors.length =>
          linearFormHomogPart G.factors[j])) ≤ r := by
      have : Module.Finite F (Submodule.span F (Set.range fun j : Fin G.factors.length =>
          G.factors[j].toMvPoly)) := Module.Finite.span_of_finite F (Set.finite_range _)
      have himg : Submodule.span F
          (Set.range fun j : Fin G.factors.length => linearFormHomogPart G.factors[j]) =
          (Submodule.span F (Set.range fun j : Fin G.factors.length => G.factors[j].toMvPoly)).map
            homMap := by
        rw [Submodule.map_span]
        congr 1
        ext y
        simp only [Set.mem_image, Set.mem_range, homMap]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨G.factors[j].toMvPoly, ⟨j, rfl⟩, homogeneousComponent_one_linearForm _⟩
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨j, (homogeneousComponent_one_linearForm _).symm⟩
      rw [himg]
      exact (Submodule.finrank_map_le homMap _).trans (hprod G hG)
    obtain ⟨v, hv, hspan⟩ := exists_homog_basis_of_finrank_le
      (fun j : Fin G.factors.length => linearFormHomogPart G.factors[j]) hfin1 (by
        intro j
        exact (linearFormHomogPart_isHomogeneous G.factors[j]).totalDegree_le)
    refine maxRank_homogComponent_gate_le hc A G v hv fun j => ?_
    rcases hspan _ (Submodule.subset_span ⟨j, rfl⟩) with ⟨c, hc_eq⟩
    dsimp only at hc_eq
    rw [hc_eq]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hsum := sum_maxRank_list_le A ((d + 1) * Nat.choose (d + r) r) C.gates hgates
  calc ((C.gates.map (MvPolynomial.rename A ∘
          fun G => MvPolynomial.homogeneousComponent d G.toMvPoly)).map maxRank).sum
      = (C.gates.map fun G =>
          maxRank (MvPolynomial.rename A (MvPolynomial.homogeneousComponent d G.toMvPoly))).sum := by
          rw [List.map_map]; rfl
    _ ≤ C.gates.length * ((d + 1) * Nat.choose (d + r) r) := hsum
    _ = C.size * (d + 1) * Nat.choose (d + r) r := by
          rw [Depth3SPS.size, mul_assoc]

private theorem submodule_list_sum_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (W : Submodule R M) : ∀ xs : List M, (∀ x ∈ xs, x ∈ W) → xs.sum ∈ W
  | [], _ => W.zero_mem
  | x :: xs, hx =>
      W.add_mem (hx x (by simp)) (submodule_list_sum_mem W xs fun y hy => hx y (by simp [hy]))

/-- **Lemma 5.7 (`KMS13`, Total-Dimension MaxRank Upper Bound):**
Under `ringChar F = 0 ∨ d < ringChar F`, if `C : Depth3SPS F N` computes a degree-`d` homogeneous
polynomial and has total dimension `≤ r`, then
`maxRank (rename A C.toMvPoly) ≤ (d + 1) * Nat.choose (d + r) r` (independent of `C.size`). -/
theorem depth3SPS_totalDim_maxRank_le {F : Type} [Field F] {N d mY mZ r : Nat}
    (hc : ringChar F = 0 ∨ d < ringChar F) (A : Fin N → Fin (mY + mZ))
    (C : Depth3SPS F N) (hhom : C.toMvPoly.IsHomogeneous d) (htot : HasTotalDim C r) :
    maxRank (MvPolynomial.rename A C.toMvPoly) ≤ (d + 1) * Nat.choose (d + r) r := by
  classical
  let ι := Σ G : {G : Depth3ProdGate F N // G ∈ C.gates}, Fin G.1.factors.length
  let homMap := (MvPolynomial.homogeneousComponent 1 : MvPolynomial (Fin N) F →ₗ[F] _)
  have hfin1 : Module.finrank F (Submodule.span F (Set.range fun p : ι =>
      linearFormHomogPart p.1.1.factors[p.2])) ≤ r := by
    have : Module.Finite F (Submodule.span F (Set.range fun p : ι =>
        p.1.1.factors[p.2].toMvPoly)) := Module.Finite.span_of_finite F (Set.finite_range _)
    have himg : Submodule.span F (Set.range fun p : ι => linearFormHomogPart p.1.1.factors[p.2]) =
        (Submodule.span F (Set.range fun p : ι => p.1.1.factors[p.2].toMvPoly)).map homMap := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range, homMap]
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.1.1.factors[p.2].toMvPoly, ⟨p, rfl⟩, homogeneousComponent_one_linearForm _⟩
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨p, (homogeneousComponent_one_linearForm _).symm⟩
    rw [himg]
    exact (Submodule.finrank_map_le homMap _).trans htot
  obtain ⟨v, hv, hspan⟩ := exists_homog_basis_of_finrank_le
    (fun p : ι => linearFormHomogPart p.1.1.factors[p.2]) hfin1 (by
      intro p
      exact (linearFormHomogPart_isHomogeneous p.1.1.factors[p.2]).totalDegree_le)
  let powGen : (Fin r → Fin (d + 1)) → MvPolynomial (Fin (mY + mZ)) F := fun γ =>
    (MvPolynomial.rename A (∑ a : Fin r, MvPolynomial.C ((γ a).val : F) * v a)) ^ d
  have hcomp : C.toMvPoly = (C.gates.map fun G => MvPolynomial.homogeneousComponent d G.toMvPoly).sum := by
    rw [← MvPolynomial.homogeneousComponent_eq_self hhom, Depth3SPS.toMvPoly, map_list_sum, List.map_map]
    rfl
  have hmem : MvPolynomial.rename A C.toMvPoly ∈
      Submodule.span F (Set.range fun γ : ↥(weakCompSet r d) => powGen γ.1) := by
    rw [hcomp, map_list_sum, List.map_map]
    refine submodule_list_sum_mem _ _ fun x hx => ?_
    simp only [List.mem_map, Function.comp_apply] at hx
    obtain ⟨G, hG, rfl⟩ := hx
    refine depth3ProdGate_homogComponent_mem_pow_span hc A G v fun j => ?_
    rcases hspan _ (Submodule.subset_span ⟨⟨⟨G, hG⟩, j⟩, rfl⟩) with ⟨c, hc_eq⟩
    dsimp only at hc_eq
    rw [hc_eq]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hB : ∀ γ ∈ weakCompSet r d, maxRank (powGen γ) ≤ d + 1 := by
    intro γ _
    refine maxRank_linear_pow_le _ ?_ d
    rw [map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
    rw [map_mul, MvPolynomial.rename_C]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_rename_le A (v a)).trans (hv a)
  calc maxRank (MvPolynomial.rename A C.toMvPoly)
      ≤ (weakCompSet r d).card * (d + 1) :=
        maxRank_le_of_mem_span_finset (weakCompSet r d) powGen (d + 1) hB hmem
    _ = (d + 1) * Nat.choose (d + r) r := by rw [card_weakCompSet, Nat.mul_comm]

/-- Explicit `KMS13` polynomial `Q_A(Y, Z) = ∑_{|S| = k} y^S z^S` in `n = 4 * k` variables
(`mY = 2 * k`, `mZ = 2 * k`) of degree `2 * k = n / 2` (`Theorem 5.6` & `Lemma 5.7`). -/
noncomputable def kms13QPoly (F : Type) [CommSemiring F] (k : Nat) :
    MvPolynomial (Fin (2 * k + 2 * k)) F :=
  ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k, yPoly F S * zPoly F S

/-- `kms13QPoly F k` is homogeneous of exact degree `2 * k`. -/
theorem kms13QPoly_isHomogeneous (F : Type) [CommSemiring F] (k : Nat) :
    (kms13QPoly F k).IsHomogeneous (2 * k) := by
  unfold kms13QPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS => ?_
  have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hm : yPoly F (mZ := 2 * k) S * zPoly F (mY := 2 * k) S =
      MvPolynomial.monomial (pqExp S S) (1 : F) := by
    simp [yPoly, zPoly, pqExp, MvPolynomial.monomial_mul_monomial]
  rw [hm]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [pqExp, map_add]
  have hydeg : (yExp (mZ := 2 * k) S).degree = k := by
    rw [yExp, map_sum]
    simp [Finsupp.degree_single, hSk]
  have hzdeg : (zExp (mY := 2 * k) S).degree = k := by
    rw [zExp, map_sum]
    simp [Finsupp.degree_single, hSk]
  omega

/-- Over every field `F`, `Nat.choose (2 * k) k ≤ maxRank (kms13QPoly F k)`. -/
theorem kms13QPoly_maxRank_ge (F : Type) [Field F] (k : Nat) :
    Nat.choose (2 * k) k ≤ maxRank (kms13QPoly F k) := by
  classical
  refine le_maxRank_of_subst 0 (kms13QPoly F k) ?_
  let Kset : Finset (Finset (Fin (2 * k))) := Finset.univ.powersetCard k
  have hmat : ∀ P Q : Finset (Fin (2 * k)),
      substMatrix (0 : Fin (2 * k + 2 * k) → F) (kms13QPoly F k) P Q =
        if P = Q ∧ P ∈ Kset then 1 else 0 := by
    intro P Q
    simp only [substMatrix, Matrix.of_apply, kms13QPoly]
    have hlin : ∀ (s : Finset (Finset (Fin (2 * k))))
        (g : Finset (Fin (2 * k)) → MvPolynomial (Fin (2 * k + 2 * k)) F),
        polyCoeffEntry (∑ S ∈ s, g S) P Q = ∑ S ∈ s, polyCoeffEntry (g S) P Q := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, polyCoeffEntry_add, ih, Finset.sum_insert ha]
    rw [hlin, map_sum]
    have hterm : ∀ S : Finset (Fin (2 * k)),
        MvPolynomial.eval (0 : Fin (2 * k + 2 * k) → F)
          (polyCoeffEntry (yPoly F S * zPoly F S) P Q) =
        if P = S ∧ Q = S then (1 : F) else 0 := by
      intro S
      have hm : yPoly F (mZ := 2 * k) S * zPoly F (mY := 2 * k) S =
          MvPolynomial.monomial (pqExp S S) (1 : F) := by
        simp [yPoly, zPoly, pqExp, MvPolynomial.monomial_mul_monomial]
      rw [hm]
      have hml : IsMultilinear (MvPolynomial.monomial (pqExp S S) (1 : F)) := by
        intro μ hμ v
        have hmem := MvPolynomial.support_monomial_subset hμ
        rw [Finset.mem_singleton] at hmem
        subst hmem
        rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [pqExp_yVar]; split_ifs <;> omega
        · rw [pqExp_zVar]; split_ifs <;> omega
      rw [polyCoeffEntry_of_multilinear hml, MvPolynomial.coeff_monomial]
      by_cases hPQ : P = S ∧ Q = S
      · rcases hPQ with ⟨rfl, rfl⟩
        simp
      · have hne : pqExp S S ≠ pqExp P Q := by
          intro h
          apply hPQ
          constructor <;> ext x
          · have hv := DFunLike.congr_fun h (yVar x)
            simp only [pqExp_yVar] at hv
            by_cases hx1 : x ∈ S <;> by_cases hx2 : x ∈ P <;> simp_all
          · have hv := DFunLike.congr_fun h (zVar x)
            simp only [pqExp_zVar] at hv
            by_cases hx1 : x ∈ S <;> by_cases hx2 : x ∈ Q <;> simp_all
        simp [hne, hPQ]
    simp_rw [hterm]
    by_cases hPK : P = Q ∧ P ∈ Kset
    · rw [ite_eq_left hPK, Finset.sum_eq_single P _ (fun h => absurd hPK.2 h)]
      · simp [hPK.1]
      · intro S _ hne
        rw [ite_eq_right]
        rintro ⟨rfl, _⟩
        exact hne rfl
    · rw [ite_eq_right hPK]
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hPK ⟨rfl, hS⟩
  let E : Matrix (↥Kset) (Finset (Fin (2 * k))) F := Matrix.of fun S P => if P = S.1 then 1 else 0
  let G : Matrix (Finset (Fin (2 * k))) (↥Kset) F := Matrix.of fun Q T => if Q = T.1 then 1 else 0
  have hmul : E * substMatrix (0 : Fin (2 * k + 2 * k) → F) (kms13QPoly F k) * G = 1 := by
    ext S T
    simp only [Matrix.mul_apply, E, G, Matrix.of_apply, Matrix.one_apply]
    have hmid : ∀ Q : Finset (Fin (2 * k)),
        (∑ P : Finset (Fin (2 * k)),
          (if P = S.1 then (1 : F) else 0) *
            substMatrix (0 : Fin (2 * k + 2 * k) → F) (kms13QPoly F k) P Q) =
        if Q = S.1 then 1 else 0 := by
      intro Q
      rw [Finset.sum_eq_single S.1]
      · simp only [↓reduceIte, one_mul, hmat S.1 Q]
        by_cases hQ : Q = S.1
        · simp [hQ, S.2]
        · have hne : ¬ (S.1 = Q ∧ S.1 ∈ Kset) := fun h => hQ h.1.symm
          rw [ite_eq_right hne, ite_eq_right hQ]
      · intro P _ hP; simp [hP]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hmid]
    rw [Finset.sum_eq_single S.1]
    · by_cases hST : S = T <;> simp [hST]
    · intro Q _ hQ; simp [hQ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard : Kset.card = Nat.choose (2 * k) k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hr1 : (1 : Matrix (↥Kset) (↥Kset) F).rank = Nat.choose (2 * k) k := by
    rw [Matrix.rank_one, Fintype.card_coe, hcard]
  calc Nat.choose (2 * k) k
      = (E * substMatrix 0 (kms13QPoly F k) * G).rank := by rw [hmul, hr1]
    _ ≤ (E * substMatrix 0 (kms13QPoly F k)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (substMatrix 0 (kms13QPoly F k)).rank := matrix_rank_mul_le_right _ _

/-- **Sharp `n = 40` Bound-Failure Witness (`Theorem 5.6` / `Lemma 5.7`):**
At `n = 40` (`k = 10`, `d = 20`, `r = 4 = n / 10`), `Nat.choose 20 10 = 184756 ≤ 223146 =
21 * Nat.choose 24 4`, so `n ≥ 44` (`4 ∣ n`) is sharp for `2 ^ (n / 40) < C.size` and `Lemma 5.7`. -/
theorem kms13_n40_bound_fails :
    Nat.choose 20 10 = 184756 ∧
    21 * Nat.choose (20 + 4) 4 = 223146 ∧
    Nat.choose 20 10 ≤ (20 + 1) * Nat.choose (20 + 4) 4 := by
  have h1 : Nat.choose 20 10 = 184756 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have h2 : 21 * Nat.choose (20 + 4) 4 = 223146 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  exact ⟨h1, h2, by omega⟩

/-- Auxiliary binomial monotonicity in `(d + r, r)` as `r` increases. -/
private theorem choose_add_mono_right (d : Nat) :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → Nat.choose (d + r₁) r₁ ≤ Nat.choose (d + r₂) r₂ := by
  intro r₁ r₂ h
  induction h with
  | refl => exact le_refl _
  | @step m _ ih =>
      refine ih.trans ?_
      rw [show d + Nat.succ m = (d + m) + 1 by omega, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _

/-- One-step central binomial ratio: `23 * C(2m, m) ≤ 6 * C(2(m+1), m+1)` for `11 ≤ m`. -/
private theorem central_choose_step {m : Nat} (hm : 11 ≤ m) :
    23 * Nat.choose (2 * m) m ≤ 6 * Nat.choose (2 * (m + 1)) (m + 1) := by
  have h1 : (2 * m + 1) * Nat.choose (2 * m) m = Nat.choose (2 * m + 1) (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m) m
  have h2 : (2 * m + 2) * Nat.choose (2 * m + 1) (m + 1) =
      Nat.choose (2 * m + 2) (m + 1) * (m + 1) := by
    have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
      have := (Nat.choose_symm (by omega : m ≤ 2 * m + 1)).symm
      simpa [show 2 * m + 1 - m = m + 1 by omega] using this
    rw [← hsym]
    simpa [show 2 * m + 2 = (2 * m + 1) + 1 by omega] using
      Nat.add_one_mul_choose_eq (2 * m + 1) m
  have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
      2 * (2 * m + 1) * Nat.choose (2 * m) m := by
    have heq : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [heq]
    nlinarith
  have hlin : 23 * (m + 1) ≤ 6 * (2 * (2 * m + 1)) := by omega
  have hmul : 23 * (m + 1) * Nat.choose (2 * m) m ≤
      6 * (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
    calc 23 * (m + 1) * Nat.choose (2 * m) m
        ≤ 6 * (2 * (2 * m + 1)) * Nat.choose (2 * m) m :=
          Nat.mul_le_mul_right _ hlin
      _ = 6 * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
      _ = 6 * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) := by rw [← hrec]
      _ = 6 * (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by ring
  exact Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.succ_pos m)

/-- Ten-step central binomial ratio: `23^10 * C(2k, k) ≤ 6^10 * C(2(k+10), k+10)` for `11 ≤ k`. -/
private theorem central_choose_ten_step {k : Nat} (hk : 11 ≤ k) :
    23 ^ 10 * Nat.choose (2 * k) k ≤ 6 ^ 10 * Nat.choose (2 * (k + 10)) (k + 10) := by
  have hstep : ∀ s : Nat,
      23 ^ s * Nat.choose (2 * k) k ≤ 6 ^ s * Nat.choose (2 * (k + s)) (k + s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
        have h1 := central_choose_step (by omega : 11 ≤ k + s)
        calc 23 ^ (s + 1) * Nat.choose (2 * k) k
            = 23 * (23 ^ s * Nat.choose (2 * k) k) := by ring
          _ ≤ 23 * (6 ^ s * Nat.choose (2 * (k + s)) (k + s)) :=
              Nat.mul_le_mul_left 23 ih
          _ = 6 ^ s * (23 * Nat.choose (2 * (k + s)) (k + s)) := by ring
          _ ≤ 6 ^ s * (6 * Nat.choose (2 * (k + (s + 1))) (k + (s + 1))) := by
              simpa [show k + (s + 1) = (k + s) + 1 by omega] using
                Nat.mul_le_mul_left (6 ^ s) h1
          _ = 6 ^ (s + 1) * Nat.choose (2 * (k + (s + 1))) (k + (s + 1)) := by ring
  exact hstep 10

/-- Incrementing `n` by 1 at fixed `r`: `5 * C(n + 1, r) ≤ 6 * C(n, r)` whenever `6 * r ≤ n + 1`. -/
private theorem choose_top_step_le {n r : Nat} (hr : 6 * r ≤ n + 1) :
    5 * Nat.choose (n + 1) r ≤ 6 * Nat.choose n r := by
  have hrn : r ≤ n + 1 := by omega
  have hid : (n + 1 - r) * Nat.choose (n + 1) r = (n + 1) * Nat.choose n r := by
    by_cases hrn0 : r ≤ n
    · have hf1 := Nat.choose_mul_factorial_mul_factorial hrn
      have hf2 := Nat.choose_mul_factorial_mul_factorial hrn0
      have hfac : Nat.factorial (n + 1 - r) = (n + 1 - r) * Nat.factorial (n - r) := by
        rw [show n + 1 - r = (n - r) + 1 by omega, Nat.factorial_succ]
      rw [hfac, Nat.factorial_succ] at hf1
      have hf_eq : ((n + 1 - r) * Nat.choose (n + 1) r) * Nat.factorial r * Nat.factorial (n - r) =
          ((n + 1) * Nat.choose n r) * Nat.factorial r * Nat.factorial (n - r) := by
        calc ((n + 1 - r) * Nat.choose (n + 1) r) * Nat.factorial r * Nat.factorial (n - r)
            = Nat.choose (n + 1) r * Nat.factorial r * ((n + 1 - r) * Nat.factorial (n - r)) := by ring
          _ = (n + 1) * Nat.factorial n := hf1
          _ = (n + 1) * (Nat.choose n r * Nat.factorial r * Nat.factorial (n - r)) := by rw [hf2]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _)
        (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hf_eq)
    · omega
  have hpos : 0 < n + 1 - r := by omega
  have hmul : 5 * (n + 1 - r) * Nat.choose (n + 1) r ≤ 6 * (n + 1 - r) * Nat.choose n r := by
    have h56 : 5 * (n + 1) ≤ 6 * (n + 1 - r) := by omega
    calc 5 * (n + 1 - r) * Nat.choose (n + 1) r
        = 5 * ((n + 1 - r) * Nat.choose (n + 1) r) := by ring
      _ = 5 * (n + 1) * Nat.choose n r := by rw [hid]; ring
      _ ≤ 6 * (n + 1 - r) * Nat.choose n r := Nat.mul_le_mul_right _ h56
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hpos

/-- **Core Exponential-Beats-Binomial Inequality (`Theorem 5.6` & `Lemma 5.7`):**
For every `k ≥ 11` (`n = 4 * k`) and `r ≤ n / 10`,
`2 ^ (n / 40) * ((2 * k + 1) * Nat.choose (2 * k + r) r) < Nat.choose (2 * k) k`. -/
theorem kms13_binom_ineq {k r : Nat} (hk : 11 ≤ k) (hr : r ≤ (4 * k) / 10) :
    2 ^ ((4 * k) / 40) * ((2 * k + 1) * Nat.choose (2 * k + r) r) < Nat.choose (2 * k) k := by
  have hdiv40 : (4 * k) / 40 = k / 10 := by omega
  have hdiv10 : (4 * k) / 10 = (2 * k) / 5 := by omega
  rw [hdiv40]
  have hr' : r ≤ (2 * k) / 5 := hr.trans_eq hdiv10
  have hmono : Nat.choose (2 * k + r) r ≤ Nat.choose (2 * k + (2 * k) / 5) ((2 * k) / 5) :=
    choose_add_mono_right (2 * k) hr'
  suffices hmain : ∀ m : Nat, 11 ≤ m →
      2 ^ (m / 10) * ((2 * m + 1) * Nat.choose (2 * m + (2 * m) / 5) ((2 * m) / 5)) <
        Nat.choose (2 * m) m by
    have hlt := hmain k hk
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)).trans_lt hlt
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hsmall : m ≤ 20
      · have hcases : m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨
            m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp only [Nat.choose_eq_descFactorial_div_factorial]
            decide
      · have hk0 : 11 ≤ m - 10 := by omega
        have hklt : m - 10 < m := by omega
        have ih_prev := ih (m - 10) hklt hk0
        have hm_eq : m = (m - 10) + 10 := by omega
        set a := m - 10
        have ha : 11 ≤ a := hk0
        clear_value a
        subst hm_eq
        set r0 := (2 * a) / 5
        have hr0_ge : 4 ≤ r0 := by omega
        have hr0_lo : 5 * r0 ≤ 2 * a := by omega
        have hr0_hi : 2 * a ≤ 5 * r0 + 4 := by omega
        have hr_next : (2 * (a + 10)) / 5 = r0 + 4 := by omega
        have hdiv_next : (a + 10) / 10 = a / 10 + 1 := by omega
        rw [hr_next, hdiv_next, pow_succ]
        have htop : 5 ^ 20 * Nat.choose (2 * (a + 10) + r0) r0 ≤
            6 ^ 20 * Nat.choose (2 * a + r0) r0 := by
          have heqM : 2 * (a + 10) + r0 = (2 * a + r0) + 20 := by omega
          rw [heqM]
          have hiter : ∀ t : Nat,
              5 ^ t * Nat.choose ((2 * a + r0) + t) r0 ≤ 6 ^ t * Nat.choose (2 * a + r0) r0 := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
                have h1 := choose_top_step_le (n := (2 * a + r0) + t) (r := r0) (by omega)
                rw [show (2 * a + r0) + (t + 1) = (2 * a + r0) + t + 1 by omega]
                calc 5 ^ (t + 1) * Nat.choose ((2 * a + r0) + t + 1) r0
                    = 5 ^ t * (5 * Nat.choose ((2 * a + r0) + t + 1) r0) := by
                        rw [pow_succ]; ring
                  _ ≤ 5 ^ t * (6 * Nat.choose ((2 * a + r0) + t) r0) :=
                      Nat.mul_le_mul_left _ h1
                  _ = 6 * (5 ^ t * Nat.choose ((2 * a + r0) + t) r0) := by ring
                  _ ≤ 6 * (6 ^ t * Nat.choose (2 * a + r0) r0) :=
                      Nat.mul_le_mul_left 6 iht
                  _ = 6 ^ (t + 1) * Nat.choose (2 * a + r0) r0 := by rw [pow_succ]; ring
          exact hiter 20
        have hdiag_step : ∀ n_ r_ A B : Nat,
            A * (n_ + 1) ≤ B * (r_ + 1) →
            A * Nat.choose (n_ + 1) (r_ + 1) ≤ B * Nat.choose n_ r_ := by
          intro n_ r_ A B hAB
          have hid := (Nat.add_one_mul_choose_eq n_ r_).symm
          have hmul : (r_ + 1) * (A * Nat.choose (n_ + 1) (r_ + 1)) ≤
              (r_ + 1) * (B * Nat.choose n_ r_) := by
            calc (r_ + 1) * (A * Nat.choose (n_ + 1) (r_ + 1))
                = A * (Nat.choose (n_ + 1) (r_ + 1) * (r_ + 1)) := by ring
              _ = A * ((n_ + 1) * Nat.choose n_ r_) := by rw [← hid]
              _ = A * (n_ + 1) * Nat.choose n_ r_ := by ring
              _ ≤ B * (r_ + 1) * Nat.choose n_ r_ := Nat.mul_le_mul_right _ hAB
              _ = _ := by ring
          exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r_)
        have hd1 : 5 * Nat.choose (2 * (a + 10) + r0 + 1) (r0 + 1) ≤
            49 * Nat.choose (2 * (a + 10) + r0) r0 :=
          hdiag_step _ _ 5 49 (by omega)
        have hd2 : 6 * Nat.choose (2 * (a + 10) + r0 + 2) (r0 + 2) ≤
            50 * Nat.choose (2 * (a + 10) + r0 + 1) (r0 + 1) :=
          hdiag_step _ _ 6 50 (by omega)
        have hd3 : 7 * Nat.choose (2 * (a + 10) + r0 + 3) (r0 + 3) ≤
            51 * Nat.choose (2 * (a + 10) + r0 + 2) (r0 + 2) :=
          hdiag_step _ _ 7 51 (by omega)
        have hd4 : 8 * Nat.choose (2 * (a + 10) + r0 + 4) (r0 + 4) ≤
            52 * Nat.choose (2 * (a + 10) + r0 + 3) (r0 + 3) :=
          hdiag_step _ _ 8 52 (by omega)
        have hch_step : (5 ^ 20 * 5 * 6 * 7 * 8) * Nat.choose (2 * (a + 10) + (r0 + 4)) (r0 + 4) ≤
            (6 ^ 20 * 49 * 50 * 51 * 52) * Nat.choose (2 * a + r0) r0 := by
          rw [show 2 * (a + 10) + (r0 + 4) = 2 * (a + 10) + r0 + 4 by omega]
          calc (5 ^ 20 * 5 * 6 * 7 * 8) * Nat.choose (2 * (a + 10) + r0 + 4) (r0 + 4)
              = (5 ^ 20 * 5 * 6 * 7) * (8 * Nat.choose (2 * (a + 10) + r0 + 4) (r0 + 4)) := by ring
            _ ≤ (5 ^ 20 * 5 * 6 * 7) * (52 * Nat.choose (2 * (a + 10) + r0 + 3) (r0 + 3)) :=
                Nat.mul_le_mul_left _ hd4
            _ = (5 ^ 20 * 5 * 6 * 52) * (7 * Nat.choose (2 * (a + 10) + r0 + 3) (r0 + 3)) := by ring
            _ ≤ (5 ^ 20 * 5 * 6 * 52) * (51 * Nat.choose (2 * (a + 10) + r0 + 2) (r0 + 2)) :=
                Nat.mul_le_mul_left _ hd3
            _ = (5 ^ 20 * 5 * 51 * 52) * (6 * Nat.choose (2 * (a + 10) + r0 + 2) (r0 + 2)) := by ring
            _ ≤ (5 ^ 20 * 5 * 51 * 52) * (50 * Nat.choose (2 * (a + 10) + r0 + 1) (r0 + 1)) :=
                Nat.mul_le_mul_left _ hd2
            _ = (5 ^ 20 * 50 * 51 * 52) * (5 * Nat.choose (2 * (a + 10) + r0 + 1) (r0 + 1)) := by ring
            _ ≤ (5 ^ 20 * 50 * 51 * 52) * (49 * Nat.choose (2 * (a + 10) + r0) r0) :=
                Nat.mul_le_mul_left _ hd1
            _ = (49 * 50 * 51 * 52) * (5 ^ 20 * Nat.choose (2 * (a + 10) + r0) r0) := by ring
            _ ≤ (49 * 50 * 51 * 52) * (6 ^ 20 * Nat.choose (2 * a + r0) r0) :=
                Nat.mul_le_mul_left _ htop
            _ = _ := by ring
        have hlin_deg : 23 * (2 * (a + 10) + 1) ≤ 43 * (2 * a + 1) := by omega
        have hconst : 6 ^ 10 * (2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52)) <
            23 ^ 10 * (23 * (5 ^ 20 * 5 * 6 * 7 * 8)) := by decide
        have hR : (23 * (5 ^ 20 * 5 * 6 * 7 * 8)) *
            (2 ^ (a / 10) * 2 * ((2 * (a + 10) + 1) * Nat.choose (2 * (a + 10) + (r0 + 4)) (r0 + 4))) ≤
            (2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52)) *
              (2 ^ (a / 10) * ((2 * a + 1) * Nat.choose (2 * a + r0) r0)) := by
          calc (23 * (5 ^ 20 * 5 * 6 * 7 * 8)) *
                (2 ^ (a / 10) * 2 * ((2 * (a + 10) + 1) * Nat.choose (2 * (a + 10) + (r0 + 4)) (r0 + 4)))
              = 2 * 2 ^ (a / 10) * (23 * (2 * (a + 10) + 1)) *
                  ((5 ^ 20 * 5 * 6 * 7 * 8) * Nat.choose (2 * (a + 10) + (r0 + 4)) (r0 + 4)) := by ring
            _ ≤ 2 * 2 ^ (a / 10) * (43 * (2 * a + 1)) *
                  ((6 ^ 20 * 49 * 50 * 51 * 52) * Nat.choose (2 * a + r0) r0) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hlin_deg) hch_step
            _ = _ := by ring
        have hcen := central_choose_ten_step ha
        have hLHS_pos : 0 < 23 ^ 10 * (23 * (5 ^ 20 * 5 * 6 * 7 * 8)) := by positivity
        have hcomb : (23 ^ 10 * (23 * (5 ^ 20 * 5 * 6 * 7 * 8))) *
            (2 ^ (a / 10) * 2 * ((2 * (a + 10) + 1) * Nat.choose (2 * (a + 10) + (r0 + 4)) (r0 + 4))) <
            (23 ^ 10 * (23 * (5 ^ 20 * 5 * 6 * 7 * 8))) * Nat.choose (2 * (a + 10)) (a + 10) := by
          calc (23 ^ 10 * (23 * (5 ^ 20 * 5 * 6 * 7 * 8))) *
                (2 ^ (a / 10) * 2 * ((2 * (a + 10) + 1) * Nat.choose (2 * (a + 10) + (r0 + 4)) (r0 + 4)))
              = 23 ^ 10 * ((23 * (5 ^ 20 * 5 * 6 * 7 * 8)) *
                  (2 ^ (a / 10) * 2 * ((2 * (a + 10) + 1) * Nat.choose (2 * (a + 10) + (r0 + 4)) (r0 + 4)))) := by ring
            _ ≤ 23 ^ 10 * ((2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52)) *
                  (2 ^ (a / 10) * ((2 * a + 1) * Nat.choose (2 * a + r0) r0))) :=
                Nat.mul_le_mul_left _ hR
            _ = (2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52)) *
                  (23 ^ 10 * (2 ^ (a / 10) * ((2 * a + 1) * Nat.choose (2 * a + r0) r0))) := by ring
            _ < (2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52)) * (23 ^ 10 * Nat.choose (2 * a) a) := by
                have hposA : 0 < 2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52) := by positivity
                exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left ih_prev (by positivity)) hposA
            _ ≤ (2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52)) *
                  (6 ^ 10 * Nat.choose (2 * (a + 10)) (a + 10)) :=
                Nat.mul_le_mul_left _ hcen
            _ = (6 ^ 10 * (2 * 43 * (6 ^ 20 * 49 * 50 * 51 * 52))) *
                  Nat.choose (2 * (a + 10)) (a + 10) := by ring
            _ < (23 ^ 10 * (23 * (5 ^ 20 * 5 * 6 * 7 * 8))) *
                  Nat.choose (2 * (a + 10)) (a + 10) :=
                Nat.mul_lt_mul_of_pos_right hconst (Nat.choose_pos (by omega))
        exact Nat.lt_of_mul_lt_mul_left hcomb

/-- **Theorem 5.6 (`KMS13`, Exponential Lower Bound for Bounded Product Dimension):**
For any field `F`, `k ≥ 11` (`n = 4 * k ≥ 44`), `ringChar F = 0 ∨ n / 2 < ringChar F`, and
`r ≤ n / 10`, every depth-3 circuit `C` computing `kms13QPoly F k` with `HasProductDim C r`
satisfies `2 ^ (n / 40) < C.size`. -/
theorem kms13_productDim_exp_lb (F : Type) [Field F] {k r : Nat}
    (hk : 11 ≤ k) (hc : ringChar F = 0 ∨ (4 * k) / 2 < ringChar F)
    (hr : r ≤ (4 * k) / 10)
    (C : Depth3SPS F (2 * k + 2 * k))
    (hC : C.toMvPoly = kms13QPoly F k) (hprod : HasProductDim C r) :
    2 ^ ((4 * k) / 40) < C.size := by
  have hc' : ringChar F = 0 ∨ 2 * k < ringChar F := by
    simpa [show (4 * k) / 2 = 2 * k by omega] using hc
  have hhom : C.toMvPoly.IsHomogeneous (2 * k) := hC ▸ kms13QPoly_isHomogeneous F k
  have hub := depth3SPS_productDim_maxRank_le hc' id C hhom hprod
  have hlb := kms13QPoly_maxRank_ge F k
  have hren : MvPolynomial.rename id C.toMvPoly = kms13QPoly F k := by
    rw [MvPolynomial.rename_id, AlgHom.id_apply, hC]
  rw [hren] at hub
  have hineq := kms13_binom_ineq hk hr
  have hprod_le : Nat.choose (2 * k) k ≤ C.size * ((2 * k + 1) * Nat.choose (2 * k + r) r) := by
    calc Nat.choose (2 * k) k
        ≤ maxRank (kms13QPoly F k) := hlb
      _ ≤ C.size * (2 * k + 1) * Nat.choose (2 * k + r) r := hub
      _ = C.size * ((2 * k + 1) * Nat.choose (2 * k + r) r) := by ring
  have hmul_lt : 2 ^ ((4 * k) / 40) * ((2 * k + 1) * Nat.choose (2 * k + r) r) <
      C.size * ((2 * k + 1) * Nat.choose (2 * k + r) r) := hineq.trans_le hprod_le
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- **Lemma 5.7 (`KMS13`, Impossibility for Bounded Total Dimension):**
For any field `F`, `k ≥ 11` (`n = 4 * k ≥ 44`), `ringChar F = 0 ∨ n / 2 < ringChar F`, and
`r ≤ n / 10`, **no** depth-3 `Depth3SPS` circuit of any size with `HasTotalDim C r` can compute
`kms13QPoly F k`. -/
theorem kms13_totalDim_impossibility (F : Type) [Field F] {k r : Nat}
    (hk : 11 ≤ k) (hc : ringChar F = 0 ∨ (4 * k) / 2 < ringChar F)
    (hr : r ≤ (4 * k) / 10)
    (C : Depth3SPS F (2 * k + 2 * k))
    (hC : C.toMvPoly = kms13QPoly F k) :
    ¬ HasTotalDim C r := by
  intro htot
  have hc' : ringChar F = 0 ∨ 2 * k < ringChar F := by
    simpa [show (4 * k) / 2 = 2 * k by omega] using hc
  have hhom : C.toMvPoly.IsHomogeneous (2 * k) := hC ▸ kms13QPoly_isHomogeneous F k
  have hub := depth3SPS_totalDim_maxRank_le hc' id C hhom htot
  have hlb := kms13QPoly_maxRank_ge F k
  have hren : MvPolynomial.rename id C.toMvPoly = kms13QPoly F k := by
    rw [MvPolynomial.rename_id, AlgHom.id_apply, hC]
  rw [hren] at hub
  have hineq := kms13_binom_ineq hk hr
  have hpow : 1 ≤ 2 ^ ((4 * k) / 40) := Nat.one_le_pow _ _ (by omega)
  nlinarith

end BoundedProductDim

/-! ## Section 3: Partitioned Homogeneous ABPs (`Definition 2.3` & `Theorem 7.1`) -/

section PartitionedABP

/-- Homogeneous arithmetic branching program (`Section 2`) of depth `d` over `N` variables:
layers `L_0, ..., L_d` (`levelSize 0 = 1`, `levelSize (Fin.last d) = 1`), with adjacent-layer
edges labeled by optional homogeneous linear forms (`none` = absent edge). -/
structure HomogABP (F : Type) (N d : Nat) where
  -- Number of vertices in each level `0, ..., d`.
  levelSize : Fin (d + 1) → Nat
  -- Single source vertex in level `0`.
  source_one : levelSize 0 = 1
  -- Single sink vertex in level `d`.
  sink_one : levelSize (Fin.last d) = 1
  -- Edge matrix between layer `p` and layer `p + 1` (`none` = no edge).
  edge : ∀ p : Fin d, Fin (levelSize p.castSucc) → Fin (levelSize p.succ) →
    Option (HomogLinearForm F N)

/-- Total number of vertices `∑ p, |L_p|` of a `HomogABP` (`Section 2`). -/
def HomogABP.size {F : Type} {N d : Nat} (B : HomogABP F N d) : Nat :=
  ∑ p : Fin (d + 1), B.levelSize p

/-- Level size at `i` is always at most total ABP size `B.size`. -/
theorem HomogABP.levelSize_le_size {F : Type} {N d : Nat} (B : HomogABP F N d) (i : Fin (d + 1)) :
    B.levelSize i ≤ B.size :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Polynomial associated with an edge label (`0` when `none`). -/
noncomputable def abpEdgePoly {F : Type} [CommSemiring F] {N : Nat}
    (e : Option (HomogLinearForm F N)) : MvPolynomial (Fin N) F :=
  match e with
  | none => 0
  | some L => L.toMvPoly

/-- Set of variables occurring with nonzero coefficient on an ABP edge. -/
def abpEdgeVars {F : Type} [Zero F] [DecidableEq F] {N : Nat}
    (e : Option (HomogLinearForm F N)) : Finset (Fin N) :=
  match e with
  | none => ∅
  | some L => Finset.univ.filter fun k : Fin N => L.coeffs k ≠ 0

/-- `abpEdgePoly e` depends only on `abpEdgeVars e`. -/
theorem abpEdgePoly_dependsOnlyOn {F : Type} [CommSemiring F] [DecidableEq F] {N : Nat}
    (e : Option (HomogLinearForm F N)) :
    DependsOnlyOn (abpEdgePoly e) (abpEdgeVars e) := by
  cases e with
  | none => exact dependsOnlyOn_zero _
  | some L =>
      intro μ hμ v hv
      have hnz : L.toMvPoly.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
      rw [HomogLinearForm.toMvPoly, MvPolynomial.coeff_sum] at hnz
      obtain ⟨k, _, hnz_k⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hnz_k
      by_cases hμk : Finsupp.single k 1 = μ
      · subst hμk
        have hkv : k = v := by
          by_contra hne
          exact hv (Finsupp.single_eq_of_ne (Ne.symm hne))
        subst hkv
        have hLc : L.coeffs k ≠ 0 := fun h0 => by simp [h0] at hnz_k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hLc⟩
      · simp [hμk] at hnz_k

/-- Reachability from source `s ∈ L_0` to vertex `v ∈ L_k`. -/
def HomogABP.reachFromSource {F : Type} {N d : Nat} (B : HomogABP F N d) :
    ∀ (k : Nat) (hk : k ≤ d), Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩) → Prop
  | 0, _, _ => True
  | k + 1, hk, v =>
      ∃ u : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        B.reachFromSource k (Nat.le_of_succ_le hk) u ∧
          (B.edge ⟨k, hk⟩ u v).isSome

/-- Reachability from vertex `v ∈ L_k` to sink `t ∈ L_d` (`by` recursion on `d - k`). -/
def HomogABP.reachToSink {F : Type} {N d : Nat} (B : HomogABP F N d)
    (k : Nat) (hk : k ≤ d) (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)) : Prop :=
  if h : k = d then True
  else ∃ w : Fin (B.levelSize ⟨k + 1, Nat.lt_succ_of_le (by omega)⟩),
    (B.edge ⟨k, by omega⟩ v w).isSome ∧ B.reachToSink (k + 1) (by omega) w
termination_by d - k

/-- Prefix polynomial `f_{s, v}` from source `s` to `v ∈ L_k`. -/
noncomputable def HomogABP.prefixPoly {F : Type} [CommSemiring F] {N d : Nat}
    (B : HomogABP F N d) :
    ∀ k : Nat, (hk : k ≤ d) → Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩) → MvPolynomial (Fin N) F
  | 0, _, _ => 1
  | k + 1, hk, v =>
      ∑ u : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        B.prefixPoly k (Nat.le_of_succ_le hk) u * abpEdgePoly (B.edge ⟨k, hk⟩ u v)

/-- Suffix polynomial `f_{v, t}` from `v ∈ L_k` to sink `t`. -/
noncomputable def HomogABP.suffixPoly {F : Type} [CommSemiring F] {N d : Nat}
    (B : HomogABP F N d) (k : Nat) (hk : k ≤ d)
    (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)) : MvPolynomial (Fin N) F :=
  if h : k = d then 1
  else ∑ w : Fin (B.levelSize ⟨k + 1, Nat.lt_succ_of_le (by omega)⟩),
    abpEdgePoly (B.edge ⟨k, by omega⟩ v w) * B.suffixPoly (k + 1) (by omega) w
termination_by d - k

/-- Set of variables `X_{s, v}` occurring along active paths from source `s` to `v ∈ L_k`. -/
noncomputable def HomogABP.prefixVars {F : Type} [Zero F] [DecidableEq F] {N d : Nat}
    (B : HomogABP F N d) :
    ∀ k : Nat, (hk : k ≤ d) → Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩) → Finset (Fin N)
  | 0, _, _ => ∅
  | k + 1, hk, v => by
      classical
      exact Finset.univ.biUnion fun u =>
        if B.reachFromSource k (Nat.le_of_succ_le hk) u ∧ (B.edge ⟨k, hk⟩ u v).isSome then
          B.prefixVars k (Nat.le_of_succ_le hk) u ∪ abpEdgeVars (B.edge ⟨k, hk⟩ u v)
        else ∅

/-- Set of variables `X_{v, t}` occurring along active paths from `v ∈ L_k` to sink `t`. -/
noncomputable def HomogABP.suffixVars {F : Type} [Zero F] [DecidableEq F] {N d : Nat}
    (B : HomogABP F N d) (k : Nat) (hk : k ≤ d)
    (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)) : Finset (Fin N) := by
  classical
  exact if h : k = d then ∅
  else Finset.univ.biUnion fun w =>
    if (B.edge ⟨k, by omega⟩ v w).isSome ∧ B.reachToSink (k + 1) (by omega) w then
      abpEdgeVars (B.edge ⟨k, by omega⟩ v w) ∪ B.suffixVars (k + 1) (by omega) w
    else ∅
termination_by d - k

/-- If `v ∈ L_k` is unreachable from `s`, then `prefixPoly B k hk v = 0`. -/
private theorem prefixPoly_eq_zero_of_not_reach {F : Type} [CommSemiring F] {N d : Nat}
    (B : HomogABP F N d) :
    ∀ (k : Nat) (hk : k ≤ d) (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)),
      ¬ B.reachFromSource k hk v → B.prefixPoly k hk v = 0
  | 0, _, v, hnr => absurd trivial hnr
  | k + 1, hk, v, hnr => by
      rw [HomogABP.prefixPoly]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : B.reachFromSource k (Nat.le_of_succ_le hk) u
      · have hnone : ¬ (B.edge ⟨k, hk⟩ u v).isSome := fun hs => hnr ⟨u, hu, hs⟩
        cases he : B.edge ⟨k, hk⟩ u v with
        | none => simp [abpEdgePoly]
        | some L => simp [he] at hnone
      · rw [prefixPoly_eq_zero_of_not_reach B k (Nat.le_of_succ_le hk) u hu, zero_mul]

/-- If `v ∈ L_k` cannot reach sink `t`, then `suffixPoly B k hk v = 0`. -/
private theorem suffixPoly_eq_zero_of_not_reach {F : Type} [CommSemiring F] {N d : Nat}
    (B : HomogABP F N d) :
    ∀ (m k : Nat) (_hm : d - k = m) (hk : k ≤ d)
      (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)),
      ¬ B.reachToSink k hk v → B.suffixPoly k hk v = 0
  | 0, k, hm, hk, v, hnr => by
      have hkd : k = d := by omega
      exfalso
      apply hnr
      rw [HomogABP.reachToSink, dite_eq_left hkd]
      trivial
  | m + 1, k, hm, hk, v, hnr => by
      have hne : k ≠ d := by omega
      rw [HomogABP.suffixPoly, dite_eq_right hne]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : B.reachToSink (k + 1) (by omega) w
      · have hnone : ¬ (B.edge ⟨k, by omega⟩ v w).isSome := by
          intro hs
          apply hnr
          rw [HomogABP.reachToSink, dite_eq_right hne]
          exact ⟨w, hs, hw⟩
        cases he : B.edge ⟨k, by omega⟩ v w with
        | none => simp [abpEdgePoly]
        | some L => simp [he] at hnone
      · rw [suffixPoly_eq_zero_of_not_reach B m (k + 1) (by omega) (by omega) w hw, mul_zero]

private theorem dependsOnlyOn_finsetSum {F : Type} [CommSemiring F] {N : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) F) (V : Finset (Fin N))
    (hf : ∀ i ∈ s, DependsOnlyOn (f i) V) :
    DependsOnlyOn (∑ i ∈ s, f i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dependsOnlyOn_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact dependsOnlyOn_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `B.prefixPoly k hk v` depends only on `B.prefixVars k hk v`. -/
theorem HomogABP.prefixPoly_dependsOnlyOn {F : Type} [CommSemiring F] [DecidableEq F] {N d : Nat}
    (B : HomogABP F N d) :
    ∀ (k : Nat) (hk : k ≤ d) (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)),
      DependsOnlyOn (B.prefixPoly k hk v) (B.prefixVars k hk v)
  | 0, _, _ => dependsOnlyOn_C 1 _
  | k + 1, hk, v => by
      classical
      rw [HomogABP.prefixPoly, HomogABP.prefixVars]
      refine dependsOnlyOn_finsetSum Finset.univ _ _ fun u _ => ?_
      by_cases hreach : B.reachFromSource k (Nat.le_of_succ_le hk) u ∧ (B.edge ⟨k, hk⟩ u v).isSome
      · have hsub : B.prefixVars k (Nat.le_of_succ_le hk) u ∪ abpEdgeVars (B.edge ⟨k, hk⟩ u v) ⊆
            Finset.univ.biUnion (fun u' =>
              if B.reachFromSource k (Nat.le_of_succ_le hk) u' ∧ (B.edge ⟨k, hk⟩ u' v).isSome
              then B.prefixVars k (Nat.le_of_succ_le hk) u' ∪ abpEdgeVars (B.edge ⟨k, hk⟩ u' v)
              else ∅) := fun x hx =>
          Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [hreach, hx]⟩
        have h1 := dependsOnlyOn_mono hsub
          (dependsOnlyOn_mul (B.prefixPoly_dependsOnlyOn k (Nat.le_of_succ_le hk) u)
            (abpEdgePoly_dependsOnlyOn (B.edge ⟨k, hk⟩ u v)))
        simpa only [hreach, ↓reduceIte] using h1
      · by_cases hu : B.reachFromSource k (Nat.le_of_succ_le hk) u
        · have hnone : ¬ (B.edge ⟨k, hk⟩ u v).isSome := fun hs => hreach ⟨hu, hs⟩
          cases he : B.edge ⟨k, hk⟩ u v with
          | none => simp [abpEdgePoly, dependsOnlyOn_zero]
          | some L => simp [he] at hnone
        · rw [prefixPoly_eq_zero_of_not_reach B k (Nat.le_of_succ_le hk) u hu, zero_mul]
          exact dependsOnlyOn_zero _

/-- `B.suffixPoly k hk v` depends only on `B.suffixVars k hk v`. -/
private theorem suffixPoly_dependsOnlyOn_aux {F : Type} [CommSemiring F] [DecidableEq F]
    {N d : Nat} (B : HomogABP F N d) :
    ∀ (m k : Nat) (_hm : d - k = m) (hk : k ≤ d)
      (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)),
      DependsOnlyOn (B.suffixPoly k hk v) (B.suffixVars k hk v)
  | 0, k, hm, hk, v => by
      have hkd : k = d := by omega
      rw [HomogABP.suffixPoly, dite_eq_left hkd]
      exact dependsOnlyOn_C 1 _
  | m + 1, k, hm, hk, v => by
      classical
      have hne : k ≠ d := by omega
      rw [HomogABP.suffixPoly, HomogABP.suffixVars, dite_eq_right hne, dite_eq_right hne]
      refine dependsOnlyOn_finsetSum Finset.univ _ _ fun w _ => ?_
      by_cases hreach : (B.edge ⟨k, by omega⟩ v w).isSome ∧ B.reachToSink (k + 1) (by omega) w
      · have ih := suffixPoly_dependsOnlyOn_aux B m (k + 1) (by omega) (by omega) w
        have hsub : abpEdgeVars (B.edge ⟨k, by omega⟩ v w) ∪ B.suffixVars (k + 1) (by omega) w ⊆
            Finset.univ.biUnion (fun w' =>
              if (B.edge ⟨k, by omega⟩ v w').isSome ∧ B.reachToSink (k + 1) (by omega) w'
              then abpEdgeVars (B.edge ⟨k, by omega⟩ v w') ∪ B.suffixVars (k + 1) (by omega) w'
              else ∅) := fun x hx =>
          Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, by simp [hreach, hx]⟩
        have h1 := dependsOnlyOn_mono hsub
          (dependsOnlyOn_mul (abpEdgePoly_dependsOnlyOn (B.edge ⟨k, by omega⟩ v w)) ih)
        simpa only [hreach, ↓reduceIte] using h1
      · by_cases hw : B.reachToSink (k + 1) (by omega) w
        · have hnone : ¬ (B.edge ⟨k, by omega⟩ v w).isSome := fun hs => hreach ⟨hs, hw⟩
          cases he : B.edge ⟨k, by omega⟩ v w with
          | none => simp [abpEdgePoly, dependsOnlyOn_zero]
          | some L => simp [he] at hnone
        · rw [suffixPoly_eq_zero_of_not_reach B m (k + 1) (by omega) (by omega) w hw, mul_zero]
          exact dependsOnlyOn_zero _

/-- `B.suffixPoly k hk v` depends only on `B.suffixVars k hk v`. -/
theorem HomogABP.suffixPoly_dependsOnlyOn {F : Type} [CommSemiring F] [DecidableEq F] {N d : Nat}
    (B : HomogABP F N d) (k : Nat) (hk : k ≤ d)
    (v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩)) :
    DependsOnlyOn (B.suffixPoly k hk v) (B.suffixVars k hk v) :=
  suffixPoly_dependsOnlyOn_aux B (d - k) k rfl hk v

/-- Formal polynomial `B.eval` computed between the unique source `s ∈ L_0` and sink `t ∈ L_d`. -/
noncomputable def HomogABP.eval {F : Type} [CommSemiring F] {N d : Nat} (B : HomogABP F N d) :
    MvPolynomial (Fin N) F :=
  B.suffixPoly 0 (Nat.zero_le d)
    ⟨0, by rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩ : Fin (d + 1)) = 0 from Fin.ext rfl,
      B.source_one]; omega⟩

/-- Exact layer decomposition of a `HomogABP` at any level `k ≤ d`:
`B.eval = ∑ v ∈ L_k, prefixPoly B k v * suffixPoly B k v`. -/
theorem HomogABP.eval_eq_level_sum {F : Type} [CommSemiring F] {N d : Nat} (B : HomogABP F N d) :
    ∀ (k : Nat) (hk : k ≤ d),
      B.eval = ∑ v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk⟩),
        B.prefixPoly k hk v * B.suffixPoly k hk v
  | 0, hk => by
      let s0 : Fin (B.levelSize ⟨0, Nat.lt_succ_of_le hk⟩) :=
        ⟨0, by rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (d + 1)) = 0 from Fin.ext rfl,
          B.source_one]; omega⟩
      have huniq : ∀ v : Fin (B.levelSize ⟨0, Nat.lt_succ_of_le hk⟩), v = s0 := by
        intro v
        ext
        have hlv : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (d + 1)) = 0 := Fin.ext rfl
        exact Nat.lt_one_iff.mp (v.isLt.trans_eq (hlv ▸ B.source_one))
      rw [Finset.sum_eq_single s0]
      · simp [HomogABP.eval, HomogABP.prefixPoly, s0]
      · intro b _ hb; exact absurd (huniq b) hb
      · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, hk => by
      have hk0 : k ≤ d := Nat.le_of_succ_le hk
      have hne : k ≠ d := by omega
      rw [B.eval_eq_level_sum k hk0]
      have hsuf : ∀ v : Fin (B.levelSize ⟨k, Nat.lt_succ_of_le hk0⟩),
          B.prefixPoly k hk0 v * B.suffixPoly k hk0 v =
          ∑ w : Fin (B.levelSize ⟨k + 1, Nat.lt_succ_of_le hk⟩),
            B.prefixPoly k hk0 v *
              (abpEdgePoly (B.edge ⟨k, hk⟩ v w) * B.suffixPoly (k + 1) hk w) := by
        intro v
        rw [HomogABP.suffixPoly, dite_eq_right hne, Finset.mul_sum]
      calc (∑ v, B.prefixPoly k hk0 v * B.suffixPoly k hk0 v)
          = ∑ v, ∑ w, B.prefixPoly k hk0 v *
              (abpEdgePoly (B.edge ⟨k, hk⟩ v w) * B.suffixPoly (k + 1) hk w) :=
            Finset.sum_congr rfl fun v _ => hsuf v
        _ = ∑ w, ∑ v, B.prefixPoly k hk0 v *
              (abpEdgePoly (B.edge ⟨k, hk⟩ v w) * B.suffixPoly (k + 1) hk w) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [HomogABP.prefixPoly, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            ring

/-- Partitioned `HomogABP` predicate (`Definition 2.3` of `KMS13`):
at level `L_i` (`(i.val : ℚ) = 2 * α * n` with `0 < α < 1`), every vertex `v ∈ L_i` has either
`X_{s, v} ⊆ π([n])` and `|X_{v, t}| ≤ 2n(1 - α)`, or `X_{v, t} ⊆ π([2n] \ [n])` and
`|X_{s, v}| ≤ 2n(1 - α)`. -/
structure IsPartitionedABP {F : Type} [Zero F] [DecidableEq F] {n d : Nat}
    (B : HomogABP F (2 * n) d) (π : Equiv.Perm (Fin (2 * n)))
    (i : Fin (d + 1)) (α : ℚ) : Prop where
  -- Fraction parameter `α` satisfies `0 < α < 1`.
  alpha_pos : 0 < α
  -- Fraction parameter `α` satisfies `α < 1`.
  alpha_lt_one : α < 1
  -- Partition level index satisfies `i = 2 α n`.
  level_eq : (i.val : ℚ) = 2 * α * (n : ℚ)
  -- Every vertex at level `L_i` satisfies one of the two unbalanced prefix/suffix variable conditions.
  vertex_cond : ∀ v : Fin (B.levelSize ⟨i.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ i.isLt)⟩),
    (B.prefixVars i.val (Nat.le_of_lt_succ i.isLt) v ⊆
        Finset.univ.filter (fun x : Fin (2 * n) => (π.symm x).val < n) ∧
      ((B.suffixVars i.val (Nat.le_of_lt_succ i.isLt) v).card : ℚ) ≤ 2 * (n : ℚ) * (1 - α)) ∨
    (B.suffixVars i.val (Nat.le_of_lt_succ i.isLt) v ⊆
        Finset.univ.filter (fun x : Fin (2 * n) => n ≤ (π.symm x).val) ∧
      ((B.prefixVars i.val (Nat.le_of_lt_succ i.isLt) v).card : ℚ) ≤ 2 * (n : ℚ) * (1 - α))

/-- Canonical `Bipartition n` induced by `π : Equiv.Perm (Fin (2 * n))` sending the first `n`
permuted coordinates to `Y` and the last `n` to `Z`. -/
def permBipartition {n : Nat} (π : Equiv.Perm (Fin (2 * n))) : Bipartition n where
  toFun x := ⟨(π.symm x).val, by have := (π.symm x).isLt; omega⟩
  invFun w := π ⟨w.val, by have := w.isLt; omega⟩
  left_inv x := by simp
  right_inv w := by ext; simp

/-- `permBipartition π x` lies in `ySet n n` iff `(π.symm x).val < n`. -/
theorem mem_ySet_permBipartition {n : Nat} (π : Equiv.Perm (Fin (2 * n))) (x : Fin (2 * n)) :
    permBipartition π x ∈ ySet n n ↔ (π.symm x).val < n := by
  rw [mem_ySet]
  constructor
  · rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    simp only [yVar, Fin.val_castAdd, permBipartition, Equiv.coe_fn_mk] at hv
    omega
  · intro hx
    exact ⟨⟨(π.symm x).val, hx⟩, Fin.ext rfl⟩

/-- `permBipartition π x` lies in `zSet n n` iff `n ≤ (π.symm x).val`. -/
theorem mem_zSet_permBipartition {n : Nat} (π : Equiv.Perm (Fin (2 * n))) (x : Fin (2 * n)) :
    permBipartition π x ∈ zSet n n ↔ n ≤ (π.symm x).val := by
  rw [mem_zSet]
  constructor
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    simp only [zVar, Fin.val_natAdd, permBipartition, Equiv.coe_fn_mk] at hv
    omega
  · intro hx
    refine ⟨⟨(π.symm x).val - n, by have := (π.symm x).isLt; omega⟩, Fin.ext ?_⟩
    simp only [zVar, Fin.val_natAdd, permBipartition, Equiv.coe_fn_mk]
    omega

/-- `MvPolynomial.rename A` maps `DependsOnlyOn f V` to `DependsOnlyOn (rename A f) (V.image A)`. -/
theorem dependsOnlyOn_rename {F : Type} [CommSemiring F] {N M : Nat}
    {f : MvPolynomial (Fin N) F} {V : Finset (Fin N)} (hdep : DependsOnlyOn f V)
    (A : Fin N ≃ Fin M) :
    DependsOnlyOn (MvPolynomial.rename A f) (V.image A) := by
  classical
  intro ν hν w hw
  have hnz : (MvPolynomial.rename A f).coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
  have heq : MvPolynomial.rename A f =
      ∑ μ ∈ f.support, MvPolynomial.monomial (μ.mapDomain A) (f.coeff μ) := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => by rw [MvPolynomial.rename_monomial]
  rw [heq, MvPolynomial.coeff_sum] at hnz
  obtain ⟨μ, hμ, hnz_μ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [MvPolynomial.coeff_monomial] at hnz_μ
  have hν_eq : μ.mapDomain A = ν := by
    by_contra hne
    exact hnz_μ (ite_eq_right hne)
  subst hν_eq
  have he : A (A.symm w) = w := A.apply_symm_apply w
  rw [show w = A (A.symm w) from he.symm, Finsupp.mapDomain_apply_of_injective A.injective] at hw
  simpa [he] using Finset.mem_image_of_mem A (hdep μ hμ (A.symm w) hw)

/-- Variable-balance helper: if `V ⊆ Fin (n + n)` satisfies `V.card ≤ 2 * n * (1 - α)`, then
`min |V ∩ Y| |V ∩ Z| ≤ n - ⌈α n⌉`. -/
private theorem min_yz_le_sub_ceil {n : Nat} {α : ℚ} (V : Finset (Fin (n + n)))
    (hcard : (V.card : ℚ) ≤ 2 * (n : ℚ) * (1 - α)) :
    min (V.filter (· ∈ ySet n n)).card (V.filter (· ∈ zSet n n)).card ≤
      n - Nat.ceil (α * (n : ℚ)) := by
  let a := (V.filter (· ∈ ySet n n)).card
  let b := (V.filter (· ∈ zSet n n)).card
  have ha_le : a ≤ n := by
    have hsub : V.filter (· ∈ ySet n n) ⊆ ySet n n := fun _ hx => (Finset.mem_filter.mp hx).2
    have hyc : (ySet n n).card = n := by
      rw [ySet, Finset.card_image_of_injective _ (yVar_injective n n), Finset.card_univ,
        Fintype.card_fin]
    exact (Finset.card_le_card hsub).trans_eq hyc
  have hm_le : min a b ≤ n := (min_le_left a b).trans ha_le
  have hdisj : Disjoint (V.filter (· ∈ ySet n n)) (V.filter (· ∈ zSet n n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (disjoint_ySet_zSet n n)
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hab_le : a + b ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have h2m : 2 * min a b ≤ V.card := by omega
  have hq : ((min a b : Nat) : ℚ) ≤ (n : ℚ) * (1 - α) := by
    have h2mq : ((2 * min a b : Nat) : ℚ) ≤ (V.card : ℚ) := Nat.cast_le.mpr h2m
    have h2mq' : (2 : ℚ) * ((min a b : Nat) : ℚ) ≤ 2 * (n : ℚ) * (1 - α) := by
      calc (2 : ℚ) * ((min a b : Nat) : ℚ) = ((2 * min a b : Nat) : ℚ) := by push_cast; ring
        _ ≤ (V.card : ℚ) := h2mq
        _ ≤ 2 * (n : ℚ) * (1 - α) := hcard
    linarith
  have hceil : Nat.ceil (α * (n : ℚ)) ≤ n - min a b := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_sub hm_le]
    linarith
  omega

/-- **Theorem 7.1 (`KMS13`, Exponential Lower Bound for `π`-Partitioned Homogeneous ABPs):**
If `f : MvPolynomial (Fin (2 * n)) F` is `IsFullMaxRank F f` and `B` is a `HomogABP` computing `f`
that is `π`-partitioned at layer `L_i` (`i = 2 α n`, `0 < α < 1`), then
`2 ^ ⌈α n⌉ ≤ B.levelSize i ≤ B.size`. -/
theorem kms13_partitioned_abp_exp_lb {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (B : HomogABP F (2 * n) d) (hfull : IsFullMaxRank F B.eval)
    (π : Equiv.Perm (Fin (2 * n))) (i : Fin (d + 1)) (α : ℚ)
    (hpart : IsPartitionedABP B π i α) :
    2 ^ Nat.ceil (α * (n : ℚ)) ≤ B.levelSize i ∧ B.levelSize i ≤ B.size := by
  classical
  let A := permBipartition π
  have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  have heval := congrArg (MvPolynomial.rename A) (B.eval_eq_level_sum i.val hi)
  rw [map_sum] at heval
  have hvertex : ∀ v : Fin (B.levelSize ⟨i.val, Nat.lt_succ_of_le hi⟩),
      maxRank (MvPolynomial.rename A (B.prefixPoly i.val hi v * B.suffixPoly i.val hi v)) ≤
        2 ^ (n - Nat.ceil (α * (n : ℚ))) := by
    intro v
    rw [map_mul]
    rcases hpart.vertex_cond v with ⟨hpre, hsuf⟩ | ⟨hsuf, hpre⟩
    · have hdepP : DependsOnlyOn (MvPolynomial.rename A (B.prefixPoly i.val hi v)) (ySet n n) := by
        refine dependsOnlyOn_mono ?_
          (dependsOnlyOn_rename (B.prefixPoly_dependsOnlyOn i.val hi v) A)
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        have hlt : (π.symm x).val < n := (Finset.mem_filter.mp (hpre hx)).2
        exact (mem_ySet_permBipartition π x).mpr hlt
      have hmul := maxRank_mul_yOnly_le
        (MvPolynomial.rename A (B.suffixPoly i.val hi v))
        (MvPolynomial.rename A (B.prefixPoly i.val hi v)) hdepP
      rw [mul_comm] at hmul
      have hdepS := dependsOnlyOn_rename (B.suffixPoly_dependsOnlyOn i.val hi v) A
      have hrankS := maxRank_le_of_dependsOnlyOn_vars _ hdepS
      have hcardS : ((B.suffixVars i.val hi v).image A).card = (B.suffixVars i.val hi v).card :=
        Finset.card_image_of_injective _ A.injective
      have hmin := min_yz_le_sub_ceil ((B.suffixVars i.val hi v).image A) (by simpa [hcardS] using hsuf)
      exact hmul.trans (hrankS.trans (Nat.pow_le_pow_right (by omega) hmin))
    · have hdepS : DependsOnlyOn (MvPolynomial.rename A (B.suffixPoly i.val hi v)) (zSet n n) := by
        refine dependsOnlyOn_mono ?_
          (dependsOnlyOn_rename (B.suffixPoly_dependsOnlyOn i.val hi v) A)
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        have hge : n ≤ (π.symm x).val := (Finset.mem_filter.mp (hsuf hx)).2
        exact (mem_zSet_permBipartition π x).mpr hge
      have hmul := maxRank_mul_zOnly_le
        (MvPolynomial.rename A (B.prefixPoly i.val hi v))
        (MvPolynomial.rename A (B.suffixPoly i.val hi v)) hdepS
      have hdepP := dependsOnlyOn_rename (B.prefixPoly_dependsOnlyOn i.val hi v) A
      have hrankP := maxRank_le_of_dependsOnlyOn_vars _ hdepP
      have hcardP : ((B.prefixVars i.val hi v).image A).card = (B.prefixVars i.val hi v).card :=
        Finset.card_image_of_injective _ A.injective
      have hmin := min_yz_le_sub_ceil ((B.prefixVars i.val hi v).image A) (by simpa [hcardP] using hpre)
      exact hmul.trans (hrankP.trans (Nat.pow_le_pow_right (by omega) hmin))
  have htot : 2 ^ n ≤ B.levelSize i * 2 ^ (n - Nat.ceil (α * (n : ℚ))) := by
    calc 2 ^ n
        = maxRank (MvPolynomial.rename A B.eval) := (hfull A).symm
      _ = maxRank (∑ v : Fin (B.levelSize ⟨i.val, Nat.lt_succ_of_le hi⟩),
            MvPolynomial.rename A (B.prefixPoly i.val hi v * B.suffixPoly i.val hi v)) := by
          rw [heval]
      _ ≤ ∑ v : Fin (B.levelSize ⟨i.val, Nat.lt_succ_of_le hi⟩),
            maxRank (MvPolynomial.rename A (B.prefixPoly i.val hi v * B.suffixPoly i.val hi v)) :=
          maxRank_finset_sum_le Finset.univ _
      _ ≤ ∑ _v : Fin (B.levelSize ⟨i.val, Nat.lt_succ_of_le hi⟩),
            2 ^ (n - Nat.ceil (α * (n : ℚ))) :=
          Finset.sum_le_sum fun v _ => hvertex v
      _ = B.levelSize i * 2 ^ (n - Nat.ceil (α * (n : ℚ))) := by
          simp [Finset.sum_const, smul_eq_mul, Fin.eta]
  have hceil_le : Nat.ceil (α * (n : ℚ)) ≤ n := by
    refine Nat.ceil_le.mpr ?_
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) hpart.alpha_lt_one.le
  have hpow_eq : 2 ^ n = 2 ^ Nat.ceil (α * (n : ℚ)) * 2 ^ (n - Nat.ceil (α * (n : ℚ))) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hceil_le]
  rw [hpow_eq] at htot
  exact ⟨Nat.le_of_mul_le_mul_right htot (Nat.pow_pos (by omega)), B.levelSize_le_size i⟩

end PartitionedABP

/-! ## Section 4: `0`-BB Homogeneous Full-Rank Existence & Characteristic-2 Separation -/

section FiniteFieldFullRankAndSep

private theorem subsetMono_degree {N : Nat} (U : Finset (Fin N)) :
    (subsetMono U).degree = U.card := by
  rw [subsetMono, map_sum]
  simp [Finsupp.degree_single]

-- Balanced `n`-element subsets of `Fin (2 * n)` (`card = Nat.choose (2 * n) n`).
private def balSubsets (n : Nat) : Finset (Finset (Fin (2 * n))) :=
  (Finset.univ : Finset (Fin (2 * n))).powersetCard n

private theorem card_balSubsets (n : Nat) : (balSubsets n).card = Nat.choose (2 * n) n := by
  simp [balSubsets, Finset.card_powersetCard]

-- Degree-`n` universal multilinear polynomial over `F[X_0, ..., X_{C(2n,n)-1}]`.
private noncomputable def metaBalPoly (F : Type) [Field F] (n : Nat)
    (eK : Fin (balSubsets n).card ≃ ↥(balSubsets n)) :
    MvPolynomial (Fin (2 * n)) (MvPolynomial (Fin (balSubsets n).card) F) :=
  ∑ idx : Fin (balSubsets n).card,
    MvPolynomial.monomial (subsetMono (eK idx).1) (MvPolynomial.X idx)

-- Diagonal complement pairing `↥(Y.powerset) ≃ ↥(Z.powerset)` for balanced `(Y, Z)`.
private noncomputable def balComplementEquiv {n : Nat} (Y Z : Finset (Fin (2 * n)))
    (hYc : Y.card = n) (hZc : Z.card = n) :
    ↥(Y.powerset) ≃ ↥(Z.powerset) :=
  let eY : Fin n ≃ ↥Y := (Y.equivFinOfCardEq hYc).symm
  let eZ : Fin n ≃ ↥Z := (Z.equivFinOfCardEq hZc).symm
  { toFun := fun S =>
      ⟨(Finset.univ.filter fun k : Fin n => (eY k).1 ∉ S.1).image (fun k => (eZ k).1), by
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (eZ k).2⟩
    invFun := fun T =>
      ⟨(Finset.univ.filter fun k : Fin n => (eZ k).1 ∉ T.1).image (fun k => (eY k).1), by
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (eY k).2⟩
    left_inv := fun S => by
      apply Subtype.ext
      ext x
      have hS : S.1 ⊆ Y := Finset.mem_powerset.mp S.2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hkT, rfl⟩
        by_contra hxS
        exact hkT ⟨k, hxS, rfl⟩
      · intro hxS
        have hxY : x ∈ Y := hS hxS
        obtain ⟨k, hk⟩ := eY.surjective ⟨x, hxY⟩
        have hkx : (eY k).1 = x := congrArg Subtype.val hk
        refine ⟨k, ?_, hkx⟩
        rintro ⟨k', hk'S, hk'eq⟩
        have hkk' : k' = k := by
          apply eZ.injective
          exact Subtype.ext hk'eq
        subst hkk'
        exact hk'S (hkx.symm ▸ hxS)
    right_inv := fun T => by
      apply Subtype.ext
      ext z
      have hT : T.1 ⊆ Z := Finset.mem_powerset.mp T.2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hkS, rfl⟩
        by_contra hzT
        exact hkS ⟨k, hzT, rfl⟩
      · intro hzT
        have hzZ : z ∈ Z := hT hzT
        obtain ⟨k, hk⟩ := eZ.surjective ⟨z, hzZ⟩
        have hkz : (eZ k).1 = z := congrArg Subtype.val hk
        refine ⟨k, ?_, hkz⟩
        rintro ⟨k', hk'T, hk'eq⟩
        have hkk' : k' = k := by
          apply eY.injective
          exact Subtype.ext hk'eq
        subst hkk'
        exact hk'T (hkz.symm ▸ hzT) }

private theorem card_union_balComplement {n : Nat} (Y Z : Finset (Fin (2 * n)))
    (hdisj : Disjoint Y Z) (hYc : Y.card = n) (hZc : Z.card = n) (S : ↥(Y.powerset)) :
    (S.1 ∪ (balComplementEquiv Y Z hYc hZc S).1).card = n := by
  let eY : Fin n ≃ ↥Y := (Y.equivFinOfCardEq hYc).symm
  let eZ : Fin n ≃ ↥Z := (Z.equivFinOfCardEq hZc).symm
  have hS : S.1 ⊆ Y := Finset.mem_powerset.mp S.2
  have hT : (balComplementEquiv Y Z hYc hZc S).1 ⊆ Z :=
    Finset.mem_powerset.mp (balComplementEquiv Y Z hYc hZc S).2
  have hST : Disjoint S.1 (balComplementEquiv Y Z hYc hZc S).1 := hdisj.mono hS hT
  rw [Finset.card_union_of_disjoint hST]
  have hcT : (balComplementEquiv Y Z hYc hZc S).1.card =
      (Finset.univ.filter fun k : Fin n => (eY k).1 ∉ S.1).card := by
    rw [balComplementEquiv, Equiv.coe_fn_mk]
    refine Finset.card_image_of_injective _ fun k₁ k₂ h => ?_
    exact eZ.injective (Subtype.ext h)
  have hcS : S.1.card = (Finset.univ.filter fun k : Fin n => (eY k).1 ∈ S.1).card := by
    have himg : S.1 = (Finset.univ.filter fun k : Fin n => (eY k).1 ∈ S.1).image
        (fun k => (eY k).1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hxS
        obtain ⟨k, hk⟩ := eY.surjective ⟨x, hS hxS⟩
        have hkx : (eY k).1 = x := congrArg Subtype.val hk
        exact ⟨k, hkx.symm ▸ hxS, hkx⟩
      · rintro ⟨k, hkS, rfl⟩; exact hkS
    conv_lhs => rw [himg]
    refine Finset.card_image_of_injective _ fun k₁ k₂ h => eY.injective (Subtype.ext h)
  rw [hcS, hcT, Finset.card_filter_add_card_filter_not (fun k : Fin n => (eY k).1 ∈ S.1),
    Finset.card_univ, Fintype.card_fin]

-- Exact entry evaluation of `partMatrix Y Z (metaBalPoly F n eK)`: `X idx` when `S ∪ T = eK idx`
-- and `0` when `(S ∪ T).card ≠ n`.
private theorem partMatrix_metaBalPoly_coeff {F : Type} [Field F] {n : Nat}
    (eK : Fin (balSubsets n).card ≃ ↥(balSubsets n))
    (Y Z : Finset (Fin (2 * n))) (S : ↥(Y.powerset)) (T : ↥(Z.powerset)) :
    (partMatrix Y Z (metaBalPoly F n eK) S T =
      if h : S.1 ∪ T.1 ∈ balSubsets n then MvPolynomial.X (eK.symm ⟨S.1 ∪ T.1, h⟩) else 0) := by
  classical
  simp only [partMatrix, Matrix.of_apply, metaBalPoly, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hmem : S.1 ∪ T.1 ∈ balSubsets n
  · rw [dite_eq_left hmem]
    let idx₀ := eK.symm ⟨S.1 ∪ T.1, hmem⟩
    rw [Finset.sum_eq_single idx₀]
    · simp [idx₀]
    · intro idx _ hne
      rw [ite_eq_right]
      intro hsub
      apply hne
      have heq : (eK idx).1 = S.1 ∪ T.1 := subsetMono_injective (2 * n) hsub
      exact eK.eq_symm_apply.mpr (Subtype.ext heq)
    · intro h; exact absurd (Finset.mem_univ idx₀) h
  · rw [dite_eq_right hmem]
    refine Finset.sum_eq_zero fun idx _ => ?_
    rw [ite_eq_right]
    intro hsub
    have heq : (eK idx).1 = S.1 ∪ T.1 := subsetMono_injective (2 * n) hsub
    exact hmem (heq ▸ (eK idx).2)

-- Specialization `f_a` of `metaBalPoly` at coefficient vector `a`.
private noncomputable def evalBalPoly {F : Type} [Field F] (n : Nat)
    (eK : Fin (balSubsets n).card ≃ ↥(balSubsets n))
    (a : Fin (balSubsets n).card → F) : MvPolynomial (Fin (2 * n)) F :=
  MvPolynomial.map (MvPolynomial.eval₂Hom (RingHom.id F) a) (metaBalPoly F n eK)

private theorem evalBalPoly_isMultilinear {F : Type} [Field F] {n : Nat}
    (eK : Fin (balSubsets n).card ≃ ↥(balSubsets n))
    (a : Fin (balSubsets n).card → F) : IsMultilinear (evalBalPoly n eK a) := by
  classical
  intro μ hμ v
  have hnz : (evalBalPoly n eK a).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  rw [evalBalPoly, metaBalPoly, map_sum, MvPolynomial.coeff_sum] at hnz
  obtain ⟨idx, _, hnz_i⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial] at hnz_i
  have heq : subsetMono (eK idx).1 = μ := by
    by_contra hne
    exact hnz_i (ite_eq_right hne)
  subst heq
  rw [subsetMono_apply]
  split_ifs <;> omega

private theorem evalBalPoly_isHomogeneous {F : Type} [Field F] {n : Nat}
    (eK : Fin (balSubsets n).card ≃ ↥(balSubsets n))
    (a : Fin (balSubsets n).card → F) : (evalBalPoly n eK a).IsHomogeneous n := by
  rw [evalBalPoly, metaBalPoly, map_sum]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun idx _ => ?_
  rw [MvPolynomial.map_monomial]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [subsetMono_degree]
  exact (Finset.mem_powersetCard.mp (eK idx).2).2

private theorem map_det_eq {R S ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix ι ι R) :
    φ M.det = (M.map φ).det := by
  rw [RingHom.map_det]; rfl

/-- **Homogeneous Full-Rank & Full-MaxRank Existence over Any Field Subset `|S| > C(2n, n)`
(`0` Black Boxes via Combinatorial Nullstellensatz):** For every field `F`, any `n : Nat`, and
any `S : Finset F` with `Nat.choose (2 * n) n < S.card`, there exists a multilinear homogeneous
degree-`n` polynomial `f : MvPolynomial (Fin (2 * n)) F` satisfying `IsFullRank F f` and
`IsFullMaxRank F f` (with coefficients supported in `S`). -/
theorem kms13_exists_homog_fullMaxRank_of_finset {F : Type} [Field F] (n : Nat) (S : Finset F)
    (hcard : Nat.choose (2 * n) n < S.card) :
    ∃ f : MvPolynomial (Fin (2 * n)) F,
      f.IsHomogeneous n ∧ IsFullRank F f ∧ IsFullMaxRank F f := by
  classical
  let eK : Fin (balSubsets n).card ≃ ↥(balSubsets n) := (balSubsets n).equivFin.symm
  let metaF := metaBalPoly F n eK
  let detPoly (Y : ↥(balSubsets n)) : MvPolynomial (Fin (balSubsets n).card) F :=
    let Z : Finset (Fin (2 * n)) := Finset.univ \ Y.1
    have hYc : Y.1.card = n := (Finset.mem_powersetCard.mp Y.2).2
    have hZc : Z.card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hYc]
      omega
    ((partMatrix Y.1 Z metaF).submatrix (Equiv.refl _) (balComplementEquiv Y.1 Z hYc hZc)).det
  have hdet_ne : ∀ Y : ↥(balSubsets n), detPoly Y ≠ 0 := by
    intro Y
    let Z : Finset (Fin (2 * n)) := Finset.univ \ Y.1
    have hYc : Y.1.card = n := (Finset.mem_powersetCard.mp Y.2).2
    have hZc : Z.card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hYc]
      omega
    have hdisj : Disjoint Y.1 Z := disjoint_sdiff_self_right
    let eYZ := balComplementEquiv Y.1 Z hYc hZc
    let aY : Fin (balSubsets n).card → F := fun idx =>
      if ∃ R : ↥(Y.1.powerset), (eK idx).1 = R.1 ∪ (eYZ R).1 then 1 else 0
    have heval : MvPolynomial.eval aY (detPoly Y) = 1 := by
      change (MvPolynomial.eval₂Hom (RingHom.id F) aY) (detPoly Y) = 1
      dsimp only [detPoly]
      rw [map_det_eq]
      have hmat : ((partMatrix Y.1 Z metaF).submatrix (Equiv.refl _) eYZ).map
          (MvPolynomial.eval₂Hom (RingHom.id F) aY) = 1 := by
        ext R₁ R₂
        simp only [Matrix.map_apply, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]
        rw [partMatrix_metaBalPoly_coeff]
        by_cases hmem : R₁.1 ∪ (eYZ R₂).1 ∈ balSubsets n
        · rw [dite_eq_left hmem, MvPolynomial.eval₂Hom_X']
          simp only [aY, eK.apply_symm_apply]
          by_cases heq : R₁ = R₂
          · subst heq
            rw [ite_eq_left, ite_eq_left rfl]
            exact ⟨R₁, rfl⟩
          · rw [ite_eq_right heq, ite_eq_right]
            rintro ⟨R, hR⟩
            apply heq
            have hs1 : R₁.1 ⊆ Y.1 := Finset.mem_powerset.mp R₁.2
            have hs : R.1 ⊆ Y.1 := Finset.mem_powerset.mp R.2
            have ht2 : (eYZ R₂).1 ⊆ Z := Finset.mem_powerset.mp (eYZ R₂).2
            have ht : (eYZ R).1 ⊆ Z := Finset.mem_powerset.mp (eYZ R).2
            have hR1 : R₁.1 = R.1 := by
              have h1 := congrArg (· ∩ Y.1) hR
              have hd2 : Disjoint Y.1 (eYZ R₂).1 := hdisj.mono_right ht2
              have hd : Disjoint Y.1 (eYZ R).1 := hdisj.mono_right ht
              rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs1,
                Finset.disjoint_iff_inter_eq_empty.mp hd2.symm, Finset.union_empty,
                Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs,
                Finset.disjoint_iff_inter_eq_empty.mp hd.symm, Finset.union_empty] at h1
              exact h1
            have hT2 : (eYZ R₂).1 = (eYZ R).1 := by
              have h2 := congrArg (· ∩ Z) hR
              have hds1 : Disjoint R₁.1 Z := hdisj.mono_left hs1
              have hds : Disjoint R.1 Z := hdisj.mono_left hs
              rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hds1,
                Finset.empty_union, Finset.inter_eq_left.mpr ht2,
                Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hds,
                Finset.empty_union, Finset.inter_eq_left.mpr ht] at h2
              exact h2
            have hR2 : R₂ = R := eYZ.injective (Subtype.ext hT2)
            exact (Subtype.ext hR1).trans hR2.symm
        · rw [dite_eq_right hmem, map_zero]
          by_cases heq : R₁ = R₂
          · subst heq
            exfalso
            apply hmem
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              card_union_balComplement Y.1 Z hdisj hYc hZc R₁⟩
          · simp [heq]
      rw [hmat, Matrix.det_one]
    intro h0
    rw [h0, map_zero] at heval
    exact zero_ne_one heval
  have hdet_deg : ∀ (Y : ↥(balSubsets n)) (idx : Fin (balSubsets n).card),
      (detPoly Y).degreeOf idx ≤ 1 := by
    intro Y idx
    let Z : Finset (Fin (2 * n)) := Finset.univ \ Y.1
    have hYc : Y.1.card = n := (Finset.mem_powersetCard.mp Y.2).2
    have hZc : Z.card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hYc]
      omega
    have hdisj : Disjoint Y.1 Z := disjoint_sdiff_self_right
    let eYZ := balComplementEquiv Y.1 Z hYc hZc
    let M := (partMatrix Y.1 Z metaF).submatrix (Equiv.refl _) eYZ
    change M.det.degreeOf idx ≤ 1
    rw [Matrix.det_apply]
    refine (MvPolynomial.degreeOf_sum_le idx Finset.univ _).trans (Finset.sup_le fun σ _ => ?_)
    have hdeg_zsmul : (Equiv.Perm.sign σ • ∏ i : ↥(Y.1.powerset), M (σ i) i).degreeOf idx ≤
        (∏ i : ↥(Y.1.powerset), M (σ i) i).degreeOf idx := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simp [h1]
      · have hneg : -(∏ i : ↥(Y.1.powerset), M (σ i) i) =
            MvPolynomial.C (-1 : F) * ∏ i : ↥(Y.1.powerset), M (σ i) i := by
          rw [map_neg, map_one, neg_one_mul]
        rw [h1, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, hneg]
        refine (MvPolynomial.degreeOf_mul_le idx _ _).trans ?_
        rw [MvPolynomial.degreeOf_C, zero_add]
    refine hdeg_zsmul.trans ((MvPolynomial.degreeOf_prod_le idx Finset.univ _).trans ?_)
    have huniq_col : ∃ S₀ : ↥(Y.1.powerset), ∀ S : ↥(Y.1.powerset),
        (M (σ S) S).degreeOf idx ≤ if S = S₀ then 1 else 0 := by
      by_cases hex : ∃ S : ↥(Y.1.powerset), (σ S).1 ∪ (eYZ S).1 = (eK idx).1
      · obtain ⟨S₀, hS₀⟩ := hex
        refine ⟨S₀, fun S => ?_⟩
        by_cases hSS₀ : S = S₀
        · subst hSS₀
          rw [ite_eq_left rfl]
          dsimp only [M, Matrix.submatrix_apply, Equiv.refl_apply]
          rw [partMatrix_metaBalPoly_coeff]
          split_ifs with hmem
          · have hdegX : (MvPolynomial.X (R := F) (eK.symm ⟨(σ S).1 ∪ (eYZ S).1, hmem⟩)).degreeOf idx ≤ 1 := by
              by_cases hid : eK.symm ⟨(σ S).1 ∪ (eYZ S).1, hmem⟩ = idx
              · rw [hid, MvPolynomial.degreeOf_X]; simp
              · rw [MvPolynomial.degreeOf_X, ite_eq_right (Ne.symm hid)]; omega
            exact hdegX
          · simp
        · rw [ite_eq_right hSS₀]
          dsimp only [M, Matrix.submatrix_apply, Equiv.refl_apply]
          rw [partMatrix_metaBalPoly_coeff]
          split_ifs with hmem
          · have hne_idx : eK.symm ⟨(σ S).1 ∪ (eYZ S).1, hmem⟩ ≠ idx := by
              intro hid
              have heq := congrArg Subtype.val (eK.symm_apply_eq.mp hid)
              have heqZ := congrArg (· ∩ Z) (heq.trans hS₀.symm)
              have hs1 : (σ S).1 ⊆ Y.1 := Finset.mem_powerset.mp (σ S).2
              have hs0 : (σ S₀).1 ⊆ Y.1 := Finset.mem_powerset.mp (σ S₀).2
              have ht1 : (eYZ S).1 ⊆ Z := Finset.mem_powerset.mp (eYZ S).2
              have ht0 : (eYZ S₀).1 ⊆ Z := Finset.mem_powerset.mp (eYZ S₀).2
              have hd1 : Disjoint (σ S).1 Z := hdisj.mono_left hs1
              have hd0 : Disjoint (σ S₀).1 Z := hdisj.mono_left hs0
              rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd1,
                Finset.empty_union, Finset.inter_eq_left.mpr ht1,
                Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd0,
                Finset.empty_union, Finset.inter_eq_left.mpr ht0] at heqZ
              exact hSS₀ (eYZ.injective (Subtype.ext heqZ))
            rw [MvPolynomial.degreeOf_X, ite_eq_right hne_idx.symm]
          · simp
      · let S₀ : ↥(Y.1.powerset) := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
        refine ⟨S₀, fun S => ?_⟩
        have hneU : (σ S).1 ∪ (eYZ S).1 ≠ (eK idx).1 := fun h => hex ⟨S, h⟩
        have hle0 : (M (σ S) S).degreeOf idx ≤ 0 := by
          dsimp only [M, Matrix.submatrix_apply, Equiv.refl_apply]
          rw [partMatrix_metaBalPoly_coeff]
          split_ifs with hmem
          · have hne_idx : eK.symm ⟨(σ S).1 ∪ (eYZ S).1, hmem⟩ ≠ idx := fun hid =>
              hneU (congrArg Subtype.val (eK.symm_apply_eq.mp hid))
            rw [MvPolynomial.degreeOf_X, ite_eq_right hne_idx.symm]
          · simp
        exact hle0.trans (by split_ifs <;> omega)
    obtain ⟨S₀, hS₀⟩ := huniq_col
    calc (∑ S : ↥(Y.1.powerset), (M (σ S) S).degreeOf idx)
        ≤ ∑ S : ↥(Y.1.powerset), (if S = S₀ then 1 else 0) :=
          Finset.sum_le_sum fun S _ => hS₀ S
      _ = 1 := by simp
  let P : MvPolynomial (Fin (balSubsets n).card) F := ∏ Y : ↥(balSubsets n), detPoly Y
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Y _ => hdet_ne Y
  have hP_deg : ∀ idx : Fin (balSubsets n).card, P.degreeOf idx ≤ Nat.choose (2 * n) n := by
    intro idx
    calc P.degreeOf idx
        ≤ ∑ Y : ↥(balSubsets n), (detPoly Y).degreeOf idx := MvPolynomial.degreeOf_prod_le _ _ _
      _ ≤ ∑ _Y : ↥(balSubsets n), 1 := Finset.sum_le_sum fun Y _ => hdet_deg Y idx
      _ = (balSubsets n).card := by simp
      _ = Nat.choose (2 * n) n := card_balSubsets n
  have hex_a : ∃ a : Fin (balSubsets n).card → F, MvPolynomial.eval a P ≠ 0 := by
    by_contra hvan
    push Not at hvan
    exact hP_ne (alonNullstellensatz P (fun _ => Nat.choose (2 * n) n) (fun _ => S)
      hP_deg (fun _ => hcard) (fun x _ => hvan x))
  obtain ⟨a, ha⟩ := hex_a
  let f := evalBalPoly n eK a
  have hpart_full : ∀ Y Z : Finset (Fin (2 * n)),
      Disjoint Y Z → Y ∪ Z = Finset.univ → Y.card = n → Z.card = n →
      (partMatrix Y Z f).rank = 2 ^ n := by
    intro Y Z hdisj hcov hYc hZc
    have hYmem : Y ∈ balSubsets n := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYc⟩
    have hZa_eq : Z = Finset.univ \ Y := by
      ext v
      have hv := Finset.ext_iff.mp hcov v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_sdiff, true_and] at hv ⊢
      exact ⟨fun hvZ => fun hvY => Finset.disjoint_left.mp hdisj hvY hvZ,
        fun hnY => hv.resolve_left hnY⟩
    have hP_eval := ha
    rw [map_prod] at hP_eval
    have hdet_eval : MvPolynomial.eval a (detPoly ⟨Y, hYmem⟩) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hP_eval ⟨Y, hYmem⟩ (Finset.mem_univ _)
    let eYZ := balComplementEquiv Y Z hYc hZc
    have hZ_diff : (Finset.univ \ Y).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hYc]
      omega
    have hsub_map : (partMatrix Y Z f).submatrix (Equiv.refl _) eYZ =
        ((partMatrix Y (Finset.univ \ Y) metaF).submatrix (Equiv.refl _)
          (balComplementEquiv Y (Finset.univ \ Y) hYc hZ_diff)).map
            (MvPolynomial.eval₂Hom (RingHom.id F) a) := by
      ext R₁ R₂
      have hT_eq : (eYZ R₂).1 =
          (balComplementEquiv Y (Finset.univ \ Y) hYc hZ_diff R₂).1 := by
        simp only [eYZ, balComplementEquiv, Equiv.coe_fn_mk]
        have hZsub : Finset.univ \ Y = Z := hZa_eq.symm
        subst hZsub
        rfl
      simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.map_apply, partMatrix,
        Matrix.of_apply, f, evalBalPoly, MvPolynomial.coeff_map, hT_eq]
      rfl
    have hdet_ne0 : ((partMatrix Y Z f).submatrix (Equiv.refl _) eYZ).det ≠ 0 := by
      change (MvPolynomial.eval₂Hom (RingHom.id F) a) (detPoly ⟨Y, hYmem⟩) ≠ 0 at hdet_eval
      dsimp only [detPoly] at hdet_eval
      rw [map_det_eq] at hdet_eval
      rw [← hsub_map] at hdet_eval
      exact hdet_eval
    have hrank_sub : ((partMatrix Y Z f).submatrix (Equiv.refl _) eYZ).rank = 2 ^ n := by
      rw [Matrix.rank_of_det_ne_zero hdet_ne0, Fintype.card_coe, Finset.card_powerset, hYc]
    rwa [← matrix_rank_submatrix_equiv (partMatrix Y Z f) (Equiv.refl _) eYZ]
  obtain ⟨hfr, hfm⟩ := isFullRank_of_partMatrix_full (evalBalPoly_isMultilinear eK a) hpart_full
  exact ⟨f, evalBalPoly_isHomogeneous eK a, hfr, hfm⟩

/-- Over any finite field `F` with `Nat.choose (2 * n) n < Fintype.card F`, there exists a
multilinear homogeneous degree-`n` polynomial satisfying `IsFullRank F f` and `IsFullMaxRank F f`. -/
theorem kms13_exists_homog_fullMaxRank_of_card_gt {F : Type} [Field F] [Fintype F]
    (n : Nat) (hcard : Nat.choose (2 * n) n < Fintype.card F) :
    ∃ f : MvPolynomial (Fin (2 * n)) F,
      f.IsHomogeneous n ∧ IsFullRank F f ∧ IsFullMaxRank F f :=
  kms13_exists_homog_fullMaxRank_of_finset n Finset.univ (by simpa [Finset.card_univ] using hcard)

/-- Over any infinite field `F`, every `n : Nat` admits a multilinear homogeneous degree-`n`
polynomial satisfying `IsFullRank F f` and `IsFullMaxRank F f`. -/
theorem kms13_exists_homog_fullMaxRank_of_infinite {F : Type} [Field F] [Infinite F] (n : Nat) :
    ∃ f : MvPolynomial (Fin (2 * n)) F,
      f.IsHomogeneous n ∧ IsFullRank F f ∧ IsFullMaxRank F f := by
  obtain ⟨S, hSc⟩ := Infinite.exists_subset_card_eq F (Nat.choose (2 * n) n + 1)
  exact kms13_exists_homog_fullMaxRank_of_finset n S (by omega)

/-- Concrete degree-2 full-rank witness over `𝔽₅`:
`x₀ x₁ + x₀ x₂ + x₀ x₃ + x₁ x₂ + 2 x₁ x₃ + 3 x₂ x₃`. -/
noncomputable def f5Deg2Witness : MvPolynomial (Fin (2 * 2)) (ZMod 5) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.C 2 * (MvPolynomial.X 1 * MvPolynomial.X 3) +
    MvPolynomial.C 3 * (MvPolynomial.X 2 * MvPolynomial.X 3)

private theorem f5Deg2Witness_isMultilinear : IsMultilinear f5Deg2Witness := by
  have hm : ∀ (a b : Fin (2 * 2)) (c : ZMod 5), a ≠ b →
      IsMultilinear (MvPolynomial.C c * (MvPolynomial.X a * MvPolynomial.X b)) := by
    intro a b c hab μ hμ v
    have hcoeff : (MvPolynomial.C c * (MvPolynomial.X a * MvPolynomial.X b)).coeff μ ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hμ
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hcoeff
    have heq : Finsupp.single a 1 + Finsupp.single b 1 = μ := by
      by_contra hne; exact hcoeff (ite_eq_right hne)
    subst heq
    rw [Finsupp.add_apply]
    by_cases hva : v = a <;> by_cases hvb : v = b
    · subst hva; exact absurd hvb hab
    · simp [hva, hab.symm]
    · simp [hvb, hab]
    · simp [hva, hvb]
  have hadd : ∀ p q : MvPolynomial (Fin (2 * 2)) (ZMod 5),
      IsMultilinear p → IsMultilinear q → IsMultilinear (p + q) := by
    intro p q hp hq μ hμ v
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
    · exact hp μ h v
    · exact hq μ h v
  have h1 : ∀ a b : Fin (2 * 2), a ≠ b →
      IsMultilinear (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin (2 * 2)) (ZMod 5)) := by
    intro a b hab
    simpa using hm a b 1 hab
  dsimp only [f5Deg2Witness]
  refine hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _
    (h1 0 1 (by decide)) (h1 0 2 (by decide))) (h1 0 3 (by decide))) (h1 1 2 (by decide)))
    (hm 1 3 2 (by decide))) (hm 2 3 3 (by decide))

private theorem coeff_pair_X_mul {F : Type} [CommSemiring F] {N : Nat} (a b : Fin N) (c : F)
    (U : Finset (Fin N)) :
    (MvPolynomial.C c * (MvPolynomial.X a * MvPolynomial.X b)).coeff (subsetMono U) =
      if a ≠ b ∧ U = {a, b} then c else 0 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  by_cases hcond : a ≠ b ∧ U = {a, b}
  · have heq : Finsupp.single a 1 + Finsupp.single b 1 = subsetMono U := by
      have hdisj : Disjoint ({a} : Finset (Fin N)) {b} := Finset.disjoint_singleton.mpr hcond.1
      rw [hcond.2, ← Finset.singleton_union, subsetMono_union hdisj]
      simp [subsetMono]
    rw [ite_eq_left hcond, ite_eq_left heq]
  · rw [ite_eq_right hcond, ite_eq_right]
    intro heq
    apply hcond
    by_cases hab : a = b
    · subst hab
      have h2 := DFunLike.congr_fun heq a
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, subsetMono_apply] at h2
      (split_ifs at h2; omega)
    · refine ⟨hab, subsetMono_injective N ?_⟩
      have hdisj : Disjoint ({a} : Finset (Fin N)) {b} := Finset.disjoint_singleton.mpr hab
      rw [← Finset.singleton_union, subsetMono_union hdisj]
      simpa [subsetMono] using heq.symm

private theorem rank_four_skewBlock {F : Type} [Field F] {α β p q r s : F}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hdet : p * s - q * r ≠ 0) :
    Matrix.rank (![![0, 0, 0, α], ![0, p, q, 0], ![0, r, s, 0], ![β, 0, 0, 0]] :
      Matrix (Fin 4) (Fin 4) F) = 4 := by
  let Δ := p * s - q * r
  let M : Matrix (Fin 4) (Fin 4) F :=
    ![![0, 0, 0, α], ![0, p, q, 0], ![0, r, s, 0], ![β, 0, 0, 0]]
  let N : Matrix (Fin 4) (Fin 4) F :=
    ![![0, 0, 0, β⁻¹], ![0, s * Δ⁻¹, -q * Δ⁻¹, 0], ![0, -r * Δ⁻¹, p * Δ⁻¹, 0], ![α⁻¹, 0, 0, 0]]
  have hMN : M * N = 1 := by
    have hΔ : Δ ≠ 0 := hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four]
       dsimp only [M, N]
       simp
       try exact mul_inv_cancel₀ hα
       try exact mul_inv_cancel₀ hβ
       try (field_simp [hΔ]; dsimp only [Δ]; ring))
  have h1 : (1 : Matrix (Fin 4) (Fin 4) F).rank = 4 := by simp [Matrix.rank_one]
  refine le_antisymm ((matrix_rank_le_card_height M).trans (by simp)) ?_
  calc 4 = (1 : Matrix (Fin 4) (Fin 4) F).rank := h1.symm
    _ = (M * N).rank := by rw [hMN]
    _ ≤ M.rank := Matrix.rank_mul_le_left M N

private theorem f5_pair_coeff_eq {U : Finset (Fin 4)} :
    f5Deg2Witness.coeff (subsetMono U) =
      (if U = {0, 1} then 1 else 0) + (if U = {0, 2} then 1 else 0) +
      (if U = {0, 3} then 1 else 0) + (if U = {1, 2} then 1 else 0) +
      (if U = {1, 3} then 2 else 0) + (if U = {2, 3} then 3 else 0) := by
  dsimp only [f5Deg2Witness]
  simp_rw [mv_coeff_add']
  have h01 := coeff_pair_X_mul (0 : Fin 4) 1 (1 : ZMod 5) U
  have h02 := coeff_pair_X_mul (0 : Fin 4) 2 (1 : ZMod 5) U
  have h03 := coeff_pair_X_mul (0 : Fin 4) 3 (1 : ZMod 5) U
  have h12 := coeff_pair_X_mul (1 : Fin 4) 2 (1 : ZMod 5) U
  have h13 := coeff_pair_X_mul (1 : Fin 4) 3 (2 : ZMod 5) U
  have h23 := coeff_pair_X_mul (2 : Fin 4) 3 (3 : ZMod 5) U
  simp only [MvPolynomial.C_1, one_mul] at h01 h02 h03 h12
  rw [h01, h02, h03, h12, h13, h23]
  simp [Fin.ext_iff]

private theorem zmod5_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide
private theorem zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide
private theorem zmod5_three_ne_zero : (3 : ZMod 5) ≠ 0 := by decide
private theorem zmod5_det_12_ne_zero : (1 : ZMod 5) * 2 - 1 * 1 ≠ 0 := by decide
private theorem zmod5_det_13_ne_zero : (1 : ZMod 5) * 3 - 1 * 1 ≠ 0 := by decide
private theorem zmod5_det_13_12_ne_zero : (1 : ZMod 5) * 3 - 1 * 2 ≠ 0 := by decide
private theorem zmod5_det_13_21_ne_zero : (1 : ZMod 5) * 3 - 2 * 1 ≠ 0 := by decide

private theorem f5_coeff_01 : f5Deg2Witness.coeff (subsetMono {0, 1}) = 1 := by
  rw [f5_pair_coeff_eq]; decide
private theorem f5_coeff_02 : f5Deg2Witness.coeff (subsetMono {0, 2}) = 1 := by
  rw [f5_pair_coeff_eq]; decide
private theorem f5_coeff_03 : f5Deg2Witness.coeff (subsetMono {0, 3}) = 1 := by
  rw [f5_pair_coeff_eq]; decide
private theorem f5_coeff_12 : f5Deg2Witness.coeff (subsetMono {1, 2}) = 1 := by
  rw [f5_pair_coeff_eq]; decide
private theorem f5_coeff_13 : f5Deg2Witness.coeff (subsetMono {1, 3}) = 2 := by
  rw [f5_pair_coeff_eq]; decide
private theorem f5_coeff_23 : f5Deg2Witness.coeff (subsetMono {2, 3}) = 3 := by
  rw [f5_pair_coeff_eq]; decide

private theorem finset4_pair_cases (Y : Finset (Fin 4)) (hYc : Y.card = 2) :
    (Y = {0, 1} ∧ Finset.univ \ Y = {2, 3}) ∨
    (Y = {0, 2} ∧ Finset.univ \ Y = {1, 3}) ∨
    (Y = {0, 3} ∧ Finset.univ \ Y = {1, 2}) ∨
    (Y = {1, 2} ∧ Finset.univ \ Y = {0, 3}) ∨
    (Y = {1, 3} ∧ Finset.univ \ Y = {0, 2}) ∨
    (Y = {2, 3} ∧ Finset.univ \ Y = {0, 1}) := by
  revert Y hYc; decide

private theorem f5Deg2Witness_isHomogeneous : f5Deg2Witness.IsHomogeneous 2 := by
  have hp : ∀ (a b : Fin (2 * 2)) (c : ZMod 5),
      (MvPolynomial.C c * (MvPolynomial.X a * MvPolynomial.X b)).IsHomogeneous 2 := by
    intro a b c
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.C_mul_monomial, mul_one]
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have h1 : ∀ a b : Fin (2 * 2),
      (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin (2 * 2)) (ZMod 5)).IsHomogeneous 2 := by
    intro a b
    simpa only [map_one, one_mul] using hp a b 1
  dsimp only [f5Deg2Witness]
  exact ((((((h1 0 1).add (h1 0 2)).add (h1 0 3)).add (h1 1 2)).add
    (hp 1 3 2)).add (hp 2 3 3))

/-- **Concrete Finite-Field Degree-2 Witness over `𝔽₅`:** `f5Deg2Witness` is homogeneous of degree
2 and satisfies both `IsFullRank (ZMod 5) f5Deg2Witness` and `IsFullMaxRank (ZMod 5) f5Deg2Witness`. -/
theorem f5_deg2_homog_fullMaxRank :
    letI : Fact (Nat.Prime 5) := zmod5_fact_prime
    f5Deg2Witness.IsHomogeneous 2 ∧
      IsFullRank (ZMod 5) f5Deg2Witness ∧ IsFullMaxRank (ZMod 5) f5Deg2Witness := by
  have : Fact (Nat.Prime 5) := zmod5_fact_prime
  have hhom : f5Deg2Witness.IsHomogeneous 2 := f5Deg2Witness_isHomogeneous
  have hpart : ∀ Y Z : Finset (Fin 4),
      Disjoint Y Z → Y ∪ Z = Finset.univ → Y.card = 2 → Z.card = 2 →
      (partMatrix Y Z f5Deg2Witness).rank = 4 := by
    intro Y Z hdisj hcov hYc hZc
    have hZeq : Z = Finset.univ \ Y := by
      ext v
      have hv := Finset.ext_iff.mp hcov v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_sdiff, true_and] at hv ⊢
      exact ⟨fun hvZ => fun hvY => Finset.disjoint_left.mp hdisj hvY hvZ,
        fun hnY => hv.resolve_left hnY⟩
    subst hZeq
    have helper : ∀ (a b c d : Fin 4),
        a ≠ b → c ≠ d → Disjoint ({a, b} : Finset (Fin 4)) {c, d} →
        Y = {a, b} → Finset.univ \ Y = {c, d} →
        f5Deg2Witness.coeff (subsetMono {c, d}) ≠ 0 →
        f5Deg2Witness.coeff (subsetMono {a, b}) ≠ 0 →
        f5Deg2Witness.coeff (subsetMono {a, c}) * f5Deg2Witness.coeff (subsetMono {b, d}) -
          f5Deg2Witness.coeff (subsetMono {a, d}) * f5Deg2Witness.coeff (subsetMono {b, c}) ≠ 0 →
        (partMatrix Y (Finset.univ \ Y) f5Deg2Witness).rank = 4 := by
      intro a b c d hab hcd hdisj2 hYa hZd hcc hcab hcdet
      let pset2 (x y : Fin 4) (hxy : x ≠ y) (W : Finset (Fin 4)) (hW : W = {x, y}) :
          Fin 4 ≃ ↥(W.powerset) :=
        { toFun := fun
            | 0 => ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
            | 1 => ⟨{x}, Finset.mem_powerset.mpr (by rw [hW]; simp)⟩
            | 2 => ⟨{y}, Finset.mem_powerset.mpr (by rw [hW]; simp)⟩
            | 3 => ⟨{x, y}, Finset.mem_powerset.mpr (by rw [hW])⟩
          invFun := fun S =>
            if x ∈ S.1 then (if y ∈ S.1 then 3 else 1) else (if y ∈ S.1 then 2 else 0)
          left_inv := fun k => by
            fin_cases k
            · simp
            · simp [hxy.symm]
            · simp [hxy]
            · simp
          right_inv := fun S => by
            have hsub : S.1 ⊆ {x, y} := hW ▸ Finset.mem_powerset.mp S.2
            apply Subtype.ext
            by_cases hx : x ∈ S.1 <;> by_cases hy : y ∈ S.1
            · simp only [hx, hy, ↓reduceIte]
              exact (Finset.Subset.antisymm hsub
                (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)).symm
            · simp only [hx, hy, ↓reduceIte]
              ext w
              refine ⟨fun hw => (Finset.mem_singleton.mp hw) ▸ hx, fun hw => ?_⟩
              exact Finset.mem_singleton.mpr
                ((Finset.mem_insert.mp (hsub hw)).resolve_right fun h =>
                  hy (Finset.mem_singleton.mp h ▸ hw))
            · simp only [hx, hy, ↓reduceIte]
              ext w
              refine ⟨fun hw => (Finset.mem_singleton.mp hw) ▸ hy, fun hw => ?_⟩
              exact (Finset.mem_insert.mp (hsub hw)).resolve_left fun h => hx (h ▸ hw)
            · simp only [hx, hy, ↓reduceIte]
              ext w
              refine ⟨fun hw => False.elim (Finset.notMem_empty w hw), fun hw => False.elim ?_⟩
              exact (Finset.mem_insert.mp (hsub hw)).elim
                (fun h => hx (h ▸ hw)) fun h => hy (Finset.mem_singleton.mp h ▸ hw) }
      let eY := pset2 a b hab Y hYa
      let eZ := pset2 c d hcd (Finset.univ \ Y) hZd
      have hcard0 : ∀ (U : Finset (Fin 4)), U.card ≠ 2 → f5Deg2Witness.coeff (subsetMono U) = 0 := by
        intro U hU
        rw [f5_pair_coeff_eq]
        have hn01 : U ≠ {0, 1} := fun h => hU (by rw [h]; decide)
        have hn02 : U ≠ {0, 2} := fun h => hU (by rw [h]; decide)
        have hn03 : U ≠ {0, 3} := fun h => hU (by rw [h]; decide)
        have hn12 : U ≠ {1, 2} := fun h => hU (by rw [h]; decide)
        have hn13 : U ≠ {1, 3} := fun h => hU (by rw [h]; decide)
        have hn23 : U ≠ {2, 3} := fun h => hU (by rw [h]; decide)
        simp [hn01, hn02, hn03, hn12, hn13, hn23]
      have hmat : (partMatrix Y (Finset.univ \ Y) f5Deg2Witness).submatrix eY eZ =
          ![![0, 0, 0, f5Deg2Witness.coeff (subsetMono {c, d})],
            ![0, f5Deg2Witness.coeff (subsetMono {a, c}),
              f5Deg2Witness.coeff (subsetMono {a, d}), 0],
            ![0, f5Deg2Witness.coeff (subsetMono {b, c}),
              f5Deg2Witness.coeff (subsetMono {b, d}), 0],
            ![f5Deg2Witness.coeff (subsetMono {a, b}), 0, 0, 0]] := by
        have ha_in_ab : a ∈ ({a, b} : Finset (Fin 4)) := Finset.mem_insert_self a {b}
        have hb_in_ab : b ∈ ({a, b} : Finset (Fin 4)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have ha_nc : a ≠ c := fun h =>
          Finset.disjoint_left.mp hdisj2 ha_in_ab (Finset.mem_insert.mpr (Or.inl h))
        have ha_nd : a ≠ d := fun h => Finset.disjoint_left.mp hdisj2 ha_in_ab
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        have hb_nc : b ≠ c := fun h =>
          Finset.disjoint_left.mp hdisj2 hb_in_ab (Finset.mem_insert.mpr (Or.inl h))
        have hb_nd : b ≠ d := fun h => Finset.disjoint_left.mp hdisj2 hb_in_ab
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.submatrix_apply, partMatrix, Matrix.of_apply, eY, eZ, pset2,
            Equiv.coe_fn_mk, Finset.empty_union, Finset.union_empty, Finset.singleton_union]
        · exact hcard0 _ (by decide)
        · exact hcard0 _ (by simp)
        · exact hcard0 _ (by simp)
        · simp
        · exact hcard0 _ (by simp)
        · simp
        · simp
        · exact hcard0 _ (by rw [Finset.card_insert_of_notMem (by simp [ha_nc, ha_nd]),
            Finset.card_pair hcd]; omega)
        · exact hcard0 _ (by simp)
        · simp
        · simp
        · exact hcard0 _ (by rw [Finset.card_insert_of_notMem (by simp [hb_nc, hb_nd]),
            Finset.card_pair hcd]; omega)
        · simp
        · exact hcard0 _ (by
            have : c ∉ ({a, b} : Finset (Fin 4)) := by simp [ha_nc.symm, hb_nc.symm]
            rw [show ({a, b} : Finset (Fin 4)) ∪ {c} = insert c {a, b} by
                ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
              Finset.card_insert_of_notMem this, Finset.card_pair hab]; omega)
        · exact hcard0 _ (by
            have : d ∉ ({a, b} : Finset (Fin 4)) := by simp [ha_nd.symm, hb_nd.symm]
            rw [show ({a, b} : Finset (Fin 4)) ∪ {d} = insert d {a, b} by
                ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
              Finset.card_insert_of_notMem this, Finset.card_pair hab]; omega)
        · exact hcard0 _ (by
            rw [Finset.card_union_of_disjoint hdisj2, Finset.card_pair hab, Finset.card_pair hcd]; omega)
      rw [← matrix_rank_submatrix_equiv (partMatrix Y (Finset.univ \ Y) f5Deg2Witness) eY eZ,
        hmat]
      exact rank_four_skewBlock hcc hcab hcdet
    have hcases := finset4_pair_cases Y hYc
    rcases hcases with ⟨hY, hZ⟩ | ⟨hY, hZ⟩ | ⟨hY, hZ⟩ | ⟨hY, hZ⟩ | ⟨hY, hZ⟩ | ⟨hY, hZ⟩
    · refine helper 0 1 2 3 (by decide) (by decide) (by decide) hY hZ
        (f5_coeff_23 ▸ zmod5_three_ne_zero) (f5_coeff_01 ▸ zmod5_one_ne_zero) ?_
      rw [f5_coeff_02, f5_coeff_13, f5_coeff_03, f5_coeff_12]; exact zmod5_det_12_ne_zero
    · refine helper 0 2 1 3 (by decide) (by decide) (by decide) hY hZ
        (f5_coeff_13 ▸ zmod5_two_ne_zero) (f5_coeff_02 ▸ zmod5_one_ne_zero) ?_
      rw [Finset.pair_comm 2 1, f5_coeff_01, f5_coeff_23, f5_coeff_03, f5_coeff_12]
      exact zmod5_det_13_ne_zero
    · refine helper 0 3 1 2 (by decide) (by decide) (by decide) hY hZ
        (f5_coeff_12 ▸ zmod5_one_ne_zero) (f5_coeff_03 ▸ zmod5_one_ne_zero) ?_
      rw [Finset.pair_comm 3 2, Finset.pair_comm 3 1,
        f5_coeff_01, f5_coeff_23, f5_coeff_02, f5_coeff_13]
      exact zmod5_det_13_12_ne_zero
    · refine helper 1 2 0 3 (by decide) (by decide) (by decide) hY hZ
        (f5_coeff_03 ▸ zmod5_one_ne_zero) (f5_coeff_12 ▸ zmod5_one_ne_zero) ?_
      rw [Finset.pair_comm 1 0, Finset.pair_comm 2 0,
        f5_coeff_01, f5_coeff_23, f5_coeff_13, f5_coeff_02]
      exact zmod5_det_13_21_ne_zero
    · refine helper 1 3 0 2 (by decide) (by decide) (by decide) hY hZ
        (f5_coeff_02 ▸ zmod5_one_ne_zero) (f5_coeff_13 ▸ zmod5_two_ne_zero) ?_
      rw [Finset.pair_comm 1 0, Finset.pair_comm 3 2, Finset.pair_comm 3 0,
        f5_coeff_01, f5_coeff_23, f5_coeff_12, f5_coeff_03]
      exact zmod5_det_13_ne_zero
    · refine helper 2 3 0 1 (by decide) (by decide) (by decide) hY hZ
        (f5_coeff_01 ▸ zmod5_one_ne_zero) (f5_coeff_23 ▸ zmod5_three_ne_zero) ?_
      rw [Finset.pair_comm 2 0, Finset.pair_comm 3 1, Finset.pair_comm 2 1, Finset.pair_comm 3 0,
        f5_coeff_02, f5_coeff_13, f5_coeff_12, f5_coeff_03]
      exact zmod5_det_12_ne_zero
  obtain ⟨hfr, hfm⟩ := isFullRank_of_partMatrix_full f5Deg2Witness_isMultilinear hpart
  exact ⟨hhom, hfr, hfm⟩

private theorem rank_lt_of_left_nullvec {α F : Type} [Fintype α] [DecidableEq α] [Field F]
    (M : Matrix α α F) (v : α → F) (hv : v ≠ 0) (hvm : v ᵥ* M = 0) :
    M.rank < Fintype.card α := by
  refine Nat.lt_of_le_of_ne (matrix_rank_le_card_height M) ?_
  intro hfull
  have hTfull : Mᵀ.rank = Fintype.card α := by
    rw [Matrix.rank_transpose, hfull]
  have hker : Module.finrank F (LinearMap.ker Mᵀ.mulVecLin) = 0 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    change Mᵀ.rank + Module.finrank F (LinearMap.ker Mᵀ.mulVecLin) = Module.finrank F (α → F) at hsum
    rw [hTfull, Module.finrank_fintype_fun_eq_card] at hsum
    omega
  have hbot : LinearMap.ker Mᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker
  have hMv : Mᵀ.mulVecLin v = 0 := by
    ext j
    have hj := congrFun hvm j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply] at hj ⊢
    simpa [mul_comm] using hj
  have hv0 : v ∈ LinearMap.ker Mᵀ.mulVecLin := hMv
  rw [hbot, Submodule.mem_bot] at hv0
  exact hv hv0

/-- **Characteristic-2 Impossibility (`𝔽₂` Degree-2 Has No Full-MaxRank Polynomial):**
Every homogeneous degree-2 polynomial `f : MvPolynomial (Fin (2 * 2)) (ZMod 2)` fails
`IsFullMaxRank (ZMod 2) f` (and hence fails `IsFullRank (ZMod 2) f`). -/
theorem zmod2_deg2_homog_no_fullMaxRank (f : MvPolynomial (Fin (2 * 2)) (ZMod 2))
    (hf : f.IsHomogeneous 2) : ¬ IsFullMaxRank (ZMod 2) f := by
  intro hfull
  have : Fact (Nat.Prime 2) := zmod2_fact_prime
  have hwt : ∀ μ : Fin (2 + 2) →₀ Nat, Finsupp.weight 1 μ = μ.degree := fun μ => by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hdeg_zero : ∀ (A : Bipartition 2) (S : Fin (2 + 2) → ZMod 2)
      (P Q : Finset (Fin 2)), 2 < P.card + Q.card →
      substMatrix S (MvPolynomial.rename A f) P Q = 0 := by
    intro A S P Q hgt
    have hhomA : (MvPolynomial.rename A f).IsHomogeneous 2 := hf.rename_isHomogeneous
    suffices h : polyCoeffEntry (MvPolynomial.rename A f) P Q = 0 by
      simp [substMatrix, h]
    ext ν
    rw [coeff_polyCoeffEntry, show (0 : MvPolynomial (Fin (2 + 2)) (ZMod 2)).coeff ν = 0 from rfl]
    split_ifs with hvars
    · by_contra hnz
      have hdeg := (hhomA hnz).symm
      rw [map_add, hwt, hwt] at hdeg
      have hpq : (pqExp P Q).degree = P.card + Q.card := by
        rw [pqExp, map_add]
        have hy : (yExp (mY := 2) (mZ := 2) P).degree = P.card := by
          rw [yExp, map_sum]
          simp [Finsupp.degree_single]
        have hz : (zExp (mY := 2) (mZ := 2) Q).degree = Q.card := by
          rw [zExp, map_sum]
          simp [Finsupp.degree_single]
        rw [hy, hz]
      omega
    · rfl
  have hpair_entry : ∀ (A : Bipartition 2) (S : Fin (2 + 2) → ZMod 2)
      (P Q : Finset (Fin 2)), P.card + Q.card = 2 →
      substMatrix S (MvPolynomial.rename A f) P Q =
        (MvPolynomial.rename A f).coeff (pqExp P Q) := by
    intro A S P Q h2
    have hhomA : (MvPolynomial.rename A f).IsHomogeneous 2 := hf.rename_isHomogeneous
    have hpq : (pqExp P Q).degree = 2 := by
      rw [pqExp, map_add]
      have hy : (yExp (mY := 2) (mZ := 2) P).degree = P.card := by
        rw [yExp, map_sum]
        simp [Finsupp.degree_single]
      have hz : (zExp (mY := 2) (mZ := 2) Q).degree = Q.card := by
        rw [zExp, map_sum]
        simp [Finsupp.degree_single]
      omega
    have hpc : polyCoeffEntry (MvPolynomial.rename A f) P Q =
        MvPolynomial.C ((MvPolynomial.rename A f).coeff (pqExp P Q)) := by
      ext ν
      rw [coeff_polyCoeffEntry, MvPolynomial.coeff_C]
      by_cases hν0 : ν = 0
      · subst hν0
        simp
      · rw [ite_eq_right (Ne.symm hν0)]
        split_ifs with hvars
        · by_contra hnz
          have hdeg := (hhomA hnz).symm
          rw [map_add, hwt, hwt, hpq] at hdeg
          have hν_pos : 0 < ν.degree := by
            obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hν0
            have hmemx : x ∈ ν.support := Finsupp.mem_support_iff.mpr hx
            have hx_pos : 0 < ν x := Nat.pos_of_ne_zero hx
            have hsum_ge := Finset.single_le_sum (f := fun i => ν i) (fun _ _ => Nat.zero_le _) hmemx
            exact hx_pos.trans_le hsum_ge
          omega
        · rfl
    simp [substMatrix, hpc]
  by_cases hzero : ∃ u v : Fin 4, u ≠ v ∧ f.coeff (Finsupp.single u 1 + Finsupp.single v 1) = 0
  · obtain ⟨u, v, huv, hcoeff0⟩ := hzero
    let Z : Finset (Fin 4) := Finset.univ \ {u, v}
    have hZc : Z.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair huv]
    let eZ : Fin 2 ≃ ↥Z := (Z.equivFinOfCardEq hZc).symm
    let g : Fin (2 + 2) → Fin 4 := fun w => match w with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => v
      | ⟨2, _⟩ => (eZ 0).1
      | ⟨3, _⟩ => (eZ 1).1
    have hginj : Function.Injective g := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp only [g] at hxy ⊢
      · exact False.elim (huv hxy)
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 0).2).2 (by simp [hxy]))
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 1).2).2 (by simp [hxy]))
      · exact False.elim (huv hxy.symm)
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 0).2).2 (by simp [hxy]))
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 1).2).2 (by simp [hxy]))
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 0).2).2 (by simp [hxy]))
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 0).2).2 (by simp [hxy]))
      · exact False.elim (by
          have h01 : (0 : Fin 2) = 1 := eZ.injective (Subtype.ext hxy)
          omega)
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 1).2).2 (by simp [hxy]))
      · exact False.elim ((Finset.mem_sdiff.mp (eZ 1).2).2 (by simp [hxy]))
      · exact False.elim (by
          have h10 : (1 : Fin 2) = 0 := eZ.injective (Subtype.ext hxy)
          omega)
    let A : Bipartition 2 :=
      (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)).symm
    have hAu : A u = yVar 0 := by dsimp only [A]; exact (Equiv.symm_apply_eq _).mpr rfl
    have hAv : A v = yVar 1 := by dsimp only [A]; exact (Equiv.symm_apply_eq _).mpr rfl
    have hlt_all : ∀ S : Fin (2 + 2) → ZMod 2, (substMatrix S (MvPolynomial.rename A f)).rank < 4 := by
      intro S
      refine rank_lt_of_left_nullvec _ (Pi.single Finset.univ 1) (by
        intro h0
        have := congrFun h0 (Finset.univ : Finset (Fin 2))
        simp at this) ?_
      ext Q
      simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      by_cases hQ0 : Q = ∅
      · subst hQ0
        rw [hpair_entry A S Finset.univ ∅ (by decide)]
        have hpq_eq : pqExp (mY := 2) (mZ := 2) Finset.univ ∅ =
            (Finsupp.single u 1 + Finsupp.single v 1).mapDomain A := by
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hAu, hAv]
          ext w
          fin_cases w <;> simp [pqExp, yExp, zExp, yVar, zVar]
        rw [hpq_eq, MvPolynomial.coeff_rename_mapDomain A A.injective, hcoeff0]
      · have hQpos : 0 < Q.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hQ0)
        have hUcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
        exact hdeg_zero A S Finset.univ Q (by omega)
    have hmr : maxRank (MvPolynomial.rename A f) < 4 := by
      obtain ⟨S, hS⟩ := exists_subst_rank_eq_maxRank (MvPolynomial.rename A f)
      rw [← hS]
      exact hlt_all S
    have heq4 := hfull A
    omega
  · push Not at hzero
    have hone : ∀ u v : Fin 4, u ≠ v → f.coeff (Finsupp.single u 1 + Finsupp.single v 1) = 1 := by
      intro u v huv
      exact zmod2_eq_one_of_ne_zero _ (hzero u v huv)
    let A : Bipartition 2 := Equiv.refl _
    have hlt_all : ∀ S : Fin (2 + 2) → ZMod 2, (substMatrix S (MvPolynomial.rename A f)).rank < 4 := by
      intro S
      let M := substMatrix S (MvPolynomial.rename A f)
      let v : Finset (Fin 2) → ZMod 2 := fun P =>
        if P = {0} then 1 else if P = {1} then 1
        else if P = ({0, 1} : Finset (Fin 2)) then M {0} ∅ + M {1} ∅ else 0
      have hv_ne : v ≠ 0 := by
        intro h0
        have := congrFun h0 ({0} : Finset (Fin 2))
        simp [v] at this
      refine rank_lt_of_left_nullvec M v hv_ne ?_
      ext Q
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hm_entry : ∀ (P Q : Finset (Fin 2)) (a b : Fin 4),
          a ≠ b → P.card + Q.card = 2 →
          pqExp (mY := 2) (mZ := 2) P Q = Finsupp.single a 1 + Finsupp.single b 1 →
          M P Q = 1 := fun P Q a b hab h2 hpq => by
        dsimp only [M]
        rw [hpair_entry A S P Q h2, hpq]
        simp only [A, Equiv.coe_refl, MvPolynomial.rename_id]
        exact hone a b hab
      have hm_y01 : M {0, 1} ∅ = 1 := hm_entry {0, 1} ∅ 0 1 (by decide) (by decide) (by
        ext w; fin_cases w <;> simp [pqExp, yExp, zExp, yVar, zVar])
      have hm_00 : M {0} {0} = 1 := hm_entry {0} {0} 0 2 (by decide) (by decide) (by
        ext w; fin_cases w <;> simp [pqExp, yExp, zExp, yVar, zVar])
      have hm_10 : M {1} {0} = 1 := hm_entry {1} {0} 1 2 (by decide) (by decide) (by
        ext w; fin_cases w <;> simp [pqExp, yExp, zExp, yVar, zVar])
      have hm_01 : M {0} {1} = 1 := hm_entry {0} {1} 0 3 (by decide) (by decide) (by
        ext w; fin_cases w <;> simp [pqExp, yExp, zExp, yVar, zVar])
      have hm_11 : M {1} {1} = 1 := hm_entry {1} {1} 1 3 (by decide) (by decide) (by
        ext w; fin_cases w <;> simp [pqExp, yExp, zExp, yVar, zVar])
      have hQcases : Q = ∅ ∨ Q = {0} ∨ Q = {1} ∨ Q = {0, 1} := by revert Q; decide
      have hPuniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
      rw [hPuniv]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show (∅ : Finset (Fin 2)) ≠ {0} by decide, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
        show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
        show ({0} : Finset (Fin 2)) ≠ {1} by decide, show ({1} : Finset (Fin 2)) ≠ {0} by decide,
        show ({0} : Finset (Fin 2)) ≠ {0, 1} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
        show ({1} : Finset (Fin 2)) ≠ {0, 1} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide,
        or_self, not_false_eq_true, v, ↓reduceIte, zero_mul, zero_add, one_mul]
      rcases hQcases with rfl | rfl | rfl | rfl
      · rw [hm_y01, mul_one]
        calc M {0} ∅ + (M {1} ∅ + (M {0} ∅ + M {1} ∅))
            = (2 : ZMod 2) * (M {0} ∅ + M {1} ∅) := by ring
          _ = 0 * (M {0} ∅ + M {1} ∅) := by rw [zmod2_two_eq_zero]
          _ = 0 := zero_mul _
      · have hz : M {0, 1} {0} = 0 := hdeg_zero A S {0, 1} {0} (by decide)
        rw [hm_00, hm_10, hz, mul_zero, add_zero]
        exact zmod2_one_add_one
      · have hz : M {0, 1} {1} = 0 := hdeg_zero A S {0, 1} {1} (by decide)
        rw [hm_01, hm_11, hz, mul_zero, add_zero]
        exact zmod2_one_add_one
      · have h0 : M {0} {0, 1} = 0 := hdeg_zero A S {0} {0, 1} (by decide)
        have h1 : M {1} {0, 1} = 0 := hdeg_zero A S {1} {0, 1} (by decide)
        have h2 : M {0, 1} {0, 1} = 0 := hdeg_zero A S {0, 1} {0, 1} (by decide)
        simp [h0, h1, h2]
    have hmr : maxRank (MvPolynomial.rename A f) < 4 := by
      obtain ⟨S, hS⟩ := exists_subst_rank_eq_maxRank (MvPolynomial.rename A f)
      rw [← hS]
      exact hlt_all S
    have heq4 := hfull A
    omega

end FiniteFieldFullRankAndSep

end PNP.KMS13NonHomProductDimAndABPLB
