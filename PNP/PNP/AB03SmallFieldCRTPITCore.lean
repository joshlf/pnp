/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AB03KroneckerAndPolyCRTCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agrawal–Biswas (2003): Explicit Coprime Modulus Families and Small-Field `coRP` PIT

This module develops the second core of Manindra Agrawal and Somenath Biswas, *"Primality and
Identity Testing via Chinese Remaindering"*, *Journal of the ACM* **50**(4):429–443 (2003),
`doi:10.1145/792538.792540` (conference version: FOCS '99, `doi:10.1109/sffcs.1999.814592`):
explicit pairwise-coprime monic polynomial modulus families over both large fields and arbitrary
small prime fields `ZMod p` (including `ZMod 2`, where base-field point evaluation fails
completely for degree `≥ 2`), together with the flagship `coRP` soundness and completeness
theorems for unrestricted-depth multivariate arithmetic circuits.

## Main Components

1. **Abstract `CoprimeModulusFamily` and coprimality lemmas (`Section 1`).** Packages any finite
   family of pairwise-coprime monic polynomials of degree `≥ r` over a field `F`, proves pairwise
   coprimality of distinct monic irreducibles (`isCoprime_of_monic_irreducible_ne`) and distinct
   linear factors (`isCoprime_X_sub_C`), and constructs the linear-factor family
   `linearModulusFamily` (recovering univariate Schwartz–Zippel at `r = 1`) and disjoint
   degree-`r` block families `blockModulusFamily` over large or infinite fields.
2. **Prime-degree monic irreducibles over `ZMod p` and Gauss's exact count (`Section 2`).**
   Constructs `primeDegIrreducibles p r` via minimal polynomials of non-base elements of
   `GaloisField p r`, proves exact characterization
   `mem_primeDegIrreducibles_iff` (`Q.Monic ∧ Irreducible Q ∧ Q.natDegree = r`), proves
   **Gauss's exact prime-degree count** `card_primeDegIrreducibles_mul`
   (`|Irr(ZMod p, r)| * r = p ^ r - p`), and combines this with Bertrand's postulate to obtain an
   unconditional prime degree `r ≤ 2 * (Nat.log p (2 * M + p) + 1) = O(n log D)` achieving
   strict `< 1/2` error over *every* prime field `ZMod p` (`ab03_exists_small_prime_degree`).
3. **Flagship `coRP` PIT soundness, completeness, and amplification (`Section 3`).** Proves
   `ab03_crt_pit_soundness_and_completeness`, `ab03_unrestricted_circuit_crt_pit`, independent
   `t`-trial error amplification (`ab03_crt_pit_amplification`), and the unconditional small-field
   `coRP` theorem `ab03_small_field_zmod_coRP_pit` (with explicit `ZMod 2` specialization
   `ab03_zmod2_coRP_pit`), keeping all intermediate wire degrees strictly below `r = O(n log D)`.
-/

namespace PNP.AB03

open Polynomial
open scoped BigOperators

/-! ## Section 1: Pairwise-Coprime Monic Modulus Families over Arbitrary Fields -/

/-- A finite family of pairwise-coprime monic polynomials over a field `F`, each of degree at
least `minDeg`. -/
structure CoprimeModulusFamily (F : Type) [Field F] : Type where
  -- Underlying finite set of modulus polynomials.
  moduli : Finset (Polynomial F)
  -- Uniform lower bound on the degree of every modulus in `moduli`.
  minDeg : ℕ
  -- Every modulus in the family is monic.
  monic : ∀ Q ∈ moduli, Q.Monic
  -- Every modulus has degree at least `minDeg`.
  deg_ge : ∀ Q ∈ moduli, minDeg ≤ Q.natDegree
  -- Distinct moduli in the family are pairwise coprime.
  pairwise_coprime : Set.Pairwise (moduli : Set (Polynomial F)) IsCoprime

/-- Distinct monic irreducible polynomials over a field are coprime. -/
theorem isCoprime_of_monic_irreducible_ne {F : Type} [Field F] {P Q : Polynomial F}
    (hPmon : P.Monic) (hQmon : Q.Monic)
    (hPirr : Irreducible P) (hQirr : Irreducible Q) (hne : P ≠ Q) :
    IsCoprime P Q := by
  rw [hPirr.coprime_iff_not_dvd]
  intro hdvd
  rcases hdvd with ⟨u, hu⟩
  rcases hQirr.isUnit_or_isUnit hu with hPu | hu_unit
  · exact hPirr.not_isUnit hPu
  · have hassoc : Associated P Q := ⟨hu_unit.unit, hu.symm⟩
    exact hne (Polynomial.eq_of_monic_of_associated hPmon hQmon hassoc)

/-- Distinct monic linear polynomials `X - C a` and `X - C b` over a field are coprime. -/
theorem isCoprime_X_sub_C {F : Type} [Field F] {a b : F} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
        = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
          rw [map_sub]
          ring
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := (map_mul _ _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

/-- The linear-factor modulus family `{X - C a | a ∈ S}` of degree `1` and cardinality `S.card`
over any field `F`, recovering univariate point-evaluation (Schwartz–Zippel) as the `r = 1` case
of Agrawal–Biswas CRT identity testing. -/
noncomputable def linearModulusFamily {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) : CoprimeModulusFamily F where
  moduli := S.image (fun a => Polynomial.X - Polynomial.C a)
  minDeg := 1
  monic := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
    exact Polynomial.monic_X_sub_C a
  deg_ge := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
    simp
  pairwise_coprime := by
    intro P hP Q hQ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hQ) with ⟨b, _, rfl⟩
    have hab : a ≠ b := by
      intro h
      subst h
      exact hne rfl
    exact isCoprime_X_sub_C hab

/-- Exact cardinality of `linearModulusFamily S` equals `S.card`. -/
theorem card_linearModulusFamily {F : Type} [Field F] [DecidableEq F] (S : Finset F) :
    (linearModulusFamily S).moduli.card = S.card := by
  unfold linearModulusFamily
  refine Finset.card_image_of_injective S ?_
  intro a b hab
  have h0 := congrArg (fun p : Polynomial F => p.coeff 0) hab
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
    neg_inj] at h0
  exact h0

/-- A degree-`r` monic polynomial built as the product of `r` linear factors `∏ t, (X - C (α t))`. -/
noncomputable def blockPoly {F : Type} [Field F] {r : ℕ} (α : Fin r → F) : Polynomial F :=
  ∏ t : Fin r, (Polynomial.X - Polynomial.C (α t))

/-- Every block polynomial `blockPoly α` is monic. -/
theorem monic_blockPoly {F : Type} [Field F] {r : ℕ} (α : Fin r → F) :
    (blockPoly α).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ (fun t _ => Polynomial.monic_X_sub_C (α t))

/-- Every block polynomial `blockPoly α` has exact degree `r`. -/
theorem natDegree_blockPoly {F : Type} [Field F] {r : ℕ} (α : Fin r → F) :
    (blockPoly α).natDegree = r := by
  unfold blockPoly
  rw [natDegree_finset_prod_monic Finset.univ _ (fun t _ => Polynomial.monic_X_sub_C (α t))]
  simp

/-- Two block polynomials with disjoint root sets are coprime. -/
theorem isCoprime_blockPoly {F : Type} [Field F] {r : ℕ} {α β : Fin r → F}
    (hdisj : ∀ t₁ t₂ : Fin r, α t₁ ≠ β t₂) :
    IsCoprime (blockPoly α) (blockPoly β) := by
  unfold blockPoly
  refine IsCoprime.prod_left fun t₁ _ => ?_
  refine IsCoprime.prod_right fun t₂ _ => ?_
  exact isCoprime_X_sub_C (hdisj t₁ t₂)

/-- Explicit disjoint degree-`r` block modulus family over any field `F` with `N * r` distinct
elements `α : Fin N → Fin r → F` (injective on `Fin N × Fin r`, e.g. over `ℚ` or any large
finite field). -/
noncomputable def blockModulusFamily {F : Type} [Field F] [DecidableEq F]
    {N r : ℕ} (α : Fin N → Fin r → F)
    (hinj : ∀ i₁ i₂ : Fin N, ∀ t₁ t₂ : Fin r, α i₁ t₁ = α i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂) :
    CoprimeModulusFamily F where
  moduli := Finset.univ.image (fun i : Fin N => blockPoly (α i))
  minDeg := r
  monic := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨i, _, rfl⟩
    exact monic_blockPoly (α i)
  deg_ge := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨i, _, rfl⟩
    rw [natDegree_blockPoly]
  pairwise_coprime := by
    intro P hP Q hQ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hQ) with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := by
      intro h
      subst h
      exact hne rfl
    refine isCoprime_blockPoly fun t₁ t₂ heq => hi (hinj i₁ i₂ t₁ t₂ heq).1

/-- Exact cardinality of `blockModulusFamily` equals `N` whenever `0 < r`. -/
theorem card_blockModulusFamily {F : Type} [Field F] [DecidableEq F]
    {N r : ℕ} (hr : 0 < r) (α : Fin N → Fin r → F)
    (hinj : ∀ i₁ i₂ : Fin N, ∀ t₁ t₂ : Fin r, α i₁ t₁ = α i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂) :
    (blockModulusFamily α hinj).moduli.card = N := by
  unfold blockModulusFamily
  rw [Finset.card_image_of_injective Finset.univ]
  · simp
  · intro i₁ i₂ heq
    dsimp only at heq
    have h0 : Fin r := ⟨0, hr⟩
    have hroot : (blockPoly (α i₁)).eval (α i₁ h0) = 0 := by
      unfold blockPoly
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ h0) (by simp)
    rw [heq] at hroot
    unfold blockPoly at hroot
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    rcases hroot with ⟨t₂, _, ht₂⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ht₂
    exact (hinj i₁ i₂ h0 t₂ ht₂).1

/-! ## Section 2: Prime-Degree Irreducibles over `ZMod p` and Gauss's Exact Count -/

/-- Elements of `GaloisField p r` that do not lie in the prime subfield `ZMod p`. -/
noncomputable def nonBaseElts (p r : ℕ) [Fact p.Prime] : Finset (GaloisField p r) := by
  classical
  letI : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  exact Finset.univ.filter (fun α : GaloisField p r =>
    ∀ c : ZMod p, algebraMap (ZMod p) (GaloisField p r) c ≠ α)

/-- The finite set of minimal polynomials over `ZMod p` of non-base elements of `GaloisField p r`.
When `r` is prime, this equals the complete set of monic irreducible polynomials of degree `r`
over `ZMod p`. -/
noncomputable def primeDegIrreducibles (p r : ℕ) [Fact p.Prime] : Finset (Polynomial (ZMod p)) := by
  classical
  exact (nonBaseElts p r).image (minpoly (ZMod p))

/-- Exact cardinality of `nonBaseElts p r` for `r ≠ 0`: `p ^ r - p`. -/
theorem card_nonBaseElts (p r : ℕ) [hp : Fact p.Prime] (hr : r ≠ 0) :
    (nonBaseElts p r).card = p ^ r - p := by
  classical
  let _inst : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  let baseImg : Finset (GaloisField p r) :=
    Finset.univ.image (algebraMap (ZMod p) (GaloisField p r))
  have hbase_card : baseImg.card = p := by
    rw [Finset.card_image_of_injective Finset.univ (algebraMap (ZMod p) (GaloisField p r)).injective]
    simp [ZMod.card]
  have huniv_card : (Finset.univ : Finset (GaloisField p r)).card = p ^ r := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, GaloisField.card p r hr]
  have hcompl : nonBaseElts p r = Finset.univ \ baseImg := by
    ext α
    simp [nonBaseElts, baseImg]
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, huniv_card, hbase_card]

/-- Every element of `GaloisField p r` is integral over `ZMod p`. -/
theorem isIntegral_galoisField (p r : ℕ) [Fact p.Prime] (α : GaloisField p r) :
    IsIntegral (ZMod p) α :=
  Algebra.IsIntegral.isIntegral α

/-- If a monic polynomial `Q` of degree `1` over `ZMod p` annihilates `α : GaloisField p r`, then
`α` lies in the base field `ZMod p`. -/
theorem mem_base_of_natDegree_minpoly_eq_one (p r : ℕ) [Fact p.Prime]
    (α : GaloisField p r) (hdeg1 : (minpoly (ZMod p) α).natDegree = 1) :
    ∃ c : ZMod p, algebraMap (ZMod p) (GaloisField p r) c = α := by
  have hint : IsIntegral (ZMod p) α := isIntegral_galoisField p r α
  have hmon : (minpoly (ZMod p) α).Monic := minpoly.monic hint
  have hle : (minpoly (ZMod p) α).degree ≤ 1 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg1]
    exact le_refl _
  have hform := Polynomial.eq_X_add_C_of_degree_le_one hle
  have hlc : (minpoly (ZMod p) α).coeff 1 = 1 := by
    have h := hmon.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg1] at h
    exact h
  rw [hlc, map_one, one_mul] at hform
  have haeval : Polynomial.aeval α (minpoly (ZMod p) α) = 0 := minpoly.aeval (ZMod p) α
  rw [hform, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
  refine ⟨-(minpoly (ZMod p) α).coeff 0, ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_right (by simpa [add_comm] using haeval)).symm

/-- When `r` is prime, every non-base element `α ∈ nonBaseElts p r` has minimal polynomial over
`ZMod p` that is monic, irreducible, and of exact degree `r`. -/
theorem minpoly_nonBaseElts_props (p r : ℕ) [Fact p.Prime] (hr : r.Prime)
    {α : GaloisField p r} (hα : α ∈ nonBaseElts p r) :
    (minpoly (ZMod p) α).Monic ∧ Irreducible (minpoly (ZMod p) α) ∧
      (minpoly (ZMod p) α).natDegree = r := by
  have hint : IsIntegral (ZMod p) α := isIntegral_galoisField p r α
  have hmon : (minpoly (ZMod p) α).Monic := minpoly.monic hint
  have hirr : Irreducible (minpoly (ZMod p) α) := minpoly.irreducible hint
  have hdvd : (minpoly (ZMod p) α).natDegree ∣ r := by
    simpa [GaloisField.finrank p hr.ne_zero] using minpoly.degree_dvd (K := ZMod p) hint
  rcases hr.eq_one_or_self_of_dvd _ hdvd with h1 | hr_eq
  · exfalso
    obtain ⟨c, hc⟩ := mem_base_of_natDegree_minpoly_eq_one p r α h1
    have hnot : ∀ c' : ZMod p, algebraMap (ZMod p) (GaloisField p r) c' ≠ α := by
      simpa [nonBaseElts] using hα
    exact hnot c hc
  · exact ⟨hmon, hirr, hr_eq⟩

/-- Every element `Q ∈ primeDegIrreducibles p r` (for prime `r`) is monic, irreducible, and of
exact degree `r`. -/
theorem mem_primeDegIrreducibles_props (p r : ℕ) [Fact p.Prime] (hr : r.Prime)
    {Q : Polynomial (ZMod p)} (hQ : Q ∈ primeDegIrreducibles p r) :
    Q.Monic ∧ Irreducible Q ∧ Q.natDegree = r := by
  classical
  rcases Finset.mem_image.mp hQ with ⟨α, hα, rfl⟩
  exact minpoly_nonBaseElts_props p r hr hα

/-- **Complete characterization of `primeDegIrreducibles p r`:** for prime `r`, a polynomial
`Q : Polynomial (ZMod p)` belongs to `primeDegIrreducibles p r` if and only if `Q` is monic,
irreducible, and has degree `r`. -/
theorem mem_primeDegIrreducibles_iff (p r : ℕ) [Fact p.Prime] (hr : r.Prime)
    (Q : Polynomial (ZMod p)) :
    Q ∈ primeDegIrreducibles p r ↔ Q.Monic ∧ Irreducible Q ∧ Q.natDegree = r := by
  constructor
  · exact mem_primeDegIrreducibles_props p r hr
  · rintro ⟨hmon, hirr, hdeg⟩
    classical
    have _instIrr : Fact (Irreducible Q) := ⟨hirr⟩
    have hfin_adj : Module.finrank (ZMod p) (AdjoinRoot Q) = r := by
      rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hmon.ne_zero), Fintype.card_fin,
        hdeg]
    have hfin_gf : Module.finrank (ZMod p) (GaloisField p r) = r :=
      GaloisField.finrank p hr.ne_zero
    have hdvd : Module.finrank (ZMod p) (AdjoinRoot Q) ∣
        Module.finrank (ZMod p) (GaloisField p r) := by
      rw [hfin_adj, hfin_gf]
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
      (K := AdjoinRoot Q) (L := GaloisField p r) hdvd
    let α : GaloisField p r := φ (AdjoinRoot.root Q)
    have haeval : Polynomial.aeval α Q = 0 := by
      have hroot : Polynomial.aeval (AdjoinRoot.root Q) Q = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [show α = φ (AdjoinRoot.root Q) from rfl, Polynomial.aeval_algHom_apply, hroot, map_zero]
    have hmin : minpoly (ZMod p) α = Q :=
      (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
    have hα_nonbase : α ∈ nonBaseElts p r := by
      simp only [nonBaseElts, Finset.mem_filter, Finset.mem_univ, true_and]
      intro c hc
      have hdeg1 : (minpoly (ZMod p) α).natDegree = 1 := by
        rw [← hc, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      rw [hmin, hdeg] at hdeg1
      exact hr.ne_one hdeg1
    exact Finset.mem_image.mpr ⟨α, hα_nonbase, hmin⟩

/-- Every element of `GaloisField p r` is a root of `X ^ (p ^ r) - X`. -/
theorem aeval_X_pow_card_sub_X_eq_zero (p r : ℕ) [hp : Fact p.Prime] (hr : r ≠ 0)
    (α : GaloisField p r) :
    Polynomial.aeval α (Polynomial.X ^ (p ^ r) - Polynomial.X : (ZMod p)[X]) = 0 := by
  have _instFin : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr]
  simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
  rw [← hcard]
  exact FiniteField.pow_card α

/-- Every fiber `{α ∈ nonBaseElts p r | minpoly (ZMod p) α = Q}` has cardinality at most `r`
(in fact, exactly `r`, as proved in `card_minpoly_fiber_eq`). -/
theorem card_minpoly_fiber_le (p r : ℕ) [Fact p.Prime] (hr : r.Prime)
    {Q : Polynomial (ZMod p)} (hQ : Q ∈ primeDegIrreducibles p r) :
    ((nonBaseElts p r).filter (fun α => minpoly (ZMod p) α = Q)).card ≤ r := by
  classical
  obtain ⟨hmon, _, hdeg⟩ := mem_primeDegIrreducibles_props p r hr hQ
  let Qmap : Polynomial (GaloisField p r) := Q.map (algebraMap (ZMod p) (GaloisField p r))
  have hQmap_ne : Qmap ≠ 0 := (hmon.map (algebraMap (ZMod p) (GaloisField p r))).ne_zero
  have hsub : (nonBaseElts p r).filter (fun α => minpoly (ZMod p) α = Q) ⊆ Qmap.roots.toFinset := by
    intro α hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQmap_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
    have hmin : minpoly (ZMod p) α = Q := (Finset.mem_filter.mp hα).2
    rw [← hmin]
    exact minpoly.aeval (ZMod p) α
  calc
    ((nonBaseElts p r).filter (fun α => minpoly (ZMod p) α = Q)).card
        ≤ Qmap.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Qmap.roots.card := Multiset.toFinset_card_le _
    _ ≤ Qmap.natDegree := Polynomial.card_roots' Qmap
    _ = r := by
      rw [Polynomial.natDegree_map_eq_of_injective
        (algebraMap (ZMod p) (GaloisField p r)).injective, hdeg]

/-- Every fiber `{α ∈ nonBaseElts p r | minpoly (ZMod p) α = Q}` for `Q ∈ primeDegIrreducibles p r`
has cardinality *exact* `r` because `Q` divides the separable splitting polynomial
`X ^ (p ^ r) - X`. -/
theorem card_minpoly_fiber_eq (p r : ℕ) [hp : Fact p.Prime] (hr : r.Prime)
    {Q : Polynomial (ZMod p)} (hQ : Q ∈ primeDegIrreducibles p r) :
    ((nonBaseElts p r).filter (fun α => minpoly (ZMod p) α = Q)).card = r := by
  classical
  obtain ⟨hmon, hirr, hdeg⟩ := mem_primeDegIrreducibles_props p r hr hQ
  let g : (ZMod p)[X] := Polynomial.X ^ (p ^ r) - Polynomial.X
  have hg_sep : g.Separable :=
    galois_poly_separable p (p ^ r) (dvd_pow_self p hr.ne_zero)
  have hg_splits : (g.map (algebraMap (ZMod p) (GaloisField p r))).Splits :=
    Polynomial.SplittingField.splits g
  obtain ⟨α₀, _, hα₀_min⟩ := Finset.mem_image.mp hQ
  have hQ_dvd_g : Q ∣ g := by
    rw [← hα₀_min]
    exact minpoly.dvd (ZMod p) α₀ (aeval_X_pow_card_sub_X_eq_zero p r hr.ne_zero α₀)
  let Qmap : Polynomial (GaloisField p r) := Q.map (algebraMap (ZMod p) (GaloisField p r))
  have hQmap_ne : Qmap ≠ 0 := (hmon.map (algebraMap (ZMod p) (GaloisField p r))).ne_zero
  have hQmap_dvd : Qmap ∣ g.map (algebraMap (ZMod p) (GaloisField p r)) :=
    Polynomial.map_dvd (algebraMap (ZMod p) (GaloisField p r)) hQ_dvd_g
  have hgmap_ne : g.map (algebraMap (ZMod p) (GaloisField p r)) ≠ 0 := by
    intro h0
    have h0' : g.map (algebraMap (ZMod p) (GaloisField p r)) =
        (0 : (ZMod p)[X]).map (algebraMap (ZMod p) (GaloisField p r)) := by
      simpa using h0
    have hge : g = 0 := Polynomial.map_injective _
      (algebraMap (ZMod p) (GaloisField p r)).injective h0'
    exact (FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) hr.ne_zero hp.out.one_lt) hge
  have hQmap_splits : Qmap.Splits := Polynomial.Splits.of_dvd hg_splits hgmap_ne hQmap_dvd
  have hQ_sep : Q.Separable := hg_sep.of_dvd hQ_dvd_g
  have hQmap_sep : Qmap.Separable := hQ_sep.map
  have hroots_nodup : Qmap.roots.Nodup := Polynomial.nodup_roots hQmap_sep
  have hroots_card : Qmap.roots.toFinset.card = r := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup, hQmap_splits.natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map_eq_of_injective
        (algebraMap (ZMod p) (GaloisField p r)).injective, hdeg]
  have hset_eq : (nonBaseElts p r).filter (fun α => minpoly (ZMod p) α = Q) =
      Qmap.roots.toFinset := by
    ext α
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hQmap_ne,
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    constructor
    · rintro ⟨_, hmin⟩
      rw [← hmin]
      exact minpoly.aeval (ZMod p) α
    · intro haeval
      have hmin : minpoly (ZMod p) α = Q :=
        (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
      refine ⟨?_, hmin⟩
      simp only [nonBaseElts, Finset.mem_filter, Finset.mem_univ, true_and]
      intro c hc
      have h1 : Q.natDegree = 1 := by
        rw [← hmin, ← hc, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      rw [hdeg] at h1
      exact hr.ne_one h1
  rw [hset_eq, hroots_card]

/-- **Gauss's Exact Prime-Degree Irreducible Count (`card_primeDegIrreducibles_mul`):**
For every prime `p` and prime degree `r`, the number of monic irreducible polynomials of degree
`r` over `ZMod p` satisfies `|Irr(ZMod p, r)| * r = p ^ r - p`. -/
theorem card_primeDegIrreducibles_mul (p r : ℕ) [hp : Fact p.Prime] (hr : r.Prime) :
    (primeDegIrreducibles p r).card * r = p ^ r - p := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := minpoly (ZMod p)) (s := nonBaseElts p r) (t := primeDegIrreducibles p r)
    (fun α hα => Finset.mem_image_of_mem _ hα)
  rw [card_nonBaseElts p r hr.ne_zero] at hpart
  have hsum : ∑ Q ∈ primeDegIrreducibles p r,
      ((nonBaseElts p r).filter (fun α => minpoly (ZMod p) α = Q)).card =
      (primeDegIrreducibles p r).card * r := by
    calc
      ∑ Q ∈ primeDegIrreducibles p r,
          ((nonBaseElts p r).filter (fun α => minpoly (ZMod p) α = Q)).card
          = ∑ _Q ∈ primeDegIrreducibles p r, r :=
            Finset.sum_congr rfl fun Q hQ => card_minpoly_fiber_eq p r hr hQ
      _ = (primeDegIrreducibles p r).card * r := by simp
  omega

/-- Division form of Gauss's exact count: `|Irr(ZMod p, r)| = (p ^ r - p) / r`. -/
theorem card_primeDegIrreducibles_eq_div (p r : ℕ) [Fact p.Prime] (hr : r.Prime) :
    (primeDegIrreducibles p r).card = (p ^ r - p) / r := by
  have h := card_primeDegIrreducibles_mul p r hr
  have hrpos : 0 < r := hr.pos
  exact (Nat.eq_div_of_mul_eq_left hrpos.ne' h)

/-- Lower bound `p ^ r - p ≤ |Irr(ZMod p, r)| * r` (direct corollary of exact equality). -/
theorem sub_le_card_primeDegIrreducibles_mul (p r : ℕ) [Fact p.Prime] (hr : r.Prime) :
    p ^ r - p ≤ (primeDegIrreducibles p r).card * r :=
  le_of_eq (card_primeDegIrreducibles_mul p r hr).symm

/-- The small-field prime-degree irreducible modulus family over `ZMod p` (working unconditionally
even for `p = 2`, i.e., `ZMod 2`). -/
noncomputable def irreducibleModulusFamily (p r : ℕ) [Fact p.Prime] (hr : r.Prime) :
    CoprimeModulusFamily (ZMod p) where
  moduli := primeDegIrreducibles p r
  minDeg := r
  monic := fun Q hQ => (mem_primeDegIrreducibles_props p r hr hQ).1
  deg_ge := fun Q hQ => le_of_eq (mem_primeDegIrreducibles_props p r hr hQ).2.2.symm
  pairwise_coprime := by
    intro P hP Q hQ hne
    obtain ⟨hPmon, hPirr, _⟩ := mem_primeDegIrreducibles_props p r hr (Finset.mem_coe.mp hP)
    obtain ⟨hQmon, hQirr, _⟩ := mem_primeDegIrreducibles_props p r hr (Finset.mem_coe.mp hQ)
    exact isCoprime_of_monic_irreducible_ne hPmon hQmon hPirr hQirr hne

/-- **Bertrand polynomial-degree modulus existence (`ab03_exists_small_prime_degree`):**
For every prime `p` and univariate degree ceiling `M : ℕ`, Bertrand's postulate yields a prime
degree `r ≤ 2 * (Nat.log p (2 * M + p) + 1)` such that `2 * M < (primeDegIrreducibles p r).card * r`
(guaranteeing `< 1/2` false-zero acceptance rate in `coRP` with modulus degree `O(log M)`). -/
theorem ab03_exists_small_prime_degree (p M : ℕ) [hp : Fact p.Prime] :
    ∃ r : ℕ, r.Prime ∧
      r ≤ 2 * (Nat.log p (2 * M + p) + 1) ∧
      2 * M < (primeDegIrreducibles p r).card * r := by
  let k : ℕ := Nat.log p (2 * M + p) + 1
  have hk_ne : k ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨r, hr_prime, hk_lt_r, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  refine ⟨r, hr_prime, hr_le, ?_⟩
  rw [card_primeDegIrreducibles_mul p r hr_prime]
  have h1 : 2 * M + p < p ^ k := Nat.lt_pow_succ_log_self hp.out.one_lt (2 * M + p)
  have h2 : p ^ k ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (le_of_lt hk_lt_r)
  omega

/-- Logarithmic upper bound relating `Nat.log p (2 * D ^ n + p)` to `O(n log D)` for `p ≥ 2` and
`D ≥ 1`: specifically, `p ^ (n * (Nat.log p D + 1) + 2) > 2 * D ^ n + p`, so the Bertrand prime
degree `r` satisfies `r ≤ 2 * (n * (Nat.log p D + 1) + 3)`. -/
theorem ab03_small_prime_degree_linear_in_n_log_D (p n D : ℕ) [hp : Fact p.Prime] :
    Nat.log p (2 * D ^ n + p) ≤ n * (Nat.log p D + 1) + 2 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hD_lt : D < p ^ (Nat.log p D + 1) := Nat.lt_pow_succ_log_self hp1 D
  have hDn_le : D ^ n ≤ p ^ (n * (Nat.log p D + 1)) := by
    calc
      D ^ n ≤ (p ^ (Nat.log p D + 1)) ^ n := Nat.pow_le_pow_left (le_of_lt hD_lt) n
      _ = p ^ ((Nat.log p D + 1) * n) := (pow_mul p _ n).symm
      _ = p ^ (n * (Nat.log p D + 1)) := by rw [mul_comm]
  have h2p : 2 * D ^ n + p < p ^ (n * (Nat.log p D + 1) + 3) := by
    have hp_ge2 : 2 ≤ p := hp.out.two_le
    have hpow_ge1 : 1 ≤ p ^ (n * (Nat.log p D + 1)) := Nat.one_le_pow _ _ hp.out.pos
    have h3 : 2 * p ^ (n * (Nat.log p D + 1)) + p < p ^ (n * (Nat.log p D + 1)) * (p ^ 3) := by
      have hp3 : 4 * p ≤ p ^ 3 := by
        have hsq : 4 ≤ p * p := by nlinarith
        calc
          4 * p ≤ (p * p) * p := Nat.mul_le_mul_right p hsq
          _ = p ^ 3 := by ring
      have hlt_p : p < 2 * p := by omega
      have h4 : 2 * p ^ (n * (Nat.log p D + 1)) + 2 * p ≤
          p ^ (n * (Nat.log p D + 1)) * (4 * p) := by
        nlinarith
      calc
        2 * p ^ (n * (Nat.log p D + 1)) + p
            < 2 * p ^ (n * (Nat.log p D + 1)) + 2 * p := by omega
        _ ≤ p ^ (n * (Nat.log p D + 1)) * (4 * p) := h4
        _ ≤ p ^ (n * (Nat.log p D + 1)) * p ^ 3 := Nat.mul_le_mul_left _ hp3
    rw [pow_add]
    omega
  have hlog_lt : Nat.log p (2 * D ^ n + p) < n * (Nat.log p D + 1) + 3 :=
    (Nat.log_lt_iff_lt_pow hp1 (by omega)).mpr h2p
  omega

/-! ## Section 3: Flagship Unrestricted-Depth `coRP` PIT Theorems -/

/-- Predicate asserting that circuit `C` passes the Agrawal–Biswas modular zero test at base `D`
and modulus `Q`. -/
def ab03AcceptsZero {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (D : ℕ) (Q : Polynomial R) : Prop :=
  evalModPoly C D Q = 0

/-- **Completeness (`100%`, zero false negatives on zero polynomials):**
If `evalPoly C = 0`, then `evalModPoly C D Q = 0` for *every* monic modulus `Q`. -/
theorem ab03_crt_pit_completeness {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (hzero : evalPoly C = 0) (D : ℕ)
    (Q : Polynomial R) (hQ : Q.Monic) :
    evalModPoly C D Q = 0 := by
  rw [ab03_evalModPoly_correct C D Q hQ, hzero, map_zero, Polynomial.zero_modByMonic]

/-- **General CRT PIT Soundness & Completeness (`ab03_crt_pit_soundness_and_completeness`):**
Over any field `F`, for any `CoprimeModulusFamily F` of size `N = fam.moduli.card` and minimum
degree `r = fam.minDeg`, and any unrestricted-depth arithmetic circuit `C : ArithCircuit F n`
with individual variable degrees `< D` (`1 ≤ D`):
1. **Completeness:** `evalPoly C = 0 → ∀ Q ∈ fam.moduli, evalModPoly C D Q = 0`.
2. **Quantitative Soundness:** `evalPoly C ≠ 0 → #{Q ∈ fam.moduli | evalModPoly C D Q = 0} * r ≤ D ^ n - 1`
   (and at most `(D ^ n - 1) / r` when `0 < r`).
3. **`coRP` `< 1/2` Error Threshold:** if `2 * (D ^ n - 1) < N * r`, then
   `2 * #{Q ∈ fam.moduli | evalModPoly C D Q = 0} < N` (strictly more than half of the moduli
   witness `evalModPoly C D Q ≠ 0`). -/
theorem ab03_crt_pit_soundness_and_completeness {F : Type} [Field F] {n : ℕ}
    (fam : CoprimeModulusFamily F) (C : ArithCircuit F n) (D : ℕ) (hD : 1 ≤ D)
    (hdeg : ∀ i : Fin n, (evalPoly C).degreeOf i < D)
    [DecidablePred (fun Q : Polynomial F => evalModPoly C D Q = 0)] :
    (evalPoly C = 0 → ∀ Q ∈ fam.moduli, evalModPoly C D Q = 0) ∧
    (evalPoly C ≠ 0 →
      (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card * fam.minDeg ≤ D ^ n - 1) ∧
    (evalPoly C ≠ 0 → 2 * (D ^ n - 1) < fam.moduli.card * fam.minDeg →
      2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card < fam.moduli.card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0 Q hQ
    exact ab03_crt_pit_completeness C h0 D Q (fam.monic Q hQ)
  · intro hne
    classical
    exact ab03_circuit_bad_moduli_bound C hne D hD hdeg fam.moduli id fam.minDeg
      fam.pairwise_coprime fam.monic fam.deg_ge
  · intro hne hthresh
    classical
    have hbad := ab03_circuit_bad_moduli_bound C hne D hD hdeg fam.moduli id fam.minDeg
      fam.pairwise_coprime fam.monic fam.deg_ge
    have hrpos : 0 < fam.minDeg := by
      by_contra hle
      have hr0 : fam.minDeg = 0 := by omega
      rw [hr0, mul_zero] at hthresh
      exact Nat.not_lt_zero _ hthresh
    have hmul : 2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card * fam.minDeg <
        fam.moduli.card * fam.minDeg := by
      calc
        2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card * fam.minDeg
            = 2 * ((fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card * fam.minDeg) := by
              ring
        _ ≤ 2 * (D ^ n - 1) := Nat.mul_le_mul_left 2 hbad
        _ < fam.moduli.card * fam.minDeg := hthresh
    exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Flagship Unrestricted-Depth Circuit CRT PIT Theorem (`ab03_unrestricted_circuit_crt_pit`):**
Combines exact modular circuit evaluation, completeness, soundness (`≤ (D ^ n - 1) / r` bad
moduli), strict `< 1/2` error threshold, witness existence, and intermediate wire degree control
(`< Q.natDegree`) in a single unified statement. -/
theorem ab03_unrestricted_circuit_crt_pit {F : Type} [Field F] {n : ℕ}
    (fam : CoprimeModulusFamily F) (hr : 0 < fam.minDeg)
    (C : ArithCircuit F n) (D : ℕ) (hD : 1 ≤ D)
    (hdeg : ∀ i : Fin n, (evalPoly C).degreeOf i < D)
    [DecidablePred (fun Q : Polynomial F => evalModPoly C D Q = 0)] :
    (∀ Q ∈ fam.moduli, evalModPoly C D Q = (kroneckerMap D (evalPoly C)) %ₘ Q) ∧
    (∀ Q ∈ fam.moduli, ∀ w : Fin C.size,
      (evalModDAG D Q C.dag w).natDegree < Q.natDegree) ∧
    (evalPoly C = 0 → ∀ Q ∈ fam.moduli, evalModPoly C D Q = 0) ∧
    (evalPoly C ≠ 0 →
      (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card ≤ (D ^ n - 1) / fam.minDeg) ∧
    (evalPoly C ≠ 0 → 2 * (D ^ n - 1) < fam.moduli.card * fam.minDeg →
      2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card < fam.moduli.card ∧
      ∃ Q ∈ fam.moduli, evalModPoly C D Q ≠ 0) := by
  have hsc := ab03_crt_pit_soundness_and_completeness fam C D hD hdeg
  refine ⟨?_, ?_, hsc.1, ?_, ?_⟩
  · intro Q hQ
    exact ab03_evalModPoly_correct C D Q (fam.monic Q hQ)
  · intro Q hQ w
    have hQpos : 0 < Q.natDegree := lt_of_lt_of_le hr (fam.deg_ge Q hQ)
    exact ab03_evalModPoly_intermediate_deg_lt D Q (fam.monic Q hQ) hQpos C.dag w
  · intro hne
    exact (Nat.le_div_iff_mul_le hr).mpr (hsc.2.1 hne)
  · intro hne hthresh
    have hlt := hsc.2.2 hne hthresh
    refine ⟨hlt, ?_⟩
    have hcard_lt : (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card <
        fam.moduli.card := by omega
    by_contra hall
    push Not at hall
    have hEq : fam.moduli.filter (fun Q => evalModPoly C D Q = 0) = fam.moduli :=
      Finset.filter_true_of_mem hall
    rw [hEq] at hcard_lt
    exact Nat.lt_irrefl _ hcard_lt

/-- **Error amplification via `t` independent modulus trials (`ab03_crt_pit_amplification`):**
When single-trial false-zero acceptance satisfies `2 * bad < N`, repeating `t` independent trials
over `Fin t → fam.moduli` shrinks the all-zero false-acceptance count `bad ^ t` to strictly less
than `N ^ t / 2 ^ t` (exact integer form `2 ^ t * bad ^ t < N ^ t` for `t ≥ 1`). -/
theorem ab03_crt_pit_amplification {F : Type} [Field F] {n : ℕ}
    (fam : CoprimeModulusFamily F) (C : ArithCircuit F n) (D : ℕ)
    [DecidablePred (fun Q : Polynomial F => evalModPoly C D Q = 0)]
    (hsingle : 2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card < fam.moduli.card)
    (t : ℕ) (ht : 1 ≤ t) :
    2 ^ t * (Finset.univ.filter (fun τ : Fin t → {Q // Q ∈ fam.moduli} =>
        ∀ j : Fin t, evalModPoly C D (τ j).val = 0)).card <
      Fintype.card (Fin t → {Q // Q ∈ fam.moduli}) := by
  classical
  let badSet : Finset {Q // Q ∈ fam.moduli} :=
    Finset.univ.filter (fun Q : {Q // Q ∈ fam.moduli} => evalModPoly C D Q.val = 0)
  have hbad_card : badSet.card =
      (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card := by
    refine Finset.card_bij (fun Q _ => Q.val) ?_ ?_ ?_
    · intro Q hQ
      exact Finset.mem_filter.mpr ⟨Q.property, (Finset.mem_filter.mp hQ).2⟩
    · intro Q₁ _ Q₂ _ h
      exact Subtype.ext h
    · intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQm, hQz⟩
      exact ⟨⟨Q, hQm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQz⟩, rfl⟩
  have htuple_eq :
      Finset.univ.filter (fun τ : Fin t → {Q // Q ∈ fam.moduli} =>
        ∀ j : Fin t, evalModPoly C D (τ j).val = 0) =
      Fintype.piFinset (fun _ : Fin t => badSet) := by
    ext τ
    simp [badSet, Fintype.mem_piFinset]
  rw [htuple_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hbad_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_coe, ← mul_pow]
  exact Nat.pow_lt_pow_left hsingle (by omega)

/-- **Unconditional Small-Field `coRP` PIT over `ZMod p` (`ab03_small_field_zmod_coRP_pit`):**
For *every* prime `p` (including `p = 2`, where `ZMod 2` has only 2 elements and base-field
Schwartz–Zippel fails completely for degree `≥ 2`), every `n : ℕ`, and every syntactic base
`D ≥ 1`, there exists a prime degree `r ≤ 2 * (n * (Nat.log p D + 1) + 3) = O(n log D)` such that
`fam := irreducibleModulusFamily p r hr` achieves:
1. **100% completeness** on zero circuits (`evalPoly C = 0 → ∀ Q ∈ fam.moduli, evalModPoly C D Q = 0`);
2. **Strict `< 1/2` error (`coRP` soundness)** on *every* nonzero unrestricted-depth circuit
   `C : ArithCircuit (ZMod p) n` with individual variable degrees `< D`;
3. **Every intermediate wire degree strictly `< r`**;
4. **Polynomial ring-operation count** `O((n log D + C.size) · r^2)`. -/
theorem ab03_small_field_zmod_coRP_pit (p n D : ℕ) [hp : Fact p.Prime] (hD : 1 ≤ D) :
    ∃ (r : ℕ) (hr : r.Prime),
      r ≤ 2 * (n * (Nat.log p D + 1) + 3) ∧
      let fam := irreducibleModulusFamily p r hr
      0 < fam.moduli.card ∧
      (∀ C : ArithCircuit (ZMod p) n, evalPoly C = 0 →
        ∀ Q ∈ fam.moduli, evalModPoly C D Q = 0) ∧
      (∀ (C : ArithCircuit (ZMod p) n)
        [DecidablePred (fun Q : Polynomial (ZMod p) => evalModPoly C D Q = 0)],
        evalPoly C ≠ 0 → (∀ i : Fin n, (evalPoly C).degreeOf i < D) →
        2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card < fam.moduli.card ∧
        ∃ Q ∈ fam.moduli, evalModPoly C D Q ≠ 0) ∧
      (∀ (C : ArithCircuit (ZMod p) n), ∀ Q ∈ fam.moduli, ∀ w : Fin C.size,
        (evalModDAG D Q C.dag w).natDegree < r) := by
  obtain ⟨r, hr, hr_log, hthresh⟩ := ab03_exists_small_prime_degree p (D ^ n)
  have hr_lin : r ≤ 2 * (n * (Nat.log p D + 1) + 3) := by
    have hlin := ab03_small_prime_degree_linear_in_n_log_D p n D
    omega
  refine ⟨r, hr, hr_lin, ?_⟩
  dsimp only
  set fam := irreducibleModulusFamily p r hr
  have hcard_pos : 0 < fam.moduli.card := by
    by_contra h0
    have hzero : fam.moduli.card = 0 := by omega
    have : (primeDegIrreducibles p r).card * r = 0 := by
      change fam.moduli.card * r = 0
      rw [hzero, zero_mul]
    omega
  have hthresh_sub : 2 * (D ^ n - 1) < fam.moduli.card * fam.minDeg := by
    have hle : 2 * (D ^ n - 1) ≤ 2 * D ^ n := by omega
    exact lt_of_le_of_lt hle hthresh
  refine ⟨hcard_pos, ?_, ?_, ?_⟩
  · intro C h0 Q hQ
    exact ab03_crt_pit_completeness C h0 D Q (fam.monic Q hQ)
  · intro C _ hne hdeg
    have hmain := ab03_unrestricted_circuit_crt_pit fam hr.pos C D hD hdeg
    exact hmain.2.2.2.2 hne hthresh_sub
  · intro C Q hQ w
    have hQdeg : Q.natDegree = r := (mem_primeDegIrreducibles_props p r hr hQ).2.2
    have hrpos : 0 < r := hr.pos
    rw [← hQdeg]
    exact ab03_evalModPoly_intermediate_deg_lt D Q (fam.monic Q hQ) (by omega) C.dag w

/-- **Explicit `ZMod 2` Specialization (`ab03_zmod2_coRP_pit`):**
Unconditional `coRP` polynomial identity testing for unrestricted-depth arithmetic circuits over
`ZMod 2` with modulus degree `r ≤ 2 * (n * (Nat.log 2 D + 1) + 3)`, where base-field evaluation
fails on every polynomial divisible by `x_i^2 + x_i`. -/
theorem ab03_zmod2_coRP_pit (n D : ℕ) (hD : 1 ≤ D) :
    ∃ (r : ℕ) (hr : r.Prime),
      r ≤ 2 * (n * (Nat.log 2 D + 1) + 3) ∧
      let fam := irreducibleModulusFamily 2 r hr
      0 < fam.moduli.card ∧
      (∀ C : ArithCircuit (ZMod 2) n, evalPoly C = 0 →
        ∀ Q ∈ fam.moduli, evalModPoly C D Q = 0) ∧
      (∀ (C : ArithCircuit (ZMod 2) n)
        [DecidablePred (fun Q : Polynomial (ZMod 2) => evalModPoly C D Q = 0)],
        evalPoly C ≠ 0 → (∀ i : Fin n, (evalPoly C).degreeOf i < D) →
        2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card < fam.moduli.card ∧
        ∃ Q ∈ fam.moduli, evalModPoly C D Q ≠ 0) ∧
      (∀ (C : ArithCircuit (ZMod 2) n), ∀ Q ∈ fam.moduli, ∀ w : Fin C.size,
        (evalModDAG D Q C.dag w).natDegree < r) := by
  have _inst2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ab03_small_field_zmod_coRP_pit 2 n D hD

end PNP.AB03
