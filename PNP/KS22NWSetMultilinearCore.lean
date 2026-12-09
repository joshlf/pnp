/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LSTSetMultilinearImbalancedCore
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kush–Saraf '22 Nisan–Wigderson Polynomials Over `GF(2^m)` and Syntactic Set-Multilinear Formulas

This module establishes the finite-field, Nisan–Wigderson polynomial, and syntactic-formula
foundations for Deepanshu Kush and Shubhangi Saraf (*Improved Low-Depth Set-Multilinear Circuit
Lower Bounds*, *CCC '22*, LIPIcs Vol. 234, pp. 38:1–38:17, `doi:10.4230/LIPIcs.CCC.2022.38`,
preprint `arXiv:2205.00611`, `doi:10.48550/arXiv.2205.00611`):

1. **Binary Extension Fields `GF(2^m)` (`Section 1`):**
   - Extracts an explicit monic irreducible degree-`m` polynomial `gf2IrredPoly m hm` over
     `ZMod 2` for every `m ≥ 1` via minimal polynomials of primitive elements of `GaloisField 2 m`,
     and defines `GF2Pow m hm := AdjoinRoot (gf2IrredPoly m hm)` as a quotient polynomial field
     with explicit bijections `gf2VecEquiv : (Fin m → ZMod 2) ≃ GF2Pow m hm` and
     `gf2NatEquiv : Fin (2 ^ m) ≃ GF2Pow m hm`.
2. **Nisan–Wigderson Polynomial `nwPoly` and `Claim 8` Over All Fields (`Section 2`):**
   - Defines sign-assignment words `wordOfSign k σ`, baseline uniform words `constWord d k`,
     coordinatewise word renaming `rewordPoly`, and invariance of `evalImbalancedRelRank` on `S`
     under sign-agreement on `S`.
   - Constructs `nwPoly` (and its `GF(2^(2*k))` instantiation `nwPolyGF2`) over any commutative
     semiring `F` for even degree `d = 2 * n'` (`n' ≥ 1`, `2 * n' ≤ 4 ^ k`), repairing the
     missing even-degree hypothesis.
   - Proves **Claim 8 (`nwPoly_evalImbalancedRelRank_eq_one`)** over **every field `[Field F]`**:
     for every balanced sign word (`posIndices.card = n'`), Lagrange interpolation exhibits a
     bijective matching `PosMono ≃ NegMono` turning `imbalPDMatrix` into a permutation matrix of
     full rank, hence `evalImbalancedRelRank F w Finset.univ (nwPoly ...) = 1`.
3. **Syntactic Set-Multilinear Formulas and DAG/Formula Size Bridge (`Section 3`):**
   - Defines explicit syntactic n-ary tree formulas `SetMultilinFormula R w` (`prodDepth` and
     subtree `size` sum strictly: `∑ s_i ≤ s`) and binary tree formulas `BinSetMultilinFormula R w`.
   - Proves set-multilinearity soundness, sign-word renaming, compilation to
     `SetMultilinAlgCircuit R w` (`toAlgCircuit`), bounded-depth and tree-like DAG unfolding
     (`SetMultilinAlgCircuit.unfoldFormula`), and leaf-preserving binarization (`binarize`).
-/

namespace PNP.KS22NWSetMultilinearCore

open scoped BigOperators
open PNP.LSTSetMultilinearImbalancedCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Explicit Binary Extension Fields `GF(2^m)` via `ZMod 2` Quotients -/

/-- Auxiliary monic polynomial `X^m + ∑ i, coeff i * X^i` over `ZMod 2`. -/
noncomputable def gf2MonicPoly {m : Nat} (c : Fin m → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.1

/-- `coeff` of `gf2MonicPoly c` at `j`. -/
theorem coeff_gf2MonicPoly {m : Nat} (c : Fin m → ZMod 2) (j : Nat) :
    (gf2MonicPoly c).coeff j =
      if h : j < m then c ⟨j, h⟩ else if j = m then 1 else 0 := by
  classical
  unfold gf2MonicPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < m
  · have hne : j ≠ m := Nat.ne_of_lt hj
    rw [dite_eq_left hj, ite_eq_right hne, zero_add]
    rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin m)]
    · simp
    · intro i _ hi
      have hne' : j ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin m)) hnot
  · rw [dite_eq_right hj]
    have hsum : (∑ i : Fin m, if j = i.1 then c i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne' : j ≠ i.1 := by omega
      simp [hne']
    rw [hsum, add_zero]

/-- `gf2MonicPoly c` has `natDegree = m` and is monic. -/
theorem gf2MonicPoly_monic {m : Nat} (c : Fin m → ZMod 2) :
    (gf2MonicPoly c).Monic ∧ (gf2MonicPoly c).natDegree = m := by
  have hdeg : (gf2MonicPoly c).natDegree = m := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [coeff_gf2MonicPoly]
      have h1 : ¬ (j < m) := by omega
      have h2 : j ≠ m := by omega
      simp [h1, h2]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_gf2MonicPoly]
      simp
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_gf2MonicPoly]
  simp

private theorem eq_gf2MonicPoly_of_natDegree {m : Nat} (P : Polynomial (ZMod 2))
    (hmon : P.Monic) (hdeg : P.natDegree = m) :
    P = gf2MonicPoly (fun i : Fin m => P.coeff i.1) := by
  ext j
  rw [coeff_gf2MonicPoly]
  by_cases hj : j < m
  · rw [dite_eq_left hj]
  · rw [dite_eq_right hj]
    by_cases heq : j = m
    · subst heq
      rw [ite_eq_left rfl, ← hdeg]
      exact hmon
    · rw [ite_eq_right heq]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Existence of a monic irreducible degree-`m` polynomial over `ZMod 2` for every `m ≥ 1`. -/
theorem exists_gf2IrredCoeffs (m : Nat) (hm : 1 ≤ m) :
    ∃ c : Fin m → ZMod 2, Irreducible (gf2MonicPoly c) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  let K := GaloisField 2 m
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : K := (u : K)
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  have hirr : Irreducible (minpoly (ZMod 2) α) := minpoly.irreducible hint
  have hfinrank : Module.finrank (ZMod 2) K = m :=
    GaloisField.finrank 2 hm0
  have hdeg : (minpoly (ZMod 2) α).natDegree = m := by
    have htop : IntermediateField.adjoin (ZMod 2) ({α} : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      by_cases hx0 : x = 0
      · subst hx0; exact IntermediateField.zero_mem _
      · let ux : Kˣ := Units.mk0 x hx0
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu ux)
        have hval : x = α ^ k := by
          have hk' := congrArg (fun z : Kˣ => (z : K)) hk
          simpa [ux, α, Units.val_zpow_eq_zpow_val] using hk'.symm
        rw [hval]
        exact zpow_mem (IntermediateField.subset_adjoin (ZMod 2) ({α} : Set K) rfl) k
    have hfr := IntermediateField.adjoin.finrank hint
    rw [htop, IntermediateField.finrank_top', hfinrank] at hfr
    omega
  refine ⟨fun i : Fin m => (minpoly (ZMod 2) α).coeff i.1, ?_⟩
  have hmon : (minpoly (ZMod 2) α).Monic := minpoly.monic hint
  have heq : gf2MonicPoly (fun i : Fin m => (minpoly (ZMod 2) α).coeff i.1) =
      minpoly (ZMod 2) α :=
    (eq_gf2MonicPoly_of_natDegree (minpoly (ZMod 2) α) hmon hdeg).symm
  rw [heq]
  exact hirr

/-- Canonical monic irreducible degree-`m` polynomial over `ZMod 2` for `m ≥ 1`. -/
noncomputable def gf2IrredPoly (m : Nat) (hm : 1 ≤ m) : Polynomial (ZMod 2) :=
  gf2MonicPoly (Classical.choose (exists_gf2IrredCoeffs m hm))

/-- `gf2IrredPoly m hm` is monic of `natDegree = m`. -/
theorem gf2IrredPoly_monic (m : Nat) (hm : 1 ≤ m) :
    (gf2IrredPoly m hm).Monic ∧ (gf2IrredPoly m hm).natDegree = m :=
  gf2MonicPoly_monic _

/-- `gf2IrredPoly m hm` is irreducible over `ZMod 2`. -/
theorem gf2IrredPoly_irreducible (m : Nat) (hm : 1 ≤ m) :
    Irreducible (gf2IrredPoly m hm) :=
  Classical.choose_spec (exists_gf2IrredCoeffs m hm)

/-- Explicit binary extension field `GF(2^m)` realized as the polynomial quotient
`(ZMod 2)[T] / ⟨gf2IrredPoly m hm⟩`. -/
abbrev GF2Pow (m : Nat) (hm : 1 ≤ m) : Type :=
  AdjoinRoot (gf2IrredPoly m hm)

noncomputable instance instFieldGF2Pow (m : Nat) (hm : 1 ≤ m) : Field (GF2Pow m hm) :=
  haveI : Fact (Irreducible (gf2IrredPoly m hm)) := ⟨gf2IrredPoly_irreducible m hm⟩
  inferInstance

/-- Embed a length-`m` bitvector `(Fin m → ZMod 2)` into `(ZMod 2)[T]`. -/
noncomputable def gf2VecToPoly {m : Nat} (v : Fin m → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin m, Polynomial.C (v i) * Polynomial.X ^ i.1

/-- Coefficient of `gf2VecToPoly v` at `j`. -/
theorem coeff_gf2VecToPoly {m : Nat} (v : Fin m → ZMod 2) (j : Nat) :
    (gf2VecToPoly v).coeff j = if h : j < m then v ⟨j, h⟩ else 0 := by
  classical
  unfold gf2VecToPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < m
  · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j, hj⟩ : Fin m)]
    · simp
    · intro i _ hi
      have hne : j ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin m)) hnot
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : j ≠ i.1 := by omega
    simp [hne]

/-- `gf2VecToPoly` is injective and recovers `v` from `p` when `p.natDegree < m`. -/
theorem eq_gf2VecToPoly_of_natDegree_lt {m : Nat} (p : Polynomial (ZMod 2))
    (hp : p = 0 ∨ p.natDegree < m) :
    gf2VecToPoly (fun i : Fin m => p.coeff i.1) = p := by
  ext j
  rw [coeff_gf2VecToPoly]
  by_cases hj : j < m
  · rw [dite_eq_left hj]
  · rw [dite_eq_right hj]
    rcases hp with rfl | hlt
    · simp
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- `gf2VecToPoly` sends `0` to `0` and is injective. -/
theorem gf2VecToPoly_injective {m : Nat} : Function.Injective (gf2VecToPoly (m := m)) := by
  intro u v huv
  ext i
  have h := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i.1) huv
  simpa [coeff_gf2VecToPoly] using h

/-- Quotient projection mapping `(Fin m → ZMod 2)` bijectively onto `GF2Pow m hm`. -/
noncomputable def gf2VecToField {m : Nat} (hm : 1 ≤ m) (v : Fin m → ZMod 2) :
    GF2Pow m hm :=
  AdjoinRoot.mk (gf2IrredPoly m hm) (gf2VecToPoly v)

/-- `gf2VecToField` is bijective, yielding `GF2Pow m hm ≃ (Fin m → ZMod 2)`. -/
theorem gf2VecToField_bijective (m : Nat) (hm : 1 ≤ m) :
    Function.Bijective (gf2VecToField (m := m) hm) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    have hsub : AdjoinRoot.mk (gf2IrredPoly m hm) (gf2VecToPoly (u - v)) = 0 := by
      have hdiff : gf2VecToPoly (u - v) = gf2VecToPoly u - gf2VecToPoly v := by
        ext j
        rw [Polynomial.coeff_sub, coeff_gf2VecToPoly, coeff_gf2VecToPoly, coeff_gf2VecToPoly]
        split_ifs <;> simp
      rw [hdiff, map_sub, sub_eq_zero]
      exact huv
    have hdvd : gf2IrredPoly m hm ∣ gf2VecToPoly (u - v) :=
      AdjoinRoot.mk_eq_zero.mp hsub
    by_contra hne
    have hnz : gf2VecToPoly (u - v) ≠ 0 := by
      intro h0
      have huv0 : u - v = 0 := by
        apply gf2VecToPoly_injective
        rw [h0]
        ext j
        simp [coeff_gf2VecToPoly]
      exact hne (sub_eq_zero.mp huv0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
    have hlt : (gf2VecToPoly (u - v)).natDegree < m := by
      refine (Polynomial.natDegree_lt_iff_degree_lt hnz).mpr ?_
      refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
      rw [coeff_gf2VecToPoly]
      have hnot : ¬ (j < m) := by omega
      simp [hnot]
    rw [(gf2IrredPoly_monic m hm).2] at hle
    omega
  · intro y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    let f := gf2IrredPoly m hm
    have hfM : f.Monic := (gf2IrredPoly_monic m hm).1
    have hfdeg : f.natDegree = m := (gf2IrredPoly_monic m hm).2
    let q := p %ₘ f
    have hq_lt : q = 0 ∨ q.natDegree < m := by
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        have hd : q.degree < f.degree := Polynomial.degree_modByMonic_lt p hfM
        rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hfM.ne_zero] at hd
        have hnat : q.natDegree < f.natDegree := WithBot.coe_lt_coe.mp hd
        omega
    refine ⟨fun i : Fin m => q.coeff i.1, ?_⟩
    unfold gf2VecToField
    rw [eq_gf2VecToPoly_of_natDegree_lt q hq_lt]
    have hdiv := Polynomial.modByMonic_add_div p f
    have hmk : AdjoinRoot.mk f q + AdjoinRoot.mk f (f * (p /ₘ f)) = AdjoinRoot.mk f p := by
      rw [← map_add, hdiv]
    rw [map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
    exact hmk

/-- Canonical equivalence `(Fin m → ZMod 2) ≃ GF2Pow m hm`. -/
noncomputable def gf2VecEquiv (m : Nat) (hm : 1 ≤ m) : (Fin m → ZMod 2) ≃ GF2Pow m hm :=
  Equiv.ofBijective (gf2VecToField hm) (gf2VecToField_bijective m hm)

-- `Fintype` instance on `GF2Pow m hm` transported from `Fin m → ZMod 2`.
noncomputable instance instFintypeGF2Pow (m : Nat) (hm : 1 ≤ m) : Fintype (GF2Pow m hm) :=
  Fintype.ofEquiv (Fin m → ZMod 2) (gf2VecEquiv m hm)

/-- Cardinality of `GF2Pow m hm` equals `2 ^ m`. -/
theorem gf2Pow_card (m : Nat) (hm : 1 ≤ m) : Fintype.card (GF2Pow m hm) = 2 ^ m := by
  rw [Fintype.card_congr (gf2VecEquiv m hm).symm]
  simp [ZMod.card]

/-- Equivalence `Fin (2 ^ m) ≃ GF2Pow m hm`. -/
noncomputable def gf2NatEquiv (m : Nat) (hm : 1 ≤ m) : Fin (2 ^ m) ≃ GF2Pow m hm :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card] :
    Fintype.card (Fin m → ZMod 2) = 2 ^ m)).symm.trans (gf2VecEquiv m hm)

/-- Equivalence `Fin (4 ^ k) ≃ GF2Pow (2 * k) hk` for `m = 2 * k`. -/
noncomputable def gf2QuadNatEquiv (k : Nat) (hk : 1 ≤ k) :
    Fin (4 ^ k) ≃ GF2Pow (2 * k) (by omega) :=
  (Fin.castOrderIso (by
    show 4 ^ k = 2 ^ (2 * k)
    rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul])).toEquiv.trans
      (gf2NatEquiv (2 * k) (by omega))

/-! ## Section 2: Sign-Assignment Words, `nwPoly`, and `Claim 8` Over All Fields -/

/-- Constant baseline word signature `i ↦ (k : ℤ)`. -/
def constWord (d k : Nat) : WordSig d :=
  fun _ => (k : ℤ)

/-- Sign-assignment word signature `i ↦ (if σ i then k else -k)`. -/
def wordOfSign {d : Nat} (k : Nat) (σ : Fin d → Bool) : WordSig d :=
  fun i => if σ i then (k : ℤ) else -(k : ℤ)

/-- Every coordinate of `constWord d k` has absolute value `k`. -/
theorem constWord_natAbs (d k : Nat) (i : Fin d) : (constWord d k i).natAbs = k := by
  simp [constWord]

/-- Every coordinate of `wordOfSign k σ` has absolute value `k`. -/
theorem wordOfSign_natAbs {d : Nat} (k : Nat) (σ : Fin d → Bool) (i : Fin d) :
    (wordOfSign k σ i).natAbs = k := by
  unfold wordOfSign
  split_ifs <;> simp

/-- For `k ≥ 1`, `wordOfSign k σ` is everywhere nonzero. -/
theorem wordOfSign_isNonzero {d k : Nat} (hk : 1 ≤ k) (σ : Fin d → Bool) :
    IsNonzeroWord (wordOfSign k σ) := by
  intro i
  unfold wordOfSign
  split_ifs <;> omega

/-- Variable bijection between two word signatures sharing coordinatewise `natAbs`. -/
def wordVarCongr {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) : WordVar w₁ ≃ WordVar w₂ where
  toFun v := ⟨v.1, v.2.cast (congrArg (4 ^ ·) (h v.1))⟩
  invFun v := ⟨v.1, v.2.cast (congrArg (4 ^ ·) (h v.1).symm)⟩
  left_inv v := by rcases v with ⟨i, a⟩; rfl
  right_inv v := by rcases v with ⟨i, a⟩; rfl

/-- Variable bijection from `constWord d k` to `wordOfSign k σ`. -/
def wordVarOfSign {d : Nat} (k : Nat) (σ : Fin d → Bool) :
    WordVar (constWord d k) ≃ WordVar (wordOfSign k σ) :=
  wordVarCongr fun i => (constWord_natAbs d k i).trans (wordOfSign_natAbs k σ i).symm

/-- Rename an `MvPolynomial` from `WordVar w₁` to `WordVar w₂`. -/
noncomputable def rewordPoly {R : Type} [CommSemiring R] {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (f : MvPolynomial (WordVar w₁) R) :
    MvPolynomial (WordVar w₂) R :=
  MvPolynomial.rename (wordVarCongr h) f

private theorem finsupp_mapDomain_injective {α β M : Type} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    Finsupp.mapDomain f x (f a) = x a :=
  Finsupp.mapDomain_apply' Set.univ x (Set.subset_univ _) hf.injOn (Set.mem_univ a)

/-- `rewordPoly` preserves `IsSetMultilinearOn`. -/
theorem rewordPoly_isSetMultilinearOn {R : Type} [CommSemiring R] {d : Nat}
    {w₁ w₂ : WordSig d} (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (S : Finset (Fin d))
    {f : MvPolynomial (WordVar w₁) R} (hf : IsSetMultilinearOn w₁ S f) :
    IsSetMultilinearOn w₂ S (rewordPoly h f) := by
  classical
  let e : WordVar w₁ ≃ WordVar w₂ := wordVarCongr h
  intro μ hμ
  have hsupp : μ ∈ (MvPolynomial.rename e f).support := hμ
  rw [MvPolynomial.support_rename_of_injective e.injective] at hsupp
  obtain ⟨ν, hν_supp, hν_eq⟩ := Finset.mem_image.mp hsupp
  have hν := hf ν hν_supp
  subst hν_eq
  constructor
  · intro i hi
    have hsum : ∑ a : Fin (4 ^ (w₂ i).natAbs),
        (Finsupp.mapDomain e ν) ⟨i, a⟩ =
        ∑ b : Fin (4 ^ (w₁ i).natAbs), ν ⟨i, b⟩ := by
      let bEquiv : Fin (4 ^ (w₁ i).natAbs) ≃ Fin (4 ^ (w₂ i).natAbs) :=
        (Fin.castOrderIso (congrArg (4 ^ ·) (h i))).toEquiv
      rw [← Fintype.sum_equiv bEquiv (fun b => ν ⟨i, b⟩)
        (fun a => (Finsupp.mapDomain (⇑e) ν) ⟨i, a⟩) (fun b => by
          have he : (⇑e) ⟨i, b⟩ = ⟨i, bEquiv b⟩ := rfl
          rw [← he, finsupp_mapDomain_injective e.injective])]
    rw [hsum]
    exact hν.1 i hi
  · intro i hi a
    let b : Fin (4 ^ (w₁ i).natAbs) := a.cast (congrArg (4 ^ ·) (h i).symm)
    have he : (⇑e) ⟨i, b⟩ = ⟨i, a⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [e, wordVarCongr, b])))
    rw [← he, finsupp_mapDomain_injective e.injective]
    exact hν.2 i hi b

private theorem combineWordMono_reword_eq {d : Nat} {w₁ w₂ : WordSig d}
    (habs : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (S : Finset (Fin d))
    (hp_eq : posIndices w₁ S = posIndices w₂ S)
    (hn_eq : negIndices w₁ S = negIndices w₂ S)
    (p₁ : PosMono w₁ S) (q₁ : NegMono w₁ S) :
    let e := wordVarCongr habs
    let p₂ : PosMono w₂ S := fun idx =>
      (p₁ ⟨idx.1, hp_eq.symm ▸ idx.2⟩).cast (congrArg (4 ^ ·) (habs idx.1))
    let q₂ : NegMono w₂ S := fun idx =>
      (q₁ ⟨idx.1, hn_eq.symm ▸ idx.2⟩).cast (congrArg (4 ^ ·) (habs idx.1))
    Finsupp.mapDomain (⇑e) (combineWordMono w₁ S p₁ q₁) = combineWordMono w₂ S p₂ q₂ := by
  classical
  intro e p₂ q₂
  ext v₂
  obtain ⟨v₁, rfl⟩ := e.surjective v₂
  change (Finsupp.mapDomain (⇑e) (combineWordMono w₁ S p₁ q₁)) (e v₁) =
    (combineWordMono w₂ S p₂ q₂) (e v₁)
  rw [finsupp_mapDomain_injective e.injective]
  simp only [combineWordMono, Finsupp.add_apply]
  have hp_mem : v₁.1 ∈ posIndices w₁ S ↔ (e v₁).1 ∈ posIndices w₂ S := by
    change v₁.1 ∈ posIndices w₁ S ↔ v₁.1 ∈ posIndices w₂ S
    rw [hp_eq]
  have hn_mem : v₁.1 ∈ negIndices w₁ S ↔ (e v₁).1 ∈ negIndices w₂ S := by
    change v₁.1 ∈ negIndices w₁ S ↔ v₁.1 ∈ negIndices w₂ S
    rw [hn_eq]
  congr 1
  · by_cases h1 : v₁.1 ∈ posIndices w₁ S
    · have h2 : (e v₁).1 ∈ posIndices w₂ S := hp_mem.mp h1
      rw [posMonoExp_apply, posMonoExp_apply, dite_eq_left h1, dite_eq_left h2]
      have hiff_p : p₁ ⟨v₁.1, h1⟩ = v₁.2 ↔ p₂ ⟨(e v₁).1, h2⟩ = (e v₁).2 := by
        constructor
        · intro heq1
          exact Fin.ext (by simpa [e, wordVarCongr, p₂] using congrArg Fin.val heq1)
        · intro heq2
          exact Fin.ext (by simpa [e, wordVarCongr, p₂] using congrArg Fin.val heq2)
      by_cases heq1 : p₁ ⟨v₁.1, h1⟩ = v₁.2
      · rw [ite_eq_left heq1, ite_eq_left (hiff_p.mp heq1)]
      · rw [ite_eq_right heq1, ite_eq_right (fun h => heq1 (hiff_p.mpr h))]
    · have h2 : (e v₁).1 ∉ posIndices w₂ S := fun h => h1 (hp_mem.mpr h)
      rw [posMonoExp_apply, posMonoExp_apply, dite_eq_right h1, dite_eq_right h2]
  · by_cases h1 : v₁.1 ∈ negIndices w₁ S
    · have h2 : (e v₁).1 ∈ negIndices w₂ S := hn_mem.mp h1
      rw [negMonoExp_apply, negMonoExp_apply, dite_eq_left h1, dite_eq_left h2]
      have hiff_q : q₁ ⟨v₁.1, h1⟩ = v₁.2 ↔ q₂ ⟨(e v₁).1, h2⟩ = (e v₁).2 := by
        constructor
        · intro heq1
          exact Fin.ext (by simpa [e, wordVarCongr, q₂] using congrArg Fin.val heq1)
        · intro heq2
          exact Fin.ext (by simpa [e, wordVarCongr, q₂] using congrArg Fin.val heq2)
      by_cases heq1 : q₁ ⟨v₁.1, h1⟩ = v₁.2
      · rw [ite_eq_left heq1, ite_eq_left (hiff_q.mp heq1)]
      · rw [ite_eq_right heq1, ite_eq_right (fun h => heq1 (hiff_q.mpr h))]
    · have h2 : (e v₁).1 ∉ negIndices w₂ S := fun h => h1 (hn_mem.mpr h)
      rw [negMonoExp_apply, negMonoExp_apply, dite_eq_right h1, dite_eq_right h2]

/-- `evalImbalancedRelRank` on `S` is invariant when changing to another sign-word agreeing on `S`
and having the same `natAbs` everywhere. -/
theorem evalImbalancedRelRank_reword_congr (F : Type) [Field F] {d k : Nat}
    {σ₁ σ₂ : Fin d → Bool} (S : Finset (Fin d)) (hagree : ∀ i ∈ S, σ₁ i = σ₂ i)
    (f : MvPolynomial (WordVar (constWord d k)) F) :
    evalImbalancedRelRank F (wordOfSign k σ₁) S
        (rewordPoly (fun i => (constWord_natAbs d k i).trans (wordOfSign_natAbs k σ₁ i).symm) f) =
      evalImbalancedRelRank F (wordOfSign k σ₂) S
        (rewordPoly (fun i => (constWord_natAbs d k i).trans (wordOfSign_natAbs k σ₂ i).symm) f) := by
  classical
  have habs : ∀ i, (wordOfSign k σ₁ i).natAbs = (wordOfSign k σ₂ i).natAbs := fun i =>
    (wordOfSign_natAbs k σ₁ i).trans (wordOfSign_natAbs k σ₂ i).symm
  have hsgn : ∀ i ∈ S, 0 < wordOfSign k σ₁ i ↔ 0 < wordOfSign k σ₂ i := fun i hi => by
    simp [wordOfSign, hagree i hi]
  have hsgn' : ∀ i ∈ S, wordOfSign k σ₁ i < 0 ↔ wordOfSign k σ₂ i < 0 := fun i hi => by
    simp [wordOfSign, hagree i hi]
  have hw_eq : totalAbsWeight (wordOfSign k σ₁) S = totalAbsWeight (wordOfSign k σ₂) S := by
    unfold totalAbsWeight
    refine Finset.sum_congr rfl fun i _ => habs i
  have hp_eq : posIndices (wordOfSign k σ₁) S = posIndices (wordOfSign k σ₂) S := by
    ext i; simp only [posIndices, Finset.mem_filter]; exact and_congr_right (hsgn i)
  have hn_eq : negIndices (wordOfSign k σ₁) S = negIndices (wordOfSign k σ₂) S := by
    ext i; simp only [negIndices, Finset.mem_filter]; exact and_congr_right (hsgn' i)
  let eP : PosMono (wordOfSign k σ₁) S ≃ PosMono (wordOfSign k σ₂) S :=
    { toFun := fun p idx => (p ⟨idx.1, by rw [hp_eq]; exact idx.2⟩).cast (congrArg (4 ^ ·) (habs idx.1))
      invFun := fun p idx => (p ⟨idx.1, by rw [← hp_eq]; exact idx.2⟩).cast (congrArg (4 ^ ·) (habs idx.1).symm)
      left_inv := fun p => by ext idx; simp
      right_inv := fun p => by ext idx; simp }
  let eN : NegMono (wordOfSign k σ₁) S ≃ NegMono (wordOfSign k σ₂) S :=
    { toFun := fun q idx => (q ⟨idx.1, by rw [hn_eq]; exact idx.2⟩).cast (congrArg (4 ^ ·) (habs idx.1))
      invFun := fun q idx => (q ⟨idx.1, by rw [← hn_eq]; exact idx.2⟩).cast (congrArg (4 ^ ·) (habs idx.1).symm)
      left_inv := fun q => by ext idx; simp
      right_inv := fun q => by ext idx; simp }
  let h1 : ∀ i, (constWord d k i).natAbs = (wordOfSign k σ₁ i).natAbs :=
    fun i => (constWord_natAbs d k i).trans (wordOfSign_natAbs k σ₁ i).symm
  let h2 : ∀ i, (constWord d k i).natAbs = (wordOfSign k σ₂ i).natAbs :=
    fun i => (constWord_natAbs d k i).trans (wordOfSign_natAbs k σ₂ i).symm
  have hcomp : rewordPoly h2 f = rewordPoly habs (rewordPoly h1 f) := by
    unfold rewordPoly
    rw [MvPolynomial.rename_rename]
    rfl
  have hmat : imbalPDMatrix (wordOfSign k σ₁) S (rewordPoly h1 f) =
      (imbalPDMatrix (wordOfSign k σ₂) S (rewordPoly h2 f)).submatrix eP eN := by
    ext p q
    simp only [Matrix.submatrix_apply, imbalPDMatrix, Matrix.of_apply]
    have hcb := combineWordMono_reword_eq habs S hp_eq hn_eq p q
    have hcoeff : (rewordPoly h2 f).coeff (combineWordMono (wordOfSign k σ₂) S (eP p) (eN q)) =
        (rewordPoly habs (rewordPoly h1 f)).coeff
          (Finsupp.mapDomain (⇑(wordVarCongr habs)) (combineWordMono (wordOfSign k σ₁) S p q)) := by
      rw [hcomp]; congr 1; exact hcb.symm
    rw [hcoeff, rewordPoly]
    exact (MvPolynomial.coeff_rename_mapDomain (⇑(wordVarCongr habs))
      (wordVarCongr habs).injective _ _).symm
  have hrank : (imbalPDMatrix (wordOfSign k σ₁) S (rewordPoly h1 f)).rank =
      (imbalPDMatrix (wordOfSign k σ₂) S (rewordPoly h2 f)).rank := by
    rw [hmat]
    exact matrix_rank_submatrix_equiv _ eP eN
  unfold evalImbalancedRelRank
  rw [hrank, hw_eq]

/-- Univariate polynomial evaluation `∑ r : Fin n', c r * x ^ r.1` over `K`. -/
def coeffPolyEval {K : Type} [CommSemiring K] {n' : Nat} (c : Fin n' → K) (x : K) : K :=
  ∑ r : Fin n', c r * x ^ r.1

/-- Convert coefficient vector `c : Fin n' → K` into an element of `Polynomial K`. -/
noncomputable def coeffToUnivar {K : Type} [CommSemiring K] {n' : Nat} (c : Fin n' → K) :
    Polynomial K :=
  ∑ r : Fin n', Polynomial.C (c r) * Polynomial.X ^ r.1

/-- Evaluation of `coeffToUnivar c` equals `coeffPolyEval c`. -/
theorem coeffToUnivar_eval {K : Type} [CommSemiring K] {n' : Nat} (c : Fin n' → K) (x : K) :
    (coeffToUnivar c).eval x = coeffPolyEval c x := by
  unfold coeffToUnivar coeffPolyEval
  simp [Polynomial.eval_finsetSum]

/-- `coeffToUnivar c` has `coeff` at `j` given by `c`. -/
theorem coeff_coeffToUnivar {K : Type} [CommSemiring K] {n' : Nat} (c : Fin n' → K) (j : Nat) :
    (coeffToUnivar c).coeff j = if h : j < n' then c ⟨j, h⟩ else 0 := by
  classical
  unfold coeffToUnivar
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < n'
  · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j, hj⟩ : Fin n')]
    · simp
    · intro i _ hi
      have hne : j ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin n')) hnot
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : j ≠ i.1 := by omega
    simp [hne]

/-- If `P : Polynomial K` satisfies `P = 0 ∨ P.natDegree < n'`, then `P = coeffToUnivar (coeff)`. -/
theorem eq_coeffToUnivar_of_natDegree_lt {K : Type} [CommSemiring K] {n' : Nat}
    (P : Polynomial K) (hP : P = 0 ∨ P.natDegree < n') :
    coeffToUnivar (fun r : Fin n' => P.coeff r.1) = P := by
  ext j
  rw [coeff_coeffToUnivar]
  by_cases hj : j < n'
  · rw [dite_eq_left hj]
  · rw [dite_eq_right hj]
    rcases hP with rfl | hlt
    · simp
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- `coeffToUnivar` is injective. -/
theorem coeffToUnivar_injective {K : Type} [Field K] {n' : Nat} :
    Function.Injective (coeffToUnivar (K := K) (n' := n')) := by
  intro c₁ c₂ h
  ext r
  have h1 := congrArg (fun P : Polynomial K => P.coeff r.1) h
  simpa [coeff_coeffToUnivar] using h1

/-- Two degree-`< n'` coefficient vectors agreeing at `n'` distinct points of `K` are equal. -/
theorem coeffPolyEval_eq_of_agree_on {K : Type} [Field K] {n' d : Nat}
    {v : Fin d → K} (hv : Function.Injective v) {S : Finset (Fin d)} (hS : S.card = n')
    {c₁ c₂ : Fin n' → K} (hagree : ∀ i ∈ S, coeffPolyEval c₁ (v i) = coeffPolyEval c₂ (v i)) :
    c₁ = c₂ := by
  classical
  let P := coeffToUnivar (fun r => c₁ r - c₂ r)
  by_contra hne
  have hP0 : P ≠ 0 := by
    intro h0
    apply hne
    ext r
    have hc := congrArg (fun Q : Polynomial K => Q.coeff r.1) h0
    rw [coeff_coeffToUnivar, dite_eq_left r.isLt, Polynomial.coeff_zero] at hc
    exact sub_eq_zero.mp hc
  have hdeg : P.natDegree < n' := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr ?_
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
    rw [coeff_coeffToUnivar]
    have hnot : ¬ (j < n') := by omega
    simp [hnot]
  have hsub : S.image v ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
      coeffToUnivar_eval]
    have hdiff : coeffPolyEval (fun r => c₁ r - c₂ r) (v i) =
        coeffPolyEval c₁ (v i) - coeffPolyEval c₂ (v i) := by
      unfold coeffPolyEval
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
    rw [hdiff, sub_eq_zero]
    exact hagree i hi
  have hcard_le : (S.image v).card ≤ P.natDegree := by
    calc (S.image v).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  rw [Finset.card_image_of_injective S hv, hS] at hcard_le
  omega

/-- Single monomial of the Nisan–Wigderson polynomial for coefficient vector `c : Fin n' → K`. -/
noncomputable def nwMonomial {F K : Type} [CommSemiring F] [Field K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K) (c : Fin n' → K) :
    MvPolynomial (WordVar w) F :=
  ∏ i : Fin (2 * n'),
    MvPolynomial.X ⟨i, (eK.symm (coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).cast
      (congrArg (4 ^ ·) (hw i).symm)⟩

/-- Generic Nisan–Wigderson polynomial `NW_{n, d}` over arbitrary commutative semiring `F`,
parameterized by an indexing field `K` of cardinality `4 ^ k` and even degree `d = 2 * n'`. -/
noncomputable def nwPoly {F K : Type} [CommSemiring F] [Field K] [Fintype K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K) :
    MvPolynomial (WordVar w) F :=
  ∑ c : Fin n' → K, nwMonomial hw hd eK c

/-- Canonical Nisan–Wigderson polynomial instantiated with the `ZMod 2` quotient field
`K = GF2Pow (2 * k)` (`|K| = 2^(2k) = 4^k`). -/
noncomputable def nwPolyGF2 (F : Type) [CommSemiring F] {n' k : Nat} (hk : 1 ≤ k)
    {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k) (hd : 2 * n' ≤ 4 ^ k) :
    MvPolynomial (WordVar w) F :=
  nwPoly hw hd (gf2QuadNatEquiv k hk)

/-- Every `nwMonomial` is set-multilinear on `Finset.univ`. -/
theorem nwMonomial_isSetMultilinearOn {F K : Type} [CommSemiring F] [Field K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K) (c : Fin n' → K) :
    IsSetMultilinearOn w Finset.univ (nwMonomial (F := F) hw hd eK c) := by
  classical
  have hgen : ∀ (S : Finset (Fin (2 * n'))),
      IsSetMultilinearOn w S (∏ i ∈ S,
        MvPolynomial.X (R := F) ⟨i, (eK.symm (coeffPolyEval c
          (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).cast (congrArg (4 ^ ·) (hw i).symm)⟩) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty, ← MvPolynomial.C_1]
        exact isSetMultilinearOn_C w (1 : F)
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hdisj : Disjoint ({a} : Finset (Fin (2 * n'))) s :=
          Finset.disjoint_singleton_left.mpr ha
        rw [Finset.insert_eq]
        exact isSetMultilinearOn_mul hdisj (isSetMultilinearOn_X w a _) ih
  simpa [nwMonomial] using hgen Finset.univ

/-- `nwPoly` is set-multilinear on `Finset.univ` over every commutative semiring `F`. -/
theorem nwPoly_isSetMultilinearOn {F K : Type} [CommSemiring F] [Field K] [Fintype K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K) :
    IsSetMultilinearOn w Finset.univ (nwPoly (F := F) hw hd eK) := by
  classical
  unfold nwPoly
  have hsum : ∀ (s : Finset (Fin n' → K)),
      IsSetMultilinearOn w Finset.univ (∑ c ∈ s, nwMonomial (F := F) hw hd eK c) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        exact isSetMultilinearOn_zero w Finset.univ
    | insert c s hc ih =>
        rw [Finset.sum_insert hc]
        exact isSetMultilinearOn_add (nwMonomial_isSetMultilinearOn hw hd eK c) ih
  exact hsum Finset.univ

/-- `nwPolyGF2` is set-multilinear on `Finset.univ` over every commutative semiring `F`. -/
theorem nwPolyGF2_isSetMultilinearOn (F : Type) [CommSemiring F] {n' k : Nat} (hk : 1 ≤ k)
    {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k) (hd : 2 * n' ≤ 4 ^ k) :
    IsSetMultilinearOn w Finset.univ (nwPolyGF2 F hk hw hd) :=
  nwPoly_isSetMultilinearOn hw hd (gf2QuadNatEquiv k hk)

/-- Rename invariance for `nwPoly`. -/
theorem rewordPoly_nwPoly {F K : Type} [CommSemiring F] [Field K] [Fintype K]
    {n' k : Nat} {w₁ w₂ : WordSig (2 * n')} (hw₁ : ∀ i, (w₁ i).natAbs = k)
    (hw₂ : ∀ i, (w₂ i).natAbs = k) (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K) :
    rewordPoly (fun i => (hw₁ i).trans (hw₂ i).symm) (nwPoly (F := F) hw₁ hd eK) =
      nwPoly (F := F) hw₂ hd eK := by
  unfold rewordPoly nwPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold nwMonomial
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.rename_X]
  rfl

private theorem nwMonomial_eq_monomial {F K : Type} [CommSemiring F] [Field K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K) (c : Fin n' → K) :
    nwMonomial (F := F) hw hd eK c =
      MvPolynomial.monomial
        (∑ i : Fin (2 * n'), Finsupp.single
          (⟨i, (eK.symm (coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).cast
            (congrArg (4 ^ ·) (hw i).symm)⟩ : WordVar w) 1) 1 := by
  unfold nwMonomial
  have hX : ∀ i : Fin (2 * n'),
      (MvPolynomial.X (R := F) ⟨i, (eK.symm (coeffPolyEval c
        (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).cast (congrArg (4 ^ ·) (hw i).symm)⟩) =
      MvPolynomial.monomial (Finsupp.single
        (⟨i, (eK.symm (coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).cast
          (congrArg (4 ^ ·) (hw i).symm)⟩ : WordVar w) 1) (1 : F) := fun _ => rfl
  simp_rw [hX]
  rw [← MvPolynomial.monomial_sum_one]

-- Coefficient-to-exponent map for positive index blocks.
private noncomputable def posCoeffsToFun {K : Type} [Field K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (c : Fin n' → K) : PosMono w Finset.univ := fun idx =>
  (eK.symm (coeffPolyEval c (eK ⟨idx.1.1, Nat.lt_of_lt_of_le idx.1.isLt hd⟩))).cast
    (congrArg (4 ^ ·) (hw idx.1).symm)

-- Key bijection between coefficient vectors `Fin n' → K` and positive monomials
-- `PosMono w Finset.univ` when `posIndices.card = n'`.
private noncomputable def posCoeffsEquiv {K : Type} [Field K] [Fintype K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (hpos : (posIndices w Finset.univ).card = n') :
    (Fin n' → K) ≃ PosMono w Finset.univ := by
  let v : Fin (2 * n') → K := fun i => eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩
  have hv : Function.Injective v := fun i j hij => by
    have he := eK.injective hij
    exact Fin.ext (congrArg (@Fin.val (4 ^ k)) he)
  have hbij : Function.Bijective (posCoeffsToFun hw hd eK) := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ heq
      refine coeffPolyEval_eq_of_agree_on hv hpos fun i hi => ?_
      have hidx := congrArg (fun p => p ⟨i, hi⟩) heq
      have hidx' : eK.symm (coeffPolyEval c₁ (v i)) = eK.symm (coeffPolyEval c₂ (v i)) :=
        Fin.ext (by simpa [posCoeffsToFun, v] using congrArg Fin.val hidx)
      exact eK.symm.injective hidx'
    · intro p
      let r : Fin (2 * n') → K := fun i =>
        if hi : i ∈ posIndices w Finset.univ then
          eK ((p ⟨i, hi⟩).cast (congrArg (4 ^ ·) (hw i)))
        else 0
      let Q := Lagrange.interpolate (posIndices w Finset.univ) v r
      have hQ_lt : Q = 0 ∨ Q.natDegree < n' := by
        by_cases hQ0 : Q = 0
        · exact Or.inl hQ0
        · right
          have hdeg : Q.degree < (posIndices w Finset.univ).card :=
            Lagrange.degree_interpolate_lt r (hv.injOn)
          rw [hpos, Polynomial.degree_eq_natDegree hQ0] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
      refine ⟨fun j : Fin n' => Q.coeff j.1, ?_⟩
      ext idx
      have heval : coeffPolyEval (fun j : Fin n' => Q.coeff j.1) (v idx.1) =
          Q.eval (v idx.1) := by
        rw [← coeffToUnivar_eval, eq_coeffToUnivar_of_natDegree_lt Q hQ_lt]
      have hinterp : Q.eval (v idx.1) = r idx.1 :=
        Lagrange.eval_interpolate_at_node r (hv.injOn) idx.2
      simp only [posCoeffsToFun, v, heval, hinterp, r, dite_eq_left idx.2, Equiv.symm_apply_apply]
      rfl
  exact Equiv.ofBijective (posCoeffsToFun hw hd eK) hbij

@[simp] private theorem posCoeffsEquiv_apply {K : Type} [Field K] [Fintype K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (hpos : (posIndices w Finset.univ).card = n') (c : Fin n' → K)
    (idx : posIndices w Finset.univ) :
    posCoeffsEquiv hw hd eK hpos c idx = posCoeffsToFun hw hd eK c idx :=
  rfl

-- Coefficient-to-exponent map for negative index blocks.
private noncomputable def negCoeffsToFun {K : Type} [Field K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (c : Fin n' → K) : NegMono w Finset.univ := fun idx =>
  (eK.symm (coeffPolyEval c (eK ⟨idx.1.1, Nat.lt_of_lt_of_le idx.1.isLt hd⟩))).cast
    (congrArg (4 ^ ·) (hw idx.1).symm)

-- Symmetric bijection between `Fin n' → K` and `NegMono w Finset.univ` when
-- `negIndices.card = n'`.
private noncomputable def negCoeffsEquiv {K : Type} [Field K] [Fintype K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (hneg : (negIndices w Finset.univ).card = n') :
    (Fin n' → K) ≃ NegMono w Finset.univ := by
  let v : Fin (2 * n') → K := fun i => eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩
  have hv : Function.Injective v := fun i j hij => by
    have he := eK.injective hij
    exact Fin.ext (congrArg (@Fin.val (4 ^ k)) he)
  have hbij : Function.Bijective (negCoeffsToFun hw hd eK) := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ heq
      refine coeffPolyEval_eq_of_agree_on hv hneg fun i hi => ?_
      have hidx := congrArg (fun q => q ⟨i, hi⟩) heq
      have hidx' : eK.symm (coeffPolyEval c₁ (v i)) = eK.symm (coeffPolyEval c₂ (v i)) :=
        Fin.ext (by simpa [negCoeffsToFun, v] using congrArg Fin.val hidx)
      exact eK.symm.injective hidx'
    · intro q
      let r : Fin (2 * n') → K := fun i =>
        if hi : i ∈ negIndices w Finset.univ then
          eK ((q ⟨i, hi⟩).cast (congrArg (4 ^ ·) (hw i)))
        else 0
      let Q := Lagrange.interpolate (negIndices w Finset.univ) v r
      have hQ_lt : Q = 0 ∨ Q.natDegree < n' := by
        by_cases hQ0 : Q = 0
        · exact Or.inl hQ0
        · right
          have hdeg : Q.degree < (negIndices w Finset.univ).card :=
            Lagrange.degree_interpolate_lt r (hv.injOn)
          rw [hneg, Polynomial.degree_eq_natDegree hQ0] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
      refine ⟨fun j : Fin n' => Q.coeff j.1, ?_⟩
      ext idx
      have heval : coeffPolyEval (fun j : Fin n' => Q.coeff j.1) (v idx.1) =
          Q.eval (v idx.1) := by
        rw [← coeffToUnivar_eval, eq_coeffToUnivar_of_natDegree_lt Q hQ_lt]
      have hinterp : Q.eval (v idx.1) = r idx.1 :=
        Lagrange.eval_interpolate_at_node r (hv.injOn) idx.2
      simp only [negCoeffsToFun, v, heval, hinterp, r, dite_eq_left idx.2, Equiv.symm_apply_apply]
      rfl
  exact Equiv.ofBijective (negCoeffsToFun hw hd eK) hbij

@[simp] private theorem negCoeffsEquiv_apply {K : Type} [Field K] [Fintype K]
    {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (hneg : (negIndices w Finset.univ).card = n') (c : Fin n' → K)
    (idx : negIndices w Finset.univ) :
    negCoeffsEquiv hw hd eK hneg c idx = negCoeffsToFun hw hd eK c idx :=
  rfl

/-- Permutation-matrix identity for `nwPoly`: reindexing rows by `posCoeffsEquiv` and columns by
`negCoeffsEquiv` produces the identity matrix `1` over **every** commutative semiring `F`! -/
theorem nwPoly_submatrix_eq_one (F K : Type) [CommSemiring F] [Field K] [Fintype K]
    [DecidableEq K] {n' k : Nat} {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (hpos : (posIndices w Finset.univ).card = n')
    (hnz : IsNonzeroWord w)
    (hneg : (negIndices w Finset.univ).card = n') :
    (imbalPDMatrix w Finset.univ (nwPoly (F := F) hw hd eK)).submatrix
      (posCoeffsEquiv hw hd eK hpos) (negCoeffsEquiv hw hd eK hneg) =
      (1 : Matrix (Fin n' → K) (Fin n' → K) F) := by
  classical
  ext c₁ c₂
  simp only [Matrix.submatrix_apply, imbalPDMatrix, Matrix.of_apply, Matrix.one_apply]
  unfold nwPoly
  rw [MvPolynomial.coeff_sum]
  let ePos := posCoeffsEquiv hw hd eK hpos
  let eNeg := negCoeffsEquiv hw hd eK hneg
  have hterm : ∀ c : Fin n' → K,
      (nwMonomial (F := F) hw hd eK c).coeff
        (combineWordMono w Finset.univ (ePos c₁) (eNeg c₂)) =
      if c = c₁ ∧ c = c₂ then (1 : F) else 0 := by
    intro c
    rw [nwMonomial_eq_monomial, MvPolynomial.coeff_monomial]
    let fVar : Fin (2 * n') → WordVar w := fun i =>
      ⟨i, (eK.symm (coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).cast
        (congrArg (4 ^ ·) (hw i).symm)⟩
    have hiff : (∑ i : Fin (2 * n'), Finsupp.single (fVar i) 1) =
        combineWordMono w Finset.univ (ePos c₁) (eNeg c₂) ↔ c = c₁ ∧ c = c₂ := by
      constructor
      · intro hexp
        have hv : Function.Injective (fun i : Fin (2 * n') =>
            eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩) := fun i j hij =>
          Fin.ext (congrArg (@Fin.val (4 ^ k)) (eK.injective hij))
        have hP : ∀ i ∈ posIndices w Finset.univ,
            coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩) =
            coeffPolyEval c₁ (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩) := by
          intro i hi
          have hpt := congrArg (fun m : WordVar w →₀ Nat => m (fVar i)) hexp
          have hlhs : (∑ j : Fin (2 * n'), Finsupp.single (fVar j) 1) (fVar i) = 1 := by
            rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              have hne : fVar j ≠ fVar i := fun h => hj (congrArg Sigma.fst h)
              rw [Finsupp.single_apply, ite_eq_right hne]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          have hn : i ∉ negIndices w Finset.univ :=
            Finset.disjoint_left.mp (disjoint_posIndices_negIndices w Finset.univ) hi
          rw [hlhs, combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply,
            dite_eq_left hi, dite_eq_right hn, add_zero] at hpt
          have heq_p : ePos c₁ ⟨i, hi⟩ = (fVar i).2 := by
            split_ifs at hpt with hEq
            · exact hEq
          have hval := congrArg Fin.val heq_p
          change (eK.symm (coeffPolyEval c₁ (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).val =
            (eK.symm (coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).val at hval
          exact (eK.symm.injective (Fin.ext hval)).symm
        have hN : ∀ i ∈ negIndices w Finset.univ,
            coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩) =
            coeffPolyEval c₂ (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩) := by
          intro i hi
          have hpt := congrArg (fun m : WordVar w →₀ Nat => m (fVar i)) hexp
          have hlhs : (∑ j : Fin (2 * n'), Finsupp.single (fVar j) 1) (fVar i) = 1 := by
            rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              have hne : fVar j ≠ fVar i := fun h => hj (congrArg Sigma.fst h)
              rw [Finsupp.single_apply, ite_eq_right hne]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          have hp : i ∉ posIndices w Finset.univ :=
            Finset.disjoint_right.mp (disjoint_posIndices_negIndices w Finset.univ) hi
          rw [hlhs, combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply,
            dite_eq_right hp, dite_eq_left hi, zero_add] at hpt
          have heq_q : eNeg c₂ ⟨i, hi⟩ = (fVar i).2 := by
            split_ifs at hpt with hEq
            · exact hEq
          have hval := congrArg Fin.val heq_q
          change (eK.symm (coeffPolyEval c₂ (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).val =
            (eK.symm (coeffPolyEval c (eK ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩))).val at hval
          exact (eK.symm.injective (Fin.ext hval)).symm
        exact ⟨coeffPolyEval_eq_of_agree_on hv hpos hP, coeffPolyEval_eq_of_agree_on hv hneg hN⟩
      · rintro ⟨rfl, rfl⟩
        ext v
        rw [Finsupp.finsetSum_apply, Finset.sum_eq_single v.1]
        · rw [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply]
          by_cases hp : v.1 ∈ posIndices w Finset.univ
          · have hn : v.1 ∉ negIndices w Finset.univ :=
              Finset.disjoint_left.mp (disjoint_posIndices_negIndices w Finset.univ) hp
            rw [dite_eq_left hp, dite_eq_right hn, add_zero]
            rcases v with ⟨i, a⟩
            have hfv : fVar i = ⟨i, ePos c ⟨i, hp⟩⟩ :=
              Sigma.ext rfl (heq_of_eq (posCoeffsEquiv_apply hw hd eK hpos c ⟨i, hp⟩).symm)
            simp only [hfv, Finsupp.single_apply, Sigma.mk.inj_iff, heq_iff_eq, true_and]
          · have hn : v.1 ∈ negIndices w Finset.univ := by
              have hu := posIndices_union_negIndices (w := w) hnz Finset.univ
              have hmem : v.1 ∈ posIndices w Finset.univ ∪ negIndices w Finset.univ := by
                rw [hu]; exact Finset.mem_univ _
              exact (Finset.mem_union.mp hmem).resolve_left hp
            rw [dite_eq_right hp, dite_eq_left hn, zero_add]
            rcases v with ⟨i, a⟩
            have hfv : fVar i = ⟨i, eNeg c ⟨i, hn⟩⟩ :=
              Sigma.ext rfl (heq_of_eq (negCoeffsEquiv_apply hw hd eK hneg c ⟨i, hn⟩).symm)
            simp only [hfv, Finsupp.single_apply, Sigma.mk.inj_iff, heq_iff_eq, true_and]
        · intro j _ hj
          have hne : fVar j ≠ v := fun h => hj (congrArg Sigma.fst h)
          rw [Finsupp.single_apply, ite_eq_right hne]
        · intro hnot; exact absurd (Finset.mem_univ v.1) hnot
    by_cases hcc : c = c₁ ∧ c = c₂
    · rw [ite_eq_left (hiff.mpr hcc), ite_eq_left hcc]
    · have hne : (∑ i : Fin (2 * n'), Finsupp.single (fVar i) 1) ≠
          combineWordMono w Finset.univ (ePos c₁) (eNeg c₂) := fun h => hcc (hiff.mp h)
      rw [ite_eq_right hne, ite_eq_right hcc]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  by_cases hEq : c₁ = c₂
  · subst hEq
    rw [ite_eq_left rfl, Finset.sum_eq_single c₁]
    · simp
    · intro c _ hne
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ c₁) hnot
  · rw [ite_eq_right hEq]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hnot : ¬ (c = c₁ ∧ c = c₂) := fun h => hEq (h.1.symm.trans h.2)
    rw [ite_eq_right hnot]

/-- **Kush–Saraf '22 Claim 8 (`nwPoly_evalImbalancedRelRank_eq_one`):**
For even degree `d = 2 * n'` (`2 * n' ≤ 4 ^ k`, `k ≥ 1`) and any balanced word `w` (`|w_i| = k`,
`(posIndices w univ).card = n'`), `evalImbalancedRelRank F w Finset.univ (nwPoly ...) = 1` over
**every** field `[Field F]`. -/
theorem nwPoly_evalImbalancedRelRank_eq_one (F K : Type) [Field F] [Field K] [Fintype K]
    {n' k : Nat} (hk : 1 ≤ k) (hcardK : Fintype.card K = 4 ^ k)
    {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k)
    (hd : 2 * n' ≤ 4 ^ k) (eK : Fin (4 ^ k) ≃ K)
    (hpos : (posIndices w Finset.univ).card = n') :
    evalImbalancedRelRank F w Finset.univ (nwPoly (F := F) hw hd eK) = 1 := by
  classical
  have hnz : IsNonzeroWord w := fun i => by have := hw i; omega
  have hneg : (negIndices w Finset.univ).card = n' := by
    have hunion := posIndices_union_negIndices (w := w) hnz Finset.univ
    have hdisj := disjoint_posIndices_negIndices w Finset.univ
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hsub := nwPoly_submatrix_eq_one F K hw hd eK hpos hnz hneg
  let ePos := posCoeffsEquiv hw hd eK hpos
  let eNeg := negCoeffsEquiv hw hd eK hneg
  let M := imbalPDMatrix w Finset.univ (nwPoly (F := F) hw hd eK)
  have hrank_sub : (M.submatrix ePos eNeg).rank = M.rank :=
    matrix_rank_submatrix_equiv M ePos eNeg
  have hrank_one : (1 : Matrix (Fin n' → K) (Fin n' → K) F).rank = Fintype.card (Fin n' → K) :=
    Matrix.rank_one
  have hM_rank : M.rank = (4 ^ k) ^ n' := by
    rw [← hrank_sub, hsub, hrank_one, Fintype.card_fun, hcardK, Fintype.card_fin]
  have hwt : totalAbsWeight w Finset.univ = 2 * k * n' := by
    unfold totalAbsWeight
    have hsum : ∑ i : Fin (2 * n'), (w i).natAbs = ∑ _i : Fin (2 * n'), k :=
      Finset.sum_congr rfl fun i _ => hw i
    rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    ring
  unfold evalImbalancedRelRank
  change (M.rank : ℚ) / (2 : ℚ) ^ totalAbsWeight w Finset.univ = 1
  rw [hM_rank, hwt]
  have hpow : (((4 ^ k) ^ n' : Nat) : ℚ) = (2 : ℚ) ^ (2 * k * n') := by
    push_cast
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hpow]
  exact div_self (pow_ne_zero _ (by norm_num))

/-- Specialization of Claim 8 to the explicit `ZMod 2` quotient field `GF2Pow (2 * k)`. -/
theorem nwPolyGF2_evalImbalancedRelRank_eq_one (F : Type) [Field F] {n' k : Nat} (hk : 1 ≤ k)
    {w : WordSig (2 * n')} (hw : ∀ i, (w i).natAbs = k) (hd : 2 * n' ≤ 4 ^ k)
    (hpos : (posIndices w Finset.univ).card = n') :
    evalImbalancedRelRank F w Finset.univ (nwPolyGF2 F hk hw hd) = 1 := by
  have hcard : Fintype.card (GF2Pow (2 * k) (by omega)) = 4 ^ k := by
    rw [gf2Pow_card, show 4 ^ k = 2 ^ (2 * k) by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]]
  exact nwPoly_evalImbalancedRelRank_eq_one F (GF2Pow (2 * k) (by omega)) hk hcard hw hd
    (gf2QuadNatEquiv k hk) hpos

/-! ## Section 3: Explicit Syntactic `SetMultilinFormula`, `BinSetMultilinFormula`, and DAG Bridge -/

/-- Explicit syntactic n-ary tree formula over word signature `w : WordSig d` (`const`, `var`,
`smul`, unbounded-fan-in `sum`, unbounded-fan-in `prod`). Unlike shared DAGs `SetMultilinAlgCircuit`,
distinct subtrees are never shared, so subtree sizes satisfy `∑ s_i ≤ s`. -/
inductive SetMultilinFormula (R : Type) {d : Nat} (w : WordSig d) where
  | const (c : R)
  | var (i : Fin d) (a : Fin (4 ^ (w i).natAbs))
  | smul (c : R) (S : Finset (Fin d)) (f : SetMultilinFormula R w)
  | sum (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w))
  | prod (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w))

namespace SetMultilinFormula

/-- Syntactic variable-block subset computed by a `SetMultilinFormula`. -/
@[simp] def blockSet {R : Type} {d : Nat} {w : WordSig d} : SetMultilinFormula R w → Finset (Fin d)
  | .const _ => ∅
  | .var i _ => {i}
  | .smul _ S _ => S
  | .sum S _ => S
  | .prod S _ => S

/-- Positive syntactic node count (`size ≥ 1`) of a `SetMultilinFormula` tree. -/
@[simp] def size {R : Type} {d : Nat} {w : WordSig d} : SetMultilinFormula R w → Nat
  | .const _ => 1
  | .var _ _ => 1
  | .smul _ _ f => f.size + 1
  | .sum _ fs => 1 + (fs.map size).sum
  | .prod _ fs => 1 + (fs.map size).sum

/-- Every `SetMultilinFormula` has `1 ≤ F.size`. -/
theorem one_le_size {R : Type} {d : Nat} {w : WordSig d} (F : SetMultilinFormula R w) :
    1 ≤ F.size := by
  cases F <;> simp

/-- Product-depth of a `SetMultilinFormula` (linear `smul` and `sum` nodes do not increase depth;
`prod` nodes add `1`). -/
@[simp] def prodDepth {R : Type} {d : Nat} {w : WordSig d} : SetMultilinFormula R w → Nat
  | .const _ => 0
  | .var _ _ => 0
  | .smul _ _ f => f.prodDepth
  | .sum _ fs => fs.foldr (fun f acc => max f.prodDepth acc) 0
  | .prod _ fs => fs.foldr (fun f acc => max f.prodDepth acc) 0 + 1

/-- Syntactic set-multilinearity well-formedness of a `SetMultilinFormula`:
- `smul c S f` preserves `f.blockSet = S`;
- `sum S fs` sums well-formed subformulas sharing `blockSet = S`;
- `prod S fs` multiplies well-formed subformulas with pairwise disjoint nonempty `blockSet`s
  partitioning `S`. -/
@[simp] def WellFormed {R : Type} {d : Nat} {w : WordSig d} : SetMultilinFormula R w → Prop
  | .const _ => True
  | .var _ _ => True
  | .smul _ S f => f.WellFormed ∧ f.blockSet = S
  | .sum S fs => ∀ f ∈ fs, f.WellFormed ∧ f.blockSet = S
  | .prod S fs =>
      (∀ f ∈ fs, f.WellFormed ∧ f.blockSet.Nonempty) ∧
      fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
      fs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S

/-- Formal polynomial in `MvPolynomial (WordVar w) R` evaluated by a `SetMultilinFormula`. -/
@[simp] noncomputable def eval {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → MvPolynomial (WordVar w) R
  | .const c => MvPolynomial.C c
  | .var i a => MvPolynomial.X ⟨i, a⟩
  | .smul c _ f => c • f.eval
  | .sum _ fs => (fs.map eval).sum
  | .prod _ fs => (fs.map eval).prod

/-- Rename a `SetMultilinFormula` across two word signatures with identical `natAbs`. -/
@[simp] def reword {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) :
    SetMultilinFormula R w₁ → SetMultilinFormula R w₂
  | .const c => .const c
  | .var i a => .var i (a.cast (congrArg (4 ^ ·) (h i)))
  | .smul c S f => .smul c S (f.reword h)
  | .sum S fs => .sum S (fs.map (reword h))
  | .prod S fs => .prod S (fs.map (reword h))

/-- `reword` preserves `blockSet`. -/
theorem reword_blockSet {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (F : SetMultilinFormula R w₁) :
    (F.reword h).blockSet = F.blockSet := by
  cases F <;> simp

private theorem foldr_max_congr {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) →
      xs.foldr (fun x acc => max (f x) acc) 0 =
        xs.foldr (fun x acc => max (g x) acc) 0
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.foldr_cons, h x (List.mem_cons_self),
        foldr_max_congr f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldr_max_ge_of_mem {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs →
      f x ≤ xs.foldr (fun y acc => max (f y) acc) 0
  | [], _, h => nomatch h
  | y :: xs, x, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (foldr_max_ge_of_mem f hx) (le_max_right _ _)

private theorem list_size_le_of_mem {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ≤ (xs.map f).sum
  | [], _, h => nomatch h
  | y :: xs, x, h => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hx
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (list_size_le_of_mem f hx) (Nat.le_add_left _ _)

private theorem foldr_union_congr {α β : Type} [DecidableEq β] (f g : α → Finset β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) →
      xs.foldr (fun x acc => f x ∪ acc) ∅ = xs.foldr (fun x acc => g x ∪ acc) ∅
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.foldr_cons]
      rw [h x List.mem_cons_self,
        foldr_union_congr f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem pairwise_map_iff_local {α β : Type} (g : α → β) (R : β → β → Prop) :
    ∀ (xs : List α), (xs.map g).Pairwise R ↔ xs.Pairwise (fun a b => R (g a) (g b))
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, pairwise_map_iff_local]

private theorem list_sum_map_flatMap {α β γ : Type} [AddCommMonoid γ]
    (f : α → List β) (g : β → γ) :
    ∀ xs : List α, ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum
  | [] => by simp
  | x :: xs => by simp [List.flatMap_cons, list_sum_map_flatMap]

private theorem list_nat_sum_map_flatMap_le {α β : Type} (f : α → List β) (g : β → Nat)
    (h : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, ((f x).map g).sum ≤ h x) →
      ((xs.flatMap f).map g).sum ≤ (xs.map h).sum
  | [], _ => by simp
  | x :: xs, hx => by
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 := hx x List.mem_cons_self
      have h2 := list_nat_sum_map_flatMap_le f g h xs (fun y hy => hx y (List.mem_cons_of_mem x hy))
      omega

/-- Strong structural induction principle on `SetMultilinFormula R w` ordered by `F.size`. -/
theorem strongRec {R : Type} {d : Nat} {w : WordSig d}
    {motive : SetMultilinFormula R w → Prop}
    (const : ∀ c, motive (.const c))
    (var : ∀ i a, motive (.var i a))
    (smul : ∀ c S f, motive f → motive (.smul c S f))
    (sum : ∀ S fs, (∀ f ∈ fs, motive f) → motive (.sum S fs))
    (prod : ∀ S fs, (∀ f ∈ fs, motive f) → motive (.prod S fs))
    (F : SetMultilinFormula R w) : motive F := by
  have hmain : ∀ n (G : SetMultilinFormula R w), G.size = n → motive G := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro G hG
        cases G with
        | const c => exact const c
        | var i a => exact var i a
        | smul c S f =>
            refine smul c S f (ih f.size ?_ f rfl)
            simp only [size] at hG
            omega
        | sum S fs =>
            refine sum S fs fun f hf => ih f.size ?_ f rfl
            have hle := list_size_le_of_mem size hf
            simp only [size] at hG
            omega
        | prod S fs =>
            refine prod S fs fun f hf => ih f.size ?_ f rfl
            have hle := list_size_le_of_mem size hf
            simp only [size] at hG
            omega
  exact hmain F.size F rfl

/-- `reword` preserves `size`. -/
theorem reword_size {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (F : SetMultilinFormula R w₁) :
    (F.reword h).size = F.size := by
  refine F.strongRec (motive := fun G => (G.reword h).size = G.size) ?_ ?_ ?_ ?_ ?_
  · intro c; simp
  · intro i a; simp
  · intro c S f ih; simp [ih]
  · intro S fs ih
    simp only [reword, size, List.map_map, Function.comp_def]
    congr 1
    exact congrArg List.sum (List.map_congr_left ih)
  · intro S fs ih
    simp only [reword, size, List.map_map, Function.comp_def]
    congr 1
    exact congrArg List.sum (List.map_congr_left ih)

/-- `reword` preserves `prodDepth`. -/
theorem reword_prodDepth {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (F : SetMultilinFormula R w₁) :
    (F.reword h).prodDepth = F.prodDepth := by
  refine F.strongRec (motive := fun G => (G.reword h).prodDepth = G.prodDepth) ?_ ?_ ?_ ?_ ?_
  · intro c; simp
  · intro i a; simp
  · intro c S f ih; simp [ih]
  · intro S fs ih
    simp only [reword, prodDepth, List.foldr_map]
    exact foldr_max_congr (fun f => (f.reword h).prodDepth) prodDepth fs ih
  · intro S fs ih
    simp only [reword, prodDepth, List.foldr_map]
    congr 1
    exact foldr_max_congr (fun f => (f.reword h).prodDepth) prodDepth fs ih

/-- `reword` preserves `WellFormed`. -/
theorem reword_wellFormed {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) {F : SetMultilinFormula R w₁}
    (hWF : F.WellFormed) : (F.reword h).WellFormed := by
  revert hWF
  refine F.strongRec (motive := fun G => G.WellFormed → (G.reword h).WellFormed) ?_ ?_ ?_ ?_ ?_
  · intro c _; simp
  · intro i a _; simp
  · intro c S f ih hWF
    simp only [WellFormed] at hWF
    simp only [reword, WellFormed]
    exact ⟨ih hWF.1, by rw [reword_blockSet]; exact hWF.2⟩
  · intro S fs ih hWF
    simp only [WellFormed] at hWF
    simp only [reword, WellFormed]
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨f, hf, rfl⟩
    exact ⟨ih f hf (hWF f hf).1, by rw [reword_blockSet]; exact (hWF f hf).2⟩
  · intro S fs ih hWF
    simp only [WellFormed] at hWF
    simp only [reword, WellFormed]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rw [List.mem_map] at hg
      rcases hg with ⟨f, hf, rfl⟩
      exact ⟨ih f hf (hWF.1 f hf).1, by rw [reword_blockSet]; exact (hWF.1 f hf).2⟩
    · rw [pairwise_map_iff_local]
      refine List.Pairwise.imp (fun {a b} hab => ?_) hWF.2.1
      rw [reword_blockSet, reword_blockSet]
      exact hab
    · rw [List.foldr_map]
      rw [foldr_union_congr (fun f => (f.reword h).blockSet) blockSet fs
        (fun f _ => f.reword_blockSet h)]
      exact hWF.2.2

/-- `reword` commutes with polynomial evaluation via `rewordPoly`. -/
theorem reword_eval {R : Type} [CommSemiring R] {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (F : SetMultilinFormula R w₁) :
    (F.reword h).eval = rewordPoly h F.eval := by
  refine F.strongRec (motive := fun G => (G.reword h).eval = rewordPoly h G.eval) ?_ ?_ ?_ ?_ ?_
  · intro c; simp [rewordPoly]
  · intro i a; simp [rewordPoly, wordVarCongr]
  · intro c S f ih; simp [rewordPoly, ih]
  · intro S fs ih
    simp only [reword, eval, List.map_map, Function.comp_def, rewordPoly, map_list_sum]
    exact congrArg List.sum (List.map_congr_left ih)
  · intro S fs ih
    simp only [reword, eval, List.map_map, Function.comp_def, rewordPoly, map_list_prod]
    exact congrArg List.prod (List.map_congr_left ih)

/-- Every well-formed `SetMultilinFormula` evaluates to a polynomial satisfying
`IsSetMultilinearOn w F.blockSet F.eval`. -/
theorem eval_isSetMultilinearOn {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) (hWF : F.WellFormed) :
    IsSetMultilinearOn w F.blockSet F.eval := by
  revert hWF
  refine F.strongRec
    (motive := fun G => G.WellFormed → IsSetMultilinearOn w G.blockSet G.eval)
    ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [blockSet, eval]
    exact isSetMultilinearOn_C w c
  · intro i a _
    simp only [blockSet, eval]
    exact isSetMultilinearOn_X w i a
  · intro c S f ih hWF
    simp only [WellFormed] at hWF
    simp only [blockSet, eval]
    rw [← hWF.2]
    exact isSetMultilinearOn_smul c (ih hWF.1)
  · intro S fs ih hWF
    simp only [WellFormed] at hWF
    simp only [blockSet, eval]
    have hlist : ∀ (gs : List (SetMultilinFormula R w)),
        (∀ g ∈ gs, IsSetMultilinearOn w S g.eval) →
        IsSetMultilinearOn w S (gs.map eval).sum := by
      intro gs hgs
      induction gs with
      | nil => simpa using isSetMultilinearOn_zero w S
      | cons g gs ihgs =>
          simp only [List.map_cons, List.sum_cons]
          exact isSetMultilinearOn_add (hgs g List.mem_cons_self)
            (ihgs fun x hx => hgs x (List.mem_cons_of_mem g hx))
    exact hlist fs fun f hf => by
      rw [← (hWF f hf).2]
      exact ih f hf (hWF f hf).1
  · intro S fs ih hWF
    simp only [WellFormed] at hWF
    simp only [blockSet, eval]
    have hprod : ∀ (gs : List (SetMultilinFormula R w)),
        (∀ g ∈ gs, IsSetMultilinearOn w g.blockSet g.eval) →
        gs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
        IsSetMultilinearOn w (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅) (gs.map eval).prod := by
      intro gs hgs hpw
      induction gs with
      | nil => simpa [MvPolynomial.C_1] using isSetMultilinearOn_C (R := R) w (1 : R)
      | cons g gs ihgs =>
          simp only [List.foldr_cons, List.map_cons, List.prod_cons]
          have hpw' := List.pairwise_cons.mp hpw
          have hdisj : Disjoint g.blockSet (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅) := by
            have hfold : ∀ (ls : List (SetMultilinFormula R w)),
                (∀ x ∈ ls, Disjoint g.blockSet x.blockSet) →
                Disjoint g.blockSet (ls.foldr (fun f acc => f.blockSet ∪ acc) ∅) := by
              intro ls hls
              induction ls with
              | nil => simp
              | cons y ys ihy =>
                  simp only [List.foldr_cons]
                  exact Finset.disjoint_union_right.mpr
                    ⟨hls y List.mem_cons_self,
                     ihy fun z hz => hls z (List.mem_cons_of_mem y hz)⟩
            exact hfold gs hpw'.1
          exact isSetMultilinearOn_mul hdisj (hgs g List.mem_cons_self)
            (ihgs (fun x hx => hgs x (List.mem_cons_of_mem g hx)) hpw'.2)
    rw [← hWF.2.2]
    exact hprod fs (fun f hf => ih f hf (hWF.1 f hf).1) hWF.2.1

/-- Unfold top-level linear layers (`smul` and `sum`) of a `SetMultilinFormula` into a list of
scaled non-linear subformulas `(c, g)`. -/
@[simp] def unfoldLinear {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → List (R × SetMultilinFormula R w)
  | .smul c _ f => f.unfoldLinear.map fun p => (c * p.1, p.2)
  | .sum _ fs => fs.flatMap unfoldLinear
  | g => [(1, g)]

/-- `unfoldLinear` preserves `eval` exactly as a weighted sum. -/
theorem unfoldLinear_eval {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) :
    F.eval = (F.unfoldLinear.map fun p => p.1 • p.2.eval).sum := by
  refine F.strongRec
    (motive := fun G => G.eval = (G.unfoldLinear.map fun p => p.1 • p.2.eval).sum)
    ?_ ?_ ?_ ?_ ?_
  · intro c; simp
  · intro i a; simp
  · intro c S f ih
    simp only [unfoldLinear, eval, ih, List.map_map]
    clear ih
    induction f.unfoldLinear with
    | nil => simp
    | cons p ps ihp =>
        simp only [List.map_cons, List.sum_cons, smul_add, Function.comp_apply] at ihp ⊢
        rw [mul_smul, ihp]
  · intro S fs ih
    simp only [eval, unfoldLinear]
    rw [list_sum_map_flatMap]
    exact congrArg List.sum (List.map_congr_left ih)
  · intro S fs _; simp

/-- Sum of `size`s of unfolded non-linear leaves is bounded by `F.size`. -/
theorem unfoldLinear_size_sum_le {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) :
    (F.unfoldLinear.map fun p => p.2.size).sum ≤ F.size := by
  refine F.strongRec
    (motive := fun G => (G.unfoldLinear.map fun p => p.2.size).sum ≤ G.size)
    ?_ ?_ ?_ ?_ ?_
  · intro c; simp
  · intro i a; simp
  · intro c S f ih
    simp only [unfoldLinear, size, List.map_map, Function.comp_def]
    omega
  · intro S fs ih
    simp only [unfoldLinear, size]
    have hsum := list_nat_sum_map_flatMap_le unfoldLinear (fun p => p.2.size) size fs ih
    omega
  · intro S fs _; simp

/-- Every leaf `(c, g)` produced by `unfoldLinear` from a well-formed `F` is well-formed,
has identical `blockSet`, product-depth `≤ F.prodDepth`, size `≤ F.size`, and is a `const`,
`var`, or `prod` node. -/
theorem unfoldLinear_mem_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {F : SetMultilinFormula R w} (hWF : F.WellFormed) {c : R} {g : SetMultilinFormula R w} :
    (c, g) ∈ F.unfoldLinear →
    g.WellFormed ∧ g.blockSet = F.blockSet ∧ g.prodDepth ≤ F.prodDepth ∧
      g.size ≤ F.size ∧
      match g with
      | .const _ => True
      | .var _ _ => True
      | .prod _ _ => True
      | _ => False := by
  have hmain : ∀ G : SetMultilinFormula R w,
      G.WellFormed → ∀ {c : R} {g : SetMultilinFormula R w}, (c, g) ∈ G.unfoldLinear →
      g.WellFormed ∧ g.blockSet = G.blockSet ∧ g.prodDepth ≤ G.prodDepth ∧
      g.size ≤ G.size ∧
      match g with | .const _ => True | .var _ _ => True | .prod _ _ => True | _ => False := by
    intro G
    refine G.strongRec (motive := fun G =>
        G.WellFormed → ∀ {c : R} {g : SetMultilinFormula R w}, (c, g) ∈ G.unfoldLinear →
        g.WellFormed ∧ g.blockSet = G.blockSet ∧ g.prodDepth ≤ G.prodDepth ∧
        g.size ≤ G.size ∧
        match g with | .const _ => True | .var _ _ => True | .prod _ _ => True | _ => False)
      ?_ ?_ ?_ ?_ ?_
    · intro a _ c g hmem'
      simp only [unfoldLinear, List.mem_singleton, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, rfl⟩
      exact ⟨by simp, rfl, le_rfl, le_rfl, trivial⟩
    · intro i a _ c g hmem'
      simp only [unfoldLinear, List.mem_singleton, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, rfl⟩
      exact ⟨by simp, rfl, le_rfl, le_rfl, trivial⟩
    · intro a S f ih hWF' c g hmem'
      simp only [WellFormed] at hWF'
      simp only [unfoldLinear, List.mem_map, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨⟨c', g'⟩, hmem'', _, rfl⟩
      have h := ih hWF'.1 hmem''
      refine ⟨h.1, h.2.1.trans (by simp only [blockSet]; exact hWF'.2),
        by simp only [prodDepth]; exact h.2.2.1,
        Nat.le_trans h.2.2.2.1 (by simp only [size]; omega), h.2.2.2.2⟩
    · intro S fs ih hWF' c g hmem'
      simp only [WellFormed] at hWF'
      simp only [unfoldLinear, List.mem_flatMap] at hmem'
      rcases hmem' with ⟨f, hf, hmem''⟩
      have h := ih f hf (hWF' f hf).1 hmem''
      refine ⟨h.1, h.2.1.trans (by simp only [blockSet]; exact (hWF' f hf).2),
        by simp only [prodDepth]; exact Nat.le_trans h.2.2.1 (foldr_max_ge_of_mem prodDepth hf),
        Nat.le_trans h.2.2.2.1 (Nat.le_trans (list_size_le_of_mem size hf) (by simp only [size]; omega)),
        h.2.2.2.2⟩
    · intro S fs _ hWF' c g hmem'
      simp only [unfoldLinear, List.mem_singleton, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, rfl⟩
      exact ⟨hWF', rfl, le_rfl, le_rfl, trivial⟩
  exact hmain F hWF

/-- Any well-formed `SetMultilinFormula` with `prodDepth = 0` and `2 ≤ F.blockSet.card`
has `unfoldLinear = []` and therefore evaluates to `0`. -/
theorem eval_eq_zero_of_prodDepth_zero {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {F : SetMultilinFormula R w} (hWF : F.WellFormed) (hpd : F.prodDepth = 0)
    (hcard : 2 ≤ F.blockSet.card) : F.eval = 0 := by
  have hempty : F.unfoldLinear = [] := by
    by_contra hne
    obtain ⟨⟨c, g⟩, hmem⟩ := List.exists_mem_of_ne_nil F.unfoldLinear hne
    have hspec := F.unfoldLinear_mem_spec hWF hmem
    cases g with
    | const a =>
        have hcb : (const a : SetMultilinFormula R w).blockSet = ∅ := rfl
        rw [hspec.2.1] at hcb
        rw [hcb, Finset.card_empty] at hcard
        omega
    | var i a =>
        have hcb : (var i a : SetMultilinFormula R w).blockSet = {i} := rfl
        rw [hspec.2.1] at hcb
        rw [hcb, Finset.card_singleton] at hcard
        omega
    | smul _ _ _ => exact hspec.2.2.2.2
    | sum _ _ => exact hspec.2.2.2.2
    | prod _ _ =>
        have hpd_g := hspec.2.2.1
        rw [hpd] at hpd_g
        simp at hpd_g
  rw [F.unfoldLinear_eval, hempty, List.map_nil, List.sum_nil]

/-- Local gate-list well-formedness predicate matching `SetMultilinAlgCircuit.WellFormed`. -/
private def localGatesWF {R : Type} {d : Nat} {w : WordSig d}
    (gs : List (SetMultilinGate R w)) : Prop :=
  ∀ i (hi : i < gs.length), (gs[i]'hi).WellFormed ⟨gs, 0⟩ i

private theorem sm_append_one {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {gs : List (SetMultilinGate R w)} (hWF : localGatesWF gs)
    (g : SetMultilinGate R w) (hg : g.WellFormed ⟨gs, 0⟩ gs.length) :
    let gs' := gs ++ [g]
    localGatesWF gs' ∧
    (∀ i < gs.length,
      (SetMultilinAlgCircuit.mk gs' 0).wireSet i = (SetMultilinAlgCircuit.mk gs 0).wireSet i ∧
      (SetMultilinAlgCircuit.mk gs' 0).evalWire i = (SetMultilinAlgCircuit.mk gs 0).evalWire i ∧
      (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth i =
        (SetMultilinAlgCircuit.mk gs 0).wireProdDepth i) ∧
    (SetMultilinAlgCircuit.mk gs' 0).wireSet gs.length = g.blockSet ∧
    (SetMultilinAlgCircuit.mk gs' 0).evalWire gs.length =
      evalSetMultilinGate (SetMultilinAlgCircuit.mk gs 0).wireVals g ∧
    (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth gs.length =
      setMultilinGateProdDepth (SetMultilinAlgCircuit.mk gs 0).wireProdDepths g := by
  intro gs'
  have hrev : gs'.reverse = g :: gs.reverse := by simp [gs']
  have hlen_v : (evalSetMultilinPrefix gs.reverse).length = gs.length := by
    rw [evalSetMultilinPrefix_length, List.length_reverse]
  have hlen_p : (setMultilinProdDepthPrefix gs.reverse).length = gs.length := by
    rw [setMultilinProdDepthPrefix_length, List.length_reverse]
  have hpres : ∀ i < gs.length,
      (SetMultilinAlgCircuit.mk gs' 0).wireSet i = (SetMultilinAlgCircuit.mk gs 0).wireSet i ∧
      (SetMultilinAlgCircuit.mk gs' 0).evalWire i = (SetMultilinAlgCircuit.mk gs 0).evalWire i ∧
      (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth i =
        (SetMultilinAlgCircuit.mk gs 0).wireProdDepth i := fun i hi => by
    refine ⟨by simp [gs', SetMultilinAlgCircuit.wireSet, List.getElem?_append_left hi], ?_, ?_⟩
    · simp only [SetMultilinAlgCircuit.evalWire, SetMultilinAlgCircuit.wireVals, hrev,
        evalSetMultilinPrefix]
      exact polyAt_append_left _ _ (by omega)
    · simp only [SetMultilinAlgCircuit.wireProdDepth, SetMultilinAlgCircuit.wireProdDepths, hrev,
        setMultilinProdDepthPrefix]
      exact natAt_append_left _ _ (by omega)
  have hWF_gt : ∀ (k : Nat), k ≤ gs.length → ∀ gt : SetMultilinGate R w,
      gt.WellFormed ⟨gs, 0⟩ k → gt.WellFormed ⟨gs', 0⟩ k := fun k hk gt hgt => by
    cases gt with
    | const _ => trivial
    | var _ _ => trivial
    | smul c S j => exact ⟨hgt.1, by rw [(hpres j (by have := hgt.1; omega)).1]; exact hgt.2⟩
    | sum S ins =>
        intro j hj
        exact ⟨(hgt j hj).1, by rw [(hpres j (by have := (hgt j hj).1; omega)).1]; exact (hgt j hj).2⟩
    | prod S ins =>
        have hws_eq : ∀ j ∈ ins, (SetMultilinAlgCircuit.mk gs' 0).wireSet j =
            (SetMultilinAlgCircuit.mk gs 0).wireSet j := fun j hj =>
          (hpres j (by have := (hgt.1 j hj).1; omega)).1
        refine ⟨fun j hj => ⟨(hgt.1 j hj).1, by rw [hws_eq j hj]; exact (hgt.1 j hj).2⟩,
          List.Pairwise.imp_of_mem
            (fun {a b} ha hb hab => by rw [hws_eq a ha, hws_eq b hb]; exact hab) hgt.2.1, ?_⟩
        rw [foldr_union_congr _ _ ins hws_eq, hgt.2.2]
  refine ⟨fun i hi => ?_, hpres, by simp [gs', SetMultilinAlgCircuit.wireSet], ?_, ?_⟩
  · by_cases hilt : i < gs.length
    · rw [List.getElem_append_left hilt]; exact hWF_gt i (Nat.le_of_lt hilt) _ (hWF i hilt)
    · have hi_eq : i = gs.length := by simp [gs'] at hi; omega
      subst hi_eq; rw [show gs'[gs.length]'hi = g by simp [gs']]; exact hWF_gt gs.length le_rfl g hg
  · simp only [SetMultilinAlgCircuit.evalWire, SetMultilinAlgCircuit.wireVals, hrev,
      evalSetMultilinPrefix]
    simp [polyAt, hlen_v]
  · simp only [SetMultilinAlgCircuit.wireProdDepth, SetMultilinAlgCircuit.wireProdDepths, hrev,
      setMultilinProdDepthPrefix]
    simp [natAt, hlen_p]

/-- Helper compilation step producing `F.size` gates for `F : SetMultilinFormula R w`. -/
def compileAux {R : Type} {d : Nat} {w : WordSig d} :
    List (SetMultilinGate R w) → SetMultilinFormula R w → List (SetMultilinGate R w) × Nat
  | gs, .const c => (gs ++ [.const c], gs.length)
  | gs, .var i a => (gs ++ [.var i a], gs.length)
  | gs, .smul c S f =>
      let (gs1, w1) := compileAux gs f
      (gs1 ++ [.smul c S w1], gs1.length)
  | gs, .sum S fs =>
      let (gs1, ws) := compileListAux gs fs
      (gs1 ++ [.sum S ws], gs1.length)
  | gs, .prod S fs =>
      let (gs1, ws) := compileListAux gs fs
      (gs1 ++ [.prod S ws], gs1.length)
where
  -- Helper compiling a list of subformulas sequentially into a gate prefix and output wires.
  compileListAux :
      List (SetMultilinGate R w) → List (SetMultilinFormula R w) →
        List (SetMultilinGate R w) × List Nat
  | gs, [] => (gs, [])
  | gs, f :: fs =>
      let (gs1, w1) := compileAux gs f
      let (gs2, ws) := compileListAux gs1 fs
      (gs2, w1 :: ws)

private theorem compileListAux_append_len_of {R : Type} {d : Nat} {w : WordSig d}
    (ls : List (SetMultilinFormula R w))
    (hstep : ∀ f ∈ ls, ∀ (gs0 : List (SetMultilinGate R w)),
      ∃ ex : List (SetMultilinGate R w),
        (compileAux gs0 f).1 = gs0 ++ ex ∧ ex.length = f.size)
    (gs0 : List (SetMultilinGate R w)) :
    ∃ ex : List (SetMultilinGate R w),
      (compileAux.compileListAux gs0 ls).1 = gs0 ++ ex ∧ ex.length = (ls.map size).sum := by
  induction ls generalizing gs0 with
  | nil => exact ⟨[], by simp [compileAux.compileListAux], by simp⟩
  | cons x xs ih =>
      obtain ⟨ex1, h1, hlen1⟩ := hstep x List.mem_cons_self gs0
      obtain ⟨ex2, h2, hlen2⟩ :=
        ih (fun y hy => hstep y (List.mem_cons_of_mem x hy)) (compileAux gs0 x).1
      refine ⟨ex1 ++ ex2, ?_, ?_⟩
      · rw [compileAux.compileListAux, h2, h1, List.append_assoc]
      · simp [hlen1, hlen2]

private theorem compileAux_append_len {R : Type} {d : Nat} {w : WordSig d}
    (gs : List (SetMultilinGate R w)) (F : SetMultilinFormula R w) :
    ∃ ex : List (SetMultilinGate R w),
      (compileAux gs F).1 = gs ++ ex ∧ ex.length = F.size ∧
      (compileAux gs F).2 = gs.length + F.size - 1 := by
  have hmain : ∀ G : SetMultilinFormula R w, ∀ gs0 : List (SetMultilinGate R w),
      ∃ ex : List (SetMultilinGate R w),
        (compileAux gs0 G).1 = gs0 ++ ex ∧ ex.length = G.size ∧
        (compileAux gs0 G).2 = gs0.length + G.size - 1 := by
    intro G
    refine G.strongRec (motive := fun G => ∀ gs0 : List (SetMultilinGate R w),
        ∃ ex : List (SetMultilinGate R w),
          (compileAux gs0 G).1 = gs0 ++ ex ∧ ex.length = G.size ∧
          (compileAux gs0 G).2 = gs0.length + G.size - 1)
      ?_ ?_ ?_ ?_ ?_
    · intro c gs0; exact ⟨[.const c], by simp [compileAux], by simp [size], by simp [compileAux, size]⟩
    · intro i a gs0; exact ⟨[.var i a], by simp [compileAux], by simp [size], by simp [compileAux, size]⟩
    · intro c S f ih gs0
      obtain ⟨ex1, h1, hlen1, _⟩ := ih gs0
      refine ⟨ex1 ++ [.smul c S (compileAux gs0 f).2], ?_, ?_, ?_⟩
      · simp [compileAux, h1, List.append_assoc]
      · simp [size, hlen1]
      · simp [compileAux, h1, size, hlen1]
    · intro S fs ih gs0
      obtain ⟨ex1, h1, hlen1⟩ := compileListAux_append_len_of fs
        (fun f hf gs1 => let ⟨ex, hx, hl, _⟩ := ih f hf gs1; ⟨ex, hx, hl⟩) gs0
      refine ⟨ex1 ++ [.sum S (compileAux.compileListAux gs0 fs).2], ?_, ?_, ?_⟩
      · simp [compileAux, h1, List.append_assoc]
      · simp [size, hlen1]; omega
      · simp [compileAux, h1, size, hlen1]; omega
    · intro S fs ih gs0
      obtain ⟨ex1, h1, hlen1⟩ := compileListAux_append_len_of fs
        (fun f hf gs1 => let ⟨ex, hx, hl, _⟩ := ih f hf gs1; ⟨ex, hx, hl⟩) gs0
      refine ⟨ex1 ++ [.prod S (compileAux.compileListAux gs0 fs).2], ?_, ?_, ?_⟩
      · simp [compileAux, h1, List.append_assoc]
      · simp [size, hlen1]; omega
      · simp [compileAux, h1, size, hlen1]; omega
  exact hmain F gs

private theorem listMax_eq_foldr (xs : List Nat) :
    listMax xs = xs.foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listMax, ih]

private def CompilePost {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (gs : List (SetMultilinGate R w)) (F : SetMultilinFormula R w) : Prop :=
  let gs' := (compileAux gs F).1
  let out := (compileAux gs F).2
  localGatesWF gs' ∧ gs.length ≤ gs'.length ∧ out < gs'.length ∧
  (∀ i < gs.length,
    (SetMultilinAlgCircuit.mk gs' 0).wireSet i = (SetMultilinAlgCircuit.mk gs 0).wireSet i ∧
    (SetMultilinAlgCircuit.mk gs' 0).evalWire i = (SetMultilinAlgCircuit.mk gs 0).evalWire i ∧
    (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth i =
      (SetMultilinAlgCircuit.mk gs 0).wireProdDepth i) ∧
  (SetMultilinAlgCircuit.mk gs' 0).wireSet out = F.blockSet ∧
  (SetMultilinAlgCircuit.mk gs' 0).evalWire out = F.eval ∧
  (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth out = F.prodDepth

private theorem compileListAux_spec_of {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    ∀ (fs : List (SetMultilinFormula R w)),
      (∀ f ∈ fs, f.WellFormed → ∀ gs0, localGatesWF gs0 → CompilePost gs0 f) →
      (∀ f ∈ fs, f.WellFormed) →
      ∀ (gs0 : List (SetMultilinGate R w)), localGatesWF gs0 →
      let res := compileAux.compileListAux gs0 fs
      localGatesWF res.1 ∧ gs0.length ≤ res.1.length ∧
      (∀ i < gs0.length,
        (SetMultilinAlgCircuit.mk res.1 0).wireSet i =
          (SetMultilinAlgCircuit.mk gs0 0).wireSet i ∧
        (SetMultilinAlgCircuit.mk res.1 0).evalWire i =
          (SetMultilinAlgCircuit.mk gs0 0).evalWire i ∧
        (SetMultilinAlgCircuit.mk res.1 0).wireProdDepth i =
          (SetMultilinAlgCircuit.mk gs0 0).wireProdDepth i) ∧
      res.2.length = fs.length ∧
      (∀ k (hk : k < fs.length) (hk2 : k < res.2.length),
        let w_k := res.2[k]'hk2
        let f_k := fs[k]'hk
        w_k < res.1.length ∧
        (SetMultilinAlgCircuit.mk res.1 0).wireSet w_k = f_k.blockSet ∧
        (SetMultilinAlgCircuit.mk res.1 0).evalWire w_k = f_k.eval ∧
        (SetMultilinAlgCircuit.mk res.1 0).wireProdDepth w_k = f_k.prodDepth)
  | [], _, _, gs0, hWF0 =>
      ⟨hWF0, le_rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, fun k hk => nomatch hk⟩
  | f :: fs, ih, hcons, gs0, hWF0 => by
      obtain ⟨hWF1, hle1, hlt1, hpres1, hws1, hev1, hpd1⟩ :=
        ih f List.mem_cons_self (hcons f List.mem_cons_self) gs0 hWF0
      obtain ⟨hWF2, hle2, hpres2, hlen2, hmem2⟩ :=
        compileListAux_spec_of fs
          (fun x hx => ih x (List.mem_cons_of_mem f hx))
          (fun x hx => hcons x (List.mem_cons_of_mem f hx))
          (compileAux gs0 f).1 hWF1
      refine ⟨hWF2, Nat.le_trans hle1 hle2, ?_, by simp [compileAux.compileListAux, hlen2], ?_⟩
      · intro i hi
        have hA := hpres2 i (by omega)
        have hB := hpres1 i hi
        exact ⟨hA.1.trans hB.1, hA.2.1.trans hB.2.1, hA.2.2.trans hB.2.2⟩
      · intro k hk hk2
        cases k with
        | zero =>
            simp only [compileAux.compileListAux, List.getElem_cons_zero] at *
            have hA := hpres2 (compileAux gs0 f).2 hlt1
            refine ⟨Nat.lt_of_lt_of_le hlt1 hle2, hA.1.trans hws1, hA.2.1.trans hev1, hA.2.2.trans hpd1⟩
        | succ k =>
            exact hmem2 k (Nat.lt_of_succ_lt_succ hk)
              (Nat.lt_of_succ_lt_succ (by simpa [compileAux.compileListAux] using hk2))

private theorem compileAux_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (gs : List (SetMultilinGate R w)) (hWF : localGatesWF gs)
    (F : SetMultilinFormula R w) (hF : F.WellFormed) :
    CompilePost gs F := by
  have hmain : ∀ G : SetMultilinFormula R w,
      G.WellFormed → ∀ gs0, localGatesWF gs0 → CompilePost gs0 G := by
    intro G
    refine G.strongRec
      (motive := fun G => G.WellFormed → ∀ gs0, localGatesWF gs0 → CompilePost gs0 G)
      ?_ ?_ ?_ ?_ ?_
    · intro c _ gs0 hWF0
      have h1 := sm_append_one hWF0 (.const c) trivial
      refine ⟨h1.1, by simp [compileAux], by simp [compileAux], h1.2.1, h1.2.2.1, ?_, ?_⟩
      · simpa [compileAux, evalSetMultilinGate, eval] using h1.2.2.2.1
      · simpa [compileAux, setMultilinGateProdDepth, prodDepth] using h1.2.2.2.2
    · intro i a _ gs0 hWF0
      have h1 := sm_append_one hWF0 (.var i a) trivial
      refine ⟨h1.1, by simp [compileAux], by simp [compileAux], h1.2.1, h1.2.2.1, ?_, ?_⟩
      · simpa [compileAux, evalSetMultilinGate, eval] using h1.2.2.2.1
      · simpa [compileAux, setMultilinGateProdDepth, prodDepth] using h1.2.2.2.2
    · intro c S f ih hsm gs0 hWF0
      simp only [WellFormed] at hsm
      obtain ⟨hWF1, hle1, hlt1, hpres1, hws1, hev1, hpd1⟩ := ih hsm.1 gs0 hWF0
      set gs1 := (compileAux gs0 f).1
      set w1 := (compileAux gs0 f).2
      have hg : (SetMultilinGate.smul c S w1 : SetMultilinGate R w).WellFormed ⟨gs1, 0⟩
          gs1.length := ⟨hlt1, hws1.trans hsm.2⟩
      have h1 := sm_append_one hWF1 (.smul c S w1) hg
      refine ⟨h1.1, by simp only [compileAux, List.length_append]; exact Nat.le_trans hle1 (Nat.le_add_right _ _),
        by simp [compileAux], ?_, h1.2.2.1, ?_, ?_⟩
      · intro i hi
        have hA := h1.2.1 i (by omega)
        have hB := hpres1 i hi
        exact ⟨hA.1.trans hB.1, hA.2.1.trans hB.2.1, hA.2.2.trans hB.2.2⟩
      · simp only [compileAux]
        rw [h1.2.2.2.1]
        simpa [evalSetMultilinGate, SetMultilinAlgCircuit.evalWire, eval] using
          congrArg (c • ·) hev1
      · simp only [compileAux]
        rw [h1.2.2.2.2]
        simpa [setMultilinGateProdDepth, SetMultilinAlgCircuit.wireProdDepth, prodDepth] using hpd1
    · intro S fs ih hsum gs0 hWF0
      simp only [WellFormed] at hsum
      obtain ⟨hWF1, hle1, hpres1, hlen1, hmem1⟩ :=
        compileListAux_spec_of fs ih (fun f hf => (hsum f hf).1) gs0 hWF0
      set gs1 := (compileAux.compileListAux gs0 fs).1
      set ws := (compileAux.compileListAux gs0 fs).2
      have hg : (SetMultilinGate.sum S ws : SetMultilinGate R w).WellFormed ⟨gs1, 0⟩
          gs1.length := by
        intro j hj
        obtain ⟨k, hk2, hjk⟩ := List.getElem_of_mem hj
        have hk' : k < fs.length := by omega
        have hm := hmem1 k hk' hk2
        have heq := congrArg id hjk
        subst heq
        exact ⟨hm.1, hm.2.1.trans (hsum (fs[k]'hk') (List.getElem_mem hk')).2⟩
      have h1 := sm_append_one hWF1 (.sum S ws) hg
      refine ⟨h1.1, by simp only [compileAux, List.length_append]; exact Nat.le_trans hle1 (Nat.le_add_right _ _),
        by simp [compileAux], ?_, h1.2.2.1, ?_, ?_⟩
      · intro i hi
        have hA := h1.2.1 i (by omega)
        have hB := hpres1 i hi
        exact ⟨hA.1.trans hB.1, hA.2.1.trans hB.2.1, hA.2.2.trans hB.2.2⟩
      · simp only [compileAux]
        rw [h1.2.2.2.1]
        simp only [evalSetMultilinGate, eval]
        congr 1
        refine List.ext_getElem (by simp [hlen1]) fun k hk1 hk2 => ?_
        simp only [List.getElem_map]
        have hk' : k < fs.length := by simpa using hk2
        exact (hmem1 k hk' (by rw [hlen1]; exact hk')).2.2.1
      · simp only [compileAux]
        rw [h1.2.2.2.2]
        simp only [setMultilinGateProdDepth, prodDepth, listMax_eq_foldr]
        have hmap : ws.map (natAt (SetMultilinAlgCircuit.mk gs1 0).wireProdDepths) =
            fs.map prodDepth := by
          refine List.ext_getElem (by simp [hlen1]) fun k hk1 hk2 => ?_
          simp only [List.getElem_map]
          have hk' : k < fs.length := by simpa using hk2
          exact (hmem1 k hk' (by rw [hlen1]; exact hk')).2.2.2
        rw [hmap, List.foldr_map]
    · intro S fs ih hprod gs0 hWF0
      simp only [WellFormed] at hprod
      obtain ⟨hWF1, hle1, hpres1, hlen1, hmem1⟩ :=
        compileListAux_spec_of fs ih (fun f hf => (hprod.1 f hf).1) gs0 hWF0
      set gs1 := (compileAux.compileListAux gs0 fs).1
      set ws := (compileAux.compileListAux gs0 fs).2
      have hpw : ws.Pairwise (fun a b => Disjoint
          ((SetMultilinAlgCircuit.mk gs1 0).wireSet a)
          ((SetMultilinAlgCircuit.mk gs1 0).wireSet b)) := by
        have hpw_idx : ∀ (ls : List (SetMultilinFormula R w)) (ws0 : List Nat),
            ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
            ws0.length = ls.length →
            (∀ k (hk : k < ls.length) (hk2 : k < ws0.length),
              (SetMultilinAlgCircuit.mk gs1 0).wireSet (ws0[k]'hk2) =
                (ls[k]'hk).blockSet) →
            ws0.Pairwise (fun a b => Disjoint
              ((SetMultilinAlgCircuit.mk gs1 0).wireSet a)
              ((SetMultilinAlgCircuit.mk gs1 0).wireSet b)) := by
          intro ls
          induction ls with
          | nil =>
              intro ws0 _ hlen _; cases ws0 <;> simp_all
          | cons x xs ihx =>
              intro ws0 hpw0 hlen0 hws0
              cases ws0 with
              | nil => simp at hlen0
              | cons y ys =>
                  have hpw_x := List.pairwise_cons.mp hpw0
                  have hlen_ys : ys.length = xs.length := by simpa using hlen0
                  refine List.pairwise_cons.mpr ⟨?_, ihx ys hpw_x.2 hlen_ys ?_⟩
                  · intro b hb
                    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
                    have hk_xs : k < xs.length := hlen_ys ▸ hk
                    have hk1 : k + 1 < (x :: xs).length := Nat.succ_lt_succ hk_xs
                    have hk2 : k + 1 < (y :: ys).length := Nat.succ_lt_succ hk
                    have hy0 := hws0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                    have hbk := hws0 (k + 1) hk1 hk2
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hy0 hbk
                    rw [hy0, hbk]
                    exact hpw_x.1 (xs[k]'hk_xs) (List.getElem_mem hk_xs)
                  · intro k hk hk2
                    exact hws0 (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk2)
        exact hpw_idx fs ws hprod.2.1 hlen1 fun k hk hk2 => (hmem1 k hk hk2).2.1
      have hfold : ws.foldr (fun j acc =>
          (SetMultilinAlgCircuit.mk gs1 0).wireSet j ∪ acc) ∅ = S := by
        have hmap : ws.map (SetMultilinAlgCircuit.mk gs1 0).wireSet =
            fs.map blockSet := by
          refine List.ext_getElem (by simp [hlen1]) fun k hk1 hk2 => ?_
          simp only [List.getElem_map]
          have hk' : k < fs.length := by simpa using hk2
          exact (hmem1 k hk' (by rw [hlen1]; exact hk')).2.1
        have hfold_map : ∀ {α β : Type} [DecidableEq β] (g : α → Finset β) (l : List α),
            l.foldr (fun j acc => g j ∪ acc) ∅ =
              (l.map g).foldr (fun s acc => s ∪ acc) ∅ := by
          intro α β _ g l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
        rw [hfold_map (SetMultilinAlgCircuit.mk gs1 0).wireSet ws, hmap, ← hfold_map blockSet fs]
        exact hprod.2.2
      have hg : (SetMultilinGate.prod S ws : SetMultilinGate R w).WellFormed ⟨gs1, 0⟩
          gs1.length := by
        refine ⟨fun j hj => ?_, hpw, hfold⟩
        obtain ⟨k, hk2, rfl⟩ := List.getElem_of_mem hj
        have hk' : k < fs.length := by omega
        have hm := hmem1 k hk' hk2
        exact ⟨hm.1, by rw [hm.2.1]; exact (hprod.1 (fs[k]'hk') (List.getElem_mem hk')).2⟩
      have h1 := sm_append_one hWF1 (.prod S ws) hg
      refine ⟨h1.1, by simp only [compileAux, List.length_append]; exact Nat.le_trans hle1 (Nat.le_add_right _ _),
        by simp [compileAux], ?_, h1.2.2.1, ?_, ?_⟩
      · intro i hi
        have hA := h1.2.1 i (by omega)
        have hB := hpres1 i hi
        exact ⟨hA.1.trans hB.1, hA.2.1.trans hB.2.1, hA.2.2.trans hB.2.2⟩
      · simp only [compileAux]
        rw [h1.2.2.2.1]
        simp only [evalSetMultilinGate, eval]
        congr 1
        refine List.ext_getElem (by simp [hlen1]) fun k hk1 hk2 => ?_
        simp only [List.getElem_map]
        have hk' : k < fs.length := by simpa using hk2
        exact (hmem1 k hk' (by rw [hlen1]; exact hk')).2.2.1
      · simp only [compileAux]
        rw [h1.2.2.2.2]
        simp only [setMultilinGateProdDepth, prodDepth, listMax_eq_foldr]
        congr 1
        have hmap : ws.map (natAt (SetMultilinAlgCircuit.mk gs1 0).wireProdDepths) =
            fs.map prodDepth := by
          refine List.ext_getElem (by simp [hlen1]) fun k hk1 hk2 => ?_
          simp only [List.getElem_map]
          have hk' : k < fs.length := by simpa using hk2
          exact (hmem1 k hk' (by rw [hlen1]; exact hk')).2.2.2
        rw [hmap, List.foldr_map]
  exact hmain F hF gs hWF

/-- Compile a `SetMultilinFormula R w` into a `SetMultilinAlgCircuit R w` with exact gate count
`gates.length = F.size`. -/
def toAlgCircuit {R : Type} {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) : SetMultilinAlgCircuit R w :=
  let res := compileAux [] F
  ⟨res.1, res.2⟩

/-- `F.toAlgCircuit.size = F.size + 1` (gate list length equals `F.size`). -/
theorem toAlgCircuit_size {R : Type} {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) :
    F.toAlgCircuit.gates.length = F.size ∧ F.toAlgCircuit.size = F.size + 1 := by
  obtain ⟨ex, h1, hlen, _⟩ := compileAux_append_len [] F
  have hgl : F.toAlgCircuit.gates.length = F.size := by
    simp [toAlgCircuit, h1, hlen]
  exact ⟨hgl, by simp [SetMultilinAlgCircuit.size, hgl]⟩

/-- Compilation of any well-formed `SetMultilinFormula` produces a well-formed
`SetMultilinAlgCircuit` computing the exact same polynomial with identical `blockSet` and
`prodDepth`. -/
theorem toAlgCircuit_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) (hWF : F.WellFormed) :
    F.toAlgCircuit.WellFormed ∧
    F.toAlgCircuit.wireSet F.toAlgCircuit.out = F.blockSet ∧
    F.toAlgCircuit.eval = F.eval ∧
    F.toAlgCircuit.prodDepth = F.prodDepth := by
  have h := compileAux_spec ([] : List (SetMultilinGate R w)) (fun _ hi => nomatch hi) F hWF
  have hlen : (compileAux [] F).1.length = F.size := by
    obtain ⟨ex, heq, hex, _⟩ := compileAux_append_len [] F
    simpa [heq] using hex
  have hpos : 0 < F.size := F.one_le_size
  have hout : (compileAux [] F).2 < (compileAux [] F).1.length := h.2.2.1
  have hWF_circ : F.toAlgCircuit.WellFormed := ⟨h.1, Or.inr hout⟩
  refine ⟨hWF_circ, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end SetMultilinFormula

/-! ### DAG-to-Formula Unfolding and Tree-Circuit Size Preservation -/

/-- Child wire indices of a single `SetMultilinGate`. -/
def setMultilinGateChildren {R : Type} {d : Nat} {w : WordSig d} :
    SetMultilinGate R w → List Nat
  | .const _ => []
  | .var _ _ => []
  | .smul _ _ j => [j]
  | .sum _ js => js
  | .prod _ js => js

/-- Fuel-bounded recursive unfolding of wire `idx` of a `SetMultilinAlgCircuit` into an explicit
syntactic tree `SetMultilinFormula R w`. -/
def algUnfoldAt {R : Type} [Zero R] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : Nat → Nat → SetMultilinFormula R w
  | 0, _ => .const 0
  | fuel + 1, idx =>
      match C.gates[idx]? with
      | some (.const c) => .const c
      | some (.var i a) => .var i a
      | some (.smul c S j) => .smul c S (algUnfoldAt C fuel j)
      | some (.sum S js) => .sum S (js.map (algUnfoldAt C fuel))
      | some (.prod S js) => .prod S (js.map (algUnfoldAt C fuel))
      | none => .const 0

/-- Output tree unfolding of a `SetMultilinAlgCircuit`. -/
def algUnfoldFormula {R : Type} [Zero R] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : SetMultilinFormula R w :=
  if C.gates.length = 0 then .const 0 else algUnfoldAt C C.gates.length C.out

/-- Maximum fan-in across all gates of `C`. -/
def algMaxFanin {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : Nat :=
  C.gates.foldr (fun g acc => max (setMultilinGateChildren g).length acc) 1

private theorem length_children_le_algMaxFanin {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) {g : SetMultilinGate R w} (hg : g ∈ C.gates) :
    (setMultilinGateChildren g).length ≤ algMaxFanin C := by
  unfold algMaxFanin
  generalize C.gates = gs at hg ⊢
  induction gs with
  | nil => nomatch hg
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hg with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)

private theorem one_le_algMaxFanin {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : 1 ≤ algMaxFanin C := by
  unfold algMaxFanin
  generalize C.gates = gs
  induction gs with
  | nil => simp
  | cons _ _ ih => simp only [List.foldr_cons]; exact le_trans ih (le_max_right _ _)

/-- Reachable wire index finset of wire `idx` within `fuel` steps. -/
def algWireReach {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : Nat → Nat → Finset Nat
  | 0, _ => ∅
  | fuel + 1, idx =>
      match C.gates[idx]? with
      | some g =>
          insert idx ((setMultilinGateChildren g).foldr (fun j acc => algWireReach C fuel j ∪ acc) ∅)
      | none => ∅

private theorem algWireReach_le {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    ∀ (fuel idx : Nat), idx < C.gates.length → ∀ u ∈ algWireReach C fuel idx, u ≤ idx
  | 0, _, _, u, hu => by simp [algWireReach] at hu
  | fuel + 1, idx, hidx, u, hu => by
      simp only [algWireReach, List.getElem?_eq_getElem hidx, Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · exact le_rfl
      · have hgate := hWF.1 idx hidx
        have hfold : ∀ (js : List Nat), (∀ j ∈ js, j < idx) →
            ∀ v ∈ js.foldr (fun j acc => algWireReach C fuel j ∪ acc) ∅, v < idx := by
          intro js hjs v hv
          induction js with
          | nil => simp at hv
          | cons j js ih =>
              simp only [List.foldr_cons, Finset.mem_union] at hv
              rcases hv with hvj | hvjs
              · have hj := hjs j List.mem_cons_self
                exact Nat.lt_of_le_of_lt
                  (algWireReach_le C hWF fuel j (Nat.lt_trans hj hidx) v hvj) hj
              · exact ih (fun x hx => hjs x (List.mem_cons_of_mem j hx)) hvjs
        have hjs : ∀ j ∈ setMultilinGateChildren (C.gates[idx]'hidx), j < idx := by
          intro j hj
          cases hg : C.gates[idx]'hidx with
          | const _ => simp [hg, setMultilinGateChildren] at hj
          | var _ _ => simp [hg, setMultilinGateChildren] at hj
          | smul c S u0 =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren, List.mem_singleton] at hj
              subst hj; exact hgate.1
          | sum S js =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren] at hj
              exact (hgate j hj).1
          | prod S js =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren] at hj
              exact (hgate.1 j hj).1
        exact Nat.le_of_lt (hfold _ hjs u hu')

private theorem algWireReach_subset_range {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    ∀ (fuel idx : Nat), idx < C.gates.length → algWireReach C fuel idx ⊆ Finset.range C.gates.length := by
  intro fuel idx hidx u hu
  rw [Finset.mem_range]
  exact Nat.lt_of_le_of_lt (algWireReach_le C hWF fuel idx hidx u hu) hidx

/-- Tree-like DAG condition: no gate multiplies or sums two child wires whose reachable
sub-DAGs overlap. Under this hypothesis, unfolding preserves `size ≤ C.gates.length ≤ C.size`. -/
def AlgIsTreeDAG {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : Prop :=
  ∀ i (hi : i < C.gates.length),
    (setMultilinGateChildren (C.gates[i]'hi)).Pairwise
      (fun a b => Disjoint (algWireReach C C.gates.length a) (algWireReach C C.gates.length b))

private theorem algWireReach_mono {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    ∀ (fuel : Nat) (idx : Nat), idx < C.gates.length → idx < fuel →
      algWireReach C fuel idx = algWireReach C C.gates.length idx := by
  intro fuel idx hidx hif
  induction idx using Nat.strongRecOn generalizing fuel with
  | ind idx ih_idx =>
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C.gates.length ≠ 0)
      rw [hm]
      simp only [algWireReach, List.getElem?_eq_getElem hidx]
      congr 1
      have hgate := hWF.1 idx hidx
      have hchild : ∀ j ∈ setMultilinGateChildren (C.gates[idx]'hidx),
          algWireReach C f j = algWireReach C m j := by
        intro j hj
        have hji : j < idx := by
          cases hg : C.gates[idx]'hidx with
          | const _ => simp [hg, setMultilinGateChildren] at hj
          | var _ _ => simp [hg, setMultilinGateChildren] at hj
          | smul _ _ u0 =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren, List.mem_singleton] at hj
              subst hj; exact hgate.1
          | sum _ js =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren] at hj
              exact (hgate j hj).1
          | prod _ js =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren] at hj
              exact (hgate.1 j hj).1
        have h1 := ih_idx j hji f (Nat.lt_trans hji hidx) (by omega)
        have h2 := ih_idx j hji m (Nat.lt_trans hji hidx) (by omega)
        rw [h1, h2]
      generalize setMultilinGateChildren (C.gates[idx]'hidx) = ch at hchild ⊢
      induction ch with
      | nil => rfl
      | cons j js ihjs =>
          simp only [List.foldr_cons]
          rw [hchild j List.mem_cons_self,
            ihjs (fun x hx => hchild x (List.mem_cons_of_mem j hx))]

/-- Unfolding a well-formed `SetMultilinAlgCircuit` preserves well-formedness, `blockSet`, `eval`,
and `prodDepth`, with general exponential depth bound `(algMaxFanin C + 1) ^ C.gates.length` and
linear tree bound `(algUnfoldFormula C).size ≤ C.gates.length` whenever `AlgIsTreeDAG C`. -/
theorem algUnfoldAt_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    ∀ (fuel idx : Nat), idx < C.gates.length → idx < fuel →
      let F := algUnfoldAt C fuel idx
      F.WellFormed ∧
      F.blockSet = C.wireSet idx ∧
      F.eval = C.evalWire idx ∧
      F.prodDepth = C.wireProdDepth idx ∧
      F.size ≤ (algMaxFanin C + 1) ^ fuel := by
  intro fuel
  induction fuel with
  | zero => intro idx _ hlt; omega
  | succ fuel ih =>
      intro idx hidx hlt
      have hgate := hWF.1 idx hidx
      have heval_gate : C.evalWire idx =
          evalSetMultilinGate C.wireVals (C.gates[idx]'hidx) :=
        C.evalWire_eq_gate hWF hidx
      have hpd_gate : C.wireProdDepth idx =
          setMultilinGateProdDepth C.wireProdDepths (C.gates[idx]'hidx) :=
        C.wireProdDepth_eq_gate hWF hidx
      have hws_idx : C.wireSet idx = (C.gates[idx]'hidx).blockSet := by
        simp [SetMultilinAlgCircuit.wireSet, List.getElem?_eq_getElem hidx]
      have hpow_ge : 1 ≤ (algMaxFanin C + 1) ^ (fuel + 1) :=
        Nat.one_le_pow _ _ (by omega)
      cases hg : C.gates[idx]'hidx with
      | const c =>
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.WellFormed, SetMultilinFormula.blockSet,
            SetMultilinFormula.eval, SetMultilinFormula.prodDepth, SetMultilinFormula.size]
          refine ⟨trivial, by rw [hws_idx, hg]; rfl, ?_, ?_, hpow_ge⟩
          · rw [heval_gate, hg]; rfl
          · rw [hpd_gate, hg]; rfl
      | var i a =>
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.WellFormed, SetMultilinFormula.blockSet,
            SetMultilinFormula.eval, SetMultilinFormula.prodDepth, SetMultilinFormula.size]
          refine ⟨trivial, by rw [hws_idx, hg]; rfl, ?_, ?_, hpow_ge⟩
          · rw [heval_gate, hg]; rfl
          · rw [hpd_gate, hg]; rfl
      | smul c S j =>
          rw [hg] at hgate
          have hj_lt : j < idx := hgate.1
          have ihj := ih j (Nat.lt_trans hj_lt hidx) (by omega)
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.WellFormed, SetMultilinFormula.blockSet]
          refine ⟨⟨ihj.1, ihj.2.1.trans hgate.2⟩, by rw [hws_idx, hg]; rfl, ?_, ?_, ?_⟩
          · rw [heval_gate, hg]
            simpa [SetMultilinFormula.eval, evalSetMultilinGate, SetMultilinAlgCircuit.evalWire]
              using congrArg (c • ·) ihj.2.2.1
          · rw [hpd_gate, hg]
            simpa [SetMultilinFormula.prodDepth, setMultilinGateProdDepth,
              SetMultilinAlgCircuit.wireProdDepth] using ihj.2.2.2.1
          · simp only [SetMultilinFormula.size, pow_succ]
            have hmf := one_le_algMaxFanin C
            have hpow1 : 1 ≤ (algMaxFanin C + 1) ^ fuel := Nat.one_le_pow _ _ (by omega)
            have hsz := ihj.2.2.2.2
            nlinarith
      | sum S js =>
          rw [hg] at hgate
          have hmem : ∀ j ∈ js,
              (algUnfoldAt C fuel j).WellFormed ∧
              (algUnfoldAt C fuel j).blockSet = C.wireSet j ∧
              (algUnfoldAt C fuel j).eval = C.evalWire j ∧
              (algUnfoldAt C fuel j).prodDepth = C.wireProdDepth j ∧
              (algUnfoldAt C fuel j).size ≤ (algMaxFanin C + 1) ^ fuel := fun j hj => by
            have hj_lt : j < idx := (hgate j hj).1
            exact ih j (Nat.lt_trans hj_lt hidx) (by omega)
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.WellFormed, SetMultilinFormula.blockSet]
          refine ⟨fun f hf => ?_, by rw [hws_idx, hg]; rfl, ?_, ?_, ?_⟩
          · rw [List.mem_map] at hf
            rcases hf with ⟨j, hj, rfl⟩
            exact ⟨(hmem j hj).1, (hmem j hj).2.1.trans (hgate j hj).2⟩
          · rw [heval_gate, hg]
            simp only [SetMultilinFormula.eval, evalSetMultilinGate, List.map_map]
            congr 1
            refine List.map_congr_left fun j hj => (hmem j hj).2.2.1
          · rw [hpd_gate, hg]
            simp only [SetMultilinFormula.prodDepth, setMultilinGateProdDepth,
              SetMultilinFormula.listMax_eq_foldr, List.foldr_map]
            exact SetMultilinFormula.foldr_max_congr
              (fun j => (algUnfoldAt C fuel j).prodDepth) C.wireProdDepth js
              (fun j hj => (hmem j hj).2.2.2.1)
          · simp only [SetMultilinFormula.size, List.map_map, Function.comp_def]
            have hsum_le : (js.map fun j => (algUnfoldAt C fuel j).size).sum ≤
                js.length * (algMaxFanin C + 1) ^ fuel := by
              clear hg hgate heval_gate hpd_gate hws_idx
              induction js with
              | nil => simp
              | cons j js ihjs =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have h1 := (hmem j List.mem_cons_self).2.2.2.2
                  have h2 := ihjs (fun x hx => hmem x (List.mem_cons_of_mem j hx))
                  linarith
            have hjlen : js.length ≤ algMaxFanin C := by
              have hlen := length_children_le_algMaxFanin C (List.getElem_mem hidx)
              simpa [hg, setMultilinGateChildren] using hlen
            have hpow1 : 1 ≤ (algMaxFanin C + 1) ^ fuel := Nat.one_le_pow _ _ (by omega)
            rw [pow_succ]
            nlinarith
      | prod S js =>
          rw [hg] at hgate
          have hmem : ∀ j ∈ js,
              (algUnfoldAt C fuel j).WellFormed ∧
              (algUnfoldAt C fuel j).blockSet = C.wireSet j ∧
              (algUnfoldAt C fuel j).eval = C.evalWire j ∧
              (algUnfoldAt C fuel j).prodDepth = C.wireProdDepth j ∧
              (algUnfoldAt C fuel j).size ≤ (algMaxFanin C + 1) ^ fuel := fun j hj => by
            have hj_lt : j < idx := (hgate.1 j hj).1
            exact ih j (Nat.lt_trans hj_lt hidx) (by omega)
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.WellFormed]
          refine ⟨⟨fun f hf => ?_, ?_, ?_⟩,
            by rw [SetMultilinFormula.blockSet, hws_idx, hg]; rfl, ?_, ?_, ?_⟩
          · rw [List.mem_map] at hf
            rcases hf with ⟨j, hj, rfl⟩
            exact ⟨(hmem j hj).1, by rw [(hmem j hj).2.1]; exact (hgate.1 j hj).2⟩
          · rw [SetMultilinFormula.pairwise_map_iff_local]
            exact List.Pairwise.imp_of_mem
              (fun {a b} ha hb hab => by rw [(hmem a ha).2.1, (hmem b hb).2.1]; exact hab)
              hgate.2.1
          · rw [List.foldr_map, SetMultilinFormula.foldr_union_congr _ _ js
              (fun j hj => (hmem j hj).2.1), hgate.2.2]
          · rw [heval_gate, hg]
            simp only [SetMultilinFormula.eval, evalSetMultilinGate, List.map_map]
            congr 1
            refine List.map_congr_left fun j hj => (hmem j hj).2.2.1
          · rw [hpd_gate, hg]
            simp only [SetMultilinFormula.prodDepth, setMultilinGateProdDepth,
              SetMultilinFormula.listMax_eq_foldr, List.foldr_map]
            congr 1
            exact SetMultilinFormula.foldr_max_congr
              (fun j => (algUnfoldAt C fuel j).prodDepth) C.wireProdDepth js
              (fun j hj => (hmem j hj).2.2.2.1)
          · simp only [SetMultilinFormula.size, List.map_map, Function.comp_def]
            have hsum_le : (js.map fun j => (algUnfoldAt C fuel j).size).sum ≤
                js.length * (algMaxFanin C + 1) ^ fuel := by
              clear hg hgate heval_gate hpd_gate hws_idx
              induction js with
              | nil => simp
              | cons j js ihjs =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have h1 := (hmem j List.mem_cons_self).2.2.2.2
                  have h2 := ihjs (fun x hx => hmem x (List.mem_cons_of_mem j hx))
                  linarith
            have hjlen : js.length ≤ algMaxFanin C := by
              have hlen := length_children_le_algMaxFanin C (List.getElem_mem hidx)
              simpa [hg, setMultilinGateChildren] using hlen
            have hpow1 : 1 ≤ (algMaxFanin C + 1) ^ fuel := Nat.one_le_pow _ _ (by omega)
            rw [pow_succ]
            nlinarith

/-- Linear size preservation `(algUnfoldAt C fuel idx).size ≤ (algWireReach C C.gates.length idx).card`
for tree-like DAGs `AlgIsTreeDAG C`. -/
theorem algUnfoldAt_size_le_of_tree {R : Type} [Zero R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed)
    (hTree : AlgIsTreeDAG C) :
    ∀ (fuel idx : Nat), idx < C.gates.length → idx < fuel →
      (algUnfoldAt C fuel idx).size ≤ (algWireReach C C.gates.length idx).card := by
  intro fuel
  induction fuel with
  | zero => intro idx _ hlt; omega
  | succ fuel ih =>
      intro idx hidx hlt
      have hreach : algWireReach C (fuel + 1) idx = algWireReach C C.gates.length idx :=
        algWireReach_mono C hWF (fuel + 1) idx hidx hlt
      have hgate := hWF.1 idx hidx
      rw [← hreach]
      simp only [algWireReach, List.getElem?_eq_getElem hidx]
      have hnot_mem : idx ∉ (setMultilinGateChildren (C.gates[idx]'hidx)).foldr
          (fun j acc => algWireReach C fuel j ∪ acc) ∅ := by
        intro hmem
        have hfold : ∀ (js : List Nat), (∀ j ∈ js, j < idx) →
            ∀ v ∈ js.foldr (fun j acc => algWireReach C fuel j ∪ acc) ∅, v < idx := by
          intro js hjs v hv
          induction js with
          | nil => simp at hv
          | cons j js ihjs =>
              simp only [List.foldr_cons, Finset.mem_union] at hv
              rcases hv with hvj | hvjs
              · have hj := hjs j List.mem_cons_self
                exact Nat.lt_of_le_of_lt
                  (algWireReach_le C hWF fuel j (Nat.lt_trans hj hidx) v hvj) hj
              · exact ihjs (fun x hx => hjs x (List.mem_cons_of_mem j hx)) hvjs
        have hjs : ∀ j ∈ setMultilinGateChildren (C.gates[idx]'hidx), j < idx := by
          intro j hj
          cases hg : C.gates[idx]'hidx with
          | const _ => simp [hg, setMultilinGateChildren] at hj
          | var _ _ => simp [hg, setMultilinGateChildren] at hj
          | smul _ _ u0 =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren, List.mem_singleton] at hj
              subst hj; exact hgate.1
          | sum _ js =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren] at hj
              exact (hgate j hj).1
          | prod _ js =>
              rw [hg] at hgate hj
              simp only [setMultilinGateChildren] at hj
              exact (hgate.1 j hj).1
        have := hfold _ hjs idx hmem
        omega
      rw [Finset.card_insert_of_notMem hnot_mem]
      cases hg : C.gates[idx]'hidx with
      | const c =>
          simp [algUnfoldAt, List.getElem?_eq_getElem hidx, hg]
      | var i a =>
          simp [algUnfoldAt, List.getElem?_eq_getElem hidx, hg]
      | smul c S j =>
          rw [hg] at hgate
          have hj_lt : j < idx := hgate.1
          have ihj := ih j (Nat.lt_trans hj_lt hidx) (by omega)
          have hjm := algWireReach_mono C hWF fuel j (Nat.lt_trans hj_lt hidx) (by omega)
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.size, setMultilinGateChildren, List.foldr_cons, List.foldr_nil,
            Finset.union_empty, hjm]
          omega
      | sum S js =>
          rw [hg] at hgate
          have hpw := hTree idx hidx
          rw [hg] at hpw
          simp only [setMultilinGateChildren] at hpw ⊢
          have hsum_card : (js.map fun j => (algUnfoldAt C fuel j).size).sum ≤
              (js.foldr (fun j acc => algWireReach C fuel j ∪ acc) ∅).card := by
            have hmem_j : ∀ j ∈ js, j < idx ∧ j < fuel := fun j hj =>
              ⟨(hgate j hj).1, by have := (hgate j hj).1; omega⟩
            clear hg hgate hreach hnot_mem
            induction js with
            | nil => simp
            | cons j js ihjs =>
                have hpw' := List.pairwise_cons.mp hpw
                have hjm := algWireReach_mono C hWF fuel j (Nat.lt_trans (hmem_j j List.mem_cons_self).1 hidx)
                  (hmem_j j List.mem_cons_self).2
                have hdisj : Disjoint (algWireReach C fuel j)
                    (js.foldr (fun x acc => algWireReach C fuel x ∪ acc) ∅) := by
                  rw [hjm]
                  have hfold_d : ∀ (ls : List Nat),
                      (∀ x ∈ ls, x < C.gates.length ∧ x < fuel ∧
                        Disjoint (algWireReach C C.gates.length j) (algWireReach C C.gates.length x)) →
                      Disjoint (algWireReach C C.gates.length j)
                        (ls.foldr (fun x acc => algWireReach C fuel x ∪ acc) ∅) := by
                    intro ls hls
                    induction ls with
                    | nil => simp
                    | cons x xs ihxs =>
                        simp only [List.foldr_cons]
                        have hx := hls x List.mem_cons_self
                        rw [algWireReach_mono C hWF fuel x hx.1 hx.2.1]
                        exact Finset.disjoint_union_right.mpr
                          ⟨hx.2.2, ihxs fun y hy => hls y (List.mem_cons_of_mem x hy)⟩
                  exact hfold_d js fun x hx =>
                    ⟨Nat.lt_trans (hmem_j x (List.mem_cons_of_mem j hx)).1 hidx,
                     (hmem_j x (List.mem_cons_of_mem j hx)).2, hpw'.1 x hx⟩
                simp only [List.map_cons, List.sum_cons, List.foldr_cons]
                rw [Finset.card_union_of_disjoint hdisj]
                have h1 := ih j (Nat.lt_trans (hmem_j j List.mem_cons_self).1 hidx)
                  (hmem_j j List.mem_cons_self).2
                rw [← hjm] at h1
                have h2 := ihjs hpw'.2 fun x hx => hmem_j x (List.mem_cons_of_mem j hx)
                omega
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.size, List.map_map, Function.comp_def]
          omega
      | prod S js =>
          rw [hg] at hgate
          have hpw := hTree idx hidx
          rw [hg] at hpw
          simp only [setMultilinGateChildren] at hpw ⊢
          have hsum_card : (js.map fun j => (algUnfoldAt C fuel j).size).sum ≤
              (js.foldr (fun j acc => algWireReach C fuel j ∪ acc) ∅).card := by
            have hmem_j : ∀ j ∈ js, j < idx ∧ j < fuel := fun j hj =>
              ⟨(hgate.1 j hj).1, by have := (hgate.1 j hj).1; omega⟩
            clear hg hgate hreach hnot_mem
            induction js with
            | nil => simp
            | cons j js ihjs =>
                have hpw' := List.pairwise_cons.mp hpw
                have hjm := algWireReach_mono C hWF fuel j (Nat.lt_trans (hmem_j j List.mem_cons_self).1 hidx)
                  (hmem_j j List.mem_cons_self).2
                have hdisj : Disjoint (algWireReach C fuel j)
                    (js.foldr (fun x acc => algWireReach C fuel x ∪ acc) ∅) := by
                  rw [hjm]
                  have hfold_d : ∀ (ls : List Nat),
                      (∀ x ∈ ls, x < C.gates.length ∧ x < fuel ∧
                        Disjoint (algWireReach C C.gates.length j) (algWireReach C C.gates.length x)) →
                      Disjoint (algWireReach C C.gates.length j)
                        (ls.foldr (fun x acc => algWireReach C fuel x ∪ acc) ∅) := by
                    intro ls hls
                    induction ls with
                    | nil => simp
                    | cons x xs ihxs =>
                        simp only [List.foldr_cons]
                        have hx := hls x List.mem_cons_self
                        rw [algWireReach_mono C hWF fuel x hx.1 hx.2.1]
                        exact Finset.disjoint_union_right.mpr
                          ⟨hx.2.2, ihxs fun y hy => hls y (List.mem_cons_of_mem x hy)⟩
                  exact hfold_d js fun x hx =>
                    ⟨Nat.lt_trans (hmem_j x (List.mem_cons_of_mem j hx)).1 hidx,
                     (hmem_j x (List.mem_cons_of_mem j hx)).2, hpw'.1 x hx⟩
                simp only [List.map_cons, List.sum_cons, List.foldr_cons]
                rw [Finset.card_union_of_disjoint hdisj]
                have h1 := ih j (Nat.lt_trans (hmem_j j List.mem_cons_self).1 hidx)
                  (hmem_j j List.mem_cons_self).2
                rw [← hjm] at h1
                have h2 := ihjs hpw'.2 fun x hx => hmem_j x (List.mem_cons_of_mem j hx)
                omega
          simp only [algUnfoldAt, List.getElem?_eq_getElem hidx, hg,
            SetMultilinFormula.size, List.map_map, Function.comp_def]
          omega

/-- Complete DAG-to-formula unfolding summary for `algUnfoldFormula C`: preserves `WellFormed`,
`blockSet`, `eval`, and `prodDepth`, with general bound `(algMaxFanin C + 1) ^ C.gates.length` and
tree bound `size ≤ C.size` when `AlgIsTreeDAG C`. -/
theorem algUnfoldFormula_spec {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    (algUnfoldFormula C).WellFormed ∧
    (algUnfoldFormula C).blockSet = C.wireSet C.out ∧
    (algUnfoldFormula C).eval = C.eval ∧
    (algUnfoldFormula C).prodDepth = C.prodDepth ∧
    (algUnfoldFormula C).size ≤ (algMaxFanin C + 1) ^ C.gates.length ∧
    (AlgIsTreeDAG C → (algUnfoldFormula C).size ≤ C.size) := by
  unfold algUnfoldFormula
  rcases hWF.2 with hzero | hout
  · rw [ite_eq_left hzero]
    have hev0 : C.eval = 0 := by
      simp [SetMultilinAlgCircuit.eval, SetMultilinAlgCircuit.evalWire,
        SetMultilinAlgCircuit.wireVals, List.length_eq_zero_iff.mp hzero,
        evalSetMultilinPrefix, polyAt]
    have hws0 : C.wireSet C.out = ∅ := by
      simp [SetMultilinAlgCircuit.wireSet, List.length_eq_zero_iff.mp hzero]
    have hpd0 : C.prodDepth = 0 := by
      simp [SetMultilinAlgCircuit.prodDepth, SetMultilinAlgCircuit.wireProdDepth,
        SetMultilinAlgCircuit.wireProdDepths, List.length_eq_zero_iff.mp hzero,
        setMultilinProdDepthPrefix, natAt]
    refine ⟨by simp [SetMultilinFormula.WellFormed],
      by simp [SetMultilinFormula.blockSet, hws0],
      by simp [SetMultilinFormula.eval, hev0],
      by simp [SetMultilinFormula.prodDepth, hpd0],
      by simp [SetMultilinFormula.size]; exact Nat.one_le_pow _ _ (by omega),
      fun _ => by simp [SetMultilinFormula.size, SetMultilinAlgCircuit.size]⟩
  · have hnz : C.gates.length ≠ 0 := by omega
    rw [ite_eq_right hnz]
    have h := algUnfoldAt_spec C hWF C.gates.length C.out hout hout
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun hTree => ?_⟩
    have hcard := algUnfoldAt_size_le_of_tree C hWF hTree C.gates.length C.out hout hout
    have hsub := Finset.card_le_card (algWireReach_subset_range C hWF C.gates.length C.out hout)
    rw [Finset.card_range] at hsub
    exact Nat.le_trans hcard (Nat.le_trans hsub (by simp [SetMultilinAlgCircuit.size]))

/-! ### Binary Syntactic Tree Formulas `BinSetMultilinFormula` and Binarization -/

/-- Binary syntactic tree set-multilinear formula over word signature `w : WordSig d` (`zero`,
`const`, `var`, `smul`, binary `add`, binary `mul`). -/
inductive BinSetMultilinFormula (R : Type) {d : Nat} (w : WordSig d) where
  | zero (S : Finset (Fin d))
  | const (c : R)
  | var (i : Fin d) (a : Fin (4 ^ (w i).natAbs))
  | smul (c : R) (f : BinSetMultilinFormula R w)
  | add (a b : BinSetMultilinFormula R w)
  | mul (a b : BinSetMultilinFormula R w)

namespace BinSetMultilinFormula

/-- Syntactic variable-block subset computed by a `BinSetMultilinFormula`. -/
def blockSet {R : Type} {d : Nat} {w : WordSig d} : BinSetMultilinFormula R w → Finset (Fin d)
  | .zero S => S
  | .const _ => ∅
  | .var i _ => {i}
  | .smul _ f => f.blockSet
  | .add a _ => a.blockSet
  | .mul a b => a.blockSet ∪ b.blockSet

/-- Leaf count (`leafSize ≥ 1`) of a `BinSetMultilinFormula` (total number of `zero`, `const`, and
`var` leaves). -/
def leafSize {R : Type} {d : Nat} {w : WordSig d} : BinSetMultilinFormula R w → Nat
  | .zero _ => 1
  | .const _ => 1
  | .var _ _ => 1
  | .smul _ f => f.leafSize
  | .add a b => a.leafSize + b.leafSize
  | .mul a b => a.leafSize + b.leafSize

/-- Total node count (`size ≥ 1`) of a `BinSetMultilinFormula`. -/
def size {R : Type} {d : Nat} {w : WordSig d} : BinSetMultilinFormula R w → Nat
  | .zero _ => 1
  | .const _ => 1
  | .var _ _ => 1
  | .smul _ f => f.size + 1
  | .add a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1

/-- Every `BinSetMultilinFormula` has `1 ≤ F.leafSize` and `F.leafSize ≤ F.size`. -/
theorem one_le_leafSize_le_size {R : Type} {d : Nat} {w : WordSig d}
    (F : BinSetMultilinFormula R w) : 1 ≤ F.leafSize ∧ F.leafSize ≤ F.size := by
  induction F with
  | zero _ => simp [leafSize, size]
  | const _ => simp [leafSize, size]
  | var _ _ => simp [leafSize, size]
  | smul _ f ih => simp [leafSize, size]; omega
  | add a b iha ihb => simp [leafSize, size]; omega
  | mul a b iha ihb => simp [leafSize, size]; omega

/-- Syntactic set-multilinearity well-formedness of a `BinSetMultilinFormula`:
- `add a b` shares the same `blockSet`;
- `mul a b` has disjoint nonempty factor `blockSet`s. -/
def WellFormed {R : Type} {d : Nat} {w : WordSig d} : BinSetMultilinFormula R w → Prop
  | .zero _ => True
  | .const _ => True
  | .var _ _ => True
  | .smul _ f => f.WellFormed
  | .add a b => a.WellFormed ∧ b.WellFormed ∧ a.blockSet = b.blockSet
  | .mul a b =>
      a.WellFormed ∧ b.WellFormed ∧ Disjoint a.blockSet b.blockSet ∧
      a.blockSet.Nonempty ∧ b.blockSet.Nonempty

/-- Formal polynomial in `MvPolynomial (WordVar w) R` evaluated by a `BinSetMultilinFormula`. -/
noncomputable def eval {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    BinSetMultilinFormula R w → MvPolynomial (WordVar w) R
  | .zero _ => 0
  | .const c => MvPolynomial.C c
  | .var i a => MvPolynomial.X ⟨i, a⟩
  | .smul c f => c • f.eval
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

/-- Rename a `BinSetMultilinFormula` across two word signatures with identical `natAbs`. -/
def reword {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) :
    BinSetMultilinFormula R w₁ → BinSetMultilinFormula R w₂
  | .zero S => .zero S
  | .const c => .const c
  | .var i a => .var i (a.cast (congrArg (4 ^ ·) (h i)))
  | .smul c f => .smul c (f.reword h)
  | .add a b => .add (a.reword h) (b.reword h)
  | .mul a b => .mul (a.reword h) (b.reword h)

/-- `reword` preserves `blockSet`, `leafSize`, and `size`. -/
theorem reword_metrics {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (F : BinSetMultilinFormula R w₁) :
    (F.reword h).blockSet = F.blockSet ∧
    (F.reword h).leafSize = F.leafSize ∧
    (F.reword h).size = F.size := by
  induction F with
  | zero _ => simp [reword, blockSet, leafSize, size]
  | const _ => simp [reword, blockSet, leafSize, size]
  | var _ _ => simp [reword, blockSet, leafSize, size]
  | smul _ f ih => simpa [reword, blockSet, leafSize, size] using ih
  | add a b iha ihb =>
      refine ⟨iha.1, by simp [reword, leafSize, iha.2.1, ihb.2.1],
        by simp [reword, size, iha.2.2, ihb.2.2]⟩
  | mul a b iha ihb =>
      refine ⟨by simp [reword, blockSet, iha.1, ihb.1],
        by simp [reword, leafSize, iha.2.1, ihb.2.1],
        by simp [reword, size, iha.2.2, ihb.2.2]⟩

/-- `reword` preserves `WellFormed`. -/
theorem reword_wellFormed {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) {F : BinSetMultilinFormula R w₁}
    (hWF : F.WellFormed) : (F.reword h).WellFormed := by
  induction F with
  | zero _ => trivial
  | const _ => trivial
  | var _ _ => trivial
  | smul _ f ih => exact ih hWF
  | add a b iha ihb =>
      refine ⟨iha hWF.1, ihb hWF.2.1, ?_⟩
      rw [(a.reword_metrics h).1, (b.reword_metrics h).1]
      exact hWF.2.2
  | mul a b iha ihb =>
      refine ⟨iha hWF.1, ihb hWF.2.1, ?_, ?_, ?_⟩
      · rw [(a.reword_metrics h).1, (b.reword_metrics h).1]; exact hWF.2.2.1
      · rw [(a.reword_metrics h).1]; exact hWF.2.2.2.1
      · rw [(b.reword_metrics h).1]; exact hWF.2.2.2.2

/-- `reword` commutes with polynomial evaluation via `rewordPoly`. -/
theorem reword_eval {R : Type} [CommSemiring R] {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) (F : BinSetMultilinFormula R w₁) :
    (F.reword h).eval = rewordPoly h F.eval := by
  induction F with
  | zero _ => simp [reword, eval, rewordPoly]
  | const c => simp [reword, eval, rewordPoly]
  | var i a => simp [reword, eval, rewordPoly, MvPolynomial.rename_X, wordVarCongr]
  | smul c f ih => simp [reword, eval, rewordPoly, ih, map_smul]
  | add a b iha ihb =>
      simp only [reword, eval, rewordPoly, map_add] at iha ihb ⊢
      rw [iha, ihb]
  | mul a b iha ihb =>
      simp only [reword, eval, rewordPoly, map_mul] at iha ihb ⊢
      rw [iha, ihb]

/-- Every well-formed `BinSetMultilinFormula` computes a polynomial satisfying
`IsSetMultilinearOn w F.blockSet F.eval`. -/
theorem eval_isSetMultilinearOn {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : BinSetMultilinFormula R w) (hWF : F.WellFormed) :
    IsSetMultilinearOn w F.blockSet F.eval := by
  induction F with
  | zero S => simpa [blockSet, eval] using isSetMultilinearOn_zero w S
  | const c => simpa [blockSet, eval] using isSetMultilinearOn_C w c
  | var i a => simpa [blockSet, eval] using isSetMultilinearOn_X w i a
  | smul c f ih =>
      simpa [blockSet, eval] using isSetMultilinearOn_smul c (ih hWF)
  | add a b iha ihb =>
      simp only [blockSet, eval]
      exact isSetMultilinearOn_add (iha hWF.1) (by rw [hWF.2.2]; exact ihb hWF.2.1)
  | mul a b iha ihb =>
      simp only [blockSet, eval]
      exact isSetMultilinearOn_mul hWF.2.2.1 (iha hWF.1) (ihb hWF.2.1)

/-- Convert a `BinSetMultilinFormula` back into an n-ary `SetMultilinFormula` preserving
`blockSet`, `WellFormed`, and `eval`. -/
def toFormula {R : Type} {d : Nat} {w : WordSig d} :
    BinSetMultilinFormula R w → SetMultilinFormula R w
  | .zero S => .sum S []
  | .const c => .const c
  | .var i a => .var i a
  | .smul c f => .smul c f.blockSet f.toFormula
  | .add a b => .sum a.blockSet [a.toFormula, b.toFormula]
  | .mul a b => .prod (a.blockSet ∪ b.blockSet) [a.toFormula, b.toFormula]

/-- `toFormula` preserves `blockSet`. -/
theorem toFormula_blockSet {R : Type} {d : Nat} {w : WordSig d} (F : BinSetMultilinFormula R w) :
    F.toFormula.blockSet = F.blockSet := by
  cases F <;> rfl

/-- `toFormula` preserves `WellFormed`, `eval`, and satisfies `toFormula.size ≤ 2 * F.size`. -/
theorem toFormula_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : BinSetMultilinFormula R w) (hWF : F.WellFormed) :
    F.toFormula.WellFormed ∧ F.toFormula.eval = F.eval ∧ F.toFormula.size ≤ 2 * F.size := by
  induction F with
  | zero S =>
      exact ⟨by simp [toFormula, SetMultilinFormula.WellFormed],
        by simp [toFormula, SetMultilinFormula.eval, eval],
        by simp [toFormula, SetMultilinFormula.size, size]⟩
  | const c =>
      exact ⟨by simp [toFormula, SetMultilinFormula.WellFormed],
        by simp [toFormula, SetMultilinFormula.eval, eval],
        by simp [toFormula, SetMultilinFormula.size, size]⟩
  | var i a =>
      exact ⟨by simp [toFormula, SetMultilinFormula.WellFormed],
        by simp [toFormula, SetMultilinFormula.eval, eval],
        by simp [toFormula, SetMultilinFormula.size, size]⟩
  | smul c f ih =>
      have h := ih hWF
      simp only [toFormula, SetMultilinFormula.WellFormed, SetMultilinFormula.eval,
        SetMultilinFormula.size, eval, size]
      refine ⟨⟨h.1, f.toFormula_blockSet⟩, congrArg (c • ·) h.2.1, by omega⟩
  | add a b iha ihb =>
      have ha := iha hWF.1
      have hb := ihb hWF.2.1
      simp only [toFormula, SetMultilinFormula.WellFormed, SetMultilinFormula.eval,
        SetMultilinFormula.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        eval, size]
      refine ⟨fun x hx => ?_, by simp [ha.2.1, hb.2.1], by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨ha.1, a.toFormula_blockSet⟩
      · exact ⟨hb.1, b.toFormula_blockSet.trans hWF.2.2.symm⟩
  | mul a b iha ihb =>
      have ha := iha hWF.1
      have hb := ihb hWF.2.1
      simp only [toFormula, SetMultilinFormula.WellFormed, SetMultilinFormula.eval,
        SetMultilinFormula.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        eval, size]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, by simp [ha.2.1, hb.2.1], by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨ha.1, by rw [a.toFormula_blockSet]; exact hWF.2.2.2.1⟩
        · exact ⟨hb.1, by rw [b.toFormula_blockSet]; exact hWF.2.2.2.2⟩
      · exact List.Pairwise.cons (fun x hx => by
            simp only [List.mem_singleton] at hx
            subst hx
            rw [a.toFormula_blockSet, b.toFormula_blockSet]
            exact hWF.2.2.1)
          (List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil)
      · simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
        rw [a.toFormula_blockSet, b.toFormula_blockSet]

end BinSetMultilinFormula

namespace SetMultilinFormula

private def binSumList {R : Type} {d : Nat} {w : WordSig d} (S : Finset (Fin d)) :
    List (BinSetMultilinFormula R w) → BinSetMultilinFormula R w
  | [] => .zero S
  | [b] => b
  | b :: b' :: bs => .add b (binSumList S (b' :: bs))

private def binProdList {R : Type} [One R] {d : Nat} {w : WordSig d} :
    List (BinSetMultilinFormula R w) → BinSetMultilinFormula R w
  | [] => .const 1
  | [b] => b
  | b :: b' :: bs => .mul b (binProdList (b' :: bs))

/-- Binarize an n-ary `SetMultilinFormula R w` into a binary `BinSetMultilinFormula R w` without
increasing leaf count (`binarize.leafSize ≤ F.size`). -/
@[simp] def binarize {R : Type} [One R] {d : Nat} {w : WordSig d} :
    SetMultilinFormula R w → BinSetMultilinFormula R w
  | .const c => .const c
  | .var i a => .var i a
  | .smul c _ f => .smul c f.binarize
  | .sum S fs => binSumList S (fs.map binarize)
  | .prod _ fs => binProdList (fs.map binarize)

private theorem binSumList_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) :
    ∀ (bs : List (BinSetMultilinFormula R w)),
      (∀ b ∈ bs, b.WellFormed ∧ b.blockSet = S) →
      (binSumList S bs).WellFormed ∧
      (binSumList S bs).blockSet = S ∧
      (binSumList S bs).eval = (bs.map BinSetMultilinFormula.eval).sum ∧
      (bs = [] → (binSumList S bs).leafSize = 1 ∧ (binSumList S bs).size = 1) ∧
      (bs ≠ [] → (binSumList S bs).leafSize ≤ (bs.map BinSetMultilinFormula.leafSize).sum ∧
        (binSumList S bs).size + 1 ≤ (bs.map BinSetMultilinFormula.size).sum + bs.length)
  | [], _ => ⟨trivial, rfl, by simp [binSumList, BinSetMultilinFormula.eval],
      fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  | [b], hb => by
      have h1 := hb b List.mem_cons_self
      refine ⟨h1.1, h1.2, by simp [binSumList], fun h => by simp at h,
        fun _ => by simp [binSumList]⟩
  | b :: b' :: bs, hb => by
      have hb1 := hb b List.mem_cons_self
      have ih := binSumList_spec S (b' :: bs) (fun x hx => hb x (List.mem_cons_of_mem b hx))
      have hne : (b' :: bs) ≠ [] := List.cons_ne_nil _ _
      simp only [binSumList, BinSetMultilinFormula.WellFormed, BinSetMultilinFormula.blockSet,
        BinSetMultilinFormula.eval, BinSetMultilinFormula.leafSize, BinSetMultilinFormula.size,
        List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      refine ⟨⟨hb1.1, ih.1, hb1.2.trans ih.2.1.symm⟩, hb1.2, by rw [ih.2.2.1],
        fun h => by simp at h, fun _ => ?_⟩
      have htail := ih.2.2.2.2 hne
      exact ⟨by omega, by omega⟩

private theorem binProdList_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    ∀ (bs : List (BinSetMultilinFormula R w)),
      (∀ b ∈ bs, b.WellFormed ∧ b.blockSet.Nonempty) →
      bs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
      (binProdList bs).WellFormed ∧
      (binProdList bs).blockSet = bs.foldr (fun b acc => b.blockSet ∪ acc) ∅ ∧
      (binProdList bs).eval = (bs.map BinSetMultilinFormula.eval).prod ∧
      (bs = [] → (binProdList bs).leafSize = 1 ∧ (binProdList bs).size = 1) ∧
      (bs ≠ [] → (binProdList bs).leafSize ≤ (bs.map BinSetMultilinFormula.leafSize).sum ∧
        (binProdList bs).size + 1 ≤ (bs.map BinSetMultilinFormula.size).sum + bs.length)
  | [], _, _ => ⟨trivial, rfl, by simp [binProdList, BinSetMultilinFormula.eval],
      fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  | [b], hb, _ => by
      have h1 := hb b List.mem_cons_self
      refine ⟨h1.1, by simp [binProdList], by simp [binProdList], fun h => by simp at h,
        fun _ => by simp [binProdList]⟩
  | b :: b' :: bs, hb, hpw => by
      have hpw' := List.pairwise_cons.mp hpw
      have hb1 := hb b List.mem_cons_self
      have ih := binProdList_spec (b' :: bs)
        (fun x hx => hb x (List.mem_cons_of_mem b hx)) hpw'.2
      have hne : (b' :: bs) ≠ [] := List.cons_ne_nil _ _
      have hdisj : Disjoint b.blockSet (binProdList (b' :: bs)).blockSet := by
        rw [ih.2.1]
        have hfold : ∀ (ls : List (BinSetMultilinFormula R w)),
            (∀ x ∈ ls, Disjoint b.blockSet x.blockSet) →
            Disjoint b.blockSet (ls.foldr (fun x acc => x.blockSet ∪ acc) ∅) := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hls y List.mem_cons_self, ihy fun z hz => hls z (List.mem_cons_of_mem y hz)⟩
        exact hfold (b' :: bs) hpw'.1
      have hne_tail : (binProdList (b' :: bs)).blockSet.Nonempty := by
        rw [ih.2.1]
        simp only [List.foldr_cons]
        exact ((hb b' (List.mem_cons_of_mem b List.mem_cons_self)).2).mono
          Finset.subset_union_left
      simp only [binProdList, BinSetMultilinFormula.WellFormed, BinSetMultilinFormula.blockSet,
        BinSetMultilinFormula.eval, BinSetMultilinFormula.leafSize, BinSetMultilinFormula.size,
        List.map_cons, List.prod_cons, List.sum_cons, List.foldr_cons, List.length_cons] at ih ⊢
      refine ⟨⟨hb1.1, ih.1, hdisj, hb1.2, hne_tail⟩, by rw [ih.2.1], by rw [ih.2.2.1],
        fun h => by simp at h, fun _ => ?_⟩
      have htail := ih.2.2.2.2 hne
      exact ⟨by omega, by omega⟩

private theorem binarize_list_bounds {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (ls : List (SetMultilinFormula R w))
    (ih : ∀ f ∈ ls, f.binarize.leafSize ≤ f.size ∧ f.binarize.size + 1 ≤ 2 * f.size) :
    ((ls.map binarize).map BinSetMultilinFormula.leafSize).sum ≤ (ls.map size).sum ∧
    ((ls.map binarize).map BinSetMultilinFormula.size).sum + ls.length ≤ 2 * (ls.map size).sum := by
  induction ls with
  | nil => simp
  | cons x xs ihxs =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := ih x List.mem_cons_self
      have hxs := ihxs fun y hy => ih y (List.mem_cons_of_mem x hy)
      omega

private theorem binarize_spec_strict {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) (hWF : F.WellFormed) :
    F.binarize.WellFormed ∧
    F.binarize.blockSet = F.blockSet ∧
    F.binarize.eval = F.eval ∧
    F.binarize.leafSize ≤ F.size ∧
    F.binarize.size + 1 ≤ 2 * F.size := by
  have hmain : ∀ G : SetMultilinFormula R w,
      G.WellFormed → G.binarize.WellFormed ∧ G.binarize.blockSet = G.blockSet ∧
      G.binarize.eval = G.eval ∧ G.binarize.leafSize ≤ G.size ∧
      G.binarize.size + 1 ≤ 2 * G.size := by
    intro G
    refine G.strongRec (motive := fun G =>
        G.WellFormed → G.binarize.WellFormed ∧ G.binarize.blockSet = G.blockSet ∧
        G.binarize.eval = G.eval ∧ G.binarize.leafSize ≤ G.size ∧
        G.binarize.size + 1 ≤ 2 * G.size)
      ?_ ?_ ?_ ?_ ?_
    · intro c _
      simp only [binarize, blockSet, eval, size]
      exact ⟨by simp [BinSetMultilinFormula.WellFormed],
        by simp [BinSetMultilinFormula.blockSet],
        by simp [BinSetMultilinFormula.eval],
        by simp [BinSetMultilinFormula.leafSize],
        by simp [BinSetMultilinFormula.size]⟩
    · intro i a _
      simp only [binarize, blockSet, eval, size]
      exact ⟨by simp [BinSetMultilinFormula.WellFormed],
        by simp [BinSetMultilinFormula.blockSet],
        by simp [BinSetMultilinFormula.eval],
        by simp [BinSetMultilinFormula.leafSize],
        by simp [BinSetMultilinFormula.size]⟩
    · intro c S f ih hWF'
      simp only [WellFormed] at hWF'
      have h := ih hWF'.1
      simp only [binarize, blockSet, eval, size, BinSetMultilinFormula.WellFormed,
        BinSetMultilinFormula.blockSet, BinSetMultilinFormula.eval,
        BinSetMultilinFormula.leafSize, BinSetMultilinFormula.size]
      exact ⟨h.1, h.2.1.trans hWF'.2, congrArg (c • ·) h.2.2.1, Nat.le_succ_of_le h.2.2.2.1,
        by omega⟩
    · intro S fs ih hWF'
      simp only [WellFormed] at hWF'
      have hsub : ∀ b ∈ fs.map binarize, b.WellFormed ∧ b.blockSet = S := by
        intro b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨f, hf, rfl⟩
        have hf' := ih f hf (hWF' f hf).1
        exact ⟨hf'.1, hf'.2.1.trans (hWF' f hf).2⟩
      have hbs := binSumList_spec S (fs.map binarize) hsub
      have hbounds := binarize_list_bounds fs fun f hf =>
        let h := ih f hf (hWF' f hf).1
        ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hleaf : (binSumList S (fs.map binarize)).leafSize ≤ 1 + (fs.map size).sum := by
        by_cases hnil : fs = []
        · subst hnil
          have h0 := (hbs.2.2.2.1 rfl).1
          simp only [List.map_nil, List.sum_nil] at h0 ⊢
          omega
        · have hne : fs.map binarize ≠ [] := by simp [hnil]
          have h1 := (hbs.2.2.2.2 hne).1
          omega
      have hsz : (binSumList S (fs.map binarize)).size + 1 ≤ 2 * (1 + (fs.map size).sum) := by
        by_cases hnil : fs = []
        · subst hnil
          have h0 := (hbs.2.2.2.1 rfl).2
          simp only [List.map_nil, List.sum_nil] at h0 ⊢
          omega
        · have hne : fs.map binarize ≠ [] := by simp [hnil]
          have h1 := (hbs.2.2.2.2 hne).2
          simp only [List.length_map] at h1
          omega
      have hev_map : (fs.map binarize).map BinSetMultilinFormula.eval = fs.map eval := by
        rw [List.map_map]
        refine List.map_congr_left fun f hf =>
          (ih f hf (hWF' f hf).1).2.2.1
      simp only [binarize, blockSet, eval, size]
      exact ⟨hbs.1, hbs.2.1, hbs.2.2.1.trans (congrArg List.sum hev_map), hleaf, hsz⟩
    · intro S fs ih hWF'
      simp only [WellFormed] at hWF'
      have hsub : ∀ b ∈ fs.map binarize, b.WellFormed ∧ b.blockSet.Nonempty := by
        intro b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨f, hf, rfl⟩
        have hf' := ih f hf (hWF'.1 f hf).1
        exact ⟨hf'.1, by rw [hf'.2.1]; exact (hWF'.1 f hf).2⟩
      have hpw : (fs.map binarize).Pairwise (fun a b => Disjoint a.blockSet b.blockSet) := by
        rw [pairwise_map_iff_local]
        exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => by
          rw [(ih a ha (hWF'.1 a ha).1).2.1, (ih b hb (hWF'.1 b hb).1).2.1]
          exact hab) hWF'.2.1
      have hbs := binProdList_spec (fs.map binarize) hsub hpw
      have hbs_eq : (fs.map binarize).foldr (fun b acc => b.blockSet ∪ acc) ∅ = S := by
        rw [List.foldr_map]
        rw [foldr_union_congr (fun f => f.binarize.blockSet) blockSet fs
          (fun f hf => (ih f hf (hWF'.1 f hf).1).2.1)]
        exact hWF'.2.2
      have hbounds := binarize_list_bounds fs fun f hf =>
        let h := ih f hf (hWF'.1 f hf).1
        ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hleaf : (binProdList (fs.map binarize)).leafSize ≤ 1 + (fs.map size).sum := by
        by_cases hnil : fs = []
        · subst hnil
          have h0 := (hbs.2.2.2.1 rfl).1
          simp only [List.map_nil, List.sum_nil] at h0 ⊢
          omega
        · have hne : fs.map binarize ≠ [] := by simp [hnil]
          have h1 := (hbs.2.2.2.2 hne).1
          omega
      have hsz : (binProdList (fs.map binarize)).size + 1 ≤ 2 * (1 + (fs.map size).sum) := by
        by_cases hnil : fs = []
        · subst hnil
          have h0 := (hbs.2.2.2.1 rfl).2
          simp only [List.map_nil, List.sum_nil] at h0 ⊢
          omega
        · have hne : fs.map binarize ≠ [] := by simp [hnil]
          have h1 := (hbs.2.2.2.2 hne).2
          simp only [List.length_map] at h1
          omega
      have hev_map : (fs.map binarize).map BinSetMultilinFormula.eval = fs.map eval := by
        rw [List.map_map]
        refine List.map_congr_left fun f hf =>
          (ih f hf (hWF'.1 f hf).1).2.2.1
      simp only [binarize, blockSet, eval, size]
      exact ⟨hbs.1, hbs.2.1.trans hbs_eq, hbs.2.2.1.trans (congrArg List.prod hev_map), hleaf, hsz⟩
  exact hmain F hWF

/-- Binarization of any well-formed `SetMultilinFormula` produces a well-formed
`BinSetMultilinFormula` with identical `blockSet` and `eval`, leaf count bounded by `F.size`,
and total size bounded by `2 * F.size`. -/
theorem binarize_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : SetMultilinFormula R w) (hWF : F.WellFormed) :
    F.binarize.WellFormed ∧
    F.binarize.blockSet = F.blockSet ∧
    F.binarize.eval = F.eval ∧
    F.binarize.leafSize ≤ F.size ∧
    F.binarize.size ≤ 2 * F.size := by
  have h := binarize_spec_strict F hWF
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩

end SetMultilinFormula

end PNP.KS22NWSetMultilinearCore

