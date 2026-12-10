/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.ACDM18UniformBMWordArithCore
import PNP.GR20ComparatorCircuitLowerBoundsCore
import PNP.GR20NechiporukLowerBoundsAndModelsCore

/-!
# Average-Case Comparator Lower Bounds & Kolmogorov-Free Nečiporuk Meta-Theorem (`CL '22`)

This module formalizes Sections 3, 4, and Appendix A of Bruno P. Cavalar and Zhenjian Lu,
*Algorithms and Lower Bounds for Comparator Circuits from Shrinkage* (*ITCS 2022*, LIPIcs Vol. 215,
pp. 34:1–34:21, `https://doi.org/10.4230/LIPIcs.ITCS.2022.34`; ECCC `TR21-155`,
`https://eccc.weizmann.ac.il/report/2021/155/`; *Algorithmica* 2023,
`https://doi.org/10.1007/s00453-022-01091-y`), building directly on `PNP.HeytingFPBinaryBridgeCore`,
`PNP.HeytingFPBinaryBridge`, `PNP.ACDM18UniformBMWordArithCore`,
`PNP.GR20ComparatorCircuitLowerBoundsCore`, and `PNP.GR20NechiporukLowerBoundsAndModelsCore`:

1. **Irreducible Cyclotomic Trinomials Over `𝔽₂` (`Section 1`, `[CL22-E2]`):**
   - Proves exact 3-adic valuation `v₃(2^(2·3^r) - 1) = r + 1` (`three_adic_two_pow_two_mul_three_pow`),
     exact multiplicative order `orderOf (2 : ZMod (3 ^ (r + 1))) = 2 * 3 ^ r`, and irreducibility of
     `Φ_{3^{r+1}}(T) = T^(2·3^r) + T^(3^r) + 1` over `ZMod 2` (`cycloTri_irreducible`).
   - Constructs the explicit quotient field `F2CycloField r := AdjoinRoot (cycloTri r)` of cardinality
     `2^(2·3^r)` with canonical bit-vector bijection and exact shift-and-XOR multiplication.
2. **Concatenated `RS ∘ Hadamard` Encoder, Clocked `BMPolyTimeFn` Realization, & Johnson Bound
   (`Section 2`, `[CL22-E2]`):**
   - Defines `cl22Enc` for all even and odd `k ≥ 4` via `triDeg k = 2 · 3^r ∈ (k / 6, k / 2]`,
     proves pairwise signed correlation `≤ n · 2^(k - triDeg k)`, and proves the 6-line
     Cauchy–Schwarz Johnson list-decoding bound (`L ≤ 2^(2·(k/16)) / (2·n^2)` at bias
     `n / 2^(k/16)`), together with the 9-character Majority counterexample refuting `O(1/ε)` list
     size (`cl22_e2_hadamard_maj9_counterexample`).
   - Compiles both `cl22EncW` and the generalized Andreev function `cl22AndreevUniformW` into
     `CorePolyTimeFn` / `BMPolyTimeFn` via shift-and-XOR Horner loops (`cl22AndreevUniformW_bmPolyTimeFn`).
3. **Repaired `Lemma 20` (`[CL22-E7]`) & Kolmogorov-Free `Theorem 12` (`Section 3`, `[CL22-E3]`):**
   - Formalizes the `[CL22-E7]` counterexample refuting the paper's `2^(2n/3) / 2^n < 2^(-n/2)` and
     `|H'| ≤ 2^(2n/3)` claims, proves Repaired **Lemma 20** across all `4 ≤ k ≤ n/3` and
     `|H'| ≤ 2^(n/2 + k)` (`badX.card · 2^(n/8) ≤ 2^n`), and proves **Theorem 12** using
     `⌊n / k⌋` exact-`k` pairwise-disjoint blocks (`[CL22-E3]`).
4. **Tight Average-Case Comparator Lower Bounds (`Theorem 1` / `Theorem 11`) & `Section 4`
   Corollaries (`Section 4`, `[CL22-E8]`):**
   - Derives **Theorem 11** (wires `≤ n^(3/2) / (8 · k · √(clog 2 n))`) and **Theorem 1** (gates)
     plus live `CompCircuit` average-case correlation bounds via `lemma6_fixed_labeling_count`.
   - Proves `Section 4` average-case corollaries for deterministic branching programs (`DetBP`,
     `s ≤ n^2 / O(k · log n)`), De Morgan formulas (`DMFormula`), and general `B₂` formulas
     (`B2Formula`, repaired uniform-dictionary size `s ≤ n^2 / O(k · log k)`), together with the
     monotone 2-DNF counterexample witnessing `[CL22-E8]`.
-/

set_option autoImplicit false

namespace PNP.CL22NechiporukAvgCaseCore

open scoped BigOperators
open Polynomial Finset
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMDecidableInP BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_comp core_pair core_append core_eq core_ite core_iteBool
    core_fst core_snd core_headBit core_consBit)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
    core_notW core_orW core_xorW core_out_bound)
open PNP.ImpagliazzoFiveWorldsCore
  (dropUnary dropUnary_eq unaryLe unaryLe_eq core_unaryLe core_unaryId core_zeroRep
    takeUnary takeUnary_eq core_takeUnary core_dropUnary core_revWord revWord revWord_eq
    dotBool core_dotBool)
open PNP.ACDM18UniformBMWordArithCore
  (core_boundedIndexFold_len bmDecidableInP_of_corePolyTimeFn core_unaryConstMul)
open PNP.GR20ComparatorCircuitLowerBoundsCore
open PNP.GR20NechiporukLowerBoundsAndModelsCore
open PNP.ComparatorCircuitValueRobustnessCore (CompCircuit)
open PNP.Hastad98FormulaShrinkCore (DMFormula)

/-! ## Section 1: Irreducible Cyclotomic Trinomials `Φ_{3^{r+1}}(T)` Over `𝔽₂` (`[CL22-E2]`) -/

/-- Exact 3-adic valuation identity (`v₃(2^(2·3^r) - 1) = r + 1`):
for every `r : Nat`, `2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * q` for some `q` not divisible by `3`. -/
theorem three_adic_two_pow_two_mul_three_pow (r : Nat) :
    ∃ q : Nat, 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * q ∧ ¬ (3 ∣ q) := by
  induction r with
  | zero =>
    refine ⟨1, by decide, by decide⟩
  | succ r ih =>
    rcases ih with ⟨q, hq, hnd⟩
    have hpow : 2 ^ (2 * 3 ^ (r + 1)) = (2 ^ (2 * 3 ^ r)) ^ 3 := by
      rw [← Nat.pow_mul]
      congr 1
      ring
    refine ⟨q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3, ?_, ?_⟩
    · rw [hpow, hq]
      have h3 : 3 ^ (2 * r + 1) * 3 = 3 ^ (2 * r + 2) := by
        rw [← Nat.pow_succ]
      have hsq : 3 ^ (r + 1) * 3 ^ (r + 1) = 3 ^ (2 * r + 2) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hcube : 3 ^ (r + 1) * 3 ^ (r + 1) * 3 ^ (r + 1) = 3 ^ (r + 2) * 3 ^ (2 * r + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hexp : (1 + 3 ^ (r + 1) * q) ^ 3 =
          1 + 3 * (3 ^ (r + 1) * q) + 3 * (3 ^ (r + 1) * q) ^ 2 + (3 ^ (r + 1) * q) ^ 3 := by
        ring
      rw [hexp]
      have ht1 : 3 * (3 ^ (r + 1) * q) = 3 ^ (r + 2) * q := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ (r + 1)), ← Nat.pow_succ]
      have ht2 : 3 * (3 ^ (r + 1) * q) ^ 2 = 3 ^ (r + 2) * (3 ^ (r + 1) * q ^ 2) := by
        have : 3 * (3 ^ (r + 1) * q) ^ 2 = (3 ^ (r + 1) * 3) * (3 ^ (r + 1) * q ^ 2) := by ring
        rw [this, ← Nat.pow_succ]
      have ht3 : (3 ^ (r + 1) * q) ^ 3 = 3 ^ (r + 2) * (3 ^ (2 * r + 1) * q ^ 3) := by
        calc (3 ^ (r + 1) * q) ^ 3
            = (3 ^ (r + 1) * 3 ^ (r + 1) * 3 ^ (r + 1)) * q ^ 3 := by ring
          _ = (3 ^ (r + 2) * 3 ^ (2 * r + 1)) * q ^ 3 := by rw [hcube]
          _ = 3 ^ (r + 2) * (3 ^ (2 * r + 1) * q ^ 3) := by ring
      rw [ht1, ht2, ht3]
      ring
    · intro hdvd
      have h1 : 3 ∣ 3 ^ (r + 1) * q ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero r)) _
      have h2 : 3 ∣ 3 ^ (2 * r + 1) * q ^ 3 :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h3 : 3 ∣ 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3 := dvd_add h1 h2
      have hq' : 3 ∣ q := by
        have hrew : q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3 =
            q + (3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by ring
        rw [hrew] at hdvd
        exact (Nat.dvd_add_left h3).mp hdvd
      exact hnd hq'

/-- For every `r : Nat`, `3 ^ (r + 1)` divides `2 ^ (2 * 3 ^ r) - 1` and `3 ^ (r + 2)` does not. -/
theorem three_pow_dvd_and_not_dvd (r : Nat) :
    3 ^ (r + 1) ∣ (2 ^ (2 * 3 ^ r) - 1) ∧ ¬ (3 ^ (r + 2) ∣ (2 ^ (2 * 3 ^ r) - 1)) := by
  rcases three_adic_two_pow_two_mul_three_pow r with ⟨q, hq, hnd⟩
  have hsub : 2 ^ (2 * 3 ^ r) - 1 = 3 ^ (r + 1) * q := by omega
  rw [hsub]
  refine ⟨⟨q, rfl⟩, ?_⟩
  rintro ⟨m, hm⟩
  have hpos : 0 < 3 ^ (r + 1) := by positivity
  have hm' : 3 ^ (r + 1) * q = 3 ^ (r + 1) * (3 * m) := by
    calc 3 ^ (r + 1) * q = 3 ^ (r + 2) * m := hm
      _ = 3 ^ (r + 1) * 3 * m := by rw [Nat.pow_succ]
      _ = 3 ^ (r + 1) * (3 * m) := by ring
  have hqm : q = 3 * m := Nat.eq_of_mul_eq_mul_left hpos hm'
  exact hnd ⟨m, hqm⟩

/-- For every `r : Nat`, `2 ^ (3 ^ r) ≡ 2 (mod 3)`, so `3 ^ (r + 1)` does not divide `2 ^ (3 ^ r) - 1`. -/
theorem not_three_pow_dvd_two_pow_three_pow (r : Nat) :
    ¬ (3 ^ (r + 1) ∣ (2 ^ (3 ^ r) - 1)) := by
  have hmod : 2 ^ (3 ^ r) % 3 = 2 := by
    induction r with
    | zero => decide
    | succ r ih =>
      have hpow : 2 ^ (3 ^ (r + 1)) = (2 ^ (3 ^ r)) ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_mul]
      rw [hpow, Nat.pow_mod, ih]
  intro hdvd
  have h3 : 3 ∣ (2 ^ (3 ^ r) - 1) := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero r)) hdvd
  have hpos : 1 ≤ 2 ^ (3 ^ r) := Nat.one_le_pow _ _ (by decide)
  omega

/-- Every proper divisor of `2 * 3 ^ r` divides either `3 ^ r` or (for `r ≥ 1`) `2 * 3 ^ (r - 1)`. -/
private theorem proper_dvd_two_mul_three_pow {r d : Nat} (hd : d ∣ 2 * 3 ^ r)
    (hlt : d < 2 * 3 ^ r) :
    d ∣ 3 ^ r ∨ (1 ≤ r ∧ d ∣ 2 * 3 ^ (r - 1)) := by
  by_cases h2 : 2 ∣ d
  · rcases h2 with ⟨e, rfl⟩
    have he_dvd : e ∣ 3 ^ r := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
    have he_lt : e < 3 ^ r := by omega
    obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp he_dvd
    have hj_lt : j < r := by
      by_contra hge
      have hje : j = r := by omega
      subst hje; omega
    right
    refine ⟨by omega, ?_⟩
    exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
  · left
    have hcop : Nat.Coprime d 2 :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2 |>.symm
    exact hcop.dvd_of_dvd_mul_left hd

/-- Exact multiplicative order of `2` modulo `3 ^ (r + 1)` is `2 * 3 ^ r`. -/
theorem orderOf_two_zmod_three_pow (r : Nat) :
    orderOf (2 : ZMod (3 ^ (r + 1))) = 2 * 3 ^ r := by
  have hpow1 : (2 : ZMod (3 ^ (r + 1))) ^ (2 * 3 ^ r) = 1 := by
    have hdvd := (three_pow_dvd_and_not_dvd r).1
    have hpos : 1 ≤ 2 ^ (2 * 3 ^ r) := Nat.one_le_pow _ _ (by decide)
    have hcast : ((2 ^ (2 * 3 ^ r) - 1 : Nat) : ZMod (3 ^ (r + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hdvd_ord : orderOf (2 : ZMod (3 ^ (r + 1))) ∣ 2 * 3 ^ r :=
    orderOf_dvd_of_pow_eq_one hpow1
  have hord_pos : 0 < orderOf (2 : ZMod (3 ^ (r + 1))) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * 3 ^ r, by positivity, hpow1⟩)
  have hord_le : orderOf (2 : ZMod (3 ^ (r + 1))) ≤ 2 * 3 ^ r :=
    Nat.le_of_dvd (by positivity) hdvd_ord
  by_contra hne
  have hlt : orderOf (2 : ZMod (3 ^ (r + 1))) < 2 * 3 ^ r := lt_of_le_of_ne hord_le hne
  rcases proper_dvd_two_mul_three_pow hdvd_ord hlt with h1 | ⟨hr1, h2⟩
  · have hpow : (2 : ZMod (3 ^ (r + 1))) ^ (3 ^ r) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h1
    have hpos : 1 ≤ 2 ^ (3 ^ r) := Nat.one_le_pow _ _ (by decide)
    have hzero : ((2 ^ (3 ^ r) - 1 : Nat) : ZMod (3 ^ (r + 1))) = 0 := by
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    exact not_three_pow_dvd_two_pow_three_pow r ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  · have hpow : (2 : ZMod (3 ^ (r + 1))) ^ (2 * 3 ^ (r - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h2
    have hpos : 1 ≤ 2 ^ (2 * 3 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
    have hzero : ((2 ^ (2 * 3 ^ (r - 1)) - 1 : Nat) : ZMod (3 ^ (r + 1))) = 0 := by
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    have hd : 3 ^ (r + 1) ∣ (2 ^ (2 * 3 ^ (r - 1)) - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hsub_eq : r - 1 + 2 = r + 1 := by omega
    rw [← hsub_eq] at hd
    exact (three_pow_dvd_and_not_dvd (r - 1)).2 hd

/-- Explicit cyclotomic trinomial `Φ_{3^{r+1}}(T) = T^(2·3^r) + T^(3^r) + 1` over `ZMod 2`. -/
noncomputable def cycloTri (r : Nat) : Polynomial (ZMod 2) :=
  X ^ (2 * 3 ^ r) + X ^ (3 ^ r) + 1

/-- Leading degree of `cycloTri r` is `2 * 3 ^ r`. -/
theorem cycloTri_natDegree (r : Nat) : (cycloTri r).natDegree = 2 * 3 ^ r := by
  dsimp only [cycloTri]
  have h1 : (X ^ (3 ^ r) + 1 : Polynomial (ZMod 2)).natDegree <
      (X ^ (2 * 3 ^ r) : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_X_pow]
    have hle := natDegree_add_le (X ^ (3 ^ r) : Polynomial (ZMod 2)) 1
    rw [natDegree_X_pow, natDegree_one] at hle
    have hpos : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide)
    omega
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

/-- `cycloTri r` is monic over `ZMod 2`. -/
theorem cycloTri_monic (r : Nat) : (cycloTri r).Monic := by
  dsimp only [cycloTri]
  have h1 : (X ^ (3 ^ r) + 1 : Polynomial (ZMod 2)).degree <
      (X ^ (2 * 3 ^ r) : Polynomial (ZMod 2)).degree := by
    apply degree_lt_degree
    rw [natDegree_X_pow]
    have hle := natDegree_add_le (X ^ (3 ^ r) : Polynomial (ZMod 2)) 1
    rw [natDegree_X_pow, natDegree_one] at hle
    have hpos : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide)
    omega
  rw [add_assoc]
  exact (monic_X_pow (2 * 3 ^ r)).add_of_left h1

/-- `cycloTri r` is nonzero over `ZMod 2`. -/
theorem cycloTri_ne_zero (r : Nat) : cycloTri r ≠ 0 :=
  (cycloTri_monic r).ne_zero

/-- Cardinality of `AdjoinRoot f` over `ZMod 2` for a monic polynomial `f` of degree `d` is `2 ^ d`. -/
private theorem card_adjoinRoot_zmod2 (f : Polynomial (ZMod 2)) (hf : f.Monic) :
    ∃ (_ : Fintype (AdjoinRoot f)), @Fintype.card (AdjoinRoot f) ‹_› = 2 ^ f.natDegree := by
  let b := AdjoinRoot.powerBasis' hf
  have e : AdjoinRoot f ≃ (Fin b.dim → ZMod 2) := b.basis.equivFun.toEquiv
  let _hfin : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin b.dim → ZMod 2) e.symm
  refine ⟨_hfin, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  simp [b, AdjoinRoot.powerBasis'_dim]

/-- Every non-constant polynomial over a field admits an irreducible factor (by strong induction on
`natDegree`). -/
private theorem exists_irreducible_factor_poly {F : Type*} [Field F] :
    ∀ (d : Nat) (p : Polynomial F), p.natDegree = d → 1 ≤ d →
      ∃ f : Polynomial F, Irreducible f ∧ f ∣ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hdeg hd1
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hdeg; omega
    have hnu : ¬ IsUnit p := by
      intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
    by_cases hirr : Irreducible p
    · exact ⟨p, hirr, dvd_refl p⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, hab, hna, hnb⟩ := hirr hnu
      have ha0 : a ≠ 0 := fun h0 => hp0 (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 => hp0 (by rw [hab, h0, mul_zero])
      have ha_pos : 1 ≤ a.natDegree := by
        by_contra h0
        have ha_deg : a.natDegree = 0 := by omega
        exact hna (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha_deg]; rfl))
      have hb_pos : 1 ≤ b.natDegree := by
        by_contra h0
        have hb_deg : b.natDegree = 0 := by omega
        exact hnb (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb_deg]; rfl))
      have hsum : a.natDegree + b.natDegree = d := by
        rw [← hdeg, hab, natDegree_mul ha0 hb0]
      obtain ⟨f, hfirr, hfdvd⟩ := ih a.natDegree (by omega) a rfl ha_pos
      exact ⟨f, hfirr, dvd_trans hfdvd ⟨b, hab⟩⟩

/-- Every nonzero element of `ZMod 2` equals `1`. -/
private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- In `ZMod 2`, negation is the identity (`-a = a`). -/
private theorem zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

/-- **Irreducibility of Cyclotomic Trinomials Over `𝔽₂` (`[CL22-E2]`):**
for every `r : Nat`, `Φ_{3^{r+1}}(T) = T^(2·3^r) + T^(3^r) + 1` is irreducible in `(ZMod 2)[T]`. -/
theorem cycloTri_irreducible (r : Nat) : Irreducible (cycloTri r) := by
  have hne : cycloTri r ≠ 0 := cycloTri_ne_zero r
  have hdeg : (cycloTri r).natDegree = 2 * 3 ^ r := cycloTri_natDegree r
  have hdeg1 : 1 ≤ 2 * 3 ^ r := by
    have : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide)
    omega
  obtain ⟨f, hfirr, hfdvd⟩ := exists_irreducible_factor_poly (2 * 3 ^ r) (cycloTri r) hdeg hdeg1
  have hf_ne0 : f ≠ 0 := hfirr.ne_zero
  have hf_monic : f.Monic := zmod2_eq_one_of_ne_zero (leadingCoeff_ne_zero.mpr hf_ne0)
  have hfd_pos : 0 < f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    have hu : IsUnit f := isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hf_ne0, hd0]; rfl)
    exact hfirr.not_isUnit hu
  have hfd_le : f.natDegree ≤ 2 * 3 ^ r := by
    rw [← hdeg]
    exact natDegree_le_of_dvd hfdvd hne
  -- Work inside the finite field `K = AdjoinRoot f` of cardinality `2 ^ f.natDegree`.
  let _ : Fact (Irreducible f) := ⟨hfirr⟩
  obtain ⟨hfin, hcard⟩ := card_adjoinRoot_zmod2 f hf_monic
  let _ : Fintype (AdjoinRoot f) := hfin
  let α : AdjoinRoot f := AdjoinRoot.root f
  have htri_zero : α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1 = 0 := by
    rcases hfdvd with ⟨g, hg⟩
    have h1 : aeval α (cycloTri r) = 0 := by
      rw [hg, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [cycloTri] using h1
  have hpow_3r1 : α ^ (3 ^ (r + 1)) = 1 := by
    have hfac : α ^ (3 ^ (r + 1)) - 1 = (α ^ (3 ^ r) - 1) * (α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1) := by
      have h2 : (α ^ (3 ^ r)) ^ 2 = α ^ (2 * 3 ^ r) := by
        rw [← pow_mul]; congr 1; ring
      have h3 : (α ^ (3 ^ r)) ^ 3 = α ^ (3 ^ (r + 1)) := by
        rw [Nat.pow_succ, pow_mul]
      calc α ^ (3 ^ (r + 1)) - 1 = (α ^ (3 ^ r)) ^ 3 - 1 := by rw [h3]
        _ = (α ^ (3 ^ r) - 1) * ((α ^ (3 ^ r)) ^ 2 + α ^ (3 ^ r) + 1) := by ring
        _ = (α ^ (3 ^ r) - 1) * (α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1) := by rw [h2]
    rw [htri_zero, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity : 3 ^ (r + 1) ≠ 0)] at hpow_3r1
    exact zero_ne_one hpow_3r1
  have hpow_3r_ne1 : α ^ (3 ^ r) ≠ 1 := by
    intro h1
    have h2 : α ^ (2 * 3 ^ r) = 1 := by
      rw [mul_comm, pow_mul, h1, one_pow]
    rw [h2, h1] at htri_zero
    have hchar : (1 : AdjoinRoot f) + 1 = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc (1 : AdjoinRoot f) + 1 = algebraMap (ZMod 2) (AdjoinRoot f) ((1 : ZMod 2) + 1) := by
            simp
        _ = 0 := by rw [h11, map_zero]
    have h10 : (1 : AdjoinRoot f) = 0 := by
      calc (1 : AdjoinRoot f) = (1 + 1) + 1 := by rw [hchar, zero_add]
        _ = 0 := htri_zero
    exact one_ne_zero h10
  -- Hence the multiplicative order of `α` in `Kˣ` is `3 ^ (r + 1)`.
  let u : (AdjoinRoot f)ˣ := Units.mk0 α hα_ne0
  have hu_pow : u ^ (3 ^ (r + 1)) = 1 := by
    ext; simpa [u] using hpow_3r1
  have hu_dvd : orderOf u ∣ 3 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hu_pow
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hu_dvd
  have hj_full : j = r + 1 := by
    by_contra hne_j
    have hj_le_r : j ≤ r := by omega
    have hdiv_r : orderOf u ∣ 3 ^ r := by rw [hj_eq]; exact Nat.pow_dvd_pow 3 hj_le_r
    have hu_r : u ^ (3 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv_r
    exact hpow_3r_ne1 (by simpa [u] using congrArg Units.val hu_r)
  have hord_u : orderOf u = 3 ^ (r + 1) := by rw [hj_eq, hj_full]
  -- By Lagrange's theorem, `3 ^ (r + 1) ∣ |Kˣ| = 2 ^ f.natDegree - 1`.
  have hcard_units : Fintype.card (AdjoinRoot f)ˣ = 2 ^ f.natDegree - 1 := by
    rw [Fintype.card_units, hcard]
  have h3_dvd : 3 ^ (r + 1) ∣ 2 ^ f.natDegree - 1 := by
    rw [← hord_u, ← hcard_units]
    exact orderOf_dvd_card
  have h2pow_eq1 : (2 : ZMod (3 ^ (r + 1))) ^ f.natDegree = 1 := by
    have hpos : 1 ≤ 2 ^ f.natDegree := Nat.one_le_pow _ _ (by decide)
    have hzero : ((2 ^ f.natDegree - 1 : Nat) : ZMod (3 ^ (r + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h3_dvd
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hzero
    exact sub_eq_zero.mp hzero
  have hdvd_deg : 2 * 3 ^ r ∣ f.natDegree := by
    rw [← orderOf_two_zmod_three_pow r]
    exact orderOf_dvd_of_pow_eq_one h2pow_eq1
  have hdeg_ge : 2 * 3 ^ r ≤ f.natDegree := Nat.le_of_dvd hfd_pos hdvd_deg
  have hdeg_eq : f.natDegree = 2 * 3 ^ r := le_antisymm hfd_le hdeg_ge
  rcases hfdvd with ⟨g, hg⟩
  have hg_ne0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hne hg
  have hg_deg : g.natDegree = 0 := by
    have hadd := congrArg Polynomial.natDegree hg
    rw [hdeg, natDegree_mul hf_ne0 hg_ne0, hdeg_eq] at hadd
    omega
  have hg_unit : IsUnit g := isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree hg_ne0, hg_deg]; rfl)
  rw [hg]
  rcases hg_unit with ⟨u, rfl⟩
  rw [irreducible_iff]
  refine ⟨fun hu => hfirr.not_isUnit (isUnit_of_mul_isUnit_left hu), fun a b hab => ?_⟩
  have hf_eq : f = a * (b * ↑u⁻¹) := by
    calc f = f * ↑u * ↑u⁻¹ := by simp
      _ = a * b * ↑u⁻¹ := by rw [hab]
      _ = a * (b * ↑u⁻¹) := by ring
  rcases hfirr.isUnit_or_isUnit hf_eq with ha | hbu
  · exact Or.inl ha
  · refine Or.inr ?_
    have hb : b = (b * ↑u⁻¹) * ↑u := by simp
    rw [hb]
    exact hbu.mul u.isUnit

/-- Explicit finite field `𝔽_{2^(2·3^r)} = 𝔽₂[T] / (Φ_{3^{r+1}}(T))`. -/
abbrev F2CycloField (r : Nat) : Type := AdjoinRoot (cycloTri r)

/-- Irreducibility fact instance giving `Field (F2CycloField r)` via `AdjoinRoot.instField`. -/
instance instFactCycloTriIrreducible (r : Nat) : Fact (Irreducible (cycloTri r)) :=
  ⟨cycloTri_irreducible r⟩

/-- Canonical `Bool → ZMod 2` embedding (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Canonical `ZMod 2 → Bool` projection (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x ≠ 0)

/-- `boolToZMod2` and `zmod2ToBool` are mutual inverses and preserve XOR/addition. -/
theorem boolToZMod2_props (a b : Bool) (x : ZMod 2) :
    zmod2ToBool (boolToZMod2 a) = a ∧
    boolToZMod2 (zmod2ToBool x) = x ∧
    boolToZMod2 (Bool.xor a b) = boolToZMod2 a + boolToZMod2 b ∧
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  refine ⟨by cases a <;> decide, by fin_cases x <;> rfl,
    by cases a <;> cases b <;> decide, by cases a <;> cases b <;> decide⟩

/-- Converts a bit-vector `v : Fin (2 * 3 ^ r) → Bool` into its polynomial `< 2·3^r` over `ZMod 2`. -/
noncomputable def vecToPoly {r : Nat} (v : Fin (2 * 3 ^ r) → Bool) : Polynomial (ZMod 2) :=
  ∑ i : Fin (2 * 3 ^ r), C (boolToZMod2 (v i)) * X ^ i.1

/-- Converts a bit-vector `v : Fin (2 * 3 ^ r) → Bool` into `F2CycloField r` via `AdjoinRoot.mk`. -/
noncomputable def vecToF2Cyclo {r : Nat} (v : Fin (2 * 3 ^ r) → Bool) : F2CycloField r :=
  AdjoinRoot.mk (cycloTri r) (vecToPoly v)

/-- Degree bound for `vecToPoly v`: strictly less than `2 * 3 ^ r`. -/
theorem vecToPoly_degree_lt {r : Nat} (v : Fin (2 * 3 ^ r) → Bool) :
    (vecToPoly v).degree < (cycloTri r).degree := by
  rw [degree_eq_natDegree (cycloTri_ne_zero r), cycloTri_natDegree]
  refine lt_of_le_of_lt (degree_sum_le Finset.univ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  by_cases hvi : v i = true
  · rw [hvi]
    have h1 : boolToZMod2 true = 1 := rfl
    rw [h1, map_one, one_mul, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr i.2
  · have h0 : v i = false := Bool.eq_false_iff.mpr hvi
    rw [h0]
    have h0' : boolToZMod2 false = 0 := rfl
    rw [h0', map_zero, zero_mul, degree_zero]
    exact WithBot.bot_lt_coe _

/-- Coefficient readout for `vecToPoly v`. -/
theorem coeff_vecToPoly {r : Nat} (v : Fin (2 * 3 ^ r) → Bool) (i : Fin (2 * 3 ^ r)) :
    (vecToPoly v).coeff i.1 = boolToZMod2 (v i) := by
  dsimp only [vecToPoly]
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro j _ hji
    simp [coeff_C_mul, coeff_X_pow, Fin.val_ne_of_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `vecToF2Cyclo` is injective on `Fin (2 * 3 ^ r) → Bool`. -/
theorem vecToF2Cyclo_injective (r : Nat) :
    Function.Injective (@vecToF2Cyclo r) := by
  intro u v huv
  have hsub : AdjoinRoot.mk (cycloTri r) (vecToPoly u - vecToPoly v) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr huv
  have hdvd : cycloTri r ∣ vecToPoly u - vecToPoly v :=
    (AdjoinRoot.mk_eq_zero).mp hsub
  have hzero : vecToPoly u - vecToPoly v = 0 := by
    by_contra hne
    have hle : (cycloTri r).degree ≤ (vecToPoly u - vecToPoly v).degree :=
      degree_le_of_dvd hdvd hne
    have hlt : (vecToPoly u - vecToPoly v).degree < (cycloTri r).degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (vecToPoly_degree_lt u) (vecToPoly_degree_lt v))
    exact not_lt_of_ge hle hlt
  have heq : vecToPoly u = vecToPoly v := sub_eq_zero.mp hzero
  funext i
  have hc := congrArg (fun p => p.coeff i.1) heq
  rw [coeff_vecToPoly, coeff_vecToPoly] at hc
  have := congrArg zmod2ToBool hc
  simpa [(boolToZMod2_props (u i) false 0).1, (boolToZMod2_props (v i) false 0).1] using this

/-- `vecToF2Cyclo` is bijective (`(Fin (2 * 3 ^ r) → Bool) ≃ F2CycloField r`). -/
theorem vecToF2Cyclo_bijective (r : Nat) :
    Function.Bijective (@vecToF2Cyclo r) := by
  obtain ⟨hfin, hcard⟩ := card_adjoinRoot_zmod2 (cycloTri r) (cycloTri_monic r)
  let _ : Fintype (F2CycloField r) := hfin
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨vecToF2Cyclo_injective r, ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcard, cycloTri_natDegree]

/-- Bitwise XOR of two `2 * 3 ^ r`-bit vectors represents addition in `F2CycloField r`. -/
def xorVec {m : Nat} (u v : Fin m → Bool) : Fin m → Bool :=
  fun i => Bool.xor (u i) (v i)

/-- `vecToF2Cyclo (xorVec u v) = vecToF2Cyclo u + vecToF2Cyclo v`. -/
theorem vecToF2Cyclo_xor {r : Nat} (u v : Fin (2 * 3 ^ r) → Bool) :
    vecToF2Cyclo (xorVec u v) = vecToF2Cyclo u + vecToF2Cyclo v := by
  dsimp only [vecToF2Cyclo]
  rw [← map_add]
  congr 1
  dsimp only [vecToPoly, xorVec]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(boolToZMod2_props (u i) (v i) 0).2.2.1, map_add, add_mul]

/-- Multiplication by `T` modulo `Φ_{3^{r+1}}(T) = T^(2·3^r) + T^(3^r) + 1` on `2·3^r`-bit vectors:
shifts left by one bit and XORs the shifted-out top bit into positions `0` and `3^r`. -/
def shiftModTriVec {r : Nat} (u : Fin (2 * 3 ^ r) → Bool) : Fin (2 * 3 ^ r) → Bool :=
  let top := u ⟨2 * 3 ^ r - 1, by have : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide); omega⟩
  fun i =>
    if h0 : i.1 = 0 then top
    else if i.1 = 3 ^ r then Bool.xor (u ⟨i.1 - 1, by omega⟩) top
    else u ⟨i.1 - 1, by omega⟩

/-- Exact algebraic soundness of `shiftModTriVec`: multiplying by `AdjoinRoot.root (cycloTri r)`. -/
theorem vecToF2Cyclo_shiftModTriVec {r : Nat} (u : Fin (2 * 3 ^ r) → Bool) :
    vecToF2Cyclo (shiftModTriVec u) = AdjoinRoot.root (cycloTri r) * vecToF2Cyclo u := by
  have h3pos : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide)
  set top := u ⟨2 * 3 ^ r - 1, by omega⟩
  -- Prove polynomial congruence: `vecToPoly (shiftModTriVec u) + X * vecToPoly u = C (boolToZMod2 top) * cycloTri r`.
  have hpoly : vecToPoly (shiftModTriVec u) - X * vecToPoly u =
      C (boolToZMod2 top) * cycloTri r := by
    ext k
    rw [coeff_sub, coeff_C_mul]
    have hX : (X * vecToPoly u).coeff k = if k = 0 then 0 else (vecToPoly u).coeff (k - 1) := by
      cases k with
      | zero => simp
      | succ m => simp [coeff_X_mul]
    have hcoeff_vec : ∀ (w : Fin (2 * 3 ^ r) → Bool) (j : Nat),
        (vecToPoly w).coeff j = if h : j < 2 * 3 ^ r then boolToZMod2 (w ⟨j, h⟩) else 0 := by
      intro w j
      by_cases hj : j < 2 * 3 ^ r
      · rw [dite_eq_left hj]; exact coeff_vecToPoly w ⟨j, hj⟩
      · rw [dite_eq_right hj]
        apply coeff_eq_zero_of_degree_lt
        calc (vecToPoly w).degree < (cycloTri r).degree := vecToPoly_degree_lt w
          _ = (2 * 3 ^ r : Nat) := by
            rw [degree_eq_natDegree (cycloTri_ne_zero r), cycloTri_natDegree]
          _ ≤ (j : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hj)
    have hcyclo : (cycloTri r).coeff k =
        (if k = 2 * 3 ^ r then 1 else 0) + (if k = 3 ^ r then 1 else 0) +
        (if k = 0 then 1 else 0) := by
      simp [cycloTri, coeff_X_pow, coeff_one]
    rw [hX, hcoeff_vec, hcoeff_vec, hcyclo]
    by_cases hk0 : k = 0
    · subst hk0
      have hne1 : (0 : Nat) ≠ 2 * 3 ^ r := by omega
      have hne2 : (0 : Nat) ≠ 3 ^ r := by omega
      have hlt : 0 < 2 * 3 ^ r := by omega
      simp [shiftModTriVec, top, hne1, hne2, hlt]
    · by_cases hk3 : k = 3 ^ r
      · subst hk3
        have hne1 : 3 ^ r ≠ 2 * 3 ^ r := by omega
        have hlt1 : 3 ^ r < 2 * 3 ^ r := by omega
        have hlt2 : 3 ^ r - 1 < 2 * 3 ^ r := by omega
        simp only [hk0, hne1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte, shiftModTriVec, top]
        rw [(boolToZMod2_props _ _ 0).2.2.1]
        ring
      · by_cases hk23 : k = 2 * 3 ^ r
        · subst hk23
          have hnot : ¬ (2 * 3 ^ r < 2 * 3 ^ r) := Nat.lt_irrefl _
          have hlt2 : 2 * 3 ^ r - 1 < 2 * 3 ^ r := by omega
          have hne3 : 2 * 3 ^ r ≠ 3 ^ r := by omega
          simp only [hk0, hnot, hlt2, hne3, ↓reduceIte, ↓reduceDIte, top, zero_sub,
            add_zero, mul_one]
          exact zmod2_neg_eq_self _
        · by_cases hklt : k < 2 * 3 ^ r
          · have hlt2 : k - 1 < 2 * 3 ^ r := by omega
            simp [hk0, hk3, hk23, hklt, hlt2, shiftModTriVec]
          · have hnot2 : ¬ (k - 1 < 2 * 3 ^ r) := by omega
            simp [hk0, hk3, hk23, hklt, hnot2]
  have hmk := congrArg (AdjoinRoot.mk (cycloTri r)) hpoly
  rw [map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero] at hmk
  exact sub_eq_zero.mp hmk

/-! ## Section 2: Explicit Concatenated `RS ∘ Hadamard` Encoder, Johnson Bound, & `BMPolyTimeFn` -/

/-- Multiplication of two `2 * 3 ^ r`-bit vectors in `𝔽₂[T] / (Φ_{3^{r+1}}(T))` via shift-and-XOR
Horner accumulation (`∑_{j=0}^{m-1} a_j · (T^j · u)`). -/
def mulModTriVec {r : Nat} (a u : Fin (2 * 3 ^ r) → Bool) : Fin (2 * 3 ^ r) → Bool :=
  let m := 2 * 3 ^ r
  ((List.finRange m).foldl
    (fun (st : (Fin m → Bool) × (Fin m → Bool)) (j : Fin m) =>
      let acc := if a j then xorVec st.1 st.2 else st.1
      (acc, shiftModTriVec st.2))
    (fun _ => false, u)).1

/-- Exact algebraic soundness of `mulModTriVec`: computes exact multiplication in `F2CycloField r`. -/
theorem vecToF2Cyclo_mulModTriVec {r : Nat} (a u : Fin (2 * 3 ^ r) → Bool) :
    vecToF2Cyclo (mulModTriVec a u) = vecToF2Cyclo a * vecToF2Cyclo u := by
  let m := 2 * 3 ^ r
  let step : ((Fin m → Bool) × (Fin m → Bool)) → Fin m → ((Fin m → Bool) × (Fin m → Bool)) :=
    fun st j => (if a j then xorVec st.1 st.2 else st.1, shiftModTriVec st.2)
  have hinv : ∀ (t : Nat) (ht : t ≤ m),
      let st := ((List.finRange m).take t).foldl step (fun _ => false, u)
      vecToF2Cyclo st.1 =
        (∑ j ∈ (Finset.univ.filter fun j : Fin m => j.1 < t),
          AdjoinRoot.mk (cycloTri r) (C (boolToZMod2 (a j)) * X ^ j.1)) * vecToF2Cyclo u ∧
      vecToF2Cyclo st.2 = (AdjoinRoot.root (cycloTri r)) ^ t * vecToF2Cyclo u := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil, pow_zero, one_mul]
      refine ⟨?_, trivial⟩
      have hzero : vecToF2Cyclo (r := r) (fun _ => false) = 0 := by
        dsimp only [vecToF2Cyclo, vecToPoly]
        have h0 : (∑ i : Fin m, C (boolToZMod2 false) * X ^ i.1) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have : boolToZMod2 false = 0 := rfl
          rw [this, map_zero, zero_mul]
        rw [h0, map_zero]
      have hemp : (Finset.univ.filter fun j : Fin m => j.1 < 0) = ∅ := by
        ext j; simp
      rw [hzero, hemp, Finset.sum_empty, zero_mul]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let l := List.finRange m
      have ht_lt : t < l.length := by simp [l, m]; omega
      change let st := (l.take (t + 1)).foldl step (fun _ => false, u); _
      rw [List.take_succ_eq_append_getElem ht_lt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st0 := (l.take t).foldl step (fun _ => false, u)
      have hget : l[t]'ht_lt = ⟨t, by omega⟩ := by simp [l]
      rw [hget]
      dsimp only [step]
      have hpow_next : vecToF2Cyclo (shiftModTriVec st0.2) =
          (AdjoinRoot.root (cycloTri r)) ^ (t + 1) * vecToF2Cyclo u := by
        rw [vecToF2Cyclo_shiftModTriVec, hprev.2, ← mul_assoc, pow_succ']
      refine ⟨?_, hpow_next⟩
      have hfilt : (Finset.univ.filter fun j : Fin m => j.1 < t + 1) =
          insert (⟨t, by omega⟩ : Fin m) (Finset.univ.filter fun j : Fin m => j.1 < t) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨t, by omega⟩ : Fin m) ∉
          (Finset.univ.filter fun j : Fin m => j.1 < t) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, add_mul, ← hprev.1]
      have hterm : AdjoinRoot.mk (cycloTri r) (C (boolToZMod2 (a ⟨t, by omega⟩)) * X ^ t) *
          vecToF2Cyclo u =
          if a ⟨t, by omega⟩ then vecToF2Cyclo st0.2 else 0 := by
        cases ha : a ⟨t, by omega⟩
        · have h0 : boolToZMod2 false = 0 := rfl
          simp [h0]
        · have h1 : boolToZMod2 true = 1 := rfl
          simp only [h1, map_one, one_mul, map_pow, ↓reduceIte, hprev.2]
          rfl
      cases ha : a ⟨t, by omega⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
        rw [hterm, zero_add]
      · simp only [ha, ↓reduceIte] at hterm ⊢
        rw [vecToF2Cyclo_xor, hterm, add_comm]
  have hfull := (hinv m le_rfl).1
  rw [List.take_of_length_le (by simp [m])] at hfull
  have hall : (Finset.univ.filter fun j : Fin m => j.1 < m) = Finset.univ := by
    ext j; simp
  rw [hall] at hfull
  dsimp only [mulModTriVec]
  rw [hfull]
  congr 1
  dsimp only [vecToF2Cyclo, vecToPoly]
  rw [map_sum]

/-- Adds a Boolean constant `b` (embedded as `0` or `1` in `𝔽₂`) into bit `0` of a `2·3^r`-bit vector. -/
def addBit0Vec {r : Nat} (v : Fin (2 * 3 ^ r) → Bool) (b : Bool) : Fin (2 * 3 ^ r) → Bool :=
  fun i => if i.1 = 0 then Bool.xor (v i) b else v i

/-- `vecToF2Cyclo (addBit0Vec v b) = vecToF2Cyclo v + algebraMap (ZMod 2) _ (boolToZMod2 b)`. -/
theorem vecToF2Cyclo_addBit0Vec {r : Nat} (v : Fin (2 * 3 ^ r) → Bool) (b : Bool) :
    vecToF2Cyclo (addBit0Vec v b) =
      vecToF2Cyclo v + AdjoinRoot.mk (cycloTri r) (C (boolToZMod2 b)) := by
  let e0 : Fin (2 * 3 ^ r) → Bool := fun i => if i.1 = 0 then b else false
  have heq : addBit0Vec v b = xorVec v e0 := by
    funext i; dsimp only [addBit0Vec, xorVec, e0]
    by_cases h0 : i.1 = 0
    · simp [h0]
    · simp [h0]
  rw [heq, vecToF2Cyclo_xor]
  congr 1
  dsimp only [vecToF2Cyclo, vecToPoly]
  congr 1
  have h0_lt : 0 < 2 * 3 ^ r := by have : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide); omega
  calc ∑ i : Fin (2 * 3 ^ r), C (boolToZMod2 (e0 i)) * X ^ i.1
      = C (boolToZMod2 (e0 ⟨0, h0_lt⟩)) * X ^ (⟨0, h0_lt⟩ : Fin (2 * 3 ^ r)).1 := by
        refine Finset.sum_eq_single (⟨0, h0_lt⟩ : Fin (2 * 3 ^ r)) ?_ ?_
        · intro j _ hj
          have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          simp only [e0, ite_eq_right hne, boolToZMod2, Bool.false_eq_true, ↓reduceIte, map_zero,
            zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = C (boolToZMod2 b) := by simp [e0]

/-- Message polynomial `P_x(Z) = ∑_{j < n} x_j Z^j` over `F2CycloField r`. -/
noncomputable def msgPoly (r n : Nat) (x : Fin n → Bool) : Polynomial (F2CycloField r) :=
  ∑ j : Fin n, C (AdjoinRoot.mk (cycloTri r) (C (boolToZMod2 (x j)))) * X ^ j.1

/-- `msgPoly r n` is injective on `Fin n → Bool`. -/
theorem msgPoly_injective (r n : Nat) : Function.Injective (msgPoly r n) := by
  intro x y hxy
  funext j
  have hc := congrArg (fun p => p.coeff j.1) hxy
  dsimp only [msgPoly] at hc
  rw [finsetSum_coeff, finsetSum_coeff] at hc
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hc
  · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] at hc
    cases hx : x j <;> cases hy : y j
    · rfl
    · rw [hx, hy] at hc
      simp [boolToZMod2] at hc
    · rw [hx, hy] at hc
      simp [boolToZMod2] at hc
    · rfl
  · intro i _ hij; simp [coeff_C_mul, coeff_X_pow, Fin.val_ne_of_ne (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ j) h
  · intro i _ hij; simp [coeff_C_mul, coeff_X_pow, Fin.val_ne_of_ne (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Degree of `msgPoly r n x` is strictly less than `n` whenever `1 ≤ n`. -/
theorem msgPoly_natDegree_lt {r n : Nat} (hn : 1 ≤ n) (x : Fin n → Bool) :
    (msgPoly r n x).natDegree < n := by
  have hle : (msgPoly r n x).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    dsimp only [msgPoly]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : d ≠ j.1 := by omega
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
  omega

/-- Horner evaluation of `P_x(a)` on bit-vectors in `𝔽₂[T] / (Φ_{3^{r+1}}(T))`:
processes `x_{n-1}, x_{n-2}, ..., x_0` by `acc ↦ a * acc + x_j`. -/
def hornerTriVec {r n : Nat} (x : Fin n → Bool) (a : Fin (2 * 3 ^ r) → Bool) :
    Fin (2 * 3 ^ r) → Bool :=
  (List.finRange n).foldr
    (fun j acc => addBit0Vec (mulModTriVec a acc) (x j))
    (fun _ => false)

/-- Exact algebraic soundness of `hornerTriVec`: equals `Polynomial.eval (vecToF2Cyclo a) (msgPoly r n x)`. -/
theorem vecToF2Cyclo_hornerTriVec {r n : Nat} (x : Fin n → Bool) (a : Fin (2 * 3 ^ r) → Bool) :
    vecToF2Cyclo (hornerTriVec x a) = (msgPoly r n x).eval (vecToF2Cyclo a) := by
  have hgen : ∀ (m : Nat) (y : Fin m → Bool),
      vecToF2Cyclo (hornerTriVec y a) = (msgPoly r m y).eval (vecToF2Cyclo a) := by
    intro m
    induction m with
    | zero =>
      intro y
      dsimp only [hornerTriVec, msgPoly]
      simp only [List.finRange_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.sum_empty,
        eval_zero]
      dsimp only [vecToF2Cyclo, vecToPoly]
      have h0 : (∑ i : Fin (2 * 3 ^ r), C (boolToZMod2 false) * X ^ i.1) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have : boolToZMod2 false = 0 := rfl
        rw [this, map_zero, zero_mul]
      rw [h0, map_zero]
    | succ m ih =>
      intro y
      dsimp only [hornerTriVec]
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      have htail := ih (fun j => y j.succ)
      dsimp only [hornerTriVec] at htail
      rw [vecToF2Cyclo_addBit0Vec, vecToF2Cyclo_mulModTriVec, htail]
      dsimp only [msgPoly]
      rw [Fin.sum_univ_succ, eval_add, eval_mul, eval_C, Fin.val_zero, pow_zero, eval_one,
        mul_one, add_comm]
      congr 1
      rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ', eval_mul, eval_C, eval_pow, eval_X]
      ring
  exact hgen n x

/-- Selects the cyclotomic exponent `r` for block length `k`: the largest `r ≤ k` such that
`2 * 3 ^ r ≤ k / 2` (defaults to `0` when `k < 4`). -/
def triExp (k : Nat) : Nat :=
  (List.range (k + 1)).foldl (fun best r => if 2 * 3 ^ r ≤ k / 2 then r else best) 0

/-- Field extension degree `M₁(k) = 2 * 3 ^ (triExp k)`. -/
abbrev triDeg (k : Nat) : Nat := 2 * 3 ^ (triExp k)

/-- Exact degree bounds for `triDeg k`: for every `k ≥ 4`, `2 ≤ triDeg k ≤ k / 2` and
`k < 6 * triDeg k` (hence `2 * (k / 16) < triDeg k` unconditionally!). -/
theorem triDeg_bounds {k : Nat} (hk : 4 ≤ k) :
    2 ≤ triDeg k ∧ triDeg k ≤ k / 2 ∧ k < 6 * triDeg k ∧ 2 * (k / 16) < triDeg k := by
  have hfold : ∀ (m : Nat),
      let r := (List.range (m + 1)).foldl (fun best t => if 2 * 3 ^ t ≤ k / 2 then t else best) 0
      2 * 3 ^ r ≤ k / 2 ∧ ∀ t ≤ m, 2 * 3 ^ t ≤ k / 2 → t ≤ r := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil, pow_zero, mul_one]
      have h2 : 2 ≤ k / 2 := by omega
      rw [ite_eq_left h2]
      exact ⟨h2, fun t ht _ => by omega⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set r0 := (List.range (m + 1)).foldl (fun best t => if 2 * 3 ^ t ≤ k / 2 then t else best) 0
      by_cases hfit : 2 * 3 ^ (m + 1) ≤ k / 2
      · rw [ite_eq_left hfit]
        exact ⟨hfit, fun t ht _ => ht⟩
      · rw [ite_eq_right hfit]
        refine ⟨ih.1, fun t ht hle => ?_⟩
        by_cases htm : t ≤ m
        · exact ih.2 t htm hle
        · have heq : t = m + 1 := by omega
          subst heq; exact absurd hle hfit
  have hbase := hfold k
  have hle : triDeg k ≤ k / 2 := hbase.1
  have hge2 : 2 ≤ triDeg k := by
    dsimp only [triDeg]
    have : 1 ≤ 3 ^ triExp k := Nat.one_le_pow _ _ (by decide)
    omega
  have hr_lt : triExp k < k := by
    have hpow_gt : ∀ t : Nat, t < 2 * 3 ^ t := by
      intro t; induction t with
      | zero => decide
      | succ t iht => rw [Nat.pow_succ]; omega
    have := hpow_gt (triExp k)
    dsimp only [triDeg] at hle
    omega
  have hgt_next : k / 2 < 2 * 3 ^ (triExp k + 1) := by
    by_contra hnot
    have hle' : 2 * 3 ^ (triExp k + 1) ≤ k / 2 := Nat.le_of_not_lt hnot
    have hge := hbase.2 (triExp k + 1) (by omega) hle'
    change triExp k + 1 ≤ triExp k at hge
    omega
  have h6 : k < 6 * triDeg k := by
    dsimp only [triDeg]
    have h3 : 2 * 3 ^ (triExp k + 1) = 3 * (2 * 3 ^ triExp k) := by rw [Nat.pow_succ]; ring
    omega
  refine ⟨hge2, hle, h6, by omega⟩

/-- Bitwise GF(2) inner product of two `m`-bit vectors. -/
def vecDotBool {m : Nat} (u v : Fin m → Bool) : Bool :=
  (List.finRange m).foldl (fun acc j => Bool.xor acc (u j && v j)) false

/-- **Explicit Concatenated `RS ∘ Hadamard` Encoder (`CL '22` Repaired `Theorem 9`, `[CL22-E2]`):**
for `k ≥ 4` (with `M₁ = triDeg k ≤ k / 2`), interprets the first `M₁` bits of `z : Fin k → Bool`
as an evaluation point `a ∈ F2CycloField (triExp k)`, evaluates `P_x(a)` via `hornerTriVec`, and
takes the GF(2) inner product with the next `M₁` bits of `z`. -/
def cl22Enc (n k : Nat) (hk : 4 ≤ k) (x : Fin n → Bool) (z : Fin k → Bool) : Bool :=
  let m1 := triDeg k
  have hm1 : 2 * m1 ≤ k := by have := (triDeg_bounds hk).2.1; omega
  let a : Fin m1 → Bool := fun j => z ⟨j.1, by omega⟩
  let b : Fin m1 → Bool := fun j => z ⟨m1 + j.1, by omega⟩
  vecDotBool (hornerTriVec x a) b

/-- Signed Boolean character `pmBool b = (-1)^b` (`false ↦ +1`, `true ↦ -1`). -/
def pmBool (b : Bool) : Int := if b then -1 else 1

/-- Multiplicative character identities for `pmBool` (`pmBool b = (-1)^b`). -/
theorem pmBool_props (a b : Bool) :
    pmBool (Bool.xor a b) = pmBool a * pmBool b ∧
    pmBool a * pmBool b = (if a = b then 1 else -1) ∧
    pmBool a * pmBool a = 1 := by
  refine ⟨by cases a <;> cases b <;> decide, by cases a <;> cases b <;> decide,
    by cases a <;> decide⟩

/-- Hadamard orthogonality: for any nonzero `u : Fin m → Bool`, `∑ b, pmBool (vecDotBool u b) = 0`. -/
theorem hadamard_sum_eq_zero {m : Nat} (u : Fin m → Bool) (hu : ∃ i : Fin m, u i = true) :
    ∑ b : Fin m → Bool, pmBool (vecDotBool u b) = 0 := by
  rcases hu with ⟨i0, hi0⟩
  let flip : (Fin m → Bool) → (Fin m → Bool) :=
    fun b j => if j = i0 then !b j else b j
  have hflip_inv : ∀ b, flip (flip b) = b := by
    intro b; funext j; dsimp only [flip]
    by_cases hj : j = i0 <;> simp [hj]
  have hdot_flip : ∀ b : Fin m → Bool, vecDotBool u (flip b) = !(vecDotBool u b) := by
    intro b
    have hfold_init : ∀ (l : List (Fin m)) (f : Fin m → Bool) (c : Bool),
        l.foldl (fun acc j => Bool.xor acc (f j)) c =
          Bool.xor c (l.foldl (fun acc j => Bool.xor acc (f j)) false) := by
      intro l f
      induction l with
      | nil => intro c; simp
      | cons hd tl ih =>
        intro c
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (Bool.xor c (f hd)), ih (f hd), Bool.xor_assoc]
    have hgen : ∀ (l : List (Fin m)), l.Nodup →
        l.foldl (fun acc j => Bool.xor acc (u j && flip b j)) false =
          if i0 ∈ l then !(l.foldl (fun acc j => Bool.xor acc (u j && b j)) false)
          else l.foldl (fun acc j => Bool.xor acc (u j && b j)) false := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hnd
        have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, Bool.false_xor]
        rw [hfold_init tl (fun j => u j && flip b j), hfold_init tl (fun j => u j && b j),
          ih hnd_tl]
        by_cases hEq : hd = i0
        · subst hEq
          simp only [List.mem_cons, true_or, ↓reduceIte, hnot, flip, hi0, Bool.true_and]
          cases b hd <;> cases tl.foldl (fun acc j => Bool.xor acc (u j && b j)) false <;> decide
        · have hne : i0 ≠ hd := Ne.symm hEq
          have hfl : flip b hd = b hd := by simp [flip, hEq]
          rw [hfl]
          by_cases hm : i0 ∈ tl
          · simp only [List.mem_cons, hne, false_or, hm, ↓reduceIte]
            cases u hd && b hd <;>
              cases tl.foldl (fun acc j => Bool.xor acc (u j && b j)) false <;> decide
          · simp [hne, hm]
    dsimp only [vecDotBool]
    simpa [List.mem_finRange] using hgen (List.finRange m) (List.nodup_finRange m)
  have hsum_neg : (∑ b : Fin m → Bool, pmBool (vecDotBool u b)) =
      -(∑ b : Fin m → Bool, pmBool (vecDotBool u b)) := by
    conv_lhs =>
      rw [← Fintype.sum_equiv (Equiv.mk flip flip hflip_inv hflip_inv) _ _ (fun _ => rfl)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [Equiv.coe_fn_mk]
    rw [hdot_flip b]
    cases vecDotBool u b <;> decide
  omega

/-- `vecDotBool` is linear in its first argument (`vecDotBool u b ⊕ vecDotBool v b = vecDotBool (xorVec u v) b`). -/
theorem vecDotBool_xor_left {m : Nat} (u v b : Fin m → Bool) :
    Bool.xor (vecDotBool u b) (vecDotBool v b) = vecDotBool (xorVec u v) b := by
  dsimp only [vecDotBool, xorVec]
  have hgen : ∀ (l : List (Fin m)) (c₁ c₂ : Bool),
      Bool.xor (l.foldl (fun acc j => Bool.xor acc (u j && b j)) c₁)
               (l.foldl (fun acc j => Bool.xor acc (v j && b j)) c₂) =
        l.foldl (fun acc j => Bool.xor acc (Bool.xor (u j) (v j) && b j)) (Bool.xor c₁ c₂) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro c₁ c₂
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      cases c₁ <;> cases c₂ <;> cases u hd <;> cases v hd <;> cases b hd <;> decide
  exact hgen (List.finRange m) false false

/-- **Pairwise Signed Correlation Bound for `cl22Enc`:**
for any `1 ≤ n`, `4 ≤ k`, and distinct messages `x ≠ x' : Fin n → Bool`, the signed inner product
satisfies `∑ z : Fin k → Bool, pmBool (cl22Enc n k hk x z) * pmBool (cl22Enc n k hk x' z) ≤ n * 2 ^ (k - triDeg k)`. -/
theorem cl22Enc_signed_corr_le {n k : Nat} (hn : 1 ≤ n) (hk : 4 ≤ k)
    {x x' : Fin n → Bool} (hne : x ≠ x') :
    ∑ z : Fin k → Bool, pmBool (cl22Enc n k hk x z) * pmBool (cl22Enc n k hk x' z) ≤
      (n : Int) * (2 : Int) ^ (k - triDeg k) := by
  let m1 := triDeg k
  have hm1_le : 2 * m1 ≤ k := by have := (triDeg_bounds hk).2.1; omega
  let m2 := k - 2 * m1
  -- Split `Fin k → Bool` into `(a : Fin m1 → Bool) × (b : Fin m1 → Bool) × (c : Fin m2 → Bool)`.
  let toZ : (Fin m1 → Bool) × (Fin m1 → Bool) × (Fin m2 → Bool) → (Fin k → Bool) :=
    fun p j =>
      if h1 : j.1 < m1 then p.1 ⟨j.1, h1⟩
      else if h2 : j.1 < 2 * m1 then p.2.1 ⟨j.1 - m1, by omega⟩
      else p.2.2 ⟨j.1 - 2 * m1, by omega⟩
  let ofZ : (Fin k → Bool) → (Fin m1 → Bool) × (Fin m1 → Bool) × (Fin m2 → Bool) :=
    fun z =>
      (fun j => z ⟨j.1, by omega⟩,
       fun j => z ⟨m1 + j.1, by omega⟩,
       fun j => z ⟨2 * m1 + j.1, by omega⟩)
  let e : ((Fin m1 → Bool) × (Fin m1 → Bool) × (Fin m2 → Bool)) ≃ (Fin k → Bool) :=
    { toFun := toZ
      invFun := ofZ
      left_inv := fun ⟨a, b, c⟩ => by
        ext j
        · simp [toZ, ofZ, j.2]
        · have hnot : ¬ (m1 + j.1 < m1) := by omega
          have hlt : m1 + j.1 < 2 * m1 := by omega
          simp [toZ, ofZ, hnot, hlt]
        · have hnot1 : ¬ (2 * m1 + j.1 < m1) := by omega
          have hnot2 : ¬ (2 * m1 + j.1 < 2 * m1) := by omega
          simp [toZ, ofZ, hnot1, hnot2]
      right_inv := fun z => by
        funext j; dsimp only [toZ, ofZ]
        by_cases h1 : j.1 < m1
        · rw [dite_eq_left h1]
        · rw [dite_eq_right h1]
          by_cases h2 : j.1 < 2 * m1
          · rw [dite_eq_left h2]; congr 1; apply Fin.ext; dsimp; omega
          · rw [dite_eq_right h2]; congr 1; apply Fin.ext; dsimp; omega }
  have hsum_eq : (∑ z : Fin k → Bool,
        pmBool (cl22Enc n k hk x z) * pmBool (cl22Enc n k hk x' z)) =
      ∑ a : Fin m1 → Bool, ∑ b : Fin m1 → Bool, ∑ _c : Fin m2 → Bool,
        pmBool (vecDotBool (xorVec (hornerTriVec x a) (hornerTriVec x' a)) b) := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_congr]
    intro a
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    have ha_eq : (fun j : Fin m1 => e (a, b, c) ⟨j.1, by omega⟩) = a := by
      funext j; simp [e, toZ, j.2]
    have hb_eq : (fun j : Fin m1 => e (a, b, c) ⟨m1 + j.1, by omega⟩) = b := by
      funext j
      have h1 : ¬ (m1 + j.1 < m1) := by omega
      have h2 : m1 + j.1 < 2 * m1 := by omega
      simp [e, toZ, h1, h2]
    dsimp only [cl22Enc]
    rw [ha_eq, hb_eq, ← (pmBool_props _ _).1, vecDotBool_xor_left]
  rw [hsum_eq]
  -- Evaluate the inner sums over `c` and `b`.
  let badA : Finset (Fin m1 → Bool) :=
    Finset.univ.filter fun a => hornerTriVec x a = hornerTriVec x' a
  have hinner : ∀ a : Fin m1 → Bool,
      (∑ b : Fin m1 → Bool, ∑ _c : Fin m2 → Bool,
        pmBool (vecDotBool (xorVec (hornerTriVec x a) (hornerTriVec x' a)) b)) =
      if a ∈ badA then (2 : Int) ^ (k - m1) else 0 := by
    intro a
    have hconst_c : ∀ b : Fin m1 → Bool,
        (∑ _c : Fin m2 → Bool,
          pmBool (vecDotBool (xorVec (hornerTriVec x a) (hornerTriVec x' a)) b)) =
        (2 : Int) ^ m2 * pmBool (vecDotBool (xorVec (hornerTriVec x a) (hornerTriVec x' a)) b) := by
      intro b
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hconst_c, ← Finset.mul_sum]
    by_cases ha : a ∈ badA
    · rw [ite_eq_left ha]
      have heq : hornerTriVec x a = hornerTriVec x' a := (Finset.mem_filter.mp ha).2
      have hxor0 : xorVec (hornerTriVec x a) (hornerTriVec x' a) = fun _ => false := by
        funext j; rw [heq]; simp [xorVec]
      have hdot0 : ∀ b : Fin (2 * 3 ^ triExp k) → Bool, vecDotBool (fun _ => false) b = false := by
        intro b; dsimp only [vecDotBool]
        have hgen : ∀ l : List (Fin (2 * 3 ^ triExp k)),
            l.foldl (fun acc j => Bool.xor acc (false && b j)) false = false := by
          intro l; induction l with | nil => rfl | cons _ tl ih => simp
        exact hgen _
      simp_rw [hxor0, hdot0]
      have hpm0 : pmBool false = 1 := rfl
      rw [hpm0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      congr 1; omega
    · rw [ite_eq_right ha]
      have hne_vec : hornerTriVec x a ≠ hornerTriVec x' a := by
        intro heq; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
      have hnz : ∃ i : Fin m1, xorVec (hornerTriVec x a) (hornerTriVec x' a) i = true := by
        by_contra hall
        push Not at hall
        apply hne_vec; funext i
        have hi := hall i
        dsimp only [xorVec] at hi
        cases h1 : hornerTriVec x a i <;> cases h2 : hornerTriVec x' a i <;> simp_all
      rw [hadamard_sum_eq_zero _ hnz, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq : (Finset.univ.filter fun a => a ∈ badA) = badA := by ext a; simp
  rw [hfilt_eq]
  -- Bound `badA.card ≤ n` via roots of nonzero `P_x - P_{x'}` over field `F2CycloField (triExp k)`.
  let Pdiff : Polynomial (F2CycloField (triExp k)) := msgPoly (triExp k) n x - msgPoly (triExp k) n x'
  have hPne : Pdiff ≠ 0 := fun h0 => hne (msgPoly_injective (triExp k) n (sub_eq_zero.mp h0))
  have hdeg : Pdiff.natDegree < n :=
    lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (msgPoly_natDegree_lt hn x) (msgPoly_natDegree_lt hn x'))
  have hbad_le : badA.card ≤ n := by
    have himg : (badA.image (@vecToF2Cyclo (triExp k))).val ≤ Pdiff.roots := by
      rw [Multiset.le_iff_count]
      intro α
      by_cases hα : α ∈ badA.image (@vecToF2Cyclo (triExp k))
      · have hcnt1 : Multiset.count α (badA.image (@vecToF2Cyclo (triExp k))).val = 1 :=
          Multiset.count_eq_one_of_mem (Finset.nodup _) hα
        rw [hcnt1]
        rcases Finset.mem_image.mp hα with ⟨a, ha, rfl⟩
        have heq := (Finset.mem_filter.mp ha).2
        have hroot : Pdiff.IsRoot (vecToF2Cyclo a) := by
          dsimp only [Polynomial.IsRoot, Pdiff]
          rw [eval_sub, ← vecToF2Cyclo_hornerTriVec, ← vecToF2Cyclo_hornerTriVec, heq, sub_self]
        have hmem : vecToF2Cyclo a ∈ Pdiff.roots := (mem_roots hPne).mpr hroot
        exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hmem)
      · have hcnt0 : Multiset.count α (badA.image (@vecToF2Cyclo (triExp k))).val = 0 :=
          Multiset.count_eq_zero_of_notMem hα
        rw [hcnt0]; exact Nat.zero_le _
    calc badA.card = (badA.image (@vecToF2Cyclo (triExp k))).card :=
          (Finset.card_image_of_injective _ (vecToF2Cyclo_injective (triExp k))).symm
      _ ≤ Pdiff.roots.card := Multiset.card_le_card himg
      _ ≤ Pdiff.natDegree := card_roots' Pdiff
      _ ≤ n := le_of_lt hdeg
  have hbad_int : (badA.card : Int) ≤ (n : Int) := by exact_mod_cast hbad_le
  have hpow_nonneg : (0 : Int) ≤ (2 : Int) ^ (k - m1) := by positivity
  exact mul_le_mul_of_nonneg_right hbad_int hpow_nonneg

/-- Agreement count between two Boolean functions on `α`. -/
def agreeCount {α : Type*} [Fintype α] (f g : α → Bool) : Nat :=
  (Finset.univ.filter fun z : α => f z = g z).card

/-- Signed inner product equals `2 * agreeCount - Fintype.card α`. -/
theorem sum_pmBool_mul_eq_agreeCount {α : Type*} [Fintype α] (f g : α → Bool) :
    ∑ z : α, pmBool (f z) * pmBool (g z) =
      2 * (agreeCount f g : Int) - (Fintype.card α : Int) := by
  have hterm : ∀ z : α, pmBool (f z) * pmBool (g z) = if f z = g z then 1 else -1 :=
    fun z => (pmBool_props (f z) (g z)).2.1
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hcompl : (Finset.univ.filter fun z : α => ¬ (f z = g z)).card +
      (Finset.univ.filter fun z : α => f z = g z).card = Fintype.card α := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ z : α, (if ¬ (f z = g z) then 1 else 0) + (if f z = g z then 1 else 0) = 1 :=
      fun z => by by_cases h : f z = g z <;> simp [h]
    simp_rw [h1]
    simp
  dsimp only [agreeCount]
  omega

/-- **6-Line Cauchy–Schwarz Johnson List-Decoding Bound (`[CL22-E2]`):**
for any finite code `E : Finset α` with pairwise signed inner products `≤ D` (`∀ x ≠ x', ...`) over
domain `β` of size `N = Fintype.card β`, and any target `f : β → Bool`, if every `x ∈ L` satisfies
`B ≤ ∑ z, pmBool (E x z) * pmBool (f z)` (`0 ≤ B`), then
`L.card * (B^2 - N * D) ≤ N^2`. -/
theorem johnson_list_decode_bound {α β : Type*} [Fintype β] [DecidableEq α]
    (E : α → β → Bool) (f : β → Bool) (L : Finset α) (B D : Int)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hcorr : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∑ z : β, pmBool (E x z) * pmBool (E y z) ≤ D)
    (hclose : ∀ x ∈ L, B ≤ ∑ z : β, pmBool (E x z) * pmBool (f z)) :
    (L.card : Int) * (B ^ 2 - (Fintype.card β : Int) * D) ≤ ((Fintype.card β : Int)) ^ 2 := by
  let N : Int := Fintype.card β
  let g : β → Int := fun z => ∑ x ∈ L, pmBool (E x z)
  have hsum_lb : (L.card : Int) * B ≤ ∑ z : β, pmBool (f z) * g z := by
    calc (L.card : Int) * B = ∑ _x ∈ L, B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ L, ∑ z : β, pmBool (E x z) * pmBool (f z) := Finset.sum_le_sum hclose
      _ = ∑ z : β, ∑ x ∈ L, pmBool (E x z) * pmBool (f z) := Finset.sum_comm
      _ = ∑ z : β, pmBool (f z) * g z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only [g]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hcs : (∑ z : β, pmBool (f z) * g z) ^ 2 ≤ N * ∑ z : β, (g z) ^ 2 := by
    let a : β → Int := fun z => pmBool (f z) * g z
    have hnonneg : (0 : Int) ≤ ∑ x : β, ∑ y : β, (a x - a y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ x : β, ∑ y : β, (a x - a y) ^ 2 =
        2 * N * (∑ x : β, (a x) ^ 2) - 2 * (∑ x : β, a x) ^ 2 := by
      have hterm : ∀ x y : β, (a x - a y) ^ 2 = (a x) ^ 2 + (a y) ^ 2 - 2 * (a x * a y) :=
        fun x y => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hprod : ∑ i : β, a i * ∑ j : β, a j = (∑ i : β, a i) ^ 2 := by
        rw [← Finset.sum_mul, sq]
      have hsum1 : ∑ x : β, (Fintype.card β : Int) * (a x) ^ 2 = N * ∑ x : β, (a x) ^ 2 := by
        rw [← Finset.mul_sum]
      have hsum2 : (Fintype.card β : Int) * ∑ y : β, (a y) ^ 2 = N * ∑ y : β, (a y) ^ 2 := rfl
      rw [hprod, hsum1, hsum2]; ring
    have hsq : ∀ z : β, (a z) ^ 2 = (g z) ^ 2 := by
      intro z; dsimp only [a]
      calc (pmBool (f z) * g z) ^ 2 = (pmBool (f z) * pmBool (f z)) * (g z) ^ 2 := by ring
        _ = 1 * (g z) ^ 2 := by rw [(pmBool_props (f z) (f z)).2.2]
        _ = (g z) ^ 2 := one_mul _
    simp_rw [hsq] at hexpand
    linarith
  have hgram : ∑ z : β, (g z) ^ 2 ≤ (L.card : Int) * N + (L.card : Int) * ((L.card : Int) - 1) * D := by
    have hexp : ∑ z : β, (g z) ^ 2 = ∑ x ∈ L, ∑ y ∈ L, ∑ z : β, pmBool (E x z) * pmBool (E y z) := by
      have hsq : ∀ z : β, (g z) ^ 2 = ∑ x ∈ L, ∑ y ∈ L, pmBool (E x z) * pmBool (E y z) := by
        intro z; dsimp only [g]; rw [sq, Finset.sum_mul_sum]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hexp]
    have hsplit : ∀ x ∈ L, (∑ y ∈ L, ∑ z : β, pmBool (E x z) * pmBool (E y z)) ≤
        N + ((L.card : Int) - 1) * D := by
      intro x hx
      rw [← Finset.add_sum_erase _ _ hx]
      have hdiag : ∑ z : β, pmBool (E x z) * pmBool (E x z) = N := by
        have h1 : ∀ z : β, pmBool (E x z) * pmBool (E x z) = 1 :=
          fun z => (pmBool_props (E x z) (E x z)).2.2
        simp_rw [h1]
        simp [N]
      have hoff : (∑ y ∈ L.erase x, ∑ z : β, pmBool (E x z) * pmBool (E y z)) ≤
          ((L.card : Int) - 1) * D := by
        calc (∑ y ∈ L.erase x, ∑ z : β, pmBool (E x z) * pmBool (E y z))
            ≤ ∑ _y ∈ L.erase x, D := Finset.sum_le_sum fun y hy =>
              hcorr x hx y (Finset.mem_of_mem_erase hy) (Ne.symm (Finset.ne_of_mem_erase hy))
          _ = ((L.erase x).card : Int) * D := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((L.card : Int) - 1) * D := by
            rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
      rw [hdiag]; linarith
    calc ∑ x ∈ L, ∑ y ∈ L, ∑ z : β, pmBool (E x z) * pmBool (E y z)
        ≤ ∑ _x ∈ L, (N + ((L.card : Int) - 1) * D) := Finset.sum_le_sum hsplit
      _ = (L.card : Int) * (N + ((L.card : Int) - 1) * D) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (L.card : Int) * N + (L.card : Int) * ((L.card : Int) - 1) * D := by ring
  have hL0 : (0 : Int) ≤ L.card := Nat.cast_nonneg _
  have hN0 : (0 : Int) ≤ N := Nat.cast_nonneg _
  have hsq_lb : ((L.card : Int) * B) ^ 2 ≤ (∑ z : β, pmBool (f z) * g z) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hL0 hB) hsum_lb 2
  have hcomb : ((L.card : Int) * B) ^ 2 ≤
      N * ((L.card : Int) * N + (L.card : Int) * ((L.card : Int) - 1) * D) :=
    hsq_lb.trans (hcs.trans (mul_le_mul_of_nonneg_left hgram hN0))
  by_cases hLpos : L.card = 0
  · simp only [hLpos, Nat.cast_zero, zero_mul]
    exact sq_nonneg N
  · have hLgt : (0 : Int) < L.card := by exact_mod_cast Nat.pos_of_ne_zero hLpos
    have hLND : 0 ≤ (L.card : Int) * N * D := mul_nonneg (mul_nonneg hL0 hN0) hD
    have hmul : (L.card : Int) * ((L.card : Int) * (B ^ 2 - N * D)) ≤ (L.card : Int) * N ^ 2 := by
      nlinarith [hcomb, hLND]
    exact le_of_mul_le_mul_left hmul hLgt

/-- **List-Decoding Bound for `cl22Enc` (`[CL22-E2]`):**
for every `1 ≤ n`, `4 ≤ k`, and target `f : (Fin k → Bool) → Bool`, the set `L` of messages `x`
with `2 * agreeCount (cl22Enc n k hk x) f ≥ 2 ^ k + 2 * n * 2 ^ (k - k / 16)` satisfies
`L.card * (2 * n ^ 2) ≤ 2 ^ (2 * (k / 16))` (hence `L.card ≤ 2 ^ (k / 8) / (2 * n ^ 2)`). -/
theorem cl22Enc_list_decode_bound {n k : Nat} (hn : 1 ≤ n) (hk : 4 ≤ k)
    (f : (Fin k → Bool) → Bool) :
    let L : Finset (Fin n → Bool) :=
      Finset.univ.filter fun x =>
        2 ^ k + 2 * n * 2 ^ (k - k / 16) ≤ 2 * agreeCount (cl22Enc n k hk x) f
    L.card * (2 * n ^ 2) ≤ 2 ^ (2 * (k / 16)) := by
  intro L
  let e := k / 16
  have he_le : e ≤ k := Nat.div_le_self k 16
  have h2e_lt : 2 * e < triDeg k := (triDeg_bounds hk).2.2.2
  let B : Int := 2 * (n : Int) * (2 : Int) ^ (k - e)
  let D : Int := (n : Int) * (2 : Int) ^ (k - triDeg k)
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hj := johnson_list_decode_bound (cl22Enc n k hk) f L B D (by positivity) (by positivity)
    (fun x _ y _ hxy => cl22Enc_signed_corr_le hn hk hxy)
    (fun x hx => by
      have hmem := (Finset.mem_filter.mp hx).2
      rw [sum_pmBool_mul_eq_agreeCount, hcard]
      have hcast : ((2 ^ k + 2 * n * 2 ^ (k - e) : Nat) : Int) ≤
          ((2 * agreeCount (cl22Enc n k hk x) f : Nat) : Int) := by exact_mod_cast hmem
      push_cast at hcast ⊢
      dsimp only [B]; linarith)
  rw [hcard] at hj
  push_cast at hj
  -- Show `2 * n^2 * 2^(2*k - 2*e) ≤ B^2 - 2^k * D`.
  have hpow_ND : (2 : Int) ^ k * D ≤ (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e) := by
    have hexp1 : k + (k - triDeg k) ≤ 2 * k - 2 * e := by
      have hle_m : triDeg k ≤ k := (triDeg_bounds hk).2.1.trans (Nat.div_le_self k 2)
      omega
    have hn_le_sq : (n : Int) ≤ (n : Int) ^ 2 := by
      have : 1 ≤ (n : Int) := by exact_mod_cast hn
      nlinarith
    calc (2 : Int) ^ k * D = (n : Int) * ((2 : Int) ^ k * (2 : Int) ^ (k - triDeg k)) := by
          dsimp only [D]; ring
      _ = (n : Int) * (2 : Int) ^ (k + (k - triDeg k)) := by rw [← pow_add]
      _ ≤ (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e) := by
        refine mul_le_mul hn_le_sq ?_ (by positivity) (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hexp1
  have hBsq : B ^ 2 = 4 * (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e) := by
    dsimp only [B]
    have hexp : 2 * (k - e) = 2 * k - 2 * e := by omega
    calc (2 * (n : Int) * (2 : Int) ^ (k - e)) ^ 2
        = 4 * (n : Int) ^ 2 * ((2 : Int) ^ (k - e)) ^ 2 := by ring
      _ = 4 * (n : Int) ^ 2 * (2 : Int) ^ (2 * (k - e)) := by rw [← pow_mul, mul_comm (k - e) 2]
      _ = 4 * (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e) := by rw [hexp]
  have hmargin : 2 * (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e) ≤ B ^ 2 - (2 : Int) ^ k * D := by
    have hnn : (0 : Int) ≤ (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e) := by positivity
    rw [hBsq]; linarith
  have hstep : (L.card : Int) * (2 * (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e)) ≤
      (2 : Int) ^ (2 * e) * (2 : Int) ^ (2 * k - 2 * e) := by
    have hpow2k : ((2 : Int) ^ k) ^ 2 = (2 : Int) ^ (2 * e) * (2 : Int) ^ (2 * k - 2 * e) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc (L.card : Int) * (2 * (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e))
        ≤ (L.card : Int) * (B ^ 2 - (2 : Int) ^ k * D) :=
          mul_le_mul_of_nonneg_left hmargin (Nat.cast_nonneg _)
      _ ≤ ((2 : Int) ^ k) ^ 2 := hj
      _ = (2 : Int) ^ (2 * e) * (2 : Int) ^ (2 * k - 2 * e) := hpow2k
  have hcancel : (L.card : Int) * (2 * (n : Int) ^ 2) ≤ (2 : Int) ^ (2 * e) := by
    have hpos : (0 : Int) < (2 : Int) ^ (2 * k - 2 * e) := by positivity
    have hrew : (L.card : Int) * (2 * (n : Int) ^ 2 * (2 : Int) ^ (2 * k - 2 * e)) =
        ((L.card : Int) * (2 * (n : Int) ^ 2)) * (2 : Int) ^ (2 * k - 2 * e) := by ring
    rw [hrew] at hstep
    exact le_of_mul_le_mul_right hstep hpos
  exact_mod_cast hcancel

/-- `[CL22-E2]` Impossibility Witness: on `Fin 9 → Bool`, the `9` orthogonal Hadamard coordinate
characters `c_i(x) = x i` all agree with `Maj_9` on `326 / 512 = 1/2 + 35 / 256` inputs
(bias `ε = 35 / 256`), giving list size `9 > 256 / 35` (`9 * 35 = 315 > 256`), refuting the
paper's `O(1/ε)` list-size scaling in favor of the tight quadratic Johnson bound `O(1/ε²)`. -/
def maj9 (x : Fin 9 → Bool) : Bool :=
  decide (5 ≤ (Finset.univ.filter fun i : Fin 9 => x i = true).card)

/-- Kernel-checked `[CL22-E2]` counterexample: every one of the `9` orthogonal Hadamard characters
on `{0, 1}^9` agrees with `maj9` on `326` of `512` inputs (`2 * 326 - 512 = 140`, bias `35/256`,
`9 * 35 > 256`). -/
theorem cl22_e2_hadamard_maj9_counterexample :
    (∀ i j : Fin 9, i ≠ j →
      agreeCount (fun x : Fin 9 → Bool => x i) (fun x => x j) = 256) ∧
    (∀ i : Fin 9, agreeCount (fun x : Fin 9 → Bool => x i) maj9 = 326) ∧
    9 * (326 - 256) > 512 := by
  -- Part 1: Any two distinct coordinate functions agree on exactly half (`256`) of `{0,1}^9`.
  have hpair : ∀ i j : Fin 9, i ≠ j →
      agreeCount (fun x : Fin 9 → Bool => x i) (fun x => x j) = 256 := by
    intro i j hij
    let fl : (Fin 9 → Bool) ≃ (Fin 9 → Bool) :=
      { toFun := fun x k => if k = i then !x i else x k
        invFun := fun x k => if k = i then !x i else x k
        left_inv := fun x => by funext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun x => by funext k; by_cases hk : k = i <;> simp [hk] }
    have hfl_eval : ∀ x : Fin 9 → Bool, fl x i = !x i ∧ fl x j = x j := fun x =>
      ⟨by simp [fl], by simp [fl, Ne.symm hij]⟩
    have hsame : (Finset.univ.filter fun x : Fin 9 → Bool => x i = x j).card =
        (Finset.univ.filter fun x : Fin 9 → Bool => x i ≠ x j).card := by
      refine Finset.card_bij (fun x _ => fl x) ?_ (fun _ _ _ _ h => fl.injective h) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [(hfl_eval x).1, (hfl_eval x).2, hx]
        cases x j <;> decide
      · intro y hy
        refine ⟨fl y, ?_, fl.right_inv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [(hfl_eval y).1, (hfl_eval y).2]
        cases h1 : y i <;> cases h2 : y j <;> simp_all
    have htot : (Finset.univ.filter fun x : Fin 9 → Bool => x i = x j).card +
        (Finset.univ.filter fun x : Fin 9 → Bool => x i ≠ x j).card = 512 := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ x : Fin 9 → Bool, (if x i = x j then 1 else 0) + (if x i ≠ x j then 1 else 0) = 1 :=
        fun x => by by_cases h : x i = x j <;> simp [h]
      simp_rw [h1]; simp
    dsimp only [agreeCount]; omega
  -- Part 2: `x 0` agrees with `maj9` on `2^8 + choose 8 4 = 256 + 70 = 326` inputs!
  have hmaj_0 : agreeCount (fun x : Fin 9 → Bool => x 0) maj9 = 326 := by
    let splitE : (Bool × (Fin 8 → Bool)) ≃ (Fin 9 → Bool) :=
      { toFun := fun p k => if h : k.1 = 0 then p.1 else p.2 ⟨k.1 - 1, by omega⟩
        invFun := fun x => (x 0, fun j => x j.succ)
        left_inv := fun ⟨b, y⟩ => by
          ext
          · simp
          · rename_i j; simp
        right_inv := fun x => by
          funext k
          by_cases h : k.1 = 0
          · have hk0 : k = 0 := Fin.ext h
            subst hk0; simp
          · simp only [dite_eq_right h]
            congr 1; apply Fin.ext; dsimp; omega }
    let pop8 : (Fin 8 → Bool) → Nat := fun y => (Finset.univ.filter fun j : Fin 8 => y j = true).card
    have hpop9 : ∀ (b : Bool) (y : Fin 8 → Bool),
        (Finset.univ.filter fun k : Fin 9 => splitE (b, y) k = true).card =
        (if b then 1 else 0) + pop8 y := by
      intro b y
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have h0 : splitE (b, y) 0 = b := by simp [splitE]
      have hs : ∀ j : Fin 8, splitE (b, y) j.succ = y j := fun j => by simp [splitE]
      simp_rw [h0, hs]
      rw [← Finset.card_filter]
    have hsplit_card : agreeCount (fun x : Fin 9 → Bool => x 0) maj9 =
        (Finset.univ.filter fun y : Fin 8 → Bool => 4 ≤ pop8 y).card +
        (Finset.univ.filter fun y : Fin 8 → Bool => pop8 y ≤ 4).card := by
      dsimp only [agreeCount]
      have hbij : (Finset.univ.filter fun x : Fin 9 → Bool => x 0 = maj9 x).card =
          (Finset.univ.filter fun p : Bool × (Fin 8 → Bool) =>
            p.1 = maj9 (splitE p)).card := by
        refine Finset.card_bij (fun x _ => splitE.symm x) ?_
          (fun _ _ _ _ h => splitE.symm.injective h) ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitE.apply_symm_apply] at hx ⊢
          exact hx
        · intro p hp
          refine ⟨splitE p, ?_, splitE.left_inv p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have h0 : splitE p 0 = p.1 := by simp [splitE]
          rw [h0]; exact hp
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : (∑ y : Fin 8 → Bool, if true = maj9 (splitE (true, y)) then 1 else 0) =
          (Finset.univ.filter fun y : Fin 8 → Bool => 4 ≤ pop8 y).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hm : (true = maj9 (splitE (true, y))) ↔ 4 ≤ pop8 y := by
          dsimp only [maj9]
          rw [hpop9 true y]
          simp only [↓reduceIte, true_eq_decide_iff]
          omega
        by_cases h : 4 ≤ pop8 y
        · rw [ite_eq_left (hm.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun ht => h (hm.mp ht)), ite_eq_right h]
      have hfalse : (∑ y : Fin 8 → Bool, if false = maj9 (splitE (false, y)) then 1 else 0) =
          (Finset.univ.filter fun y : Fin 8 → Bool => pop8 y ≤ 4).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hm : (false = maj9 (splitE (false, y))) ↔ pop8 y ≤ 4 := by
          dsimp only [maj9]
          rw [hpop9 false y]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add, false_eq_decide_iff, not_le]
          omega
        by_cases h : pop8 y ≤ 4
        · rw [ite_eq_left (hm.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun ht => h (hm.mp ht)), ite_eq_right h]
      rw [htrue, hfalse]
    have hsum_all : (Finset.univ.filter fun y : Fin 8 → Bool => 4 ≤ pop8 y).card +
        (Finset.univ.filter fun y : Fin 8 → Bool => pop8 y ≤ 4).card =
        256 + (Finset.univ.filter fun y : Fin 8 → Bool => pop8 y = 4).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h256 : (256 : Nat) = ∑ _y : Fin 8 → Bool, 1 := by simp
      rw [h256, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h4 : pop8 y = 4
      · simp [h4]
      · by_cases hlt : pop8 y < 4
        · have hge : ¬ 4 ≤ pop8 y := by omega
          have hle : pop8 y ≤ 4 := by omega
          simp [h4, hge, hle]
        · have hge : 4 ≤ pop8 y := by omega
          have hle : ¬ pop8 y ≤ 4 := by omega
          simp [h4, hge, hle]
    have hchoose70 : (Finset.univ.filter fun y : Fin 8 → Bool => pop8 y = 4).card = 70 := by
      have hbij : (Finset.univ.filter fun y : Fin 8 → Bool => pop8 y = 4).card =
          (Finset.powersetCard 4 (Finset.univ : Finset (Fin 8))).card := by
        refine Finset.card_bij (fun y _ => Finset.univ.filter fun j : Fin 8 => y j = true) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy⟩
        · intro y₁ _ y₂ _ hEq
          funext j
          have hm : j ∈ (Finset.univ.filter fun i : Fin 8 => y₁ i = true) ↔
              j ∈ (Finset.univ.filter fun i : Fin 8 => y₂ i = true) := by rw [hEq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases h1 : y₁ j <;> cases h2 : y₂ j <;> simp_all
        · intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨_, hsc⟩
          refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pop8]
            have hsf : (Finset.univ.filter fun j : Fin 8 => decide (j ∈ s) = true) = s := by
              ext j; simp
            rw [hsf]; exact hsc
          · ext j; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [hsplit_card, hsum_all, hchoose70]
  refine ⟨hpair, ?_, by decide⟩
  · intro i
    let σ : (Fin 9 → Bool) ≃ (Fin 9 → Bool) :=
      { toFun := fun x k => x (Equiv.swap 0 i k)
        invFun := fun x k => x (Equiv.swap 0 i k)
        left_inv := fun x => by funext k; simp
        right_inv := fun x => by funext k; simp }
    have hmaj_sym : ∀ x : Fin 9 → Bool, maj9 (σ x) = maj9 x := by
      intro x; dsimp only [maj9]
      have hcard_eq : (Finset.univ.filter fun k : Fin 9 => σ x k = true).card =
          (Finset.univ.filter fun k : Fin 9 => x k = true).card := by
        refine Finset.card_bij (fun k _ => Equiv.swap 0 i k) ?_
          (fun _ _ _ _ h => (Equiv.swap 0 i).injective h) ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro k hk; refine ⟨Equiv.swap 0 i k, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; simpa [σ] using hk
      rw [hcard_eq]
    rw [← hmaj_0]
    dsimp only [agreeCount]
    refine Finset.card_bij (fun x _ => σ x) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hmaj_sym x]
      simpa [σ] using hx
    · intro y hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hsym := hmaj_sym (σ.symm y)
      rw [σ.apply_symm_apply] at hsym
      rw [← hsym]
      simpa [σ] using hy

/-! ### Explicit Clocked `BMPolyTimeFn` Realization of `cl22Enc` and `cl22AndreevFn` -/

/-- Reads bit `idx` of a binary word `w` (`false` if out of bounds). -/
def wordBitAt (w : Word) (idx : Nat) : Bool :=
  (dropUnary (List.replicate idx true) w).headD false

/-- `wordBitAt` equals `w.getD idx false`. -/
theorem wordBitAt_eq (w : Word) (idx : Nat) :
    wordBitAt w idx = w.getD idx false := by
  dsimp only [wordBitAt]
  rw [dropUnary_eq, List.length_replicate]
  cases h : w.drop idx with
  | nil =>
    have hle : w.length ≤ idx := List.drop_eq_nil_iff.mp h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]; rfl
  | cons b tl =>
    have hlt : idx < w.length := by
      by_contra hge
      rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at h
      cases h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hdrop_hd : (w.drop idx).head? = w[idx]? := List.head?_drop
    rw [h, List.head?_cons, List.getElem?_eq_getElem hlt] at hdrop_hd
    exact Option.some.inj hdrop_hd

/-- Bitwise XOR of two words of length `m` (using `mU = List.replicate m true`). -/
def xorWordU (mU u v : Word) : Word :=
  revWord ((List.range mU.length).foldl
    (fun acc j =>
      let jU := List.replicate j true
      Bool.xor ((dropUnary jU u).headD false) ((dropUnary jU v).headD false) :: acc)
    [])

/-- `xorWordU` computes exact bitwise XOR of length `m` (`List.ofFn (xorVec u v)`). -/
theorem xorWordU_ofFn {m : Nat} (u v : Fin m → Bool) :
    xorWordU (List.replicate m true) (List.ofFn u) (List.ofFn v) = List.ofFn (xorVec u v) := by
  dsimp only [xorWordU]
  rw [List.length_replicate, revWord_eq]
  have hgen : ∀ (t : Nat) (ht : t ≤ m),
      ((List.range t).foldl
        (fun acc j =>
          let jU := List.replicate j true
          Bool.xor ((dropUnary jU (List.ofFn u)).headD false)
            ((dropUnary jU (List.ofFn v)).headD false) :: acc)
        []) = ((List.ofFn (xorVec u v)).take t).reverse := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have h1 : (dropUnary (List.replicate t true) (List.ofFn u)).headD false = u ⟨t, ht⟩ := by
        change wordBitAt (List.ofFn u) t = u ⟨t, ht⟩
        rw [wordBitAt_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
        simp
      have h2 : (dropUnary (List.replicate t true) (List.ofFn v)).headD false = v ⟨t, ht⟩ := by
        change wordBitAt (List.ofFn v) t = v ⟨t, ht⟩
        rw [wordBitAt_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
        simp
      dsimp only
      rw [h1, h2]
      have hlt : t < (List.ofFn (xorVec u v)).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton]
      simp [xorVec]
  rw [hgen m le_rfl, List.take_of_length_le (by simp), List.reverse_reverse]

/-- `CorePolyTimeFn` closure for `xorWordU`. -/
theorem core_xorWordU {fm fu fv : Word → Word}
    (hm : CorePolyTimeFn fm) (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun w => xorWordU (fm w) (fu w) (fv w)) := by
  let stepFn : Word → Word → Word → Word := fun w jU acc =>
    Bool.xor ((dropUnary jU (fu w)).headD false) ((dropUnary jU (fv w)).headD false) :: acc
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hw := core_fst
    have hj := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have hb1 : CorePolyTimeFn (fun p => [(dropUnary (fstWord (sndWord p)) (fu (fstWord p))).headD false]) :=
      core_headBool_of (core_dropUnary hj (core_comp hu hw))
    have hb2 : CorePolyTimeFn (fun p => [(dropUnary (fstWord (sndWord p)) (fv (fstWord p))).headD false]) :=
      core_headBool_of (core_dropUnary hj (core_comp hv hw))
    have hxor := core_xorW hb1 hb2
    exact (core_iteBool hxor (core_consBit_of hacc true) (core_consBit_of hacc false)).of_eq fun p => by
      dsimp only [stepFn]
      cases Bool.xor ((dropUnary (fstWord (sndWord p)) (fu (fstWord p))).headD false)
          ((dropUnary (fstWord (sndWord p)) (fv (fstWord p))).headD false) <;> rfl
  have hfold := core_boundedIndexFold_len hm (core_const []) hm hstep
    (fun w k st => st.length = k ∧ k ≤ (fm w).length)
    (fun _ => ⟨rfl, Nat.zero_le _⟩)
    (fun _ _ _ hk ⟨hst, _⟩ => ⟨by simp [stepFn, hst], hk⟩)
    (fun _ _ _ ⟨hst, hk⟩ => hst ▸ hk)
  exact (core_revWord hfold).of_eq fun _ => rfl

/-- Shift-and-XOR by `T` modulo `Φ_{3^{r+1}}(T) = T^(2·h) + T^h + 1` on `Word`, given `hU = 1^(3^r)`. -/
def shiftModTriWord (hU u : Word) : Word :=
  let mU := hU ++ hU
  let top := (dropUnary mU.tail u).headD false
  revWord ((List.range mU.length).foldl
    (fun acc j =>
      let jU := List.replicate j true
      let bit :=
        if jU.isEmpty then top
        else if jU == hU then Bool.xor ((dropUnary jU.tail u).headD false) top
        else (dropUnary jU.tail u).headD false
      bit :: acc)
    [])

/-- Exact correspondence between `shiftModTriWord` and `shiftModTriVec`. -/
theorem shiftModTriWord_ofFn {r : Nat} (u : Fin (2 * 3 ^ r) → Bool) :
    shiftModTriWord (List.replicate (3 ^ r) true) (List.ofFn u) = List.ofFn (shiftModTriVec u) := by
  have h3pos : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide)
  dsimp only [shiftModTriWord]
  have hmU : (List.replicate (3 ^ r) true ++ List.replicate (3 ^ r) true) =
      List.replicate (2 * 3 ^ r) true := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hmU, List.length_replicate, revWord_eq]
  have htop : (dropUnary (List.replicate (2 * 3 ^ r) true).tail (List.ofFn u)).headD false =
      u ⟨2 * 3 ^ r - 1, by omega⟩ := by
    have htail : (List.replicate (2 * 3 ^ r) true).tail = List.replicate (2 * 3 ^ r - 1) true := by
      cases h : 2 * 3 ^ r with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    rw [htail]
    change wordBitAt (List.ofFn u) (2 * 3 ^ r - 1) = _
    rw [wordBitAt_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)]
    simp
  rw [htop]
  have hgen : ∀ (t : Nat) (ht : t ≤ 2 * 3 ^ r),
      ((List.range t).foldl
        (fun acc j =>
          let jU := List.replicate j true
          let bit :=
            if jU.isEmpty then u ⟨2 * 3 ^ r - 1, by omega⟩
            else if jU == List.replicate (3 ^ r) true then
              Bool.xor ((dropUnary jU.tail (List.ofFn u)).headD false) (u ⟨2 * 3 ^ r - 1, by omega⟩)
            else (dropUnary jU.tail (List.ofFn u)).headD false
          bit :: acc)
        []) = ((List.ofFn (shiftModTriVec u)).take t).reverse := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hlt : t < (List.ofFn (shiftModTriVec u)).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton]
      simp only [List.singleton_append, List.getElem_ofFn, List.cons.injEq, and_true]
      dsimp only [shiftModTriVec]
      cases t with
      | zero => simp
      | succ t' =>
        have hne0 : t' + 1 ≠ 0 := Nat.succ_ne_zero t'
        have hbit : (dropUnary (List.replicate (t' + 1) true).tail (List.ofFn u)).headD false =
            u ⟨t', by omega⟩ := by
          simp only [List.replicate_succ, List.tail_cons]
          change wordBitAt (List.ofFn u) t' = _
          rw [wordBitAt_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
          simp
        rw [hbit]
        have heq_iff : (List.replicate (t' + 1) true == List.replicate (3 ^ r) true) =
            decide (t' + 1 = 3 ^ r) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq]
          constructor
          · intro h; have := congrArg List.length h; simpa using this
          · intro h; rw [h]
        simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          dite_eq_right hne0, Nat.add_sub_cancel]
        have hbeq : (true :: List.replicate t' true == List.replicate (3 ^ r) true) =
            decide (t' + 1 = 3 ^ r) := by
          rw [← List.replicate_succ]; exact heq_iff
        by_cases h3 : t' + 1 = 3 ^ r
        · simp [hbeq, h3]
        · simp [hbeq, h3]
  rw [hgen (2 * 3 ^ r) le_rfl, List.take_of_length_le (by simp), List.reverse_reverse]

/-- `CorePolyTimeFn` closure for `shiftModTriWord`. -/
theorem core_shiftModTriWord {fh fu : Word → Word}
    (hh : CorePolyTimeFn fh) (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun w => shiftModTriWord (fh w) (fu w)) := by
  have hmU : CorePolyTimeFn (fun w => fh w ++ fh w) := core_append hh hh
  let topFn : Word → Word := fun w => [(dropUnary (fh w ++ fh w).tail (fu w)).headD false]
  have htop : CorePolyTimeFn topFn :=
    core_headBool_of (core_dropUnary (core_tailW_of hmU) hu)
  let stepFn : Word → Word → Word → Word := fun w jU acc =>
    let top := (dropUnary (fh w ++ fh w).tail (fu w)).headD false
    let bit :=
      if jU.isEmpty then top
      else if jU == fh w then Bool.xor ((dropUnary jU.tail (fu w)).headD false) top
      else (dropUnary jU.tail (fu w)).headD false
    bit :: acc
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hw := core_fst
    have hj := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have htopP := core_comp htop hw
    have hprevB : CorePolyTimeFn (fun p =>
        [(dropUnary (fstWord (sndWord p)).tail (fu (fstWord p))).headD false]) :=
      core_headBool_of (core_dropUnary (core_tailW_of hj) (core_comp hu hw))
    have hxorB := core_xorW hprevB htopP
    have hbit : CorePolyTimeFn (fun p =>
        [(if (fstWord (sndWord p)).isEmpty then
            (dropUnary (fh (fstWord p) ++ fh (fstWord p)).tail (fu (fstWord p))).headD false
          else if fstWord (sndWord p) == fh (fstWord p) then
            Bool.xor ((dropUnary (fstWord (sndWord p)).tail (fu (fstWord p))).headD false)
              ((dropUnary (fh (fstWord p) ++ fh (fstWord p)).tail (fu (fstWord p))).headD false)
          else (dropUnary (fstWord (sndWord p)).tail (fu (fstWord p))).headD false)]) :=
      (core_iteBool (core_isNil_of hj) htopP
        (core_iteBool (core_eq hj (core_comp hh hw)) hxorB hprevB)).of_eq fun p => by
        by_cases h1 : (fstWord (sndWord p)).isEmpty = true
        · simp [h1, topFn]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (fstWord (sndWord p) == fh (fstWord p)) = true
          · simp [h2]
          · simp [h2]
    exact (core_iteBool hbit (core_consBit_of hacc true) (core_consBit_of hacc false)).of_eq fun p => by
      dsimp only [stepFn]
      cases (if (fstWord (sndWord p)).isEmpty then
          (dropUnary (fh (fstWord p) ++ fh (fstWord p)).tail (fu (fstWord p))).headD false
        else if fstWord (sndWord p) == fh (fstWord p) then
          Bool.xor ((dropUnary (fstWord (sndWord p)).tail (fu (fstWord p))).headD false)
            ((dropUnary (fh (fstWord p) ++ fh (fstWord p)).tail (fu (fstWord p))).headD false)
        else (dropUnary (fstWord (sndWord p)).tail (fu (fstWord p))).headD false) <;> rfl
  have hfold := core_boundedIndexFold_len hmU (core_const []) hmU hstep
    (fun w k st => st.length = k ∧ k ≤ (fh w ++ fh w).length)
    (fun _ => ⟨rfl, Nat.zero_le _⟩)
    (fun _ _ _ hk ⟨hst, _⟩ => ⟨by simp [stepFn, hst], hk⟩)
    (fun _ _ _ ⟨hst, hk⟩ => hst ▸ hk)
  exact (core_revWord hfold).of_eq fun _ => rfl

/-- Shift-and-XOR multiplication `mulModTriWord` in `𝔽₂[T]/(Φ_{3^{r+1}}(T))` on `Word`. -/
def mulModTriWord (hU a u : Word) : Word :=
  let mU := hU ++ hU
  let z0 := List.replicate mU.length false
  fstWord ((List.range mU.length).foldl
    (fun st j =>
      let jU := List.replicate j true
      let acc := fstWord st
      let cur := sndWord st
      let acc' := if (dropUnary jU a).headD false then xorWordU mU acc cur else acc
      pairWord acc' (shiftModTriWord hU cur))
    (pairWord z0 u))

/-- Exact correspondence between `mulModTriWord` and `mulModTriVec`. -/
theorem mulModTriWord_ofFn {r : Nat} (a u : Fin (2 * 3 ^ r) → Bool) :
    mulModTriWord (List.replicate (3 ^ r) true) (List.ofFn a) (List.ofFn u) =
      List.ofFn (mulModTriVec a u) := by
  let hU := List.replicate (3 ^ r) true
  let mU := hU ++ hU
  have hmU : mU = List.replicate (2 * 3 ^ r) true := by
    dsimp only [mU, hU]; rw [← List.replicate_add]; congr 1; omega
  let stepW : Word → Nat → Word := fun st j =>
    let jU := List.replicate j true
    let acc := fstWord st
    let cur := sndWord st
    let acc' := if (dropUnary jU (List.ofFn a)).headD false then xorWordU mU acc cur else acc
    pairWord acc' (shiftModTriWord hU cur)
  let stepV : ((Fin (2 * 3 ^ r) → Bool) × (Fin (2 * 3 ^ r) → Bool)) → Fin (2 * 3 ^ r) →
      ((Fin (2 * 3 ^ r) → Bool) × (Fin (2 * 3 ^ r) → Bool)) :=
    fun st j => (if a j then xorVec st.1 st.2 else st.1, shiftModTriVec st.2)
  have hinv : ∀ (t : Nat) (ht : t ≤ 2 * 3 ^ r),
      (List.range t).foldl stepW (pairWord (List.replicate mU.length false) (List.ofFn u)) =
      let sv := ((List.finRange (2 * 3 ^ r)).take t).foldl stepV (fun _ => false, u)
      pairWord (List.ofFn sv.1) (List.ofFn sv.2) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.range_zero, List.take_zero, List.foldl_nil, hmU, List.length_replicate]
      congr 1
      apply List.ext_getElem <;> simp
    | succ t ih =>
      intro ht
      let l := List.finRange (2 * 3 ^ r)
      have hlt : t < l.length := by simp [l]; omega
      change _ = let sv := (l.take (t + 1)).foldl stepV (fun _ => false, u);
        pairWord (List.ofFn sv.1) (List.ofFn sv.2)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set sv := (l.take t).foldl stepV (fun _ => false, u)
      have hget : l[t]'hlt = ⟨t, ht⟩ := by simp [l]
      rw [hget]
      dsimp only [stepW, stepV]
      rw [fstWord_pairWord, sndWord_pairWord]
      have hbit : (dropUnary (List.replicate t true) (List.ofFn a)).headD false = a ⟨t, ht⟩ := by
        change wordBitAt (List.ofFn a) t = _
        rw [wordBitAt_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [hbit, shiftModTriWord_ofFn sv.2]
      cases a ⟨t, ht⟩
      · simp
      · simp only [↓reduceIte, hmU, xorWordU_ofFn]
  dsimp only [mulModTriWord]
  change fstWord ((List.range mU.length).foldl stepW
    (pairWord (List.replicate mU.length false) (List.ofFn u))) = _
  have hmlen : mU.length = 2 * 3 ^ r := by rw [hmU, List.length_replicate]
  rw [hinv mU.length (by omega), hmlen, fstWord_pairWord, List.take_of_length_le (by simp)]
  rfl

/-- `CorePolyTimeFn` closure for `mulModTriWord`. -/
theorem core_mulModTriWord {fh fa fu : Word → Word}
    (hh : CorePolyTimeFn fh) (ha : CorePolyTimeFn fa) (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun w => mulModTriWord (fh w) (fa w) (fu w)) := by
  have hmU : CorePolyTimeFn (fun w => fh w ++ fh w) := core_append hh hh
  let stepFn : Word → Word → Word → Word := fun w jU st =>
    let acc := fstWord st
    let cur := sndWord st
    let acc' := if (dropUnary jU (fa w)).headD false then xorWordU (fh w ++ fh w) acc cur else acc
    pairWord acc' (shiftModTriWord (fh w) cur)
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hw := core_fst
    have hj := core_fst_of core_snd
    have hst := core_snd_of core_snd
    have hacc := core_fst_of hst
    have hcur := core_snd_of hst
    have hbit := core_headBool_of (core_dropUnary hj (core_comp ha hw))
    have hxor := core_xorWordU (core_comp hmU hw) hacc hcur
    have hacc' := core_iteBool hbit hxor hacc
    have hsh := core_shiftModTriWord (core_comp hh hw) hcur
    exact (core_pair hacc' hsh).of_eq fun _ => rfl
  have hlen_xor : ∀ mU x y : Word, (xorWordU mU x y).length = mU.length := by
    intro mU x y; dsimp only [xorWordU]; rw [revWord_eq, List.length_reverse]
    have hgen : ∀ (t : Nat) (acc : Word),
        ((List.range t).foldl (fun acc j =>
          Bool.xor ((dropUnary (List.replicate j true) x).headD false)
            ((dropUnary (List.replicate j true) y).headD false) :: acc) acc).length =
          acc.length + t := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [List.length_cons, ih]; omega
    rw [hgen mU.length [], List.length_nil, Nat.zero_add]
  have hlen_sh : ∀ hU x : Word, (shiftModTriWord hU x).length = (hU ++ hU).length := by
    intro hU x; dsimp only [shiftModTriWord]; rw [revWord_eq, List.length_reverse]
    have hgen : ∀ (t : Nat) (acc : Word),
        ((List.range t).foldl (fun acc j =>
          let jU := List.replicate j true
          (if jU.isEmpty then (dropUnary (hU ++ hU).tail x).headD false
            else if jU == hU then Bool.xor ((dropUnary jU.tail x).headD false)
              ((dropUnary (hU ++ hU).tail x).headD false)
            else (dropUnary jU.tail x).headD false) :: acc) acc).length = acc.length + t := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [List.length_cons, ih]; omega
    rw [hgen (hU ++ hU).length [], List.length_nil, Nat.zero_add]
  have hbound : CorePolyTimeFn (fun w =>
      List.replicate (2 * (fh w ++ fh w).length + (fh w ++ fh w).length + (fu w).length + 1) true) :=
    (core_append (core_append (core_unaryConstMul 3 hmU) (core_unaryId hu)) (core_const [true])).of_eq
      fun w => by
        change List.replicate (3 * (fh w ++ fh w).length) true ++
            List.replicate (fu w).length true ++ List.replicate 1 true = _
        rw [← List.replicate_add, ← List.replicate_add]; congr 1; ring
  have hinit : CorePolyTimeFn (fun w => pairWord (List.replicate (fh w ++ fh w).length false) (fu w)) :=
    core_pair (core_zeroRep hmU) hu
  have hfold := core_boundedIndexFold_len hmU hinit hbound hstep
    (fun w _ st => ∃ a c, st = pairWord a c ∧ a.length = (fh w ++ fh w).length ∧
      c.length ≤ (fh w ++ fh w).length + (fu w).length)
    (fun w => ⟨_, _, rfl, List.length_replicate, Nat.le_add_left _ _⟩)
    (fun w k st _ ⟨a, c, hst, ha_l, _⟩ => by
      dsimp only [stepFn]
      rw [hst, fstWord_pairWord, sndWord_pairWord]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · cases (dropUnary (List.replicate k true) (fa w)).headD false
        · exact ha_l
        · exact hlen_xor _ _ _
      · rw [hlen_sh]; exact Nat.le_add_right _ _)
    (fun w _ st ⟨a, c, hst, ha_l, hc_l⟩ => by
      rw [hst, pairWord_length, ha_l, List.length_replicate]; omega)
  exact (core_fst_of hfold).of_eq fun _ => rfl

/-- Computes `hU = 1^(3^(triExp k))` in unary from `kU = 1^k` via bounded fold. -/
def triHalfUnaryW (kU : Word) : Word :=
  (List.range kU.length).foldl
    (fun hU _ =>
      let h3 := hU ++ hU ++ hU
      if unaryLe (h3 ++ h3 ++ h3 ++ h3) kU then h3 else hU)
    [true]

/-- Exact specification of `triHalfUnaryW`: for `k ≥ 4`, `(triHalfUnaryW (1^k)) = 1^(3^(triExp k))`. -/
theorem triHalfUnaryW_eq {k : Nat} (hk : 4 ≤ k) :
    triHalfUnaryW (List.replicate k true) = List.replicate (3 ^ triExp k) true := by
  dsimp only [triHalfUnaryW]
  rw [List.length_replicate]
  let step : Word → Nat → Word := fun hU _ =>
    let h3 := hU ++ hU ++ hU
    if unaryLe (h3 ++ h3 ++ h3 ++ h3) (List.replicate k true) then h3 else hU
  have hinv : ∀ t : Nat,
      let r := (List.range (t + 1)).foldl (fun best j => if 2 * 3 ^ j ≤ k / 2 then j else best) 0
      (List.range t).foldl step [true] = List.replicate (3 ^ r) true := by
    intro t
    induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.zero_add, List.range_one, List.foldl_cons,
        pow_zero, mul_one]
      have h2 : 2 ≤ k / 2 := by omega
      rw [ite_eq_left h2, pow_zero]
      rfl
    | succ t ih =>
      dsimp only
      conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      set r0 := (List.range (t + 1)).foldl (fun best j => if 2 * 3 ^ j ≤ k / 2 then j else best) 0
      have hr0_le : 2 * 3 ^ r0 ≤ k / 2 := by
        have hgen : ∀ m : Nat,
            2 * 3 ^ ((List.range (m + 1)).foldl
              (fun best j => if 2 * 3 ^ j ≤ k / 2 then j else best) 0) ≤ k / 2 := by
          intro m; induction m with
          | zero => simp; omega
          | succ m ihm =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            split_ifs with h <;> [exact h; exact ihm]
        exact hgen t
      have hr0_max : ∀ j ≤ t, 2 * 3 ^ j ≤ k / 2 → j ≤ r0 := by
        have hgen : ∀ m : Nat, ∀ j ≤ m, 2 * 3 ^ j ≤ k / 2 →
            j ≤ (List.range (m + 1)).foldl
              (fun best i => if 2 * 3 ^ i ≤ k / 2 then i else best) 0 := by
          intro m; induction m with
          | zero => intro j hj _; omega
          | succ m ihm =>
            intro j hj hle
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            by_cases hfit : 2 * 3 ^ (m + 1) ≤ k / 2
            · rw [ite_eq_left hfit]; exact hj
            · rw [ite_eq_right hfit]
              by_cases hjm : j ≤ m
              · exact ihm j hjm hle
              · have heq : j = m + 1 := by omega
                subst heq; exact absurd hle hfit
        exact hgen t
      have hrep3 : List.replicate (3 ^ r0) true ++ List.replicate (3 ^ r0) true ++
          List.replicate (3 ^ r0) true = List.replicate (3 ^ (r0 + 1)) true := by
        rw [← List.replicate_add, ← List.replicate_add, Nat.pow_succ]; congr 1; ring
      dsimp only [step]
      rw [hrep3, unaryLe_eq]
      have hlen4 : (List.replicate (3 ^ (r0 + 1)) true ++ List.replicate (3 ^ (r0 + 1)) true ++
          List.replicate (3 ^ (r0 + 1)) true ++ List.replicate (3 ^ (r0 + 1)) true).length =
          4 * 3 ^ (r0 + 1) := by simp; ring
      rw [hlen4, List.length_replicate]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (if decide (4 * 3 ^ (r0 + 1) ≤ k) = true then List.replicate (3 ^ (r0 + 1)) true
          else List.replicate (3 ^ r0) true) =
        List.replicate (3 ^ (if 2 * 3 ^ (t + 1) ≤ k / 2 then t + 1 else r0)) true
      by_cases hnext : 2 * 3 ^ (t + 1) ≤ k / 2
      · -- Since `2 * 3 ^ (t + 1) ≤ k / 2`, we also had `2 * 3 ^ t ≤ k / 2`, so `r0 = t`!
        have ht_le : 2 * 3 ^ t ≤ k / 2 :=
          le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))) hnext
        have hr0_ge : t ≤ r0 := hr0_max t le_rfl ht_le
        have hr0_le_t : r0 ≤ t := by
          have hgen : ∀ m : Nat, (List.range (m + 1)).foldl
              (fun best i => if 2 * 3 ^ i ≤ k / 2 then i else best) 0 ≤ m := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              split_ifs <;> omega
          exact hgen t
        have hr0_eq : r0 = t := le_antisymm hr0_le_t hr0_ge
        rw [hr0_eq, ite_eq_left hnext]
        have h4 : 4 * 3 ^ (t + 1) ≤ k := by omega
        simp [h4]
      · rw [ite_eq_right hnext]
        -- Since `2 * 3 ^ (t + 1) > k / 2`, could `2 * 3 ^ (r0 + 1) ≤ k / 2`?
        -- If `r0 < t`, then `r0 + 1 ≤ t`, contradicting `hr0_max (r0 + 1)`!
        -- If `r0 = t`, then `2 * 3 ^ (r0 + 1) = 2 * 3 ^ (t + 1) > k / 2`!
        have hnot4 : ¬ (4 * 3 ^ (r0 + 1) ≤ k) := by
          intro h4
          have h2' : 2 * 3 ^ (r0 + 1) ≤ k / 2 := by omega
          by_cases hlt : r0 < t
          · have := hr0_max (r0 + 1) (by omega) h2'; omega
          · have hr0_le_t : r0 ≤ t := by
              have hgen : ∀ m : Nat, (List.range (m + 1)).foldl
                  (fun best i => if 2 * 3 ^ i ≤ k / 2 then i else best) 0 ≤ m := by
                intro m; induction m with
                | zero => simp
                | succ m ihm =>
                  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                  split_ifs <;> omega
              exact hgen t
            have heq : r0 = t := by omega
            rw [heq] at h2'; exact hnext h2'
        simp [hnot4]
  exact hinv k

/-- `CorePolyTimeFn` closure for `triHalfUnaryW`. -/
theorem core_triHalfUnaryW {fk : Word → Word} (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun w => triHalfUnaryW (fk w)) := by
  let stepFn : Word → Word → Word → Word := fun w _ hU =>
    let h3 := hU ++ hU ++ hU
    if unaryLe (h3 ++ h3 ++ h3 ++ h3) (fk w) then h3 else hU
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hw := core_fst
    have hh := core_snd_of core_snd
    have hh3 := core_append (core_append hh hh) hh
    have hh12 := core_append (core_append (core_append hh3 hh3) hh3) hh3
    exact (core_iteBool (core_unaryLe hh12 (core_comp hk hw)) hh3 hh).of_eq fun _ => rfl
  have hbound : CorePolyTimeFn (fun w => true :: fk w) := core_consBit_of hk true
  exact (core_boundedIndexFold_len hk (core_const [true]) hbound hstep
    (fun w _ st => st.length ≤ (fk w).length + 1)
    (fun _ => by simp)
    (fun w _ st _ hle => by
      dsimp only [stepFn]
      by_cases hfit : unaryLe ((st ++ st ++ st) ++ (st ++ st ++ st) ++
          (st ++ st ++ st) ++ (st ++ st ++ st)) (fk w) = true
      · rw [ite_eq_left hfit]
        rw [unaryLe_eq] at hfit
        have hlen := of_decide_eq_true hfit
        simp only [List.length_append] at hlen ⊢
        omega
      · rw [ite_eq_right hfit]; exact hle)
    (fun _ _ _ hle => by simpa using hle)).of_eq fun _ => rfl

/-- Pure `Word` Horner evaluation `hornerTriWord hU xW aW` computing `hornerTriVec x a`. -/
def hornerTriWord (hU xW aW : Word) : Word :=
  let mU := hU ++ hU
  let z0 := List.replicate mU.length false
  let xRev := revWord xW
  (List.range xRev.length).foldl
    (fun acc j =>
      let b := (dropUnary (List.replicate j true) xRev).headD false
      let prod := mulModTriWord hU aW acc
      if prod.isEmpty then prod
      else Bool.xor (prod.headD false) b :: prod.tail)
    z0

/-- Exact correspondence between `hornerTriWord` and `hornerTriVec`. -/
theorem hornerTriWord_ofFn {r n : Nat} (x : Fin n → Bool) (a : Fin (2 * 3 ^ r) → Bool) :
    hornerTriWord (List.replicate (3 ^ r) true) (List.ofFn x) (List.ofFn a) =
      List.ofFn (hornerTriVec x a) := by
  let hU := List.replicate (3 ^ r) true
  have hmU : (hU ++ hU) = List.replicate (2 * 3 ^ r) true := by
    dsimp only [hU]; rw [← List.replicate_add]; congr 1; omega
  have h3pos : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide)
  have hadd0 : ∀ (v : Fin (2 * 3 ^ r) → Bool) (b : Bool),
      (if (List.ofFn v).isEmpty then List.ofFn v
       else Bool.xor ((List.ofFn v).headD false) b :: (List.ofFn v).tail) =
      List.ofFn (addBit0Vec v b) := by
    intro v b
    have hne : (List.ofFn v).isEmpty = false := by
      cases h : List.ofFn v with
      | nil => have := congrArg List.length h; simp at this
      | cons _ _ => rfl
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem
    · simp only [List.length_cons, List.length_tail, List.length_ofFn]; omega
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_ofFn, addBit0Vec, ↓reduceIte]
        have hhd : (List.ofFn v).headD false = v ⟨0, by omega⟩ := by
          change wordBitAt (List.ofFn v) 0 = _
          rw [wordBitAt_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)]
          simp
        rw [hhd]
      | succ i' =>
        simp only [List.getElem_cons_succ, List.getElem_tail, List.getElem_ofFn, addBit0Vec]
        simp
  dsimp only [hornerTriWord, hornerTriVec]
  rw [revWord_eq, List.length_reverse, List.length_ofFn]
  have hfold_rev : ∀ (l : List (Fin n)) (init : Fin (2 * 3 ^ r) → Bool),
      l.foldr (fun j acc => addBit0Vec (mulModTriVec a acc) (x j)) init =
      l.reverse.foldl (fun acc j => addBit0Vec (mulModTriVec a acc) (x j)) init := by
    intro l init; rw [List.foldl_reverse]
  rw [hfold_rev]
  have hinv : ∀ (t : Nat) (ht : t ≤ n),
      (List.range t).foldl
        (fun acc j =>
          let b := (dropUnary (List.replicate j true) (List.ofFn x).reverse).headD false
          let prod := mulModTriWord hU (List.ofFn a) acc
          if prod.isEmpty then prod else Bool.xor (prod.headD false) b :: prod.tail)
        (List.replicate (hU ++ hU).length false) =
      List.ofFn (((List.finRange n).reverse.take t).foldl
        (fun acc j => addBit0Vec (mulModTriVec a acc) (x j)) (fun _ => false)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.range_zero, List.take_zero, List.foldl_nil, hmU, List.length_replicate]
      apply List.ext_getElem <;> simp
    | succ t ih =>
      intro ht
      have hlt : t < (List.finRange n).reverse.length := by simp; omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hget_rev : (List.finRange n).reverse[t]'hlt = ⟨n - 1 - t, by omega⟩ := by
        rw [List.getElem_reverse]; simp
      have hbit : (dropUnary (List.replicate t true) (List.ofFn x).reverse).headD false =
          x ⟨n - 1 - t, by omega⟩ := by
        change wordBitAt (List.ofFn x).reverse t = _
        rw [wordBitAt_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_reverse]
      rw [hget_rev, hbit, mulModTriWord_ofFn, hadd0]
  rw [hinv n le_rfl, List.take_of_length_le (by simp)]

/-- `CorePolyTimeFn` closure for `hornerTriWord`. -/
theorem core_hornerTriWord {fh fx fa : Word → Word}
    (hh : CorePolyTimeFn fh) (hx : CorePolyTimeFn fx) (ha : CorePolyTimeFn fa) :
    CorePolyTimeFn (fun w => hornerTriWord (fh w) (fx w) (fa w)) := by
  have hmU : CorePolyTimeFn (fun w => fh w ++ fh w) := core_append hh hh
  have hxRev : CorePolyTimeFn (fun w => revWord (fx w)) := core_revWord hx
  let stepFn : Word → Word → Word → Word := fun w jU acc =>
    let b := (dropUnary jU (revWord (fx w))).headD false
    let prod := mulModTriWord (fh w) (fa w) acc
    if prod.isEmpty then prod else Bool.xor (prod.headD false) b :: prod.tail
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hw := core_fst
    have hj := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have hb := core_headBool_of (core_dropUnary hj (core_comp hxRev hw))
    have hprod := core_mulModTriWord (core_comp hh hw) (core_comp ha hw) hacc
    have hxor := core_xorW (core_headBool_of hprod) hb
    have htl := core_tailW_of hprod
    have hcons : CorePolyTimeFn (fun p =>
        Bool.xor ((mulModTriWord (fh (fstWord p)) (fa (fstWord p))
            (sndWord (sndWord p))).headD false)
          ((dropUnary (fstWord (sndWord p)) (revWord (fx (fstWord p)))).headD false) ::
          (mulModTriWord (fh (fstWord p)) (fa (fstWord p)) (sndWord (sndWord p))).tail) :=
      (core_iteBool hxor (core_consBit_of htl true) (core_consBit_of htl false)).of_eq fun p => by
        cases Bool.xor ((mulModTriWord (fh (fstWord p)) (fa (fstWord p))
            (sndWord (sndWord p))).headD false)
            ((dropUnary (fstWord (sndWord p)) (revWord (fx (fstWord p)))).headD false) <;> rfl
    exact (core_iteBool (core_isNil_of hprod) hprod hcons).of_eq fun _ => rfl
  have hlen_mul : ∀ hU a c : Word, (mulModTriWord hU a c).length = (hU ++ hU).length := by
    intro hU a c; dsimp only [mulModTriWord]
    have hinv : ∀ t : Nat,
        (fstWord ((List.range t).foldl
          (fun st j =>
            let acc := fstWord st; let cur := sndWord st
            let acc' := if (dropUnary (List.replicate j true) a).headD false
              then xorWordU (hU ++ hU) acc cur else acc
            pairWord acc' (shiftModTriWord hU cur))
          (pairWord (List.replicate (hU ++ hU).length false) c))).length = (hU ++ hU).length := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, fstWord_pairWord]
        split_ifs
        · dsimp only [xorWordU]; rw [revWord_eq, List.length_reverse]
          have hg : ∀ (x y : Word) (m : Nat) (acc : Word), ((List.range m).foldl (fun acc j =>
              Bool.xor ((dropUnary (List.replicate j true) x).headD false)
                ((dropUnary (List.replicate j true) y).headD false) :: acc) acc).length =
              acc.length + m := by
            intro x y m; induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro acc
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp only [List.length_cons, ihm]; omega
          rw [hg _ _ (hU ++ hU).length [], List.length_nil, Nat.zero_add]
        · exact ih
    exact hinv (hU ++ hU).length
  exact (core_boundedIndexFold_len hxRev (core_zeroRep hmU) hmU hstep
    (fun w _ st => st.length = (fh w ++ fh w).length)
    (fun _ => List.length_replicate)
    (fun w k st _ _ => by
      dsimp only [stepFn]
      set prod := mulModTriWord (fh w) (fa w) st
      have hp : prod.length = (fh w ++ fh w).length := hlen_mul _ _ _
      cases h : prod with
      | nil => simp [← h, hp]
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.length_cons]
        rw [h, List.length_cons] at hp; exact hp)
    (fun _ _ _ h => le_of_eq h)).of_eq fun _ => rfl

/-- Pure `Word` implementation of `cl22Enc` taking `kU = 1^k`, `xW`, `zW`. -/
def cl22EncWord (kU xW zW : Word) : Bool :=
  let hU := triHalfUnaryW kU
  let mU := hU ++ hU
  let aW := takeUnary mU zW
  let bW := takeUnary mU (dropUnary mU zW)
  dotBool (hornerTriWord hU xW aW) bW

/-- `dotBool` on equal-length `List.ofFn` agrees with `vecDotBool`. -/
private theorem dotBool_ofFn {m : Nat} (u v : Fin m → Bool) :
    dotBool (List.ofFn u) (List.ofFn v) = vecDotBool u v := by
  have hgen : ∀ (l₁ l₂ : Word) (c : Bool),
      l₁.length = l₂.length →
      (List.zipWith (fun a b => a && b) l₁ l₂).foldl Bool.xor c =
      (List.range l₁.length).foldl
        (fun acc j => Bool.xor acc (l₁.getD j false && l₂.getD j false)) c := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ c h; cases l₂ <;> simp_all
    | cons a as ih =>
      intro l₂ c h
      cases l₂ with
      | nil => simp at h
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zipWith_cons_cons, List.foldl_cons, List.length_cons,
          List.range_succ_eq_map, List.foldl_map]
        exact ih bs (Bool.xor c (a && b)) h
  dsimp only [dotBool, vecDotBool]
  have hdot : dotBool (List.ofFn u) (List.ofFn v) =
      (List.zipWith (fun a b => a && b) (List.ofFn u) (List.ofFn v)).foldl Bool.xor false := by
    have haux : ∀ (xs ys : Word), dotBool xs ys =
        (List.zipWith (fun a b => a && b) xs ys).foldl Bool.xor false := by
      intro xs
      induction xs with
      | nil => intro ys; cases ys <;> rfl
      | cons a as ih =>
        intro ys; cases ys with
        | nil => rfl
        | cons b bs =>
          dsimp only [dotBool]
          rw [List.zipWith_cons_cons, List.foldl_cons, Bool.false_xor]
          have hinit : ∀ (zs : Word) (c : Bool),
              zs.foldl Bool.xor c = Bool.xor c (zs.foldl Bool.xor false) := by
            intro zs; induction zs with
            | nil => intro c; simp
            | cons z zs' ihz =>
              intro c; simp only [List.foldl_cons, Bool.false_xor]
              rw [ihz (Bool.xor c z), ihz z, Bool.xor_assoc]
          rw [hinit, ← ih bs]
    exact haux _ _
  rw [hdot, hgen _ _ false (by simp), List.length_ofFn]
  have hfin : ∀ (t : Nat) (ht : t ≤ m),
      (List.range t).foldl
        (fun acc j => Bool.xor acc ((List.ofFn u).getD j false && (List.ofFn v).getD j false)) false =
      ((List.finRange m).take t).foldl (fun acc j => Bool.xor acc (u j && v j)) false := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hlt : t < (List.finRange m).length := by simp; omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : t < (List.ofFn u).length),
        List.getElem?_eq_getElem (by simp; omega : t < (List.ofFn v).length)]
  rw [hfin m le_rfl, List.take_of_length_le (by simp)]

/-- Exact correspondence between `cl22EncWord` and `cl22Enc`. -/
theorem cl22EncWord_ofFn {n k : Nat} (hk : 4 ≤ k) (x : Fin n → Bool) (z : Fin k → Bool) :
    cl22EncWord (List.replicate k true) (List.ofFn x) (List.ofFn z) = cl22Enc n k hk x z := by
  dsimp only [cl22EncWord, cl22Enc]
  rw [triHalfUnaryW_eq hk]
  have hm1 : 2 * triDeg k ≤ k := by have := (triDeg_bounds hk).2.1; omega
  have hmU : List.replicate (3 ^ triExp k) true ++ List.replicate (3 ^ triExp k) true =
      List.replicate (triDeg k) true := by
    dsimp only [triDeg]; rw [← List.replicate_add]; congr 1; omega
  rw [hmU, takeUnary_eq, takeUnary_eq, dropUnary_eq, List.length_replicate]
  have ha : (List.ofFn z).take (triDeg k) =
      List.ofFn (fun j : Fin (triDeg k) => z ⟨j.1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2; simp
  have hb : ((List.ofFn z).drop (triDeg k)).take (triDeg k) =
      List.ofFn (fun j : Fin (triDeg k) => z ⟨triDeg k + j.1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2; simp
  rw [ha, hb, hornerTriWord_ofFn, dotBool_ofFn]

/-- `CorePolyTimeFn` and `BMPolyTimeFn` compilation of `cl22EncWord` (`0` Turing-tape chasm!). -/
theorem cl22EncWord_bmPolyTimeFn :
    CorePolyTimeFn (fun u =>
      [cl22EncWord (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) ∧
    BMPolyTimeFn (fun u =>
      [cl22EncWord (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) := by
  have hk := core_fst
  have hx := core_fst_of core_snd
  have hz := core_snd_of core_snd
  have hh := core_triHalfUnaryW hk
  have hm := core_append hh hh
  have ha := core_takeUnary hm hz
  have hb := core_takeUnary hm (core_dropUnary hm hz)
  have hhor := core_hornerTriWord hh hx ha
  have hcore := core_dotBool hhor hb
  exact ⟨hcore, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore⟩

/-! ## Section 3: Repaired `Lemma 20` (`[CL22-E7]`) & Kolmogorov-Free `Theorem 12` (`[CL22-E3]`) -/

/-- Counterexample witnessing `[CL22-E7]` (`CL '22` Appendix A L1354, L1384, L1404):
at `n = 6, k = 2 = n / 3`, (1) even for list size `1`, `2^(2n/3) / 2^n = 2^(-n/3) > 2^(-n/2)`
(`2^(n/2) * 2^(2n/3) = 128 > 64 = 2^n`), and (2) the shifted dictionary `|H'| = 2^k * 2^(n/2)`
equals `2^(5n/6) = 32 > 16 = 2^(2n/3)`. -/
theorem cl22_e7_lemma20_paper_bound_false :
    let n := 6
    let k := 2
    3 * k ≤ n ∧
    2 ^ (n / 2) * 2 ^ (2 * n / 3) > 2 ^ n ∧
    2 ^ k * 2 ^ (n / 2) > 2 ^ (2 * n / 3) := by
  decide

/-- **Repaired Lemma 20 (`CL '22` Appendix A, `[CL22-E7]` & `[CL22-E2]`):**
for every `1 ≤ n`, `4 ≤ k ≤ n / 3`, and every dictionary `H'` of `k`-variable Boolean functions
satisfying `H'.card ≤ 2 ^ (n / 2 + k)`, the set `badX` of messages `x : Fin n → Bool` whose
codeword `cl22Enc n k hk x` agrees with some `f ∈ H'` on at least
`2 ^ k / 2 + n * 2 ^ (k - k / 16)` inputs satisfies:
`badX.card * (2 * n ^ 2 * 2 ^ (n / 8)) ≤ 2 ^ n` (and hence `badX.card * 2 ^ (n / 8) ≤ 2 ^ n` and
`badX.card * 2 ^ (3 * k / 8) ≤ 2 ^ n`). -/
theorem cl22_lemma20_repaired {n k : Nat} (hn : 1 ≤ n) (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (H' : Finset ((Fin k → Bool) → Bool)) (hH : H'.card ≤ 2 ^ (n / 2 + k)) :
    let badX : Finset (Fin n → Bool) :=
      Finset.univ.filter fun x =>
        ∃ f ∈ H', 2 ^ k + 2 * n * 2 ^ (k - k / 16) ≤ 2 * agreeCount (cl22Enc n k hk x) f
    badX.card * (2 * n ^ 2 * 2 ^ (n / 8)) ≤ 2 ^ n ∧
    badX.card * 2 ^ (n / 8) ≤ 2 ^ n ∧
    badX.card * 2 ^ (3 * k / 8) ≤ 2 ^ n := by
  intro badX
  let LOf : ((Fin k → Bool) → Bool) → Finset (Fin n → Bool) := fun f =>
    Finset.univ.filter fun x =>
      2 ^ k + 2 * n * 2 ^ (k - k / 16) ≤ 2 * agreeCount (cl22Enc n k hk x) f
  have hsub : badX ⊆ H'.biUnion LOf := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨f, hf, hagr⟩
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hagr⟩⟩
  have hmul_sum : badX.card * (2 * n ^ 2) ≤ ∑ f ∈ H', (LOf f).card * (2 * n ^ 2) := by
    calc badX.card * (2 * n ^ 2)
        ≤ (H'.biUnion LOf).card * (2 * n ^ 2) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ f ∈ H', (LOf f).card) * (2 * n ^ 2) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ f ∈ H', (LOf f).card * (2 * n ^ 2) := Finset.sum_mul _ _ _
  have hsum_le : ∑ f ∈ H', (LOf f).card * (2 * n ^ 2) ≤ H'.card * 2 ^ (2 * (k / 16)) := by
    calc ∑ f ∈ H', (LOf f).card * (2 * n ^ 2)
        ≤ ∑ _f ∈ H', 2 ^ (2 * (k / 16)) :=
          Finset.sum_le_sum fun f _ => cl22Enc_list_decode_bound hn hk f
      _ = H'.card * 2 ^ (2 * (k / 16)) := by rw [Finset.sum_const, smul_eq_mul]
  have hexp : n / 2 + k + 2 * (k / 16) + n / 8 ≤ n := by omega
  have hmain : badX.card * (2 * n ^ 2 * 2 ^ (n / 8)) ≤ 2 ^ n := by
    calc badX.card * (2 * n ^ 2 * 2 ^ (n / 8))
        = (badX.card * (2 * n ^ 2)) * 2 ^ (n / 8) := by ring
      _ ≤ (H'.card * 2 ^ (2 * (k / 16))) * 2 ^ (n / 8) :=
          Nat.mul_le_mul_right _ (hmul_sum.trans hsum_le)
      _ ≤ (2 ^ (n / 2 + k) * 2 ^ (2 * (k / 16))) * 2 ^ (n / 8) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hH)
      _ = 2 ^ (n / 2 + k + 2 * (k / 16) + n / 8) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have h2n2 : 1 ≤ 2 * n ^ 2 := by nlinarith
  have hmid : badX.card * 2 ^ (n / 8) ≤ 2 ^ n := by
    calc badX.card * 2 ^ (n / 8) = badX.card * (1 * 2 ^ (n / 8)) := by ring
      _ ≤ badX.card * (2 * n ^ 2 * 2 ^ (n / 8)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2n2)
      _ ≤ 2 ^ n := hmain
  have hk_exp : 3 * k / 8 ≤ n / 8 := Nat.div_le_div_right h3k
  have htail : badX.card * 2 ^ (3 * k / 8) ≤ 2 ^ n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk_exp)).trans hmid
  exact ⟨hmain, hmid, htail⟩

/-- Pairwise-disjoint family of `m = n / k` exact-`k` variable blocks inside `Fin n` (`[CL22-E3]`). -/
structure ExactBlockFamily (n k : Nat) where
  -- Injection enumerating the `k` coordinates of block `i : Fin (n / k)`.
  coord : Fin (n / k) → Fin k → Fin n
  -- Global injectivity: all `(n / k) * k` coordinates across all blocks are pairwise distinct.
  coord_inj : Function.Injective (fun p : Fin (n / k) × Fin k => coord p.1 p.2)

/-- The `i`-th variable block `S_i ⊆ Fin n` of an `ExactBlockFamily n k`. -/
def ExactBlockFamily.block {n k : Nat} (F : ExactBlockFamily n k) (i : Fin (n / k)) :
    Finset (Fin n) :=
  Finset.univ.image (F.coord i)

/-- Every block of an `ExactBlockFamily n k` has exact cardinality `k`, and distinct blocks are
pairwise disjoint. -/
theorem ExactBlockFamily.block_props {n k : Nat} (F : ExactBlockFamily n k) :
    (∀ i : Fin (n / k), (F.block i).card = k) ∧
    Pairwise fun i₁ i₂ : Fin (n / k) => Disjoint (F.block i₁) (F.block i₂) := by
  constructor
  · intro i
    dsimp only [ExactBlockFamily.block]
    have hinj : Function.Injective (F.coord i) := fun j₁ j₂ h =>
      congrArg Prod.snd (@F.coord_inj (i, j₁) (i, j₂) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, hEq⟩
    exact hne (congrArg Prod.fst (@F.coord_inj (i₁, j₁) (i₂, j₂) hEq.symm))

/-- Canonical strided exact-`k` block family: block `i` picks the `i`-th bit from each of the `k`
contiguous `m`-bit parity chunks (`coord i j = j * m + i`, where `m = n / k`). -/
def stdBlockFamily (n k : Nat) : ExactBlockFamily n k where
  coord i j := ⟨j.1 * (n / k) + i.1, by
    have hmul : (j.1 + 1) * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ j.2
    have hdiv : k * (n / k) ≤ n := Nat.mul_div_le n k
    have hexp : (j.1 + 1) * (n / k) = j.1 * (n / k) + n / k := by
      rw [Nat.add_mul, one_mul]
    omega⟩
  coord_inj := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
    have hval := congrArg Fin.val h
    dsimp only at hval
    have hm : 0 < n / k := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.2
    have hq : j₁.1 = j₂.1 := by
      have h1 : (j₁.1 * (n / k) + i₁.1) / (n / k) = j₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i₁.2, Nat.add_zero]
      have h2 : (j₂.1 * (n / k) + i₂.1) / (n / k) = j₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i₂.2, Nat.add_zero]
      rw [← h1, ← h2, hval]
    have hr : i₁.1 = i₂.1 := by rw [hq] at hval; omega
    exact Prod.ext (Fin.ext hr) (Fin.ext hq)

/-- Parity-index map `α_F : (Fin n → Bool) → (Fin k → Bool)` XORing the `j`-th variable across
all `m = n / k` blocks of `F`. -/
def alphaMap {n k : Nat} (F : ExactBlockFamily n k) (y : Fin n → Bool) : Fin k → Bool :=
  fun j => (List.finRange (n / k)).foldl (fun acc i => Bool.xor acc (y (F.coord i j))) false

/-- Generalized Andreev function `A_{F, k}(x, y) = cl22Enc n k hk x (alphaMap F y)` on `2n` bits. -/
def cl22AndreevFn (n k : Nat) (hk : 4 ≤ k) (F : ExactBlockFamily n k)
    (x y : Fin n → Bool) : Bool :=
  cl22Enc n k hk x (alphaMap F y)

/-- Patches assignment `y` on block `F.block i` with local `k`-bit vector `z : Fin k → Bool`. -/
noncomputable def patchBlock {n k : Nat} (F : ExactBlockFamily n k) (i : Fin (n / k))
    (y : Fin n → Bool) (z : Fin k → Bool) : Fin n → Bool :=
  fun v =>
    if h : ∃ j : Fin k, F.coord i j = v then z (Classical.choose h) else y v

/-- Value of `patchBlock F i y z` at `F.coord i j` is `z j`, and at any `v ∉ F.block i` is `y v`. -/
theorem patchBlock_spec {n k : Nat} (F : ExactBlockFamily n k) (i : Fin (n / k))
    (y : Fin n → Bool) (z : Fin k → Bool) :
    (∀ j : Fin k, patchBlock F i y z (F.coord i j) = z j) ∧
    (∀ v : Fin n, v ∉ F.block i → patchBlock F i y z v = y v) := by
  constructor
  · intro j
    dsimp only [patchBlock]
    have hex : ∃ j' : Fin k, F.coord i j' = F.coord i j := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hj' := Classical.choose_spec hex
    congr 1
    exact congrArg Prod.snd (@F.coord_inj (i, Classical.choose hex) (i, j) hj')
  · intro v hv
    dsimp only [patchBlock]
    have hnot : ¬ ∃ j : Fin k, F.coord i j = v := by
      rintro ⟨j, rfl⟩; exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    rw [dite_eq_right hnot]

/-- Under `patchBlock F i y z`, `alphaMap F` shifts `z` by the outer parity `w(y)`! -/
theorem alphaMap_patchBlock {n k : Nat} (F : ExactBlockFamily n k) (iStar : Fin (n / k))
    (y : Fin n → Bool) (z : Fin k → Bool) :
    alphaMap F (patchBlock F iStar y z) =
      xorVec z (fun j =>
        (List.finRange (n / k)).foldl
          (fun acc i => if i = iStar then acc else Bool.xor acc (y (F.coord i j))) false) := by
  funext j
  dsimp only [alphaMap, xorVec]
  have hfold_init : ∀ (l : List (Fin (n / k))) (f : Fin (n / k) → Bool) (c : Bool),
      l.foldl (fun acc i => Bool.xor acc (f i)) c =
        Bool.xor c (l.foldl (fun acc i => Bool.xor acc (f i)) false) := by
    intro l f; induction l with
    | nil => intro c; simp
    | cons hd tl ih =>
      intro c; simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (Bool.xor c (f hd)), ih (f hd), Bool.xor_assoc]
  have hgen : ∀ (l : List (Fin (n / k))), l.Nodup →
      l.foldl (fun acc i => Bool.xor acc (patchBlock F iStar y z (F.coord i j))) false =
      Bool.xor (if iStar ∈ l then z j else false)
        (l.foldl (fun acc i => if i = iStar then acc else Bool.xor acc (y (F.coord i j))) false) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hnd
      have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, Bool.false_xor]
      rw [hfold_init tl (fun i => patchBlock F iStar y z (F.coord i j)), ih hnd_tl]
      by_cases hEq : hd = iStar
      · subst hEq
        simp only [List.mem_cons, true_or, ↓reduceIte, hnot, (patchBlock_spec F hd y z).1 j]
        simp
      · have hne : iStar ≠ hd := Ne.symm hEq
        have hv_out : F.coord hd j ∉ F.block iStar := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j', _, hEq'⟩
          exact hEq (congrArg Prod.fst (@F.coord_inj (hd, j) (iStar, j') hEq'.symm))
        rw [(patchBlock_spec F iStar y z).2 _ hv_out, ite_eq_right hEq]
        have htl_init : ∀ (c : Bool),
            tl.foldl (fun acc i => if i = iStar then acc else Bool.xor acc (y (F.coord i j))) c =
              Bool.xor c (tl.foldl
                (fun acc i => if i = iStar then acc else Bool.xor acc (y (F.coord i j))) false) := by
          intro c
          have h1 : ∀ (ls : List (Fin (n / k))) (c0 : Bool),
              ls.foldl (fun acc i => if i = iStar then acc else Bool.xor acc (y (F.coord i j))) c0 =
              ls.foldl (fun acc i => Bool.xor acc (if i = iStar then false else y (F.coord i j))) c0 := by
            intro ls; induction ls with
            | nil => intro _; rfl
            | cons a as ihas =>
              intro c0; simp only [List.foldl_cons]
              by_cases ha : a = iStar <;> simp [ha, ihas]
          rw [h1, hfold_init tl (fun i => if i = iStar then false else y (F.coord i j)), ← h1]
        rw [htl_init (y (F.coord hd j))]
        simp only [List.mem_cons, hne, false_or]
        cases (if iStar ∈ tl then z j else false) <;>
          cases y (F.coord hd j) <;>
          cases tl.foldl (fun acc i => if i = iStar then acc else Bool.xor acc (y (F.coord i j))) false <;>
          decide
  simpa [List.mem_finRange] using hgen (List.finRange (n / k)) (List.nodup_finRange (n / k))

/-- **Theorem 12 (`CL '22`, Unified Kolmogorov-Free Average-Case Nečiporuk Meta-Theorem,
incorporating `[CL22-E2]`, `[CL22-E3]`, `[CL22-E7]`):**
for every `1 ≤ n`, `4 ≤ k ≤ n / 3`, exact-`k` disjoint block family `F : ExactBlockFamily n k`,
uniform `k`-variable dictionary `H` with `H.card ≤ 2 ^ (n / 2)`, and any Boolean function
`C : (Fin n → Bool) → (Fin n → Bool) → Bool` such that for every `x : Fin n → Bool` there exists a
block `i* : Fin (n / k)` whose every outer restriction `z ↦ C x (patchBlock F i* y z)` lies in `H`,
the average-case agreement on `{0, 1}^n × {0, 1}^n` satisfies:
`(agreeCount C A : ℝ) / 2 ^ (2 * n) ≤ 1 / 2 + (n : ℝ) / 2 ^ (k / 16) + 1 / 2 ^ (n / 8)`
(and in exact `Nat`: `2 * agreeCount * 2 ^ (k / 16) * 2 ^ (n / 8) ≤ ...`). -/
theorem cl22_theorem12_avg_nechiporuk {n k : Nat} (hn : 1 ≤ n) (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (F : ExactBlockFamily n k)
    (H : Finset ((Fin k → Bool) → Bool)) (hH : H.card ≤ 2 ^ (n / 2))
    (C : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (hsub : ∀ x : Fin n → Bool, ∃ i : Fin (n / k), ∀ y : Fin n → Bool,
      (fun z : Fin k → Bool => C x (patchBlock F i y z)) ∈ H) :
    ((agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C p.1 p.2)
        (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8) := by
  -- Construct shifted dictionary `H' = { z ↦ h (xorVec z w) | h ∈ H, w ∈ {0, 1}^k }`.
  let shiftFn : ((Fin k → Bool) → Bool) × (Fin k → Bool) → ((Fin k → Bool) → Bool) :=
    fun p z => p.1 (xorVec z p.2)
  let H' : Finset ((Fin k → Bool) → Bool) := (H ×ˢ Finset.univ).image shiftFn
  have hH'_card : H'.card ≤ 2 ^ (n / 2 + k) := by
    calc H'.card ≤ (H ×ˢ (Finset.univ : Finset (Fin k → Bool))).card := Finset.card_image_le
      _ = H.card * 2 ^ k := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      _ ≤ 2 ^ (n / 2) * 2 ^ k := Nat.mul_le_mul_right _ hH
      _ = 2 ^ (n / 2 + k) := (Nat.pow_add 2 (n / 2) k).symm
  let badX : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x =>
      ∃ f ∈ H', 2 ^ k + 2 * n * 2 ^ (k - k / 16) ≤ 2 * agreeCount (cl22Enc n k hk x) f
  have hbad := (cl22_lemma20_repaired hn hk h3k H' hH'_card).2.1
  -- For every good `x ∉ badX`, bound `2 * agreeCount (C x) (A x) ≤ 2^n + 2*n * 2^(n - k/16)`!
  have hgood_bound : ∀ x : Fin n → Bool, x ∉ badX →
      2 * agreeCount (C x) (cl22AndreevFn n k hk F x) * 2 ^ (k / 16) ≤
        2 ^ n * 2 ^ (k / 16) + 2 * n * 2 ^ n := by
    intro x hgood
    obtain ⟨iStar, hiStar⟩ := hsub x
    -- Double-count over `(y, z) ∈ {0,1}^n × {0,1}^k`: `patchBlock F iStar y z` hits every `y'`
    -- exactly `2^k` times!
    have hdouble : 2 ^ k * agreeCount (C x) (cl22AndreevFn n k hk F x) =
        ∑ y : Fin n → Bool,
          agreeCount (fun z : Fin k → Bool => C x (patchBlock F iStar y z))
                     (fun z : Fin k → Bool => cl22AndreevFn n k hk F x (patchBlock F iStar y z)) := by
      -- For fixed `z`, `y ↦ patchBlock F iStar y z`? No: `y ↦ patchBlock F iStar y z` is NOT bijective,
      -- instead `y ↦ patchBlock F iStar y (xorVec (readBlock F iStar y) z)` IS a bijection for EVERY `z`!
      let readBlk : (Fin n → Bool) → (Fin k → Bool) := fun y j => y (F.coord iStar j)
      have hbi : ∀ z : Fin k → Bool,
          Function.Bijective (fun y : Fin n → Bool => patchBlock F iStar y (xorVec (readBlk y) z)) := by
        intro z
        refine Function.Involutive.bijective fun y => ?_
        funext v
        by_cases hv : v ∈ F.block iStar
        · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          rw [(patchBlock_spec F iStar _ _).1 j]
          dsimp only [xorVec, readBlk]
          rw [(patchBlock_spec F iStar _ _).1 j]
          dsimp only [xorVec]
          cases y (F.coord iStar j) <;> cases z j <;> rfl
        · rw [(patchBlock_spec F iStar _ _).2 v hv, (patchBlock_spec F iStar _ _).2 v hv]
      have hsum_z : ∀ z : Fin k → Bool,
          agreeCount (C x) (cl22AndreevFn n k hk F x) =
          (Finset.univ.filter fun y : Fin n → Bool =>
            C x (patchBlock F iStar y (xorVec (readBlk y) z)) =
            cl22AndreevFn n k hk F x (patchBlock F iStar y (xorVec (readBlk y) z))).card := by
        intro z
        let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.ofBijective _ (hbi z)
        dsimp only [agreeCount]
        symm
        refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
        · intro y₁ _ y₂ _ h; exact e.injective h
        · intro y' hy'
          refine ⟨e.symm y', ?_, e.apply_symm_apply y'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
          change C x (e (e.symm y')) = cl22AndreevFn n k hk F x (e (e.symm y'))
          rw [e.apply_symm_apply]
          exact hy'
      calc 2 ^ k * agreeCount (C x) (cl22AndreevFn n k hk F x)
          = ∑ z : Fin k → Bool, agreeCount (C x) (cl22AndreevFn n k hk F x) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
        _ = ∑ z : Fin k → Bool, ∑ y : Fin n → Bool,
              if C x (patchBlock F iStar y (xorVec (readBlk y) z)) =
                 cl22AndreevFn n k hk F x (patchBlock F iStar y (xorVec (readBlk y) z))
              then 1 else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hsum_z z, Finset.card_filter]
        _ = ∑ y : Fin n → Bool, ∑ z : Fin k → Bool,
              if C x (patchBlock F iStar y (xorVec (readBlk y) z)) =
                 cl22AndreevFn n k hk F x (patchBlock F iStar y (xorVec (readBlk y) z))
              then 1 else 0 := Finset.sum_comm
        _ = ∑ y : Fin n → Bool,
              agreeCount (fun z : Fin k → Bool => C x (patchBlock F iStar y z))
                         (fun z : Fin k → Bool => cl22AndreevFn n k hk F x (patchBlock F iStar y z)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            let ex : (Fin k → Bool) ≃ (Fin k → Bool) :=
              { toFun := fun z => xorVec (readBlk y) z
                invFun := fun z => xorVec (readBlk y) z
                left_inv := fun z => by funext j; dsimp only [xorVec]; cases readBlk y j <;> cases z j <;> decide
                right_inv := fun z => by funext j; dsimp only [xorVec]; cases readBlk y j <;> cases z j <;> decide }
            have hsum_ex := Fintype.sum_equiv ex
              (fun z => if C x (patchBlock F iStar y (xorVec (readBlk y) z)) =
                  cl22AndreevFn n k hk F x (patchBlock F iStar y (xorVec (readBlk y) z))
                then (1 : Nat) else 0)
              (fun u => if C x (patchBlock F iStar y u) =
                  cl22AndreevFn n k hk F x (patchBlock F iStar y u)
                then (1 : Nat) else 0)
              (fun _ => rfl)
            rw [hsum_ex, ← Finset.card_filter]
            rfl
    -- Bound each inner `y` term using `x ∉ badX`!
    have hinner_y : ∀ y : Fin n → Bool,
        2 * agreeCount (fun z : Fin k → Bool => C x (patchBlock F iStar y z))
                       (fun z : Fin k → Bool => cl22AndreevFn n k hk F x (patchBlock F iStar y z)) ≤
          2 ^ k + 2 * n * 2 ^ (k - k / 16) := by
      intro y
      let w : Fin k → Bool := fun j =>
        (List.finRange (n / k)).foldl
          (fun acc i => if i = iStar then acc else Bool.xor acc (y (F.coord i j))) false
      let h : (Fin k → Bool) → Bool := fun z => C x (patchBlock F iStar y z)
      have hh_mem : h ∈ H := hiStar y
      let f : (Fin k → Bool) → Bool := shiftFn (h, w)
      have hf_mem : f ∈ H' :=
        Finset.mem_image.mpr ⟨(h, w), Finset.mem_product.mpr ⟨hh_mem, Finset.mem_univ w⟩, rfl⟩
      have hnot_bad : ¬ (2 ^ k + 2 * n * 2 ^ (k - k / 16) ≤ 2 * agreeCount (cl22Enc n k hk x) f) := by
        intro hle
        exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨f, hf_mem, hle⟩⟩)
      have hagr_eq :
          agreeCount (fun z : Fin k → Bool => C x (patchBlock F iStar y z))
                     (fun z : Fin k → Bool => cl22AndreevFn n k hk F x (patchBlock F iStar y z)) =
          agreeCount (cl22Enc n k hk x) f := by
        let ex : (Fin k → Bool) ≃ (Fin k → Bool) :=
          { toFun := fun z => xorVec z w
            invFun := fun z => xorVec z w
            left_inv := fun z => by funext j; dsimp only [xorVec]; cases z j <;> cases w j <;> decide
            right_inv := fun z => by funext j; dsimp only [xorVec]; cases z j <;> cases w j <;> decide }
        dsimp only [agreeCount]
        refine Finset.card_bij (fun z _ => ex z) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          dsimp only [cl22AndreevFn] at hz
          rw [alphaMap_patchBlock F iStar y z] at hz
          dsimp only [f, shiftFn, h]
          change cl22Enc n k hk x (xorVec z w) =
            C x (patchBlock F iStar y (xorVec (xorVec z w) w))
          have hinv : xorVec (xorVec z w) w = z := ex.left_inv z
          rw [hinv]; exact hz.symm
        · intro z₁ _ z₂ _ hEq; exact ex.injective hEq
        · intro u hu
          refine ⟨ex.symm u, ?_, ex.apply_symm_apply u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          dsimp only [cl22AndreevFn]
          rw [alphaMap_patchBlock F iStar y (ex.symm u)]
          have hinv : xorVec (ex.symm u) w = u := ex.apply_symm_apply u
          rw [hinv]
          dsimp only [f, shiftFn, h, ex] at hu
          exact hu.symm
      rw [hagr_eq]; omega
    -- Aggregate over all `2^n` choices of `y` and cancel `2^k`!
    have hsum_all : 2 ^ k * (2 * agreeCount (C x) (cl22AndreevFn n k hk F x)) ≤
        2 ^ n * (2 ^ k + 2 * n * 2 ^ (k - k / 16)) := by
      calc 2 ^ k * (2 * agreeCount (C x) (cl22AndreevFn n k hk F x))
          = 2 * (2 ^ k * agreeCount (C x) (cl22AndreevFn n k hk F x)) := by ring
        _ = ∑ y : Fin n → Bool, 2 *
              agreeCount (fun z : Fin k → Bool => C x (patchBlock F iStar y z))
                         (fun z : Fin k → Bool => cl22AndreevFn n k hk F x (patchBlock F iStar y z)) := by
            rw [hdouble, Finset.mul_sum]
        _ ≤ ∑ _y : Fin n → Bool, (2 ^ k + 2 * n * 2 ^ (k - k / 16)) :=
            Finset.sum_le_sum fun y _ => hinner_y y
        _ = 2 ^ n * (2 ^ k + 2 * n * 2 ^ (k - k / 16)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
    have hexp_k : 2 ^ (k - k / 16) * 2 ^ (k / 16) = 2 ^ k := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul_k : 2 ^ k * (2 * agreeCount (C x) (cl22AndreevFn n k hk F x) * 2 ^ (k / 16)) ≤
        2 ^ k * (2 ^ n * 2 ^ (k / 16) + 2 * n * 2 ^ n) := by
      calc 2 ^ k * (2 * agreeCount (C x) (cl22AndreevFn n k hk F x) * 2 ^ (k / 16))
          = (2 ^ k * (2 * agreeCount (C x) (cl22AndreevFn n k hk F x))) * 2 ^ (k / 16) := by ring
        _ ≤ (2 ^ n * (2 ^ k + 2 * n * 2 ^ (k - k / 16))) * 2 ^ (k / 16) :=
            Nat.mul_le_mul_right _ hsum_all
        _ = 2 ^ n * (2 ^ k * 2 ^ (k / 16) + 2 * n * (2 ^ (k - k / 16) * 2 ^ (k / 16))) := by ring
        _ = 2 ^ n * (2 ^ k * 2 ^ (k / 16) + 2 * n * 2 ^ k) := by rw [hexp_k]
        _ = 2 ^ k * (2 ^ n * 2 ^ (k / 16) + 2 * n * 2 ^ n) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_k (Nat.pow_pos (by decide : 0 < 2))
  -- Sum over all `x ∈ Fin n → Bool`, splitting `x ∈ badX` vs `x ∉ badX`.
  have hsplit_xy :
      agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C p.1 p.2)
        (fun p => cl22AndreevFn n k hk F p.1 p.2) =
      ∑ x : Fin n → Bool, agreeCount (C x) (cl22AndreevFn n k hk F x) := by
    dsimp only [agreeCount]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  have htotal_nat :
      2 * agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C p.1 p.2)
          (fun p => cl22AndreevFn n k hk F p.1 p.2) * 2 ^ (k / 16) * 2 ^ (n / 8) ≤
      2 ^ (2 * n) * 2 ^ (k / 16) * 2 ^ (n / 8) +
      2 * n * 2 ^ (2 * n) * 2 ^ (n / 8) +
      2 * 2 ^ (2 * n) * 2 ^ (k / 16) := by
    rw [hsplit_xy, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ badX)]
    have hbad_sum : (∑ x ∈ Finset.univ.filter (fun x => x ∈ badX),
        2 * agreeCount (C x) (cl22AndreevFn n k hk F x) * 2 ^ (k / 16) * 2 ^ (n / 8)) ≤
        2 * 2 ^ (2 * n) * 2 ^ (k / 16) := by
      have hterm : ∀ x : Fin n → Bool, agreeCount (C x) (cl22AndreevFn n k hk F x) ≤ 2 ^ n := by
        intro x; dsimp only [agreeCount]
        calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
              Finset.card_filter_le _ _
          _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hfilt_eq : Finset.univ.filter (fun x => x ∈ badX) = badX := by ext x; simp
      rw [hfilt_eq]
      calc ∑ x ∈ badX, 2 * agreeCount (C x) (cl22AndreevFn n k hk F x) * 2 ^ (k / 16) * 2 ^ (n / 8)
          ≤ ∑ _x ∈ badX, (2 * 2 ^ n * 2 ^ (k / 16) * 2 ^ (n / 8)) :=
            Finset.sum_le_sum fun x _ =>
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hterm x)))
        _ = (badX.card * 2 ^ (n / 8)) * (2 * 2 ^ n * 2 ^ (k / 16)) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 2 ^ n * (2 * 2 ^ n * 2 ^ (k / 16)) := Nat.mul_le_mul_right _ hbad
        _ = 2 * (2 ^ n * 2 ^ n) * 2 ^ (k / 16) := by ring
        _ = 2 * 2 ^ (2 * n) * 2 ^ (k / 16) := by rw [← Nat.pow_add, ← two_mul]
    have hgood_sum : (∑ x ∈ Finset.univ.filter (fun x => x ∉ badX),
        2 * agreeCount (C x) (cl22AndreevFn n k hk F x) * 2 ^ (k / 16) * 2 ^ (n / 8)) ≤
        2 ^ (2 * n) * 2 ^ (k / 16) * 2 ^ (n / 8) + 2 * n * 2 ^ (2 * n) * 2 ^ (n / 8) := by
      calc ∑ x ∈ Finset.univ.filter (fun x => x ∉ badX),
              2 * agreeCount (C x) (cl22AndreevFn n k hk F x) * 2 ^ (k / 16) * 2 ^ (n / 8)
          ≤ ∑ _x ∈ Finset.univ.filter (fun x => x ∉ badX),
              ((2 ^ n * 2 ^ (k / 16) + 2 * n * 2 ^ n) * 2 ^ (n / 8)) :=
            Finset.sum_le_sum fun x hx =>
              Nat.mul_le_mul_right _ (hgood_bound x (Finset.mem_filter.mp hx).2)
        _ = (Finset.univ.filter (fun x => x ∉ badX)).card *
              ((2 ^ n * 2 ^ (k / 16) + 2 * n * 2 ^ n) * 2 ^ (n / 8)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ n * ((2 ^ n * 2 ^ (k / 16) + 2 * n * 2 ^ n) * 2 ^ (n / 8)) := by
            refine Nat.mul_le_mul_right _ ?_
            calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
                  Finset.card_filter_le _ _
              _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ = (2 ^ n * 2 ^ n) * 2 ^ (k / 16) * 2 ^ (n / 8) +
            2 * n * (2 ^ n * 2 ^ n) * 2 ^ (n / 8) := by ring
        _ = 2 ^ (2 * n) * 2 ^ (k / 16) * 2 ^ (n / 8) + 2 * n * 2 ^ (2 * n) * 2 ^ (n / 8) := by
            rw [← Nat.pow_add, ← two_mul]
    omega
  -- Cast exact `Nat` inequality to `ℝ` and divide by `2 * 2^(2*n) * 2^(k/16) * 2^(n/8)`.
  have hcast :
      (2 : ℝ) * (agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C p.1 p.2)
          (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) * (2 : ℝ) ^ (k / 16) * (2 : ℝ) ^ (n / 8) ≤
      (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (k / 16) * (2 : ℝ) ^ (n / 8) +
      2 * (n : ℝ) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n / 8) +
      2 * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (k / 16) := by
    exact_mod_cast htotal_nat
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hk16_pos : (0 : ℝ) < (2 : ℝ) ^ (k / 16) := by positivity
  have hn8_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 8) := by positivity
  have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (k / 16) * (2 : ℝ) ^ (n / 8) := by
    positivity
  rw [div_le_iff₀ h2n_pos]
  have hrew : (1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8)) * (2 : ℝ) ^ (2 * n) *
      (2 * (2 : ℝ) ^ (k / 16) * (2 : ℝ) ^ (n / 8)) =
      (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (k / 16) * (2 : ℝ) ^ (n / 8) +
      2 * (n : ℝ) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n / 8) +
      2 * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (k / 16) := by
    field_simp
  have hpos_f : (0 : ℝ) < 2 * (2 : ℝ) ^ (k / 16) * (2 : ℝ) ^ (n / 8) := by positivity
  nlinarith [hcast, hrew]

/-! ### Explicit Clocked `InP` Realization of `cl22AndreevFn` for `stdBlockFamily` -/

/-- Unary integer division `⌊nU.length / kU.length⌋` on `Word` (returns `[]` when `kU = []`). -/
def divUnaryW (nU kU : Word) : Word :=
  if kU.isEmpty then []
  else fstWord ((List.range nU.length).foldl
    (fun st _ =>
      let q := fstWord st
      let rem := sndWord st
      if unaryLe kU rem then pairWord (true :: q) (dropUnary kU rem) else st)
    (pairWord [] nU))

/-- Exact specification of `divUnaryW`: for `1 ≤ k`, `divUnaryW (1^n) (1^k) = 1^(n / k)`. -/
theorem divUnaryW_eq {n k : Nat} (hk : 1 ≤ k) (nU : Word) (hn : nU.length = n) :
    divUnaryW nU (List.replicate k true) = List.replicate (n / k) true := by
  dsimp only [divUnaryW]
  have hk_ne : (List.replicate k true).isEmpty = false := by
    cases k with
    | zero => omega
    | succ _ => rfl
  simp only [hk_ne, Bool.false_eq_true, ↓reduceIte, hn]
  let step : Word → Nat → Word := fun st _ =>
    let q := fstWord st; let rem := sndWord st
    if unaryLe (List.replicate k true) rem then pairWord (true :: q) (dropUnary (List.replicate k true) rem)
    else st
  have hinv : ∀ t : Nat,
      (List.range t).foldl step (pairWord [] nU) =
        pairWord (List.replicate (min t (n / k)) true) (nU.drop (min t (n / k) * k)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord, unaryLe_eq, List.length_replicate, List.length_drop, hn]
      by_cases ht : t < n / k
      · have hm0 : min t (n / k) = t := Nat.min_eq_left (le_of_lt ht)
        have hm1 : min (t + 1) (n / k) = t + 1 := Nat.min_eq_left ht
        have hmul : (t + 1) * k ≤ n :=
          le_trans (Nat.mul_le_mul_right k ht) (Nat.div_mul_le_self n k)
        have htk : k ≤ n - t * k := by
          have : (t + 1) * k = t * k + k := by rw [Nat.add_mul, one_mul]
          omega
        simp only [hm0, hm1, decide_eq_true htk, ↓reduceIte, dropUnary_eq, List.length_replicate,
          List.drop_drop, List.replicate_succ]
        congr 2; rw [Nat.add_mul, one_mul]
      · have hm0 : min t (n / k) = n / k := Nat.min_eq_right (by omega)
        have hm1 : min (t + 1) (n / k) = n / k := Nat.min_eq_right (by omega)
        have hlt : n - n / k * k < k := by
          have hmod := Nat.div_add_mod n k
          have hmlt := Nat.mod_lt n (by omega : 0 < k)
          have hcomm : n / k * k = k * (n / k) := Nat.mul_comm _ _
          omega
        have hnot : ¬ (k ≤ n - n / k * k) := by omega
        simp only [hm0, hm1, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
  have hle : n / k ≤ n := Nat.div_le_self n k
  change fstWord ((List.range n).foldl step (pairWord [] nU)) = _
  rw [hinv n, fstWord_pairWord, Nat.min_eq_right hle]

/-- `CorePolyTimeFn` closure for `divUnaryW`. -/
theorem core_divUnaryW {fn fk : Word → Word} (hn : CorePolyTimeFn fn) (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun w => divUnaryW (fn w) (fk w)) := by
  let stepFn : Word → Word → Word → Word := fun w _ st =>
    let q := fstWord st; let rem := sndWord st
    if unaryLe (fk w) rem then pairWord (true :: q) (dropUnary (fk w) rem) else st
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hw := core_fst
    have hst := core_snd_of core_snd
    have hq := core_fst_of hst
    have hrem := core_snd_of hst
    have hle := core_unaryLe (core_comp hk hw) hrem
    have hnext := core_pair (core_consBit_of hq true) (core_dropUnary (core_comp hk hw) hrem)
    exact (core_iteBool hle hnext hst).of_eq fun _ => rfl
  have hbound : CorePolyTimeFn (fun w => List.replicate (2 * (fn w).length + (fn w).length + 1) true) :=
    (core_append (core_unaryConstMul 3 hn) (core_const [true])).of_eq fun w => by
      change List.replicate (3 * (fn w).length) true ++ List.replicate 1 true = _
      rw [← List.replicate_add]; congr 1; ring
  have hfold := core_boundedIndexFold_len hn (core_pair (core_const []) hn) hbound hstep
    (fun w t st => ∃ q rem, st = pairWord q rem ∧ q.length ≤ t ∧ t ≤ (fn w).length ∧
      rem.length ≤ (fn w).length)
    (fun _ => ⟨[], _, rfl, Nat.zero_le _, Nat.zero_le _, le_rfl⟩)
    (fun w t st ht ⟨q, rem, hst, hq, _, hrem⟩ => by
      dsimp only [stepFn]; rw [hst, fstWord_pairWord, sndWord_pairWord]
      by_cases hle : unaryLe (fk w) rem = true
      · rw [ite_eq_left hle]
        refine ⟨true :: q, dropUnary (fk w) rem, rfl, by simp; omega, ht, ?_⟩
        rw [dropUnary_eq, List.length_drop]; omega
      · rw [ite_eq_right hle]; exact ⟨q, rem, rfl, by omega, ht, hrem⟩)
    (fun w _ st ⟨q, rem, hst, hq, ht, hrem⟩ => by
      rw [hst, pairWord_length, List.length_replicate]; omega)
  exact (core_iteBool (core_isNil_of hk) (core_const []) (core_fst_of hfold)).of_eq fun _ => rfl

/-- Pure `Word` realization of `alphaMap (stdBlockFamily n k) y`: XORs each of `k` contiguous
`m`-bit chunks of `yW`. -/
def alphaWord (kU mU yW : Word) : Word :=
  revWord (fstWord ((List.range kU.length).foldl
    (fun st _ =>
      let outRev := fstWord st
      let cur := sndWord st
      let chunk := takeUnary mU cur
      let bit := dotBool chunk (List.replicate chunk.length true)
      pairWord (bit :: outRev) (dropUnary mU cur))
    (pairWord [] yW)))

/-- Exact correspondence between `alphaWord` and `alphaMap (stdBlockFamily n k)`. -/
theorem alphaWord_ofFn {n k : Nat} (y : Fin n → Bool) :
    alphaWord (List.replicate k true) (List.replicate (n / k) true) (List.ofFn y) =
      List.ofFn (alphaMap (stdBlockFamily n k) y) := by
  dsimp only [alphaWord]
  rw [List.length_replicate, revWord_eq]
  let m := n / k
  let step : Word → Nat → Word := fun st _ =>
    let outRev := fstWord st; let cur := sndWord st
    let chunk := takeUnary (List.replicate m true) cur
    let bit := dotBool chunk (List.replicate chunk.length true)
    pairWord (bit :: outRev) (dropUnary (List.replicate m true) cur)
  have hinv : ∀ (t : Nat) (ht : t ≤ k),
      (List.range t).foldl step (pairWord [] (List.ofFn y)) =
        pairWord (((List.ofFn (alphaMap (stdBlockFamily n k) y)).take t).reverse)
          ((List.ofFn y).drop (t * m)) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord, takeUnary_eq, dropUnary_eq, List.length_replicate,
        List.drop_drop]
      have htm : (t + 1) * m ≤ n := by
        calc (t + 1) * m ≤ k * m := Nat.mul_le_mul_right m ht
          _ ≤ n := Nat.mul_div_le n k
      have hchunk_eq : ((List.ofFn y).drop (t * m)).take m =
          List.ofFn (fun i : Fin m => y ((stdBlockFamily n k).coord i ⟨t, ht⟩)) := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, List.length_ofFn]
          have : (t + 1) * m = t * m + m := by rw [Nat.add_mul, one_mul]
          omega
        · intro i hi1 hi2
          simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, stdBlockFamily]
          rfl
      have hrep_eq : List.replicate (((List.ofFn y).drop (t * m)).take m).length true =
          List.ofFn (fun _ : Fin m => true) := by
        rw [hchunk_eq, List.length_ofFn]
        apply List.ext_getElem <;> simp
      have hdot : dotBool (((List.ofFn y).drop (t * m)).take m)
            (List.replicate (((List.ofFn y).drop (t * m)).take m).length true) =
          alphaMap (stdBlockFamily n k) y ⟨t, ht⟩ := by
        rw [hrep_eq, hchunk_eq, dotBool_ofFn]
        dsimp only [vecDotBool, alphaMap]
        congr 1; funext acc i; simp
      rw [hdot]
      have hlt : t < (List.ofFn (alphaMap (stdBlockFamily n k) y)).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton]
      simp only [List.singleton_append, List.getElem_ofFn]
      congr 2; rw [Nat.add_mul, one_mul]
  change ((fstWord ((List.range k).foldl step (pairWord [] (List.ofFn y)))).reverse) = _
  rw [hinv k le_rfl, fstWord_pairWord, List.take_of_length_le (by simp), List.reverse_reverse]

/-- `CorePolyTimeFn` closure for `alphaWord`. -/
theorem core_alphaWord {fk fm fy : Word → Word}
    (hk : CorePolyTimeFn fk) (hm : CorePolyTimeFn fm) (hy : CorePolyTimeFn fy) :
    CorePolyTimeFn (fun w => alphaWord (fk w) (fm w) (fy w)) := by
  let stepFn : Word → Word → Word → Word := fun w _ st =>
    let outRev := fstWord st; let cur := sndWord st
    let chunk := takeUnary (fm w) cur
    let bit := dotBool chunk (List.replicate chunk.length true)
    pairWord (bit :: outRev) (dropUnary (fm w) cur)
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hw := core_fst
    have hst := core_snd_of core_snd
    have hout := core_fst_of hst
    have hcur := core_snd_of hst
    have hchunk := core_takeUnary (core_comp hm hw) hcur
    have hbit := core_dotBool hchunk (core_unaryId hchunk)
    have hout' : CorePolyTimeFn (fun p =>
        dotBool (takeUnary (fm (fstWord p)) (sndWord (sndWord (sndWord p))))
          (List.replicate (takeUnary (fm (fstWord p)) (sndWord (sndWord (sndWord p)))).length true) ::
          fstWord (sndWord (sndWord p))) :=
      (core_iteBool hbit (core_consBit_of hout true) (core_consBit_of hout false)).of_eq fun p => by
        cases dotBool (takeUnary (fm (fstWord p)) (sndWord (sndWord (sndWord p))))
          (List.replicate (takeUnary (fm (fstWord p)) (sndWord (sndWord (sndWord p)))).length true) <;> rfl
    have hdrop := core_dropUnary (core_comp hm hw) hcur
    exact (core_pair hout' hdrop).of_eq fun _ => rfl
  have hbound : CorePolyTimeFn (fun w => List.replicate (2 * (fk w).length + (fy w).length + 1) true) :=
    (core_append (core_append (core_unaryConstMul 2 hk) (core_unaryId hy)) (core_const [true])).of_eq
      fun w => by
        change List.replicate (2 * (fk w).length) true ++
            List.replicate (fy w).length true ++ List.replicate 1 true = _
        rw [← List.replicate_add, ← List.replicate_add]
  have hfold := core_boundedIndexFold_len hk (core_pair (core_const []) hy) hbound hstep
    (fun w t st => ∃ o c, st = pairWord o c ∧ o.length = t ∧ t ≤ (fk w).length ∧ c.length ≤ (fy w).length)
    (fun _ => ⟨[], _, rfl, rfl, Nat.zero_le _, le_rfl⟩)
    (fun w _ st ht ⟨o, c, hst, ho, _, hc⟩ => by
      dsimp only [stepFn]; rw [hst, fstWord_pairWord, sndWord_pairWord]
      refine ⟨_, _, rfl, by simp [ho], ht, ?_⟩
      rw [dropUnary_eq, List.length_drop]; omega)
    (fun w _ st ⟨o, c, hst, ho, ht, hc⟩ => by
      rw [hst, pairWord_length, ho, List.length_replicate]; omega)
  exact (core_revWord (core_fst_of hfold)).of_eq fun _ => rfl

/-- Pure `Word` realization of `cl22AndreevFn n k hk (stdBlockFamily n k) x y`. -/
def cl22AndreevWord (kU xW yW : Word) : Bool :=
  cl22EncWord kU xW (alphaWord kU (divUnaryW xW kU) yW)

/-- Exact semantic agreement between `cl22AndreevWord` and `cl22AndreevFn` for `stdBlockFamily`. -/
theorem cl22AndreevWord_ofFn {n k : Nat} (hk : 4 ≤ k) (x y : Fin n → Bool) :
    cl22AndreevWord (List.replicate k true) (List.ofFn x) (List.ofFn y) =
      cl22AndreevFn n k hk (stdBlockFamily n k) x y := by
  dsimp only [cl22AndreevWord, cl22AndreevFn]
  rw [divUnaryW_eq (by omega) (List.ofFn x) (List.length_ofFn), alphaWord_ofFn, cl22EncWord_ofFn hk]

/-- **Clocked `InP` Realization of the Explicit Generalized Andreev Function (`CL '22` `Theorem 1` /
`Theorem 12`):** `cl22AndreevWord` compiles cleanly to `CorePolyTimeFn`, `BMPolyTimeFn`, and
`ImpagliazzoFiveWorldsCore.InP` with zero Turing-tape abstraction gap. -/
theorem cl22AndreevWord_inP :
    CorePolyTimeFn (fun u =>
      [cl22AndreevWord (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) ∧
    BMPolyTimeFn (fun u =>
      [cl22AndreevWord (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) ∧
    ImpagliazzoFiveWorldsCore.InP (fun u =>
      cl22AndreevWord (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) := by
  have hk := core_fst
  have hx := core_fst_of core_snd
  have hy := core_snd_of core_snd
  have hm := core_divUnaryW hx hk
  have hal := core_alphaWord hk hm hy
  have harg := core_pair hk (core_pair hx hal)
  have hcore : CorePolyTimeFn (fun u =>
      [cl22AndreevWord (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) :=
    (core_comp cl22EncWord_bmPolyTimeFn.1 harg).of_eq fun u => by
      simp only [cl22AndreevWord, fstWord_pairWord, sndWord_pairWord]
  have hbm := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, ImpagliazzoFiveWorldsCore.bmPolyTimeBool_implies_inP hbm⟩

end PNP.CL22NechiporukAvgCaseCore
