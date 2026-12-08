/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Shpilka09Depth3TwoGateReconstructCore
import PNP.SS11PolynomialTimePITAndSharpnessTheorem

/-!
# Black-Box Characteristic-Zero Depth-3 `ΣΠΣ(2)` Reconstruction via Brill's Equations (Sinha 2016)

This module formalizes the core structural, algebraic-geometric, and incidence-geometric theorems
of Gaurav Sinha, *"Reconstruction of Real Depth-3 Circuits with Top Fan-In 2"*, *CCC '16*,
LIPIcs **50**, pp. 31:1–31:53 (`doi:10.4230/LIPIcs.CCC.2016.31`).

Following strict deduplication, we **do not** re-prove Dvir–Saraf–Wigderson's quantitative
Sylvester–Gallai rank bound (`doi:10.1017/fms.2014.2`) or Saxena–Seshadhri's depth-3 rank bounds
(`doi:10.1137/090770679`); instead we import `PNP.Shpilka09Depth3TwoGateReconstructCore` and
`PNP.SS11PolynomialTimePITAndSharpnessTheorem` and parameterize the quantitative `δ-SG_k` bound
cleanly as `QuantSGkBound`.

1. **Exact Constants, Homogenization, Standard Linear Forms, & Uniqueness (`Section 1`):**
   - `sinhaCF ℓ = 3 * ℓ^2` (`c_F(3) = 27`, `k = 29`, `2k - 1 = 57`, `c_F(4) = 48`), exact rational
     `δ` threshold `0 < δ < (7 - √37)/6` (`δ = 1/8` passes, `δ = 1/5` fails).
   - Black-box homogenization (*Remark 1.1*): `homogPoly d f` is homogeneous of degree `d`,
     dehomogenizes to `f`, and satisfies `homogPoly d f (a, α) = α^d · f(a / α)`.
   - `IsStandardForm`, `affineFlat`, and `sinha16_lem1_10_standard_span_eq_flat` (*Lemma 1.10*):
     on standard forms (`x₀`-coefficient `1`), linear span coincides with affine flat.
   - `sinha16_thm1_8_uniqueness_of_rank_bound` (*Theorem 1.8*) via `sps2_uniqueness_of_rank_bounds`,
     plus rational non-uniqueness witnesses at ranks `2` and `3 < 49`.
2. **Brill's Equations and Candidate Linear Form Structure (`Section 2`):**
   - Polar Taylor coefficients `polarCoeff` and Young vertical product `youngProd` (*Appendix A*).
   - `sinha16_thmA_1_brill_necessity_all_deg` (*Theorem A.1*, necessity for **all** degrees `d`
     and dimensions `r`): `L ∣ f` implies `youngProd d f (L^d) = 0`, hence Brill's polynomial
     `B_f(x, y, z) = (f ⊙ P_{f, z})(x, y)` vanishes identically for every product of linear forms!
   - `sinha16_thmA_1_brill_deg2_iff`: exact discriminant iff characterization for binary quadratics
     (`b² - 4 a c` is a square), witnessed by `2 x² + 31 x y + 15 y²` (`Δ = 841 = 29²`) vs.
     `x² - 2 y²` (`Δ = 8`, non-square in `ℚ`).
   - `IsCandidateForm` (*Definition E.1*) and `sinha16_claimE_2_candidate_set_structure`
     (*Claim 2.3 / Claim E.2*): full proof of inclusion `L(T₀) ∪ L(T₁) ⊆ C`, spurious matching
     against every `k`-element independent subset of `L(T_i)`, and quartic bound
     `|C| ≤ M^4 + 2 M ≤ d^4 + 2 d`.
3. **Quantitative SG Applications, Easy/Medium Cases, Reconstructor, & Lifting (`Section 3`):**
   - `QuantSGkBound` (deducting DSW '14 `doi:10.1017/fms.2014.2`), `sinha16_corB_5_elementary_flats`
     (*Corollary B.5*), and complete proof of `sinha16_lemB_6_bichromatic_semi_ordinary`
     (*Lemma B.6*).
   - `sinha16_claim3_3_easy_case` (*Claim 3.3*) and `sinha16_claim3_4_medium_case` (*Claim 3.4*).
   - Appendix C Reconstructor (`sinha16_lemC_1_gluing_linear_form`,
     `sinha16_corC_2_gluing_prod_gate`, `IsReconstructor`, `sinha16_claimC_4_reconstructor_exact`),
     and Section 4 Project–Reconstruct–Lift (`sinha16_sec4_project_reconstruct_lift`).
-/

set_option autoImplicit false

namespace PNP.Sinha16BrillReconstruct

open scoped BigOperators
open Finset Submodule MvPolynomial
open PNP.SS11
open PNP.Shpilka09Depth3Reconstruct

/-! ## Section 1: Constants, Homogenization, Standard Forms (`Lemma 1.10`), & `Theorem 1.8` -/

section ConstantsHomogenizationAndUniqueness

/-- Sinha's characteristic-zero `ΣΠΣ(ℓ)` rank-bound constant `c_F(ℓ) = 3 ℓ²`
(*Sinha Definitions 1.2 & 3.1*). -/
def sinhaCF (ℓ : Nat) : Nat := 3 * ℓ ^ 2

/-- Sinha's independent-set size `k = c_F(3) + 2 = 29` (*Sinha Definition 3.1*). -/
def sinhaK : Nat := sinhaCF 3 + 2

/-- Sinha's quantitative Sylvester–Gallai flat-dimension index `2 k - 1 = 57`. -/
def sinhaTwoKSubOne : Nat := 2 * sinhaK - 1

/-- Exact rational characterization of Sinha's `δ ∈ (0, (7 - √37) / 6)` (*Definition 3.1*):
`0 < δ`, `6 δ < 7`, and `(7 - 6 δ)² > 37`. -/
def sinhaDeltaValid (δ : ℚ) : Prop :=
  0 < δ ∧ 6 * δ < 7 ∧ 37 < (7 - 6 * δ) ^ 2

/-- **Sinha (2016) Definition 1.2 / 3.1 Constants (`sinha16_constants_exact`):**
Certifies the exact constants `c_F(3) = 27`, `k = 29`, `2 k - 1 = 57`, `c_F(4) = 48`, and the
sharp rational `δ` threshold (`δ = 1/8` valid since `625/16 > 37`; `δ = 1/5` invalid since
`841/25 < 37`). -/
theorem sinha16_constants_exact :
    sinhaCF 3 = 27 ∧
    sinhaK = 29 ∧
    sinhaTwoKSubOne = 57 ∧
    sinhaCF 4 = 48 ∧
    sinhaDeltaValid (1 / 8 : ℚ) ∧
    ¬ sinhaDeltaValid (1 / 5 : ℚ) := by
  refine ⟨by norm_num [sinhaCF], by norm_num [sinhaK, sinhaCF],
    by norm_num [sinhaTwoKSubOne, sinhaK, sinhaCF], by norm_num [sinhaCF], ?_, ?_⟩
  · unfold sinhaDeltaValid; norm_num
  · unfold sinhaDeltaValid; norm_num

variable {𝔽 : Type*} [Field 𝔽]

/-- Degree-`d` homogenization of `f : MvPolynomial (Fin n) 𝔽` into `MvPolynomial (Fin (n + 1)) 𝔽`
with homogenizing variable `X (Fin.last n)` (*Sinha Remark 1.1*). -/
noncomputable def homogPoly {n : Nat} (d : Nat) (f : MvPolynomial (Fin n) 𝔽) :
    MvPolynomial (Fin (n + 1)) 𝔽 :=
  ∑ s ∈ f.support,
    MvPolynomial.C (f.coeff s) *
      (∏ j ∈ s.support, (X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) 𝔽) ^ s j) *
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) 𝔽) ^ (d - ∑ j ∈ s.support, s j)

/-- Dehomogenization homomorphism setting `X (Fin.last n) ↦ 1` and `X (Fin.castSucc j) ↦ X j`. -/
noncomputable def dehomogHom (n : Nat) :
    MvPolynomial (Fin (n + 1)) 𝔽 →ₐ[𝔽] MvPolynomial (Fin n) 𝔽 :=
  MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin n) 𝔽) (fun j => X j))

/-- **Sinha (2016) Remark 1.1 — Black-Box Homogenization (`sinha16_remark1_1_homogenization`):**
For any polynomial `f : MvPolynomial (Fin n) 𝔽` of `totalDegree ≤ d`:
1. `homogPoly d f` is homogeneous of degree `d`;
2. `dehomogHom n (homogPoly d f) = f`;
3. For every point `a : Fin n → 𝔽` and nonzero `α : 𝔽`,
   `eval (Fin.snoc a α) (homogPoly d f) = α ^ d * eval (fun j => a j * α⁻¹) f`. -/
theorem sinha16_remark1_1_homogenization {n d : Nat} (f : MvPolynomial (Fin n) 𝔽)
    (hdeg : f.totalDegree ≤ d) :
    (homogPoly d f).IsHomogeneous d ∧
    dehomogHom n (homogPoly d f) = f ∧
    (∀ (a : Fin n → 𝔽) (α : 𝔽), α ≠ 0 →
      MvPolynomial.eval (Fin.snoc a α) (homogPoly d f) =
        α ^ d * MvPolynomial.eval (fun j => a j * α⁻¹) f) := by
  have hs_le : ∀ s ∈ f.support, ∑ j ∈ s.support, s j ≤ d := by
    intro s hs
    have h1 : s.sum (fun _ e => e) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum (fun _ e => e)) hs
    exact le_trans h1 hdeg
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: homogeneity of degree `d`.
    unfold homogPoly
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun s hs => ?_)
    have hle := hs_le s hs
    have hC : (MvPolynomial.C (f.coeff s) : MvPolynomial (Fin (n + 1)) 𝔽).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have hprod : (∏ j ∈ s.support, (X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) 𝔽) ^ s j).IsHomogeneous
        (∑ j ∈ s.support, s j) := by
      have h1 : ∀ t : Finset (Fin n),
          (∏ j ∈ t, (X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) 𝔽) ^ s j).IsHomogeneous
            (∑ j ∈ t, s j) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using (MvPolynomial.isHomogeneous_one (Fin (n + 1)) 𝔽)
        | insert j t' hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj]
          have hpow : ((X (Fin.castSucc j) : MvPolynomial (Fin (n + 1)) 𝔽) ^ s j).IsHomogeneous (s j) := by
            simpa using (MvPolynomial.isHomogeneous_X 𝔽 (Fin.castSucc j)).pow (s j)
          exact hpow.mul ih
      exact h1 s.support
    have hlast : ((X (Fin.last n) : MvPolynomial (Fin (n + 1)) 𝔽) ^ (d - ∑ j ∈ s.support, s j)).IsHomogeneous
        (d - ∑ j ∈ s.support, s j) := by
      simpa using (MvPolynomial.isHomogeneous_X 𝔽 (Fin.last n)).pow (d - ∑ j ∈ s.support, s j)
    have htot := (hC.mul hprod).mul hlast
    have hsum_eq : 0 + ∑ j ∈ s.support, s j + (d - ∑ j ∈ s.support, s j) = d := by omega
    rwa [hsum_eq] at htot
  · -- Part 2: dehomogenization recovers `f`.
    unfold homogPoly dehomogHom
    conv_rhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, one_pow, mul_one]
  · -- Part 3: black-box evaluation identity.
    intro a α hα
    unfold homogPoly
    conv_rhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hle := hs_le s hs
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    simp only [map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hprod_split : ∏ j ∈ s.support, (a j * α⁻¹) ^ s j =
        (∏ j ∈ s.support, a j ^ s j) * (α⁻¹) ^ (∑ j ∈ s.support, s j) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_split]
    have hα_pow : α ^ d * (α⁻¹) ^ (∑ j ∈ s.support, s j) = α ^ (d - ∑ j ∈ s.support, s j) := by
      have hd_eq : d = (d - ∑ j ∈ s.support, s j) + ∑ j ∈ s.support, s j := by omega
      conv_lhs => rw [hd_eq, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, mul_one]
    calc f.coeff s * (∏ j ∈ s.support, a j ^ s j) * α ^ (d - ∑ j ∈ s.support, s j)
        = f.coeff s * (∏ j ∈ s.support, a j ^ s j) * (α ^ d * (α⁻¹) ^ (∑ j ∈ s.support, s j)) := by
          rw [hα_pow]
      _ = α ^ d * (f.coeff s * ((∏ j ∈ s.support, a j ^ s j) * (α⁻¹) ^ (∑ j ∈ s.support, s j))) := by
          ring

/-- A linear form `v : Fin (r + 1) → 𝔽` is **standard** (*Sinha Definition 1.9*) if its
distinguished `0`-th coordinate equals `1`. -/
def IsStandardForm {r : Nat} (v : Fin (r + 1) → 𝔽) : Prop :=
  v 0 = 1

/-- Every standard linear form is nonzero. -/
theorem IsStandardForm.ne_zero {r : Nat} {v : Fin (r + 1) → 𝔽} (hv : IsStandardForm v) :
    v ≠ 0 := by
  intro h0; exact one_ne_zero (hv.symm.trans (by rw [h0]; rfl))

/-- Two standard linear forms are projectively equivalent iff they are equal. -/
theorem IsStandardForm.projEq_iff_eq {r : Nat} {u w : Fin (r + 1) → 𝔽}
    (hu : IsStandardForm u) (hw : IsStandardForm w) :
    ProjEqVec u w ↔ u = w := by
  constructor
  · rintro ⟨c, _, rfl⟩
    have hc1 : c = 1 := by
      have h0 : c * u 0 = 1 := hw
      have hu0 : u 0 = 1 := hu
      rw [hu0, mul_one] at h0
      exact h0
    simp [hc1]
  · rintro rfl; exact ⟨1, one_ne_zero, (one_smul 𝔽 u).symm⟩

/-- The **affine flat** `affineFlat S` spanned by a subset `S` of a vector space: the set of all
finite affine combinations `∑_{s ∈ t} c s • s` with `t ⊆ S` and `∑_{s ∈ t} c s = 1`. -/
def affineFlat {V : Type*} [AddCommGroup V] [Module 𝔽 V] (S : Set V) : Set V :=
  { v : V | ∃ (t : Finset V) (c : V → 𝔽), (∀ s ∈ t, s ∈ S) ∧ (∑ s ∈ t, c s = 1) ∧
    (∑ s ∈ t, c s • s = v) }

/-- Every element of `S` lies in `affineFlat S`. -/
theorem subset_affineFlat {V : Type*} [AddCommGroup V] [Module 𝔽 V] {S : Set V} {s : V}
    (hs : s ∈ S) : s ∈ affineFlat (𝔽 := 𝔽) S := by
  classical
  exact ⟨{s}, fun _ => 1, fun _ hx => Finset.mem_singleton.mp hx ▸ hs, by simp, by simp⟩

/-- `affineFlat` is monotone in `S`. -/
theorem affineFlat_mono {V : Type*} [AddCommGroup V] [Module 𝔽 V] {S₁ S₂ : Set V}
    (h : S₁ ⊆ S₂) : affineFlat (𝔽 := 𝔽) S₁ ⊆ affineFlat (𝔽 := 𝔽) S₂ := by
  rintro v ⟨t, c, ht, hsum, hcomb⟩
  exact ⟨t, c, fun s hs => h (ht s hs), hsum, hcomb⟩

/-- **Sinha (2016) Lemma 1.10 (`sinha16_lem1_10_standard_span_eq_flat`):**
For any set `S` of standard linear forms (`∀ s ∈ S, s 0 = 1`) and any standard linear form `v`
(`v 0 = 1`), membership in the linear span `Submodule.span 𝔽 S` is **identical** to membership
in the affine flat `affineFlat S`. -/
theorem sinha16_lem1_10_standard_span_eq_flat {r : Nat} {S : Set (Fin (r + 1) → 𝔽)}
    (hS : ∀ s ∈ S, IsStandardForm s) {v : Fin (r + 1) → 𝔽} (hv : IsStandardForm v) :
    v ∈ Submodule.span 𝔽 S ↔ v ∈ affineFlat (𝔽 := 𝔽) S := by
  classical
  constructor
  · intro hv_sp
    rw [Submodule.mem_span_set] at hv_sp
    rcases hv_sp with ⟨f, hf_sub, hf_sum⟩
    refine ⟨f.support, fun s => f s, fun s hs => hf_sub hs, ?_, ?_⟩
    · have h0 := congrFun hf_sum 0
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      have h1 : ∑ x ∈ f.support, f x * x 0 = ∑ x ∈ f.support, f x :=
        Finset.sum_congr rfl (fun x hx => by rw [hS x (hf_sub hx), mul_one])
      rw [h1, hv] at h0
      exact h0
    · simpa [Finsupp.sum] using hf_sum
  · rintro ⟨t, c, ht, _, rfl⟩
    exact Submodule.sum_mem _ (fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span (ht s hs)))

/-- **Sinha (2016) Theorem 1.8 — Uniqueness of High-Rank `ΣΠΣ(2)` Circuits
(`sinha16_thm1_8_uniqueness_of_rank_bound`):**
Given the characteristic-zero `ΣΠΣ(3)` and `ΣΠΣ(4)` rank bounds `c_F(3) = 27` and `c_F(4) = 48`
(*Sinha Theorem 1.7*, instantiated via `sps2_uniqueness_of_rank_bounds` from
`PNP.Shpilka09Depth3TwoGateReconstructCore`), any `ΣΠΣ(2, d)` circuit whose simplification has
rank `> 48` (`sinhaCF 4 = 48`) is the **unique** `ΣΠΣ(2, d)` circuit computing its polynomial
(up to swapping its two multiplication gates). -/
theorem sinha16_thm1_8_uniqueness_of_rank_bound {n d : Nat}
    (hR3 : ∀ Z : SPSCircuit 𝔽 n 3 d, IsZero Z → IsSimple Z → IsMinimal Z →
      circuitRank Z ≤ sinhaCF 3)
    (hR4 : ∀ Z : SPSCircuit 𝔽 n 4 d, IsZero Z → IsSimple Z → IsMinimal Z →
      circuitRank Z ≤ sinhaCF 4)
    (C₁ C₂ : SPSCircuit 𝔽 n 2 d) (heq : evalPoly C₁ = evalPoly C₂)
    (G : List (Fin n → 𝔽)) (hG : ∀ u ∈ G, u ≠ 0)
    (S₁ : SPSCircuit 𝔽 n 2 d) (hsimp : IsSimple S₁)
    (hc0 : (S₁ 0).coeff ≠ 0) (hc1 : (S₁ 1).coeff ≠ 0)
    (hfac : ∀ i : Fin 2, evalGate (C₁ i) = (G.map linForm).prod * evalGate (S₁ i))
    (hrank : sinhaCF 4 < circuitRank S₁) :
    (evalGate (C₁ 0) = evalGate (C₂ 0) ∧ evalGate (C₁ 1) = evalGate (C₂ 1)) ∨
    (evalGate (C₁ 0) = evalGate (C₂ 1) ∧ evalGate (C₁ 1) = evalGate (C₂ 0)) :=
  sps2_uniqueness_of_rank_bounds
    (fun Z hz hs hm => le_trans (hR3 Z hz hs hm) (by norm_num [sinhaCF]))
    hR4 C₁ C₂ heq G hG S₁ hsimp hc0 hc1 hfac hrank

/-- **Rational Rank-3 Non-Uniqueness Witness (`sinha16_rank3_nonuniqueness_rat`):**
Over `ℚ`, `(x₀ + x₁)(x₀ - x₁) + (x₁ + x₂)(x₁ + 2 x₂) = (x₀ + x₂)(x₀ - x₂) + 3 x₂ (x₁ + x₂)`
exhibits two genuinely distinct simple rank-3 `ΣΠΣ(2, 2)` circuits (`3 < 49`) computing the same
polynomial, witnessing that uniqueness fails below the constant rank threshold of *Theorem 1.8*. -/
theorem sinha16_rank3_nonuniqueness_rat :
    let a₀ : MvPolynomial (Fin 3) ℚ := (X 0 + X 1) * (X 0 - X 1)
    let a₁ : MvPolynomial (Fin 3) ℚ := (X 1 + X 2) * (X 1 + 2 * X 2)
    let b₀ : MvPolynomial (Fin 3) ℚ := (X 0 + X 2) * (X 0 - X 2)
    let b₁ : MvPolynomial (Fin 3) ℚ := 3 * X 2 * (X 1 + X 2)
    (a₀ + a₁ = b₀ + b₁) ∧ a₀ ≠ b₀ ∧ a₀ ≠ b₁ := by
  intro a₀ a₁ b₀ b₁
  refine ⟨by dsimp only [a₀, a₁, b₀, b₁]; ring, ?_, ?_⟩
  · intro h
    have h1 := congrArg (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℚ)) h
    norm_num [a₀, b₀] at h1
  · intro h
    have h1 := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℚ)) h
    norm_num [a₀, b₁] at h1

end ConstantsHomogenizationAndUniqueness

/-! ## Section 2: Brill's Equations (`Appendix A`, `Theorem A.1`) & Candidate Set `C` (`Claim E.2`) -/

section BrillEquationsAndCandidates

variable {𝔽 : Type*} [Field 𝔽]

/-- Univariate polarization polynomial `f(T • x + y) ∈ (MvPolynomial (Fin r ⊕ Fin r) 𝔽)[T]`
encoding all Taylor polar coefficients `C(d, k) · f_x^k(x, y)` simultaneously
(*Sinha Appendix A*). -/
noncomputable def polarPoly {r : Nat} (f : MvPolynomial (Fin r) 𝔽) :
    Polynomial (MvPolynomial (Fin r ⊕ Fin r) 𝔽) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i : Fin r =>
      Polynomial.C (X (Sum.inl i)) * Polynomial.X + Polynomial.C (X (Sum.inr i))) f

/-- The `k`-th unnormalized polar coefficient `C(d, k) · f_x^k(x, y)` of `f`. -/
noncomputable def polarCoeff {r : Nat} (f : MvPolynomial (Fin r) 𝔽) (k : Nat) :
    MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
  (polarPoly f).coeff k

/-- Swapping the `x` and `y` variable blocks in `MvPolynomial (Fin r ⊕ Fin r) 𝔽`. -/
noncomputable def swapXY (r : Nat) :
    MvPolynomial (Fin r ⊕ Fin r) 𝔽 →ₐ[𝔽] MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
  MvPolynomial.rename (Equiv.sumComm (Fin r) (Fin r))

/-- Unnormalized Young vertical product `(d + 1) · (f ⊙ g)(x, y)` (*Sinha Appendix A*):
`∑_{k=0}^d (-1)^k * (polarCoeff f k)(y, x) * (C(d, k)⁻¹ * polarCoeff g k)(x, y)`.
When `CharZero 𝔽`, dividing by `d + 1` recovers `(f ⊙ g)(x, y)` verbatim. -/
noncomputable def youngProdScaled {r : Nat} (d : Nat)
    (f g : MvPolynomial (Fin r) 𝔽) : MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.C ((-1 : 𝔽) ^ k * ((Nat.choose d k : 𝔽)⁻¹)) *
      swapXY r (polarCoeff f k) * polarCoeff g k

/-- Bilinear substitution `f(u • x + v • y)` for scalars/polynomials `u, v ∈ MvPolynomial (Fin r ⊕ Fin r) 𝔽`. -/
noncomputable def evalLinearCombXY {r : Nat} (u v : MvPolynomial (Fin r ⊕ Fin r) 𝔽)
    (f : MvPolynomial (Fin r) 𝔽) : MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin r => u * X (Sum.inl i) + v * X (Sum.inr i)) f

/-- Linear form `L(x)` embedded in the first (`Sum.inl`) variable block of
`MvPolynomial (Fin r ⊕ Fin r) 𝔽`. -/
noncomputable def linFormX {r : Nat} (L : Fin r → 𝔽) : MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
  ∑ i : Fin r, MvPolynomial.C (L i) * X (Sum.inl i)

/-- Linear form `L(y)` embedded in the second (`Sum.inr`) variable block of
`MvPolynomial (Fin r ⊕ Fin r) 𝔽`. -/
noncomputable def linFormY {r : Nat} (L : Fin r → 𝔽) : MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
  ∑ i : Fin r, MvPolynomial.C (L i) * X (Sum.inr i)

/-- Helper: `swapXY` maps `linFormX L` to `linFormY L`. -/
private theorem swapXY_linFormX {r : Nat} (L : Fin r → 𝔽) :
    swapXY r (linFormX L) = linFormY L := by
  unfold swapXY linFormX linFormY
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [MvPolynomial.rename_X]

/-- Helper: `swapXY` maps `linFormY L` to `linFormX L`. -/
private theorem swapXY_linFormY {r : Nat} (L : Fin r → 𝔽) :
    swapXY r (linFormY L) = linFormX L := by
  unfold swapXY linFormX linFormY
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [MvPolynomial.rename_X]

/-- Helper: `List.sum` over `s.toList.map g` equals `∑ j ∈ s, g j`. -/
private theorem list_toList_map_sum {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (g : α → M) :
    (s.toList.map g).sum = ∑ j ∈ s, g j := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Helper: `List.prod` over `s.toList.map g` equals `∏ j ∈ s, g j`. -/
private theorem list_toList_map_prod {α M : Type*} [CommMonoid M]
    (s : Finset α) (g : α → M) :
    (s.toList.map g).prod = ∏ j ∈ s, g j := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Helper: product over a `flatMap` of replicated lists equals the `Finset` product of powers. -/
private theorem list_flatMap_replicate_prod {α R : Type*} [CommMonoid R]
    (l : List α) (e : α → Nat) (g : α → R) :
    ((l.flatMap (fun j => List.replicate (e j) j)).map g).prod =
      (l.map (fun j => g j ^ e j)).prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

/-- **Polar Taylor Expansion Identity (`sum_polarCoeff_homogeneous`):**
For any homogeneous polynomial `f : MvPolynomial (Fin r) 𝔽` of degree `d` and any two elements
`u, v ∈ MvPolynomial (Fin r ⊕ Fin r) 𝔽`,
`∑_{k=0}^d (polarCoeff f k) * u^k * v^(d - k) = f(u • x + v • y)`! -/
theorem sum_polarCoeff_homogeneous {r d : Nat} (f : MvPolynomial (Fin r) 𝔽)
    (hf : f.IsHomogeneous d) (u v : MvPolynomial (Fin r ⊕ Fin r) 𝔽) :
    ∑ k ∈ Finset.range (d + 1), polarCoeff f k * u ^ k * v ^ (d - k) =
      evalLinearCombXY u v f := by
  -- Prove the identity monomial-by-monomial via `MvPolynomial.as_sum f`.
  have hmon : ∀ s ∈ f.support,
      ∑ k ∈ Finset.range (d + 1),
        (polarPoly (MvPolynomial.monomial s (f.coeff s))).coeff k * u ^ k * v ^ (d - k) =
      evalLinearCombXY u v (MvPolynomial.monomial s (f.coeff s)) := by
    intro s hs
    have hdeg_s : ∑ j ∈ s.support, s j = d := by
      have h1 := hf (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    -- Prove by induction on a finite list of variables `L` of length `d` that
    -- `∑_{k=0}^{L.length} (∏_{i ∈ L} (X_i T + Y_i)).coeff k * u^k * v^(L.length - k) = ∏_{i ∈ L} (u X_i + v Y_i)`.
    have hlist : ∀ (L : List (Fin r)),
        ∑ k ∈ Finset.range (L.length + 1),
          ((L.map (fun i =>
            Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
            Polynomial.C (X (Sum.inr i)))).prod).coeff k * u ^ k * v ^ (L.length - k) =
        (L.map (fun i => u * X (Sum.inl i) + v * X (Sum.inr i))).prod := by
      intro L
      induction L with
      | nil => simp
      | cons i rest ih =>
        let P := (rest.map (fun j =>
          Polynomial.C (X (Sum.inl j) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
          Polynomial.C (X (Sum.inr j)))).prod
        have hP_deg : P.natDegree ≤ rest.length := by
          clear ih
          induction rest with
          | nil => simp [P]
          | cons j js ih' =>
            simp only [P, List.map_cons, List.prod_cons, List.length_cons] at ih' ⊢
            refine le_trans (Polynomial.natDegree_mul_le) ?_
            have hlin : (Polynomial.C (X (Sum.inl j) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) *
                Polynomial.X + Polynomial.C (X (Sum.inr j))).natDegree ≤ 1 := by
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
              · refine le_trans (Polynomial.natDegree_mul_le) ?_
                simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
              · simp [Polynomial.natDegree_C]
            omega
        have hP_zero : ∀ k, rest.length < k → P.coeff k = 0 := fun k hk =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg hk)
        simp only [List.length_cons, List.map_cons, List.prod_cons]
        have hcoeff_step : ∀ k : Nat,
            ((Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
              Polynomial.C (X (Sum.inr i))) * P).coeff k =
            (if k = 0 then 0 else X (Sum.inl i) * P.coeff (k - 1)) +
              X (Sum.inr i) * P.coeff k := by
          intro k
          rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul]
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Polynomial.coeff_X_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hP_eq : (List.map (fun j =>
            Polynomial.C (X (Sum.inl j) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
            Polynomial.C (X (Sum.inr j))) rest).prod = P := rfl
        rw [hP_eq]
        simp_rw [hcoeff_step, add_mul]
        rw [Finset.sum_add_distrib]
        -- First sum: `k = 1 .. rest.length + 1` reindexed to `k' = 0 .. rest.length`.
        have hsum1 : ∑ k ∈ Finset.range (rest.length + 1 + 1),
            (if k = 0 then 0 else X (Sum.inl i) * P.coeff (k - 1)) * u ^ k *
              v ^ (rest.length + 1 - k) =
            (u * X (Sum.inl i)) * ∑ k' ∈ Finset.range (rest.length + 1),
              P.coeff k' * u ^ k' * v ^ (rest.length - k') := by
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
            Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k' _ => ?_)
          have hsub : rest.length + 1 - (k' + 1) = rest.length - k' := by omega
          rw [hsub, pow_succ]; ring
        -- Second sum: `k = rest.length + 1` term vanishes by `hP_zero`.
        have hsum2 : ∑ k ∈ Finset.range (rest.length + 1 + 1),
            X (Sum.inr i) * P.coeff k * u ^ k * v ^ (rest.length + 1 - k) =
            (v * X (Sum.inr i)) * ∑ k ∈ Finset.range (rest.length + 1),
              P.coeff k * u ^ k * v ^ (rest.length - k) := by
          rw [Finset.sum_range_succ, hP_zero (rest.length + 1) (by omega), mul_zero, zero_mul,
            zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk_le : k ≤ rest.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : rest.length + 1 - k = (rest.length - k) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hsum1, hsum2, ih]
    -- Build the list `L_s` repeating each `j ∈ s.support` exactly `s j` times.
    let L_s : List (Fin r) := s.support.toList.flatMap (fun j => List.replicate (s j) j)
    have hL_len : L_s.length = d := by
      have hlen : L_s.length = (s.support.toList.map (fun j => s j)).sum := by
        simp [L_s, List.length_flatMap]
      rw [hlen, list_toList_map_sum]
      exact hdeg_s
    have hL_prod_poly :
        (L_s.map (fun i =>
          Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
          Polynomial.C (X (Sum.inr i)))).prod =
        ∏ j ∈ s.support,
          (Polynomial.C (X (Sum.inl j) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
            Polynomial.C (X (Sum.inr j))) ^ s j := by
      dsimp only [L_s]
      rw [list_flatMap_replicate_prod, list_toList_map_prod]
    have hL_prod_mv :
        (L_s.map (fun i => u * X (Sum.inl i) + v * X (Sum.inr i))).prod =
        ∏ j ∈ s.support, (u * X (Sum.inl j) + v * X (Sum.inr j)) ^ s j := by
      dsimp only [L_s]
      rw [list_flatMap_replicate_prod, list_toList_map_prod]
    have hpol_mon : polarPoly (MvPolynomial.monomial s (f.coeff s)) =
        Polynomial.C (MvPolynomial.C (f.coeff s)) *
          (L_s.map (fun i =>
            Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
            Polynomial.C (X (Sum.inr i)))).prod := by
      unfold polarPoly
      rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_pow,
        MvPolynomial.eval₂Hom_X']
      rw [hL_prod_poly]
    have hev_mon : evalLinearCombXY u v (MvPolynomial.monomial s (f.coeff s)) =
        MvPolynomial.C (f.coeff s) * (L_s.map (fun i => u * X (Sum.inl i) + v * X (Sum.inr i))).prod := by
      unfold evalLinearCombXY
      rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
      simp only [MvPolynomial.eval₂Hom_C, map_pow, MvPolynomial.eval₂Hom_X']
      rw [hL_prod_mv]
    rw [hpol_mon, hev_mon, ← hL_len]
    calc ∑ k ∈ Finset.range (L_s.length + 1),
          (Polynomial.C (MvPolynomial.C (f.coeff s)) *
            (L_s.map (fun i =>
              Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
              Polynomial.C (X (Sum.inr i)))).prod).coeff k * u ^ k * v ^ (L_s.length - k)
        = MvPolynomial.C (f.coeff s) * ∑ k ∈ Finset.range (L_s.length + 1),
            ((L_s.map (fun i =>
              Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) * Polynomial.X +
              Polynomial.C (X (Sum.inr i)))).prod).coeff k * u ^ k * v ^ (L_s.length - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Polynomial.coeff_C_mul]; ring
      _ = MvPolynomial.C (f.coeff s) *
            (L_s.map (fun i => u * X (Sum.inl i) + v * X (Sum.inr i))).prod := by rw [hlist L_s]
  -- Sum over all monomials `s ∈ f.support`.
  conv_lhs => rw [MvPolynomial.as_sum f]
  conv_rhs => rw [MvPolynomial.as_sum f]
  unfold polarCoeff polarPoly evalLinearCombXY
  simp only [map_sum, Polynomial.finsetSum_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun s hs => hmon s hs)

/-- **Polar Coefficient of a `d`-th Power of a Linear Form:**
`polarCoeff (linForm L ^ d) k = C(d, k) · L(x)^k · L(y)^(d - k)` for all `k ≤ d`. -/
theorem polarCoeff_linForm_pow {r d : Nat} (L : Fin r → 𝔽) (k : Nat) (hk : k ≤ d) :
    polarCoeff (linForm L ^ d) k =
      MvPolynomial.C (Nat.choose d k : 𝔽) *
        (linFormX L) ^ k * (linFormY L) ^ (d - k) := by
  have hpol_lin : polarPoly (linForm L) =
      Polynomial.C (linFormX L) * Polynomial.X + Polynomial.C (linFormY L) := by
    unfold polarPoly linForm linFormX linFormY
    rw [map_sum]
    simp only [map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
      mul_add, Finset.sum_add_distrib, ← mul_assoc]
    simp only [← Polynomial.C_mul, ← Finset.sum_mul, ← map_sum]
  unfold polarCoeff
  rw [show polarPoly (linForm L ^ d) = (polarPoly (linForm L)) ^ d from map_pow _ _ _]
  rw [hpol_lin, add_pow, Polynomial.finsetSum_coeff]
  have hsummand : ∀ m : Nat,
      (Polynomial.C (linFormX L) * Polynomial.X) ^ m * Polynomial.C (linFormY L) ^ (d - m) *
          (d.choose m : Polynomial (MvPolynomial (Fin r ⊕ Fin r) 𝔽)) =
        Polynomial.C (MvPolynomial.C (d.choose m : 𝔽) * linFormX L ^ m * linFormY L ^ (d - m)) *
          Polynomial.X ^ m := by
    intro m
    have hcast : (d.choose m : Polynomial (MvPolynomial (Fin r ⊕ Fin r) 𝔽)) =
        Polynomial.C (MvPolynomial.C (d.choose m : 𝔽)) := by
      rw [map_natCast, map_natCast]
    rw [hcast, mul_pow, ← map_pow, ← map_pow, map_mul, map_mul]
    ring
  simp_rw [hsummand, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hmk
    simp [hmk.symm]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- **Key Young Vertical Product Identity (`youngProdScaled_linForm_pow`):**
Over any characteristic-zero field `𝔽`, for any homogeneous polynomial `f` of degree `d` and any
linear form `L : Fin r → 𝔽`,
`youngProdScaled d f (linForm L ^ d) = evalLinearCombXY (linFormY L) (-linFormX L) f`.
In particular, if **`linForm L ∣ f`**, then **`youngProdScaled d f (linForm L ^ d) = 0`** identically! -/
theorem youngProdScaled_linForm_pow [CharZero 𝔽] {r d : Nat}
    (f : MvPolynomial (Fin r) 𝔽) (hf : f.IsHomogeneous d) (L : Fin r → 𝔽) :
    youngProdScaled d f (linForm L ^ d) =
      evalLinearCombXY (linFormY L) (-linFormX L) f := by
  unfold youngProdScaled
  have hterm : ∀ k ∈ Finset.range (d + 1),
      MvPolynomial.C ((-1 : 𝔽) ^ k * ((Nat.choose d k : 𝔽)⁻¹)) *
        swapXY r (polarCoeff f k) * polarCoeff (linForm L ^ d) k =
      swapXY r (polarCoeff f k * (-linFormY L) ^ k * (linFormX L) ^ (d - k)) := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch_ne : (Nat.choose d k : 𝔽) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hkd))
    rw [polarCoeff_linForm_pow L k hkd]
    have hrhs : swapXY r (polarCoeff f k * (-linFormY L) ^ k * linFormX L ^ (d - k)) =
        swapXY r (polarCoeff f k) * (-linFormX L) ^ k * linFormY L ^ (d - k) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_neg, swapXY_linFormX, swapXY_linFormY]
    rw [hrhs]
    have hC_inv : (MvPolynomial.C ((-1 : 𝔽) ^ k * (Nat.choose d k : 𝔽)⁻¹) :
        MvPolynomial (Fin r ⊕ Fin r) 𝔽) *
        MvPolynomial.C (Nat.choose d k : 𝔽) = MvPolynomial.C ((-1 : 𝔽) ^ k) := by
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hch_ne, mul_one]
    have hneg_pow : (-linFormX L : MvPolynomial (Fin r ⊕ Fin r) 𝔽) ^ k =
        MvPolynomial.C ((-1 : 𝔽) ^ k) * (linFormX L) ^ k := by
      have h1 : (-1 : MvPolynomial (Fin r ⊕ Fin r) 𝔽) = MvPolynomial.C (-1 : 𝔽) := by simp
      rw [neg_eq_neg_one_mul, mul_pow, h1, ← map_pow]
    rw [hneg_pow]
    calc MvPolynomial.C ((-1 : 𝔽) ^ k * (Nat.choose d k : 𝔽)⁻¹) * swapXY r (polarCoeff f k) *
          (MvPolynomial.C (Nat.choose d k : 𝔽) * linFormX L ^ k * linFormY L ^ (d - k))
        = (MvPolynomial.C ((-1 : 𝔽) ^ k * (Nat.choose d k : 𝔽)⁻¹) * MvPolynomial.C (Nat.choose d k : 𝔽)) *
            swapXY r (polarCoeff f k) * linFormX L ^ k * linFormY L ^ (d - k) := by ring
      _ = MvPolynomial.C ((-1 : 𝔽) ^ k) * swapXY r (polarCoeff f k) * linFormX L ^ k *
            linFormY L ^ (d - k) := by rw [hC_inv]
      _ = swapXY r (polarCoeff f k) * (MvPolynomial.C ((-1 : 𝔽) ^ k) * linFormX L ^ k) *
            linFormY L ^ (d - k) := by ring
  rw [Finset.sum_congr rfl hterm, ← map_sum, sum_polarCoeff_homogeneous f hf]
  -- Now apply `swapXY r` to `evalLinearCombXY (-L(y)) (L(x)) f`!
  have hsw_eval : ∀ p : MvPolynomial (Fin r) 𝔽,
      swapXY r (evalLinearCombXY (-linFormY L) (linFormX L) p) =
      evalLinearCombXY (linFormY L) (-linFormX L) p := by
    intro p
    let f₁ : MvPolynomial (Fin r) 𝔽 →+* MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
      (swapXY r).toRingHom.comp
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin r => (-linFormY L) * X (Sum.inl i) + linFormX L * X (Sum.inr i)))
    let f₂ : MvPolynomial (Fin r) 𝔽 →+* MvPolynomial (Fin r ⊕ Fin r) 𝔽 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin r => linFormY L * X (Sum.inl i) + (-linFormX L) * X (Sum.inr i))
    have heq_hom : f₁ = f₂ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [f₁, f₂, swapXY]
      · intro i
        simp only [f₁, f₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.eval₂Hom_X', map_add, map_mul, map_neg, swapXY_linFormX, swapXY_linFormY]
        have hxi : swapXY r (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) = X (Sum.inr i) := by
          simp [swapXY, MvPolynomial.rename_X]
        have hyi : swapXY r (X (Sum.inr i) : MvPolynomial (Fin r ⊕ Fin r) 𝔽) = X (Sum.inl i) := by
          simp [swapXY, MvPolynomial.rename_X]
        rw [hxi, hyi]; ring
    exact RingHom.congr_fun heq_hom p
  exact hsw_eval f

/-- **Sinha (2016) Appendix A — Brill's Equation Necessity for ALL Degrees `d` and Dimensions `r`
(`sinha16_thmA_1_brill_necessity_all_deg`):**
Over any characteristic-zero field `𝔽`:
1. If `f` is homogeneous of degree `d` and `linForm L ∣ f`, then `youngProdScaled d f (linForm L ^ d) = 0`.
2. Consequently, for **any** product of `d` linear forms `f = C c * ∏ j : Fin d, linForm (L j)`,
   the Brill power-sum polynomial `P_{f, z}(x) = ∑ j, C(∏_{i ≠ j} (∑_a L i a * z a)^d) * (linForm (L j))^d`
   satisfies **`youngProdScaled d f P_{f, z} = 0` identically** for every parameter vector `z : Fin r → 𝔽`! -/
theorem sinha16_thmA_1_brill_necessity_all_deg [CharZero 𝔽] {r d : Nat} :
    (∀ (f : MvPolynomial (Fin r) 𝔽), f.IsHomogeneous d → ∀ L : Fin r → 𝔽,
      linForm L ∣ f → youngProdScaled d f (linForm L ^ d) = 0) ∧
    (∀ (c : 𝔽) (L : Fin d → (Fin r → 𝔽)) (z : Fin r → 𝔽),
      youngProdScaled d (MvPolynomial.C c * ∏ j : Fin d, linForm (L j))
        (∑ j : Fin d,
          MvPolynomial.C (∏ i ∈ Finset.univ.erase j, (∑ a : Fin r, L i a * z a) ^ d) *
            linForm (L j) ^ d) = 0) := by
  have h1 : ∀ (f : MvPolynomial (Fin r) 𝔽), f.IsHomogeneous d → ∀ L : Fin r → 𝔽,
      linForm L ∣ f → youngProdScaled d f (linForm L ^ d) = 0 := by
    intro f hf L ⟨q, hq⟩
    rw [youngProdScaled_linForm_pow f hf L, hq, evalLinearCombXY, map_mul]
    have hL0 : MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin r => linFormY L * X (Sum.inl i) + (-linFormX L) * X (Sum.inr i))
        (linForm L) = 0 := by
      unfold linForm
      rw [map_sum]
      simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', mul_add,
        Finset.sum_add_distrib]
      have hA : ∑ i : Fin r, MvPolynomial.C (L i) * (linFormY L * X (Sum.inl i)) =
          linFormY L * linFormX L := by
        unfold linFormX
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hB : ∑ i : Fin r, MvPolynomial.C (L i) * ((-linFormX L) * X (Sum.inr i)) =
          -(linFormY L * linFormX L) := by
        rw [mul_comm (linFormY L), ← neg_mul]
        unfold linFormY
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hA, hB, add_neg_cancel]
    rw [hL0, zero_mul]
  refine ⟨h1, ?_⟩
  intro c L z
  set f : MvPolynomial (Fin r) 𝔽 := MvPolynomial.C c * ∏ j : Fin d, linForm (L j)
  have hlin_hom : ∀ (v : Fin r → 𝔽), (linForm v).IsHomogeneous 1 := by
    intro v
    unfold linForm
    exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X 𝔽 i))
  have hf_hom : f.IsHomogeneous d := by
    have hC : (MvPolynomial.C c : MvPolynomial (Fin r) 𝔽).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have hprod : (∏ j : Fin d, linForm (L j)).IsHomogeneous d := by
      have hgen : ∀ t : Finset (Fin d), (∏ j ∈ t, linForm (L j)).IsHomogeneous t.card := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using (MvPolynomial.isHomogeneous_one (Fin r) 𝔽)
        | insert j t' hj ih =>
          rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_comm]
          exact (hlin_hom (L j)).mul ih
      simpa using hgen Finset.univ
    simpa [f] using hC.mul hprod
  -- Linearity of `youngProdScaled d f` in its second argument.
  have hlin_sum : ∀ (t : Finset (Fin d)) (w : Fin d → 𝔽) (g : Fin d → MvPolynomial (Fin r) 𝔽),
      youngProdScaled d f (∑ j ∈ t, MvPolynomial.C (w j) * g j) =
      ∑ j ∈ t, MvPolynomial.C (w j) * youngProdScaled d f (g j) := by
    intro t w g
    unfold youngProdScaled polarCoeff polarPoly
    simp only [map_sum, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hlin_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hdvd : linForm (L j) ∣ f := by
    refine ⟨MvPolynomial.C c * ∏ i ∈ Finset.univ.erase j, linForm (L i), ?_⟩
    dsimp only [f]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => linForm (L i)) (Finset.mem_univ j)]
    ring
  rw [h1 f hf_hom (L j) hdvd, mul_zero]

/-- **Exact Degree-2 Brill / Discriminant Characterization (`sinha16_thmA_1_brill_deg2_iff`):**
Over any field `𝔽` with `2 ≠ 0`, a binary quadratic `f(x, y) = a x² + b x y + c y²` splits as a
product of two homogeneous linear forms `(p₀ x + p₁ y)(q₀ x + q₁ y)` over `𝔽` if and only if
its discriminant `b² - 4 a c` is a square in `𝔽` (`∃ t : 𝔽, t ^ 2 = b ^ 2 - 4 * a * c`).
Also certifies the concrete rational witnesses `2 x² + 31 x y + 15 y²` (`Δ = 841 = 29²`, splits)
and `x² - 2 y²` (`Δ = 8`, does NOT split over `ℚ`). -/
theorem sinha16_thmA_1_brill_deg2_iff :
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 → ∀ (a b c : K),
      (∃ p₀ p₁ q₀ q₁ : K,
        MvPolynomial.C a * X (0 : Fin 2) ^ 2 + MvPolynomial.C b * X 0 * X 1 +
          MvPolynomial.C c * X 1 ^ 2 =
        (MvPolynomial.C p₀ * X 0 + MvPolynomial.C p₁ * X 1) *
          (MvPolynomial.C q₀ * X 0 + MvPolynomial.C q₁ * X 1)) ↔
      ∃ t : K, t ^ 2 = b ^ 2 - 4 * a * c) ∧
    ((∃ t : ℚ, t ^ 2 = (31 : ℚ) ^ 2 - 4 * 2 * 15) ∧
      (31 : ℚ) ^ 2 - 4 * 2 * 15 = 841 ∧ (29 : ℚ) ^ 2 = 841) ∧
    (¬ ∃ t : ℚ, t ^ 2 = (0 : ℚ) ^ 2 - 4 * 1 * (-2)) := by
  refine ⟨?_, ⟨⟨29, by norm_num⟩, by norm_num, by norm_num⟩, ?_⟩
  · intro K _ h2 a b c
    constructor
    · rintro ⟨p₀, p₁, q₀, q₁, hpoly⟩
      have ha : a = p₀ * q₀ := by
        have h := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) hpoly
        simpa using h
      have hc : c = p₁ * q₁ := by
        have h := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) hpoly
        simpa using h
      have habc : a + b + c = (p₀ + p₁) * (q₀ + q₁) := by
        have h := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → K)) hpoly
        simpa using h
      have hb : b = p₀ * q₁ + p₁ * q₀ := by
        have h1 : b = (a + b + c) - a - c := by ring
        rw [h1, habc, ha, hc]; ring
      exact ⟨p₀ * q₁ - p₁ * q₀, by rw [ha, hb, hc]; ring⟩
    · rintro ⟨t, ht⟩
      by_cases ha : a = 0
      · refine ⟨0, 1, b, c, ?_⟩
        rw [ha]; simp only [map_zero, map_one, zero_mul, zero_add, one_mul]; ring
      · have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
        refine ⟨1, (b + t) * (2 * a)⁻¹, a, (b - t) * 2⁻¹, ?_⟩
        have hmul1 : a * ((b + t) * (2 * a)⁻¹) + (b - t) * 2⁻¹ = b := by
          field_simp [h2, ha]; ring
        have hmul2 : ((b + t) * (2 * a)⁻¹) * ((b - t) * 2⁻¹) = c := by
          have h4a : 4 * a ≠ 0 := by
            have : (4 : K) * a = 2 * (2 * a) := by ring
            rw [this]; exact mul_ne_zero h2 h2a
          apply mul_left_cancel₀ h4a
          have h1 : 4 * a * (((b + t) * (2 * a)⁻¹) * ((b - t) * 2⁻¹)) = b ^ 2 - t ^ 2 := by
            field_simp [h2, ha]; ring
          rw [h1, ht]; ring
        have hprod_id :
            (MvPolynomial.C (1 : K) * X (0 : Fin 2) + MvPolynomial.C ((b + t) * (2 * a)⁻¹) * X 1) *
              (MvPolynomial.C a * X 0 + MvPolynomial.C ((b - t) * 2⁻¹) * X 1) =
            MvPolynomial.C a * X 0 ^ 2 +
              MvPolynomial.C (a * ((b + t) * (2 * a)⁻¹) + (b - t) * 2⁻¹) * X 0 * X 1 +
              MvPolynomial.C (((b + t) * (2 * a)⁻¹) * ((b - t) * 2⁻¹)) * X 1 ^ 2 := by
          simp only [map_add, map_mul, map_one]; ring
        rw [hprod_id, hmul1, hmul2]
  · -- Prove `¬ ∃ t : ℚ, t ^ 2 = 8` via `(t.num)^2 = 8 * (t.den)^2` and 2-adic valuation parity!
    rintro ⟨t, ht⟩
    have ht8 : t ^ 2 = 8 := by linarith
    have hnum : t.num ^ 2 = 8 * (t.den : ℤ) ^ 2 := by
      have hd : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_ne_zero
      have hq : t * (t.den : ℚ) = (t.num : ℚ) := by
        calc t * (t.den : ℚ) = ((t.num : ℚ) / t.den) * t.den := by rw [Rat.num_div_den]
          _ = (t.num : ℚ) := div_mul_cancel₀ _ hd
      have hq2 : ((t.num ^ 2 : ℤ) : ℚ) = ((8 * (t.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [← hq, mul_pow, ht8]
      exact Int.cast_injective hq2
    have hnat : t.num.natAbs ^ 2 = 8 * t.den ^ 2 := by
      have h1 : ((t.num.natAbs ^ 2 : Nat) : ℤ) = ((8 * t.den ^ 2 : Nat) : ℤ) := by
        push_cast
        rw [sq_abs]
        exact hnum
      exact Int.ofNat.inj h1
    have hcop : Nat.Coprime t.num.natAbs t.den := t.reduced
    have h2_num : 2 ∣ t.num.natAbs := by
      have hsq : 2 ∣ t.num.natAbs ^ 2 := ⟨4 * t.den ^ 2, by omega⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hsq
    rcases h2_num with ⟨k, hk⟩
    have h2_den : 2 ∣ t.den := by
      have hsq : 2 ∣ t.den ^ 2 := by
        rw [hk] at hnat
        have : k ^ 2 = 2 * t.den ^ 2 := by nlinarith
        have h2k : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨t.den ^ 2, this⟩
        rcases h2k with ⟨m, hm⟩
        rw [hm] at this
        exact ⟨m ^ 2, by nlinarith⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hsq
    have h2_gcd : 2 ∣ Nat.gcd t.num.natAbs t.den := Nat.dvd_gcd ⟨k, hk⟩ h2_den
    rw [hcop.gcd_eq_one] at h2_gcd
    exact absurd (Nat.le_of_dvd (by norm_num) h2_gcd) (by norm_num)

/-! ### Candidate Linear-Form Set `C` (`Definition E.1`, `Claim 2.3`, `Claim E.2`) -/

/-- Field-specific `ΣΠΣ(m, d)` rank bound `c` (*Sinha Theorem 1.7*, generalizing `DS07`/`SS11`):
every simple minimal identically zero `ΣΠΣ(m, d)` circuit over `𝔽` in any number of variables
has `circuitRank ≤ c`. Over `ℝ` and `ℂ`, Dvir–Saraf–Wigderson (*FMS '14*, `10.1017/fms.2014.2`)
gives the constant bounds `c_F(3) = 27` and `c_F(4) = 48` independent of degree `d`; over arbitrary
fields `𝔽`, `SS11PolynomialTimePITAndSharpnessTheorem.ss11_rank_bound_k3` yields
`HasSPSRankBound 𝔽 3 d (Nat.log 2 d + 2)`. -/
def HasSPSRankBound (𝔽 : Type*) [Field 𝔽] (m d c : Nat) : Prop :=
  ∀ (n : Nat) (C : SPSCircuit 𝔽 n m d), IsSimple C → IsMinimal C → IsZero C → circuitRank C ≤ c

/-- **Candidate Linear-Form Set `C` (*Sinha Definition E.1* & *Claim 2.3*):**
A standard linear form `ℓ : Fin (r + 1) → 𝔽` lies in the candidate set for `(h, M)` if reducing
`h` modulo the hyperplane `⟨ℓ⟩` produces a **non-zero** degree-`≤ M` product of linear forms
`evalModSpan (Submodule.span 𝔽 {ℓ}) (evalGate Q)`. -/
def IsCandidateForm {r : Nat} (M : Nat) (h : MvPolynomial (Fin (r + 1)) 𝔽)
    (ℓ : Fin (r + 1) → 𝔽) : Prop :=
  IsStandardForm ℓ ∧
  ∃ Q : ProdGate 𝔽 (r + 1) M,
    Q.coeff ≠ 0 ∧
    evalModSpan (Submodule.span 𝔽 {ℓ}) (evalGate Q) ≠ 0 ∧
    evalModSpan (Submodule.span 𝔽 {ℓ}) h = evalModSpan (Submodule.span 𝔽 {ℓ}) (evalGate Q)

/-- Project a product gate `T` modulo a linear subspace `W` via `quotMap W`, given that none of
its factors lie in `W`. -/
noncomputable def projGate {n M : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (T : ProdGate 𝔽 n M) (hproj_ne : ∀ v ∈ T.factors, v ∉ W) :
    ProdGate 𝔽 (n - Module.finrank 𝔽 W) M where
  coeff := T.coeff
  factors := T.factors.map (quotMap W)
  factors_len_le := by simpa using T.factors_len_le
  factors_ne_zero := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    intro h0
    exact hproj_ne v hv ((quotMap_eq_zero_iff W v).mp h0)

/-- Negate the leading scalar coefficient of a product gate. -/
def negGate {n M : Nat} (T : ProdGate 𝔽 n M) : ProdGate 𝔽 n M where
  coeff := -T.coeff
  factors := T.factors
  factors_len_le := T.factors_len_le
  factors_ne_zero := T.factors_ne_zero

/-- Evaluating `projGate W T` equals `evalModSpan W (evalGate T)`. -/
private theorem evalGate_projGate {n M : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (T : ProdGate 𝔽 n M) (hproj_ne : ∀ v ∈ T.factors, v ∉ W) :
    evalGate (projGate W T hproj_ne) = evalModSpan W (evalGate T) := by
  unfold projGate evalGate
  rw [map_mul, evalModSpan_C, evalModSpan_prod_linForm]

/-- Evaluating `negGate T` equals `-evalGate T`. -/
private theorem evalGate_negGate {n M : Nat} (T : ProdGate 𝔽 n M) :
    evalGate (negGate T) = -evalGate T := by
  unfold negGate evalGate
  rw [map_neg, neg_mul]

/-- Helper: two standard forms `u, v` satisfy `u ∈ span {v}` iff `u = v`. -/
private theorem standard_mem_span_singleton_iff {r : Nat} {u v : Fin (r + 1) → 𝔽}
    (hu : IsStandardForm u) (hv : IsStandardForm v) :
    u ∈ Submodule.span 𝔽 ({v} : Set (Fin (r + 1) → 𝔽)) ↔ u = v := by
  constructor
  · intro h
    rw [Submodule.mem_span_singleton] at h
    rcases h with ⟨c, hc⟩
    have hc1 : c = 1 := by
      have h0 := congrFun hc 0
      unfold IsStandardForm at hu hv
      simp only [Pi.smul_apply, smul_eq_mul, hu, hv, mul_one] at h0
      exact h0
    rw [hc1, one_smul] at hc
    exact hc.symm
  · rintro rfl
    exact Submodule.subset_span (Set.mem_singleton u)

/-- Helper: two distinct standard forms `u ≠ v` are linearly independent and span a 2-plane. -/
private theorem standard_pair_finrank_eq_two {r : Nat} {u v : Fin (r + 1) → 𝔽}
    (hu : IsStandardForm u) (hv : IsStandardForm v) (huv : u ≠ v) :
    Module.finrank 𝔽 (Submodule.span 𝔽 ({u, v} : Set (Fin (r + 1) → 𝔽))) = 2 := by
  have hli : LinearIndependent 𝔽 ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 : g 0 • u + g 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hsum0 : g 0 + g 1 = 0 := by
      have h := congrFun h01 0
      unfold IsStandardForm at hu hv
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu, hv, mul_one] at h
      exact h
    have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right hsum0
    have hdiff : g 0 • (u - v) = 0 := by
      rw [smul_sub, sub_eq_add_neg, ← neg_smul, ← hg1]
      exact h01
    have hg0 : g 0 = 0 := by
      rcases smul_eq_zero.mp hdiff with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) huv
    intro i
    fin_cases i
    · exact hg0
    · simp [hg1, hg0]
  have hrange : Set.range ![u, v] = ({u, v} : Set (Fin (r + 1) → 𝔽)) := by
    ext x; simp; tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Helper: stripping all common linear factors from a 3-gate identically zero circuit whose three
gates are all non-zero yields a **simple**, **minimal**, identically zero 3-gate circuit that
retains every gate-0 factor not proportional to any gate-1 factor. -/
private theorem strip_common_factors_3gate {n M : Nat} :
    ∀ (m : Nat) (C₀ : SPSCircuit 𝔽 n 3 M),
      (C₀ 0).factors.length ≤ m →
      IsZero C₀ →
      (∀ a : Fin 3, evalGate (C₀ a) ≠ 0) →
      ∀ (S : Set (Fin n → 𝔽)),
        (∀ w ∈ S, w ∈ (C₀ 0).factors) →
        (∀ w ∈ S, ∀ v ∈ (C₀ 1).factors, ∀ c : 𝔽, w ≠ c • v) →
        ∃ C_simp : SPSCircuit 𝔽 n 3 M,
          IsSimple C_simp ∧ IsMinimal C_simp ∧ IsZero C_simp ∧
          (∀ w ∈ S, w ∈ (C_simp 0).factors) := by
  intro m
  induction m with
  | zero =>
    intro C₀ hlen hzero hne S hS0 _
    have hsimp : IsSimple C₀ := by
      intro v hv hdvd
      have hd0 := hdvd 0
      have hc0 : (C₀ 0).coeff ≠ 0 := by
        intro hc
        apply hne 0
        simp [evalGate, hc]
      rw [linForm_dvd_evalGate_iff hv hc0] at hd0
      rcases hd0 with ⟨u, hu, _⟩
      have hnil : (C₀ 0).factors = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [hnil] at hu
      exact absurd hu (List.not_mem_nil)
    have hmin : IsMinimal C₀ := by
      intro T hT_ne hT_sub hsum
      have hcard_lt : T.card < 3 := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hT_sub⟩)
        simpa using hlt
      have hcard_pos : 0 < T.card := Finset.card_pos.mpr hT_ne
      interval_cases hcard : T.card
      · rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
        rw [Finset.sum_singleton] at hsum
        exact hne a hsum
      · have hcompl : (Finset.univ \ T).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
        rcases Finset.card_eq_one.mp hcompl with ⟨b, hb⟩
        have hb_not : b ∉ T := by
          have : b ∈ Finset.univ \ T := by rw [hb]; exact Finset.mem_singleton_self b
          exact (Finset.mem_sdiff.mp this).2
        have hunion : Finset.univ = insert b T := by
          ext x
          by_cases hx : x ∈ T
          · simp [hx]
          · have : x ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
            rw [hb, Finset.mem_singleton] at this
            simp [this]
        have htot : evalGate (C₀ b) + ∑ x ∈ T, evalGate (C₀ x) = 0 := by
          have hz : ∑ x ∈ (Finset.univ : Finset (Fin 3)), evalGate (C₀ x) = 0 := hzero
          rw [hunion, Finset.sum_insert hb_not] at hz
          exact hz
        rw [hsum, add_zero] at htot
        exact hne b htot
    exact ⟨C₀, hsimp, hmin, hzero, hS0⟩
  | succ m ih =>
    intro C₀ hlen hzero hne S hS0 hS_nomatch
    by_cases hsimp : IsSimple C₀
    · have hmin : IsMinimal C₀ := by
        intro T hT_ne hT_sub hsum
        have hcard_lt : T.card < 3 := by
          have hlt := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hT_sub⟩)
          simpa using hlt
        have hcard_pos : 0 < T.card := Finset.card_pos.mpr hT_ne
        interval_cases hcard : T.card
        · rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
          rw [Finset.sum_singleton] at hsum
          exact hne a hsum
        · have hcompl : (Finset.univ \ T).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
          rcases Finset.card_eq_one.mp hcompl with ⟨b, hb⟩
          have hb_not : b ∉ T := by
            have : b ∈ Finset.univ \ T := by rw [hb]; exact Finset.mem_singleton_self b
            exact (Finset.mem_sdiff.mp this).2
          have hunion : Finset.univ = insert b T := by
            ext x
            by_cases hx : x ∈ T
            · simp [hx]
            · have : x ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
              rw [hb, Finset.mem_singleton] at this
              simp [this]
          have htot : evalGate (C₀ b) + ∑ x ∈ T, evalGate (C₀ x) = 0 := by
            have hz : ∑ x ∈ (Finset.univ : Finset (Fin 3)), evalGate (C₀ x) = 0 := hzero
            rw [hunion, Finset.sum_insert hb_not] at hz
            exact hz
          rw [hsum, add_zero] at htot
          exact hne b htot
      exact ⟨C₀, hsimp, hmin, hzero, hS0⟩
    · -- `¬ IsSimple C₀`: extract a common non-zero linear factor `v` dividing all 3 gates.
      unfold IsSimple at hsimp
      push Not at hsimp
      rcases hsimp with ⟨v, hv, hdvd⟩
      have hfactor : ∀ a : Fin 3,
          ∃ (u : Fin n → 𝔽) (c : 𝔽) (pre post : List (Fin n → 𝔽)),
            c ≠ 0 ∧ u = c • v ∧ (C₀ a).factors = pre ++ u :: post := by
        intro a
        have hca : (C₀ a).coeff ≠ 0 := by
          intro hc; apply hne a; simp [evalGate, hc]
        have hda := (linForm_dvd_evalGate_iff hv hca).mp (hdvd a)
        rcases hda with ⟨u, hu, c, hc, huc⟩
        rcases List.mem_iff_append.mp hu with ⟨pre, post, hsplit⟩
        exact ⟨u, c, pre, post, hc, huc.symm, hsplit⟩
      choose u c pre post hc huc hsplit using hfactor
      let C₁ : SPSCircuit 𝔽 n 3 M := fun a =>
        { coeff := (C₀ a).coeff * c a
          factors := pre a ++ post a
          factors_len_le := by
            have hle := (C₀ a).factors_len_le
            rw [hsplit a] at hle
            simp only [List.length_append, List.length_cons] at hle ⊢
            omega
          factors_ne_zero := by
            intro w hw
            apply (C₀ a).factors_ne_zero w
            rw [hsplit a]
            rw [List.mem_append] at hw
            simp only [List.mem_append, List.mem_cons]
            rcases hw with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h) }
      have heval_eq : ∀ a : Fin 3, evalGate (C₀ a) = linForm v * evalGate (C₁ a) := by
        intro a
        unfold evalGate
        dsimp only [C₁]
        rw [hsplit a, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
          huc a, linForm_smul, List.map_append, List.prod_append, map_mul]
        ring
      have hzero₁ : IsZero C₁ := by
        have hsum : linForm v * evalPoly C₁ = 0 := by
          unfold evalPoly
          rw [Finset.mul_sum]
          have : ∑ a : Fin 3, linForm v * evalGate (C₁ a) = ∑ a : Fin 3, evalGate (C₀ a) :=
            Finset.sum_congr rfl (fun a _ => (heval_eq a).symm)
          rw [this]
          exact hzero
        exact (mul_eq_zero.mp hsum).resolve_left (linForm_ne_zero hv)
      have hne₁ : ∀ a : Fin 3, evalGate (C₁ a) ≠ 0 := by
        intro a h0
        apply hne a
        rw [heval_eq a, h0, mul_zero]
      have hlen₁ : (C₁ 0).factors.length ≤ m := by
        have hsp := congrArg List.length (hsplit 0)
        simp only [List.length_append, List.length_cons] at hsp
        dsimp only [C₁]
        rw [List.length_append]
        omega
      have hS0₁ : ∀ w ∈ S, w ∈ (C₁ 0).factors := by
        intro w hw
        have hw0 := hS0 w hw
        have hwu : w ≠ u 0 := by
          intro heq
          have hu1_mem : u 1 ∈ (C₀ 1).factors := by
            rw [hsplit 1]; simp
          have hrel : w = (c 0 * (c 1)⁻¹) • u 1 := by
            rw [heq, huc 0, huc 1, smul_smul, mul_assoc, inv_mul_cancel₀ (hc 1), mul_one]
          exact hS_nomatch w hw (u 1) hu1_mem (c 0 * (c 1)⁻¹) hrel
        rw [hsplit 0] at hw0
        simp only [List.mem_append, List.mem_cons] at hw0
        dsimp only [C₁]
        rw [List.mem_append]
        rcases hw0 with h | rfl | h
        · exact Or.inl h
        · exact absurd rfl hwu
        · exact Or.inr h
      have hS_nomatch₁ : ∀ w ∈ S, ∀ x ∈ (C₁ 1).factors, ∀ d : 𝔽, w ≠ d • x := by
        intro w hw x hx d
        have hx0 : x ∈ (C₀ 1).factors := by
          rw [hsplit 1]
          dsimp only [C₁] at hx
          rw [List.mem_append] at hx
          simp only [List.mem_append, List.mem_cons]
          rcases hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        exact hS_nomatch w hw x hx0 d
      exact ih C₁ hlen₁ hzero₁ hne₁ S hS0₁ hS_nomatch₁

/-- Helper (asymmetric core of *Claim E.2 Part 2*): for any spurious candidate form `ℓ` and any
`k = c3 + 2` linearly independent standard factors `L_vec` of `T₀`, there exist `j : Fin (c3 + 2)`
and `v ∈ T₁.factors` with `v ∈ Submodule.span 𝔽 {ℓ, L_vec j}`. -/
private theorem claimE2_spurious_match_left {r M c3 : Nat}
    (hc3 : HasSPSRankBound 𝔽 3 M c3)
    (T₀ T₁ : ProdGate 𝔽 (r + 1) M)
    (hT0_ne : T₀.coeff ≠ 0) (hT1_ne : T₁.coeff ≠ 0)
    (hT0_std : ∀ u ∈ T₀.factors, IsStandardForm u)
    (hT1_std : ∀ v ∈ T₁.factors, IsStandardForm v)
    (ℓ : Fin (r + 1) → 𝔽)
    (hℓ_cand : IsCandidateForm M (evalGate T₀ + evalGate T₁) ℓ)
    (hℓ_not0 : ℓ ∉ T₀.factors) (hℓ_not1 : ℓ ∉ T₁.factors)
    (L_vec : Fin (c3 + 2) → (Fin (r + 1) → 𝔽))
    (hL_mem : ∀ j : Fin (c3 + 2), L_vec j ∈ T₀.factors)
    (hL_li : LinearIndependent 𝔽 L_vec) :
    ∃ j : Fin (c3 + 2), ∃ v ∈ T₁.factors,
      v ∈ Submodule.span 𝔽 ({ℓ, L_vec j} : Set (Fin (r + 1) → 𝔽)) := by
  by_contra hnone
  push Not at hnone
  rcases hℓ_cand with ⟨hℓ_std, Q, hQ_coeff, hQ_mod_ne, hQ_eq⟩
  let W : Submodule 𝔽 (Fin (r + 1) → 𝔽) := Submodule.span 𝔽 {ℓ}
  let m : Nat := (r + 1) - Module.finrank 𝔽 W
  have hT0_notW : ∀ u ∈ T₀.factors, u ∉ W := by
    intro u hu hmem
    have heq := (standard_mem_span_singleton_iff (hT0_std u hu) hℓ_std).mp hmem
    exact hℓ_not0 (heq ▸ hu)
  have hT1_notW : ∀ v ∈ T₁.factors, v ∉ W := by
    intro v hv hmem
    have heq := (standard_mem_span_singleton_iff (hT1_std v hv) hℓ_std).mp hmem
    exact hℓ_not1 (heq ▸ hv)
  have hQ_notW : ∀ w ∈ Q.factors, w ∉ W := by
    intro w hw hmem
    exact hQ_mod_ne ((evalModSpan_evalGate_eq_zero_iff W Q).mpr (Or.inr ⟨w, hw, hmem⟩))
  let C₀ : SPSCircuit 𝔽 m 3 M := fun a =>
    match a with
    | ⟨0, _⟩ => projGate W T₀ hT0_notW
    | ⟨1, _⟩ => projGate W T₁ hT1_notW
    | ⟨2, _⟩ => negGate (projGate W Q hQ_notW)
  have hzero₀ : IsZero C₀ := by
    unfold IsZero evalPoly
    rw [Fin.sum_univ_three]
    have h0 : evalGate (C₀ 0) = evalModSpan W (evalGate T₀) :=
      evalGate_projGate W T₀ hT0_notW
    have h1 : evalGate (C₀ 1) = evalModSpan W (evalGate T₁) :=
      evalGate_projGate W T₁ hT1_notW
    have h2 : evalGate (C₀ 2) = -evalModSpan W (evalGate Q) := by
      change evalGate (negGate (projGate W Q hQ_notW)) = -evalModSpan W (evalGate Q)
      rw [evalGate_negGate, evalGate_projGate]
    rw [h0, h1, h2, ← map_add, hQ_eq, add_neg_cancel]
  have hne₀ : ∀ a : Fin 3, evalGate (C₀ a) ≠ 0 := by
    intro a
    fin_cases a
    · change evalGate (projGate W T₀ hT0_notW) ≠ 0
      rw [evalGate_projGate]
      intro h0
      rcases (evalModSpan_evalGate_eq_zero_iff W T₀).mp h0 with h | ⟨u, hu, hmem⟩
      · exact hT0_ne h
      · exact hT0_notW u hu hmem
    · change evalGate (projGate W T₁ hT1_notW) ≠ 0
      rw [evalGate_projGate]
      intro h0
      rcases (evalModSpan_evalGate_eq_zero_iff W T₁).mp h0 with h | ⟨v, hv, hmem⟩
      · exact hT1_ne h
      · exact hT1_notW v hv hmem
    · change evalGate (negGate (projGate W Q hQ_notW)) ≠ 0
      rw [evalGate_negGate, evalGate_projGate, neg_ne_zero]
      exact hQ_mod_ne
  let S : Set (Fin m → 𝔽) := Set.range (fun j : Fin (c3 + 2) => quotMap W (L_vec j))
  have hS0 : ∀ w ∈ S, w ∈ (C₀ 0).factors := by
    rintro _ ⟨j, rfl⟩
    exact List.mem_map.mpr ⟨L_vec j, hL_mem j, rfl⟩
  have hS_nomatch : ∀ w ∈ S, ∀ x ∈ (C₀ 1).factors, ∀ d : 𝔽, w ≠ d • x := by
    rintro _ ⟨j, rfl⟩ x hx d hrel
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    by_cases hd : d = 0
    · rw [hd, zero_smul] at hrel
      have hmem : L_vec j ∈ W := (quotMap_eq_zero_iff W _).mp hrel
      have heq := (standard_mem_span_singleton_iff (hT0_std _ (hL_mem j)) hℓ_std).mp hmem
      exact hℓ_not0 (heq ▸ hL_mem j)
    · dsimp only at hrel
      have hsub0 : quotMap W (L_vec j - d • v) = 0 := by
        rw [map_sub, map_smul, hrel, sub_self]
      have hmemW : L_vec j - d • v ∈ W := (quotMap_eq_zero_iff W _).mp hsub0
      rw [Submodule.mem_span_singleton] at hmemW
      rcases hmemW with ⟨a, ha⟩
      have hv_eq : v = (-d⁻¹ * a) • ℓ + d⁻¹ • L_vec j := by
        have hdv : d • v = L_vec j - a • ℓ := by
          have : d • v = L_vec j - (L_vec j - d • v) := by abel
          rw [this, ha]
        calc v = d⁻¹ • (d • v) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
          _ = d⁻¹ • (L_vec j - a • ℓ) := by rw [hdv]
          _ = (-d⁻¹ * a) • ℓ + d⁻¹ • L_vec j := by
            ext t; simp; ring
      have hv_in : v ∈ Submodule.span 𝔽 ({ℓ, L_vec j} : Set (Fin (r + 1) → 𝔽)) := by
        rw [hv_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert ℓ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem ℓ (Set.mem_singleton _))))
      exact hnone j v hv hv_in
  rcases strip_common_factors_3gate (C₀ 0).factors.length C₀ le_rfl hzero₀ hne₀ S hS0 hS_nomatch with
    ⟨C_simp, hsimp, hmin, hzero, hS_keep⟩
  have hrank_ub : circuitRank C_simp ≤ c3 := hc3 m C_simp hsimp hmin hzero
  -- Lower bound `circuitRank C_simp ≥ c3 + 1` via rank-nullity of `quotMap W` on `span (range L_vec)`.
  let U : Submodule 𝔽 (Fin (r + 1) → 𝔽) := Submodule.span 𝔽 (Set.range L_vec)
  have hU_dim : Module.finrank 𝔽 U = c3 + 2 := by
    rw [finrank_span_eq_card hL_li, Fintype.card_fin]
  have hW_dim : Module.finrank 𝔽 W ≤ 1 := le_of_eq (finrank_span_singleton hℓ_std.ne_zero)
  have hmap_le : U.map (quotMap W) ≤ circuitSpan C_simp := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro y ⟨x, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨0, hS_keep (quotMap W (L_vec j)) ⟨j, rfl⟩⟩
  have hker_le : LinearMap.ker ((quotMap W).domRestrict U) ≤
      (W.comap U.subtype) := by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, quotMap_eq_zero_iff] at hx
    exact hx
  have hker_dim : Module.finrank 𝔽 (LinearMap.ker ((quotMap W).domRestrict U)) ≤ 1 := by
    have h1 : Module.finrank 𝔽 (LinearMap.ker ((quotMap W).domRestrict U)) ≤
        Module.finrank 𝔽 (W.comap U.subtype) := Submodule.finrank_mono hker_le
    have h2 : Module.finrank 𝔽 (W.comap U.subtype) ≤ Module.finrank 𝔽 W := by
      have hmap_sub : (W.comap U.subtype).map U.subtype ≤ W := Submodule.map_comap_le U.subtype W
      calc Module.finrank 𝔽 (W.comap U.subtype)
          = Module.finrank 𝔽 ((W.comap U.subtype).map U.subtype) :=
            LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype
              (Submodule.injective_subtype U) _)
        _ ≤ Module.finrank 𝔽 W := Submodule.finrank_mono hmap_sub
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker ((quotMap W).domRestrict U)
  have hrange_eq : LinearMap.range ((quotMap W).domRestrict U) = U.map (quotMap W) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map, Subtype.exists]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [hrange_eq, hU_dim] at hrn
  have hrank_lb : c3 + 1 ≤ circuitRank C_simp := by
    have hle : Module.finrank 𝔽 (U.map (quotMap W)) ≤ circuitRank C_simp :=
      Submodule.finrank_mono hmap_le
    omega
  omega

/-- **Sinha (2016) *Claim 2.3* / *Claim E.2* — Candidate Set Structure & Quartic Size Bound
(`sinha16_claimE_2_candidate_set_structure`):**
For a standard coprime `ΣΠΣ(2)` polynomial `h = T₀ + T₁` of degree `≤ M` over any field `𝔽`
satisfying a `ΣΠΣ(3)` rank bound `HasSPSRankBound 𝔽 3 M c3` (for example `c3 = 27` over `ℝ`/`ℂ`
via DSW '14, or `c3 = Nat.log 2 M + 2` unconditionally over every field via `SS11`), with
`k = c3 + 2`:
1. **Inclusion:** Every linear factor of `T₀` or `T₁` belongs to the candidate set `C`.
2. **Spurious-Form Matching:** For any `k` linearly independent factors `{L₁, …, L_k} ⊂ L(T_i)`
   (`i ∈ {0, 1}`) and any spurious candidate `ℓ ∈ C \ (L(T₀) ∪ L(T₁))`, there exist `j : Fin k`
   and `v ∈ L(T_{1-i})` such that `ℓ ∈ affineFlat {L_j, v}` (equivalently `v ∈ span {ℓ, L_j}`).
3. **Quartic Cardinality Bound:** If `L(T₀)` (or symmetrically `L(T₁)`) contains `k + 2` linearly
   independent factors, then **every finite subset `C_fin` of candidate forms satisfies
   `C_fin.card ≤ M ^ 4 + 2 * M`**! -/
theorem sinha16_claimE_2_candidate_set_structure {r M c3 : Nat}
    (hc3 : HasSPSRankBound 𝔽 3 M c3)
    (T₀ T₁ : ProdGate 𝔽 (r + 1) M)
    (hT0_ne : T₀.coeff ≠ 0) (hT1_ne : T₁.coeff ≠ 0)
    (hT0_std : ∀ u ∈ T₀.factors, IsStandardForm u)
    (hT1_std : ∀ v ∈ T₁.factors, IsStandardForm v)
    (hcop : ∀ u ∈ T₀.factors, ∀ v ∈ T₁.factors, u ≠ v) :
    -- (1) Inclusion: `L(T₀) ∪ L(T₁) ⊆ C`.
    ((∀ u ∈ T₀.factors, IsCandidateForm M (evalGate T₀ + evalGate T₁) u) ∧
      (∀ v ∈ T₁.factors, IsCandidateForm M (evalGate T₀ + evalGate T₁) v)) ∧
    -- (2) Spurious matching against any `k = c3 + 2` linearly independent subset of `L(T₀)` or `L(T₁)`.
    ((∀ ℓ, IsCandidateForm M (evalGate T₀ + evalGate T₁) ℓ →
        ℓ ∉ T₀.factors → ℓ ∉ T₁.factors →
        ∀ L_vec : Fin (c3 + 2) → (Fin (r + 1) → 𝔽),
          (∀ j, L_vec j ∈ T₀.factors) → LinearIndependent 𝔽 L_vec →
          ∃ j : Fin (c3 + 2), ∃ v ∈ T₁.factors,
            ℓ ∈ affineFlat (𝔽 := 𝔽) ({L_vec j, v} : Set (Fin (r + 1) → 𝔽))) ∧
      (∀ ℓ, IsCandidateForm M (evalGate T₀ + evalGate T₁) ℓ →
        ℓ ∉ T₀.factors → ℓ ∉ T₁.factors →
        ∀ L_vec : Fin (c3 + 2) → (Fin (r + 1) → 𝔽),
          (∀ j, L_vec j ∈ T₁.factors) → LinearIndependent 𝔽 L_vec →
          ∃ j : Fin (c3 + 2), ∃ u ∈ T₀.factors,
            ℓ ∈ affineFlat (𝔽 := 𝔽) ({L_vec j, u} : Set (Fin (r + 1) → 𝔽)))) ∧
    -- (3) Quartic cardinality bound: `|C_fin| ≤ M^4 + 2 M` whenever `L(T₀)` has `k + 2` LI factors.
    ((∃ L_big : Fin (c3 + 4) → (Fin (r + 1) → 𝔽),
        (∀ j, L_big j ∈ T₀.factors) ∧ LinearIndependent 𝔽 L_big) →
      ∀ C_fin : Finset (Fin (r + 1) → 𝔽),
        (∀ ℓ ∈ C_fin, IsCandidateForm M (evalGate T₀ + evalGate T₁) ℓ) →
        C_fin.card ≤ M ^ 4 + 2 * M) := by
  have hcop_sym : ∀ v ∈ T₁.factors, ∀ u ∈ T₀.factors, v ≠ u := fun v hv u hu h => hcop u hu v hv h.symm
  -- Helper lifting `v ∈ span {ℓ, u}` (with `u, v, ℓ` standard and `u ≠ v`) to `ℓ ∈ affineFlat {u, v}`.
  have hspan_to_flat : ∀ {ℓ u v : Fin (r + 1) → 𝔽},
      IsStandardForm ℓ → IsStandardForm u → IsStandardForm v → u ≠ v →
      v ∈ Submodule.span 𝔽 ({ℓ, u} : Set (Fin (r + 1) → 𝔽)) →
      ℓ ∈ affineFlat (𝔽 := 𝔽) ({u, v} : Set (Fin (r + 1) → 𝔽)) := by
    intro ℓ u v hℓ_s hu_s hv_s huv hv_mem
    have hv_comb : ∃ a b : 𝔽, v = a • ℓ + b • u := by
      rw [Submodule.mem_span_pair] at hv_mem
      rcases hv_mem with ⟨a, b, hab⟩
      exact ⟨a, b, hab.symm⟩
    rcases hv_comb with ⟨a, b, hab⟩
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul, zero_add] at hab
      have hb1 : b = 1 := by
        have h0 := congrFun hab 0
        unfold IsStandardForm at hu_s hv_s
        simp only [Pi.smul_apply, smul_eq_mul, hv_s, hu_s, mul_one] at h0
        exact h0.symm
      rw [hb1, one_smul] at hab
      exact huv hab.symm
    have hℓ_span : ℓ ∈ Submodule.span 𝔽 ({u, v} : Set (Fin (r + 1) → 𝔽)) := by
      have hℓ_eq : ℓ = (-a⁻¹ * b) • u + a⁻¹ • v := by
        have h1 : a • ℓ = v - b • u := eq_sub_of_add_eq hab.symm
        calc ℓ = a⁻¹ • (a • ℓ) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = a⁻¹ • (v - b • u) := by rw [h1]
          _ = (-a⁻¹ * b) • u + a⁻¹ • v := by
            ext t; simp; ring
      rw [hℓ_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
    have hS_std : ∀ x ∈ ({u, v} : Set (Fin (r + 1) → 𝔽)), IsStandardForm x := by
      rintro x (rfl | rfl)
      · exact hu_s
      · exact hv_s
    exact (sinha16_lem1_10_standard_span_eq_flat hS_std hℓ_s).mp hℓ_span
  -- Part (1): Inclusion `L(T₀) ∪ L(T₁) ⊆ C`.
  have hpart1 : (∀ u ∈ T₀.factors, IsCandidateForm M (evalGate T₀ + evalGate T₁) u) ∧
      (∀ v ∈ T₁.factors, IsCandidateForm M (evalGate T₀ + evalGate T₁) v) := by
    constructor
    · intro u hu
      refine ⟨hT0_std u hu, T₁, hT1_ne, ?_, ?_⟩
      · intro h0
        rcases (evalModSpan_evalGate_eq_zero_iff _ T₁).mp h0 with h | ⟨v, hv, hmem⟩
        · exact hT1_ne h
        · exact hcop u hu v hv
            ((standard_mem_span_singleton_iff (hT1_std v hv) (hT0_std u hu)).mp hmem).symm
      · rw [map_add]
        have h0 : evalModSpan (Submodule.span 𝔽 {u}) (evalGate T₀) = 0 :=
          (evalModSpan_evalGate_eq_zero_iff _ _).mpr (Or.inr ⟨u, hu, Submodule.subset_span rfl⟩)
        rw [h0, zero_add]
    · intro v hv
      refine ⟨hT1_std v hv, T₀, hT0_ne, ?_, ?_⟩
      · intro h0
        rcases (evalModSpan_evalGate_eq_zero_iff _ T₀).mp h0 with h | ⟨u, hu, hmem⟩
        · exact hT0_ne h
        · exact hcop u hu v hv
            ((standard_mem_span_singleton_iff (hT0_std u hu) (hT1_std v hv)).mp hmem)
      · rw [map_add]
        have h0 : evalModSpan (Submodule.span 𝔽 {v}) (evalGate T₁) = 0 :=
          (evalModSpan_evalGate_eq_zero_iff _ _).mpr (Or.inr ⟨v, hv, Submodule.subset_span rfl⟩)
        rw [h0, add_zero]
  -- Part (2): Spurious matching for both gates.
  have hpart2_left : ∀ ℓ, IsCandidateForm M (evalGate T₀ + evalGate T₁) ℓ →
      ℓ ∉ T₀.factors → ℓ ∉ T₁.factors →
      ∀ L_vec : Fin (c3 + 2) → (Fin (r + 1) → 𝔽),
        (∀ j, L_vec j ∈ T₀.factors) → LinearIndependent 𝔽 L_vec →
        ∃ j : Fin (c3 + 2), ∃ v ∈ T₁.factors,
          ℓ ∈ affineFlat (𝔽 := 𝔽) ({L_vec j, v} : Set (Fin (r + 1) → 𝔽)) := by
    intro ℓ hℓ hnot0 hnot1 L_vec hL_mem hL_li
    rcases claimE2_spurious_match_left hc3 T₀ T₁ hT0_ne hT1_ne hT0_std hT1_std
      ℓ hℓ hnot0 hnot1 L_vec hL_mem hL_li with ⟨j, v, hv, hv_span⟩
    exact ⟨j, v, hv, hspan_to_flat hℓ.1 (hT0_std _ (hL_mem j)) (hT1_std v hv)
      (hcop _ (hL_mem j) v hv) hv_span⟩
  have hpart2_right : ∀ ℓ, IsCandidateForm M (evalGate T₀ + evalGate T₁) ℓ →
      ℓ ∉ T₀.factors → ℓ ∉ T₁.factors →
      ∀ L_vec : Fin (c3 + 2) → (Fin (r + 1) → 𝔽),
        (∀ j, L_vec j ∈ T₁.factors) → LinearIndependent 𝔽 L_vec →
        ∃ j : Fin (c3 + 2), ∃ u ∈ T₀.factors,
          ℓ ∈ affineFlat (𝔽 := 𝔽) ({L_vec j, u} : Set (Fin (r + 1) → 𝔽)) := by
    intro ℓ hℓ hnot0 hnot1 L_vec hL_mem hL_li
    have hℓ' : IsCandidateForm M (evalGate T₁ + evalGate T₀) ℓ := by
      simpa [add_comm] using hℓ
    rcases claimE2_spurious_match_left hc3 T₁ T₀ hT1_ne hT0_ne hT1_std hT0_std
      ℓ hℓ' hnot1 hnot0 L_vec hL_mem hL_li with ⟨j, u, hu, hu_span⟩
    exact ⟨j, u, hu, hspan_to_flat hℓ.1 (hT1_std _ (hL_mem j)) (hT0_std u hu)
      (hcop_sym _ (hL_mem j) u hu) hu_span⟩
  refine ⟨hpart1, ⟨hpart2_left, hpart2_right⟩, ?_⟩
  -- Part (3): Quartic cardinality bound `C_fin.card ≤ M^4 + 2 * M`.
  rintro ⟨L_big, hLbig_mem, hLbig_li⟩ C_fin hC_fin
  classical
  let S₀ : Finset (Fin (r + 1) → 𝔽) := T₀.factors.toFinset
  let S₁ : Finset (Fin (r + 1) → 𝔽) := T₁.factors.toFinset
  let C_spur : Finset (Fin (r + 1) → 𝔽) := C_fin \ (S₀ ∪ S₁)
  -- For every spurious `ℓ ∈ C_spur`, extract two distinct 2-planes `span {u₁, v₁} ≠ span {u₂, v₂}`
  -- both containing `ℓ`, with `u₁, u₂ ∈ T₀.factors` and `v₁, v₂ ∈ T₁.factors`.
  have htwo_planes : ∀ ℓ ∈ C_spur,
      ∃ p : ((Fin (r + 1) → 𝔽) × (Fin (r + 1) → 𝔽)) × ((Fin (r + 1) → 𝔽) × (Fin (r + 1) → 𝔽)),
        p.1.1 ∈ S₀ ∧ p.1.2 ∈ S₁ ∧ p.2.1 ∈ S₀ ∧ p.2.2 ∈ S₁ ∧
        ℓ ∈ Submodule.span 𝔽 ({p.1.1, p.1.2} : Set (Fin (r + 1) → 𝔽)) ∧
        ℓ ∈ Submodule.span 𝔽 ({p.2.1, p.2.2} : Set (Fin (r + 1) → 𝔽)) ∧
        Submodule.span 𝔽 ({p.1.1, p.1.2} : Set (Fin (r + 1) → 𝔽)) ≠
          Submodule.span 𝔽 ({p.2.1, p.2.2} : Set (Fin (r + 1) → 𝔽)) := by
    intro ℓ hℓ_mem
    have hℓ_in : ℓ ∈ C_fin := (Finset.mem_sdiff.mp hℓ_mem).1
    have hℓ_not : ℓ ∉ S₀ ∪ S₁ := (Finset.mem_sdiff.mp hℓ_mem).2
    have hnot0 : ℓ ∉ T₀.factors := by
      intro h; exact hℓ_not (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    have hnot1 : ℓ ∉ T₁.factors := by
      intro h; exact hℓ_not (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    have hℓ_cand := hC_fin ℓ hℓ_in
    -- Helper: given any subset `A : Finset (Fin (c3 + 4))` with `c3 + 2 ≤ A.card`, pick a match in `A`.
    have hmatch_subset : ∀ (A : Finset (Fin (c3 + 4))), c3 + 2 ≤ A.card →
        ∃ a ∈ A, ∃ v ∈ T₁.factors,
          ℓ ∈ Submodule.span 𝔽 ({L_big a, v} : Set (Fin (r + 1) → 𝔽)) := by
      intro A hA_card
      rcases Finset.exists_subset_card_eq hA_card with ⟨B, hBA, hB_card⟩
      let e : Fin (c3 + 2) ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB_card)).symm
      let L_sub : Fin (c3 + 2) → (Fin (r + 1) → 𝔽) := fun j => L_big (e j).1
      have hsub_inj : Function.Injective (fun j : Fin (c3 + 2) => (e j).1) :=
        Subtype.val_injective.comp e.injective
      have hsub_li : LinearIndependent 𝔽 L_sub := hLbig_li.comp _ hsub_inj
      have hsub_mem : ∀ j, L_sub j ∈ T₀.factors := fun j => hLbig_mem (e j).1
      rcases hpart2_left ℓ hℓ_cand hnot0 hnot1 L_sub hsub_mem hsub_li with ⟨j, v, hv, hflat⟩
      have hspan := (sinha16_lem1_10_standard_span_eq_flat
        (by rintro x (rfl | rfl); exact hT0_std _ (hsub_mem j); exact hT1_std _ hv)
        hℓ_cand.1).mpr hflat
      exact ⟨(e j).1, hBA (e j).2, v, hv, hspan⟩
    -- Extract 3 distinct indices `a₁, a₂, a₃ : Fin (c3 + 4)` with matching `v₁, v₂, v₃ ∈ T₁.factors`.
    rcases hmatch_subset Finset.univ (by simp) with ⟨a₁, _, v₁, hv₁, hsp₁⟩
    rcases hmatch_subset (Finset.univ.erase a₁) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ, Fintype.card_fin]; omega)
      with ⟨a₂, ha₂, v₂, hv₂, hsp₂⟩
    have ha₂_ne : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂).1
    rcases hmatch_subset ((Finset.univ.erase a₁).erase a₂) (by
      rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem (Finset.mem_univ a₁),
        Finset.card_univ, Fintype.card_fin]; omega) with ⟨a₃, ha₃, v₃, hv₃, hsp₃⟩
    have ha₃_ne₂ : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃).1
    have ha₃_ne₁ : a₃ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₃).2).1
    let P₁ := Submodule.span 𝔽 ({L_big a₁, v₁} : Set (Fin (r + 1) → 𝔽))
    let P₂ := Submodule.span 𝔽 ({L_big a₂, v₂} : Set (Fin (r + 1) → 𝔽))
    let P₃ := Submodule.span 𝔽 ({L_big a₃, v₃} : Set (Fin (r + 1) → 𝔽))
    by_cases h12 : P₁ ≠ P₂
    · exact ⟨((L_big a₁, v₁), (L_big a₂, v₂)),
        List.mem_toFinset.mpr (hLbig_mem a₁), List.mem_toFinset.mpr hv₁,
        List.mem_toFinset.mpr (hLbig_mem a₂), List.mem_toFinset.mpr hv₂, hsp₁, hsp₂, h12⟩
    · push Not at h12
      have h13 : P₁ ≠ P₃ := by
        intro h13_eq
        -- Then `L_big a₁, L_big a₂, L_big a₃` all lie in the 2-dimensional space `P₁`, contradiction!
        have hli3 : LinearIndependent 𝔽 (fun t : Fin 3 => L_big (![a₁, a₂, a₃] t)) := by
          refine hLbig_li.comp ![a₁, a₂, a₃] ?_
          intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all
        have hsub3 : Submodule.span 𝔽 (Set.range (fun t : Fin 3 => L_big (![a₁, a₂, a₃] t))) ≤ P₁ := by
          rw [Submodule.span_le]
          rintro _ ⟨t, rfl⟩
          fin_cases t
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · rw [h12]; exact Submodule.subset_span (Set.mem_insert _ _)
          · rw [h13_eq]; exact Submodule.subset_span (Set.mem_insert _ _)
        have hdim3 : Module.finrank 𝔽
            (Submodule.span 𝔽 (Set.range (fun t : Fin 3 => L_big (![a₁, a₂, a₃] t)))) = 3 := by
          rw [finrank_span_eq_card hli3, Fintype.card_fin]
        have hdimP1 : Module.finrank 𝔽 P₁ = 2 :=
          standard_pair_finrank_eq_two (hT0_std _ (hLbig_mem a₁)) (hT1_std v₁ hv₁)
            (hcop _ (hLbig_mem a₁) v₁ hv₁)
        have hle := Submodule.finrank_mono hsub3
        omega
      exact ⟨((L_big a₁, v₁), (L_big a₃, v₃)),
        List.mem_toFinset.mpr (hLbig_mem a₁), List.mem_toFinset.mpr hv₁,
        List.mem_toFinset.mpr (hLbig_mem a₃), List.mem_toFinset.mpr hv₃, hsp₁, hsp₃, h13⟩
  -- Build an injection from `C_spur` into `(S₀ ×ˢ S₁) ×ˢ (S₀ ×ˢ S₁)`.
  let target := (S₀ ×ˢ S₁) ×ˢ (S₀ ×ˢ S₁)
  let phi : (Fin (r + 1) → 𝔽) →
      ((Fin (r + 1) → 𝔽) × (Fin (r + 1) → 𝔽)) × ((Fin (r + 1) → 𝔽) × (Fin (r + 1) → 𝔽)) :=
    fun ℓ => if h : ℓ ∈ C_spur then Classical.choose (htwo_planes ℓ h)
      else ((0, 0), (0, 0))
  have hphi_maps : ∀ ℓ ∈ C_spur, phi ℓ ∈ target := by
    intro ℓ hℓ
    simp only [phi, hℓ, ↓reduceDIte, target, Finset.mem_product]
    have hspec := Classical.choose_spec (htwo_planes ℓ hℓ)
    exact ⟨⟨hspec.1, hspec.2.1⟩, ⟨hspec.2.2.1, hspec.2.2.2.1⟩⟩
  have hphi_inj : Set.InjOn phi (C_spur : Set (Fin (r + 1) → 𝔽)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have h1 : ℓ₁ ∈ C_spur := hℓ₁
    have h2 : ℓ₂ ∈ C_spur := hℓ₂
    simp only [phi, h1, h2, ↓reduceDIte] at heq
    have hs1 := Classical.choose_spec (htwo_planes ℓ₁ h1)
    have hs2 := Classical.choose_spec (htwo_planes ℓ₂ h2)
    rw [← heq] at hs2
    set p := Classical.choose (htwo_planes ℓ₁ h1)
    let P₁ := Submodule.span 𝔽 ({p.1.1, p.1.2} : Set (Fin (r + 1) → 𝔽))
    let P₂ := Submodule.span 𝔽 ({p.2.1, p.2.2} : Set (Fin (r + 1) → 𝔽))
    have hP1_dim : Module.finrank 𝔽 P₁ = 2 :=
      standard_pair_finrank_eq_two
        (hT0_std _ (List.mem_toFinset.mp hs1.1))
        (hT1_std _ (List.mem_toFinset.mp hs1.2.1))
        (hcop _ (List.mem_toFinset.mp hs1.1) _ (List.mem_toFinset.mp hs1.2.1))
    have hP2_dim : Module.finrank 𝔽 P₂ = 2 :=
      standard_pair_finrank_eq_two
        (hT0_std _ (List.mem_toFinset.mp hs1.2.2.1))
        (hT1_std _ (List.mem_toFinset.mp hs1.2.2.2.1))
        (hcop _ (List.mem_toFinset.mp hs1.2.2.1) _ (List.mem_toFinset.mp hs1.2.2.2.1))
    have hinf_lt : Module.finrank 𝔽 (P₁ ⊓ P₂ : Submodule 𝔽 (Fin (r + 1) → 𝔽)) < 2 := by
      have hne_inf : P₁ ⊓ P₂ ≠ P₁ := by
        intro hEq
        have hle12 : P₁ ≤ P₂ := inf_eq_left.mp hEq
        have hEq12 : P₁ = P₂ := Submodule.eq_of_le_of_finrank_eq hle12 (by omega)
        exact hs1.2.2.2.2.2.2 hEq12
      have hlt_sub : P₁ ⊓ P₂ < P₁ := lt_of_le_of_ne inf_le_left hne_inf
      have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sub
      omega
    by_contra hne_ℓ
    have hstd1 : IsStandardForm ℓ₁ := (hC_fin ℓ₁ (Finset.mem_sdiff.mp h1).1).1
    have hstd2 : IsStandardForm ℓ₂ := (hC_fin ℓ₂ (Finset.mem_sdiff.mp h2).1).1
    have hspan_le : Submodule.span 𝔽 ({ℓ₁, ℓ₂} : Set (Fin (r + 1) → 𝔽)) ≤ P₁ ⊓ P₂ := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact ⟨hs1.2.2.2.2.1, hs1.2.2.2.2.2.1⟩
      · exact ⟨hs2.2.2.2.2.1, hs2.2.2.2.2.2.1⟩
    have hdim2 : Module.finrank 𝔽 (Submodule.span 𝔽 ({ℓ₁, ℓ₂} : Set (Fin (r + 1) → 𝔽))) = 2 :=
      standard_pair_finrank_eq_two hstd1 hstd2 hne_ℓ
    have hle := Submodule.finrank_mono hspan_le
    omega
  have hspur_card : C_spur.card ≤ M ^ 4 := by
    have h1 := Finset.card_le_card_of_injOn phi hphi_maps hphi_inj
    have hS0_le : S₀.card ≤ M := le_trans (List.toFinset_card_le _) T₀.factors_len_le
    have hS1_le : S₁.card ≤ M := le_trans (List.toFinset_card_le _) T₁.factors_len_le
    have htar : target.card = S₀.card * S₁.card * (S₀.card * S₁.card) := by
      simp [target, Finset.card_product]
    have hmul : S₀.card * S₁.card * (S₀.card * S₁.card) ≤ M ^ 4 := by
      have hprod : S₀.card * S₁.card ≤ M * M := Nat.mul_le_mul hS0_le hS1_le
      calc S₀.card * S₁.card * (S₀.card * S₁.card)
          ≤ (M * M) * (M * M) := Nat.mul_le_mul hprod hprod
        _ = M ^ 4 := by ring
    omega
  have hunion_card : (S₀ ∪ S₁).card ≤ 2 * M := by
    have h1 := Finset.card_union_le S₀ S₁
    have hS0_le : S₀.card ≤ M := le_trans (List.toFinset_card_le _) T₀.factors_len_le
    have hS1_le : S₁.card ≤ M := le_trans (List.toFinset_card_le _) T₁.factors_len_le
    omega
  have hsplit_card : C_fin.card ≤ C_spur.card + (S₀ ∪ S₁).card := by
    have hsub : C_fin ⊆ C_spur ∪ (S₀ ∪ S₁) := by
      intro x hx
      by_cases h : x ∈ S₀ ∪ S₁
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  omega

end BrillEquationsAndCandidates

/-! ## Section 3: Quantitative SG (`App. B`), Easy/Medium Cases (`§3.2–§3.3`), & Reconstructor (`App. C`) -/

section QuantitativeSGAndReconstruction

variable {𝔽 : Type*} [Field 𝔽]

/-! ### Quantitative Sylvester–Gallai (`Appendix B`, `Corollary B.5`, `Lemma B.6`) -/

/-- **Elementary `k`-Flat (*Sinha Appendix B, Definition B.3*):**
Given a finite configuration `S` and an independent `k`-subset `K ⊆ S`, a point `t ∈ S` forms an
**elementary flat** with `K` if `t ∉ affineFlat K` and the flat spanned by `K ∪ {t}` meets `S`
exclusively in `K ∪ {t}`. -/
def IsElementaryFlat {r : Nat} (S : Set (Fin (r + 1) → 𝔽))
    (K : Finset (Fin (r + 1) → 𝔽)) (t : Fin (r + 1) → 𝔽) : Prop :=
  t ∈ S ∧
  t ∉ affineFlat (𝔽 := 𝔽) (K : Set (Fin (r + 1) → 𝔽)) ∧
  affineFlat (𝔽 := 𝔽) (insert t (K : Set (Fin (r + 1) → 𝔽))) ∩ S =
    insert t (K : Set (Fin (r + 1) → 𝔽))

/-- **`δ`-`SG_k` Configuration (*Sinha Appendix B, Definition B.4*):**
A finite set `S` of standard vectors is a `δ`-`SG_k` configuration if for every `k`-element
linearly independent subset `K ⊆ S`, strictly fewer than `(1 - δ) · |S|` points `t ∈ S` form an
elementary flat with `K`. -/
def IsDeltaSGk {r : Nat} (δ : ℚ) (k : Nat) (S : Finset (Fin (r + 1) → 𝔽)) : Prop :=
  ∀ K : Finset (Fin (r + 1) → 𝔽), K ⊆ S → K.card = k →
    LinearIndependent 𝔽 (fun x : K => (x : Fin (r + 1) → 𝔽)) →
    ∀ E : Finset (Fin (r + 1) → 𝔽),
      (∀ t ∈ E, t ∈ S ∧ IsElementaryFlat (𝔽 := 𝔽) (S : Set (Fin (r + 1) → 𝔽)) K t) →
      (E.card : ℚ) < (1 - δ) * (S.card : ℚ)

/-- **Quantitative Sylvester–Gallai Dimension Bound (*Dvir–Saraf–Wigderson '14*,
`10.1017/fms.2014.2`, cited in *Sinha Theorem B.4*):**
Every finite `δ`-`SG_k` configuration of standard vectors over `𝔽` has linear span dimension
`≤ C_k`. Parameterized explicitly to strictly deduct the upstream `DSW '14` quantitative
Sylvester–Gallai bound (`13 / δ` for `k = 1`, `C_k(δ)` for general `k`). -/
def QuantSGkBound (𝔽 : Type*) [Field 𝔽] (δ : ℚ) (k Ck : Nat) : Prop :=
  ∀ {r : Nat} (S : Finset (Fin (r + 1) → 𝔽)),
    (∀ s ∈ S, IsStandardForm s) →
    IsDeltaSGk (𝔽 := 𝔽) δ k S →
    Module.finrank 𝔽 (Submodule.span 𝔽 (S : Set (Fin (r + 1) → 𝔽))) ≤ Ck

/-- **Sinha (2016) *Corollary B.5* — Elementary `k`-Flats in High-Dimensional Configurations
(`sinha16_corB_5_elementary_flats`):**
Assuming `QuantSGkBound 𝔽 δ k Ck`, any finite configuration `S` of standard vectors with
`dim(span S) > Ck` is NOT `δ`-`SG_k`: there exist a linearly independent `k`-subset `K ⊆ S` and
a subset `E ⊆ S` of at least `(1 - δ) · |S|` points `t ∈ S` each forming an elementary flat
`affineFlat (insert t K) ∩ S = insert t K` with `K`. -/
theorem sinha16_corB_5_elementary_flats {r k Ck : Nat} {δ : ℚ}
    (hSG : QuantSGkBound 𝔽 δ k Ck)
    (S : Finset (Fin (r + 1) → 𝔽))
    (hS_std : ∀ s ∈ S, IsStandardForm s)
    (hdim : Ck < Module.finrank 𝔽 (Submodule.span 𝔽 (S : Set (Fin (r + 1) → 𝔽)))) :
    ∃ K : Finset (Fin (r + 1) → 𝔽), K ⊆ S ∧ K.card = k ∧
      LinearIndependent 𝔽 (fun x : K => (x : Fin (r + 1) → 𝔽)) ∧
      ∃ E : Finset (Fin (r + 1) → 𝔽),
        (∀ t ∈ E, t ∈ S ∧ IsElementaryFlat (𝔽 := 𝔽) (S : Set (Fin (r + 1) → 𝔽)) K t) ∧
        (1 - δ) * (S.card : ℚ) ≤ (E.card : ℚ) := by
  have hnot : ¬ IsDeltaSGk (𝔽 := 𝔽) δ k S := by
    intro h
    have hle := hSG S hS_std h
    omega
  unfold IsDeltaSGk at hnot
  push Not at hnot
  rcases hnot with ⟨K, hKS, hKcard, hKli, E, hE, hEcard⟩
  exact ⟨K, hKS, hKcard, hKli, E, hE, hEcard⟩

/-- Helper for *Lemma B.6* Case 1 (`|X| ≤ |Y| ≤ c |X|`): given disjoint finite sets `X, Y` of
standard vectors with `dim(Y) > C1`, `|X| ≤ |Y| ≤ c |X|`, and `0 < c < (1 - δ) / δ` (`0 < δ < 1/2`),
there exist `x ∈ X` and `y ∈ Y` such that `affineFlat {x, y} ∩ (X ∪ Y) = {x, y}`. -/
private theorem lemB6_case1_core [DecidableEq 𝔽] {r C1 : Nat} {δ c : ℚ}
    (hδ_pos : 0 < δ) (hδ_half : δ < 1 / 2)
    (hc_pos : 0 < c) (hc_lt : c < (1 - δ) / δ)
    (hSG1 : QuantSGkBound 𝔽 δ 1 C1)
    (X Y : Finset (Fin (r + 1) → 𝔽))
    (hdisj : Disjoint X Y)
    (hX_std : ∀ x ∈ X, IsStandardForm x)
    (hY_std : ∀ y ∈ Y, IsStandardForm y)
    (hdimY : C1 < Module.finrank 𝔽 (Submodule.span 𝔽 (Y : Set (Fin (r + 1) → 𝔽))))
    (hXY_le : X.card ≤ Y.card)
    (hYX_le : (Y.card : ℚ) ≤ c * (X.card : ℚ)) :
    ∃ x ∈ X, ∃ y ∈ Y,
      affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
        ((X : Set (Fin (r + 1) → 𝔽)) ∪ (Y : Set (Fin (r + 1) → 𝔽))) = {x, y} := by
  have hY_pos : 0 < Y.card := by
    by_contra h0
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hY0, Finset.coe_empty, Submodule.span_empty, finrank_bot] at hdimY
    omega
  have hX_pos : 0 < X.card := by
    by_contra h0
    have hX0 : X.card = 0 := by omega
    rw [hX0] at hYX_le
    simp only [Nat.cast_zero, mul_zero] at hYX_le
    have hYq : (0 : ℚ) < (Y.card : ℚ) := Nat.cast_pos.mpr hY_pos
    linarith
  let S : Finset (Fin (r + 1) → 𝔽) := X ∪ Y
  have hS_std : ∀ s ∈ S, IsStandardForm s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact hX_std s h
    · exact hY_std s h
  have hdimS : C1 < Module.finrank 𝔽 (Submodule.span 𝔽 (S : Set (Fin (r + 1) → 𝔽))) := by
    have hsub : Submodule.span 𝔽 (Y : Set (Fin (r + 1) → 𝔽)) ≤
        Submodule.span 𝔽 (S : Set (Fin (r + 1) → 𝔽)) :=
      Submodule.span_mono (by intro y hy; exact Finset.mem_union_right X hy)
    have hle := Submodule.finrank_mono hsub
    omega
  rcases sinha16_corB_5_elementary_flats hSG1 S hS_std hdimS with
    ⟨K, hKS, hKcard, _, E, hE, hEcard⟩
  rcases Finset.card_eq_one.mp hKcard with ⟨s₁, rfl⟩
  have hs₁_S : s₁ ∈ S := hKS (Finset.mem_singleton_self s₁)
  have hS_card : S.card = X.card + Y.card := Finset.card_union_of_disjoint hdisj
  have hEcard' : (1 - δ) * ((X.card : ℚ) + (Y.card : ℚ)) ≤ (E.card : ℚ) := by
    rw [hS_card, Nat.cast_add] at hEcard
    exact hEcard
  rcases Finset.mem_union.mp hs₁_S with hs₁X | hs₁Y
  · -- Subcase `s₁ ∈ X`: `E` cannot be contained in `X` since `|E| ≥ 2(1 - δ)|X| > |X|`.
    have hnot_subX : ¬ E ⊆ X := by
      intro hEX
      have hle : (E.card : ℚ) ≤ (X.card : ℚ) := Nat.cast_le.mpr (Finset.card_le_card hEX)
      have hXq : (0 : ℚ) < (X.card : ℚ) := Nat.cast_pos.mpr hX_pos
      have hXYq : (X.card : ℚ) ≤ (Y.card : ℚ) := Nat.cast_le.mpr hXY_le
      nlinarith
    rw [Finset.not_subset] at hnot_subX
    rcases hnot_subX with ⟨t, htE, ht_notX⟩
    have htS : t ∈ S := (hE t htE).1
    have htY : t ∈ Y := (Finset.mem_union.mp htS).resolve_left ht_notX
    have helem := (hE t htE).2.2.2
    refine ⟨s₁, hs₁X, t, htY, ?_⟩
    have hpair : ({s₁, t} : Set (Fin (r + 1) → 𝔽)) =
        insert t (({s₁} : Finset (Fin (r + 1) → 𝔽)) : Set (Fin (r + 1) → 𝔽)) := by
      ext z; simp [or_comm]
    rw [hpair, ← Finset.coe_union]
    exact helem
  · -- Subcase `s₁ ∈ Y`: `E` cannot be contained in `Y` since `|E| ≥ (1 - δ)(1 + 1/c)|Y| > |Y|`.
    have hnot_subY : ¬ E ⊆ Y := by
      intro hEY
      have hle : (E.card : ℚ) ≤ (Y.card : ℚ) := Nat.cast_le.mpr (Finset.card_le_card hEY)
      have hYq : (0 : ℚ) < (Y.card : ℚ) := Nat.cast_pos.mpr hY_pos
      have hXq : (0 : ℚ) < (X.card : ℚ) := Nat.cast_pos.mpr hX_pos
      have hcd : c * δ < 1 - δ := (lt_div_iff₀ hδ_pos).mp hc_lt
      -- Multiply `hEcard'` by `c > 0` and substitute `c * X.card ≥ Y.card`:
      have h1 : (1 - δ) * (c * (X.card : ℚ) + c * (Y.card : ℚ)) ≤ c * (E.card : ℚ) := by
        nlinarith
      have h2 : (1 - δ) * ((Y.card : ℚ) + c * (Y.card : ℚ)) ≤ c * (Y.card : ℚ) := by
        nlinarith
      have h3 : ((1 - δ) - c * δ) * (Y.card : ℚ) ≤ 0 := by linarith
      nlinarith
    rw [Finset.not_subset] at hnot_subY
    rcases hnot_subY with ⟨t, htE, ht_notY⟩
    have htS : t ∈ S := (hE t htE).1
    have htX : t ∈ X := (Finset.mem_union.mp htS).resolve_right ht_notY
    have helem := (hE t htE).2.2.2
    refine ⟨t, htX, s₁, hs₁Y, ?_⟩
    have hpair : ({t, s₁} : Set (Fin (r + 1) → 𝔽)) =
        insert t (({s₁} : Finset (Fin (r + 1) → 𝔽)) : Set (Fin (r + 1) → 𝔽)) := by
      ext z; simp
    rw [hpair, ← Finset.coe_union]
    exact helem

/-- **Sinha (2016) *Lemma B.6* — Bichromatic Semi-Ordinary Line
(`sinha16_lemB_6_bichromatic_semi_ordinary`):**
Given `QuantSGkBound 𝔽 δ 1 C1` with `0 < δ < 1/2`, disjoint finite sets `X, Y` of standard
linear forms with `dim(span Y) > C1` and `|Y| ≤ c |X|` (`0 < c < (1 - δ) / δ`), there exist
`x ∈ X` and `y ∈ Y` such that the affine line `L = affineFlat {x, y}` meets `Y` in **exclusively**
the single point `{y}` (`|L ∩ Y| = 1`) and meets `X` in at least one point (`x ∈ L ∩ X`). -/
theorem sinha16_lemB_6_bichromatic_semi_ordinary {r C1 : Nat} {δ c : ℚ}
    (hδ_pos : 0 < δ) (hδ_half : δ < 1 / 2)
    (hc_pos : 0 < c) (hc_lt : c < (1 - δ) / δ)
    (hSG1 : QuantSGkBound 𝔽 δ 1 C1)
    (X Y : Finset (Fin (r + 1) → 𝔽))
    (hdisj : Disjoint X Y)
    (hX_std : ∀ x ∈ X, IsStandardForm x)
    (hY_std : ∀ y ∈ Y, IsStandardForm y)
    (hdimY : C1 < Module.finrank 𝔽 (Submodule.span 𝔽 (Y : Set (Fin (r + 1) → 𝔽))))
    (hYX_le : (Y.card : ℚ) ≤ c * (X.card : ℚ)) :
    ∃ x ∈ X, ∃ y ∈ Y,
      affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
        (Y : Set (Fin (r + 1) → 𝔽)) = {y} ∧
      x ∈ affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
        (X : Set (Fin (r + 1) → 𝔽)) := by
  classical
  have hfinish : ∀ {X₁ : Finset (Fin (r + 1) → 𝔽)}, X₁ ⊆ X →
      ∀ {x y : Fin (r + 1) → 𝔽}, x ∈ X₁ → y ∈ Y →
      affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
        ((X₁ : Set (Fin (r + 1) → 𝔽)) ∪ (Y : Set (Fin (r + 1) → 𝔽))) = {x, y} →
      affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
        (Y : Set (Fin (r + 1) → 𝔽)) = {y} ∧
      x ∈ affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
        (X : Set (Fin (r + 1) → 𝔽)) := by
    intro X₁ hX₁X x y hxX₁ hyY helem
    have hxX : x ∈ X := hX₁X hxX₁
    have hx_notY : x ∉ Y := Finset.disjoint_left.mp hdisj hxX
    constructor
    · ext z
      constructor
      · rintro ⟨hzL, hzY⟩
        have hz_in : z ∈ affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
            ((X₁ : Set (Fin (r + 1) → 𝔽)) ∪ (Y : Set (Fin (r + 1) → 𝔽))) :=
          ⟨hzL, Or.inr hzY⟩
        rw [helem] at hz_in
        rcases hz_in with rfl | rfl
        · exact absurd (Finset.mem_coe.mp hzY) hx_notY
        · exact Set.mem_singleton z
      · rintro rfl
        exact ⟨subset_affineFlat (Set.mem_insert_of_mem x (Set.mem_singleton _)),
          Finset.mem_coe.mpr hyY⟩
    · exact ⟨subset_affineFlat (Set.mem_insert x {y}), Finset.mem_coe.mpr hxX⟩
  by_cases hXY : X.card ≤ Y.card
  · -- Case 1: `|X| ≤ |Y| ≤ c |X|`.
    rcases lemB6_case1_core hδ_pos hδ_half hc_pos hc_lt hSG1 X Y hdisj hX_std hY_std hdimY hXY
      hYX_le with ⟨x, hx, y, hy, helem⟩
    exact ⟨x, hx, y, hy, hfinish (Finset.Subset.refl X) hx hy helem⟩
  · -- Case 2: `|Y| < |X|`; pick `X₁ ⊆ X` with `|X₁| = |Y|` and apply Case 1 with `c' = 1`.
    have hle : Y.card ≤ X.card := by omega
    rcases Finset.exists_subset_card_eq hle with ⟨X₁, hX₁X, hX₁_card⟩
    have hdisj₁ : Disjoint X₁ Y := Disjoint.mono_left hX₁X hdisj
    have hX₁_std : ∀ x ∈ X₁, IsStandardForm x := fun x hx => hX_std x (hX₁X hx)
    have h1_lt : (1 : ℚ) < (1 - δ) / δ := by
      rw [lt_div_iff₀ hδ_pos]; linarith
    rcases lemB6_case1_core hδ_pos hδ_half (by norm_num : (0 : ℚ) < 1) h1_lt hSG1 X₁ Y hdisj₁
      hX₁_std hY_std hdimY (by omega) (by rw [hX₁_card]; linarith) with ⟨x, hx, y, hy, helem⟩
    exact ⟨x, hX₁X hx, y, hy, hfinish hX₁X hx hy helem⟩

/-! ### Easy Case (`Claim 3.3`) & Medium Case (`Claim 3.4`) -/

/-- **Sinha (2016) *Claim 3.4* — Medium Case (`sinha16_claim3_4_medium_case`):**
If `T₀, T₁` are nonzero coprime product gates (`∀ u ∈ T₀.factors, ∀ v ∈ T₁.factors, ∀ c, u ≠ c • v`)
and `T₁` has at least two dimensions outside `span(L(T₀))` — i.e., there exist `u₁, u₂ ∈ T₁.factors`
with `dim(span(L(T₀))) + 2 ≤ dim(span({u₁, u₂} ∪ L(T₀)))` — then **`evalGate T₀ + evalGate T₁` has
NO non-zero linear factors whatsoever** (`∀ ℓ ≠ 0, ¬ (linForm ℓ ∣ evalGate T₀ + evalGate T₁)`).
Consequently all linear factors of `f = G · (T₀ + T₁)` come solely from the gcd `G`. -/
theorem sinha16_claim3_4_medium_case {n M : Nat}
    (T₀ T₁ : ProdGate 𝔽 n M)
    (hT0_ne : T₀.coeff ≠ 0) (hT1_ne : T₁.coeff ≠ 0)
    (hcop : ∀ u ∈ T₀.factors, ∀ v ∈ T₁.factors, ∀ c : 𝔽, u ≠ c • v)
    (u₁ u₂ : Fin n → 𝔽) (hu₁ : u₁ ∈ T₁.factors) (hu₂ : u₂ ∈ T₁.factors)
    (hdim2 : Module.finrank 𝔽 (Submodule.span 𝔽 {w | w ∈ T₀.factors}) + 2 ≤
      Module.finrank 𝔽 (Submodule.span 𝔽 ({u₁, u₂} ∪ {w | w ∈ T₀.factors}))) :
    ∀ ℓ : Fin n → 𝔽, ℓ ≠ 0 → ¬ (linForm ℓ ∣ evalGate T₀ + evalGate T₁) := by
  intro ℓ hℓ hdvd
  let W : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 {ℓ}
  have hmod0 : evalModSpan W (evalGate T₀ + evalGate T₁) = 0 :=
    (linForm_dvd_iff_evalModSpan_eq_zero ℓ _).mp hdvd
  have hT0_not_dvd : ¬ (linForm ℓ ∣ evalGate T₀) := by
    intro h0
    have h1 : linForm ℓ ∣ evalGate T₁ := by
      have hsub : evalGate T₁ = (evalGate T₀ + evalGate T₁) - evalGate T₀ := by ring
      rw [hsub]
      exact dvd_sub hdvd h0
    rcases (linForm_dvd_evalGate_iff hℓ hT0_ne).mp h0 with ⟨u, hu, c₀, hc₀, huc₀⟩
    rcases (linForm_dvd_evalGate_iff hℓ hT1_ne).mp h1 with ⟨v, hv, c₁, hc₁, hvc₁⟩
    apply hcop u hu v hv (c₀ * c₁⁻¹)
    rw [← huc₀, ← hvc₁, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]
  have hT1_not_dvd : ¬ (linForm ℓ ∣ evalGate T₁) := by
    intro h1
    have h0 : linForm ℓ ∣ evalGate T₀ := by
      have hsub : evalGate T₀ = (evalGate T₀ + evalGate T₁) - evalGate T₁ := by ring
      rw [hsub]
      exact dvd_sub hdvd h1
    exact hT0_not_dvd h0
  have hT0_mod_ne : evalModSpan W (evalGate T₀) ≠ 0 := by
    intro h0; exact hT0_not_dvd ((linForm_dvd_iff_evalModSpan_eq_zero ℓ _).mpr h0)
  have hT1_mod_ne : evalModSpan W (evalGate T₁) ≠ 0 := by
    intro h0; exact hT1_not_dvd ((linForm_dvd_iff_evalModSpan_eq_zero ℓ _).mpr h0)
  have hmod_eq : evalModSpan W (evalGate T₀) = evalModSpan W (evalGate (negGate T₁)) := by
    rw [map_add] at hmod0
    rw [evalGate_negGate, map_neg]
    exact eq_neg_of_add_eq_zero_left hmod0
  -- Apply `SS11IdealMatchingCore.idealMatching_of_evalModSpan_eq` modulo `W = span {ℓ}`!
  have hT0_notW : ∀ v ∈ T₀.factors, v ∉ W := fun v hv hmem =>
    hT0_mod_ne ((evalModSpan_evalGate_eq_zero_iff W T₀).mpr (Or.inr ⟨v, hv, hmem⟩))
  have hT1_notW : ∀ v ∈ T₁.factors, v ∉ W := fun v hv hmem =>
    hT1_mod_ne ((evalModSpan_evalGate_eq_zero_iff W T₁).mpr (Or.inr ⟨v, hv, hmem⟩))
  have hmatch : IdealMatching W T₀.factors T₁.factors := by
    have h1 : evalModSpan W (MvPolynomial.C T₀.coeff * (T₀.factors.map linForm).prod) =
        evalModSpan W (MvPolynomial.C (-T₁.coeff) * (T₁.factors.map linForm).prod) := hmod_eq
    exact idealMatching_of_evalModSpan_eq W hT0_ne (neg_ne_zero.mpr hT1_ne) hT0_notW hT1_notW h1
  -- Extract matched partners `w₁, w₂ ∈ T₀.factors` for `u₁, u₂ ∈ T₁.factors` modulo `W`.
  let U₀ : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 {w | w ∈ T₀.factors}
  have hmem_sup : ∀ u ∈ T₁.factors, u ∈ W ⊔ U₀ := by
    intro u hu
    have hpos : 0 < multMod W T₁.factors u :=
      (multMod_pos_iff W T₁.factors u).mpr ⟨u, hu, matchMod_refl W u⟩
    have hEq := multMod_eq_of_idealMatching hmatch u
    rw [← hEq] at hpos
    rcases (multMod_pos_iff W T₀.factors u).mp hpos with ⟨w, hw, hmuw⟩
    rcases matchMod_symm hmuw with ⟨c, _, hcw⟩
    have hu_eq : u = (u - c • w) + c • w := by abel
    rw [hu_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hcw)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span hw)))
  have hsub : Submodule.span 𝔽 ({u₁, u₂} ∪ {w | w ∈ T₀.factors}) ≤ W ⊔ U₀ := by
    rw [Submodule.span_le]
    rintro x (hx12 | hx0)
    · rcases hx12 with rfl | rfl
      · exact hmem_sup _ hu₁
      · exact hmem_sup _ hu₂
    · exact Submodule.mem_sup_right (Submodule.subset_span hx0)
  have hdim_sup : Module.finrank 𝔽 (↥(W ⊔ U₀)) ≤ Module.finrank 𝔽 (↥U₀) + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W U₀
    have hW1 : Module.finrank 𝔽 W = 1 := finrank_span_singleton hℓ
    omega
  have hle : Module.finrank 𝔽 (Submodule.span 𝔽 ({u₁, u₂} ∪ {w | w ∈ T₀.factors})) ≤
      Module.finrank 𝔽 (↥(W ⊔ U₀)) := Submodule.finrank_mono hsub
  have hU0_eq : Module.finrank 𝔽 (↥U₀) =
      Module.finrank 𝔽 (Submodule.span 𝔽 {w | w ∈ T₀.factors}) := rfl
  omega

/-- **Sinha (2016) *Claim 3.3* — Easy Case Projection Uniqueness (`sinha16_claim3_3_easy_case`):**
In the Easy Case `f = K₀ · U₀ + K₁ · U₁`, suppose a linear form `ℓ₁ ∈ U₁.factors` lies outside
`span(U₀.factors)`, `W' : Submodule 𝔽 (Fin n → 𝔽)` is a complementary hyperplane to
`W = span {ℓ₁}` containing `span(U₀.factors)` (`IsCompl W W'`), and `evalModSpan W (evalGate K₀) ≠ 0`
(after dividing out any shared power `ℓ₁^t ‖ f, K₀`). Then:
1. `evalModSpan W (evalGate K₀ * evalGate U₀ + evalGate K₁ * evalGate U₁) =
   evalModSpan W (evalGate K₀) * evalModSpan W (evalGate U₀)`;
2. Any candidate `U₀'` supported in `subalgebraOfSubspace W'` whose `W`-projection satisfies
   `evalModSpan W (evalGate K₀) * evalModSpan W U₀' = evalModSpan W f` equals `evalGate U₀`
   **identically**, hence uniquely recovering BOTH gates `K₀ · U₀` and `K₁ · U₁ = f - K₀ · U₀`! -/
theorem sinha16_claim3_3_easy_case {n M : Nat}
    (K₀ U₀ K₁ U₁ : ProdGate 𝔽 n M)
    (ℓ₁ : Fin n → 𝔽) (hℓ₁ : ℓ₁ ∈ U₁.factors)
    (W' : Submodule 𝔽 (Fin n → 𝔽))
    (hcompl : IsCompl (Submodule.span 𝔽 {ℓ₁}) W')
    (hU0_sub : ∀ u ∈ U₀.factors, u ∈ W')
    (hK0_mod : evalModSpan (Submodule.span 𝔽 {ℓ₁}) (evalGate K₀) ≠ 0) :
    evalModSpan (Submodule.span 𝔽 {ℓ₁}) (evalGate K₀ * evalGate U₀ + evalGate K₁ * evalGate U₁) =
      evalModSpan (Submodule.span 𝔽 {ℓ₁}) (evalGate K₀) *
        evalModSpan (Submodule.span 𝔽 {ℓ₁}) (evalGate U₀) ∧
    (∀ U₀' : MvPolynomial (Fin n) 𝔽,
      U₀' ∈ subalgebraOfSubspace W' →
      evalModSpan (Submodule.span 𝔽 {ℓ₁}) (evalGate K₀) *
        evalModSpan (Submodule.span 𝔽 {ℓ₁}) U₀' =
        evalModSpan (Submodule.span 𝔽 {ℓ₁})
          (evalGate K₀ * evalGate U₀ + evalGate K₁ * evalGate U₁) →
      U₀' = evalGate U₀ ∧
        (evalGate K₀ * evalGate U₀ + evalGate K₁ * evalGate U₁) - evalGate K₀ * U₀' =
          evalGate K₁ * evalGate U₁) := by
  set W := Submodule.span 𝔽 {ℓ₁}
  set f := evalGate K₀ * evalGate U₀ + evalGate K₁ * evalGate U₁
  have hU1_zero : evalModSpan W (evalGate U₁) = 0 :=
    (evalModSpan_evalGate_eq_zero_iff W U₁).mpr (Or.inr ⟨ℓ₁, hℓ₁, Submodule.subset_span rfl⟩)
  have hf_mod : evalModSpan W f = evalModSpan W (evalGate K₀) * evalModSpan W (evalGate U₀) := by
    dsimp only [f]
    rw [map_add, map_mul, map_mul, hU1_zero, mul_zero, add_zero]
  refine ⟨hf_mod, ?_⟩
  intro U₀' hU₀'_mem hmod_eq
  rw [hf_mod] at hmod_eq
  have hmod_U0 : evalModSpan W U₀' = evalModSpan W (evalGate U₀) :=
    mul_left_cancel₀ hK0_mod hmod_eq
  have hU0_mem : evalGate U₀ ∈ subalgebraOfSubspace W' :=
    evalGate_mem_subalgebraOfSubspace hU0_sub
  have hdiff0 : U₀' - evalGate U₀ = 0 :=
    evalModSpan_injective_on_subalgebra W W' hcompl.inf_eq_bot
      (Subalgebra.sub_mem _ hU₀'_mem hU0_mem)
      (by rw [map_sub, hmod_U0, sub_self])
  have hU0_eq : U₀' = evalGate U₀ := sub_eq_zero.mp hdiff0
  refine ⟨hU0_eq, ?_⟩
  rw [hU0_eq]
  ring

/-! ### Appendix C — Gluing Linear Forms & Reconstructor (`Lemma C.1`, `Corollary C.2`, `Claims C.4–C.5`) -/

/-- Projection `π_{W₀'}` on the partitioned basis `Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂` keeping the
`S₁ ⊕ S₂` coordinates and zeroing `S₀` (*Sinha Appendix C*). -/
def projW0' {n₀ n₁ n₂ : Nat} (v : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) :
    Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽
  | Sum.inl _ => 0
  | Sum.inr x => v (Sum.inr x)

/-- Projection `π_{W₁'}` on the partitioned basis `Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂` keeping the
`S₀ ⊕ S₂` coordinates and zeroing `S₁` (*Sinha Appendix C*). -/
def projW1' {n₀ n₁ n₂ : Nat} (v : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) :
    Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽
  | Sum.inl i => v (Sum.inl i)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr k) => v (Sum.inr (Sum.inr k))

/-- Projection `π_{W₂}` on the partitioned basis `Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂` keeping ONLY the
`S₂` coordinates and zeroing `S₀ ⊕ S₁` (*Sinha Appendix C*). -/
def projW2 {n₀ n₁ n₂ : Nat} (v : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) :
    Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr k) => v (Sum.inr (Sum.inr k))

/-- Gluing operator reconstructing a normalized linear form from rescaled projections `L₀, L₁`
anchored at a pivot coordinate `j : Fin n₂` (*Sinha Appendix C, Lemma C.1*). -/
def glueLinForm {n₀ n₁ n₂ : Nat} (j : Fin n₂)
    (L₀ L₁ : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽
  | Sum.inl i => (L₁ (Sum.inr (Sum.inr j)))⁻¹ * L₁ (Sum.inl i)
  | Sum.inr (Sum.inl a) => (L₀ (Sum.inr (Sum.inr j)))⁻¹ * L₀ (Sum.inr (Sum.inl a))
  | Sum.inr (Sum.inr k) => (L₀ (Sum.inr (Sum.inr j)))⁻¹ * L₀ (Sum.inr (Sum.inr k))

/-- `projW2` is linear in scalar multiplication and factors through both `projW0'` and `projW1'`. -/
private theorem projW2_smul {n₀ n₁ n₂ : Nat} (c : 𝔽) (v : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) :
    projW2 (c • v) = c • projW2 v := by
  funext x
  rcases x with i | (a | k) <;> simp [projW2]

/-- `projW2 (projW0' v) = projW2 v`. -/
private theorem projW2_projW0' {n₀ n₁ n₂ : Nat} (v : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) :
    projW2 (projW0' v) = projW2 v := by
  funext x
  rcases x with i | (a | k) <;> simp [projW2, projW0']

/-- `projW2 (projW1' v) = projW2 v`. -/
private theorem projW2_projW1' {n₀ n₁ n₂ : Nat} (v : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) :
    projW2 (projW1' v) = projW2 v := by
  funext x
  rcases x with i | (a | k) <;> simp [projW2, projW1']

/-- **Sinha (2016) *Lemma C.1* — Gluing a Linear Form from Two Overlapping Projections
(`sinha16_lemC_1_gluing_linear_form`):**
Suppose `L : (Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂) → 𝔽` has non-zero `W₂`-projection (`projW2 L ≠ 0`), and
`L₀ = β₀ • projW0' L`, `L₁ = β₁ • projW1' L` for nonzero scalars `β₀, β₁ : 𝔽`. Then:
1. **Explicit Construction:** There exists a pivot `j : Fin n₂` with `L (inr (inr j)) ≠ 0` such
   that **`glueLinForm j L₀ L₁ = (L (inr (inr j)))⁻¹ • L`** identically!
2. **Uniqueness up to Non-Zero Scalar:** Any `L'` whose `W₀'`- and `W₁'`-projections are nonzero
   scalar multiples of `L₀` and `L₁` satisfies **`∃ γ ≠ 0, L' = γ • L`**! -/
theorem sinha16_lemC_1_gluing_linear_form {n₀ n₁ n₂ : Nat}
    (L L₀ L₁ : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽)
    (hW2 : projW2 L ≠ 0)
    (β₀ β₁ : 𝔽) (hβ₀ : β₀ ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hL₀ : L₀ = β₀ • projW0' L) (hL₁ : L₁ = β₁ • projW1' L) :
    (∃ j : Fin n₂, L (Sum.inr (Sum.inr j)) ≠ 0 ∧
      glueLinForm j L₀ L₁ = (L (Sum.inr (Sum.inr j)))⁻¹ • L) ∧
    (∀ L' : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽,
      ∀ α₀ α₁ : 𝔽, α₀ ≠ 0 → α₁ ≠ 0 →
      L₀ = α₀ • projW0' L' → L₁ = α₁ • projW1' L' →
      ∃ γ : 𝔽, γ ≠ 0 ∧ L' = γ • L) := by
  have hex_j : ∃ j : Fin n₂, L (Sum.inr (Sum.inr j)) ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hW2
    funext x
    rcases x with i | (a | k)
    · rfl
    · rfl
    · exact h0 k
  constructor
  · rcases hex_j with ⟨j, hj⟩
    refine ⟨j, hj, ?_⟩
    funext x
    rcases x with i | (a | k)
    · simp only [glueLinForm, hL₁, Pi.smul_apply, smul_eq_mul, projW1']
      field_simp [hβ₁, hj]
    · simp only [glueLinForm, hL₀, Pi.smul_apply, smul_eq_mul, projW0']
      field_simp [hβ₀, hj]
    · simp only [glueLinForm, hL₀, Pi.smul_apply, smul_eq_mul, projW0']
      field_simp [hβ₀, hj]
  · intro L' α₀ α₁ hα₀ hα₁ hL'₀ hL'₁
    rcases hex_j with ⟨j, hj⟩
    -- Compare the pivot coordinate `Sum.inr (Sum.inr j)` in `L₀` and `L₁`:
    have hpiv0 : β₀ * L (Sum.inr (Sum.inr j)) = α₀ * L' (Sum.inr (Sum.inr j)) := by
      have h := congrFun (hL₀.symm.trans hL'₀) (Sum.inr (Sum.inr j))
      simpa [projW0'] using h
    have hpiv1 : β₁ * L (Sum.inr (Sum.inr j)) = α₁ * L' (Sum.inr (Sum.inr j)) := by
      have h := congrFun (hL₁.symm.trans hL'₁) (Sum.inr (Sum.inr j))
      simpa [projW1'] using h
    have hratio : α₀⁻¹ * β₀ = α₁⁻¹ * β₁ := by
      have hLj' : L' (Sum.inr (Sum.inr j)) = (α₀⁻¹ * β₀) * L (Sum.inr (Sum.inr j)) := by
        calc L' (Sum.inr (Sum.inr j))
            = α₀⁻¹ * (α₀ * L' (Sum.inr (Sum.inr j))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hα₀, one_mul]
          _ = α₀⁻¹ * (β₀ * L (Sum.inr (Sum.inr j))) := by rw [hpiv0]
          _ = (α₀⁻¹ * β₀) * L (Sum.inr (Sum.inr j)) := by ring
      have hLj'1 : L' (Sum.inr (Sum.inr j)) = (α₁⁻¹ * β₁) * L (Sum.inr (Sum.inr j)) := by
        calc L' (Sum.inr (Sum.inr j))
            = α₁⁻¹ * (α₁ * L' (Sum.inr (Sum.inr j))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hα₁, one_mul]
          _ = α₁⁻¹ * (β₁ * L (Sum.inr (Sum.inr j))) := by rw [hpiv1]
          _ = (α₁⁻¹ * β₁) * L (Sum.inr (Sum.inr j)) := by ring
      exact mul_right_cancel₀ hj (hLj'.symm.trans hLj'1)
    refine ⟨α₀⁻¹ * β₀, mul_ne_zero (inv_ne_zero hα₀) hβ₀, ?_⟩
    funext x
    rcases x with i | (a | k)
    · have h := congrFun (hL₁.symm.trans hL'₁) (Sum.inl i)
      simp only [Pi.smul_apply, smul_eq_mul, projW1'] at h ⊢
      rw [hratio]
      calc L' (Sum.inl i) = α₁⁻¹ * (α₁ * L' (Sum.inl i)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα₁, one_mul]
        _ = α₁⁻¹ * (β₁ * L (Sum.inl i)) := by rw [h]
        _ = α₁⁻¹ * β₁ * L (Sum.inl i) := by ring
    · have h := congrFun (hL₀.symm.trans hL'₀) (Sum.inr (Sum.inl a))
      simp only [Pi.smul_apply, smul_eq_mul, projW0'] at h ⊢
      calc L' (Sum.inr (Sum.inl a)) = α₀⁻¹ * (α₀ * L' (Sum.inr (Sum.inl a))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα₀, one_mul]
        _ = α₀⁻¹ * (β₀ * L (Sum.inr (Sum.inl a))) := by rw [h]
        _ = α₀⁻¹ * β₀ * L (Sum.inr (Sum.inl a)) := by ring
    · have h := congrFun (hL₀.symm.trans hL'₀) (Sum.inr (Sum.inr k))
      simp only [Pi.smul_apply, smul_eq_mul, projW0'] at h ⊢
      calc L' (Sum.inr (Sum.inr k)) = α₀⁻¹ * (α₀ * L' (Sum.inr (Sum.inr k))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα₀, one_mul]
        _ = α₀⁻¹ * (β₀ * L (Sum.inr (Sum.inr k))) := by rw [h]
        _ = α₀⁻¹ * β₀ * L (Sum.inr (Sum.inr k)) := by ring

/-- **Sinha (2016) *Corollary C.2* — Gluing a Product Gate from Projections
(`sinha16_corC_2_gluing_prod_gate`):**
Given a list of linear forms `P_factors` all with non-zero `W₂`-projection whose `W₀'`-projections
all collapse to scalar multiples of a single form `p` (`∀ v ∈ P_factors, ∃ β₀ ≠ 0, p = β₀ • projW0' v`)
and whose `W₁'`-projections are given up to scalar as `d_factors`, any list `P'_factors` of the same
length matching the same `(p, d_factors)` projections is factor-by-factor proportional to `P_factors`
with nonzero scalars — so the reconstructed product polynomial is unique up to a nonzero scalar! -/
theorem sinha16_corC_2_gluing_prod_gate {n₀ n₁ n₂ : Nat} :
    ∀ (P_factors P'_factors d_factors : List (Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽))
      (p : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽)
      (hP : P_factors.length = d_factors.length)
      (hP' : P'_factors.length = d_factors.length),
      (∀ v ∈ P_factors, projW2 v ≠ 0) →
      (∀ v ∈ P_factors, ∃ β₀ : 𝔽, β₀ ≠ 0 ∧ p = β₀ • projW0' v) →
      (∀ v' ∈ P'_factors, ∃ α₀ : 𝔽, α₀ ≠ 0 ∧ p = α₀ • projW0' v') →
      (∀ (i : Nat) (hi : i < d_factors.length),
        (∃ β₁ : 𝔽, β₁ ≠ 0 ∧ d_factors[i] = β₁ • projW1' (P_factors[i]'(hP ▸ hi))) ∧
        (∃ α₁ : 𝔽, α₁ ≠ 0 ∧ d_factors[i] = α₁ • projW1' (P'_factors[i]'(hP' ▸ hi)))) →
      ∃ c : 𝔽, c ≠ 0 ∧
        (P'_factors.map (fun v => ∑ x, MvPolynomial.C (v x) * X x)).prod =
          MvPolynomial.C c * (P_factors.map (fun v => ∑ x, MvPolynomial.C (v x) * X x)).prod := by
  intro P_factors
  induction P_factors with
  | nil =>
    intro P'_factors d_factors p hlen hlen' _ _ _ _
    have hd : d_factors = [] := List.eq_nil_of_length_eq_zero hlen.symm
    have hP' : P'_factors = [] := List.eq_nil_of_length_eq_zero (hlen'.trans hlen.symm)
    subst hd; subst hP'
    exact ⟨1, one_ne_zero, by simp⟩
  | cons v vs ih =>
    intro P'_factors d_factors p hlen hlen' hW2 hp hp' hd
    cases P'_factors with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen hlen'
      omega
    | cons v' vs' =>
      cases d_factors with
      | nil => simp at hlen
      | cons d ds =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen hlen'
        rcases hp v (List.mem_cons_self ..) with ⟨β₀, hβ₀, hL₀⟩
        rcases hp' v' (List.mem_cons_self ..) with ⟨α₀, hα₀, hL'₀⟩
        rcases hd 0 (by simp) with ⟨⟨β₁, hβ₁, hL₁⟩, ⟨α₁, hα₁, hL'₁⟩⟩
        simp only [List.getElem_cons_zero] at hL₁ hL'₁
        rcases (sinha16_lemC_1_gluing_linear_form v p d (hW2 v (List.mem_cons_self ..))
          β₀ β₁ hβ₀ hβ₁ hL₀ hL₁).2 v' α₀ α₁ hα₀ hα₁ hL'₀ hL'₁ with ⟨γ, hγ, hv'_eq⟩
        rcases ih vs' ds p hlen hlen'
          (fun u hu => hW2 u (List.mem_cons_of_mem v hu))
          (fun u hu => hp u (List.mem_cons_of_mem v hu))
          (fun u hu => hp' u (List.mem_cons_of_mem v' hu))
          (fun i hi => by
            have hstep := hd (i + 1) (by simp; omega)
            simpa only [List.getElem_cons_succ] using hstep) with ⟨c_rest, hc_rest, hrest_eq⟩
        refine ⟨γ * c_rest, mul_ne_zero hγ hc_rest, ?_⟩
        simp only [List.map_cons, List.prod_cons, hrest_eq]
        have hlin_v' : (∑ x, MvPolynomial.C (v' x) * X x) =
            MvPolynomial.C γ * (∑ x, MvPolynomial.C (v x) * X x) := by
          rw [hv'_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp [map_mul, mul_assoc]
        rw [hlin_v', map_mul]; ring

/-- **Reconstructor (*Sinha Appendix C, Definition C.3*):**
A decomposition `Q = P · R` (represented by factor lists `P_factors, R_factors` on the partitioned
basis `S₀ ⊔ S₁ ⊔ S₂`) is a **Reconstructor** with pivot projection `p` if:
1. `P_factors` is non-empty and every factor `u ∈ P_factors` satisfies `projW2 u ≠ 0`;
2. Every factor `u ∈ P_factors` has `projW0' u` proportional to `p` (`∃ c ≠ 0, projW0' u = c • p`);
3. No factor `w ∈ R_factors` with `projW2 w ≠ 0` has `projW2 w` proportional to `projW2 u` for any
   `u ∈ P_factors` (equivalently `gcd(π_{W₂}(P), π_{W₂}(w)) = 1`). -/
def IsReconstructor {n₀ n₁ n₂ : Nat}
    (P_factors R_factors : List (Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽))
    (p : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽) : Prop :=
  P_factors ≠ [] ∧
  (∀ u ∈ P_factors, projW2 u ≠ 0) ∧
  (∀ u ∈ P_factors, ∃ c : 𝔽, c ≠ 0 ∧ projW0' u = c • p) ∧
  (∀ u ∈ P_factors, ∀ w ∈ R_factors, projW2 w ≠ 0 → ∀ c : 𝔽, projW2 u ≠ c • projW2 w)

/-- **Sinha (2016) *Appendix C Note* & *Claims C.4–C.5* — Exactness of Algorithm 7 Reconstructor
(`sinha16_claimC_4_reconstructor_exact`):**
If `(P_factors, R_factors, p)` is a Reconstructor (*Definition C.3*), then:
1. **Linear-Independence Preservation (*Note after Definition C.3*):** Any two linearly independent
   factors `u₁, u₂ ∈ P_factors` remain linearly independent after projecting to `W₁'` (`projW1' u₁`,
   `projW1' u₂` are linearly independent).
2. **Exact `W₀'` Filtering (*Claim C.5 Part 1*):** Among all factors `w ∈ P_factors ++ R_factors`,
   `projW0' w` is a nonzero scalar multiple of `p` **if and only if** `w ∈ P_factors`.
3. **Exact `W₁'` Filtering (*Claim C.5 Part 2*):** Among all factors `w ∈ P_factors ++ R_factors`,
   `projW2 w` is a nonzero scalar multiple of `projW2 p` **if and only if** `w ∈ P_factors` —
   so Algorithm 7 isolates **precisely** the `W₁'`-projections of `P_factors` with exact
   multiplicity `P_factors.length` and recovers `P` up to nonzero scalar via *Corollary C.2*! -/
theorem sinha16_claimC_4_reconstructor_exact {n₀ n₁ n₂ : Nat}
    (P_factors R_factors : List (Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽))
    (p : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽)
    (hrec : IsReconstructor P_factors R_factors p) :
    -- (1) Linear independence of factors in `P` is preserved under `projW1'`.
    (∀ u₁ ∈ P_factors, ∀ u₂ ∈ P_factors,
      LinearIndependent 𝔽 ![u₁, u₂] → LinearIndependent 𝔽 ![projW1' u₁, projW1' u₂]) ∧
    -- (2) `W₀'`-projection matching characterizes `P_factors` exactly inside `P ++ R`
    -- (provided `P_factors` and `R_factors` share no identical factor).
    ((∀ u ∈ P_factors, ∀ w ∈ R_factors, u ≠ w) →
      ∀ w ∈ P_factors ++ R_factors,
        (∃ c : 𝔽, c ≠ 0 ∧ projW0' w = c • p) ↔ w ∈ P_factors) ∧
    -- (3) `W₂`-projection matching (Algorithm 7's `projW1'` loop) characterizes `P_factors` exactly.
    ((∀ u ∈ P_factors, ∀ w ∈ R_factors, u ≠ w) →
      ∀ w ∈ P_factors ++ R_factors,
        (projW2 w ≠ 0 ∧ ∃ c : 𝔽, c ≠ 0 ∧ projW2 w = c • projW2 p) ↔ w ∈ P_factors) := by
  rcases hrec with ⟨hP_ne, hP_W2, hP_W0', hR_disj⟩
  -- Note `projW2 p ≠ 0` (inherited from any `u₀ ∈ P_factors`).
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∈ P_factors := List.exists_mem_of_ne_nil P_factors hP_ne
  rcases hP_W0' u₀ hu₀ with ⟨c₀, hc₀, hu₀_W0'⟩
  have hp_W2 : projW2 p ≠ 0 := by
    intro h0
    apply hP_W2 u₀ hu₀
    rw [← projW2_projW0', hu₀_W0', projW2_smul, h0, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): `LinearIndependent ![u₁, u₂] → LinearIndependent ![projW1' u₁, projW1' u₂]`.
    intro u₁ hu₁ u₂ hu₂ hli
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • projW1' u₁ + g 1 • projW1' u₂ = 0 := by
      simpa [Fin.sum_univ_two] using hg
    rcases hP_W0' u₁ hu₁ with ⟨c₁, _, hc₁_eq⟩
    rcases hP_W0' u₂ hu₂ with ⟨c₂, _, hc₂_eq⟩
    -- Project `hsum` to `W₂`: `(g 0 * c₁ + g 1 * c₂) • projW2 p = 0`, so `g 0 * c₁ + g 1 * c₂ = 0`!
    have hcoeff0 : g 0 * c₁ + g 1 * c₂ = 0 := by
      have hW2_sum : (g 0 * c₁ + g 1 * c₂) • projW2 p = 0 := by
        have h1 : projW2 (g 0 • projW1' u₁ + g 1 • projW1' u₂) = 0 := by
          rw [hsum]; funext x; rcases x with i | (a | k) <;> rfl
        have h2 : projW2 (g 0 • projW1' u₁ + g 1 • projW1' u₂) =
            (g 0 * c₁ + g 1 * c₂) • projW2 p := by
          funext x
          rcases x with i | (a | k)
          · simp [projW2]
          · simp [projW2]
          · have h1k := congrFun hc₁_eq (Sum.inr (Sum.inr k))
            have h2k := congrFun hc₂_eq (Sum.inr (Sum.inr k))
            simp only [projW0', Pi.smul_apply, smul_eq_mul] at h1k h2k
            simp only [projW2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, projW1', h1k, h2k]
            ring
        exact h2.symm.trans h1
      exact (smul_eq_zero.mp hW2_sum).resolve_right hp_W2
    -- Hence `g 0 • u₁ + g 1 • u₂ = 0` on ALL THREE blocks `S₀, S₁, S₂`!
    have hfull0 : g 0 • u₁ + g 1 • u₂ = 0 := by
      funext x
      rcases x with i | (a | k)
      · have hi := congrFun hsum (Sum.inl i)
        simpa [projW1'] using hi
      · have h1a := congrFun hc₁_eq (Sum.inr (Sum.inl a))
        have h2a := congrFun hc₂_eq (Sum.inr (Sum.inl a))
        simp only [projW0', Pi.smul_apply, smul_eq_mul] at h1a h2a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h1a, h2a]
        calc g 0 * (c₁ * p (Sum.inr (Sum.inl a))) + g 1 * (c₂ * p (Sum.inr (Sum.inl a)))
            = (g 0 * c₁ + g 1 * c₂) * p (Sum.inr (Sum.inl a)) := by ring
          _ = 0 := by rw [hcoeff0, zero_mul]
      · have hk := congrFun hsum (Sum.inr (Sum.inr k))
        simpa [projW1'] using hk
    have hg0 := Fintype.linearIndependent_iff.mp hli g (by simpa [Fin.sum_univ_two] using hfull0)
    exact hg0
  · -- Part (2): Exact `W₀'` filtering.
    intro hdisj w hw
    constructor
    · rintro ⟨c, hc, hW0'_eq⟩
      rcases List.mem_append.mp hw with hP | hR
      · exact hP
      · exfalso
        have hw_W2 : projW2 w ≠ 0 := by
          intro h0
          apply hp_W2
          have h1 : projW2 (projW0' w) = c • projW2 p := by rw [hW0'_eq, projW2_smul]
          rw [projW2_projW0', h0] at h1
          exact (smul_eq_zero.mp h1.symm).resolve_left hc
        apply hR_disj u₀ hu₀ w hR hw_W2 (c₀ * c⁻¹)
        rw [← projW2_projW0' u₀, hu₀_W0', projW2_smul, ← projW2_projW0' w, hW0'_eq, projW2_smul,
          smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    · exact fun hP => hP_W0' w hP
  · -- Part (3): Exact `W₂` filtering (Algorithm 7 `projW1'` loop).
    intro hdisj w hw
    constructor
    · rintro ⟨hw_W2, c, hc, hW2_eq⟩
      rcases List.mem_append.mp hw with hP | hR
      · exact hP
      · exfalso
        apply hR_disj u₀ hu₀ w hR hw_W2 (c₀ * c⁻¹)
        rw [← projW2_projW0' u₀, hu₀_W0', projW2_smul, hW2_eq, smul_smul, mul_assoc,
          inv_mul_cancel₀ hc, mul_one]
    · intro hP
      rcases hP_W0' w hP with ⟨c, hc, hW0'_eq⟩
      refine ⟨hP_W2 w hP, c, hc, ?_⟩
      rw [← projW2_projW0' w, hW0'_eq, projW2_smul]

end QuantitativeSGAndReconstruction

/-! ## Section 4: Project–Reconstruct–Lift at Constant Characteristic-Zero Rank Threshold (`§4`) -/

section ProjectReconstructLift

variable {𝔽 : Type*} [Field 𝔽]

/-- **Sinha (2016) Section 4 — Project–Reconstruct–Lift Uniqueness at Constant Rank Threshold
`sinhaCF 4 = 48` (`sinha16_sec4_project_reconstruct_lift`):**
Assuming characteristic-zero `ΣΠΣ(3)` and `ΣΠΣ(4)` constant rank bounds `c_F(3) = 27` and
`c_F(4) = 48` (*Sinha Theorem 1.7*, instantiated via `HasSPSRankBound`), any two `ΣΠΣ(2, d)`
circuits `C₁, C₂` in `s + r` variables whose restrictions agree on the low-dimensional subspace
`V` (`s` variables) and on each one-coordinate extension `W_i = span(V ∪ {e_{s+i}})` (`i : Fin r`)
— where `S₁|_V` is simple with **`circuitRank (S₁|_V) > 48`** (independent of degree `d`!) and
the factors of each gate of `C₁` remain pairwise projectively distinct on `V` — must have the
**exact same two multiplication gates** (up to swap) and compute the **exact same `n`-variate
polynomial `evalPoly C₁ = evalPoly C₂`**!

Composes `sinha16_thm1_8_uniqueness_of_rank_bound` on `V` and each `W_i` with
`Shpilka09Depth3TwoGateReconstructCore.shpilka09_single_gate_lift_unique` on each gate, upgrading
Shpilka's `O(log d)` rank requirement to Sinha's degree-independent constant threshold `48`. -/
theorem sinha16_sec4_project_reconstruct_lift {s r d : Nat}
    (hR3 : HasSPSRankBound 𝔽 3 d (sinhaCF 3))
    (hR4 : HasSPSRankBound 𝔽 4 d (sinhaCF 4))
    (C₁ C₂ : SPSCircuit 𝔽 (s + r) 2 d)
    (hnz1 : ∀ g : Fin 2, ∀ v ∈ (C₁ g).factors, projInitMap s r v ≠ 0)
    (hnz2 : ∀ g : Fin 2, ∀ v ∈ (C₂ g).factors, projInitMap s r v ≠ 0)
    (hV_eq : linAlgHom (projInitMap s r) (evalPoly C₁) = linAlgHom (projInitMap s r) (evalPoly C₂))
    (hW_eq : ∀ i : Fin r,
      linAlgHom (extProjMap s r i) (evalPoly C₁) = linAlgHom (extProjMap s r i) (evalPoly C₂))
    (G : List (Fin (s + r) → 𝔽)) (hG_V : ∀ u ∈ G, projInitMap s r u ≠ 0)
    (S₁ : SPSCircuit 𝔽 (s + r) 2 d)
    (hS₁_V : ∀ g : Fin 2, ∀ v ∈ (S₁ g).factors, projInitMap s r v ≠ 0)
    (hsimpV : IsSimple (restrictCircuit (projInitMap s r) S₁ hS₁_V))
    (hc0 : (S₁ 0).coeff ≠ 0) (hc1 : (S₁ 1).coeff ≠ 0)
    (hfac : ∀ g : Fin 2, evalGate (C₁ g) = (G.map linForm).prod * evalGate (S₁ g))
    (hrankV : sinhaCF 4 < circuitRank (restrictCircuit (projInitMap s r) S₁ hS₁_V))
    (hpw0 : (C₁ 0).factors.Pairwise
      (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂)))
    (hpw1 : (C₁ 1).factors.Pairwise
      (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂))) :
    ((evalGate (C₁ 0) = evalGate (C₂ 0) ∧ evalGate (C₁ 1) = evalGate (C₂ 1)) ∨
     (evalGate (C₁ 0) = evalGate (C₂ 1) ∧ evalGate (C₁ 1) = evalGate (C₂ 0))) ∧
    evalPoly C₁ = evalPoly C₂ := by
  have hnz_of_V : ∀ {v : Fin (s + r) → 𝔽} (i : Fin r),
      projInitMap s r v ≠ 0 → extProjMap s r i v ≠ 0 := by
    intro v i hv h0; apply hv
    have h1 := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
    rw [← h1, LinearMap.comp_apply, h0, map_zero]
  have hC1_ne : ∀ g : Fin 2, (C₁ g).coeff ≠ 0 := by
    intro g h0
    have hev0 : evalGate (C₁ g) = 0 := by simp [evalGate, h0]
    rw [hfac g] at hev0
    have hGne : (G.map linForm).prod ≠ 0 := List.prod_ne_zero (fun h0m => by
      rcases List.mem_map.mp h0m with ⟨u, hu, h0u⟩
      exact linForm_ne_zero (fun hu0 => hG_V u hu (by rw [hu0, map_zero])) h0u)
    have hsg : (S₁ g).coeff ≠ 0 := by
      fin_cases g
      · exact hc0
      · exact hc1
    have hSne : evalGate (S₁ g) ≠ 0 :=
      mul_ne_zero (MvPolynomial.C_ne_zero.mpr hsg)
        (List.prod_ne_zero (fun h0m => by
          rcases List.mem_map.mp h0m with ⟨v, hv, h0v⟩
          exact linForm_ne_zero ((S₁ g).factors_ne_zero v hv) h0v))
    exact mul_ne_zero hGne hSne hev0
  have hC1_V_fac : ∀ g : Fin 2,
      evalGate (restrictCircuit (projInitMap s r) C₁ hnz1 g) =
      ((G.map (projInitMap s r)).map linForm).prod *
        evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g) := by
    intro g
    dsimp only [restrictCircuit]
    rw [evalGate_restrictGate, evalGate_restrictGate, hfac g,
      map_mul, map_list_prod, List.map_map, List.map_map]
    have hmap : G.map (linAlgHom (projInitMap s r) ∘ linForm) =
        G.map (linForm ∘ projInitMap s r) :=
      List.map_congr_left (fun u _ => linAlgHom_linForm (projInitMap s r) u)
    rw [hmap]
  -- Gate uniqueness on `V` via `sinha16_thm1_8_uniqueness_of_rank_bound` (constant threshold `48`).
  have hV_gates :
      (linAlgHom (projInitMap s r) (evalGate (C₁ 0)) = linAlgHom (projInitMap s r) (evalGate (C₂ 0)) ∧
       linAlgHom (projInitMap s r) (evalGate (C₁ 1)) = linAlgHom (projInitMap s r) (evalGate (C₂ 1))) ∨
      (linAlgHom (projInitMap s r) (evalGate (C₁ 0)) = linAlgHom (projInitMap s r) (evalGate (C₂ 1)) ∧
       linAlgHom (projInitMap s r) (evalGate (C₁ 1)) = linAlgHom (projInitMap s r) (evalGate (C₂ 0))) := by
    have h1 := sinha16_thm1_8_uniqueness_of_rank_bound
      (fun Z hz hs hm => hR3 s Z hs hm hz)
      (fun Z hz hs hm => hR4 s Z hs hm hz)
      (restrictCircuit (projInitMap s r) C₁ hnz1)
      (restrictCircuit (projInitMap s r) C₂ hnz2)
      (by rw [evalPoly_restrictCircuit, evalPoly_restrictCircuit, hV_eq])
      (G.map (projInitMap s r))
      (fun u hu => by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact hG_V v hv)
      (restrictCircuit (projInitMap s r) S₁ hS₁_V)
      hsimpV hc0 hc1 hC1_V_fac hrankV
    simpa only [restrictCircuit, evalGate_restrictGate] using h1
  have hV_distinct : linAlgHom (projInitMap s r) (evalGate (C₁ 0)) ≠
      linAlgHom (projInitMap s r) (evalGate (C₁ 1)) := by
    intro heq
    have hS_eq : evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 0) =
        evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 1) := by
      apply mul_left_cancel₀ (show ((G.map (projInitMap s r)).map linForm).prod ≠ 0 from
        List.prod_ne_zero (fun h0m => by
          rcases List.mem_map.mp h0m with ⟨u, hu, h0u⟩
          rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
          exact linForm_ne_zero (hG_V v hv) h0u))
      rw [← hC1_V_fac 0, ← hC1_V_fac 1]
      simpa only [restrictCircuit, evalGate_restrictGate] using heq
    have hfac0_empty : ∀ g : Fin 2, (restrictCircuit (projInitMap s r) S₁ hS₁_V g).factors = [] := by
      intro g
      cases hfl : (restrictCircuit (projInitMap s r) S₁ hS₁_V g).factors with
      | nil => rfl
      | cons v vs =>
        exfalso
        have hv_ne : v ≠ 0 := (restrictCircuit (projInitMap s r) S₁ hS₁_V g).factors_ne_zero v
          (hfl ▸ List.mem_cons_self ..)
        have hdvd_both : ∀ g' : Fin 2,
            linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g') := by
          intro g'
          have hdvd_g : linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g) := by
            rw [evalGate, hfl, List.map_cons, List.prod_cons]
            exact ⟨MvPolynomial.C (restrictCircuit (projInitMap s r) S₁ hS₁_V g).coeff *
              (vs.map linForm).prod, by ring⟩
          fin_cases g <;> fin_cases g' <;> dsimp only at hdvd_g ⊢
          · exact hdvd_g
          · change linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 1)
            rw [← hS_eq]; exact hdvd_g
          · change linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 0)
            rw [hS_eq]; exact hdvd_g
          · exact hdvd_g
        exact hsimpV v hv_ne hdvd_both
    have hrank0 : circuitRank (restrictCircuit (projInitMap s r) S₁ hS₁_V) = 0 := by
      have hbot : circuitSpan (restrictCircuit (projInitMap s r) S₁ hS₁_V) = ⊥ := by
        unfold circuitSpan
        rw [Submodule.span_eq_bot]
        rintro v ⟨g, hg⟩
        rw [hfac0_empty g] at hg
        cases hg
      show Module.finrank 𝔽 (circuitSpan _) = 0
      rw [hbot, finrank_bot]
    omega
  -- Gate uniqueness on every extension `W_i` via `sinha16_thm1_8_uniqueness_of_rank_bound`.
  have hW_gates : ∀ i : Fin r,
      (linAlgHom (extProjMap s r i) (evalGate (C₁ 0)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 0)) ∧
       linAlgHom (extProjMap s r i) (evalGate (C₁ 1)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 1))) ∨
      (linAlgHom (extProjMap s r i) (evalGate (C₁ 0)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 1)) ∧
       linAlgHom (extProjMap s r i) (evalGate (C₁ 1)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 0))) := by
    intro i
    have hnz1W : ∀ g : Fin 2, ∀ v ∈ (C₁ g).factors, extProjMap s r i v ≠ 0 :=
      fun g v hv => hnz_of_V i (hnz1 g v hv)
    have hnz2W : ∀ g : Fin 2, ∀ v ∈ (C₂ g).factors, extProjMap s r i v ≠ 0 :=
      fun g v hv => hnz_of_V i (hnz2 g v hv)
    have hS1W : ∀ g : Fin 2, ∀ v ∈ (S₁ g).factors, extProjMap s r i v ≠ 0 :=
      fun g v hv => hnz_of_V i (hS₁_V g v hv)
    let SW := restrictCircuit (extProjMap s r i) S₁ hS1W
    have hsimpW : IsSimple SW := by
      intro w hw hdvd
      by_cases hdw : dropLastMap s w = 0
      · have h0 := (linForm_dvd_evalGate_iff hw hc0).mp (hdvd 0)
        rcases h0 with ⟨u, hu_mem, α, _, hα_eq⟩
        rcases List.mem_map.mp hu_mem with ⟨v, hv_mem, rfl⟩
        have hdrop := congrArg (dropLastMap s) hα_eq.symm
        rw [map_smul, hdw, smul_zero] at hdrop
        have hcomp := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
        exact hS₁_V 0 v hv_mem (hcomp.symm.trans hdrop)
      · apply hsimpV (dropLastMap s w) hdw
        intro g
        rcases hdvd g with ⟨q, hq⟩
        refine ⟨linAlgHom (dropLastMap s) q, ?_⟩
        have h1 := congrArg (linAlgHom (dropLastMap s)) hq
        rw [map_mul, linAlgHom_linForm] at h1
        have h2 : linAlgHom (dropLastMap s) (evalGate (SW g)) =
            evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g) := by
          dsimp only [SW, restrictCircuit]
          rw [evalGate_restrictGate, evalGate_restrictGate,
            ← AlgHom.comp_apply, ← linAlgHom_comp, dropLastMap_comp_extProjMap]
        exact h2 ▸ h1
    have hrankW : sinhaCF 4 < circuitRank SW := by
      have hV_eq_drop : restrictCircuit (projInitMap s r) S₁ hS₁_V =
          restrictCircuit (dropLastMap s) SW (fun g u hu => by
            rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
            have hcomp := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
            exact hcomp.symm ▸ hS₁_V g v hv) := by
        funext g
        cases hCg : S₁ g with
        | mk coeff factors factors_len_le fnz =>
          simp only [restrictCircuit, restrictGate, SW, hCg, List.map_map]
          congr 1
          exact List.map_congr_left (fun v _ =>
            (LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v).symm)
      have hle := circuitRank_restrictCircuit_le (dropLastMap s) SW (fun g u hu => by
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        have hcomp := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
        exact hcomp.symm ▸ hS₁_V g v hv)
      rw [← hV_eq_drop] at hle
      omega
    have hC1_W_fac : ∀ g : Fin 2,
        evalGate (restrictCircuit (extProjMap s r i) C₁ hnz1W g) =
        ((G.map (extProjMap s r i)).map linForm).prod * evalGate (SW g) := by
      intro g
      dsimp only [SW, restrictCircuit]
      rw [evalGate_restrictGate, evalGate_restrictGate, hfac g,
        map_mul, map_list_prod, List.map_map, List.map_map]
      congr 1
      have hmap : G.map (linAlgHom (extProjMap s r i) ∘ linForm) =
          G.map (linForm ∘ extProjMap s r i) :=
        List.map_congr_left (fun u _ => linAlgHom_linForm (extProjMap s r i) u)
      rw [hmap]
    have h1 := sinha16_thm1_8_uniqueness_of_rank_bound
      (fun Z hz hs hm => hR3 (s + 1) Z hs hm hz)
      (fun Z hz hs hm => hR4 (s + 1) Z hs hm hz)
      (restrictCircuit (extProjMap s r i) C₁ hnz1W)
      (restrictCircuit (extProjMap s r i) C₂ hnz2W)
      (by rw [evalPoly_restrictCircuit, evalPoly_restrictCircuit, hW_eq i])
      (G.map (extProjMap s r i))
      (fun u hu => by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact hnz_of_V i (hG_V v hv))
      SW hsimpW hc0 hc1 hC1_W_fac hrankW
    simpa only [restrictCircuit, evalGate_restrictGate] using h1
  -- Lock orientation via `hV_distinct` and lift both gates via `shpilka09_single_gate_lift_unique`.
  have hdrop_ext : ∀ (i : Fin r) (p : MvPolynomial (Fin (s + r)) 𝔽),
      linAlgHom (dropLastMap s) (linAlgHom (extProjMap s r i) p) =
      linAlgHom (projInitMap s r) p := by
    intro i p
    rw [← AlgHom.comp_apply, ← linAlgHom_comp, dropLastMap_comp_extProjMap]
  rcases hV_gates with ⟨hV0, hV1⟩ | ⟨hV0, hV1⟩
  · have hW_aligned : ∀ i : Fin r,
        linAlgHom (extProjMap s r i) (evalGate (C₁ 0)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 0)) ∧
        linAlgHom (extProjMap s r i) (evalGate (C₁ 1)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 1)) := by
      intro i
      rcases hW_gates i with h | ⟨h01, _⟩
      · exact h
      · exfalso
        have hdrop := congrArg (linAlgHom (dropLastMap s)) h01
        rw [hdrop_ext, hdrop_ext] at hdrop
        exact hV_distinct (hdrop.trans hV1.symm)
    have hG0 : evalGate (C₁ 0) = evalGate (C₂ 0) :=
      (shpilka09_single_gate_lift_unique (C₁ 0).factors (C₂ 0).factors (C₁ 0).coeff (C₂ 0).coeff
        (hC1_ne 0) (hnz1 0) (hnz2 0) hpw0 hV0.symm (fun i => (hW_aligned i).1.symm)).symm
    have hG1 : evalGate (C₁ 1) = evalGate (C₂ 1) :=
      (shpilka09_single_gate_lift_unique (C₁ 1).factors (C₂ 1).factors (C₁ 1).coeff (C₂ 1).coeff
        (hC1_ne 1) (hnz1 1) (hnz2 1) hpw1 hV1.symm (fun i => (hW_aligned i).2.symm)).symm
    refine ⟨Or.inl ⟨hG0, hG1⟩, ?_⟩
    unfold evalPoly; rw [Fin.sum_univ_two, Fin.sum_univ_two, hG0, hG1]
  · have hW_swapped : ∀ i : Fin r,
        linAlgHom (extProjMap s r i) (evalGate (C₁ 0)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 1)) ∧
        linAlgHom (extProjMap s r i) (evalGate (C₁ 1)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 0)) := by
      intro i
      rcases hW_gates i with ⟨h00, _⟩ | h
      · exfalso
        have hdrop := congrArg (linAlgHom (dropLastMap s)) h00
        rw [hdrop_ext, hdrop_ext] at hdrop
        exact hV_distinct (hdrop.trans hV1.symm)
      · exact h
    have hG0 : evalGate (C₁ 0) = evalGate (C₂ 1) :=
      (shpilka09_single_gate_lift_unique (C₁ 0).factors (C₂ 1).factors (C₁ 0).coeff (C₂ 1).coeff
        (hC1_ne 0) (hnz1 0) (hnz2 1) hpw0 hV0.symm (fun i => (hW_swapped i).1.symm)).symm
    have hG1 : evalGate (C₁ 1) = evalGate (C₂ 0) :=
      (shpilka09_single_gate_lift_unique (C₁ 1).factors (C₂ 0).factors (C₁ 1).coeff (C₂ 0).coeff
        (hC1_ne 1) (hnz1 1) (hnz2 0) hpw1 hV1.symm (fun i => (hW_swapped i).2.symm)).symm
    refine ⟨Or.inr ⟨hG0, hG1⟩, ?_⟩
    unfold evalPoly; rw [Fin.sum_univ_two, Fin.sum_univ_two, hG0, hG1]; ring

end ProjectReconstructLift

end PNP.Sinha16BrillReconstruct
