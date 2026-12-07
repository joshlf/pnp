/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LSTSetMultilinearImbalancedCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Homogenization, Set-Multilinear Escalation, & Unrestricted Constant-Depth `IMM` Lower Bounds

This module formalizes the unrestricted-to-set-multilinear compilation and Flagship Theorem 1
of Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas (*J. ACM* **72**(4), 2025,
`doi:10.1145/3734215`; *FOCS* 2021, `ECCC TR21-081`), together with the finite-field
constant-depth multilinear `IPS_{𝔽_q}` lower-bound extension inspired by Elbaz–Govindasamy–
Lu–Tzameret (`EGLT`, *STOC* 2026, `arXiv:2506.17210`):

1. **Truncated Newton–Girard `exp`/`log` Identities (`Section 1`):**
   - Over every field `F` in which `1, …, d` are nonzero (`HasInvertibleUpTo F d`, satisfied by
     `ℚ` for all `d` and by `ZMod p` whenever `d < p`), formalizes degree-`≤ d` congruence
     `TruncEq d f g`, truncated power series `truncExp F d` and `truncLog F d`, the additive
     law `truncExp_add_truncEq`, the inversion law `truncExp_truncLog_truncEq`, and the
     unbounded-fan-in product formula `prod_one_add_truncEq_exp_log`.
2. **Exact Set-Multilinear Projection & Ordered-Partition Expansion (`Section 2`):**
   - Defines `setMultilinPart w S f` extracting the exact component of `f` supported on
     set-multilinear monomials over block subset `S ⊆ Fin d`.
   - Proves additivity, scalar linearity, `TruncEq d` invariance, binary convolution
     `setMultilinPart_mul`, and ordered-partition expansion for finite products of
     zero-constant-term polynomials (`setMultilinPart_fin_prod`).
3. **Unrestricted Constant-Depth-`Δ` to Set-Multilinear Escalation (`Section 3`):**
   - Proves `lst_depthDelta_to_setMultilinear`: any well-formed unrestricted
     `ConstDepthAlgCircuit F n` of product-depth `Δ` and wire size `s = C.wireSize` compiles
     (under any variable-or-zero projection `φ : Fin n → Option (WordVar w)`) into a
     well-formed `SetMultilinAlgCircuit F w` of product-depth `≤ 2 * Δ` and size
     `≤ lstConvOverhead d * s` computing `setMultilinPart w Finset.univ (projEval φ C.eval)`.
4. **Flagship Theorem 1 (`Section 4`):**
   - Proves `lst_constant_depth_imm_superpoly_lb` over `ℚ` and `ZMod p` (`d < p`) and deduces
     the unconditional super-polynomial separation `lst_constant_depth_imm_beats_any_poly`
     against every fixed polynomial bound `c * (N + 2) ^ k`.
5. **Finite-Field `EGLT` Multilinear `IPS_{𝔽_q}` Extension (`Section 5`):**
   - Proves exact Boolean-cube Möbius inversion (`invBoolPoly_one_add_fibWordPoly_smPart`) and
     deduces `lst_eglt_const_depth_multilinear_lb` for constant-depth multilinear `IPS_LIN`
     multipliers of `[1 + fibWordPoly]` over `ℚ` and odd prime fields `ZMod p` (`d < p`).
-/

namespace PNP.LSTConstantDepthConversionCore

open scoped BigOperators
open PNP.IteratedMatrixMultCore
open PNP.LSTSetMultilinearImbalancedCore

/-! ## Section 1: Truncated Newton–Girard `exp` / `log` Identities -/

/-- Characteristic condition `HasInvertibleUpTo F d`: every natural number `1 ≤ k ≤ d` is nonzero
in the field `F` (so `k⁻¹` and `(k!)⁻¹` exist in `F`). -/
def HasInvertibleUpTo (F : Type) [Field F] (d : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ d → (k : F) ≠ 0

/-- `ℚ` satisfies `HasInvertibleUpTo ℚ d` for every `d`. -/
theorem hasInvertibleUpTo_rat (d : Nat) : HasInvertibleUpTo ℚ d := by
  intro k hk _
  exact Nat.cast_ne_zero.mpr (by omega)

/-- Every prime field `ZMod p` satisfies `HasInvertibleUpTo (ZMod p) d` whenever `d < p`. -/
theorem hasInvertibleUpTo_zmod {p d : Nat} [Fact p.Prime] (hdp : d < p) :
    HasInvertibleUpTo (ZMod p) d := by
  intro k hk hkd h0
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
  have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Under `HasInvertibleUpTo F d`, `k.factorial ≠ 0` in `F` for every `k ≤ d`. -/
theorem factorial_ne_zero_of_hasInvertibleUpTo {F : Type} [Field F] {d : Nat}
    (hinv : HasInvertibleUpTo F d) : ∀ k ≤ d, (k.factorial : F) ≠ 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (hinv (k + 1) (by omega) hk) (ih (by omega))

/-- Degree-`≤ d` truncation congruence on multivariate polynomials: `f` and `g` agree on every
monomial of total degree `≤ d`. -/
def TruncEq {α R : Type*} [CommSemiring R] (d : Nat) (f g : MvPolynomial α R) : Prop :=
  ∀ μ : α →₀ Nat, μ.degree ≤ d → f.coeff μ = g.coeff μ

/-- Reflexivity of `TruncEq d`. -/
theorem truncEq_refl {α R : Type*} [CommSemiring R] (d : Nat) (f : MvPolynomial α R) :
    TruncEq d f f := fun _ _ => rfl

/-- Symmetry of `TruncEq d`. -/
theorem truncEq_symm {α R : Type*} [CommSemiring R] {d : Nat} {f g : MvPolynomial α R}
    (h : TruncEq d f g) : TruncEq d g f := fun μ hμ => (h μ hμ).symm

/-- Transitivity of `TruncEq d`. -/
theorem truncEq_trans {α R : Type*} [CommSemiring R] {d : Nat} {f g h : MvPolynomial α R}
    (h1 : TruncEq d f g) (h2 : TruncEq d g h) : TruncEq d f h :=
  fun μ hμ => (h1 μ hμ).trans (h2 μ hμ)

/-- Coefficient of `0 : MvPolynomial α R` is `0`. -/
private theorem mv_coeff_zero {α R : Type*} [CommSemiring R] (μ : α →₀ Nat) :
    (0 : MvPolynomial α R).coeff μ = 0 := rfl

/-- Coefficient of a sum of multivariate polynomials. -/
private theorem mv_coeff_add {α R : Type*} [CommSemiring R] (f g : MvPolynomial α R)
    (μ : α →₀ Nat) : (f + g).coeff μ = f.coeff μ + g.coeff μ :=
  (MvPolynomial.lcoeff R μ).map_add f g

/-- Coefficient of a difference of multivariate polynomials. -/
private theorem mv_coeff_sub {α R : Type*} [CommRing R] (f g : MvPolynomial α R)
    (μ : α →₀ Nat) : (f - g).coeff μ = f.coeff μ - g.coeff μ :=
  (MvPolynomial.lcoeff R μ).map_sub f g

/-- Additivity of `TruncEq d`. -/
theorem truncEq_add {α R : Type*} [CommSemiring R] {d : Nat} {f₁ f₂ g₁ g₂ : MvPolynomial α R}
    (h1 : TruncEq d f₁ f₂) (h2 : TruncEq d g₁ g₂) : TruncEq d (f₁ + g₁) (f₂ + g₂) := by
  intro μ hμ
  simp only [mv_coeff_add, h1 μ hμ, h2 μ hμ]

/-- Scalar compatibility of `TruncEq d`. -/
theorem truncEq_smul {α R : Type*} [CommSemiring R] {d : Nat} (c : R) {f g : MvPolynomial α R}
    (h : TruncEq d f g) : TruncEq d (c • f) (c • g) := by
  intro μ hμ
  simp only [MvPolynomial.coeff_smul, h μ hμ]

/-- Helper: any `μ : α →₀ Nat` with `μ.degree = 0` is identically `0`. -/
private theorem finsupp_eq_zero_of_degree_zero {α : Type*} {μ : α →₀ Nat}
    (h : μ.degree = 0) : μ = 0 := by
  ext v
  by_cases hv : μ v = 0
  · exact hv
  · exfalso
    have hle : μ v ≤ μ.degree := by
      unfold Finsupp.degree
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hv)
    omega

/-- Multiplicativity of `TruncEq d`. -/
theorem truncEq_mul {α R : Type*} [DecidableEq α] [CommSemiring R] {d : Nat}
    {f₁ f₂ g₁ g₂ : MvPolynomial α R}
    (h1 : TruncEq d f₁ f₂) (h2 : TruncEq d g₁ g₂) : TruncEq d (f₁ * g₁) (f₂ * g₂) := by
  intro μ hμ
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
  have hdeg : ab.1.degree + ab.2.degree = μ.degree := by rw [← hsum, map_add]
  rw [h1 ab.1 (by omega), h2 ab.2 (by omega)]

/-- Any polynomial `h` with zero constant term satisfies `(h ^ k).coeff μ = 0` whenever
`μ.degree < k`. -/
theorem coeff_pow_eq_zero_of_lt {α R : Type*} [DecidableEq α] [CommSemiring R]
    {h : MvPolynomial α R} (h0 : h.coeff 0 = 0) :
    ∀ k : Nat, ∀ μ : α →₀ Nat, μ.degree < k → (h ^ k).coeff μ = 0
  | 0, _, hlt => by omega
  | k + 1, μ, hlt => by
      rw [pow_succ, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
      have hdeg : ab.1.degree + ab.2.degree = μ.degree := by rw [← hsum, map_add]
      by_cases h2 : ab.2.degree = 0
      · rw [finsupp_eq_zero_of_degree_zero h2, h0, mul_zero]
      · rw [coeff_pow_eq_zero_of_lt h0 k ab.1 (by omega), zero_mul]

/-- List product of `k` polynomials with zero constant term vanishes on all monomials of degree
`< k`. -/
theorem coeff_list_prod_eq_zero_of_lt {α R : Type*} [DecidableEq α] [CommSemiring R] :
    ∀ (ps : List (MvPolynomial α R)),
      (∀ p ∈ ps, p.coeff 0 = 0) →
      ∀ μ : α →₀ Nat, μ.degree < ps.length → ps.prod.coeff μ = 0
  | [], _, _, hlt => by simp at hlt
  | p :: ps, h0, μ, hlt => by
      rw [List.prod_cons, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
      have hdeg : ab.1.degree + ab.2.degree = μ.degree := by rw [← hsum, map_add]
      by_cases h1 : ab.1.degree = 0
      · rw [finsupp_eq_zero_of_degree_zero h1, h0 p (by simp), zero_mul]
      · rw [coeff_list_prod_eq_zero_of_lt ps (fun q hq => h0 q (by simp [hq])) ab.2
          (by simp at hlt; omega), mul_zero]

/-- Truncated exponential polynomial `∑_{k=0}^d (k!)⁻¹ · h^k`. -/
noncomputable def truncExp {α : Type*} (F : Type) [Field F] (d : Nat)
    (h : MvPolynomial α F) : MvPolynomial α F :=
  ∑ k ∈ Finset.range (d + 1), ((k.factorial : F)⁻¹) • h ^ k

/-- Truncated logarithm polynomial `∑_{r=1}^d ((-1)^{r-1} / r) · u^r`. -/
noncomputable def truncLog {α : Type*} (F : Type) [Field F] (d : Nat)
    (u : MvPolynomial α F) : MvPolynomial α F :=
  ∑ r ∈ Finset.Icc 1 d, ((-1 : F) ^ (r - 1) * (r : F)⁻¹) • u ^ r

/-- `truncLog F d u` has zero constant term whenever `u` has zero constant term. -/
theorem truncLog_coeff_zero {α : Type*} [DecidableEq α] (F : Type) [Field F] (d : Nat)
    {u : MvPolynomial α F} (hu : u.coeff 0 = 0) :
    (truncLog F d u).coeff 0 = 0 := by
  unfold truncLog
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [MvPolynomial.coeff_smul, coeff_pow_eq_zero_of_lt hu r 0 (by simp; omega), smul_zero]

/-- **Additive Law for Truncated Exponential (`truncExp_add_truncEq`):**
Under `HasInvertibleUpTo F d`, for any `h₁, h₂` with zero constant term,
`TruncEq d (truncExp F d (h₁ + h₂)) (truncExp F d h₁ * truncExp F d h₂)`. -/
theorem truncExp_add_truncEq {α : Type*} [DecidableEq α] {F : Type} [Field F] {d : Nat}
    (hinv : HasInvertibleUpTo F d) {h₁ h₂ : MvPolynomial α F}
    (hh₁ : h₁.coeff 0 = 0) (hh₂ : h₂.coeff 0 = 0) :
    TruncEq d (truncExp F d (h₁ + h₂)) (truncExp F d h₁ * truncExp F d h₂) := by
  intro μ hμ
  have hprod_eq : (truncExp F d h₁ * truncExp F d h₂).coeff μ =
      (∑ k ∈ Finset.range (d + 1),
        ∑ i ∈ Finset.range (k + 1),
          ((i.factorial : F)⁻¹ * ((k - i).factorial : F)⁻¹) • (h₁ ^ i * h₂ ^ (k - i))).coeff μ := by
    unfold truncExp
    rw [Finset.sum_mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    have hsplit : ∀ k ∈ Finset.range (d + 1),
        (∑ i ∈ Finset.range (k + 1),
          ((i.factorial : F)⁻¹ * ((k - i).factorial : F)⁻¹) • (h₁ ^ i * h₂ ^ (k - i))).coeff μ =
        ∑ i ∈ Finset.range (k + 1),
          (((i.factorial : F)⁻¹ • h₁ ^ i) * (((k - i).factorial : F)⁻¹ • h₂ ^ (k - i))).coeff μ := by
      intro k _
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_smul_comm]
    rw [Finset.sum_congr rfl hsplit]
    let term : Nat × Nat → F := fun ij =>
      (((ij.1.factorial : F)⁻¹ • h₁ ^ ij.1) * ((ij.2.factorial : F)⁻¹ • h₂ ^ ij.2)).coeff μ
    have hvan : ∀ i j : Nat, d < i + j → term (i, j) = 0 := by
      intro i j hij
      dsimp only [term]
      rw [smul_mul_smul_comm, MvPolynomial.coeff_smul, MvPolynomial.coeff_mul]
      have h0 : (∑ ab ∈ Finset.antidiagonal μ, (h₁ ^ i).coeff ab.1 * (h₂ ^ j).coeff ab.2) = 0 := by
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
        have hdeg : ab.1.degree + ab.2.degree = μ.degree := by rw [← hsum, map_add]
        by_cases h1 : ab.1.degree < i
        · rw [coeff_pow_eq_zero_of_lt hh₁ i ab.1 h1, zero_mul]
        · rw [coeff_pow_eq_zero_of_lt hh₂ j ab.2 (by omega), mul_zero]
      rw [h0, smul_zero]
    have hL : (∑ i ∈ Finset.range (d + 1), (∑ j ∈ Finset.range (d + 1),
        (((i.factorial : F)⁻¹ • h₁ ^ i) * ((j.factorial : F)⁻¹ • h₂ ^ j))).coeff μ) =
        ∑ ij ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun ij => ij.1 + ij.2 ≤ d),
          term ij := by
      simp_rw [MvPolynomial.coeff_sum]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro ij hij hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      exact hvan ij.1 ij.2 (hnot hij)
    rw [hL]
    have hR : (∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1), term (i, k - i)) =
        ∑ ij ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun ij => ij.1 + ij.2 ≤ d),
          term ij := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun p : (k : Nat) × Nat => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨k₁, i₁⟩ h1 ⟨k₂, i₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h1 h2
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hi, hsub⟩
        have hk : k₁ = k₂ := by omega
        subst hk; subst hi; rfl
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
        refine ⟨⟨i + j, i⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
        · simp only [Prod.mk.injEq, true_and]; omega
      · intro _ _; rfl
    exact hR.symm
  rw [hprod_eq]
  unfold truncExp
  refine congrArg (fun p : MvPolynomial α F => p.coeff μ) (Finset.sum_congr rfl fun k hk => ?_)
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcho := Nat.choose_mul_factorial_mul_factorial hik
  have hkf : (k.factorial : F) ≠ 0 := factorial_ne_zero_of_hasInvertibleUpTo hinv k hkd
  have hif : (i.factorial : F) ≠ 0 := factorial_ne_zero_of_hasInvertibleUpTo hinv i (by omega)
  have hjf : ((k - i).factorial : F) ≠ 0 :=
    factorial_ne_zero_of_hasInvertibleUpTo hinv (k - i) (by omega)
  have hscalar : (k.factorial : F)⁻¹ * (k.choose i : F) =
      (i.factorial : F)⁻¹ * ((k - i).factorial : F)⁻¹ := by
    have hcast : (k.choose i : F) * (i.factorial : F) * ((k - i).factorial : F) = (k.factorial : F) := by
      have hnat : ((k.choose i * i.factorial * (k - i).factorial : Nat) : F) = (k.factorial : F) :=
        congrArg Nat.cast hcho
      push_cast at hnat; exact hnat
    field_simp [hkf, hif, hjf]
    exact hcast
  rw [← hscalar, mul_comm (h₁ ^ i * h₂ ^ (k - i)) _,
    ← map_natCast (MvPolynomial.C : F →+* MvPolynomial α F),
    ← MvPolynomial.smul_eq_C_mul, smul_smul]

/-- Univariate truncated exponential polynomial `∑_{k=0}^d (k!)⁻¹ · P^k` in `Polynomial F`. -/
noncomputable def polyTruncExp (F : Type) [Field F] (d : Nat) (P : Polynomial F) : Polynomial F :=
  ∑ k ∈ Finset.range (d + 1), ((k.factorial : F)⁻¹) • P ^ k

/-- Univariate truncated logarithm polynomial `∑_{r=1}^d ((-1)^{r-1} / r) · X^r` in
`Polynomial F`. -/
noncomputable def polyTruncLog (F : Type) [Field F] (d : Nat) : Polynomial F :=
  ∑ r ∈ Finset.Icc 1 d, ((-1 : F) ^ (r - 1) * (r : F)⁻¹) • (Polynomial.X : Polynomial F) ^ r

/-- Derivative of `polyTruncLog F d` equals `∑_{j=0}^{d-1} (-X)^j`. -/
private theorem derivative_polyTruncLog {F : Type} [Field F] {d : Nat}
    (hinv : HasInvertibleUpTo F d) :
    Polynomial.derivative (polyTruncLog F d) =
      ∑ j ∈ Finset.range d, (-1 : F) ^ j • (Polynomial.X : Polynomial F) ^ j := by
  unfold polyTruncLog
  rw [map_sum]
  refine Finset.sum_nbij (fun r => r - 1) ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨h1, hd⟩
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ h1 r₂ h2 heq
    have a1 := (Finset.mem_Icc.mp h1).1
    have a2 := (Finset.mem_Icc.mp h2).1
    dsimp only at heq; omega
  · intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨h1, hd⟩
    rw [Polynomial.derivative_smul, Polynomial.derivative_X_pow]
    have hrne : (r : F) ≠ 0 := hinv r h1 hd
    rw [← Polynomial.smul_eq_C_mul, smul_smul]
    congr 1
    field_simp [hrne]

/-- `(1 + X) * (polyTruncLog F d)' = 1 - (-X)^d`. -/
private theorem one_add_X_mul_derivative_polyTruncLog {F : Type} [Field F] {d : Nat}
    (hinv : HasInvertibleUpTo F d) :
    (1 + Polynomial.X) * Polynomial.derivative (polyTruncLog F d) =
      1 - (-Polynomial.X : Polynomial F) ^ d := by
  rw [derivative_polyTruncLog hinv]
  have hterm : ∀ j : Nat, (-1 : F) ^ j • (Polynomial.X : Polynomial F) ^ j =
      (-Polynomial.X : Polynomial F) ^ j := by
    intro j
    rw [Polynomial.smul_eq_C_mul,
      show (-Polynomial.X : Polynomial F) = (-1 : Polynomial F) * Polynomial.X from
        neg_eq_neg_one_mul _, mul_pow]
    congr 1; simp
  simp_rw [hterm]
  have hgeom := geom_sum_mul (-Polynomial.X : Polynomial F) d
  calc (1 + Polynomial.X) * ∑ j ∈ Finset.range d, (-Polynomial.X : Polynomial F) ^ j
      = -((∑ j ∈ Finset.range d, (-Polynomial.X : Polynomial F) ^ j) * ((-Polynomial.X) - 1)) := by
        ring
    _ = -((-Polynomial.X : Polynomial F) ^ d - 1) := by rw [hgeom]
    _ = 1 - (-Polynomial.X : Polynomial F) ^ d := by ring

/-- Coefficient of `X^m` in `P ^ k` vanishes for `m < k` whenever `P.coeff 0 = 0`. -/
private theorem poly_coeff_pow_eq_zero_of_lt {F : Type} [CommSemiring F] {P : Polynomial F}
    (h0 : P.coeff 0 = 0) : ∀ k m : Nat, m < k → (P ^ k).coeff m = 0
  | 0, _, hlt => by omega
  | k + 1, m, hlt => by
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      by_cases h2 : ab.2 = 0
      · rw [h2, h0, mul_zero]
      · rw [poly_coeff_pow_eq_zero_of_lt h0 k ab.1 (by omega), zero_mul]

/-- Exact univariate identity modulo `X^{d+1}`: under `HasInvertibleUpTo F d`,
`polyTruncExp F d (polyTruncLog F d)` agrees with `1 + X` on all degrees `0 ≤ m ≤ d`. -/
theorem polyTruncExp_polyTruncLog_coeff {F : Type} [Field F] {d : Nat}
    (hinv : HasInvertibleUpTo F d) :
    ∀ m ≤ d, (polyTruncExp F d (polyTruncLog F d)).coeff m =
      (1 + Polynomial.X : Polynomial F).coeff m := by
  set L := polyTruncLog F d
  set P := polyTruncExp F d L
  have hL0 : L.coeff 0 = 0 := by
    dsimp only [L, polyTruncLog]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, ite_eq_right (by omega), smul_zero]
  have hP0 : P.coeff 0 = 1 := by
    dsimp only [P, polyTruncExp]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_smul, poly_coeff_pow_eq_zero_of_lt hL0 k 0 (by omega), smul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) hnot
  have hderiv : Polynomial.derivative P =
      (∑ k ∈ Finset.range d, ((k.factorial : F)⁻¹) • L ^ k) * Polynomial.derivative L := by
    dsimp only [P, polyTruncExp]
    rw [map_sum, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Polynomial.derivative_one, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k + 1 ≤ d := Finset.mem_range.mp hk
    rw [Polynomial.derivative_smul, Polynomial.derivative_pow]
    have hk1ne : ((k + 1 : Nat) : F) ≠ 0 := hinv (k + 1) (by omega) hkd
    have hkfne : (k.factorial : F) ≠ 0 := factorial_ne_zero_of_hasInvertibleUpTo hinv k (by omega)
    rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc, smul_mul_assoc, smul_smul,
      Nat.factorial_succ, Nat.cast_mul]
    congr 1
    field_simp [hk1ne, hkfne]
  have hdiff_eq : ∀ m < d, ((1 + Polynomial.X) * Polynomial.derivative P).coeff m = P.coeff m := by
    intro m hm
    rw [hderiv, mul_comm (∑ k ∈ Finset.range d, ((k.factorial : F)⁻¹) • L ^ k) _, ← mul_assoc,
      one_add_X_mul_derivative_polyTruncLog hinv]
    have hsub : (1 - (-Polynomial.X : Polynomial F) ^ d) *
        (∑ k ∈ Finset.range d, ((k.factorial : F)⁻¹) • L ^ k) =
        (∑ k ∈ Finset.range d, ((k.factorial : F)⁻¹) • L ^ k) -
          (-Polynomial.X : Polynomial F) ^ d *
            (∑ k ∈ Finset.range d, ((k.factorial : F)⁻¹) • L ^ k) := by ring
    rw [hsub, Polynomial.coeff_sub]
    have hkill : ((-Polynomial.X : Polynomial F) ^ d *
        (∑ k ∈ Finset.range d, ((k.factorial : F)⁻¹) • L ^ k)).coeff m = 0 := by
      rw [neg_eq_neg_one_mul, mul_pow]
      have h1 : ((-1 : Polynomial F) ^ d) = Polynomial.C ((-1 : F) ^ d) := by simp
      rw [h1, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega), mul_zero]
    rw [hkill, sub_zero]
    dsimp only [P, polyTruncExp]
    rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_smul,
      poly_coeff_pow_eq_zero_of_lt hL0 d m hm, smul_zero, add_zero]
  intro m
  induction m with
  | zero => intro _; simpa using hP0
  | succ m ih =>
      intro hm
      have hrec := hdiff_eq m (by omega)
      have hstep : ((1 + Polynomial.X) * Polynomial.derivative P).coeff m =
          ((m + 1 : Nat) : F) * P.coeff (m + 1) + (m : F) * P.coeff m := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
        cases m with
        | zero => simp
        | succ k =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
            push_cast; ring
      rw [hstep] at hrec
      have hm1_ne : ((m + 1 : Nat) : F) ≠ 0 := hinv (m + 1) (by omega) hm
      cases m with
      | zero =>
          simp only [Nat.cast_zero, zero_mul, add_zero] at hrec
          rw [show (0 + 1 : Nat) = 1 from rfl, Nat.cast_one, one_mul] at hrec
          rw [hrec, hP0, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
          simp
      | succ k =>
          have ihk := ih (by omega)
          have h1 : (1 + Polynomial.X : Polynomial F).coeff (k + 2) = 0 := by
            rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
            simp
          rw [h1]
          cases k with
          | zero =>
              have h1' : P.coeff 1 = 1 := by
                rw [ihk, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
                simp
              rw [h1'] at hrec
              rw [show (0 + 1 : Nat) = 1 from rfl, Nat.cast_one, one_mul] at hrec
              have hzero : ((1 + 1 : Nat) : F) * P.coeff 2 = 0 := by
                have := congrArg (fun z : F => z - 1) hrec
                simpa using this
              exact (mul_eq_zero.mp hzero).resolve_left hm1_ne
          | succ j =>
              have hj0 : P.coeff (j + 2) = 0 := by
                have h2 : (1 + Polynomial.X : Polynomial F).coeff (j + 2) = 0 := by
                  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
                  simp
                rwa [h2] at ihk
              rw [hj0, mul_zero, add_zero] at hrec
              exact (mul_eq_zero.mp hrec).resolve_left hm1_ne

/-- **Multivariate `exp(log(1 + u)) ≡ 1 + u` Identity (`truncExp_truncLog_truncEq`):**
Under `HasInvertibleUpTo F d`, for every polynomial `u` with zero constant term,
`TruncEq d (truncExp F d (truncLog F d u)) (1 + u)`. -/
theorem truncExp_truncLog_truncEq {α : Type*} [DecidableEq α] {F : Type} [Field F] {d : Nat}
    (hinv : HasInvertibleUpTo F d) {u : MvPolynomial α F} (hu : u.coeff 0 = 0) :
    TruncEq d (truncExp F d (truncLog F d u)) (1 + u) := by
  have haeval : truncExp F d (truncLog F d u) =
      Polynomial.aeval u (polyTruncExp F d (polyTruncLog F d)) := by
    unfold truncExp truncLog polyTruncExp polyTruncLog
    simp only [map_sum, map_smul, map_pow, Polynomial.aeval_X]
  have h1u : (1 + u : MvPolynomial α F) = Polynomial.aeval u (1 + Polynomial.X : Polynomial F) := by
    simp
  rw [haeval, h1u]
  intro μ hμ
  set Q := polyTruncExp F d (polyTruncLog F d) - (1 + Polynomial.X)
  have hQ_coeff : ∀ m ≤ d, Q.coeff m = 0 := by
    intro m hm
    dsimp only [Q]
    rw [Polynomial.coeff_sub, polyTruncExp_polyTruncLog_coeff hinv m hm, sub_self]
  have hdiff : (Polynomial.aeval u Q).coeff μ = 0 := by
    rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.coeff_smul]
    by_cases hmd : m ≤ d
    · rw [hQ_coeff m hmd, zero_smul]
    · rw [coeff_pow_eq_zero_of_lt hu m μ (by omega), smul_zero]
  have hsub : Polynomial.aeval u Q =
      Polynomial.aeval u (polyTruncExp F d (polyTruncLog F d)) -
        Polynomial.aeval u (1 + Polynomial.X : Polynomial F) := by
    dsimp only [Q]; rw [map_sub]
  rw [hsub, mv_coeff_sub] at hdiff
  exact sub_eq_zero.mp hdiff

/-- **Unbounded-Fan-In Newton–Girard Product Formula (`prod_one_add_truncEq_exp_log`):**
Under `HasInvertibleUpTo F d`, for every finite list `us` of zero-constant-term polynomials,
`∏_{u ∈ us} (1 + u)` agrees modulo degree `> d` with
`truncExp F d (∑_{r=1}^d ((-1)^{r-1} / r) · ∑_{u ∈ us} u ^ r)`. -/
theorem prod_one_add_truncEq_exp_log {α : Type*} [DecidableEq α] {F : Type} [Field F] {d : Nat}
    (hinv : HasInvertibleUpTo F d) (us : List (MvPolynomial α F))
    (hus : ∀ u ∈ us, u.coeff 0 = 0) :
    TruncEq d (us.map fun u => 1 + u).prod
      (truncExp F d (∑ r ∈ Finset.Icc 1 d,
        ((-1 : F) ^ (r - 1) * (r : F)⁻¹) • (us.map fun u => u ^ r).sum)) := by
  have harg : (∑ r ∈ Finset.Icc 1 d,
        ((-1 : F) ^ (r - 1) * (r : F)⁻¹) • (us.map fun u => u ^ r).sum) =
      (us.map (truncLog F d)).sum := by
    clear hus
    induction us with
    | nil => simp
    | cons u tl ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, Finset.sum_add_distrib, ih]
        rfl
  rw [harg]
  clear harg
  induction us with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      intro μ _
      unfold truncExp
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        rw [zero_pow hk, smul_zero, mv_coeff_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) hnot
  | cons u tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hu0 : u.coeff 0 = 0 := hus u (List.mem_cons_self)
      have htl0 : ∀ v ∈ tl, v.coeff 0 = 0 := fun v hv => hus v (List.mem_cons_of_mem u hv)
      have hlog_u0 : (truncLog F d u).coeff 0 = 0 := truncLog_coeff_zero F d hu0
      have hlog_tl0 : ((tl.map (truncLog F d)).sum).coeff 0 = 0 := by
        clear ih hus hu0 hlog_u0
        induction tl with
        | nil => simp
        | cons v vs ihv =>
            simp only [List.map_cons, List.sum_cons, mv_coeff_add]
            rw [truncLog_coeff_zero F d (htl0 v List.mem_cons_self),
              ihv (fun w hw => htl0 w (List.mem_cons_of_mem v hw)), add_zero]
      exact truncEq_trans
        (truncEq_mul (truncEq_symm (truncExp_truncLog_truncEq hinv hu0)) (ih htl0))
        (truncEq_symm (truncExp_add_truncEq hinv hlog_u0 hlog_tl0))

/-! ## Section 2: Exact Set-Multilinear Projection & Ordered-Partition Expansion -/

/-- Decidable predicate testing whether an exponent vector `μ : WordVar w →₀ Nat` is
set-multilinear on block subset `S ⊆ Fin d`. -/
def isSMMono {d : Nat} (w : WordSig d) (S : Finset (Fin d)) (μ : WordVar w →₀ Nat) : Prop :=
  (∀ i ∈ S, (∑ a : Fin (4 ^ (w i).natAbs), μ ⟨i, a⟩) = 1) ∧
  (∀ i ∉ S, ∀ a : Fin (4 ^ (w i).natAbs), μ ⟨i, a⟩ = 0)

instance instDecidableIsSMMono {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (μ : WordVar w →₀ Nat) : Decidable (isSMMono w S μ) := by
  unfold isSMMono
  infer_instance

/-- Any set-multilinear monomial on `S` has total degree exactly `S.card`. -/
theorem isSMMono_degree {d : Nat} {w : WordSig d} {S : Finset (Fin d)} {μ : WordVar w →₀ Nat}
    (h : isSMMono w S μ) : μ.degree = S.card := by
  have hsum : μ.degree = ∑ i : Fin d, ∑ a : Fin (4 ^ (w i).natAbs), μ ⟨i, a⟩ := by
    change μ.sum (fun _ e => e) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma]
  rw [hsum]
  calc ∑ i : Fin d, ∑ a : Fin (4 ^ (w i).natAbs), μ ⟨i, a⟩
      = ∑ i ∈ S, ∑ a : Fin (4 ^ (w i).natAbs), μ ⟨i, a⟩ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro i _ hi
        exact Finset.sum_eq_zero fun a _ => h.2 i hi a
    _ = ∑ _i ∈ S, 1 := Finset.sum_congr rfl fun i hi => h.1 i hi
    _ = S.card := by simp

/-- Every variable in the support of a set-multilinear monomial has exponent `1`, so its support
cardinality equals `S.card`. -/
theorem isSMMono_support_card {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    {μ : WordVar w →₀ Nat} (h : isSMMono w S μ) :
    (∀ v ∈ μ.support, μ v = 1) ∧ μ.support.card = S.card := by
  have hle1 : ∀ v ∈ μ.support, μ v = 1 := by
    intro v hv
    have hpos : 0 < μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hvS : v.1 ∈ S := by
      by_contra hnot
      have h0 : μ v = 0 := h.2 v.1 hnot v.2
      omega
    have hsum1 := h.1 v.1 hvS
    have hle : μ ⟨v.1, v.2⟩ ≤ ∑ a : Fin (4 ^ (w v.1).natAbs), μ ⟨v.1, a⟩ :=
      Finset.single_le_sum (f := fun a => μ ⟨v.1, a⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)
    change μ v ≤ _ at hle
    omega
  refine ⟨hle1, ?_⟩
  have hdeg_eq : μ.degree = μ.support.card := by
    change ∑ v ∈ μ.support, μ v = μ.support.card
    calc ∑ v ∈ μ.support, μ v = ∑ _v ∈ μ.support, 1 := Finset.sum_congr rfl hle1
      _ = μ.support.card := by simp
  rw [← hdeg_eq, isSMMono_degree h]

/-- Exact set-multilinear projection `setMultilinPart w S f`: retains precisely the monomials
satisfying `isSMMono w S`. -/
noncomputable def setMultilinPart {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) R) : MvPolynomial (WordVar w) R :=
  ∑ μ ∈ f.support.filter (isSMMono w S), MvPolynomial.monomial μ (f.coeff μ)

/-- Coefficient lookup for `setMultilinPart w S f`. -/
theorem coeff_setMultilinPart {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) R) (μ : WordVar w →₀ Nat) :
    (setMultilinPart w S f).coeff μ = if isSMMono w S μ then f.coeff μ else 0 := by
  unfold setMultilinPart
  rw [MvPolynomial.coeff_sum]
  by_cases hsm : isSMMono w S μ
  · rw [ite_eq_left hsm]
    by_cases hmem : μ ∈ f.support
    · rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hsm⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hne : ν ≠ μ := fun h => hmem (h ▸ (Finset.mem_filter.mp hν).1)
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
  · rw [ite_eq_right hsm]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hsm (h ▸ (Finset.mem_filter.mp hν).2)
    rw [MvPolynomial.coeff_monomial, ite_eq_right hne]

/-- `setMultilinPart w S f` is always `IsSetMultilinearOn w S`. -/
theorem setMultilinPart_isSetMultilinearOn {R : Type} [CommSemiring R] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) R) :
    IsSetMultilinearOn w S (setMultilinPart w S f) := by
  intro μ hμ
  have hne := MvPolynomial.mem_support_iff.mp hμ
  rw [coeff_setMultilinPart] at hne
  by_contra hnot
  change ¬ isSMMono w S μ at hnot
  rw [ite_eq_right hnot] at hne
  exact hne rfl

/-- If `f` is already `IsSetMultilinearOn w S`, then `setMultilinPart w S f = f`. -/
theorem setMultilinPart_eq_self {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {S : Finset (Fin d)} {f : MvPolynomial (WordVar w) R} (hf : IsSetMultilinearOn w S f) :
    setMultilinPart w S f = f := by
  ext μ
  rw [coeff_setMultilinPart]
  by_cases hsm : isSMMono w S μ
  · rw [ite_eq_left hsm]
  · rw [ite_eq_right hsm]
    by_contra hne
    exact hsm (hf μ (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))

/-- `setMultilinPart w S` is additive. -/
theorem setMultilinPart_add {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (f g : MvPolynomial (WordVar w) R) :
    setMultilinPart w S (f + g) = setMultilinPart w S f + setMultilinPart w S g := by
  ext μ
  simp only [mv_coeff_add, coeff_setMultilinPart]
  split_ifs <;> simp

/-- `setMultilinPart w S` respects scalar multiplication. -/
theorem setMultilinPart_smul {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (c : R) (f : MvPolynomial (WordVar w) R) :
    setMultilinPart w S (c • f) = c • setMultilinPart w S f := by
  ext μ
  simp only [MvPolynomial.coeff_smul, coeff_setMultilinPart]
  split_ifs <;> simp

/-- `setMultilinPart w S 0 = 0`. -/
@[simp] theorem setMultilinPart_zero {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) :
    setMultilinPart w S (0 : MvPolynomial (WordVar w) R) = 0 := by
  ext μ; simp [coeff_setMultilinPart]

/-- `setMultilinPart w S` distributes over `List.sum`. -/
theorem setMultilinPart_list_sum {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (fs : List (MvPolynomial (WordVar w) R)) :
    setMultilinPart w S fs.sum = (fs.map (setMultilinPart w S)).sum := by
  induction fs with
  | nil => simp
  | cons f tl ih => simp only [List.sum_cons, List.map_cons, setMultilinPart_add, ih]

/-- `setMultilinPart w S` distributes over `Finset.sum`. -/
theorem setMultilinPart_finset_sum {R : Type} [CommSemiring R] {d : Nat} {ι : Type*}
    (w : WordSig d) (S : Finset (Fin d)) (T : Finset ι) (f : ι → MvPolynomial (WordVar w) R) :
    setMultilinPart w S (∑ i ∈ T, f i) = ∑ i ∈ T, setMultilinPart w S (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, setMultilinPart_add, ih]

/-- `setMultilinPart w ∅ f = MvPolynomial.C (f.coeff 0)`. -/
theorem setMultilinPart_empty {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (f : MvPolynomial (WordVar w) R) :
    setMultilinPart w ∅ f = MvPolynomial.C (f.coeff 0) := by
  ext μ
  rw [coeff_setMultilinPart, MvPolynomial.coeff_C]
  have hiff : isSMMono w ∅ μ ↔ 0 = μ := by
    constructor
    · intro h; ext v; exact (h.2 v.1 (by simp) v.2).symm
    · rintro rfl; exact ⟨fun i hi => by simp at hi, fun _ _ _ => rfl⟩
  by_cases h0 : 0 = μ
  · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0, ← h0]
  · rw [ite_eq_right (fun h => h0 (hiff.mp h)), ite_eq_right h0]

/-- `TruncEq d` invariance of `setMultilinPart w S`. -/
theorem setMultilinPart_eq_of_truncEq {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {S : Finset (Fin d)} {f g : MvPolynomial (WordVar w) R}
    (h : TruncEq d f g) :
    setMultilinPart w S f = setMultilinPart w S g := by
  ext μ
  rw [coeff_setMultilinPart, coeff_setMultilinPart]
  by_cases hsm : isSMMono w S μ
  · rw [ite_eq_left hsm, ite_eq_left hsm]
    have hdeg : μ.degree ≤ d := by
      rw [isSMMono_degree hsm]
      exact (Finset.card_le_univ S).trans (by simp)
    exact h μ hdeg
  · rw [ite_eq_right hsm, ite_eq_right hsm]

/-- **Binary Convolution Identity (`setMultilinPart_mul`):**
`setMultilinPart w S (f * g) = ∑ T ∈ S.powerset, setMultilinPart w T f * setMultilinPart w (S \ T) g`. -/
theorem setMultilinPart_mul {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (f g : MvPolynomial (WordVar w) R) :
    setMultilinPart w S (f * g) =
      ∑ T ∈ S.powerset, setMultilinPart w T f * setMultilinPart w (S \ T) g := by
  ext μ
  rw [coeff_setMultilinPart, MvPolynomial.coeff_sum]
  by_cases hsm : isSMMono w S μ
  · rw [ite_eq_left hsm, MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
    let T₀ : Finset (Fin d) := S.filter fun i => (∑ a : Fin (4 ^ (w i).natAbs), ab.1 ⟨i, a⟩) = 1
    have hT₀_sub : T₀ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
    have htot_i : ∀ i ∈ S,
        (∑ x : Fin (4 ^ (w i).natAbs), ab.1 ⟨i, x⟩) +
          (∑ x : Fin (4 ^ (w i).natAbs), ab.2 ⟨i, x⟩) = 1 := by
      intro i hiS
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x, ab.1 ⟨i, x⟩ + ab.2 ⟨i, x⟩ = μ ⟨i, x⟩ := fun x => by
        have := congrArg (fun m : WordVar w →₀ Nat => m ⟨i, x⟩) hsum
        simpa [Finsupp.add_apply] using this
      simp_rw [hpt]
      exact hsm.1 i hiS
    have hsm1 : isSMMono w T₀ ab.1 := by
      constructor
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i hi a
        by_cases hiS : i ∈ S
        · have htot := htot_i i hiS
          have hne1 : (∑ x : Fin (4 ^ (w i).natAbs), ab.1 ⟨i, x⟩) ≠ 1 := fun h1 =>
            hi (Finset.mem_filter.mpr ⟨hiS, h1⟩)
          have h0 : (∑ x : Fin (4 ^ (w i).natAbs), ab.1 ⟨i, x⟩) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp h0 a (Finset.mem_univ a)
        · have hμ0 := hsm.2 i hiS a
          have := congrArg (fun m : WordVar w →₀ Nat => m ⟨i, a⟩) hsum
          simp only [Finsupp.add_apply, hμ0] at this; omega
    have hsm2 : isSMMono w (S \ T₀) ab.2 := by
      constructor
      · intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiT⟩
        have htot := htot_i i hiS
        have h10 : (∑ x : Fin (4 ^ (w i).natAbs), ab.1 ⟨i, x⟩) = 0 :=
          Finset.sum_eq_zero fun x _ => hsm1.2 i hiT x
        omega
      · intro i hi a
        by_cases hiS : i ∈ S
        · have hiT : i ∈ T₀ := by by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨hiS, hnot⟩)
          have h1 := hsm1.1 i hiT
          have htot := htot_i i hiS
          have h20 : (∑ x : Fin (4 ^ (w i).natAbs), ab.2 ⟨i, x⟩) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp h20 a (Finset.mem_univ a)
        · have hμ0 := hsm.2 i hiS a
          have := congrArg (fun m : WordVar w →₀ Nat => m ⟨i, a⟩) hsum
          simp only [Finsupp.add_apply, hμ0] at this; omega
    rw [Finset.sum_eq_single T₀]
    · rw [coeff_setMultilinPart, coeff_setMultilinPart, ite_eq_left hsm1, ite_eq_left hsm2]
    · intro T hT hne
      rw [coeff_setMultilinPart]
      by_cases hT1 : isSMMono w T ab.1
      · exfalso
        apply hne
        ext i
        constructor
        · intro hiT
          exact Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp hT) hiT, hT1.1 i hiT⟩
        · intro hiT0
          by_contra hiT
          have h0 : (∑ x : Fin (4 ^ (w i).natAbs), ab.1 ⟨i, x⟩) = 0 :=
            Finset.sum_eq_zero fun x _ => hT1.2 i hiT x
          have h1 := (Finset.mem_filter.mp hiT0).2
          omega
      · rw [ite_eq_right hT1, zero_mul]
    · intro hnot; exact absurd hT₀_sub hnot
  · rw [ite_eq_right hsm]
    symm
    refine Finset.sum_eq_zero fun T hT => ?_
    have hsm_prod : IsSetMultilinearOn w S
        (setMultilinPart w T f * setMultilinPart w (S \ T) g) := by
      have hunion : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hT)
      have hmul := isSetMultilinearOn_mul Finset.disjoint_sdiff
        (setMultilinPart_isSetMultilinearOn w T f)
        (setMultilinPart_isSetMultilinearOn w (S \ T) g)
      rwa [hunion] at hmul
    by_contra hne
    exact hsm (hsm_prod μ (MvPolynomial.mem_support_iff.mpr hne))

/-- Nonempty-subset ordered partition space of `S` into `r` nonempty pairwise-disjoint blocks:
represented by surjective maps `φ : ↥S → Fin r`. -/
def SurjPartitions {d : Nat} (S : Finset (Fin d)) (r : Nat) : Finset (↥S → Fin r) :=
  Finset.univ.filter fun φ => ∀ a : Fin r, ∃ x : ↥S, φ x = a

/-- Block `a : Fin r` induced by a partition map `φ : ↥S → Fin r`. -/
def partBlock {d : Nat} (S : Finset (Fin d)) {r : Nat} (φ : ↥S → Fin r) (a : Fin r) :
    Finset (Fin d) :=
  (Finset.univ.filter fun x : ↥S => φ x = a).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Cardinality of `SurjPartitions S r` is at most `r ^ S.card`. -/
theorem card_surjPartitions_le {d : Nat} (S : Finset (Fin d)) (r : Nat) :
    (SurjPartitions S r).card ≤ r ^ S.card := by
  calc (SurjPartitions S r).card
      ≤ Fintype.card (↥S → Fin r) := Finset.card_le_univ _
    _ = r ^ S.card := by simp [Fintype.card_pi]

/-- Every block of `φ ∈ SurjPartitions S r` is nonempty. -/
theorem partBlock_nonempty {d : Nat} {S : Finset (Fin d)} {r : Nat} {φ : ↥S → Fin r}
    (hφ : φ ∈ SurjPartitions S r) (a : Fin r) : (partBlock S φ a).Nonempty := by
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hφ).2 a
  exact ⟨x.1, Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩⟩

/-- Distinct blocks of `φ : ↥S → Fin r` are disjoint. -/
theorem partBlock_disjoint {d : Nat} (S : Finset (Fin d)) {r : Nat} (φ : ↥S → Fin r)
    {a b : Fin r} (hab : a ≠ b) : Disjoint (partBlock S φ a) (partBlock S φ b) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨y, hy, hyx⟩
  have hxy : y = x := Subtype.ext hyx
  subst hxy
  exact hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

/-- The fold-union of `partBlock S φ` over `List.finRange r` equals `S`. -/
theorem partBlock_foldr_union {d : Nat} (S : Finset (Fin d)) {r : Nat} (φ : ↥S → Fin r) :
    (List.finRange r).foldr (fun a acc => partBlock S φ a ∪ acc) ∅ = S := by
  have hmem : ∀ (ls : List (Fin r)) (i : Fin d),
      i ∈ ls.foldr (fun a acc => partBlock S φ a ∪ acc) ∅ ↔ ∃ a ∈ ls, i ∈ partBlock S φ a := by
    intro ls i
    induction ls with
    | nil => simp
    | cons a tl ih => simp [Finset.mem_union, ih]
  ext i
  rw [hmem]
  constructor
  · rintro ⟨a, _, hi⟩
    rcases Finset.mem_map.mp hi with ⟨x, _, rfl⟩
    exact x.2
  · intro hi
    refine ⟨φ ⟨i, hi⟩, List.mem_finRange _, ?_⟩
    exact Finset.mem_map.mpr
      ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- **Ordered-Partition Expansion for Products of Zero-Constant-Term Polynomials
(`setMultilinPart_fin_prod`):**
If every polynomial `f a` (`a : Fin r`) has zero constant term, then for every `S : Finset (Fin d)`:
`setMultilinPart w S (∏ a, f a) = ∑ φ ∈ SurjPartitions S r, ∏ a, setMultilinPart w (partBlock S φ a) (f a)`. -/
theorem setMultilinPart_fin_prod {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d) :
    ∀ (r : Nat) (S : Finset (Fin d)) (f : Fin r → MvPolynomial (WordVar w) R),
      (∀ a : Fin r, (f a).coeff 0 = 0) →
      setMultilinPart w S (∏ a : Fin r, f a) =
        ∑ φ ∈ SurjPartitions S r, ∏ a : Fin r, setMultilinPart w (partBlock S φ a) (f a) := by
  intro r
  induction r with
  | zero =>
      intro S f _
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      by_cases hS : S = ∅
      · subst hS
        have h1 : setMultilinPart w ∅ (1 : MvPolynomial (WordVar w) R) = 1 := by
          rw [setMultilinPart_empty, MvPolynomial.coeff_one, ite_eq_left rfl, map_one]
        rw [h1]
        have hsurj : SurjPartitions (∅ : Finset (Fin d)) 0 = Finset.univ := by
          ext φ; simp [SurjPartitions]
        rw [hsurj, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
        simp
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have h0 : setMultilinPart w S (1 : MvPolynomial (WordVar w) R) = 0 := by
          ext μ
          rw [coeff_setMultilinPart, mv_coeff_zero]
          by_cases hsm : isSMMono w S μ
          · rw [ite_eq_left hsm]
            have hdeg := isSMMono_degree hsm
            have hcard : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
            have hne0 : 0 ≠ μ := fun h => by rw [← h] at hdeg; simp at hdeg; omega
            rw [MvPolynomial.coeff_one, ite_eq_right hne0]
          · rw [ite_eq_right hsm]
        have hempty : SurjPartitions S 0 = ∅ := by
          ext φ; simp only [SurjPartitions, Finset.mem_filter, Finset.notMem_empty, iff_false]
          exact fun _ => Fin.elim0 (φ ⟨i₀, hi₀⟩)
        rw [h0, hempty, Finset.sum_empty]
  | succ r ih =>
      intro S f hf0
      rw [Fin.prod_univ_succ, setMultilinPart_mul]
      have hT_empty : setMultilinPart w ∅ (f 0) = 0 := by
        rw [setMultilinPart_empty, hf0 0, map_zero]
      have hdrop0 : (∑ T ∈ S.powerset, setMultilinPart w T (f 0) *
          setMultilinPart w (S \ T) (∏ a : Fin r, f a.succ)) =
          ∑ T ∈ S.powerset.filter Finset.Nonempty,
            setMultilinPart w T (f 0) *
              ∑ ψ ∈ SurjPartitions (S \ T) r,
                ∏ a : Fin r, setMultilinPart w (partBlock (S \ T) ψ a) (f a.succ) := by
        have hsub : (∑ T ∈ S.powerset, setMultilinPart w T (f 0) *
            setMultilinPart w (S \ T) (∏ a : Fin r, f a.succ)) =
            ∑ T ∈ S.powerset.filter Finset.Nonempty,
              setMultilinPart w T (f 0) * setMultilinPart w (S \ T) (∏ a : Fin r, f a.succ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro T hT hnot
          have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
            hnot (Finset.mem_filter.mpr ⟨hT, hne⟩)
          rw [hTe, hT_empty, zero_mul]
        rw [hsub]
        refine Finset.sum_congr rfl fun T _ => by
          rw [ih (S \ T) (fun a => f a.succ) (fun a => hf0 a.succ)]
      rw [hdrop0]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij
        (fun p : (T : Finset (Fin d)) × (↥(S \ T) → Fin r) =>
          (fun x : ↥S => if hx : x.1 ∈ p.1 then (0 : Fin (r + 1))
            else (p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).succ))
        ?_ ?_ ?_ ?_
      · rintro ⟨T, ψ⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
        rcases hp with ⟨⟨hTS, hTne⟩, hψ⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
        refine Fin.cases ?_ ?_ a
        · obtain ⟨i0, hi0⟩ := hTne
          exact ⟨⟨i0, hTS hi0⟩, dite_eq_left hi0⟩
        · intro a'
          obtain ⟨⟨i0, hi0⟩, hψa⟩ := (Finset.mem_filter.mp hψ).2 a'
          rcases Finset.mem_sdiff.mp hi0 with ⟨hiS, hiT⟩
          refine ⟨⟨i0, hiS⟩, ?_⟩
          dsimp only; rw [dite_eq_right hiT, hψa]
      · rintro ⟨T₁, ψ₁⟩ h1 ⟨T₂, ψ₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_powerset] at h1 h2
        have hT : T₁ = T₂ := by
          ext i
          constructor
          · intro hi1
            have hpt := congrFun heq ⟨i, h1.1.1 hi1⟩
            dsimp only at hpt; rw [dite_eq_left hi1] at hpt
            by_contra hi2; rw [dite_eq_right hi2] at hpt
            exact Fin.succ_ne_zero _ hpt.symm
          · intro hi2
            have hpt := congrFun heq ⟨i, h2.1.1 hi2⟩
            dsimp only at hpt; rw [dite_eq_left hi2] at hpt
            by_contra hi1; rw [dite_eq_right hi1] at hpt
            exact Fin.succ_ne_zero _ hpt
        subst hT
        refine Sigma.ext rfl (heq_of_eq (funext fun x => ?_))
        rcases Finset.mem_sdiff.mp x.2 with ⟨hxS, hxT⟩
        have hpt := congrFun heq ⟨x.1, hxS⟩
        dsimp only at hpt; rw [dite_eq_right hxT, dite_eq_right hxT] at hpt
        exact Fin.succ_injective _ hpt
      · intro φ hφ
        let T := partBlock S φ 0
        have hTS : T ⊆ S := fun i hi => by rcases Finset.mem_map.mp hi with ⟨x, _, rfl⟩; exact x.2
        have hTne : T.Nonempty := partBlock_nonempty hφ 0
        let ψ : ↥(S \ T) → Fin r := fun x =>
          have hne0 : φ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ ≠ 0 := fun h0 =>
            (Finset.mem_sdiff.mp x.2).2 (Finset.mem_map.mpr
              ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩)
          (φ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩).pred hne0
        refine ⟨⟨T, ψ⟩, ?_, ?_⟩
        · simp only [SurjPartitions, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
            Finset.mem_powerset]
          refine ⟨⟨hTS, hTne⟩, Finset.mem_univ _, fun a => ?_⟩
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hφ).2 a.succ
          have hxT : x.1 ∉ T := fun hmem => by
            rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩
            have : y = x := Subtype.ext hyx; subst this
            exact Fin.succ_ne_zero a (hx.symm.trans (Finset.mem_filter.mp hy).2)
          refine ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxT⟩⟩, ?_⟩
          dsimp only [ψ]; apply Fin.succ_injective; rw [Fin.succ_pred]; exact hx
        · funext x
          dsimp only
          by_cases hxT : x.1 ∈ T
          · rw [dite_eq_left hxT]
            rcases Finset.mem_map.mp hxT with ⟨y, hy, hyx⟩
            have : y = x := Subtype.ext hyx; subst this
            exact (Finset.mem_filter.mp hy).2.symm
          · rw [dite_eq_right hxT]; dsimp only [ψ]; exact Fin.succ_pred _ _
      · rintro ⟨T, ψ⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
        rcases hp with ⟨⟨hTS, _⟩, _⟩
        let φ : ↥S → Fin (r + 1) := fun x =>
          if hx : x.1 ∈ T then 0 else (ψ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).succ
        change setMultilinPart w T (f 0) *
            ∏ a : Fin r, setMultilinPart w (partBlock (S \ T) ψ a) (f a.succ) =
          ∏ a : Fin (r + 1), setMultilinPart w (partBlock S φ a) (f a)
        rw [Fin.prod_univ_succ]
        have hb0 : partBlock S φ 0 = T := by
          ext i
          simp only [partBlock, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            by_contra hxT
            dsimp only [φ] at hx; rw [dite_eq_right hxT] at hx
            exact Fin.succ_ne_zero _ hx
          · intro hiT; exact ⟨⟨i, hTS hiT⟩, by dsimp only [φ]; rw [dite_eq_left hiT], rfl⟩
        have hba : ∀ a : Fin r, partBlock S φ a.succ = partBlock (S \ T) ψ a := by
          intro a; ext i
          simp only [partBlock, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxT : x.1 ∉ T := fun hmem => by
              dsimp only [φ] at hx; rw [dite_eq_left hmem] at hx
              exact Fin.succ_ne_zero _ hx.symm
            dsimp only [φ] at hx; rw [dite_eq_right hxT] at hx
            exact ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxT⟩⟩, Fin.succ_injective _ hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            rcases Finset.mem_sdiff.mp x.2 with ⟨hxS, hxT⟩
            exact ⟨⟨x.1, hxS⟩, by dsimp only [φ]; rw [dite_eq_right hxT]; exact congrArg Fin.succ hx, rfl⟩
        rw [hb0]; congr 1
        refine Finset.prod_congr rfl fun a _ => by rw [hba a]

/-! ## Section 3: Unrestricted Constant-Depth-`Δ` to Set-Multilinear Escalation -/

/-- Variable-or-zero polynomial evaluation induced by `φ : Fin n → Option (WordVar w)`. -/
noncomputable def optVarEval {R : Type} [CommSemiring R] {n d : Nat} {w : WordSig d}
    (φ : Fin n → Option (WordVar w)) : Fin n → MvPolynomial (WordVar w) R := fun v =>
  match φ v with
  | some x => MvPolynomial.X x
  | none => 0

/-- Per-gate size overhead multiplier `lstConvOverhead d = 8 * (2 * d + 2) ^ (d + 2)` in the
unrestricted constant-depth-`Δ` to set-multilinear compilation. -/
def lstConvOverhead (d : Nat) : Nat :=
  8 * (2 * d + 2) ^ (d + 2)

/-- `1 ≤ lstConvOverhead d` for every `d`. -/
theorem one_le_lstConvOverhead (d : Nat) : 1 ≤ lstConvOverhead d := by
  unfold lstConvOverhead
  have : 1 ≤ (2 * d + 2) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Local well-formedness of a prefix gate list `gs` (without specifying `out`). -/
def GatesWF {R : Type} {d : Nat} {w : WordSig d} (gs : List (SetMultilinGate R w)) : Prop :=
  ∀ i (hi : i < gs.length), (gs[i]'hi).WellFormed ⟨gs, 0⟩ i

/-- Prefix monotonicity: appending gates preserves `wireSet`, `evalWire`, and `wireProdDepth`
for all existing wires `i < gs.length`. -/
private theorem prefix_preserve {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (gs extra : List (SetMultilinGate R w)) :
    (∀ i < gs.length,
      (SetMultilinAlgCircuit.mk (gs ++ extra) 0).wireSet i =
        (SetMultilinAlgCircuit.mk gs 0).wireSet i) ∧
    (∀ i < gs.length,
      (SetMultilinAlgCircuit.mk (gs ++ extra) 0).evalWire i =
        (SetMultilinAlgCircuit.mk gs 0).evalWire i) ∧
    (∀ i < gs.length,
      (SetMultilinAlgCircuit.mk (gs ++ extra) 0).wireProdDepth i =
        (SetMultilinAlgCircuit.mk gs 0).wireProdDepth i) := by
  have hprefix_eval : ∀ (a b : List (SetMultilinGate R w)),
      ∃ rest, evalSetMultilinPrefix (b.reverse ++ a.reverse) =
        evalSetMultilinPrefix a.reverse ++ rest := by
    intro a b
    induction b using List.reverseRecOn with
    | nil => exact ⟨[], by simp⟩
    | append_singleton bs g ih =>
        obtain ⟨rest, hrest⟩ := ih
        have hrev : (bs ++ [g]).reverse ++ a.reverse = g :: (bs.reverse ++ a.reverse) := by simp
        rw [hrev, evalSetMultilinPrefix, hrest, List.append_assoc]
        exact ⟨_, rfl⟩
  have hprefix_pd : ∀ (a b : List (SetMultilinGate R w)),
      ∃ rest, setMultilinProdDepthPrefix (b.reverse ++ a.reverse) =
        setMultilinProdDepthPrefix a.reverse ++ rest := by
    intro a b
    induction b using List.reverseRecOn with
    | nil => exact ⟨[], by simp⟩
    | append_singleton bs g ih =>
        obtain ⟨rest, hrest⟩ := ih
        have hrev : (bs ++ [g]).reverse ++ a.reverse = g :: (bs.reverse ++ a.reverse) := by simp
        rw [hrev, setMultilinProdDepthPrefix, hrest, List.append_assoc]
        exact ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp only [SetMultilinAlgCircuit.wireSet, List.getElem?_append_left hi]
  · intro i hi
    obtain ⟨rest, hrest⟩ := hprefix_eval gs extra
    simp only [SetMultilinAlgCircuit.evalWire, SetMultilinAlgCircuit.wireVals, List.reverse_append, hrest]
    have hlen : (evalSetMultilinPrefix gs.reverse).length = gs.length := by
      rw [evalSetMultilinPrefix_length, List.length_reverse]
    exact polyAt_append_left _ _ (by omega)
  · intro i hi
    obtain ⟨rest, hrest⟩ := hprefix_pd gs extra
    simp only [SetMultilinAlgCircuit.wireProdDepth, SetMultilinAlgCircuit.wireProdDepths,
      List.reverse_append, hrest]
    have hlen : (setMultilinProdDepthPrefix gs.reverse).length = gs.length := by
      rw [setMultilinProdDepthPrefix_length, List.length_reverse]
    exact natAt_append_left _ _ (by omega)

/-- Helper: fold-union of `wireSet` is preserved when two circuits agree on `wireSet` for all
members of `ins`. -/
private theorem foldr_wireSet_congr {R : Type} {d : Nat} {w : WordSig d}
    (C₁ C₂ : SetMultilinAlgCircuit R w) (ins : List Nat)
    (h : ∀ j ∈ ins, C₁.wireSet j = C₂.wireSet j) :
    ins.foldr (fun j acc => C₁.wireSet j ∪ acc) ∅ =
      ins.foldr (fun j acc => C₂.wireSet j ∪ acc) ∅ := by
  induction ins with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.foldr_cons, h a List.mem_cons_self,
        ih (fun j hj => h j (List.mem_cons_of_mem a hj))]

/-- Appending a single locally well-formed gate `g` to a `GatesWF` list `gs` yields a `GatesWF`
list `gs ++ [g]` whose new wire `gs.length` has the exact expected `wireSet`, `evalWire`, and
`wireProdDepth`. -/
private theorem append_one_gate_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {gs : List (SetMultilinGate R w)} (hWF : GatesWF gs) (g : SetMultilinGate R w)
    (hg : g.WellFormed ⟨gs, 0⟩ gs.length) :
    let gs' := gs ++ [g]
    GatesWF gs' ∧
    (SetMultilinAlgCircuit.mk gs' 0).wireSet gs.length = g.blockSet ∧
    (SetMultilinAlgCircuit.mk gs' 0).evalWire gs.length =
      evalSetMultilinGate (SetMultilinAlgCircuit.mk gs 0).wireVals g ∧
    (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth gs.length =
      setMultilinGateProdDepth (SetMultilinAlgCircuit.mk gs 0).wireProdDepths g := by
  intro gs'
  have hpres := prefix_preserve gs [g]
  have hWF_gate : ∀ (k : Nat) (hk : k ≤ gs.length) (gt : SetMultilinGate R w),
      gt.WellFormed ⟨gs, 0⟩ k → gt.WellFormed ⟨gs', 0⟩ k := by
    intro k hk gt hgt
    cases gt with
    | const _ => trivial
    | var _ _ => trivial
    | smul c S j =>
        exact ⟨hgt.1, by rw [hpres.1 j (by have := hgt.1; omega)]; exact hgt.2⟩
    | sum S ins =>
        intro j hj; exact ⟨(hgt j hj).1, by rw [hpres.1 j (by have := (hgt j hj).1; omega)]; exact (hgt j hj).2⟩
    | prod S ins =>
        have hws_eq : ∀ j ∈ ins, (SetMultilinAlgCircuit.mk gs' 0).wireSet j =
            (SetMultilinAlgCircuit.mk gs 0).wireSet j := fun j hj =>
          hpres.1 j (by have := (hgt.1 j hj).1; omega)
        refine ⟨fun j hj => ⟨(hgt.1 j hj).1, by rw [hws_eq j hj]; exact (hgt.1 j hj).2⟩, ?_, ?_⟩
        · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hgt.2.1
          rw [hws_eq a ha, hws_eq b hb]; exact hab
        · rw [foldr_wireSet_congr _ _ ins hws_eq, hgt.2.2]
  have hWF' : GatesWF gs' := by
    intro i hi
    have hlen : gs'.length = gs.length + 1 := by simp [gs']
    by_cases hilt : i < gs.length
    · rw [List.getElem_append_left hilt]
      exact hWF_gate i (Nat.le_of_lt hilt) _ (hWF i hilt)
    · have hi_eq : i = gs.length := by omega
      subst hi_eq
      rw [show gs'[gs.length]'hi = g by simp [gs']]
      exact hWF_gate gs.length le_rfl g hg
  refine ⟨hWF', ?_, ?_, ?_⟩
  · simp [gs', SetMultilinAlgCircuit.wireSet]
  · simp only [gs', SetMultilinAlgCircuit.evalWire, SetMultilinAlgCircuit.wireVals,
      List.reverse_append, List.reverse_singleton, List.singleton_append, evalSetMultilinPrefix]
    have hlen : (evalSetMultilinPrefix gs.reverse).length = gs.length := by
      rw [evalSetMultilinPrefix_length, List.length_reverse]
    simp [polyAt, hlen]
  · simp only [gs', SetMultilinAlgCircuit.wireProdDepth, SetMultilinAlgCircuit.wireProdDepths,
      List.reverse_append, List.reverse_singleton, List.singleton_append, setMultilinProdDepthPrefix]
    have hlen : (setMultilinProdDepthPrefix gs.reverse).length = gs.length := by
      rw [setMultilinProdDepthPrefix_length, List.length_reverse]
    simp [natAt, hlen]

/-- Generic list-threading combinator for append-only `SetMultilinGate` builders: given a
per-element builder `step` appending `≤ cost` gates to any extension `gs ++ prev` and returning
one wire satisfying `(wireSet, wireProdDepth ≤ D, evalWire = target x)`, builds a single combined
extension `extra` (`extra.length ≤ ls.length * cost`) and wire map `W : ι → Nat` for all `x ∈ ls`. -/
private theorem extend_for_list {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {ι : Type*} [DecidableEq ι] (gs : List (SetMultilinGate R w)) (hWF : GatesWF gs)
    (ls : List ι) (cost : Nat)
    (blockOf : ι → Finset (Fin d)) (depthOf : ι → Nat) (targetOf : ι → MvPolynomial (WordVar w) R)
    (step : ∀ (x : ι) (_hx : x ∈ ls) (prev : List (SetMultilinGate R w)),
      GatesWF (gs ++ prev) →
      ∃ (ex : List (SetMultilinGate R w)) (u : Nat),
        let gs' := (gs ++ prev) ++ ex
        ex.length ≤ cost ∧
        GatesWF gs' ∧
        u < gs'.length ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireSet u = blockOf x ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth u ≤ depthOf x ∧
        (SetMultilinAlgCircuit.mk gs' 0).evalWire u = targetOf x) :
    ∃ (extra : List (SetMultilinGate R w)) (W : ι → Nat),
      let gs' := gs ++ extra
      extra.length ≤ ls.length * cost ∧
      GatesWF gs' ∧
      ∀ x ∈ ls,
        W x < gs'.length ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireSet (W x) = blockOf x ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth (W x) ≤ depthOf x ∧
        (SetMultilinAlgCircuit.mk gs' 0).evalWire (W x) = targetOf x := by
  induction ls with
  | nil => exact ⟨[], fun _ => 0, by simp, by simpa using hWF, fun _ h => by cases h⟩
  | cons a tl ih =>
      obtain ⟨ex1, W1, hlen1, hWF1, hok1⟩ :=
        ih (fun x hx prev hwf => step x (List.mem_cons_of_mem a hx) prev hwf)
      obtain ⟨ex2, u, hlen2, hWF2, hu_lt, hu_ws, hu_pd, hu_ev⟩ :=
        step a List.mem_cons_self ex1 hWF1
      have hpres := prefix_preserve (gs ++ ex1) ex2
      have hassoc : gs ++ (ex1 ++ ex2) = (gs ++ ex1) ++ ex2 := (List.append_assoc _ _ _).symm
      refine ⟨ex1 ++ ex2, fun x => if x = a then u else W1 x, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega
      · rwa [hassoc]
      · intro x hx
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, hassoc]
          exact ⟨hu_lt, hu_ws, hu_pd, hu_ev⟩
        · simp only [hxa, ↓reduceIte, hassoc]
          have hxtl : x ∈ tl := (List.mem_cons.mp hx).resolve_left hxa
          have h1 := hok1 x hxtl
          refine ⟨by rw [List.length_append]; exact Nat.lt_of_lt_of_le h1.1 (Nat.le_add_right _ _),
            ?_, ?_, ?_⟩
          · rw [hpres.1 _ h1.1]; exact h1.2.1
          · rw [hpres.2.2 _ h1.1]; exact h1.2.2.1
          · rw [hpres.2.1 _ h1.1]; exact h1.2.2.2

/-- Helper: sum of `f` mapped over `s.toList` equals `∑ x ∈ s, f x`. -/
private theorem list_sum_map_toList {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → M) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Helper: filtering by `p` and `!p` yields a permutation of the original list. -/
private theorem list_perm_filter_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (fun x => !p x))
  | [] => List.Perm.nil
  | a :: tl => by
      have ih := list_perm_filter_not p tl
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact (List.Perm.cons a ih).trans List.perm_middle.symm
      · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_append]
        exact List.Perm.cons a ih

/-- Generic linear-combination builder over a finite index set `ι`: appends at most `T.card + 1`
gates (`smul` + one `sum`) computing `∑ x ∈ T, coeff x • evalWire (wIdx x)` with block set `S`
and product-depth `≤ D`. -/
private theorem extend_linComb {F : Type} [Field F] {d : Nat} {w : WordSig d} {ι : Type*}
    [DecidableEq ι] (gs : List (SetMultilinGate F w)) (hWF : GatesWF gs)
    (S : Finset (Fin d)) (D : Nat) (T : Finset ι) (coeff : ι → F) (wIdx : ι → Nat)
    (hw_ok : ∀ x ∈ T, wIdx x < gs.length ∧
      (SetMultilinAlgCircuit.mk gs 0).wireSet (wIdx x) = S ∧
      (SetMultilinAlgCircuit.mk gs 0).wireProdDepth (wIdx x) ≤ D) :
    ∃ (extra : List (SetMultilinGate F w)) (out : Nat),
      let gs' := gs ++ extra
      extra.length ≤ T.card + 1 ∧
      GatesWF gs' ∧
      out < gs'.length ∧
      (SetMultilinAlgCircuit.mk gs' 0).wireSet out = S ∧
      (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth out ≤ D ∧
      (SetMultilinAlgCircuit.mk gs' 0).evalWire out =
        ∑ x ∈ T, coeff x • (SetMultilinAlgCircuit.mk gs 0).evalWire (wIdx x) := by
  obtain ⟨ex1, W1, hlen1, hWF1, hok1⟩ := extend_for_list gs hWF T.toList 1
    (fun _ => S) (fun _ => D)
    (fun x => coeff x • (SetMultilinAlgCircuit.mk gs 0).evalWire (wIdx x))
    (fun x hx prev hwf => by
      have hxm := hw_ok x (Finset.mem_toList.mp hx)
      have hpres := prefix_preserve gs prev
      let g : SetMultilinGate F w := .smul (coeff x) S (wIdx x)
      have hg : g.WellFormed ⟨gs ++ prev, 0⟩ (gs ++ prev).length :=
        ⟨by simp; omega, by rw [hpres.1 _ hxm.1]; exact hxm.2.1⟩
      have happ := append_one_gate_spec hwf g hg
      refine ⟨[g], (gs ++ prev).length, le_rfl, happ.1, by simp, happ.2.1, ?_, ?_⟩
      · rw [happ.2.2.2]
        change (SetMultilinAlgCircuit.mk (gs ++ prev) 0).wireProdDepth (wIdx x) ≤ D
        rw [hpres.2.2 _ hxm.1]; exact hxm.2.2
      · rw [happ.2.2.1]
        change coeff x • (SetMultilinAlgCircuit.mk (gs ++ prev) 0).evalWire (wIdx x) = _
        rw [hpres.2.1 _ hxm.1])
  let ws1 : List Nat := T.toList.map W1
  let gsum : SetMultilinGate F w := .sum S ws1
  have hgsum : gsum.WellFormed ⟨gs ++ ex1, 0⟩ (gs ++ ex1).length := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    exact ⟨(hok1 x hx).1, (hok1 x hx).2.1⟩
  have happ := append_one_gate_spec hWF1 gsum hgsum
  have hassoc : gs ++ (ex1 ++ [gsum]) = (gs ++ ex1) ++ [gsum] := (List.append_assoc _ _ _).symm
  refine ⟨ex1 ++ [gsum], (gs ++ ex1).length, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, Finset.length_toList, mul_one] at hlen1 ⊢
    omega
  · rw [hassoc]; exact happ.1
  · rw [hassoc]; simp
  · rw [hassoc]; exact happ.2.1
  · rw [hassoc, happ.2.2.2]
    simp only [gsum, setMultilinGateProdDepth, listMax_le_iff, List.mem_map]
    rintro _ ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    exact (hok1 x hx).2.2.1
  · rw [hassoc, happ.2.2.1]
    simp only [gsum, evalSetMultilinGate, ws1, List.map_map]
    have hcongr : T.toList.map (polyAt (SetMultilinAlgCircuit.mk (gs ++ ex1) 0).wireVals ∘ W1) =
        T.toList.map (fun x => coeff x • (SetMultilinAlgCircuit.mk gs 0).evalWire (wIdx x)) :=
      List.map_congr_left fun x hx => (hok1 x hx).2.2.2
    rw [hcongr, list_sum_map_toList]

/-- Product-of-partitions builder: appends at most `r ^ S.card + 1` gates computing
`∑ φ ∈ SurjPartitions S r, ∏ a : Fin r, evalWire (wFac a (partBlock S φ a))` with block set `S`
and product-depth `≤ D + 1`. -/
private theorem extend_partition_prod_sum {F : Type} [Field F] {d : Nat} {w : WordSig d}
    (gs : List (SetMultilinGate F w)) (hWF : GatesWF gs)
    (S : Finset (Fin d)) (r D : Nat) (wFac : Fin r → Finset (Fin d) → Nat)
    (hw_ok : ∀ (a : Fin r) (B : Finset (Fin d)), B.Nonempty →
      wFac a B < gs.length ∧
      (SetMultilinAlgCircuit.mk gs 0).wireSet (wFac a B) = B ∧
      (SetMultilinAlgCircuit.mk gs 0).wireProdDepth (wFac a B) ≤ D) :
    ∃ (extra : List (SetMultilinGate F w)) (out : Nat),
      let gs' := gs ++ extra
      extra.length ≤ r ^ S.card + 1 ∧
      GatesWF gs' ∧
      out < gs'.length ∧
      (SetMultilinAlgCircuit.mk gs' 0).wireSet out = S ∧
      (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth out ≤ D + 1 ∧
      (SetMultilinAlgCircuit.mk gs' 0).evalWire out =
        ∑ φ ∈ SurjPartitions S r,
          ∏ a : Fin r, (SetMultilinAlgCircuit.mk gs 0).evalWire (wFac a (partBlock S φ a)) := by
  obtain ⟨ex1, W1, hlen1, hWF1, hok1⟩ := extend_for_list gs hWF (SurjPartitions S r).toList 1
    (fun _ => S) (fun _ => D + 1)
    (fun φ => ∏ a : Fin r, (SetMultilinAlgCircuit.mk gs 0).evalWire (wFac a (partBlock S φ a)))
    (fun φ hφ_list prev hwf => by
      have hφ : φ ∈ SurjPartitions S r := Finset.mem_toList.mp hφ_list
      have hpres := prefix_preserve gs prev
      let ins : List Nat := (List.finRange r).map fun a => wFac a (partBlock S φ a)
      let g : SetMultilinGate F w := .prod S ins
      have hins_ws : ∀ a : Fin r,
          (SetMultilinAlgCircuit.mk (gs ++ prev) 0).wireSet (wFac a (partBlock S φ a)) =
            partBlock S φ a := fun a => by
        have ha := hw_ok a (partBlock S φ a) (partBlock_nonempty hφ a)
        rw [hpres.1 _ ha.1]; exact ha.2.1
      have hg : g.WellFormed ⟨gs ++ prev, 0⟩ (gs ++ prev).length := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj; rcases List.mem_map.mp hj with ⟨a, _, rfl⟩
          have ha := hw_ok a (partBlock S φ a) (partBlock_nonempty hφ a)
          exact ⟨by simp; omega, by rw [hins_ws a]; exact partBlock_nonempty hφ a⟩
        · rw [List.pairwise_map]
          refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_finRange r)
          rw [hins_ws a, hins_ws b]; exact partBlock_disjoint S φ hab
        · have hfold : ∀ (as : List (Fin r)),
              (as.map fun a => wFac a (partBlock S φ a)).foldr
                (fun j acc => (SetMultilinAlgCircuit.mk (gs ++ prev) 0).wireSet j ∪ acc) ∅ =
              as.foldr (fun a acc => partBlock S φ a ∪ acc) ∅ := by
            intro as; induction as with
            | nil => rfl
            | cons a tl iht => simp only [List.map_cons, List.foldr_cons, hins_ws a, iht]
          rw [hfold, partBlock_foldr_union]
      have happ := append_one_gate_spec hwf g hg
      refine ⟨[g], (gs ++ prev).length, le_rfl, happ.1, by simp, happ.2.1, ?_, ?_⟩
      · rw [happ.2.2.2]
        simp only [g, setMultilinGateProdDepth]
        refine Nat.add_le_add_right (listMax_le_iff.mpr ?_) 1
        simp only [List.mem_map]
        rintro _ ⟨j, hj, rfl⟩
        rcases List.mem_map.mp hj with ⟨a, _, rfl⟩
        have ha := hw_ok a (partBlock S φ a) (partBlock_nonempty hφ a)
        change (SetMultilinAlgCircuit.mk (gs ++ prev) 0).wireProdDepth _ ≤ D
        rw [hpres.2.2 _ ha.1]; exact ha.2.2
      · rw [happ.2.2.1]
        simp only [g, evalSetMultilinGate, ins, List.map_map]
        have hcongr : (List.finRange r).map
            (polyAt (SetMultilinAlgCircuit.mk (gs ++ prev) 0).wireVals ∘
              fun a => wFac a (partBlock S φ a)) =
            (List.finRange r).map
              (fun a => (SetMultilinAlgCircuit.mk gs 0).evalWire (wFac a (partBlock S φ a))) :=
          List.map_congr_left fun a _ =>
            hpres.2.1 _ (hw_ok a (partBlock S φ a) (partBlock_nonempty hφ a)).1
        rw [hcongr, ← List.ofFn_eq_map, List.prod_ofFn])
  let ws1 : List Nat := (SurjPartitions S r).toList.map W1
  let gsum : SetMultilinGate F w := .sum S ws1
  have hgsum : gsum.WellFormed ⟨gs ++ ex1, 0⟩ (gs ++ ex1).length := by
    intro u hu; rcases List.mem_map.mp hu with ⟨φ, hφ, rfl⟩
    exact ⟨(hok1 φ hφ).1, (hok1 φ hφ).2.1⟩
  have happ := append_one_gate_spec hWF1 gsum hgsum
  have hassoc : gs ++ (ex1 ++ [gsum]) = (gs ++ ex1) ++ [gsum] := (List.append_assoc _ _ _).symm
  refine ⟨ex1 ++ [gsum], (gs ++ ex1).length, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard := card_surjPartitions_le S r
    simp only [List.length_append, List.length_singleton, Finset.length_toList, mul_one] at hlen1 ⊢
    omega
  · rw [hassoc]; exact happ.1
  · rw [hassoc]; simp
  · rw [hassoc]; exact happ.2.1
  · rw [hassoc, happ.2.2.2]
    simp only [gsum, setMultilinGateProdDepth, listMax_le_iff, List.mem_map]
    rintro _ ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hu with ⟨φ, hφ, rfl⟩
    exact (hok1 φ hφ).2.2.1
  · rw [hassoc, happ.2.2.1]
    simp only [gsum, evalSetMultilinGate, ws1, List.map_map]
    have hcongr : (SurjPartitions S r).toList.map
        (polyAt (SetMultilinAlgCircuit.mk (gs ++ ex1) 0).wireVals ∘ W1) =
        (SurjPartitions S r).toList.map (fun φ =>
          ∏ a : Fin r, (SetMultilinAlgCircuit.mk gs 0).evalWire (wFac a (partBlock S φ a))) :=
      List.map_congr_left fun φ hφ => (hok1 φ hφ).2.2.2
    rw [hcongr, list_sum_map_toList]

/-- Helper: compile a single `prod inputs` gate into `2 ^ d` set-multilinear wires using
`prod_one_add_truncEq_exp_log` and `setMultilinPart_fin_prod`, increasing product-depth by at
most `+2` and adding at most `(inputs.length + 1) * lstConvOverhead d` gates. -/
private theorem compile_prod_gate_step {F : Type} [Field F] {n d : Nat} {w : WordSig d}
    (hinv : HasInvertibleUpTo F d) (φ : Fin n → Option (WordVar w))
    (gs : List (SetMultilinGate F w)) (hWF : GatesWF gs)
    (P : Nat → MvPolynomial (Fin n) F) (pdMax : Nat)
    (inputs : List Nat) (W : Nat → Finset (Fin d) → Nat)
    (hW : ∀ j ∈ inputs, ∀ S : Finset (Fin d),
      W j S < gs.length ∧
      (SetMultilinAlgCircuit.mk gs 0).wireSet (W j S) = S ∧
      (SetMultilinAlgCircuit.mk gs 0).wireProdDepth (W j S) ≤ 2 * pdMax ∧
      (SetMultilinAlgCircuit.mk gs 0).evalWire (W j S) =
        setMultilinPart w S (MvPolynomial.aeval (optVarEval φ) (P j))) :
    ∃ (extra : List (SetMultilinGate F w)) (W_out : Finset (Fin d) → Nat),
      let gs' := gs ++ extra
      extra.length ≤ (inputs.length + 1) * lstConvOverhead d ∧
      GatesWF gs' ∧
      ∀ S : Finset (Fin d),
        W_out S < gs'.length ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireSet (W_out S) = S ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth (W_out S) ≤ 2 * (pdMax + 1) ∧
        (SetMultilinAlgCircuit.mk gs' 0).evalWire (W_out S) =
          setMultilinPart w S (MvPolynomial.aeval (optVarEval φ) (inputs.map P).prod) := by
  classical
  let Q : Nat → MvPolynomial (WordVar w) F := fun j => MvPolynomial.aeval (optVarEval φ) (P j)
  let cOf : Nat → F := fun j => (Q j).coeff 0
  let Z : List Nat := inputs.filter fun j => decide (cOf j = 0)
  let NZ : List Nat := inputs.filter fun j => decide (cOf j ≠ 0)
  have hprod_split : (inputs.map Q).prod = (Z.map Q).prod * (NZ.map Q).prod := by
    have hperm : inputs.Perm (Z ++ NZ) := by
      have h := list_perm_filter_not (fun j => decide (cOf j = 0)) inputs
      have hne_fn : (fun j => !decide (cOf j = 0)) = (fun j => decide (cOf j ≠ 0)) := by
        funext j; simp
      rwa [hne_fn] at h
    rw [(hperm.map Q).prod_eq, List.map_append, List.prod_append]
  have hZ_mem : ∀ j ∈ Z, j ∈ inputs ∧ cOf j = 0 := fun j hj => by
    rcases List.mem_filter.mp hj with ⟨h1, h2⟩; exact ⟨h1, of_decide_eq_true h2⟩
  have hNZ_mem : ∀ j ∈ NZ, j ∈ inputs ∧ cOf j ≠ 0 := fun j hj => by
    rcases List.mem_filter.mp hj with ⟨h1, h2⟩; exact ⟨h1, of_decide_eq_true h2⟩
  have hlen_NZ : NZ.length ≤ inputs.length := List.length_filter_le _ _
  have htarget_eq : MvPolynomial.aeval (optVarEval φ) (inputs.map P).prod = (inputs.map Q).prod := by
    rw [map_list_prod, List.map_map]; rfl
  by_cases hZ_big : d < Z.length
  · have hzero_all : ∀ S : Finset (Fin d),
        setMultilinPart w S (MvPolynomial.aeval (optVarEval (R := F) φ) (inputs.map P).prod) = 0 := by
      intro S; rw [htarget_eq, hprod_split]; ext μ
      rw [coeff_setMultilinPart, mv_coeff_zero]
      by_cases hsm : isSMMono w S μ
      · rw [ite_eq_left hsm, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
        have hdeg : ab.1.degree + ab.2.degree = μ.degree := by rw [← hsum, map_add]
        have hμd : μ.degree ≤ d := by
          rw [isSMMono_degree hsm]; exact (Finset.card_le_univ S).trans (by simp)
        rw [coeff_list_prod_eq_zero_of_lt (Z.map Q) (by
          intro q hq; rcases List.mem_map.mp hq with ⟨j, hj, rfl⟩; exact (hZ_mem j hj).2)
          ab.1 (by simp; omega), zero_mul]
      · rw [ite_eq_right hsm]
    obtain ⟨ex, W_out, hlen, hWF', hok⟩ := extend_for_list gs hWF
      (Finset.univ : Finset (Finset (Fin d))).toList 1
      id (fun _ => 2 * (pdMax + 1)) (fun _ => 0)
      (fun S _ prev hwf => by
        let g : SetMultilinGate F w := .sum S []
        have happ := append_one_gate_spec hwf g (fun _ h => by cases h)
        refine ⟨[g], (gs ++ prev).length, le_rfl, happ.1, by simp, happ.2.1, ?_, ?_⟩
        · rw [happ.2.2.2]; simp [g, setMultilinGateProdDepth, listMax]
        · rw [happ.2.2.1]; simp [g, evalSetMultilinGate])
    refine ⟨ex, W_out, ?_, hWF', fun S => ?_⟩
    · have h2d : 2 ^ d ≤ lstConvOverhead d := by
        unfold lstConvOverhead
        calc 2 ^ d ≤ (2 * d + 2) ^ d := Nat.pow_le_pow_left (by omega) d
          _ ≤ (2 * d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 8 * (2 * d + 2) ^ (d + 2) := by omega
      simp only [Finset.length_toList, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
        mul_one] at hlen
      exact hlen.trans (h2d.trans (Nat.le_mul_of_pos_left _ (by omega)))
    · have h := hok S (Finset.mem_toList.mpr (Finset.mem_univ S))
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (hzero_all S).symm⟩
  · have hZ_le : Z.length ≤ d := Nat.le_of_not_gt hZ_big
    let c0 : F := (NZ.map cOf).prod
    let uOf : Nat → MvPolynomial (WordVar w) F := fun j => (cOf j)⁻¹ • (Q j - MvPolynomial.C (cOf j))
    have hu_zero : ∀ j ∈ NZ, (uOf j).coeff 0 = 0 := fun j _ => by
      dsimp only [uOf, cOf]
      rw [MvPolynomial.coeff_smul, mv_coeff_sub, MvPolynomial.coeff_C, ite_eq_left rfl,
        sub_self, smul_zero]
    have hQ_eq : ∀ j ∈ NZ, Q j = MvPolynomial.C (cOf j) * (1 + uOf j) := fun j hj => by
      have hcj : cOf j ≠ 0 := (hNZ_mem j hj).2
      dsimp only [uOf]
      rw [MvPolynomial.smul_eq_C_mul, mul_add, mul_one, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hcj, map_one, one_mul, add_sub_cancel]
    have hNZ_prod_gen : ∀ (ls : List Nat),
        (∀ j ∈ ls, Q j = MvPolynomial.C (cOf j) * (1 + uOf j)) →
        (ls.map Q).prod = (ls.map cOf).prod • (ls.map fun j => 1 + uOf j).prod := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons j tl iht =>
          intro hq
          simp only [List.map_cons, List.prod_cons]
          rw [hq j List.mem_cons_self,
            iht (fun x hx => hq x (List.mem_cons_of_mem j hx)),
            ← MvPolynomial.smul_eq_C_mul, smul_mul_smul_comm]
    have hNZ_prod : (NZ.map Q).prod = c0 • (NZ.map fun j => 1 + uOf j).prod :=
      hNZ_prod_gen NZ hQ_eq
    have hu_sm : ∀ j ∈ NZ, ∀ B : Finset (Fin d), B.Nonempty →
        setMultilinPart w B (uOf j) = (cOf j)⁻¹ • setMultilinPart w B (Q j) := by
      intro j _ B hBne; dsimp only [uOf]; rw [setMultilinPart_smul]; congr 1; ext μ
      rw [coeff_setMultilinPart, coeff_setMultilinPart]
      by_cases hsm : isSMMono w B μ
      · rw [ite_eq_left hsm, ite_eq_left hsm]
        have hdeg := isSMMono_degree hsm
        have hpos : 0 < B.card := Finset.card_pos.mpr hBne
        have hne0 : 0 ≠ μ := fun h => by rw [← h] at hdeg; simp at hdeg; omega
        rw [mv_coeff_sub, MvPolynomial.coeff_C, ite_eq_right hne0, sub_zero]
      · rw [ite_eq_right hsm, ite_eq_right hsm]
    let nonEmptySets : Finset (Finset (Fin d)) := Finset.univ.filter Finset.Nonempty
    have hcard_ne : nonEmptySets.card ≤ 2 ^ d := (Finset.card_le_univ _).trans (by simp)
    -- Step 2a: build scaled wires `Wsc (j, B)` for `j ∈ NZ`, `B ∈ nonEmptySets`.
    let pairs : List (Nat × Finset (Fin d)) :=
      NZ.flatMap fun j => nonEmptySets.toList.map fun B => (j, B)
    have hpairs_len : pairs.length ≤ NZ.length * 2 ^ d := by
      dsimp only [pairs]; rw [List.length_flatMap]
      have hmap : (NZ.map fun _ => (nonEmptySets.toList.map fun B => (0, B)).length) =
          List.replicate NZ.length nonEmptySets.card := by
        refine List.ext_getElem (by simp) fun i hi _ => by simp [Finset.length_toList]
      have hmap2 : (NZ.map fun j => (nonEmptySets.toList.map fun B => (j, B)).length) =
          List.replicate NZ.length nonEmptySets.card := by
        refine List.ext_getElem (by simp) fun i hi _ => by simp [Finset.length_toList]
      rw [hmap2, List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_left _ hcard_ne
    obtain ⟨ex_sc, Wsc, hlen_sc, hWF1, hWsc⟩ := extend_for_list gs hWF pairs 1
      Prod.snd (fun _ => 2 * pdMax) (fun p => setMultilinPart w p.2 (uOf p.1))
      (fun p hp prev hwf => by
        rcases List.mem_flatMap.mp hp with ⟨j, hj, hB⟩
        rcases List.mem_map.mp hB with ⟨B, hBm, hp_eq⟩
        subst hp_eq
        have hBne : B.Nonempty := (Finset.mem_filter.mp (Finset.mem_toList.mp hBm)).2
        have hWp := hW j (hNZ_mem j hj).1 B
        have hpres := prefix_preserve gs prev
        let g : SetMultilinGate F w := .smul (cOf j)⁻¹ B (W j B)
        have hg : g.WellFormed ⟨gs ++ prev, 0⟩ (gs ++ prev).length :=
          ⟨by simp; omega, by rw [hpres.1 _ hWp.1]; exact hWp.2.1⟩
        have happ := append_one_gate_spec hwf g hg
        refine ⟨[g], (gs ++ prev).length, le_rfl, happ.1, by simp, happ.2.1, ?_, ?_⟩
        · rw [happ.2.2.2]
          change (SetMultilinAlgCircuit.mk (gs ++ prev) 0).wireProdDepth (W j B) ≤ 2 * pdMax
          rw [hpres.2.2 _ hWp.1]; exact hWp.2.2.1
        · rw [happ.2.2.1]
          change (cOf j)⁻¹ • (SetMultilinAlgCircuit.mk (gs ++ prev) 0).evalWire (W j B) = _
          rw [hpres.2.1 _ hWp.1, hWp.2.2.2, hu_sm j hj B hBne])
    set gs1 := gs ++ ex_sc
    have hWsc_mem : ∀ j ∈ NZ, ∀ B : Finset (Fin d), B.Nonempty → (j, B) ∈ pairs := fun j hj B hBne =>
      List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr
        ⟨B, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hBne⟩), rfl⟩⟩
    -- Step 2b: build power wires `Wpow (j, r, T)` for `j ∈ NZ`, `r ∈ Icc 1 d`, `T ∈ nonEmptySets`.
    let triples : List (Nat × Nat × Finset (Fin d)) :=
      NZ.flatMap fun j => (Finset.Icc 1 d).toList.flatMap fun r =>
        nonEmptySets.toList.map fun T => (j, r, T)
    have htriples_len : triples.length ≤ NZ.length * d * 2 ^ d := by
      dsimp only [triples]; rw [List.length_flatMap]
      have hinner : ∀ j : Nat, ((Finset.Icc 1 d).toList.flatMap fun r =>
          nonEmptySets.toList.map fun T => (j, r, T)).length ≤ d * 2 ^ d := fun j => by
        rw [List.length_flatMap]
        have hmap : ((Finset.Icc 1 d).toList.map fun r =>
            (nonEmptySets.toList.map fun T => (j, r, T)).length) =
            List.replicate (Finset.Icc 1 d).card nonEmptySets.card := by
          refine List.ext_getElem (by simp [Finset.length_toList]) fun i hi _ => by
            simp [Finset.length_toList]
        rw [hmap, List.sum_replicate, smul_eq_mul, Nat.card_Icc]
        have : d + 1 - 1 = d := by omega
        rw [this]; exact Nat.mul_le_mul_left d hcard_ne
      calc (NZ.map fun j => ((Finset.Icc 1 d).toList.flatMap fun r =>
              nonEmptySets.toList.map fun T => (j, r, T)).length).sum
          ≤ (NZ.map fun _ => d * 2 ^ d).sum := by
            clear hWsc hWF1 hWsc_mem
            induction NZ with
            | nil => simp
            | cons a tl ih =>
                simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hinner a) ih
        _ = NZ.length * d * 2 ^ d := by simp; ring
    obtain ⟨ex_pow, Wpow, hlen_pow, hWF2, hWpow⟩ := extend_for_list gs1 hWF1 triples (d ^ d + 1)
      (fun t => t.2.2) (fun _ => 2 * pdMax + 1) (fun t => setMultilinPart w t.2.2 (uOf t.1 ^ t.2.1))
      (fun t ht prev hwf => by
        rcases List.mem_flatMap.mp ht with ⟨j, hj, hrT⟩
        rcases List.mem_flatMap.mp hrT with ⟨r, hr_list, hT⟩
        rcases List.mem_map.mp hT with ⟨T, hTm, ht_eq⟩
        subst ht_eq
        have hr : r ∈ Finset.Icc 1 d := Finset.mem_toList.mp hr_list
        have hpres := prefix_preserve gs1 prev
        obtain ⟨ex_t, u_t, hlen_t, hwf', hu_lt, hu_ws, hu_pd, hu_ev⟩ :=
          extend_partition_prod_sum (gs1 ++ prev) hwf T r (2 * pdMax)
            (fun _ B => Wsc (j, B))
            (fun _ B hBne => by
              have hsc := hWsc (j, B) (hWsc_mem j hj B hBne)
              exact ⟨by simp; omega, by rw [hpres.1 _ hsc.1]; exact hsc.2.1,
                by rw [hpres.2.2 _ hsc.1]; exact hsc.2.2.1⟩)
        have hpow_le : r ^ T.card ≤ d ^ d := by
          have hr_le : r ≤ d := (Finset.mem_Icc.mp hr).2
          have hcard_le : T.card ≤ d := (Finset.card_le_univ T).trans (by simp)
          calc r ^ T.card ≤ d ^ T.card := Nat.pow_le_pow_left hr_le _
            _ ≤ d ^ d := Nat.pow_le_pow_right (by have := (Finset.mem_Icc.mp hr).1; omega) hcard_le
        refine ⟨ex_t, u_t, by omega, hwf', hu_lt, hu_ws, hu_pd, ?_⟩
        rw [hu_ev]
        have heq_f : (∑ φ ∈ SurjPartitions T r,
            ∏ a : Fin r, (SetMultilinAlgCircuit.mk (gs1 ++ prev) 0).evalWire
              (Wsc (j, partBlock T φ a))) =
            ∑ φ ∈ SurjPartitions T r,
              ∏ a : Fin r, setMultilinPart w (partBlock T φ a) (uOf j) := by
          refine Finset.sum_congr rfl fun φ hφ => Finset.prod_congr rfl fun a _ => ?_
          have hsc := hWsc (j, partBlock T φ a) (hWsc_mem j hj _ (partBlock_nonempty hφ a))
          rw [hpres.2.1 _ hsc.1, hsc.2.2.2]
        rw [heq_f, ← setMultilinPart_fin_prod w r T (fun _ => uOf j) (fun _ => hu_zero j hj)]
        simp)
    set gs2 := gs1 ++ ex_pow
    have hWpow_mem : ∀ j ∈ NZ, ∀ r ∈ Finset.Icc 1 d, ∀ T : Finset (Fin d), T.Nonempty →
        (j, r, T) ∈ triples := fun j hj r hr T hTne =>
      List.mem_flatMap.mpr ⟨j, hj, List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr hr,
        List.mem_map.mpr ⟨T, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne⟩), rfl⟩⟩⟩
    -- Step 2c: form `WL T` computing `setMultilinPart w T L` for every nonempty `T`.
    let L : MvPolynomial (WordVar w) F :=
      ∑ r ∈ Finset.Icc 1 d, ((-1 : F) ^ (r - 1) * (r : F)⁻¹) • (NZ.map fun j => uOf j ^ r).sum
    have hL0 : L.coeff 0 = 0 := by
      dsimp only [L]; rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [MvPolynomial.coeff_smul]
      have hsum0_gen : ∀ (ls : List Nat), (∀ j ∈ ls, (uOf j).coeff 0 = 0) →
          ((ls.map fun j => uOf j ^ r).sum).coeff 0 = 0 := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons j tl ihj =>
            intro hz
            simp only [List.map_cons, List.sum_cons, mv_coeff_add]
            rw [coeff_pow_eq_zero_of_lt (hz j List.mem_cons_self) r 0
              (by have := (Finset.mem_Icc.mp hr).1; simp; omega),
              ihj (fun x hx => hz x (List.mem_cons_of_mem j hx)), add_zero]
      rw [hsum0_gen NZ hu_zero, smul_zero]
    obtain ⟨ex_L, WL, hlen_L, hWF3, hWL⟩ := extend_for_list gs2 hWF2 nonEmptySets.toList
      (NZ.length * d + 1) id (fun _ => 2 * pdMax + 1) (fun T => setMultilinPart w T L)
      (fun T hT prev hwf => by
        have hTne : T.Nonempty := (Finset.mem_filter.mp (Finset.mem_toList.mp hT)).2
        have hpres := prefix_preserve gs2 prev
        let idxSet : Finset (Fin NZ.length × ↥(Finset.Icc 1 d)) := Finset.univ
        have hcard_idx : idxSet.card = NZ.length * d := by
          simp [idxSet, Fintype.card_prod, Nat.card_Icc]
        obtain ⟨ex_T, u_T, hlen_T, hwf', hu_lt, hu_ws, hu_pd, hu_ev⟩ :=
          extend_linComb (gs2 ++ prev) hwf T (2 * pdMax + 1) idxSet
            (fun p => (-1 : F) ^ (p.2.1 - 1) * (p.2.1 : F)⁻¹)
            (fun p => Wpow (NZ[p.1.val]'p.1.isLt, p.2.1, T))
            (fun p _ => by
              have hpw := hWpow _ (hWpow_mem _ (List.getElem_mem p.1.isLt) p.2.1 p.2.2 T hTne)
              exact ⟨by simp; omega, by rw [hpres.1 _ hpw.1]; exact hpw.2.1,
                by rw [hpres.2.2 _ hpw.1]; exact hpw.2.2.1⟩)
        refine ⟨ex_T, u_T, by rw [hcard_idx] at hlen_T; exact hlen_T, hwf', hu_lt, hu_ws, hu_pd, ?_⟩
        rw [hu_ev]
        have hL_sm : setMultilinPart w T L =
            ∑ r ∈ Finset.Icc 1 d, ((-1 : F) ^ (r - 1) * (r : F)⁻¹) •
              ∑ a : Fin NZ.length, setMultilinPart w T (uOf (NZ[a.val]'a.isLt) ^ r) := by
          dsimp only [L]; rw [setMultilinPart_finset_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [setMultilinPart_smul, setMultilinPart_list_sum]; congr 1
          have hNZ_fn : List.ofFn (fun a : Fin NZ.length => NZ[a.val]'a.isLt) = NZ :=
            List.ofFn_getElem
          conv_lhs => rw [← hNZ_fn]
          rw [List.map_map, List.map_ofFn, List.sum_ofFn]; rfl
        rw [hL_sm]; simp_rw [Finset.smul_sum]
        dsimp only [idxSet]
        rw [Fintype.sum_prod_type_right]
        rw [← Finset.sum_attach (Finset.Icc 1 d), ← Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
        have hpw := hWpow _ (hWpow_mem _ (List.getElem_mem a.isLt) r.1 r.2 T hTne)
        rw [hpres.2.1 _ hpw.1, hpw.2.2.2])
    set gs3 := gs2 ++ ex_L
    have hWL_mem : ∀ T : Finset (Fin d), T.Nonempty → T ∈ nonEmptySets.toList := fun T hTne =>
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne⟩)
    -- Step 2d: compute `setMultilinPart w S (c0 • ((Z.map Q).prod * truncExp F d L))` for all `S`.
    have htrunc_main : TruncEq d (MvPolynomial.aeval (optVarEval φ) (inputs.map P).prod)
        (c0 • ((Z.map Q).prod * truncExp F d L)) := by
      rw [htarget_eq, hprod_split, hNZ_prod, mul_smul_comm]
      refine truncEq_smul c0 (truncEq_mul (truncEq_refl d _) ?_)
      have h := prod_one_add_truncEq_exp_log hinv (NZ.map uOf) (fun u hu => by
        rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩; exact hu_zero j hj)
      have hm1 : ((NZ.map uOf).map fun u => 1 + u) = NZ.map fun j => 1 + uOf j := by
        rw [List.map_map]; rfl
      have hm2 : ∀ r, ((NZ.map uOf).map fun u => u ^ r) = NZ.map fun j => uOf j ^ r := fun r => by
        rw [List.map_map]; rfl
      simp_rw [hm1, hm2] at h; exact h
    have hpres_gs_gs3 : ∀ i < gs.length,
        (SetMultilinAlgCircuit.mk gs3 0).wireSet i = (SetMultilinAlgCircuit.mk gs 0).wireSet i ∧
        (SetMultilinAlgCircuit.mk gs3 0).evalWire i = (SetMultilinAlgCircuit.mk gs 0).evalWire i ∧
        (SetMultilinAlgCircuit.mk gs3 0).wireProdDepth i =
          (SetMultilinAlgCircuit.mk gs 0).wireProdDepth i := by
      intro i hi
      have h := prefix_preserve gs (ex_sc ++ ex_pow ++ ex_L)
      have heq : gs3 = gs ++ (ex_sc ++ ex_pow ++ ex_L) := by simp [gs3, gs2, gs1, List.append_assoc]
      rw [heq]; exact ⟨h.1 i hi, h.2.1 i hi, h.2.2 i hi⟩
    obtain ⟨ex_out, W_out, hlen_out, hWF4, hok_out⟩ := extend_for_list gs3 hWF3
      (Finset.univ : Finset (Finset (Fin d))).toList ((d + 1) * (d ^ d + 2) + 1)
      id (fun _ => 2 * (pdMax + 1))
      (fun S => setMultilinPart w S (c0 • ((Z.map Q).prod * truncExp F d L)))
      (fun S _ prev hwf => by
        let kRange : Finset Nat := Finset.range (d - Z.length + 1)
        have hpres1 := prefix_preserve gs3 prev
        obtain ⟨exk, Wk, hlen_k, hWF_k, hok_k⟩ := extend_for_list (gs3 ++ prev) hwf kRange.toList
          (d ^ d + 1) (fun _ => S) (fun _ => 2 * (pdMax + 1))
          (fun k => setMultilinPart w S ((Z.map Q).prod * L ^ k))
          (fun k hk prevk hwfk => by
            have hk_le : Z.length + k ≤ d := by
              have := Finset.mem_range.mp (Finset.mem_toList.mp hk); omega
            have hpres_k := prefix_preserve (gs3 ++ prev) prevk
            let wFac : Fin (Z.length + k) → Finset (Fin d) → Nat := fun a B =>
              if ha : a.val < Z.length then W (Z[a.val]'ha) B else WL B
            obtain ⟨ex_one, u_k, hlen_one, hwf', huk_lt, huk_ws, huk_pd, huk_ev⟩ :=
              extend_partition_prod_sum ((gs3 ++ prev) ++ prevk) hwfk S (Z.length + k)
                (2 * pdMax + 1) wFac
                (fun a B hBne => by
                  dsimp only [wFac]
                  by_cases ha : a.val < Z.length
                  · rw [dite_eq_left ha]
                    have hWa := hW (Z[a.val]'ha) (hZ_mem _ (List.getElem_mem ha)).1 B
                    have h3 := hpres_gs_gs3 _ hWa.1
                    have hlt3 : W (Z[a.val]'ha) B < gs3.length := by simp [gs3, gs2, gs1]; omega
                    have hlt_p : W (Z[a.val]'ha) B < (gs3 ++ prev).length := by simp; omega
                    exact ⟨by simp; omega,
                      by rw [hpres_k.1 _ hlt_p, hpres1.1 _ hlt3, h3.1, hWa.2.1],
                      by rw [hpres_k.2.2 _ hlt_p, hpres1.2.2 _ hlt3, h3.2.2]; have := hWa.2.2.1; omega⟩
                  · rw [dite_eq_right ha]
                    have hLa := hWL B (hWL_mem B hBne)
                    have hlt_p : WL B < (gs3 ++ prev).length := by simp; omega
                    exact ⟨by simp; omega,
                      by rw [hpres_k.1 _ hlt_p, hpres1.1 _ hLa.1]; exact hLa.2.1,
                      by rw [hpres_k.2.2 _ hlt_p, hpres1.2.2 _ hLa.1]; exact hLa.2.2.1⟩)
            have hpow_le : (Z.length + k) ^ S.card ≤ d ^ d := by
              by_cases hzk0 : Z.length + k = 0
              · rw [hzk0]
                by_cases hS0 : S.card = 0
                · rw [hS0, pow_zero]
                  cases d with
                  | zero => simp
                  | succ d' => exact Nat.one_le_pow _ _ (by omega)
                · rw [zero_pow hS0]; exact Nat.zero_le _
              · calc (Z.length + k) ^ S.card ≤ d ^ S.card := Nat.pow_le_pow_left hk_le _
                  _ ≤ d ^ d := Nat.pow_le_pow_right (by omega)
                      ((Finset.card_le_univ S).trans (by simp))
            refine ⟨ex_one, u_k, by omega, hwf', huk_lt, huk_ws, huk_pd, ?_⟩
            rw [huk_ev]
            let facPoly : Fin (Z.length + k) → MvPolynomial (WordVar w) F := fun a =>
              if ha : a.val < Z.length then Q (Z[a.val]'ha) else L
            have hfac0 : ∀ a, (facPoly a).coeff 0 = 0 := fun a => by
              dsimp only [facPoly]; split_ifs with ha
              · exact (hZ_mem _ (List.getElem_mem ha)).2
              · exact hL0
            have heq_sum : (∑ φ ∈ SurjPartitions S (Z.length + k),
                ∏ a : Fin (Z.length + k),
                  (SetMultilinAlgCircuit.mk ((gs3 ++ prev) ++ prevk) 0).evalWire
                    (wFac a (partBlock S φ a))) =
                ∑ φ ∈ SurjPartitions S (Z.length + k),
                  ∏ a : Fin (Z.length + k),
                    setMultilinPart w (partBlock S φ a) (facPoly a) := by
              refine Finset.sum_congr rfl fun φ hφ => Finset.prod_congr rfl fun a _ => ?_
              dsimp only [wFac, facPoly]
              by_cases ha : a.val < Z.length
              · rw [dite_eq_left ha, dite_eq_left ha]
                have hWa := hW (Z[a.val]'ha) (hZ_mem _ (List.getElem_mem ha)).1 (partBlock S φ a)
                have h3 := hpres_gs_gs3 _ hWa.1
                have hlt3 : W (Z[a.val]'ha) (partBlock S φ a) < gs3.length := by
                  simp [gs3, gs2, gs1]; omega
                have hlt_p : W (Z[a.val]'ha) (partBlock S φ a) < (gs3 ++ prev).length := by simp; omega
                rw [hpres_k.2.1 _ hlt_p, hpres1.2.1 _ hlt3, h3.2.1, hWa.2.2.2]
              · rw [dite_eq_right ha, dite_eq_right ha]
                have hLa := hWL (partBlock S φ a) (hWL_mem _ (partBlock_nonempty hφ a))
                have hlt_p : WL (partBlock S φ a) < (gs3 ++ prev).length := by simp; omega
                rw [hpres_k.2.1 _ hlt_p, hpres1.2.1 _ hLa.1, hLa.2.2.2]
            rw [heq_sum, ← setMultilinPart_fin_prod w (Z.length + k) S facPoly hfac0]
            congr 1; rw [Fin.prod_univ_add]; congr 1
            · have hZ_fn : List.ofFn (fun a : Fin Z.length => Z[a.val]'a.isLt) = Z :=
                List.ofFn_getElem
              conv_rhs => rw [← hZ_fn]
              rw [List.map_ofFn, List.prod_ofFn]
              refine Finset.prod_congr rfl fun a _ => by
                simp only [facPoly, Fin.val_castAdd, dite_eq_left a.isLt, Function.comp_apply]
            · have hc : ∀ b : Fin k, facPoly (Fin.natAdd Z.length b) = L := fun b => by
                dsimp only [facPoly]; rw [dite_eq_right (by simp)]
              simp_rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        obtain ⟨ex_lc, u_S, hlen_lc, hWF_lc, hu_lt, hu_ws, hu_pd, hu_ev⟩ :=
          extend_linComb ((gs3 ++ prev) ++ exk) hWF_k S (2 * (pdMax + 1)) kRange
            (fun k => c0 * (k.factorial : F)⁻¹) Wk
            (fun k hk => let h := hok_k k (Finset.mem_toList.mpr hk); ⟨h.1, h.2.1, h.2.2.1⟩)
        have hassoc : (gs3 ++ prev) ++ (exk ++ ex_lc) = ((gs3 ++ prev) ++ exk) ++ ex_lc :=
          (List.append_assoc _ _ _).symm
        refine ⟨exk ++ ex_lc, u_S, ?_, by rwa [hassoc], by rwa [hassoc], by rwa [hassoc],
          by rwa [hassoc], ?_⟩
        · have hk_card : kRange.card ≤ d + 1 := by simp [kRange]
          simp only [List.length_append, Finset.length_toList] at hlen_k ⊢
          have h1 : kRange.card * (d ^ d + 1) ≤ (d + 1) * (d ^ d + 1) :=
            Nat.mul_le_mul_right _ hk_card
          have h2 : (d + 1) * (d ^ d + 1) + (d + 1) + 1 = (d + 1) * (d ^ d + 2) + 1 := by ring
          omega
        · rw [hassoc, hu_ev]
          have htarget_S : setMultilinPart w S (c0 • ((Z.map Q).prod * truncExp F d L)) =
              ∑ k ∈ kRange, (c0 * (k.factorial : F)⁻¹) •
                setMultilinPart w S ((Z.map Q).prod * L ^ k) := by
            unfold truncExp
            rw [Finset.mul_sum, Finset.smul_sum, setMultilinPart_finset_sum]
            have hsimp_term : ∀ k : Nat,
                setMultilinPart w S (c0 • ((Z.map Q).prod * (k.factorial : F)⁻¹ • L ^ k)) =
                  (c0 * (k.factorial : F)⁻¹) • setMultilinPart w S ((Z.map Q).prod * L ^ k) :=
              fun k => by rw [mul_smul_comm, smul_smul, setMultilinPart_smul]
            simp_rw [hsimp_term]
            symm
            refine Finset.sum_subset (fun k hk => by
              simp only [kRange, Finset.mem_range] at hk ⊢; omega) ?_
            intro k hk hnot
            simp only [kRange, Finset.mem_range] at hk hnot
            have hzero_k : setMultilinPart w S ((Z.map Q).prod * L ^ k) = 0 := by
              ext μ; rw [coeff_setMultilinPart, mv_coeff_zero]
              by_cases hsm : isSMMono w S μ
              · rw [ite_eq_left hsm, MvPolynomial.coeff_mul]
                refine Finset.sum_eq_zero fun ab hab => ?_
                have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
                have hdeg : ab.1.degree + ab.2.degree = μ.degree := by rw [← hsum, map_add]
                have hμd : μ.degree ≤ d := by
                  rw [isSMMono_degree hsm]; exact (Finset.card_le_univ S).trans (by simp)
                by_cases h1 : ab.1.degree < (Z.map Q).length
                · rw [coeff_list_prod_eq_zero_of_lt (Z.map Q) (fun q hq => by
                    rcases List.mem_map.mp hq with ⟨j, hj, rfl⟩; exact (hZ_mem j hj).2) ab.1 h1,
                    zero_mul]
                · simp only [List.length_map] at h1
                  rw [coeff_pow_eq_zero_of_lt hL0 k ab.2 (by omega), mul_zero]
              · rw [ite_eq_right hsm]
            rw [hzero_k, smul_zero]
          rw [htarget_S]
          refine Finset.sum_congr rfl fun k hk => by rw [(hok_k k (Finset.mem_toList.mpr hk)).2.2.2])
    refine ⟨ex_sc ++ ex_pow ++ ex_L ++ ex_out, W_out, ?_, ?_, ?_⟩
    · have hB : (2 * d + 2) ^ (d + 2) = (2 * d + 2) ^ d * (2 * d + 2) ^ 2 := by rw [pow_add]
      have h2d_dd : 2 ^ d * d ^ d ≤ (2 * d + 2) ^ d := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) d
      have h2d_le : 2 ^ d ≤ (2 * d + 2) ^ d := Nat.pow_le_pow_left (by omega) d
      have hsq : d + 1 ≤ (2 * d + 2) ^ 2 := by nlinarith
      have hprod1 : 2 ^ d * (d ^ d + 1) ≤ 2 * (2 * d + 2) ^ d := by
        calc 2 ^ d * (d ^ d + 1) = 2 ^ d * d ^ d + 2 ^ d := by ring
          _ ≤ (2 * d + 2) ^ d + (2 * d + 2) ^ d := Nat.add_le_add h2d_dd h2d_le
          _ = 2 * (2 * d + 2) ^ d := by ring
      have hprod2 : 2 ^ d * (d ^ d + 2) ≤ 3 * (2 * d + 2) ^ d := by
        calc 2 ^ d * (d ^ d + 2) = 2 ^ d * d ^ d + 2 * 2 ^ d := by ring
          _ ≤ (2 * d + 2) ^ d + 2 * (2 * d + 2) ^ d := Nat.add_le_add h2d_dd (by omega)
          _ = 3 * (2 * d + 2) ^ d := by ring
      have hsc_bd : ex_sc.length ≤ inputs.length * (2 * d + 2) ^ (d + 2) := by
        simp only [mul_one] at hlen_sc
        calc ex_sc.length ≤ NZ.length * 2 ^ d := hlen_sc.trans hpairs_len
          _ ≤ inputs.length * (2 * d + 2) ^ d := Nat.mul_le_mul hlen_NZ h2d_le
          _ ≤ inputs.length * (2 * d + 2) ^ (d + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hpow_bd : ex_pow.length ≤ inputs.length * (2 * (2 * d + 2) ^ (d + 2)) := by
        have h1 : triples.length * (d ^ d + 1) ≤ NZ.length * (d * (2 ^ d * (d ^ d + 1))) := by
          calc triples.length * (d ^ d + 1)
              ≤ (NZ.length * d * 2 ^ d) * (d ^ d + 1) := Nat.mul_le_mul_right _ htriples_len
            _ = NZ.length * (d * (2 ^ d * (d ^ d + 1))) := by ring
        have h2 : d * (2 ^ d * (d ^ d + 1)) ≤ 2 * (2 * d + 2) ^ (d + 2) := by
          rw [hB]
          calc d * (2 ^ d * (d ^ d + 1))
              ≤ d * (2 * (2 * d + 2) ^ d) := Nat.mul_le_mul_left d hprod1
            _ = 2 * ((2 * d + 2) ^ d * d) := by ring
            _ ≤ 2 * ((2 * d + 2) ^ d * (2 * d + 2) ^ 2) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by nlinarith))
        exact hlen_pow.trans (h1.trans (Nat.mul_le_mul hlen_NZ h2))
      have hL_bd : ex_L.length ≤ (inputs.length + 1) * (2 * d + 2) ^ (d + 2) := by
        rw [Finset.length_toList] at hlen_L
        have h1 : nonEmptySets.card * (NZ.length * d + 1) ≤ (inputs.length + 1) * (2 ^ d * (d + 1)) := by
          have : NZ.length * d + 1 ≤ (inputs.length + 1) * (d + 1) := by nlinarith
          calc nonEmptySets.card * (NZ.length * d + 1)
              ≤ 2 ^ d * ((inputs.length + 1) * (d + 1)) := Nat.mul_le_mul hcard_ne this
            _ = (inputs.length + 1) * (2 ^ d * (d + 1)) := by ring
        have h2 : 2 ^ d * (d + 1) ≤ (2 * d + 2) ^ (d + 2) := by rw [hB]; exact Nat.mul_le_mul h2d_le hsq
        exact hlen_L.trans (h1.trans (Nat.mul_le_mul_left _ h2))
      have hout_bd : ex_out.length ≤ 4 * (2 * d + 2) ^ (d + 2) := by
        simp only [Finset.length_toList, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          at hlen_out
        have h1 : 2 ^ d * ((d + 1) * (d ^ d + 2) + 1) =
            (d + 1) * (2 ^ d * (d ^ d + 2)) + 2 ^ d := by ring
        have h2 : (d + 1) * (2 ^ d * (d ^ d + 2)) ≤ 3 * (2 * d + 2) ^ (d + 2) := by
          rw [hB]
          calc (d + 1) * (2 ^ d * (d ^ d + 2))
              ≤ (d + 1) * (3 * (2 * d + 2) ^ d) := Nat.mul_le_mul_left _ hprod2
            _ = 3 * ((2 * d + 2) ^ d * (d + 1)) := by ring
            _ ≤ 3 * ((2 * d + 2) ^ d * (2 * d + 2) ^ 2) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hsq)
        have h3 : 2 ^ d ≤ (2 * d + 2) ^ (d + 2) :=
          h2d_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
        calc ex_out.length ≤ 2 ^ d * ((d + 1) * (d ^ d + 2) + 1) := hlen_out
          _ = (d + 1) * (2 ^ d * (d ^ d + 2)) + 2 ^ d := h1
          _ ≤ 3 * (2 * d + 2) ^ (d + 2) + (2 * d + 2) ^ (d + 2) := Nat.add_le_add h2 h3
          _ = 4 * (2 * d + 2) ^ (d + 2) := by ring
      simp only [List.length_append, lstConvOverhead]
      nlinarith
    · simpa [gs3, gs2, gs1, List.append_assoc] using hWF4
    · intro S
      have h := hok_out S (Finset.mem_toList.mpr (Finset.mem_univ S))
      refine ⟨by simpa [gs3, gs2, gs1, List.append_assoc] using h.1,
        by simpa [gs3, gs2, gs1, List.append_assoc] using h.2.1,
        by simpa [gs3, gs2, gs1, List.append_assoc] using h.2.2.1, ?_⟩
      have hev : (SetMultilinAlgCircuit.mk (gs ++ (ex_sc ++ ex_pow ++ ex_L ++ ex_out)) 0).evalWire
          (W_out S) = setMultilinPart w S (c0 • ((Z.map Q).prod * truncExp F d L)) := by
        simpa [gs3, gs2, gs1, List.append_assoc] using h.2.2.2
      rw [hev, ← setMultilinPart_eq_of_truncEq htrunc_main]

/-- Non-dependent product-depth expression for a non-product `ConstDepthGate`. -/
private def simpleGatePD {F : Type} {n : Nat} (pd : Nat → Nat) : ConstDepthGate F n → Nat
  | .sum ins => listMax (ins.map pd)
  | _ => 0

-- Non-dependent polynomial expression for a `ConstDepthGate`.
private noncomputable def simpleGatePoly {F : Type} [CommSemiring F] {n : Nat}
    (P : Nat → MvPolynomial (Fin n) F) : ConstDepthGate F n → MvPolynomial (Fin n) F
  | .const c => MvPolynomial.C c
  | .var v => MvPolynomial.X v
  | .sum ins => (ins.map P).sum
  | .prod ins => (ins.map P).prod

/-- Helper: compile a single `const`, `var`, or `sum` gate across all `2 ^ d` subsets `S`, adding
`2 ^ d ≤ lstConvOverhead d` gates without increasing product depth. -/
private theorem compile_simple_gate_step {F : Type} [Field F] {n d : Nat} {w : WordSig d}
    (φ : Fin n → Option (WordVar w)) (gs : List (SetMultilinGate F w)) (hWF : GatesWF gs)
    (P : Nat → MvPolynomial (Fin n) F) (pd : Nat → Nat) (W : Nat → Finset (Fin d) → Nat)
    (g : ConstDepthGate F n) (hNonProd : ∀ ins, g ≠ .prod ins)
    (hW : ∀ j, (match g with | .sum ins => j ∈ ins | _ => False) →
      ∀ S : Finset (Fin d),
        W j S < gs.length ∧
        (SetMultilinAlgCircuit.mk gs 0).wireSet (W j S) = S ∧
        (SetMultilinAlgCircuit.mk gs 0).wireProdDepth (W j S) ≤ 2 * pd j ∧
        (SetMultilinAlgCircuit.mk gs 0).evalWire (W j S) =
          setMultilinPart w S (MvPolynomial.aeval (optVarEval φ) (P j))) :
    ∃ (extra : List (SetMultilinGate F w)) (W_out : Finset (Fin d) → Nat),
      let gs' := gs ++ extra
      extra.length ≤ lstConvOverhead d ∧
      GatesWF gs' ∧
      ∀ S : Finset (Fin d),
        W_out S < gs'.length ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireSet (W_out S) = S ∧
        (SetMultilinAlgCircuit.mk gs' 0).wireProdDepth (W_out S) ≤ 2 * simpleGatePD pd g ∧
        (SetMultilinAlgCircuit.mk gs' 0).evalWire (W_out S) =
          setMultilinPart w S (MvPolynomial.aeval (optVarEval φ) (simpleGatePoly P g)) := by
  obtain ⟨ex, W_out, hlen, hWF', hok⟩ := extend_for_list gs hWF
    (Finset.univ : Finset (Finset (Fin d))).toList 1 id
    (fun _ => 2 * simpleGatePD pd g)
    (fun S => setMultilinPart w S (MvPolynomial.aeval (optVarEval φ) (simpleGatePoly P g)))
    (fun S _ prev hwf => by
      have hpres := prefix_preserve gs prev
      cases g with
      | prod ins => exact absurd rfl (hNonProd ins)
      | const c =>
          let gt : SetMultilinGate F w := if S = ∅ then .const c else .sum S []
          have hgt : gt.WellFormed ⟨gs ++ prev, 0⟩ (gs ++ prev).length := by
            dsimp only [gt]; split_ifs
            · trivial
            · exact fun _ h => by cases h
          have happ := append_one_gate_spec hwf gt hgt
          refine ⟨[gt], (gs ++ prev).length, le_rfl, happ.1, by simp, ?_, ?_, ?_⟩
          · rw [happ.2.1]; dsimp only [gt]; split_ifs with hS <;> simp [SetMultilinGate.blockSet, hS]
          · rw [happ.2.2.2]; dsimp only [gt]; split_ifs <;> simp [setMultilinGateProdDepth, listMax]
          · rw [happ.2.2.1]; dsimp only [gt]
            by_cases hS : S = ∅
            · subst hS; simp only [↓reduceIte, evalSetMultilinGate, simpleGatePoly,
                MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
              exact (setMultilinPart_eq_self (isSetMultilinearOn_C w c)).symm
            · simp only [hS, ↓reduceIte, evalSetMultilinGate, List.map_nil, List.sum_nil,
                simpleGatePoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
              ext μ; rw [mv_coeff_zero, coeff_setMultilinPart]
              by_cases hsm : isSMMono w S μ
              · rw [ite_eq_left hsm]
                have hdeg := isSMMono_degree hsm
                have hcard : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
                have hne0 : 0 ≠ μ := fun h => by rw [← h] at hdeg; simp at hdeg; omega
                rw [MvPolynomial.coeff_C, ite_eq_right hne0]
              · rw [ite_eq_right hsm]
      | var v =>
          cases hφ : φ v with
          | none =>
              let gt : SetMultilinGate F w := .sum S []
              have happ := append_one_gate_spec hwf gt (fun _ h => by cases h)
              refine ⟨[gt], (gs ++ prev).length, le_rfl, happ.1, by simp, happ.2.1, ?_, ?_⟩
              · rw [happ.2.2.2]; simp [gt, setMultilinGateProdDepth, listMax]
              · rw [happ.2.2.1]; simp [gt, evalSetMultilinGate, simpleGatePoly, optVarEval, hφ]
          | some x =>
              rcases x with ⟨idx, a⟩
              let gt : SetMultilinGate F w := if S = {idx} then .var idx a else .sum S []
              have hgt : gt.WellFormed ⟨gs ++ prev, 0⟩ (gs ++ prev).length := by
                dsimp only [gt]; split_ifs
                · trivial
                · exact fun _ h => by cases h
              have happ := append_one_gate_spec hwf gt hgt
              refine ⟨[gt], (gs ++ prev).length, le_rfl, happ.1, by simp, ?_, ?_, ?_⟩
              · rw [happ.2.1]; dsimp only [gt]; split_ifs with hS <;> simp [SetMultilinGate.blockSet, hS]
              · rw [happ.2.2.2]; dsimp only [gt]; split_ifs <;> simp [setMultilinGateProdDepth, listMax]
              · rw [happ.2.2.1]; dsimp only [gt]
                by_cases hS : S = {idx}
                · subst hS
                  simp only [↓reduceIte, evalSetMultilinGate, simpleGatePoly,
                    MvPolynomial.aeval_X, optVarEval, hφ]
                  exact (setMultilinPart_eq_self (isSetMultilinearOn_X w idx a)).symm
                · simp only [hS, ↓reduceIte, evalSetMultilinGate, List.map_nil, List.sum_nil,
                    simpleGatePoly, MvPolynomial.aeval_X, optVarEval, hφ]
                  ext μ; rw [mv_coeff_zero, coeff_setMultilinPart]
                  by_cases hsm : isSMMono w S μ
                  · rw [ite_eq_left hsm]
                    have hne_exp : Finsupp.single (⟨idx, a⟩ : WordVar w) 1 ≠ μ := fun heq => by
                      apply hS; ext i; simp only [Finset.mem_singleton]
                      constructor
                      · intro hi; have h1 := hsm.1 i hi; by_contra hne_i
                        have h0 : (∑ b : Fin (4 ^ (w i).natAbs), μ ⟨i, b⟩) = 0 :=
                          Finset.sum_eq_zero fun b _ => by
                            rw [← heq, Finsupp.single_apply,
                              ite_eq_right (fun h => hne_i (congrArg Sigma.fst h).symm)]
                        omega
                      · intro hi; subst hi; by_contra hnot
                        have h0 := hsm.2 i hnot a
                        rw [← heq, Finsupp.single_apply, ite_eq_left rfl] at h0; omega
                    rw [MvPolynomial.coeff_X, ite_eq_right hne_exp]
                  · rw [ite_eq_right hsm]
      | sum ins =>
          let gt : SetMultilinGate F w := .sum S (ins.map fun j => W j S)
          have hgt : gt.WellFormed ⟨gs ++ prev, 0⟩ (gs ++ prev).length := fun u hu => by
            rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
            have h := hW j hj S
            exact ⟨by simp; omega, by rw [hpres.1 _ h.1]; exact h.2.1⟩
          have happ := append_one_gate_spec hwf gt hgt
          refine ⟨[gt], (gs ++ prev).length, le_rfl, happ.1, by simp, happ.2.1, ?_, ?_⟩
          · rw [happ.2.2.2]
            simp only [gt, setMultilinGateProdDepth, simpleGatePD, listMax_le_iff, List.mem_map]
            rintro _ ⟨u, ⟨j, hj, rfl⟩, rfl⟩
            have h := hW j hj S
            change (SetMultilinAlgCircuit.mk (gs ++ prev) 0).wireProdDepth (W j S) ≤ _
            rw [hpres.2.2 _ h.1]
            exact h.2.2.1.trans (Nat.mul_le_mul_left 2
              (le_listMax (List.mem_map.mpr ⟨j, hj, rfl⟩)))
          · rw [happ.2.2.1]
            simp only [gt, evalSetMultilinGate, simpleGatePoly, List.map_map, map_list_sum]
            rw [setMultilinPart_list_sum, List.map_map]
            congr 1
            refine List.map_congr_left fun j hj => ?_
            have h := hW j hj S
            exact (hpres.2.1 _ h.1).trans h.2.2.2)
  refine ⟨ex, W_out, ?_, hWF', fun S => hok S (Finset.mem_toList.mpr (Finset.mem_univ S))⟩
  have h2d : 2 ^ d ≤ lstConvOverhead d := by
    unfold lstConvOverhead
    calc 2 ^ d ≤ (2 * d + 2) ^ d := Nat.pow_le_pow_left (by omega) d
      _ ≤ (2 * d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 8 * (2 * d + 2) ^ (d + 2) := by omega
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    mul_one] at hlen
  exact hlen.trans h2d

/-- **Homogenization & Constant-Depth-`Δ` to Set-Multilinear Escalation
(`lst_depthDelta_to_setMultilinear`):**
Over any field `F` satisfying `HasInvertibleUpTo F d` (including `ℚ` and `ZMod p` for `d < p`),
for any word signature `w : WordSig d`, any variable-or-zero projection
`φ : Fin n → Option (WordVar w)`, and any well-formed unrestricted `ConstDepthAlgCircuit F n` `C`,
there exists a well-formed `SetMultilinAlgCircuit F w` `C_sm` such that:
1. `C_sm.prodDepth ≤ 2 * C.prodDepth`;
2. `C_sm.wireSet C_sm.out = Finset.univ`;
3. `C_sm.eval = setMultilinPart w Finset.univ (MvPolynomial.aeval (optVarEval φ) C.eval)`; and
4. `C_sm.size ≤ lstConvOverhead d * C.wireSize`. -/
theorem lst_depthDelta_to_setMultilinear {F : Type} [Field F] {n d : Nat} {w : WordSig d}
    (hinv : HasInvertibleUpTo F d) (φ : Fin n → Option (WordVar w))
    (C : ConstDepthAlgCircuit F n) (hWF : C.WellFormed) :
    ∃ C_sm : SetMultilinAlgCircuit F w,
      C_sm.WellFormed ∧
      C_sm.prodDepth ≤ 2 * C.prodDepth ∧
      C_sm.wireSet C_sm.out = Finset.univ ∧
      C_sm.eval = setMultilinPart w Finset.univ (MvPolynomial.aeval (optVarEval φ) C.eval) ∧
      C_sm.size ≤ lstConvOverhead d * C.wireSize := by
  have hprefix : ∀ t ≤ C.gates.length,
      ∃ (gs : List (SetMultilinGate F w)) (W : Nat → Finset (Fin d) → Nat),
        gs.length ≤ lstConvOverhead d * (t + ((C.gates.take t).map ConstDepthGate.fanIn).sum) ∧
        GatesWF gs ∧
        ∀ i < t, ∀ S : Finset (Fin d),
          W i S < gs.length ∧
          (SetMultilinAlgCircuit.mk gs 0).wireSet (W i S) = S ∧
          (SetMultilinAlgCircuit.mk gs 0).wireProdDepth (W i S) ≤ 2 * C.wireProdDepth i ∧
          (SetMultilinAlgCircuit.mk gs 0).evalWire (W i S) =
            setMultilinPart w S (MvPolynomial.aeval (optVarEval φ) (C.evalWire i)) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨[], fun _ _ => 0, by simp, fun i hi => by simp at hi, fun _ hi => by omega⟩
    | succ t ih =>
        intro ht
        obtain ⟨gs, W, hlen, hWF_gs, hok⟩ := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < C.gates.length := ht
        have hgw := hWF.1 t ht_lt
        have hge := C.evalWire_eq_gate hWF ht_lt
        have hpd := C.wireProdDepth_eq_gate hWF ht_lt
        have htake : ((C.gates.take (t + 1)).map ConstDepthGate.fanIn).sum =
            ((C.gates.take t).map ConstDepthGate.fanIn).sum + (C.gates[t]'ht_lt).fanIn := by
          rw [List.take_succ_eq_append_getElem ht_lt, List.map_append, List.sum_append]; simp
        by_cases hprod_case : ∃ ins, C.gates[t]'ht_lt = .prod ins
        · rcases hprod_case with ⟨ins, hg⟩
          rw [hg] at hgw hge hpd
          let pdMax := listMax (ins.map (natAt C.wireProdDepths))
          have hW_in : ∀ j ∈ ins, ∀ S : Finset (Fin d),
              W j S < gs.length ∧
              (SetMultilinAlgCircuit.mk gs 0).wireSet (W j S) = S ∧
              (SetMultilinAlgCircuit.mk gs 0).wireProdDepth (W j S) ≤ 2 * pdMax ∧
              (SetMultilinAlgCircuit.mk gs 0).evalWire (W j S) =
                setMultilinPart w S (MvPolynomial.aeval (optVarEval φ) (C.evalWire j)) :=
            fun j hj S => let h := hok j (hgw j hj) S
              ⟨h.1, h.2.1, h.2.2.1.trans (Nat.mul_le_mul_left 2
                (le_listMax (List.mem_map.mpr ⟨j, hj, rfl⟩))), h.2.2.2⟩
          obtain ⟨extra, W_out, hex_len, hWF_next, hout_ok⟩ :=
            compile_prod_gate_step hinv φ gs hWF_gs C.evalWire pdMax ins W hW_in
          have hpres := prefix_preserve gs extra
          refine ⟨gs ++ extra, fun i S => if i = t then W_out S else W i S, ?_, hWF_next, ?_⟩
          · rw [List.length_append, htake, hg]; simp only [ConstDepthGate.fanIn]
            calc gs.length + extra.length
                ≤ lstConvOverhead d * (t + ((C.gates.take t).map ConstDepthGate.fanIn).sum) +
                    (ins.length + 1) * lstConvOverhead d := Nat.add_le_add hlen hex_len
              _ = lstConvOverhead d *
                    (t + 1 + (((C.gates.take t).map ConstDepthGate.fanIn).sum + ins.length)) := by
                ring
          · intro i hi S
            by_cases hit : i = t
            · subst hit; simp only [↓reduceIte]; have h := hout_ok S
              exact ⟨h.1, h.2.1, by rw [hpd]; exact h.2.2.1, by rw [hge]; exact h.2.2.2⟩
            · simp only [hit, ↓reduceIte]; have h := hok i (by omega) S
              exact ⟨by simp; omega, by rw [hpres.1 _ h.1]; exact h.2.1,
                by rw [hpres.2.2 _ h.1]; exact h.2.2.1,
                by rw [hpres.2.1 _ h.1]; exact h.2.2.2⟩
        · push Not at hprod_case
          obtain ⟨extra, W_out, hex_len, hWF_next, hout_ok⟩ :=
            compile_simple_gate_step φ gs hWF_gs C.evalWire C.wireProdDepth W (C.gates[t]'ht_lt)
              hprod_case
              (fun j hj S => by
                cases hg : C.gates[t]'ht_lt with
                | prod ins => exact absurd hg (hprod_case ins)
                | const _ => rw [hg] at hj; cases hj
                | var _ => rw [hg] at hj; cases hj
                | sum ins => rw [hg] at hj hgw; exact hok j (hgw j hj) S)
          have hpres := prefix_preserve gs extra
          refine ⟨gs ++ extra, fun i S => if i = t then W_out S else W i S, ?_, hWF_next, ?_⟩
          · rw [List.length_append, htake]
            calc gs.length + extra.length
                ≤ lstConvOverhead d * (t + ((C.gates.take t).map ConstDepthGate.fanIn).sum) +
                    lstConvOverhead d := Nat.add_le_add hlen hex_len
              _ ≤ lstConvOverhead d *
                    (t + 1 + (((C.gates.take t).map ConstDepthGate.fanIn).sum +
                      (C.gates[t]'ht_lt).fanIn)) := by nlinarith
          · intro i hi S
            by_cases hit : i = t
            · subst hit; simp only [↓reduceIte]; have h := hout_ok S
              refine ⟨h.1, h.2.1, ?_, ?_⟩
              · rw [hpd]
                have hpd_s := h.2.2.1
                cases hg : C.gates[i]'ht_lt with
                | prod ins => exact absurd hg (hprod_case ins)
                | const _ => rw [hg] at hpd_s; exact hpd_s
                | var _ => rw [hg] at hpd_s; exact hpd_s
                | sum ins => rw [hg] at hpd_s; exact hpd_s
              · rw [hge]
                have hev_s := h.2.2.2
                cases hg : C.gates[i]'ht_lt with
                | prod ins => exact absurd hg (hprod_case ins)
                | const _ => rw [hg] at hev_s; exact hev_s
                | var _ => rw [hg] at hev_s; exact hev_s
                | sum ins => rw [hg] at hev_s; exact hev_s
            · simp only [hit, ↓reduceIte]; have h := hok i (by omega) S
              exact ⟨by simp; omega, by rw [hpres.1 _ h.1]; exact h.2.1,
                by rw [hpres.2.2 _ h.1]; exact h.2.2.1,
                by rw [hpres.2.1 _ h.1]; exact h.2.2.2⟩
  rcases hWF.2 with h0 | hout_lt
  · let C_sm : SetMultilinAlgCircuit F w := ⟨[.sum Finset.univ []], 0⟩
    refine ⟨C_sm, ⟨fun i hi => ?_, Or.inr (by simp [C_sm])⟩, ?_, ?_, ?_, ?_⟩
    · have hi0 : i = 0 := by simp [C_sm] at hi; omega
      subst hi0; exact fun _ h => by cases h
    · simp [C_sm, SetMultilinAlgCircuit.prodDepth, SetMultilinAlgCircuit.wireProdDepth,
        SetMultilinAlgCircuit.wireProdDepths, setMultilinProdDepthPrefix, setMultilinGateProdDepth,
        listMax, natAt]
    · simp [C_sm, SetMultilinAlgCircuit.wireSet, SetMultilinGate.blockSet]
    · have hC0 : C.eval = 0 := by
        simp only [ConstDepthAlgCircuit.eval, ConstDepthAlgCircuit.evalWire, polyAt]
        have : C.wireVals = [] := List.eq_nil_of_length_eq_zero (C.wireVals_length.trans h0)
        simp [this]
      rw [hC0, map_zero]
      simp [C_sm, SetMultilinAlgCircuit.eval, SetMultilinAlgCircuit.evalWire,
        SetMultilinAlgCircuit.wireVals, evalSetMultilinPrefix, evalSetMultilinGate, polyAt]
    · have hws : 1 ≤ C.wireSize := by unfold ConstDepthAlgCircuit.wireSize; omega
      have h2 : 2 ≤ lstConvOverhead d := by
        unfold lstConvOverhead; have : 1 ≤ (2 * d + 2) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
        omega
      calc C_sm.size = 2 := rfl
        _ ≤ lstConvOverhead d := h2
        _ ≤ lstConvOverhead d * C.wireSize := Nat.le_mul_of_pos_right _ hws
  · obtain ⟨gs, W, hlen, hWF_gs, hok⟩ := hprefix C.gates.length le_rfl
    have h := hok C.out hout_lt Finset.univ
    let C_sm : SetMultilinAlgCircuit F w := ⟨gs, W C.out Finset.univ⟩
    refine ⟨C_sm, ⟨fun i hi => hWF_gs i hi, Or.inr h.1⟩, h.2.2.1, h.2.1, h.2.2.2, ?_⟩
    have htake_all : C.gates.take C.gates.length = C.gates := List.take_length
    rw [htake_all] at hlen
    have h1 := one_le_lstConvOverhead d
    unfold SetMultilinAlgCircuit.size ConstDepthAlgCircuit.wireSize
    calc gs.length + 1
        ≤ lstConvOverhead d * (C.gates.length + (C.gates.map ConstDepthGate.fanIn).sum) + 1 :=
          Nat.add_le_add_right hlen 1
      _ ≤ lstConvOverhead d * (C.gates.length + (C.gates.map ConstDepthGate.fanIn).sum) +
            lstConvOverhead d := Nat.add_le_add_left h1 _
      _ = lstConvOverhead d * (C.gates.length + (C.gates.map ConstDepthGate.fanIn).sum + 1) := by
          ring

/-! ## Section 4: Flagship Theorem 1 — Unrestricted Constant-Depth `IMM` Lower Bounds -/

/-- Option-valued variable projection matching `immToWordVar F r d hr`. -/
def immToWordVarOpt (r d : Nat) :
    Fin (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))) →
      Option (WordVar (fibSturmianWord r d)) := fun v =>
  let p : Fin d := (finProdFinEquiv.symm v).1
  let ij := finProdFinEquiv.symm (finProdFinEquiv.symm v).2
  let i : Nat := ij.1.val
  let j : Nat := ij.2.val
  if hlt : fibPrefixSum r p.val < Nat.fib r then
    if i < 4 ^ fibPrefixSum r p.val then
      if j / 4 ^ Nat.fib (r + 1) = i then
        some ⟨p, ⟨j % 4 ^ Nat.fib (r + 1), by
          have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
            simp [fibSturmianWord, hlt]
          rw [hw]; exact Nat.mod_lt j (by positivity)⟩⟩
      else none
    else none
  else
    if j < 4 ^ (fibPrefixSum r p.val - Nat.fib r) then
      if i / 4 ^ Nat.fib r = j then
        some ⟨p, ⟨i % 4 ^ Nat.fib r, by
          have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
            simp [fibSturmianWord, hlt]
          rw [hw]; exact Nat.mod_lt i (by positivity)⟩⟩
      else none
    else none

/-- `optVarEval (immToWordVarOpt r d)` coincides identically with `immToWordVar F r d hr`. -/
theorem optVarEval_immToWordVarOpt (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r) :
    optVarEval (R := F) (immToWordVarOpt r d) = immToWordVar F r d hr := by
  funext v; unfold optVarEval immToWordVarOpt immToWordVar; dsimp only; split_ifs <;> rfl

/-- Helper: every entry `immToWordVar F r d hr (immVar p i j)` is either `0` or a single
variable `MvPolynomial.X ⟨p, a⟩` in block `p`. -/
private theorem immToWordVar_eq_zero_or_X (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r)
    (p : Fin d) (i j : Fin (4 ^ Nat.fib (r + 2))) :
    immToWordVar F r d hr (immVar p i j) = 0 ∨
      ∃ a : Fin (4 ^ (fibSturmianWord r d p).natAbs),
        immToWordVar F r d hr (immVar p i j) = MvPolynomial.X ⟨p, a⟩ := by
  rw [← optVarEval_immToWordVarOpt F r d hr]
  unfold optVarEval
  cases h : immToWordVarOpt r d (immVar p i j) with
  | none => exact Or.inl rfl
  | some x =>
      have hfst : x.1 = p := by
        unfold immToWordVarOpt immVar at h
        dsimp only at h
        simp only [Equiv.symm_apply_apply] at h
        split_ifs at h <;> cases h <;> simp [Equiv.symm_apply_apply]
      rcases x with ⟨q, a⟩
      dsimp only at hfst
      subst hfst
      exact Or.inr ⟨a, rfl⟩

/-- `fibWordPoly F r d hr` is set-multilinear on `Finset.univ : Finset (Fin d)`. -/
theorem fibWordPoly_isSetMultilinearOn (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r) :
    IsSetMultilinearOn (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr) := by
  unfold fibWordPoly
  rw [immPoly_eq_sum_paths, map_sum]
  have hsum : ∀ (S : Finset (Fin (d + 1) → Fin (4 ^ Nat.fib (r + 2)))),
      IsSetMultilinearOn (fibSturmianWord r d) Finset.univ
        (∑ π ∈ S, MvPolynomial.aeval (immToWordVar F r d hr)
          (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isSetMultilinearOn_zero (fibSturmianWord r d) Finset.univ
    | insert π tl hnot ih =>
        rw [Finset.sum_insert hnot]
        refine isSetMultilinearOn_add ?_ ih
        by_cases hp : IsIMMPath π
        · rw [ite_eq_left hp, ← prod_genMat_eq_monomial F π, map_prod]
          have hlayer : ∀ (ls : List (Fin d)), ls.Nodup →
              IsSetMultilinearOn (fibSturmianWord r d) ls.toFinset
                (ls.map fun p => MvPolynomial.aeval (immToWordVar F r d hr)
                  (genMat F (4 ^ Nat.fib (r + 2)) d p (π p.castSucc) (π p.succ))).prod := by
            intro ls
            induction ls with
            | nil =>
                intro _
                simpa [MvPolynomial.C_1] using isSetMultilinearOn_C (R := F) (fibSturmianWord r d) 1
            | cons p tl' iht =>
                intro hnd
                rcases List.nodup_cons.mp hnd with ⟨hpnot, hnd_tl⟩
                simp only [List.toFinset_cons, List.map_cons, List.prod_cons]
                have hdisj : Disjoint ({p} : Finset (Fin d)) tl'.toFinset := by
                  rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hpnot
                have hsingle : IsSetMultilinearOn (fibSturmianWord r d) {p}
                    (MvPolynomial.aeval (immToWordVar F r d hr)
                      (genMat F (4 ^ Nat.fib (r + 2)) d p (π p.castSucc) (π p.succ))) := by
                  simp only [genMat, MvPolynomial.aeval_X]
                  rcases immToWordVar_eq_zero_or_X F r d hr p (π p.castSucc) (π p.succ) with
                    h0 | ⟨a, ha⟩
                  · rw [h0]; exact isSetMultilinearOn_zero _ _
                  · rw [ha]; exact isSetMultilinearOn_X (fibSturmianWord r d) p a
                rw [← Finset.singleton_union]
                exact isSetMultilinearOn_mul hdisj hsingle (iht hnd_tl)
          have hfin := hlayer (List.finRange d) (List.nodup_finRange d)
          have htoFin : (List.finRange d).toFinset = Finset.univ := by ext p; simp
          rw [htoFin] at hfin
          have hprod_eq : (∏ p : Fin d, MvPolynomial.aeval (immToWordVar F r d hr)
              (genMat F (4 ^ Nat.fib (r + 2)) d p (π p.castSucc) (π p.succ))) =
              ((List.finRange d).map fun p => MvPolynomial.aeval (immToWordVar F r d hr)
                (genMat F (4 ^ Nat.fib (r + 2)) d p (π p.castSucc) (π p.succ))).prod := by
            rw [← List.ofFn_eq_map, List.prod_ofFn]
          rw [hprod_eq]; exact hfin
        · rw [ite_eq_right hp, map_zero]; exact isSetMultilinearOn_zero _ _
  exact hsum Finset.univ

/-- **Flagship Theorem 1 (`lst_constant_depth_imm_superpoly_lb`):**
Over every field `F` with `HasInvertibleUpTo F d` (in particular `ℚ` for all `d`, and `ZMod p`
for all primes `p > d`), let `r ≥ 2`, `d ≥ 1`, `Δ ≥ 1`, `Λ ≥ 4` satisfy
`4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r` and `Λ * lstBeta Λ (2 * Δ) ≤ d`.
Then every well-formed **unrestricted** (non-multilinear, non-homogeneous) product-depth-`Δ`
algebraic circuit `C : ConstDepthAlgCircuit F (d * (n * n))` computing `immPoly F n d` (where
`n = 4 ^ Nat.fib (r + 2)`) satisfies:
1. `2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize`; and
2. Whenever `lstConvOverhead d ≤ 2 ^ Nat.fib r`:
   `2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize` and `n ^ (Λ - 4) ≤ C.wireSize ^ 6`. -/
theorem lst_constant_depth_imm_superpoly_lb {F : Type} [Field F] {r d Δ Λ : Nat}
    (hinv : HasInvertibleUpTo F d) (hr : 2 ≤ r) (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hΛ : 4 ≤ Λ)
    (hK : 4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r) (hd_ge : Λ * lstBeta Λ (2 * Δ) ≤ d)
    (C : ConstDepthAlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))))
    (hWF : C.WellFormed) (hpd : C.prodDepth ≤ Δ)
    (heval : C.eval = immPoly F (4 ^ Nat.fib (r + 2)) d) :
    2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize ∧
      (lstConvOverhead d ≤ 2 ^ Nat.fib r →
        2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize ∧
        (4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C.wireSize ^ 6) := by
  obtain ⟨C_sm, hWF_sm, hpd_sm, hws_sm, heval_sm, hsize_sm⟩ :=
    lst_depthDelta_to_setMultilinear hinv (immToWordVarOpt r d) C hWF
  have hsm_eval : C_sm.eval = (1 : F) • fibWordPoly F r d (by omega) := by
    rw [heval_sm, heval, optVarEval_immToWordVarOpt F r d (by omega), one_smul]
    exact setMultilinPart_eq_self (fibWordPoly_isSetMultilinearOn F r d (by omega))
  have hlb := lst_imbalanced_setMultilinear_lower_bound hr hd (by omega : 1 ≤ 2 * Δ) hΛ
    hK hd_ge C_sm hWF_sm (hpd_sm.trans (Nat.mul_le_mul_left 2 hpd)) hws_sm one_ne_zero hsm_eval
  have h1 : 2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize :=
    hlb.1.trans hsize_sm
  refine ⟨h1, fun hov => ?_⟩
  have h2 : 2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize := by
    have hsplit : 2 ^ (Nat.fib r * (Λ - 3)) = 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4)) := by
      rw [← pow_add]; congr 1
      have : Λ - 3 = 1 + (Λ - 4) := by omega
      rw [this, mul_add, mul_one]
    have hmul : 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4)) ≤ 2 ^ Nat.fib r * C.wireSize := by
      calc 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4))
          = 2 ^ (Nat.fib r * (Λ - 3)) := hsplit.symm
        _ ≤ lstConvOverhead d * C.wireSize := h1
        _ ≤ 2 ^ Nat.fib r * C.wireSize := Nat.mul_le_mul_right _ hov
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  refine ⟨h2, ?_⟩
  have hfib3 : Nat.fib (r + 2) ≤ 3 * Nat.fib r := fib_add_two_le_three_mul (by omega)
  have h4_le : 4 ^ Nat.fib (r + 2) ≤ 2 ^ (6 * Nat.fib r) := by
    calc 4 ^ Nat.fib (r + 2)
        = (2 ^ 2) ^ Nat.fib (r + 2) := by norm_num
      _ = 2 ^ (2 * Nat.fib (r + 2)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (6 * Nat.fib r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (4 ^ Nat.fib (r + 2)) ^ (Λ - 4)
      ≤ (2 ^ (6 * Nat.fib r)) ^ (Λ - 4) := Nat.pow_le_pow_left h4_le _
    _ = (2 ^ (Nat.fib r * (Λ - 4))) ^ 6 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ C.wireSize ^ 6 := Nat.pow_le_pow_left h2 6

/-- Elementary growth bound: `r ≤ Nat.fib (r + 5)` for all `r : Nat`. -/
theorem le_fib_add_five : ∀ r : Nat, r ≤ Nat.fib (r + 5)
  | 0 => by decide
  | 1 => by decide
  | r + 2 => by
      have ih1 := le_fib_add_five r
      have ih2 := le_fib_add_five (r + 1)
      have hstep : Nat.fib (r + 2 + 5) = Nat.fib (r + 5) + Nat.fib (r + 1 + 5) := by
        change Nat.fib ((r + 5) + 2) = _; rw [Nat.fib_add_two]
      have hpos : 1 ≤ Nat.fib (r + 5) := by
        have := Nat.fib_mono (show 1 ≤ r + 5 by omega); simpa [Nat.fib] using this
      omega

/-- **Unconditional Super-Polynomial Separation Against Any Fixed Polynomial Bound
(`lst_constant_depth_imm_beats_any_poly`):**
For every fixed product-depth `Δ ≥ 1` and every polynomial bound `c * (N + 2) ^ k`, there exist
explicit dimensions `(n, d)` (`n = 4 ^ Nat.fib (r + 2)`, `N = d * (n * n)`) such that **no**
well-formed unrestricted product-depth-`Δ` algebraic circuit `C : ConstDepthAlgCircuit ℚ N` of
`wireSize ≤ c * (N + 2) ^ k` computes `immPoly ℚ n d`. -/
theorem lst_constant_depth_imm_beats_any_poly (Δ c k : Nat) (hΔ : 1 ≤ Δ) :
    ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
      let n := 4 ^ Nat.fib (r + 2)
      let N := d * (n * n)
      ∀ C : ConstDepthAlgCircuit ℚ N,
        C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ n d →
        c * (N + 2) ^ k < C.wireSize := by
  let Λ : Nat := 18 * k + 12
  let d : Nat := Λ * lstBeta Λ (2 * Δ)
  have hΛ : 4 ≤ Λ := by dsimp only [Λ]; omega
  have hβ_pos : 1 ≤ lstBeta Λ (2 * Δ) := lstBeta_pos (by omega) (2 * Δ)
  have hd : 1 ≤ d := by dsimp only [d]; nlinarith
  let r : Nat := max (4 * Λ * lstBeta Λ (2 * Δ)) (lstConvOverhead d + c + d + 4) + 5
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hFr_ge : max (4 * Λ * lstBeta Λ (2 * Δ)) (lstConvOverhead d + c + d + 4) ≤ Nat.fib r :=
    le_fib_add_five _
  have hK : 4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r := (le_max_left _ _).trans hFr_ge
  have hov_le_Fr : lstConvOverhead d + c + d + 4 ≤ Nat.fib r := (le_max_right _ _).trans hFr_ge
  have hov : lstConvOverhead d ≤ 2 ^ Nat.fib r := by
    have hlt := Nat.lt_two_pow_self (n := Nat.fib r); omega
  refine ⟨r, d, hr2, hd, ?_⟩
  change ∀ C : ConstDepthAlgCircuit ℚ (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))),
    C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ (4 ^ Nat.fib (r + 2)) d →
    c * (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)) + 2) ^ k < C.wireSize
  intro C hWF hpd heval
  have hlb := (lst_constant_depth_imm_superpoly_lb (hasInvertibleUpTo_rat d) hr2 hd hΔ hΛ hK le_rfl
    C hWF hpd heval).2 hov
  let n := 4 ^ Nat.fib (r + 2)
  let N := d * (n * n)
  have hFr_lt_n : Nat.fib r < n := by
    have h1 : Nat.fib r ≤ Nat.fib (r + 2) := Nat.fib_mono (by omega)
    have h2 : Nat.fib (r + 2) < 2 ^ Nat.fib (r + 2) := Nat.lt_two_pow_self
    have h3 : 2 ^ Nat.fib (r + 2) ≤ 4 ^ Nat.fib (r + 2) := Nat.pow_le_pow_left (by norm_num) _
    omega
  have hn2 : 2 ≤ n := by
    have : 1 ≤ Nat.fib (r + 2) := by
      have := Nat.fib_mono (show 1 ≤ r + 2 by omega); simpa [Nat.fib] using this
    have : 4 ^ 1 ≤ 4 ^ Nat.fib (r + 2) := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hN2_le : N + 2 ≤ n ^ 3 := by
    have hd2 : d + 2 ≤ n := by omega
    calc d * (n * n) + 2 ≤ d * (n * n) + 2 * (n * n) := by nlinarith
      _ = (d + 2) * (n * n) := by ring
      _ ≤ n * (n * n) := Nat.mul_le_mul_right _ hd2
      _ = n ^ 3 := by ring
  have hc_lt : c < n := by omega
  have hpoly6 : (c * (N + 2) ^ k) ^ 6 < n ^ (Λ - 4) := by
    have h1 : (c * (N + 2) ^ k) ^ 6 ≤ n ^ (18 * k + 6) := by
      calc (c * (N + 2) ^ k) ^ 6
          ≤ (n * (n ^ 3) ^ k) ^ 6 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_of_lt hc_lt) (Nat.pow_le_pow_left hN2_le k)) 6
        _ = (n ^ (3 * k + 1)) ^ 6 := by rw [← pow_mul, ← pow_succ']
        _ = n ^ (18 * k + 6) := by rw [← pow_mul]; congr 1; ring
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right hn2 (by dsimp only [Λ]; omega))
  have hpow_lt : (c * (N + 2) ^ k) ^ 6 < C.wireSize ^ 6 := lt_of_lt_of_le hpoly6 hlb.2
  by_contra hge
  push Not at hge
  have : C.wireSize ^ 6 ≤ (c * (N + 2) ^ k) ^ 6 := Nat.pow_le_pow_left hge 6
  omega

/-! ## Section 5: Finite-Field `EGLT` Multilinear `IPS_{𝔽_q}` Extension -/

/-- Boolean assignment embedding `Bool → F` (`false ↦ 0`, `true ↦ 1`). -/
def boolToField {F : Type} [Zero F] [One F] (b : Bool) : F :=
  if b then 1 else 0

/-- Pointwise Boolean evaluation vector for `WordVar w`. -/
def wordBoolVec {F : Type} [Zero F] [One F] {d : Nat} {w : WordSig d}
    (a : WordVar w → Bool) : WordVar w → F :=
  fun v => boolToField (a v)

/-- Multilinearity predicate on `MvPolynomial α R`: every monomial in `M.support` has individual
degree `≤ 1` in every variable. -/
def IsMultilinearPoly {α R : Type*} [CommSemiring R] (M : MvPolynomial α R) : Prop :=
  ∀ μ ∈ M.support, ∀ v : α, μ v ≤ 1

/-- Indicator Boolean assignment `Finset α → α → Bool` setting variables in `T` to `true` and
all others to `false`. -/
def finsetBoolVec {α : Type*} [DecidableEq α] (T : Finset α) : α → Bool :=
  fun v => decide (v ∈ T)

/-- Set-of-variables multilinear monomial exponent `∑ v ∈ U, single v 1`. -/
noncomputable def setExp {α : Type*} (U : Finset α) : α →₀ Nat :=
  ∑ v ∈ U, Finsupp.single v 1

/-- Support of `setExp U` is `U`. -/
theorem setExp_support {α : Type*} [DecidableEq α] (U : Finset α) :
    (setExp U).support = U := by
  ext v
  rw [Finsupp.mem_support_iff, setExp, Finsupp.finsetSum_apply]
  by_cases hv : v ∈ U
  · rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro x _ hne; rw [Finsupp.single_apply, ite_eq_right hne]
    · intro hnot; exact absurd hv hnot
  · simp only [hv, iff_false, not_not]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    rw [Finsupp.single_apply, ite_eq_right hne]

/-- Alternating cardinality sum over the powerset of any nonempty finite set vanishes in every
commutative ring. -/
private theorem powerset_alternating_sum_zero {α F : Type*} [DecidableEq α] [CommRing F]
    {A : Finset α} (hne : A.Nonempty) :
    (∑ R ∈ A.powerset, (-1 : F) ^ R.card) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let B := A.erase x₀
  have hAB : A = insert x₀ B := (Finset.insert_erase hx₀).symm
  have hx₀_not : x₀ ∉ B := Finset.notMem_erase x₀ _
  rw [hAB, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (fun R₁ h1 R₂ h2 heq => by
        have h1' : x₀ ∉ R₁ := fun h => hx₀_not (Finset.mem_powerset.mp h1 h)
        have h2' : x₀ ∉ R₂ := fun h => hx₀_not (Finset.mem_powerset.mp h2 h)
        simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using
          congrArg (fun C => C.erase x₀) heq)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun R hR => ?_
    have hxR : x₀ ∉ R := fun h => hx₀_not (Finset.mem_powerset.mp hR h)
    rw [Finset.card_insert_of_notMem hxR, pow_succ]; ring
  · rw [Finset.disjoint_left]
    intro R hR hImg
    rcases Finset.mem_image.mp hImg with ⟨R', _, rfl⟩
    exact hx₀_not (Finset.mem_powerset.mp hR (Finset.mem_insert_self x₀ R'))

/-- Evaluation of a multilinear polynomial `M` on `finsetBoolVec T` equals the sum of its
coefficients over all subsets `U ⊆ T`. -/
theorem eval_multilinear_finsetBoolVec {α F : Type} [Fintype α] [DecidableEq α] [CommRing F]
    {M : MvPolynomial α F} (hM : IsMultilinearPoly M) (T : Finset α) :
    MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M =
      ∑ U ∈ T.powerset, M.coeff (setExp U) := by
  classical
  rw [MvPolynomial.eval_eq']
  have hterm : ∀ μ ∈ M.support,
      M.coeff μ * (∏ v : α, boolToField (F := F) (finsetBoolVec T v) ^ μ v) =
        if μ.support ⊆ T then M.coeff μ else 0 := by
    intro μ hμ
    by_cases hsub : μ.support ⊆ T
    · rw [ite_eq_left hsub]
      have hprod1 : (∏ v : α, boolToField (F := F) (finsetBoolVec T v) ^ μ v) = 1 :=
        Finset.prod_eq_one fun v _ => by
          by_cases hv : v ∈ μ.support
          · simp [boolToField, finsetBoolVec, hsub hv]
          · rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
      rw [hprod1, mul_one]
    · rw [ite_eq_right hsub]
      obtain ⟨v, hv_supp, hv_not⟩ := Finset.not_subset.mp hsub
      have hv_ne : μ v ≠ 0 := Finsupp.mem_support_iff.mp hv_supp
      have hprod0 : (∏ x : α, boolToField (F := F) (finsetBoolVec T x) ^ μ x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [boolToField, finsetBoolVec, hv_not, zero_pow hv_ne])
      rw [hprod0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hmono_eq : ∀ μ ∈ M.support, μ = setExp μ.support := by
    intro μ hμ; ext v; rw [setExp, Finsupp.finsetSum_apply]
    by_cases hv : v ∈ μ.support
    · rw [Finset.sum_eq_single v]
      · have h1 := hM μ hμ v
        have hpos : 0 < μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        simp; omega
      · intro x _ hne; rw [Finsupp.single_apply, ite_eq_right hne]
      · intro hnot; exact absurd hv hnot
    · rw [Finsupp.notMem_support_iff.mp hv]; symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finsupp.single_apply, ite_eq_right (fun h : x = v => hv (h ▸ hx))]
  have hRHS_filter : (∑ U ∈ T.powerset, M.coeff (setExp U)) =
      ∑ U ∈ T.powerset.filter (fun U => setExp U ∈ M.support), M.coeff (setExp U) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun U hU hnot => ?_
    exact MvPolynomial.notMem_support_iff.mp fun hm => hnot (Finset.mem_filter.mpr ⟨hU, hm⟩)
  rw [hRHS_filter]
  refine Finset.sum_nbij' (fun μ => μ.support) setExp ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    rcases Finset.mem_filter.mp hμ with ⟨hMμ, hsub⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, by rwa [← hmono_eq μ hMμ]⟩
  · intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hUT, hMU⟩
    exact Finset.mem_filter.mpr ⟨hMU, by rw [setExp_support]; exact Finset.mem_powerset.mp hUT⟩
  · intro μ hμ; exact (hmono_eq μ (Finset.mem_filter.mp hμ).1).symm
  · intro U _; exact setExp_support U
  · intro μ hμ; rw [← hmono_eq μ (Finset.mem_filter.mp hμ).1]

/-- **Boolean-Cube Möbius Inversion (`multilinear_coeff_mobius`):**
For every multilinear polynomial `M : MvPolynomial α F` over a commutative ring `F` and every
subset `S : Finset α`:
`M.coeff (setExp S) = ∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) * M.eval (finsetBoolVec T)`. -/
theorem multilinear_coeff_mobius {α F : Type} [Fintype α] [DecidableEq α] [CommRing F]
    {M : MvPolynomial α F} (hM : IsMultilinearPoly M) (S : Finset α) :
    M.coeff (setExp S) =
      ∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) *
        MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M := by
  simp_rw [eval_multilinear_finsetBoolVec hM, Finset.mul_sum]
  have hswap : (∑ T ∈ S.powerset, ∑ U ∈ T.powerset,
        (-1 : F) ^ (S.card - T.card) * M.coeff (setExp U)) =
      ∑ U ∈ S.powerset, (∑ T ∈ S.powerset.filter (fun T => U ⊆ T),
        (-1 : F) ^ (S.card - T.card)) * M.coeff (setExp U) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p : (T : Finset α) × Finset α => (⟨p.2, p.1⟩ : (U : Finset α) × Finset α))
      ?_ ?_ ?_ ?_
    · rintro ⟨T, U⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hp.2.trans hp.1),
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hp.1, hp.2⟩⟩
    · rintro ⟨T₁, U₁⟩ _ ⟨T₂, U₂⟩ _ heq; cases heq; rfl
    · rintro ⟨U, T⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp
      exact ⟨⟨T, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hp.2.1,
        Finset.mem_powerset.mpr hp.2.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hswap, Finset.sum_eq_single S]
  · have hfilt : S.powerset.filter (fun T => S ⊆ T) = {S} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  · intro U hU hne
    have hUS : U ⊆ S := Finset.mem_powerset.mp hU
    have hdiff_ne : (S \ U).Nonempty := Finset.sdiff_nonempty.mpr fun h => hne (Finset.Subset.antisymm hUS h)
    have hbij : (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : F) ^ (S.card - T.card)) =
        ∑ R ∈ (S \ U).powerset, (-1 : F) ^ R.card := by
      refine Finset.sum_nbij (fun T => S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff le_rfl (Finset.mem_filter.mp hT).2)
      · intro T₁ h1 T₂ h2 heq
        dsimp only at heq
        have h1S := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
        have h2S := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
        rw [← Finset.sdiff_sdiff_eq_self h1S, ← Finset.sdiff_sdiff_eq_self h2S, heq]
      · intro R hR
        have hRsub := Finset.mem_powerset.mp hR
        refine ⟨S \ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          fun x hx => Finset.mem_sdiff.mpr ⟨hUS hx, fun hxR => (Finset.mem_sdiff.mp (hRsub hxR)).2 hx⟩⟩,
          Finset.sdiff_sdiff_eq_self (hRsub.trans Finset.sdiff_subset)⟩
      · intro T hT
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
    rw [hbij, powerset_alternating_sum_zero hdiff_ne, zero_mul]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr le_rfl) hnot

/-- Every coefficient of `fibWordPoly F r d hr` is either `0` or `1` (at most one valid `IMM`
stack path realizes any given set-multilinear monomial). -/
theorem fibWordPoly_coeff_zero_or_one (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r)
    (μ : WordVar (fibSturmianWord r d) →₀ Nat) :
    (fibWordPoly F r d hr).coeff μ = 0 ∨ (fibWordPoly F r d hr).coeff μ = 1 := by
  classical
  unfold fibWordPoly
  rw [immPoly_eq_sum_paths, map_sum, MvPolynomial.coeff_sum]
  let term (π : Fin (d + 1) → Fin (4 ^ Nat.fib (r + 2))) : F :=
    (MvPolynomial.aeval (immToWordVar F r d hr)
      (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0)).coeff μ
  have hterm01 : ∀ π, term π = 0 ∨ term π = 1 := by
    intro π; dsimp only [term]
    by_cases hp : IsIMMPath π
    · rw [ite_eq_left hp, ← prod_genMat_eq_monomial F π, map_prod]
      have hfac : ∀ p : Fin d,
          MvPolynomial.aeval (immToWordVar F r d hr)
            (genMat F (4 ^ Nat.fib (r + 2)) d p (π p.castSucc) (π p.succ)) =
          immToWordVar F r d hr (immVar p (π p.castSucc) (π p.succ)) := fun p => by simp [genMat]
      simp_rw [hfac]
      by_cases hvalid : ∀ p : Fin d, ∃ x : WordVar (fibSturmianWord r d),
          immToWordVar F r d hr (immVar p (π p.castSucc) (π p.succ)) = MvPolynomial.X x
      · choose x hx using hvalid
        simp_rw [hx, MvPolynomial.X, ← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · push Not at hvalid; obtain ⟨p, hp0⟩ := hvalid
        have hzero : immToWordVar F r d hr (immVar p (π p.castSucc) (π p.succ)) = 0 := by
          rcases immToWordVar_eq_zero_or_X F r d hr p (π p.castSucc) (π p.succ) with h0 | ⟨a, ha⟩
          · exact h0
          · exact absurd ha (hp0 ⟨p, a⟩)
        rw [Finset.prod_eq_zero (Finset.mem_univ p) hzero, mv_coeff_zero]
        exact Or.inl rfl
    · rw [ite_eq_right hp, map_zero, mv_coeff_zero]; exact Or.inl rfl
  have hunique : ∀ p₁ p₂, term p₁ ≠ 0 → term p₂ ≠ 0 → p₁ = p₂ := by
    intro p₁ p₂ h1 h2
    have hextract : ∀ π, term π ≠ 0 →
        (π 0).val = 0 ∧
        isSMMono (fibSturmianWord r d) Finset.univ μ ∧
        ∀ p : Fin d,
          if hlt : fibPrefixSum r p.val < Nat.fib r then
            (π p.succ).val / 4 ^ Nat.fib (r + 1) = (π p.castSucc).val ∧
            μ ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩ = 1
          else
            (π p.castSucc).val / 4 ^ Nat.fib r = (π p.succ).val := by
      intro π hne; dsimp only [term] at hne
      have hp : IsIMMPath π := by
        by_contra hnot; rw [ite_eq_right hnot, map_zero, mv_coeff_zero] at hne; exact hne rfl
      rw [ite_eq_left hp, ← prod_genMat_eq_monomial F π, map_prod] at hne
      have hfac : ∀ p : Fin d,
          MvPolynomial.aeval (immToWordVar F r d hr)
            (genMat F (4 ^ Nat.fib (r + 2)) d p (π p.castSucc) (π p.succ)) =
          immToWordVar F r d hr (immVar p (π p.castSucc) (π p.succ)) := fun p => by simp [genMat]
      simp_rw [hfac] at hne
      have hall_var : ∀ q : Fin d, ∃ a : Fin (4 ^ (fibSturmianWord r d q).natAbs),
          immToWordVar F r d hr (immVar q (π q.castSucc) (π q.succ)) = MvPolynomial.X ⟨q, a⟩ := by
        intro q
        have hq_ne : immToWordVar F r d hr (immVar q (π q.castSucc) (π q.succ)) ≠ 0 := fun h0 =>
          hne (by rw [Finset.prod_eq_zero (Finset.mem_univ q) h0, mv_coeff_zero])
        rcases immToWordVar_eq_zero_or_X F r d hr q (π q.castSucc) (π q.succ) with h0 | ⟨a, ha⟩
        · exact absurd h0 hq_ne
        · exact ⟨a, ha⟩
      choose a ha using hall_var
      have hμ_eq : ∑ q : Fin d, Finsupp.single (⟨q, a q⟩ : WordVar (fibSturmianWord r d)) 1 = μ := by
        simp_rw [ha, MvPolynomial.X, ← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial] at hne
        by_contra hneq; rw [ite_eq_right hneq] at hne; exact hne rfl
      have hsm_μ : isSMMono (fibSturmianWord r d) Finset.univ μ := by
        rw [← hμ_eq]
        refine ⟨fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
        have hpt : ∀ x : Fin (4 ^ (fibSturmianWord r d i).natAbs),
            (∑ q : Fin d, Finsupp.single (⟨q, a q⟩ : WordVar (fibSturmianWord r d)) 1) ⟨i, x⟩ =
            if a i = x then 1 else 0 := fun x => by
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
          · by_cases hax : a i = x
            · subst hax; simp
            · have hne_v : (⟨i, a i⟩ : WordVar (fibSturmianWord r d)) ≠ ⟨i, x⟩ := fun h =>
                hax (eq_of_heq (Sigma.mk.inj h).2)
              rw [Finsupp.single_apply, ite_eq_right hne_v, ite_eq_right hax]
          · intro q _ hqi; rw [Finsupp.single_apply, ite_eq_right (fun h => hqi (congrArg Sigma.fst h))]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        simp_rw [hpt]; rw [Finset.sum_eq_single (a i)]
        · simp
        · intro x _ hxa; exact ite_eq_right (Ne.symm hxa)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      refine ⟨by rw [hp.1]; rfl, hsm_μ, fun p => ?_⟩
      have hp_ne : immToWordVar F r d hr (immVar p (π p.castSucc) (π p.succ)) ≠ 0 := fun h0 =>
        hne (by rw [Finset.prod_eq_zero (Finset.mem_univ p) h0, mv_coeff_zero])
      by_cases hlt : fibPrefixSum r p.val < Nat.fib r
      · rw [dite_eq_left hlt]
        have hpa := ha p
        unfold immToWordVar immVar at hpa hp_ne
        simp only [Equiv.symm_apply_apply, dite_eq_left hlt] at hpa hp_ne
        split_ifs at hpa hp_ne with h1 h2
        · refine ⟨h2, ?_⟩
          have hX_inj : (⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩ : WordVar (fibSturmianWord r d)) =
              ⟨p, a p⟩ := by
            have hvar_eq : (⟨(finProdFinEquiv.symm
                (finProdFinEquiv (p, finProdFinEquiv (π p.castSucc, π p.succ)))).1,
                ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                  simp only [Equiv.symm_apply_apply]
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩ : WordVar (fibSturmianWord r d)) =
                ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩ :=
              Sigma.ext (by simp) ((Fin.heq_ext_iff (by simp)).mpr rfl)
            rw [hvar_eq] at hpa
            have := congrArg (fun P => P.coeff (Finsupp.single (⟨p, a p⟩ : WordVar (fibSturmianWord r d)) 1)) hpa
            rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X, ite_eq_left rfl] at this
            by_contra hneq
            have hneq_s : Finsupp.single (⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), _⟩⟩ :
                WordVar (fibSturmianWord r d)) 1 ≠ Finsupp.single ⟨p, a p⟩ 1 := fun hs => by
              apply hneq
              have hpt := congrArg (fun m : WordVar (fibSturmianWord r d) →₀ Nat => m ⟨p, a p⟩) hs
              rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl] at hpt
              by_contra hneq2; rw [ite_eq_right hneq2] at hpt; omega
            rw [ite_eq_right hneq_s] at this
            exact hne (by
              have hprod : (∏ x : Fin d, immToWordVar F r d hr (immVar x (π x.castSucc) (π x.succ))) =
                  MvPolynomial.monomial μ (1 : F) := by
                simp_rw [ha, MvPolynomial.X]
                rw [← MvPolynomial.monomial_sum_one, hμ_eq]
              rw [hprod, MvPolynomial.coeff_monomial, ite_eq_left rfl]
              exact this.symm)
          rw [hX_inj, ← hμ_eq, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
          · simp
          · intro q _ hqp; rw [Finsupp.single_apply, ite_eq_right (fun h => hqp (congrArg Sigma.fst h))]
          · intro hnot; exact absurd (Finset.mem_univ p) hnot
        · exact absurd rfl hp_ne
        · exact absurd rfl hp_ne
      · rw [dite_eq_right hlt]
        unfold immToWordVar immVar at hp_ne
        simp only [Equiv.symm_apply_apply, dite_eq_right hlt] at hp_ne
        split_ifs at hp_ne with h1 h2
        · exact h2
        · exact absurd rfl hp_ne
        · exact absurd rfl hp_ne
    obtain ⟨h01, hsm_μ, hst1⟩ := hextract p₁ h1
    obtain ⟨h02, _, hst2⟩ := hextract p₂ h2
    have hval_eq : ∀ k (hk : k ≤ d),
        (p₁ ⟨k, Nat.lt_succ_of_le hk⟩).val = (p₂ ⟨k, Nat.lt_succ_of_le hk⟩).val := by
      intro k
      induction k with
      | zero => intro _; exact h01.trans h02.symm
      | succ k ih =>
          intro hk
          have hprev := ih (Nat.le_of_succ_le hk)
          have hs1 := hst1 ⟨k, hk⟩
          have hs2 := hst2 ⟨k, hk⟩
          by_cases hlt : fibPrefixSum r k < Nat.fib r
          · rw [dite_eq_left hlt] at hs1 hs2
            have hdiv : (p₁ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val / 4 ^ Nat.fib (r + 1) =
                (p₂ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val / 4 ^ Nat.fib (r + 1) :=
              hs1.1.trans (hprev.trans hs2.1.symm)
            have hmod : (p₁ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val % 4 ^ Nat.fib (r + 1) =
                (p₂ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val % 4 ^ Nat.fib (r + 1) := by
              by_contra hne
              set b₁ : Fin (4 ^ (fibSturmianWord r d ⟨k, hk⟩).natAbs) :=
                ⟨(p₁ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d ⟨k, hk⟩).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩
              set b₂ : Fin (4 ^ (fibSturmianWord r d ⟨k, hk⟩).natAbs) :=
                ⟨(p₂ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d ⟨k, hk⟩).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩
              have hbne : b₁ ≠ b₂ := fun h => hne (congrArg Fin.val h)
              have hsum1 := hsm_μ.1 ⟨k, hk⟩ (Finset.mem_univ _)
              have hpair : μ ⟨⟨k, hk⟩, b₁⟩ + μ ⟨⟨k, hk⟩, b₂⟩ ≤
                  ∑ a : Fin (4 ^ (fibSturmianWord r d ⟨k, hk⟩).natAbs), μ ⟨⟨k, hk⟩, a⟩ := by
                calc μ ⟨⟨k, hk⟩, b₁⟩ + μ ⟨⟨k, hk⟩, b₂⟩
                    = ∑ a ∈ ({b₁, b₂} : Finset _), μ ⟨⟨k, hk⟩, a⟩ := by rw [Finset.sum_pair hbne]
                  _ ≤ ∑ a : Fin (4 ^ (fibSturmianWord r d ⟨k, hk⟩).natAbs), μ ⟨⟨k, hk⟩, a⟩ :=
                      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              have h1' : μ ⟨⟨k, hk⟩, b₁⟩ = 1 := hs1.2
              have h2' : μ ⟨⟨k, hk⟩, b₂⟩ = 1 := hs2.2
              omega
            have h1 := Nat.div_add_mod (p₁ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val (4 ^ Nat.fib (r + 1))
            have h2 := Nat.div_add_mod (p₂ ⟨k + 1, Nat.lt_succ_of_le hk⟩).val (4 ^ Nat.fib (r + 1))
            rw [hdiv, hmod] at h1; omega
          · rw [dite_eq_right hlt] at hs1 hs2
            change (p₁ (⟨k, hk⟩ : Fin d).castSucc).val = (p₂ (⟨k, hk⟩ : Fin d).castSucc).val at hprev
            exact hs1.symm.trans (by rw [hprev]; exact hs2)
    exact funext fun k => Fin.ext (hval_eq k.val (Nat.le_of_lt_succ k.isLt))
  by_cases hex : ∃ π, term π ≠ 0
  · obtain ⟨π₀, hπ₀⟩ := hex
    rw [Finset.sum_eq_single π₀]
    · exact hterm01 π₀
    · intro π _ hne; by_contra hnz; exact hne (hunique π π₀ hnz hπ₀)
    · intro hnot; exact absurd (Finset.mem_univ π₀) hnot
  · push Not at hex
    exact Or.inl (Finset.sum_eq_zero fun π _ => hex π)

/-- **Block-At-Most-One Boolean Slice (`BlockAtMostOne`):**
A Boolean assignment `a : WordVar w → Bool` setting at most one variable to `true` in each
block `i : Fin d`. -/
def BlockAtMostOne {d : Nat} {w : WordSig d} (a : WordVar w → Bool) : Prop :=
  ∀ (i : Fin d) (b₁ b₂ : Fin (4 ^ (w i).natAbs)),
    a ⟨i, b₁⟩ = true → a ⟨i, b₂⟩ = true → b₁ = b₂

/-- **Boolean Unsatisfiability of `1 + fibWordPoly` on `BlockAtMostOne` over Every Field of
Characteristic `≠ 2` (`one_add_fibWordPoly_nonvanishing_slice`):**
Over every field `F` with `(2 : F) ≠ 0` (including `ℚ` and every odd prime field `ZMod p`),
`1 + fibWordPoly F r d hr` evaluates to either `1` or `2` (never `0`) on every `BlockAtMostOne`
Boolean assignment. -/
theorem one_add_fibWordPoly_nonvanishing_slice {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (r d : Nat) (hr : 1 ≤ r) (a : WordVar (fibSturmianWord r d) → Bool)
    (hslice : BlockAtMostOne a) :
    MvPolynomial.eval (wordBoolVec (F := F) a) (1 + fibWordPoly F r d hr) ≠ 0 := by
  classical
  have hsm := fibWordPoly_isSetMultilinearOn F r d hr
  have hval01 : MvPolynomial.eval (wordBoolVec (F := F) a) (fibWordPoly F r d hr) = 0 ∨
      MvPolynomial.eval (wordBoolVec (F := F) a) (fibWordPoly F r d hr) = 1 := by
    by_cases hall : ∀ i : Fin d, ∃ b : Fin (4 ^ (fibSturmianWord r d i).natAbs), a ⟨i, b⟩ = true
    · choose b hb using hall
      let μ₀ : WordVar (fibSturmianWord r d) →₀ Nat :=
        ∑ i : Fin d, Finsupp.single (⟨i, b i⟩ : WordVar (fibSturmianWord r d)) 1
      have heval_eq : MvPolynomial.eval (wordBoolVec (F := F) a) (fibWordPoly F r d hr) =
          (fibWordPoly F r d hr).coeff μ₀ := by
        rw [MvPolynomial.eval_eq']
        have hterm : ∀ μ ∈ (fibWordPoly F r d hr).support,
            (fibWordPoly F r d hr).coeff μ *
              (∏ v : WordVar (fibSturmianWord r d), wordBoolVec (F := F) a v ^ μ v) =
              if μ = μ₀ then (fibWordPoly F r d hr).coeff μ₀ else 0 := by
          intro μ hμ
          by_cases hEq : μ = μ₀
          · subst hEq; rw [ite_eq_left rfl]
            have hprod1 : (∏ v : WordVar (fibSturmianWord r d), wordBoolVec (F := F) a v ^ μ₀ v) = 1 :=
              Finset.prod_eq_one fun v _ => by
                by_cases hv : v ∈ μ₀.support
                · have hveq : v = ⟨v.1, b v.1⟩ := by
                    have hnz : μ₀ v ≠ 0 := Finsupp.mem_support_iff.mp hv
                    dsimp only [μ₀] at hnz
                    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single v.1] at hnz
                    · by_contra hne
                      rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
                    · intro i _ hi
                      rw [Finsupp.single_apply, ite_eq_right (fun h => hi (congrArg Sigma.fst h))]
                    · intro hnot; exact absurd (Finset.mem_univ v.1) hnot
                  rw [hveq]; simp [wordBoolVec, boolToField, hb]
                · rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
            rw [hprod1, mul_one]
          · rw [ite_eq_right hEq]
            have hex_false : ∃ v ∈ μ.support, a v = false := by
              by_contra htrue; push Not at htrue; apply hEq; ext v
              have h1 := (hsm μ hμ).1 v.1 (Finset.mem_univ v.1)
              have hμ_le : ∀ x : Fin (4 ^ (fibSturmianWord r d v.1).natAbs),
                  μ ⟨v.1, x⟩ ≠ 0 → x = b v.1 := fun x hnx => by
                have hat : a ⟨v.1, x⟩ = true := by
                  have hnf := htrue ⟨v.1, x⟩ (Finsupp.mem_support_iff.mpr hnx)
                  cases hax : a ⟨v.1, x⟩ <;> simp_all
                exact hslice v.1 x (b v.1) hat (hb v.1)
              have hμ_b : μ ⟨v.1, b v.1⟩ = 1 := by
                rw [Finset.sum_eq_single (b v.1)] at h1
                · exact h1
                · intro x _ hxb; by_contra hnx; exact hxb (hμ_le x hnx)
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              have hμ0_v : μ₀ v = if v.2 = b v.1 then 1 else 0 := by
                dsimp only [μ₀]; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single v.1]
                · rcases v with ⟨i, x⟩
                  by_cases hx : x = b i
                  · subst hx; simp
                  · have hne : (⟨i, b i⟩ : WordVar (fibSturmianWord r d)) ≠ ⟨i, x⟩ := fun h =>
                      hx (eq_of_heq (Sigma.mk.inj h).2).symm
                    rw [Finsupp.single_apply, ite_eq_right hne, ite_eq_right hx]
                · intro i _ hi
                  rw [Finsupp.single_apply, ite_eq_right (fun h => hi (congrArg Sigma.fst h))]
                · intro hnot; exact absurd (Finset.mem_univ v.1) hnot
              rw [hμ0_v]; rcases v with ⟨i, x⟩
              by_cases hx : x = b i
              · subst hx; simp [hμ_b]
              · rw [ite_eq_right hx]; by_contra hnx; exact hx (hμ_le x hnx)
            obtain ⟨v, hv, haf⟩ := hex_false
            have hne0 : μ v ≠ 0 := Finsupp.mem_support_iff.mp hv
            have hprod0 : (∏ x : WordVar (fibSturmianWord r d), wordBoolVec (F := F) a x ^ μ x) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ v)
                (by simp [wordBoolVec, boolToField, haf, zero_pow hne0])
            rw [hprod0, mul_zero]
        rw [Finset.sum_congr rfl hterm]
        by_cases hmem : μ₀ ∈ (fibWordPoly F r d hr).support
        · rw [Finset.sum_eq_single μ₀]
          · simp
          · intro μ _ hne; exact ite_eq_right hne
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun μ hμ => ite_eq_right (fun h : μ = μ₀ => hmem (h ▸ hμ))
      rw [heval_eq]; exact fibWordPoly_coeff_zero_or_one F r d hr μ₀
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall; refine Or.inl ?_
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have h1 := (hsm μ hμ).1 i₀ (Finset.mem_univ i₀)
      have hex : ∃ x : Fin (4 ^ (fibSturmianWord r d i₀).natAbs), μ ⟨i₀, x⟩ ≠ 0 := by
        by_contra hnone; push Not at hnone
        have : (∑ x : Fin (4 ^ (fibSturmianWord r d i₀).natAbs), μ ⟨i₀, x⟩) = 0 :=
          Finset.sum_eq_zero fun x _ => hnone x
        omega
      obtain ⟨x, hx⟩ := hex
      have hax : a ⟨i₀, x⟩ = false := by
        cases h : a ⟨i₀, x⟩
        · rfl
        · exact absurd h (hi₀ x)
      have hprod0 : (∏ v : WordVar (fibSturmianWord r d), wordBoolVec (F := F) a v ^ μ v) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, x⟩ : WordVar (fibSturmianWord r d)))
          (by simp [wordBoolVec, boolToField, hax, zero_pow hx])
      rw [hprod0, mul_zero]
  rw [map_add, map_one]
  rcases hval01 with h0 | h1
  · rw [h0, add_zero]; exact one_ne_zero
  · rw [h1]; norm_num; exact h2

/-- **Boolean-Cube Möbius Inversion for `1 / (1 + fibWordPoly)`
(`invBoolPoly_one_add_fibWordPoly_smPart`):**
Over every field `F` with `(2 : F) ≠ 0`, let `r ≥ 1`, `d ≥ 1`, and let `M` be **any**
multilinear polynomial satisfying `(1 + fibWordPoly F r d hr).eval (wordBoolVec a) *
M.eval (wordBoolVec a) = 1` on all `BlockAtMostOne` Boolean assignments `a`. Then the exact
degree-`d` set-multilinear part of `M` equals `(-(2 : F)⁻¹) • fibWordPoly F r d hr`. -/
theorem invBoolPoly_one_add_fibWordPoly_smPart {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {r d : Nat} (hr : 1 ≤ r) (hd : 1 ≤ d)
    {M : MvPolynomial (WordVar (fibSturmianWord r d)) F} (hM : IsMultilinearPoly M)
    (hinv_bool : ∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
      MvPolynomial.eval (wordBoolVec (F := F) a) (1 + fibWordPoly F r d hr) *
        MvPolynomial.eval (wordBoolVec (F := F) a) M = 1) :
    setMultilinPart (fibSturmianWord r d) Finset.univ M =
      (-(2 : F)⁻¹) • fibWordPoly F r d hr := by
  classical
  have hsm_f := fibWordPoly_isSetMultilinearOn F r d hr
  ext μ
  rw [coeff_setMultilinPart, MvPolynomial.coeff_smul]
  by_cases hsm : isSMMono (fibSturmianWord r d) Finset.univ μ
  · rw [ite_eq_left hsm]
    obtain ⟨hμ1, hcardS_raw⟩ := isSMMono_support_card hsm
    have hcardS : μ.support.card = d := by simpa using hcardS_raw
    have hμ_setExp : μ = setExp μ.support := by
      ext v; rw [setExp, Finsupp.finsetSum_apply]
      by_cases hv : v ∈ μ.support
      · rw [Finset.sum_eq_single v]
        · simp [hμ1 v hv]
        · intro x _ hne; rw [Finsupp.single_apply, ite_eq_right hne]
        · intro hnot; exact absurd hv hnot
      · rw [Finsupp.notMem_support_iff.mp hv]; symm
        refine Finset.sum_eq_zero fun x hx =>
          by rw [Finsupp.single_apply, ite_eq_right (fun h : x = v => hv (h ▸ hx))]
    have hslice_T : ∀ T ⊆ μ.support, BlockAtMostOne (finsetBoolVec T) := by
      intro T hT i b₁ b₂ h1 h2
      have hm1 := hT (of_decide_eq_true h1)
      have hm2 := hT (of_decide_eq_true h2)
      have hpos1 : 0 < μ ⟨i, b₁⟩ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm1)
      have hpos2 : 0 < μ ⟨i, b₂⟩ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm2)
      by_contra hne
      have hsum1 := hsm.1 i (Finset.mem_univ i)
      have hpair : μ ⟨i, b₁⟩ + μ ⟨i, b₂⟩ ≤
          ∑ a : Fin (4 ^ (fibSturmianWord r d i).natAbs), μ ⟨i, a⟩ := by
        calc μ ⟨i, b₁⟩ + μ ⟨i, b₂⟩ = ∑ a ∈ ({b₁, b₂} : Finset _), μ ⟨i, a⟩ := by
              rw [Finset.sum_pair hne]
          _ ≤ ∑ a : Fin (4 ^ (fibSturmianWord r d i).natAbs), μ ⟨i, a⟩ :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have hM_strict : ∀ T ∈ μ.support.powerset, T ≠ μ.support →
        MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M = 1 := by
      intro T hT hne
      have hTS : T ⊆ μ.support := Finset.mem_powerset.mp hT
      have hf0 : MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v))
          (fibWordPoly F r d hr) = 0 := by
        have hcard_lt : T.card < d := by
          have hlt : T.card < μ.support.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩)
          omega
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_eq_zero fun ν hν => ?_
        have hν_card : ν.support.card = d := by simpa using (isSMMono_support_card (hsm_f ν hν)).2
        have hnot_sub : ¬ ν.support ⊆ T := fun hsub => by have := Finset.card_le_card hsub; omega
        obtain ⟨v, hv_supp, hv_not⟩ := Finset.not_subset.mp hnot_sub
        have hv_ne : ν v ≠ 0 := Finsupp.mem_support_iff.mp hv_supp
        have hprod0 : (∏ x : WordVar (fibSturmianWord r d),
            boolToField (F := F) (finsetBoolVec T x) ^ ν x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v)
            (by simp [boolToField, finsetBoolVec, hv_not, zero_pow hv_ne])
        rw [hprod0, mul_zero]
      have hmul := hinv_bool (finsetBoolVec T) (hslice_T T hTS)
      change MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) (1 + fibWordPoly F r d hr) *
          MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M = 1 at hmul
      rw [map_add, map_one, hf0, add_zero, one_mul] at hmul; exact hmul
    have hf_top : MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v))
        (fibWordPoly F r d hr) = (fibWordPoly F r d hr).coeff μ := by
      rw [MvPolynomial.eval_eq']
      have hterm : ∀ ν ∈ (fibWordPoly F r d hr).support,
          (fibWordPoly F r d hr).coeff ν *
            (∏ x : WordVar (fibSturmianWord r d),
              boolToField (F := F) (finsetBoolVec μ.support x) ^ ν x) =
            if ν = μ then (fibWordPoly F r d hr).coeff μ else 0 := by
        intro ν hν
        by_cases hEq : ν = μ
        · subst hEq; rw [ite_eq_left rfl]
          have hprod1 : (∏ x : WordVar (fibSturmianWord r d),
              boolToField (F := F) (finsetBoolVec ν.support x) ^ ν x) = 1 :=
            Finset.prod_eq_one fun x _ => by
              by_cases hx : x ∈ ν.support
              · simp [boolToField, finsetBoolVec, hx]
              · rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
          rw [hprod1, mul_one]
        · rw [ite_eq_right hEq]
          have hnot_sub : ¬ ν.support ⊆ μ.support := fun hsub => by
            obtain ⟨hν1, hνc⟩ := isSMMono_support_card (hsm_f ν hν)
            have hν_card : ν.support.card = d := by simpa using hνc
            have hsupp_eq : ν.support = μ.support := Finset.eq_of_subset_of_card_le hsub (by omega)
            apply hEq; ext v
            by_cases hv : v ∈ μ.support
            · exact (hν1 v (hsupp_eq.symm ▸ hv)).trans (hμ1 v hv).symm
            · rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp (hsupp_eq.symm ▸ hv)]
          obtain ⟨v, hv_supp, hv_not⟩ := Finset.not_subset.mp hnot_sub
          have hv_ne : ν v ≠ 0 := Finsupp.mem_support_iff.mp hv_supp
          have hprod0 : (∏ x : WordVar (fibSturmianWord r d),
              boolToField (F := F) (finsetBoolVec μ.support x) ^ ν x) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ v)
              (by simp [boolToField, finsetBoolVec, hv_not, zero_pow hv_ne])
          rw [hprod0, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : μ ∈ (fibWordPoly F r d hr).support
      · rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hne; exact ite_eq_right hne
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun ν hν => ite_eq_right (fun h : ν = μ => hmem (h ▸ hν))
    have hmob := multilinear_coeff_mobius hM μ.support
    rw [← hμ_setExp] at hmob; rw [hmob]
    have halt0 : (∑ T ∈ μ.support.powerset, (-1 : F) ^ (μ.support.card - T.card)) = 0 := by
      have hbij : (∑ T ∈ μ.support.powerset, (-1 : F) ^ (μ.support.card - T.card)) =
          ∑ R ∈ μ.support.powerset, (-1 : F) ^ R.card := by
        refine Finset.sum_nbij (fun T => μ.support \ T)
          (fun T _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
          (fun T₁ h1 T₂ h2 heq => by
            dsimp only at heq
            rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h1),
              ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h2), heq])
          (fun R hR => ⟨μ.support \ R, Finset.mem_powerset.mpr Finset.sdiff_subset,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)⟩)
          (fun T hT => by rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)])
      rw [hbij]
      exact powerset_alternating_sum_zero (Finset.card_pos.mp (by omega))
    have hdiff : (∑ T ∈ μ.support.powerset, (-1 : F) ^ (μ.support.card - T.card) *
        MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M) =
        MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v)) M - 1 := by
      have hsub_sum : (∑ T ∈ μ.support.powerset, (-1 : F) ^ (μ.support.card - T.card) *
          (MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M - 1)) =
          MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v)) M - 1 := by
        rw [Finset.sum_eq_single μ.support]
        · simp
        · intro T hT hne; rw [hM_strict T hT hne, sub_self, mul_zero]
        · intro hnot; exact absurd (Finset.mem_powerset.mpr le_rfl) hnot
      have hexpand : (∑ T ∈ μ.support.powerset, (-1 : F) ^ (μ.support.card - T.card) *
          (MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M - 1)) =
          (∑ T ∈ μ.support.powerset, (-1 : F) ^ (μ.support.card - T.card) *
            MvPolynomial.eval (fun v => boolToField (finsetBoolVec T v)) M) -
          ∑ T ∈ μ.support.powerset, (-1 : F) ^ (μ.support.card - T.card) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hexpand, halt0, sub_zero] at hsub_sum; exact hsub_sum
    rw [hdiff]
    have hmul_top := hinv_bool (finsetBoolVec μ.support) (hslice_T μ.support le_rfl)
    change MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v))
        (1 + fibWordPoly F r d hr) *
        MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v)) M = 1 at hmul_top
    rw [map_add, map_one, hf_top] at hmul_top
    rcases fibWordPoly_coeff_zero_or_one F r d hr μ with h0 | h1
    · rw [h0, add_zero, one_mul] at hmul_top; rw [h0, hmul_top, sub_self, smul_zero]
    · rw [h1] at hmul_top ⊢
      have h2eq : (1 + 1 : F) = (2 : F) := by norm_num
      rw [h2eq] at hmul_top
      have hM_val : MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v)) M =
          (2 : F)⁻¹ := by
        calc MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v)) M
            = (2 : F)⁻¹ * ((2 : F) *
                MvPolynomial.eval (fun v => boolToField (finsetBoolVec μ.support v)) M) := by
              rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
          _ = (2 : F)⁻¹ * 1 := by rw [hmul_top]
          _ = (2 : F)⁻¹ := mul_one _
      rw [hM_val, smul_eq_mul, mul_one]
      field_simp [h2]; ring
  · rw [ite_eq_right hsm]
    have hf0 : (fibWordPoly F r d hr).coeff μ = 0 := by
      by_contra hne; exact hsm (hsm_f μ (MvPolynomial.mem_support_iff.mpr hne))
    rw [hf0, smul_zero]

/-- **Finite-Field `EGLT` Constant-Depth Multilinear `IPS_{𝔽_q}` Extension
(`lst_eglt_const_depth_multilinear_lb`):**
Over every field `F` with `HasInvertibleUpTo F d` and `(2 : F) ≠ 0` (covering `ℚ` for all `d`
and every odd prime field `ZMod p` with `d < p` and `3 ≤ p`), let `r ≥ 2`, `d ≥ 1`, `Δ ≥ 1`,
`Λ ≥ 4` satisfy `4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r` and `Λ * lstBeta Λ (2 * Δ) ≤ d`.
Let `C` be any well-formed unrestricted product-depth-`Δ` circuit whose output polynomial is
multilinear and acts as a Boolean functional inverse of `1 + fibWordPoly F r d hr` on
`BlockAtMostOne` assignments. Then:
1. `2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize`; and
2. Whenever `lstConvOverhead d ≤ 2 ^ Nat.fib r`:
   `2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize` and `(4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C.wireSize ^ 6`. -/
theorem lst_eglt_const_depth_multilinear_lb {F : Type} [Field F] {r d Δ Λ : Nat}
    (hinv : HasInvertibleUpTo F d) (h2 : (2 : F) ≠ 0)
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hΛ : 4 ≤ Λ)
    (hK : 4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r) (hd_ge : Λ * lstBeta Λ (2 * Δ) ≤ d)
    (e : WordVar (fibSturmianWord r d) ≃ Fin (Fintype.card (WordVar (fibSturmianWord r d))))
    (C : ConstDepthAlgCircuit F (Fintype.card (WordVar (fibSturmianWord r d))))
    (hWF : C.WellFormed) (hpd : C.prodDepth ≤ Δ)
    (hM : IsMultilinearPoly
      (MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v))) C.eval))
    (hinv_bool : ∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
      MvPolynomial.eval (wordBoolVec (F := F) a) (1 + fibWordPoly F r d (by omega)) *
        MvPolynomial.eval (wordBoolVec (F := F) a)
          (MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v))) C.eval) = 1) :
    2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize ∧
      (lstConvOverhead d ≤ 2 ^ Nat.fib r →
        2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize ∧
        (4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C.wireSize ^ 6) := by
  obtain ⟨C_sm, hWF_sm, hpd_sm, hws_sm, heval_sm, hsize_sm⟩ :=
    lst_depthDelta_to_setMultilinear hinv (fun v => some (e.symm v)) C hWF
  have hsm_eq := invBoolPoly_one_add_fibWordPoly_smPart h2 (by omega : 1 ≤ r) hd hM hinv_bool
  have hc_ne : (-(2 : F)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2)
  have hlb := lst_imbalanced_setMultilinear_lower_bound hr hd (by omega : 1 ≤ 2 * Δ) hΛ
    hK hd_ge C_sm hWF_sm (hpd_sm.trans (Nat.mul_le_mul_left 2 hpd)) hws_sm hc_ne
    (heval_sm.trans hsm_eq)
  have h1 : 2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize :=
    hlb.1.trans hsize_sm
  refine ⟨h1, fun hov => ?_⟩
  have h2_bd : 2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize := by
    have hsplit : 2 ^ (Nat.fib r * (Λ - 3)) = 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4)) := by
      rw [← pow_add]; congr 1
      have : Λ - 3 = 1 + (Λ - 4) := by omega
      rw [this, mul_add, mul_one]
    have hmul : 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4)) ≤ 2 ^ Nat.fib r * C.wireSize := by
      calc 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4))
          = 2 ^ (Nat.fib r * (Λ - 3)) := hsplit.symm
        _ ≤ lstConvOverhead d * C.wireSize := h1
        _ ≤ 2 ^ Nat.fib r * C.wireSize := Nat.mul_le_mul_right _ hov
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  refine ⟨h2_bd, ?_⟩
  have hfib3 : Nat.fib (r + 2) ≤ 3 * Nat.fib r := fib_add_two_le_three_mul (by omega)
  have h4_le : 4 ^ Nat.fib (r + 2) ≤ 2 ^ (6 * Nat.fib r) := by
    calc 4 ^ Nat.fib (r + 2)
        = (2 ^ 2) ^ Nat.fib (r + 2) := by norm_num
      _ = 2 ^ (2 * Nat.fib (r + 2)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (6 * Nat.fib r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (4 ^ Nat.fib (r + 2)) ^ (Λ - 4)
      ≤ (2 ^ (6 * Nat.fib r)) ^ (Λ - 4) := Nat.pow_le_pow_left h4_le _
    _ = (2 ^ (Nat.fib r * (Λ - 4))) ^ 6 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ C.wireSize ^ 6 := Nat.pow_le_pow_left h2_bd 6

end PNP.LSTConstantDepthConversionCore
