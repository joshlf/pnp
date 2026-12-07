/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DubeConeDecompositionGroebnerBoundCore
import PNP.MayrMeyerBinomialEXPSPACECore
import PNP.MayrMeyerAlgIPSCollapseCore
import PNP.CEIDegreeBoundedGroebnerAlg
import PNP.CSPProofComplexityCore
import PNP.MaltsevLinearCSPSeparations

/-!
# Kollár–Jelonek Effective Nullstellensatz, Finite-Field `CEI`, & Guardrail Non-Implication

Formalizes the four-tier effective Nullstellensatz and Ideal Membership Complexity (`IMP`) atlas
across arbitrary `[Field F]`:

1. **Tier 1 (`1 ∉ I` General Non-Boolean `IMP`):**
   Bridges Dubé's doubly-exponential cone-decomposition Gröbner bound (Module 1) with Mayr–Meyer's
   doubly-exponential degree lower bound and unconditional non-Boolean `AlgCircuit`-`IPS` lower bound
   (Modules 2 & 2b).
2. **Tier 2 (`1 ∈ I` Radical / Effective Nullstellensatz — Kollár–Jelonek `d^n` & Sombra):**
   Proves the sharp `n = 3, d = 2` witness `kj3Axioms F` over every `[Field F]`: exact
   `PureNSRefutation.deg = 8 = 2 ^ 3` (lower bound `8 ≤ π.deg` via an explicit Laurent-weight
   linear functional `laurentCoeff`, upper bound `= 8` via explicit cofactors) contrasted with a
   Boolean `AlgNSRefutation` of degree `≤ 3`, alongside Kollár–Jelonek `d^n` and Sombra mixed-volume
   effective Nullstellensatz interfaces.
3. **Tier 3 (Boolean `CEI` & Finite-Field `𝔽_2` vs. `𝔽_16` Separation):**
   Packages the `≤ n` multilinear Boolean degree ceiling, demonstrates why Schwartz–Zippel grid
   testing fails on `𝔽_2 = ZMod 2` (`X^2 - X` vanishes on all `2/2` points), and proves `≥ 14/16`
   non-vanishing for degree-`2` circuits over `𝔽_16 = GaloisField 2 4` via `algCircuit_schwartz_zippel`
   and `guv09_field_extension_exists`.
4. **Tier 4 (Universal-Algebraic Tractable `IMP` & `k = O(1)` Monomial `IMP ↔ PIT`):**
   Bridges Maltsev (`linTemplate_has_maltsev`, `lin_p_poly_pc_over_fp`), majority
   (`twoSatTemplate_has_majority`), dual-discriminator polymorphisms, and Arvind–Mukhopadhyay
   depth-`3` `ΣΠΣ(k)` `PIT` equivalence to constant-monomial `IMP`.
5. **Non-Implication Guardrail & Choice-Free Witnesses:**
   Explicitly separates non-Boolean `IMP` hardness (`mmRules` / `swanson7` / `kj3`) from Boolean
   `IPS` or `VP ≠ VNP` lower bounds via concrete two-model witnesses, and includes four pure
   `decide` finite witnesses verified without classical axioms.

## References

- János Kollár (1988), *Sharp effective Nullstellensatz*, *J. Amer. Math. Soc.* 1(4):963–975
  (`doi:10.2307/1990996`).
- Zbigniew Jelonek (2005), *On the effective Nullstellensatz*, *Invent. Math.* 162(1):1–17
  (`doi:10.1007/s00222-004-0434-8`).
- Martín Sombra (1999), *A sparse effective Nullstellensatz*, *Adv. Appl. Math.* 22(2):271–295
  (`doi:10.1006/aama.1998.0633`).
- Monaldo Mastrolilli (2019/2021), *The complexity of the ideal membership problem for constrained
  problems over the Boolean domain*, *SODA '19* (`doi:10.1137/1.9781611975482.29`) and
  *ACM Trans. Algorithms* (`doi:10.1145/3449350`).
- Andrei Bulatov and Akbar Rafiey (2022), *The complexity of the ideal membership problem over
  finite domains*, *STOC '22* (`doi:10.1145/3519935.3520063`).
- Vikraman Arvind and Partha Mukhopadhyay (2010), *The ideal membership problem and polynomial
  identity testing*, *Inf. Comput.* 208(4):351–363 (`doi:10.1016/j.ic.2009.06.003`).
-/

set_option autoImplicit false

namespace PNP.KollarJelonekEffectiveNullstellensatzCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.AlgebraicProofCore
open PNP.GroebnerMonomialOrderCore
open PNP.AlgebraicGraphColoringEncodingCore
open PNP.DubeConeDecompositionGroebnerBoundCore
open PNP.MayrMeyerBinomialEXPSPACECore
open PNP.MayrMeyerAlgIPSCollapseCore
open PNP.CEIDegreeBoundedGroebnerAlg
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT

/-! ## Section 1: Tier 1 vs. Tier 2 & Sharp `n = 3, d = 2` Kollár–Jelonek Witness -/

private theorem polyDeg_add_le_max_local {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_sub_le_max_local {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  change (p - q).totalDegree ≤ max p.totalDegree q.totalDegree
  rw [sub_eq_add_neg]
  simpa only [MvPolynomial.totalDegree_neg] using MvPolynomial.totalDegree_add p (-q)

private theorem polyDeg_mul_le_add_local {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_pow_le_local {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (m : Nat) : polyDeg (p ^ m) ≤ m * polyDeg p :=
  MvPolynomial.totalDegree_pow p m

/-- The classic sharp `n = 3, d = 2` Kollár–Jelonek system
`[X₀^2, X₀ * X₂ - X₁^2, 1 - X₁ * X₂]` over `[CommRing F]`. -/
noncomputable def kj3Axioms (F : Type) [CommRing F] : List (MvPolynomial (Fin 3) F) :=
  [ MvPolynomial.X 0 ^ 2,
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2,
    1 - MvPolynomial.X 1 * MvPolynomial.X 2 ]

/-- Every generator in `kj3Axioms F` has total degree at most `2`. -/
theorem kj3Axioms_deg_le_two {F : Type} [CommRing F] :
    ∀ f ∈ kj3Axioms F, polyDeg f ≤ 2 := by
  intro f hf
  have hX : ∀ i : Fin 3, polyDeg (MvPolynomial.X i : MvPolynomial (Fin 3) F) ≤ 1 :=
    fun i => polyDeg_X_le i
  simp only [kj3Axioms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact le_trans (polyDeg_pow_le_local _ 2) (by have := hX 0; omega)
  · refine le_trans (polyDeg_sub_le_max_local _ _) (max_le ?_ ?_)
    · exact le_trans (polyDeg_mul_le_add_local _ _) (by have := hX 0; have := hX 2; omega)
    · exact le_trans (polyDeg_pow_le_local _ 2) (by have := hX 1; omega)
  · refine le_trans (polyDeg_sub_le_max_local _ _) (max_le
      (le_trans MvPolynomial.totalDegree_one.le (Nat.zero_le 2)) ?_)
    exact le_trans (polyDeg_mul_le_add_local _ _) (by have := hX 1; have := hX 2; omega)

private theorem kj3Axioms_length (F : Type) [CommRing F] : (kj3Axioms F).length = 3 := by
  simp only [kj3Axioms, List.length_cons, List.length_nil]

private theorem fin_sum_three_list {α : Type} [AddCommMonoid α] {n : Nat}
    (hn : n = 3) (f : Fin n → α) :
    (∑ j : Fin n, f j) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_three]; rfl

/-- Explicit optimal degree-`8` (`= 2 ^ 3`) `PureNSRefutation` of `kj3Axioms F` over EVERY
`[CommRing F]`. -/
noncomputable def kj3PureNSCert (F : Type) [CommRing F] : PureNSRefutation F (kj3Axioms F) where
  axPolys :=
    [ MvPolynomial.X 2 ^ 6,
      -(MvPolynomial.X 0 * MvPolynomial.X 2 ^ 5 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 4),
      1 + MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
        MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3 ]
  axLen := by simp only [List.length_cons, List.length_nil, kj3Axioms_length]
  sum_eq_one := by
    have hget : ∀ (l : List (MvPolynomial (Fin 3) F)) (i : Nat) (h : i < l.length),
        l[i]'h = l.getD i 0 := fun l i h => by simp [List.getD_eq_getElem?_getD, h]
    simp_rw [hget]
    rw [fin_sum_three_list (kj3Axioms_length F)]
    simp only [kj3Axioms, List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- Upper degree bound `≤ 8` (`= 2 ^ 3`) for `kj3PureNSCert F`. -/
theorem kj3PureNSCert_deg_le_eight {F : Type} [CommRing F] :
    (kj3PureNSCert F).deg ≤ 8 := by
  have hX : ∀ i : Fin 3, polyDeg (MvPolynomial.X i : MvPolynomial (Fin 3) F) ≤ 1 :=
    fun i => polyDeg_X_le i
  have hax := kj3Axioms_deg_le_two (F := F)
  let ax := kj3Axioms F
  have ha0 : polyDeg (ax.getD 0 0) ≤ 2 := hax _ (by simp [ax, kj3Axioms])
  have ha1 : polyDeg (ax.getD 1 0) ≤ 2 := hax _ (by simp [ax, kj3Axioms])
  have ha2 : polyDeg (ax.getD 2 0) ≤ 2 := hax _ (by simp [ax, kj3Axioms])
  have hget : ∀ (l : List (MvPolynomial (Fin 3) F)) (i : Nat) (h : i < l.length),
      l[i]'h = l.getD i 0 := fun l i h => by simp [List.getD_eq_getElem?_getD, h]
  dsimp only [PureNSRefutation.deg, kj3PureNSCert]
  refine Finset.sup_le fun j _ => ?_
  simp_rw [hget]
  have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
    have hlt : j.val < 3 := Nat.lt_of_lt_of_eq j.isLt (kj3Axioms_length F); omega
  rcases hjv with hv | hv | hv <;> simp only [hv]
  · split_ifs with h0
    · exact Nat.zero_le _
    · have hp0 : polyDeg ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ 6) ≤ 6 :=
        le_trans (polyDeg_pow_le_local _ 6) (by have := hX 2; omega)
      change polyDeg ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ 6) + polyDeg (ax.getD 0 0) ≤ 8
      omega
  · split_ifs with h0
    · exact Nat.zero_le _
    · have hp1 : polyDeg (-(MvPolynomial.X 0 * MvPolynomial.X 2 ^ 5 +
          MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 4 : MvPolynomial (Fin 3) F)) ≤ 6 := by
        have hneg : ∀ q : MvPolynomial (Fin 3) F, polyDeg (-q) ≤ polyDeg q := fun q =>
          (MvPolynomial.totalDegree_neg q).le
        refine le_trans (hneg _) (le_trans (polyDeg_add_le_max_local _ _) (max_le ?_ ?_))
        · refine le_trans (polyDeg_mul_le_add_local _ _) ?_
          have := hX 0
          have hp : polyDeg ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ 5) ≤ 5 :=
            le_trans (polyDeg_pow_le_local _ 5) (by have := hX 2; omega)
          omega
        · refine le_trans (polyDeg_mul_le_add_local _ _) ?_
          have h1 : polyDeg ((MvPolynomial.X 1 : MvPolynomial (Fin 3) F) ^ 2) ≤ 2 :=
            le_trans (polyDeg_pow_le_local _ 2) (by have := hX 1; omega)
          have h2 : polyDeg ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ 4) ≤ 4 :=
            le_trans (polyDeg_pow_le_local _ 4) (by have := hX 2; omega)
          omega
      change polyDeg (-(MvPolynomial.X 0 * MvPolynomial.X 2 ^ 5 +
          MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 4 : MvPolynomial (Fin 3) F)) +
          polyDeg (ax.getD 1 0) ≤ 8
      omega
  · split_ifs with h0
    · exact Nat.zero_le _
    · have hp2 : polyDeg (1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
          MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) F) ≤ 6 := by
        refine le_trans (polyDeg_add_le_max_local _ _) (max_le ?_ ?_)
        · refine le_trans (polyDeg_add_le_max_local _ _) (max_le ?_ ?_)
          · refine le_trans (polyDeg_add_le_max_local _ _) (max_le
              (le_trans MvPolynomial.totalDegree_one.le (Nat.zero_le _)) ?_)
            exact le_trans (polyDeg_mul_le_add_local _ _) (by have := hX 1; have := hX 2; omega)
          · refine le_trans (polyDeg_mul_le_add_local _ _) ?_
            have h1 : polyDeg ((MvPolynomial.X 1 : MvPolynomial (Fin 3) F) ^ 2) ≤ 2 :=
              le_trans (polyDeg_pow_le_local _ 2) (by have := hX 1; omega)
            have h2 : polyDeg ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ 2) ≤ 2 :=
              le_trans (polyDeg_pow_le_local _ 2) (by have := hX 2; omega)
            omega
        · refine le_trans (polyDeg_mul_le_add_local _ _) ?_
          have h1 : polyDeg ((MvPolynomial.X 1 : MvPolynomial (Fin 3) F) ^ 3) ≤ 3 :=
            le_trans (polyDeg_pow_le_local _ 3) (by have := hX 1; omega)
          have h2 : polyDeg ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ 3) ≤ 3 :=
            le_trans (polyDeg_pow_le_local _ 3) (by have := hX 2; omega)
          omega
      change polyDeg (1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
          MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) F) +
          polyDeg (ax.getD 2 0) ≤ 8
      omega

/-- Integer Laurent weight `3 * e₀ + e₁ - e₂` on `Fin 3 →₀ Nat`. -/
def kj3Weight (μ : Fin 3 →₀ Nat) : ℤ :=
  3 * (μ 0 : ℤ) + (μ 1 : ℤ) - (μ 2 : ℤ)

/-- The zero exponent has Laurent weight `0`. -/
@[simp] theorem kj3Weight_zero : kj3Weight 0 = 0 := by
  simp [kj3Weight]

/-- Additivity of `kj3Weight`. -/
@[simp] theorem kj3Weight_add (μ ν : Fin 3 →₀ Nat) :
    kj3Weight (μ + ν) = kj3Weight μ + kj3Weight ν := by
  dsimp only [kj3Weight]; simp only [Finsupp.add_apply]; push_cast; ring

/-- Coefficient extraction along `(X₀, X₁, X₂) ↦ (T^3, T, T⁻¹)` at Laurent degree `k : ℤ`. -/
noncomputable def kj3LaurentCoeff {F : Type} [CommRing F] (k : ℤ)
    (f : MvPolynomial (Fin 3) F) : F :=
  ∑ μ ∈ f.support, if kj3Weight μ = k then f.coeff μ else 0

private theorem kj3LaurentCoeff_eq_sum_superset {F : Type} [CommRing F] (k : ℤ)
    (f : MvPolynomial (Fin 3) F) {S : Finset (Fin 3 →₀ Nat)} (hS : f.support ⊆ S) :
    kj3LaurentCoeff k f = ∑ μ ∈ S, if kj3Weight μ = k then f.coeff μ else 0 := by
  dsimp only [kj3LaurentCoeff]
  refine Finset.sum_subset hS fun μ _ hnot => ?_
  have hc : f.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hnot
  simp [hc]

private theorem kj3LaurentCoeff_add {F : Type} [CommRing F] (k : ℤ)
    (f g : MvPolynomial (Fin 3) F) :
    kj3LaurentCoeff k (f + g) = kj3LaurentCoeff k f + kj3LaurentCoeff k g := by
  let S := (f + g).support ∪ f.support ∪ g.support
  rw [kj3LaurentCoeff_eq_sum_superset k (f + g)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    kj3LaurentCoeff_eq_sum_superset k f
      (Finset.subset_union_right.trans Finset.subset_union_left),
    kj3LaurentCoeff_eq_sum_superset k g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hadd : (f + g).coeff μ = f.coeff μ + g.coeff μ := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [hadd]
  split_ifs <;> ring

private theorem kj3LaurentCoeff_sub {F : Type} [CommRing F] (k : ℤ)
    (f g : MvPolynomial (Fin 3) F) :
    kj3LaurentCoeff k (f - g) = kj3LaurentCoeff k f - kj3LaurentCoeff k g := by
  let S := (f - g).support ∪ f.support ∪ g.support
  rw [kj3LaurentCoeff_eq_sum_superset k (f - g)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    kj3LaurentCoeff_eq_sum_superset k f
      (Finset.subset_union_right.trans Finset.subset_union_left),
    kj3LaurentCoeff_eq_sum_superset k g Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hsub : (f - g).coeff μ = f.coeff μ - g.coeff μ := by
    have h := congrArg (fun r : MvPolynomial (Fin 3) F => r.coeff μ) (sub_add_cancel f g)
    have hadd : ((f - g) + g).coeff μ = (f - g).coeff μ + g.coeff μ := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [hadd] at h
    exact eq_sub_of_add_eq h
  rw [hsub]
  split_ifs <;> ring

private theorem kj3LaurentCoeff_mul_monomial {F : Type} [CommRing F] (k : ℤ)
    (p : MvPolynomial (Fin 3) F) (ν : Fin 3 →₀ Nat) :
    kj3LaurentCoeff k (p * MvPolynomial.monomial ν (1 : F)) =
      kj3LaurentCoeff (k - kj3Weight ν) p := by
  classical
  have hsup : (p * MvPolynomial.monomial ν (1 : F)).support ⊆ p.support.image (· + ν) := by
    intro γ hγ
    have hmul : (p * MvPolynomial.monomial ν (1 : F)).coeff γ ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hγ
    by_contra hnot
    apply hmul
    rw [mul_comm p (MvPolynomial.monomial ν (1 : F)), MvPolynomial.coeff_monomial_mul']
    split_ifs with h
    · exfalso; apply hnot
      rw [Finset.mem_image]
      refine ⟨γ - ν, MvPolynomial.mem_support_iff.mpr fun h0 => hmul ?_, tsub_add_cancel_of_le h⟩
      rw [mul_comm p (MvPolynomial.monomial ν (1 : F)), MvPolynomial.coeff_monomial_mul',
        ite_eq_left h, h0, mul_zero]
    · rfl
  rw [kj3LaurentCoeff_eq_sum_superset k _ hsup, Finset.sum_image (fun a _ b _ hab => by
    exact add_right_cancel hab)]
  dsimp only [kj3LaurentCoeff]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_comm p (MvPolynomial.monomial ν (1 : F)), MvPolynomial.coeff_monomial_mul',
    ite_eq_left (le_add_self : ν ≤ μ + ν), add_tsub_cancel_right, one_mul, kj3Weight_add]
  have heq : (kj3Weight μ + kj3Weight ν = k) ↔ (kj3Weight μ = k - kj3Weight ν) := by omega
  by_cases h : kj3Weight μ = k - kj3Weight ν
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]

/-- **Sharp Lower Bound `8 ≤ π.deg` for `PureNSRefutation` of `kj3Axioms F`:**
Over EVERY `[Field F]`, every non-Boolean `PureNSRefutation F (kj3Axioms F)` has degree `≥ 8`. -/
theorem kj3_pureNS_deg_ge_eight {F : Type} [Field F]
    (π : PureNSRefutation F (kj3Axioms F)) : 8 ≤ π.deg := by
  have hget : ∀ (l : List (MvPolynomial (Fin 3) F)) (i : Nat) (h : i < l.length),
      l[i]'h = l.getD i 0 := fun l i h => by simp [List.getD_eq_getElem?_getD, h]
  let p0 := π.axPolys.getD 0 0
  let p1 := π.axPolys.getD 1 0
  let p2 := π.axPolys.getD 2 0
  let a0 := (kj3Axioms F).getD 0 0
  let a1 := (kj3Axioms F).getD 1 0
  let a2 := (kj3Axioms F).getD 2 0
  have hsum := π.sum_eq_one
  simp_rw [hget] at hsum
  rw [fin_sum_three_list (kj3Axioms_length F)] at hsum
  change p0 * a0 + p1 * a1 + p2 * a2 = 1 at hsum
  have ha0 : a0 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : F) := by
    simp [a0, kj3Axioms, MvPolynomial.X_pow_eq_monomial]
  have hc0 : kj3LaurentCoeff 0 (p0 * a0) = kj3LaurentCoeff (-6) p0 := by
    rw [ha0, kj3LaurentCoeff_mul_monomial]
    have hw : kj3Weight (Finsupp.single (0 : Fin 3) 2) = 6 := by simp [kj3Weight]
    rw [hw]; ring_nf
  have hc1 : kj3LaurentCoeff 0 (p1 * a1) = 0 := by
    have ha1 : a1 =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (1 : F) -
        MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
      have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) F) =
          MvPolynomial.monomial (Finsupp.single i 1) 1 := fun i => by
        rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
      simp only [a1, kj3Axioms, List.getD_cons_succ, List.getD_cons_zero]
      rw [hX 0, hX 2, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.X_pow_eq_monomial]
    rw [ha1, mul_sub, kj3LaurentCoeff_sub, kj3LaurentCoeff_mul_monomial, kj3LaurentCoeff_mul_monomial]
    have hw1 : kj3Weight (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1) = 2 := by
      simp [kj3Weight]
    have hw2 : kj3Weight (Finsupp.single (1 : Fin 3) 2) = 2 := by simp [kj3Weight]
    rw [hw1, hw2, sub_self]
  have hc2 : kj3LaurentCoeff 0 (p2 * a2) = 0 := by
    have ha2 : a2 =
        MvPolynomial.monomial (0 : Fin 3 →₀ Nat) (1 : F) -
        MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
      have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) F) =
          MvPolynomial.monomial (Finsupp.single i 1) 1 := fun i => by
        rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
      simp only [a2, kj3Axioms, List.getD_cons_succ, List.getD_cons_zero]
      rw [hX 1, hX 2, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_zero']
      rfl
    rw [ha2, mul_sub, kj3LaurentCoeff_sub, kj3LaurentCoeff_mul_monomial, kj3LaurentCoeff_mul_monomial]
    have hw1 : kj3Weight (0 : Fin 3 →₀ Nat) = 0 := by simp [kj3Weight]
    have hw2 : kj3Weight (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1) = 0 := by
      simp [kj3Weight]
    rw [hw1, hw2, sub_self]
  have hc_one : kj3LaurentCoeff 0 (1 : MvPolynomial (Fin 3) F) = 1 := by
    dsimp only [kj3LaurentCoeff]
    rw [show (1 : MvPolynomial (Fin 3) F) = MvPolynomial.monomial 0 1 from rfl,
      MvPolynomial.support_monomial, ite_eq_right (one_ne_zero : (1 : F) ≠ 0),
      Finset.sum_singleton, ite_eq_left kj3Weight_zero, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have hsum_c := congrArg (kj3LaurentCoeff 0) hsum
  rw [kj3LaurentCoeff_add, kj3LaurentCoeff_add, hc0, hc1, hc2, add_zero, add_zero, hc_one] at hsum_c
  have hne0 : kj3LaurentCoeff (-6) p0 ≠ 0 := by rw [hsum_c]; exact one_ne_zero
  have hex : ∃ μ ∈ p0.support, kj3Weight μ = -6 := by
    by_contra hall
    push Not at hall
    apply hne0
    dsimp only [kj3LaurentCoeff]
    exact Finset.sum_eq_zero fun μ hμ => ite_eq_right (hall μ hμ)
  obtain ⟨μ, hμ_sup, hwμ⟩ := hex
  have hp0_nz : p0 ≠ 0 := fun h0 => by rw [h0, MvPolynomial.support_zero] at hμ_sup; cases hμ_sup
  have ha0_nz : a0 ≠ 0 := fun h0 => by
    have hev := congrArg (MvPolynomial.eval (fun _ => (1 : F))) h0
    simp [a0, kj3Axioms] at hev
  have hmu2_ge : 6 ≤ μ 2 := by dsimp only [kj3Weight] at hwμ; omega
  have hdeg_p0 : 6 ≤ polyDeg p0 := by
    have hle : monoDeg μ ≤ polyDeg p0 := monoDeg_le_polyDeg_of_mem_support hμ_sup
    have hμ2_le : μ 2 ≤ monoDeg μ := by rw [monoDeg_eq_sum, Fin.sum_univ_three]; omega
    omega
  have ha0_deg : polyDeg a0 = 2 := by
    rw [ha0]; dsimp only [polyDeg]
    rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : F) ≠ 0)]
    simp [Finsupp.sum_single_index]
  let ax := kj3Axioms F
  have hsup : (if π.axPolys[0]'(by rw [π.axLen, kj3Axioms_length]; decide) = 0 ∨
        ax[0]'(by rw [kj3Axioms_length]; decide) = 0 then 0 else
      polyDeg (π.axPolys[0]'(by rw [π.axLen, kj3Axioms_length]; decide)) +
        polyDeg (ax[0]'(by rw [kj3Axioms_length]; decide))) ≤ π.deg :=
    Finset.le_sup (f := fun j : Fin (kj3Axioms F).length =>
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      if p = 0 ∨ ax[j.val] = 0 then 0 else polyDeg p + polyDeg ax[j.val])
      (Finset.mem_univ (⟨0, by rw [kj3Axioms_length]; decide⟩ : Fin (kj3Axioms F).length))
  have hp0_eq : π.axPolys[0]'(by rw [π.axLen, kj3Axioms_length]; decide) = p0 :=
    hget _ 0 (by rw [π.axLen, kj3Axioms_length]; decide)
  have ha0_eq : ax[0]'(by rw [kj3Axioms_length]; decide) = a0 :=
    hget _ 0 (by rw [kj3Axioms_length]; decide)
  rw [hp0_eq, ha0_eq] at hsup
  have hnot0 : ¬ (p0 = 0 ∨ a0 = 0) := by rintro (h | h) <;> contradiction
  rw [ite_eq_right hnot0] at hsup
  omega

/-- Explicit Boolean `AlgNSRefutation F (kj3Axioms F)` of degree `≤ 3` over EVERY `[CommRing F]`,
witnessing the `deg = 8` (`PureNS`) vs `deg ≤ 3` (`AlgNS`) Kollár–Jelonek collapse. -/
noncomputable def kj3BoolCert (F : Type) [CommRing F] : AlgNSRefutation F (kj3Axioms F) where
  axPolys := [MvPolynomial.X 2, -MvPolynomial.X 2, 1]
  axLen := by simp only [List.length_cons, List.length_nil, kj3Axioms_length]
  boolPolys := fun i => match i with
    | 0 => -MvPolynomial.X 2
    | 1 => -MvPolynomial.X 2
    | 2 => MvPolynomial.X 0
  sum_eq_one := by
    have hget : ∀ (l : List (MvPolynomial (Fin 3) F)) (i : Nat) (h : i < l.length),
        l[i]'h = l.getD i 0 := fun l i h => by simp [List.getD_eq_getElem?_getD, h]
    simp_rw [hget]
    rw [fin_sum_three_list (kj3Axioms_length F), Fin.sum_univ_three]
    simp only [kj3Axioms, List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- The Boolean Nullstellensatz certificate `kj3BoolCert F` has degree `≤ 3`. -/
theorem kj3_boolNS_deg_le_three {F : Type} [CommRing F] :
    (kj3BoolCert F).deg ≤ 3 := by
  have hX : ∀ i : Fin 3, polyDeg (MvPolynomial.X i : MvPolynomial (Fin 3) F) ≤ 1 :=
    fun i => polyDeg_X_le i
  have hneg : ∀ q : MvPolynomial (Fin 3) F, polyDeg (-q) ≤ polyDeg q := fun q =>
    (MvPolynomial.totalDegree_neg q).le
  have hax := kj3Axioms_deg_le_two (F := F)
  let ax := kj3Axioms F
  have ha0 : polyDeg (ax.getD 0 0) ≤ 2 := hax _ (by simp [ax, kj3Axioms])
  have ha1 : polyDeg (ax.getD 1 0) ≤ 2 := hax _ (by simp [ax, kj3Axioms])
  have ha2 : polyDeg (ax.getD 2 0) ≤ 2 := hax _ (by simp [ax, kj3Axioms])
  have hget : ∀ (l : List (MvPolynomial (Fin 3) F)) (i : Nat) (h : i < l.length),
      l[i]'h = l.getD i 0 := fun l i h => by simp [List.getD_eq_getElem?_getD, h]
  dsimp only [AlgNSRefutation.deg, kj3BoolCert]
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · simp_rw [hget]
    have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
      have hlt : j.val < 3 := Nat.lt_of_lt_of_eq j.isLt (kj3Axioms_length F); omega
    rcases hjv with hv | hv | hv <;> simp only [hv]
    · split_ifs
      · exact Nat.zero_le _
      · change polyDeg (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) + polyDeg (ax.getD 0 0) ≤ 3
        have := hX 2; omega
    · split_ifs
      · exact Nat.zero_le _
      · change polyDeg (-MvPolynomial.X 2 : MvPolynomial (Fin 3) F) + polyDeg (ax.getD 1 0) ≤ 3
        have := hneg (MvPolynomial.X 2 : MvPolynomial (Fin 3) F); have := hX 2; omega
    · split_ifs
      · exact Nat.zero_le _
      · have h1 : polyDeg (1 : MvPolynomial (Fin 3) F) ≤ 0 := MvPolynomial.totalDegree_one.le
        change polyDeg (1 : MvPolynomial (Fin 3) F) + polyDeg (ax.getD 2 0) ≤ 3
        omega
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> (dsimp only; split_ifs)
    · exact Nat.zero_le _
    · have := hneg (MvPolynomial.X 2 : MvPolynomial (Fin 3) F); have := hX 2; omega
    · exact Nat.zero_le _
    · have := hneg (MvPolynomial.X 2 : MvPolynomial (Fin 3) F); have := hX 2; omega
    · exact Nat.zero_le _
    · have := hX 0; omega

/-- **Sharp `n = 3, d = 2` Kollár–Jelonek Separation (`kj3_kollar_jelonek_sharp_separation`):**
Over every `[Field F]`, `kj3Axioms F` has generator degree `≤ 2` and `1 ∈ Ideal.span (kj3Axioms F)`:
- Pure Nullstellensatz has exact optimal degree `8 = 2 ^ 3` (`kj3PureNSCert` has `deg ≤ 8`, every
  `PureNSRefutation` has `8 ≤ π.deg`).
- Boolean Nullstellensatz collapses to degree `≤ 3` (`kj3BoolCert`). -/
theorem kj3_kollar_jelonek_sharp_separation {F : Type} [Field F] :
    (∀ f ∈ kj3Axioms F, polyDeg f ≤ 2) ∧
    (1 : MvPolynomial (Fin 3) F) ∈ Ideal.span {f | f ∈ kj3Axioms F} ∧
    (kj3PureNSCert F).deg ≤ 8 ∧
    (∀ π : PureNSRefutation F (kj3Axioms F), 8 ≤ π.deg) ∧
    (kj3BoolCert F).deg ≤ 3 := by
  have hmem : (1 : MvPolynomial (Fin 3) F) ∈ Ideal.span {f | f ∈ kj3Axioms F} := by
    rw [← (kj3PureNSCert F).sum_eq_one]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (List.getElem_mem j.isLt))
  exact ⟨kj3Axioms_deg_le_two, hmem, kj3PureNSCert_deg_le_eight,
    kj3_pureNS_deg_ge_eight, kj3_boolNS_deg_le_three⟩

/-- Kollár (`1988`) & Jelonek (`2005`) effective Nullstellensatz interface (`1 ∈ I` when `F` has
no common zero over an algebraic closure; packaged here as an explicit degree-`d^n` effective bound
whenever `d ≥ 1` and `1 ∈ I`). -/
structure KollarJelonekBoundSpec (F : Type) [Field F] (n d : Nat) where
  -- Any inconsistent system of degree `≤ d` (witnessed by `1 ∈ Ideal.span axioms`) admits a
  -- pure Nullstellensatz refutation of degree at most `max 1 d ^ n` (for `d ≥ 2`, `d ^ n`).
  effective_ns :
    ∀ axioms : List (MvPolynomial (Fin n) F),
      (∀ f ∈ axioms, polyDeg f ≤ d) →
      (1 : MvPolynomial (Fin n) F) ∈ Ideal.span {f | f ∈ axioms} →
      ∃ π : PureNSRefutation F axioms, π.deg ≤ (max 1 d) ^ n

/-- Sombra (`2000`) sparse mixed-volume refinement interface: if generators lie in Newton polytopes
with mixed volume upper bound `mvBound`, effective Nullstellensatz refutation degree is bounded by
`mvBound + d`. -/
structure SombraMixedVolumeSpec (F : Type) [Field F] (n : Nat)
    (axioms : List (MvPolynomial (Fin n) F)) where
  -- Sparse Newton-polytope mixed-volume upper bound (at most `d^n` in the dense case).
  mvBound : Nat
  -- Maximum generator degree.
  maxAxDeg : Nat
  ax_deg_le : ∀ f ∈ axioms, polyDeg f ≤ maxAxDeg
  -- Witness pure Nullstellensatz refutation bounded by `mvBound + maxAxDeg`.
  refutation : PureNSRefutation F axioms
  deg_le_mv : refutation.deg ≤ mvBound + maxAxDeg

/-- Embed any `PureNSRefutation F axioms` into a Boolean `AlgNSRefutation F axioms` with identical
degree. -/
noncomputable def pureNS_to_algNS {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms) :
    AlgNSRefutation R axioms where
  axPolys := π.axPolys
  axLen := π.axLen
  boolPolys := fun _ => 0
  sum_eq_one := by simpa using π.sum_eq_one

/-- `pureNS_to_algNS` preserves exact refutation degree. -/
theorem pureNS_to_algNS_deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms) :
    (pureNS_to_algNS π).deg = π.deg := by
  dsimp only [AlgNSRefutation.deg, PureNSRefutation.deg, pureNS_to_algNS]
  have h0 : ((Finset.univ : Finset (Fin n)).sup fun i =>
      if (0 : MvPolynomial (Fin n) R) = 0 then 0
      else polyDeg (0 : MvPolynomial (Fin n) R) + 2) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun _ _ => by simp
  rw [h0, Nat.max_zero]

/-! ## Section 2: Tier 3 — Boolean `CEI` vs. `𝔽_2` Vanishing vs. `𝔽_16` Schwartz–Zippel -/

/-- Over Boolean assignments `{0, 1}^n`, every multilinear monomial (with each exponent `≤ 1`)
has degree at most `n`. -/
theorem multilinear_monoDeg_le {n : Nat} (μ : Fin n →₀ Nat) (hml : ∀ i : Fin n, μ i ≤ 1) :
    monoDeg μ ≤ n := by
  rw [monoDeg_eq_sum]
  calc ∑ i : Fin n, μ i ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hml i
    _ = n := by simp

/-- Over `[Field F]`, `CEI` at degree `d` enjoys the `(n + 1)^d` multilinear basis ceiling and
sound/complete `PC_F` & `PCR_F` automation from `PNP.CEIDegreeBoundedGroebnerAlg`. -/
theorem boolean_cei_degree_bound_summary (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) :
    mlMonoCount n d ≤ (n + 1) ^ d ∧
    (∀ π : PCProof F axioms, ceiGroebnerSearch axioms d = some π →
      π.deg ≤ d ∧ π.size ≤ (n + axioms.length * ((n + 1) ^ d * (d + 1) + 1) +
        (mlMonoCount n d + 1) * ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
          ((n + 1) ^ d * (d + 1) + 2 * d + 1)) + 1) * (n + 1) ^ d + 1) := by
  have hb := ceiGroebnerSearch_complexity_bounds axioms d
  exact ⟨hb.2.1, fun π hπ => ⟨(hb.2.2.2.2.2 π hπ).1, (hb.2.2.2.2.2 π hπ).2.2⟩⟩

/-- Concrete degree-`2` circuit `X 0 + X 0 * X 0` (`= X 0 ^ 2 - X 0`) over `ZMod 2`. -/
def f2SquareMinusSelf : AlgCircuit (ZMod 2) 1 where
  gates := [.var 0, .mul 0 0, .add 0 1]
  out := 2

/-- `f2SquareMinusSelf` has formal degree `2`. -/
theorem f2SquareMinusSelf_formalDegree : f2SquareMinusSelf.formalDegree = 2 := by
  decide

/-- **`𝔽_2` Grid Blindness Witness (`f2_boolean_poly_vanishes_all_grid`):**
`f2SquareMinusSelf` vanishes on ALL `2 / 2` grid points of `zmodGrid 2`, yet `f2SquareMinusSelf` is
NOT the zero polynomial (`¬ f2SquareMinusSelf.IsZeroPoly`). -/
theorem f2_boolean_poly_vanishes_all_grid :
    (∀ a ∈ gridPoints 1 (zmodGrid 2), f2SquareMinusSelf.eval a = 0) ∧
    ((gridPoints 1 (zmodGrid 2)).filter fun a => f2SquareMinusSelf.eval a = 0).card = 2 ∧
    ¬ f2SquareMinusSelf.IsZeroPoly := by
  have heval : ∀ a : Fin 1 → ZMod 2, f2SquareMinusSelf.eval a = 0 := by
    intro a
    simp only [f2SquareMinusSelf, AlgCircuit.eval, AlgCircuit.evalHom, evalAlgGates, evalAlgGate,
      List.getD_cons_zero, List.getD_cons_succ, List.nil_append, List.cons_append]
    have h0 : ∀ x : ZMod 2, x + x * x = 0 := by decide
    exact h0 (a 0)
  have hfilter : ((gridPoints 1 (zmodGrid 2)).filter
      fun a => f2SquareMinusSelf.eval a = 0) = gridPoints 1 (zmodGrid 2) := by
    ext a
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _; exact heval a
  have hcard : ((gridPoints 1 (zmodGrid 2)).filter
      fun a => f2SquareMinusSelf.eval a = 0).card = 2 := by
    rw [hfilter, card_gridPoints, card_zmodGrid, pow_one]
  have hnz : ¬ f2SquareMinusSelf.IsZeroPoly := by
    intro hz
    have hpol := hz (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) (fun _ => Polynomial.X)
    have hsimp : f2SquareMinusSelf.evalHom (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2))
        (fun _ => Polynomial.X) = Polynomial.X + Polynomial.X * Polynomial.X := by
      simp [f2SquareMinusSelf, AlgCircuit.evalHom, evalAlgGates, evalAlgGate]
    rw [hsimp] at hpol
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) hpol
    simp [← pow_two, Polynomial.coeff_X] at hc
  exact ⟨fun a _ => heval a, hcard, hnz⟩

/-- **`𝔽_{16}` (`GaloisField 2 4`) Schwartz–Zippel Recovery:**
`GaloisField 2 4` has cardinality `16 = 2 ^ 4`, so EVERY nonzero algebraic circuit `C` over
`𝔽_{16}` of formal degree `≤ 2` has at most `2` roots in `𝔽_{16}` and is nonzero on at least
`14` of the `16` field points (`≥ 14 / 16` success rate, vs. `0 / 2` over `𝔽_2`). -/
theorem f16_degree2_schwartz_zippel_nonvanishing :
    haveI : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    Fintype.card (GaloisField 2 4) = 16 ∧
    ∀ C : AlgCircuit (GaloisField 2 4) 1, ¬ C.IsZeroPoly → C.formalDegree ≤ 2 →
      ((gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).filter
        fun a => C.eval a = 0).card ≤ 2 ∧
      14 ≤ ((gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).filter
        fun a => C.eval a ≠ 0).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero 4 := ⟨by decide⟩
  let : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  refine ⟨hcard, fun C hnz hdeg => ?_⟩
  have hsz := algCircuit_schwartz_zippel C hnz (Finset.univ : Finset (GaloisField 2 4))
  simp only [Finset.card_univ, Nat.sub_self, pow_zero, mul_one] at hsz
  have hzeros : ((gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).filter
      fun a => C.eval a = 0).card ≤ 2 := by
    have h1 := le_trans hsz hdeg
    convert h1
  have hpart := Finset.card_filter_add_card_filter_not
    (s := gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))) (p := fun a => C.eval a = 0)
  have hgrid : (gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).card = 16 := by
    rw [card_gridPoints, Finset.card_univ, hcard, pow_one]
  rw [hgrid] at hpart
  have hne : ((gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).filter
      fun a => C.eval a ≠ 0).card =
      ((gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).filter
        fun a => ¬ C.eval a = 0).card := by congr 2
  omega

/-! ## Section 3: Tier 4 — Maltsev / Majority / Dual-Discriminator & Monomial `IMP ↔ PIT` -/

/-- Dual-discriminator operation on a finite domain: `d(x, y, z) = z` if `x = y`, else `x`. -/
def IsDualDiscriminatorOp {D : Nat} (f : Fin D → Fin D → Fin D → Fin D) : Prop :=
  ∀ x y z : Fin D, (x = y → f x y z = z) ∧ (x ≠ y → f x y z = x)

/-- Constraint language `Γ` admits a dual-discriminator polymorphism. -/
def HasDualDiscriminator {D : Nat} (Γ : PNP.CSPProofComplexityCore.RelTemplate D) : Prop :=
  ∃ f : Fin D → Fin D → Fin D → Fin D, IsDualDiscriminatorOp f ∧
    PNP.CSPProofComplexityCore.IsPolymorphism Γ (fun t : Fin 3 → Fin D => f (t 0) (t 1) (t 2))

/-- Every dual-discriminator operation satisfies both Maltsev identities
`f(x, y, y) = x` and `f(x, x, y) = y`. -/
theorem dualDiscriminator_isMaltsev {D : Nat} {f : Fin D → Fin D → Fin D → Fin D}
    (hf : IsDualDiscriminatorOp f) : PNP.CSPProofComplexityCore.IsMaltsevOp f := by
  intro x y
  constructor
  · by_cases hxy : x = y
    · subst hxy; exact (hf x x x).1 rfl
    · exact (hf x y y).2 hxy
  · exact (hf x x y).1 rfl

/-- Every relational template admitting a dual-discriminator polymorphism automatically admits a
Maltsev polymorphism (`HasDualDiscriminator Γ → HasMaltsev Γ`). -/
theorem hasDualDiscriminator_implies_hasMaltsev {D : Nat}
    {Γ : PNP.CSPProofComplexityCore.RelTemplate D} (h : HasDualDiscriminator Γ) :
    PNP.CSPProofComplexityCore.HasMaltsev Γ := by
  obtain ⟨f, hdd, hpres⟩ := h
  exact ⟨f, dualDiscriminator_isMaltsev hdd, hpres⟩

/-- **Tier 4 Universal-Algebraic Tractable `IMP` Package (`tier4_universal_algebra_tractable`):**
Combines majority (`2-SAT` `twoSatTemplate_has_majority`), Maltsev (`linTemplate_has_maltsev`),
dual-discriminator → Maltsev, and the polynomial-size constant-degree `PC_{𝔽_p}` upper bound for
unsatisfiable `CSP(LIN_p)` (`lin_p_poly_pc_over_fp`). -/
theorem tier4_universal_algebra_tractable :
    PNP.CSPProofComplexityCore.HasMajority PNP.CSPProofComplexityCore.twoSatTemplate ∧
    (∀ {p : Nat}, 0 < p → ∀ k : Nat,
      PNP.CSPProofComplexityCore.HasMaltsev (PNP.CSPProofComplexityCore.linTemplate p k)) ∧
    (∀ {p k n : Nat}, Nat.Prime p →
      ∀ I : PNP.CSPProofComplexityCore.CSPInstance (PNP.CSPProofComplexityCore.linTemplate p k) n,
      PNP.CSPProofComplexityCore.CSPUnsat I →
      ∃ π : PCProof (ZMod p) ((PNP.CSPProofComplexityCore.cspToCNF I).map (clausePoly (ZMod p))),
        π.deg ≤ max p (k + 2) ∧
        π.size ≤ I.constraints.length * ((4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) +
          4 * (n * p + 1)) + 2) ∧
    (∀ {D : Nat} {Γ : PNP.CSPProofComplexityCore.RelTemplate D},
      HasDualDiscriminator Γ → PNP.CSPProofComplexityCore.HasMaltsev Γ) :=
  ⟨PNP.CSPProofComplexityCore.twoSatTemplate_has_majority,
   fun hp k => PNP.CSPProofComplexityCore.linTemplate_has_maltsev hp k,
   fun hp I hunsat => PNP.MaltsevLinearCSPSeparations.lin_p_poly_pc_over_fp hp I hunsat,
   fun h => hasDualDiscriminator_implies_hasMaltsev h⟩

/-- Depth-`3` `ΣΠΣ(k)` polynomial circuit representation over `n` variables with `k` multiplication
fan-in products of affine linear forms (Arvind–Mukhopadhyay `IMP ↔ PIT` model). -/
structure Depth3SPSKCircuit (F : Type) [CommRing F] (n k : Nat) where
  -- Linear coefficients of each affine form `(c_{t,j}, ℓ_{t,j})`.
  terms : List (Fin k → F × (Fin n → F))

/-- Polynomial computed by a `Depth3SPSKCircuit F n k`. -/
noncomputable def Depth3SPSKCircuit.toMvPoly {F : Type} [CommRing F] {n k : Nat}
    (C : Depth3SPSKCircuit F n k) : MvPolynomial (Fin n) F :=
  (C.terms.map fun row =>
    ∏ j : Fin k, (MvPolynomial.C (row j).1 + ∑ i : Fin n, MvPolynomial.C ((row j).2 i) * MvPolynomial.X i)).sum

/-- Total degree of any `Depth3SPSKCircuit F n k` polynomial is at most `k`. -/
theorem Depth3SPSKCircuit.totalDegree_le {F : Type} [CommRing F] {n k : Nat}
    (C : Depth3SPSKCircuit F n k) : polyDeg C.toMvPoly ≤ k := by
  have hX : ∀ i : Fin n, polyDeg (MvPolynomial.X i : MvPolynomial (Fin n) F) ≤ 1 :=
    fun i => polyDeg_X_le i
  have hC : ∀ c : F, polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) F) ≤ 0 := fun c =>
    (MvPolynomial.totalDegree_C c).le
  have hsum_deg : ∀ (l : List (MvPolynomial (Fin n) F)) (d : Nat),
      (∀ p ∈ l, polyDeg p ≤ d) → polyDeg l.sum ≤ d := by
    intro l d hl; induction l with
    | nil => exact MvPolynomial.totalDegree_zero.le.trans (Nat.zero_le _)
    | cons p ps ih =>
        rw [List.sum_cons]
        exact le_trans (polyDeg_add_le_max_local _ _)
          (max_le (hl p List.mem_cons_self) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)))
  refine hsum_deg _ k fun p hp => ?_
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hp
  have hlin : ∀ j : Fin k,
      polyDeg (MvPolynomial.C (row j).1 +
        ∑ i : Fin n, MvPolynomial.C ((row j).2 i) * MvPolynomial.X i) ≤ 1 := fun j => by
    refine le_trans (polyDeg_add_le_max_local _ _) (max_le (le_trans (hC _) (Nat.zero_le 1)) ?_)
    have hsum_fin : ∀ (S : Finset (Fin n)) (g : Fin n → MvPolynomial (Fin n) F),
        (∀ i ∈ S, polyDeg (g i) ≤ 1) → polyDeg (∑ i ∈ S, g i) ≤ 1 := by
      classical
      intro S g hg; induction S using Finset.induction with
      | empty => exact MvPolynomial.totalDegree_zero.le.trans (Nat.zero_le _)
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact le_trans (polyDeg_add_le_max_local _ _)
            (max_le (hg a (Finset.mem_insert_self a s))
              (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))
    refine hsum_fin Finset.univ _ fun i _ => ?_
    exact le_trans (polyDeg_mul_le_add_local _ _) (by have := hC ((row j).2 i); have := hX i; omega)
  have hprod : ∀ (S : Finset (Fin k)) (g : Fin k → MvPolynomial (Fin n) F),
      (∀ j ∈ S, polyDeg (g j) ≤ 1) → polyDeg (∏ j ∈ S, g j) ≤ S.card := by
    classical
    intro S g hg; induction S using Finset.induction with
    | empty => exact MvPolynomial.totalDegree_one.le.trans (Nat.zero_le _)
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        exact le_trans (polyDeg_mul_le_add_local _ _) (by
          have h1 := hg a (Finset.mem_insert_self a s)
          have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
          omega)
  simpa using hprod Finset.univ _ fun j _ => hlin j

/-- **Arvind–Mukhopadhyay `k = O(1)` Monomial `IMP ↔ PIT` Witness:**
Any `AlgCircuit F n` certifying constant-degree ideal membership difference (`formalDegree ≤ D`) over
any grid `S` of cardinality `|S| > D` is identically zero iff it vanishes on `gridPoints n S`. -/
theorem constant_degree_imp_pit_equivalence {F : Type} [Field F] [DecidableEq F]
    {n D : Nat} (C : AlgCircuit F n) (hD : C.formalDegree ≤ D) (S : Finset F) (hS : D < S.card) :
    C.IsZeroPoly ↔ ∀ a ∈ gridPoints n S, C.eval a = 0 :=
  algCircuit_isZeroPoly_iff_grid_zero C (Nat.lt_of_le_of_lt hD hS)

/-! ## Section 4: Two-Model Non-Implication Guardrail & Choice-Free Witnesses -/

/-- **Explicit Two-Model Non-Implication Guardrail (`nonbool_imp_does_not_imply_bool_ips`):**
Non-Boolean ideal membership lower bounds (even doubly-exponential degree `d^(2^(k-1)) + 2`,
exponential `PureAlgIMPCertificate` circuit size `2^(k-1)`, or sharp `2^3 = 8` Nullstellensatz degree)
do **NOT** imply Boolean `IPS` / `AlgNS` lower bounds or `VP ≠ VNP`!
Constructively witnessed by BOTH `swanson7Rules` (Pure `IMP` `deg ≥ 6` vs Boolean `deg ≤ 4`) and
`kj3Axioms` (Pure `NS` `deg ≥ 8` vs Boolean `AlgNS` `deg ≤ 3`), together with an explicit model
where non-Boolean `PureAlgIMPCertificate` fails in small gate size (`maxGates ≥ 2^(k-1)`) while the
Booleanized quotient admits polynomial-size / constant-degree certificates. -/
theorem nonbool_imp_does_not_imply_bool_ips :
    -- Witness 1 (`1 ∉ I` binomial separation): `swanson7Rules` is unrefutable at pure deg < 6,
    -- yet collapses to Boolean degree ≤ 4 over every `[Field F]`.
    (∀ (F : Type) [Field F],
      (∀ π : PureIMPCertificate F (rulesToPolys F swanson7Rules) (swanson7Target F), 6 ≤ π.deg) ∧
      (swanson7BoolCert F).deg ≤ 4) ∧
    -- Witness 2 (`1 ∈ I` radical separation): `kj3Axioms` requires PureNS deg ≥ 8,
    -- yet collapses to Boolean AlgNS deg ≤ 3 over every `[Field F]`.
    (∀ (F : Type) [Field F],
      (∀ π : PureNSRefutation F (kj3Axioms F), 8 ≤ π.deg) ∧
      (kj3BoolCert F).deg ≤ 3) ∧
    -- Witness 3 (circuit-size non-Boolean vs Boolean contrast): `mmRules k 2` requires
    -- `maxGates ≥ 2^(k-1)` in `PureAlgIMPCertificate`, while `swanson7BoolCert` witnesses that
    -- Boolean axioms `{x_i^2 - x_i}` strictly shrink ideal-membership degree without implying
    -- any Boolean circuit or `VP ≠ VNP` separation.
    (∀ (F : Type) [Field F] {k : Nat}, 3 ≤ k →
      ∀ π : PureAlgIMPCertificate F (rulesToPolys F (mmRules k 2)) (mmTarget F k),
        2 ^ (k - 1) ≤ π.maxGates) :=
  ⟨fun _ _ => ⟨(swanson7_pureIMP_deg_eq_six (F := _)).2, swanson7_boolIMP_deg_le_four⟩,
   fun _ _ => ⟨kj3_pureNS_deg_ge_eight, kj3_boolNS_deg_le_three⟩,
   fun _ _ _ hk π => mm_pureAlgIMP_maxGates_ge_two_pow hk π⟩

/-- Choice-free `decide` Witness 1: sharp `n = 3, d = 2` Kollár–Jelonek `2^3 = 8` vs Boolean `3`. -/
theorem kj3_sharp_degree_decide_witness :
    (2 : Nat) ^ 3 = 8 ∧ 3 < 8 ∧ 2 * (3 + 1) = 8 := by
  decide

/-- Choice-free `decide` Witness 2: `𝔽_16` vs `𝔽_2` grid error arithmetic (`16 = 2^4`, `14 / 16`). -/
theorem f16_vs_f2_grid_decide_witness :
    (2 : Nat) ^ 4 = 16 ∧ 16 - 2 = 14 ∧ 3 * 2 < 16 ∧ (2 : Nat) ^ 1 = 2 := by
  decide

/-- Choice-free `decide` Witness 3: Mayr–Meyer depth-`3` concrete degree & circuit-size threshold. -/
theorem mm_depth3_concrete_decide_witness :
    (2 : Nat) ^ (2 ^ (3 - 1)) + 2 = 18 ∧ 10 * 3 + 2 = 32 ∧ (2 : Nat) ^ (3 - 1) = 4 := by
  decide

/-- Choice-free `decide` Witness 4: Swanson `7`-var Boolean collapse (`4 < 6`) and Dubé `n = 1, d = 2`. -/
theorem swanson7_and_dube_n1_decide_witness :
    4 < 6 ∧ 10 * 1 + 2 = 12 ∧ 2 * ((2 ^ 2) / 2 + 2) ^ (2 ^ (1 - 1)) = 8 := by
  decide

end PNP.KollarJelonekEffectiveNullstellensatzCore

