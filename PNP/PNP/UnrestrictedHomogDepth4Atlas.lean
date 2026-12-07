/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KumarSarafHomogDepth4IMMLowerBound
import PNP.ShiftedPartialDerivativesAtlas
import PNP.HomogeneousFormulaComplexityAtlas

/-!
# Unrestricted Homogeneous Depth-4 Lower Bounds Atlas

This capstone atlas collects the unconditional results of
`PNP.ProjectedShiftedPartialDerivsCore`, `PNP.KumarSarafSupportRestrictionCore`, and
`PNP.KumarSarafHomogDepth4IMMLowerBound`, which follow the projected-shifted-partial-derivative
strategy of Mrinal Kumar and Shubhangi Saraf (*On the Power of Homogeneous Depth 4 Arithmetic
Circuits*, *SIAM J. Comput.* **46**(1):336–391, 2017, `doi:10.1137/140999335`; conf. *FOCS* 2014),
and places them next to the published shifted-partial-derivative atlas
(`PNP.ShiftedPartialDerivativesAtlas`) and homogeneous-formula atlas
(`PNP.HomogeneousFormulaComplexityAtlas`).

1. **Projected shifted partial derivatives (Section 1, `pspd_core_suite`).** Subadditivity of
   `PSPD_{k,ℓ}`, the comparison `PSPD ≤ spdDim` over `Fin N`, the distinct-monomial lower-bound
   engine, and the product-gate upper bound `PSPD_{k,ℓ}(c · ∏ Q j) ≤ nSmall a k · nShift #ι ℓ (k τ)`
   for factors of monomial support `≤ τ` and **arbitrary degree**.
2. **Support-killing restrictions (Section 2, `support_restriction_suite`).** The survival count
   `#survivors · b^τ ≤ b^{#ι}`, the union-bound choice of a copy-collapsing restriction killing
   every high-support bottom monomial, and the dichotomy: every homogeneous depth-4 circuit `Φ` of
   degree `d` for `copySum F b f` has `size Φ ≥ b^{τ+1}` or
   `PSPD_{k,ℓ}(f) ≤ size Φ · nSmall d k · nShift #ι ℓ (k τ)`.
3. **Lower bounds (Section 3, `unrestricted_homog_depth4_lb_suite`).** The `PSPD` lower bound for
   the block polynomial, the read-once formula for the hard polynomial `ksHard`, the explicit
   bound `size Φ ≥ b^{τ+1}` or `τ^{m τ} ≤ size Φ · (4 (m (2τ+1) + 1))^m · (m τ + 1)`, and the
   super-polynomial bound `ksN τ ^ k < size Φ` for `τ ≥ 8 k + 16`.
4. **Context (Section 4, `published_depth4_context`).** The master statements of
   `PNP.ShiftedPartialDerivativesAtlas` (bottom-degree-bounded `ΣΠΣΠ^{[t]}` lower bounds for
   `Det_n`/`Perm_n`) and `PNP.HomogeneousFormulaComplexityAtlas` (homogeneous formulas and
   homogeneous `ΣΠΣ`), restated verbatim through `type_of%`.

Scope. All results here are unconditional and hold over every field. The hard polynomial is the
self-contained block polynomial composed with `b` copies of each variable, not Iterated Matrix
Multiplication `IMM_{n,d}` and not the Nisan–Wigderson polynomial treated in the paper. The
restriction keeps one copy of each variable instead of zeroing variables independently at random.
The resulting bound is super-polynomial (`N^{Ω(log N / log log N)}` in the number `N` of
variables, informally) rather than the paper's `n^{Ω(√d)}` over the full range of `d`.
-/

namespace PNP.UnrestrictedHomogDepth4Atlas

open scoped BigOperators
open MvPolynomial PNP.ProjectedShiftedPartialDerivsCore PNP.KumarSarafSupportRestrictionCore
  PNP.KumarSarafHomogDepth4IMMLowerBound

/-! ## Section 1: Projected shifted partial derivatives -/

/-- **Projected shifted partial-derivative core suite (`pspd_core_suite`):**
1. `PSPD_{k,ℓ}` is subadditive and `PSPD_{k,ℓ}(C c · f) ≤ PSPD_{k,ℓ}(f)`;
2. over `Fin N`, `PSPD_{k,ℓ}(f) ≤ spdDim F k ℓ f`;
3. distinct multilinear monomials in the space give a lower bound on its dimension;
4. **product gates of bounded support and arbitrary degree:** if every factor lies in
   `suppLe F τ`, then `PSPD_{k,ℓ}(C c · ∏_j Q j) ≤ nSmall a k · nShift #ι ℓ (k τ)`. -/
theorem pspd_core_suite :
    (∀ (F : Type) [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (k ℓ : ℕ)
      (f g : MvPolynomial ι F) (c : F),
      pspdDim F k ℓ (f + g) ≤ pspdDim F k ℓ f + pspdDim F k ℓ g ∧
      pspdDim F k ℓ (C c * f) ≤ pspdDim F k ℓ f) ∧
    (∀ (F : Type) [Field F] {N : ℕ} (k ℓ : ℕ) (f : MvPolynomial (Fin N) F),
      pspdDim F k ℓ f ≤ PNP.ShiftedPartialDerivativesCore.spdDim F k ℓ f) ∧
    (∀ (F : Type) [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (k ℓ : ℕ)
      (f : MvPolynomial ι F) (T : Finset (Finset ι)),
      (∀ W ∈ T, mlMono F W ∈ pspdSpace F k ℓ f) → T.card ≤ pspdDim F k ℓ f) ∧
    (∀ (F : Type) [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] {a τ : ℕ}
      (Q : Fin a → MvPolynomial ι F), (∀ j, Q j ∈ suppLe F τ) → ∀ (c : F) (k ℓ : ℕ),
      pspdDim F k ℓ (C c * ∏ j, Q j) ≤ nSmall a k * nShift (Fintype.card ι) ℓ (k * τ)) :=
  ⟨fun F _ _ _ _ k ℓ f g c => ⟨pspdDim_add_le F k ℓ f g, pspdDim_C_mul_le F k ℓ c f⟩,
    fun F _ _ k ℓ f => pspdDim_le_spdDim F k ℓ f,
    fun F _ _ _ _ k ℓ f T hT => card_le_pspdDim_of_mlMono_mem F k ℓ f T hT,
    fun F _ _ _ _ _ _ Q hQ c k ℓ => pspdDim_prod_le F Q hQ c k ℓ⟩

/-! ## Section 2: Support-killing restrictions -/

/-- **Support-restriction suite (`support_restriction_suite`):**
1. a monomial with at least `τ` variables survives at most `b^{#ι - τ}` copy choices;
2. fewer than `b^τ` such monomials can all be killed by one copy-collapsing restriction;
3. every homogeneous depth-4 circuit of degree `d` for `copySum F b f` has size `≥ b^{τ+1}` or
   `PSPD_{k,ℓ}(f) ≤ size · nSmall d k · nShift #ι ℓ (k τ)`. -/
theorem support_restriction_suite :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {b τ : ℕ}, 1 ≤ b →
      ∀ μ : ι × Fin b →₀ ℕ, τ ≤ μ.support.card →
        (survivors μ).card * b ^ τ ≤ b ^ Fintype.card ι) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {b τ : ℕ}, 1 ≤ b →
      ∀ bad : Finset (ι × Fin b →₀ ℕ), (∀ μ ∈ bad, τ ≤ μ.support.card) → bad.card < b ^ τ →
        ∃ ρ : ι → Fin b, ∀ μ ∈ bad, ∃ v ∈ μ.support, collapse b ρ v = none) ∧
    (∀ {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] {b d τ : ℕ}, 1 ≤ b →
      ∀ Φ : D4Circuit F (ι × Fin b), Φ.IsHomog d → ∀ f : MvPolynomial ι F,
        Φ.eval = copySum F b f → ∀ k ℓ : ℕ,
          b ^ (τ + 1) ≤ Φ.size ∨
            pspdDim F k ℓ f ≤ Φ.size * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ))) :=
  ⟨fun hb μ hμ => card_survivors_mul_le hb μ hμ,
    fun hb bad hbad hcard => exists_killing_choice hb bad hbad hcard,
    fun hb Φ hΦ f heval k ℓ => size_dichotomy hb Φ hΦ f heval k ℓ⟩

/-! ## Section 3: Lower bounds for unrestricted homogeneous depth-4 circuits -/

/-- **Unrestricted homogeneous depth-4 lower-bound suite
(`unrestricted_homog_depth4_lb_suite`):**
1. `PSPD` lower bound for the block polynomial `ksCore`;
2. `ksHard` has a read-once `ΠΣΠΣ` formula (so it lies in `VP`);
3. explicit bound for every homogeneous depth-4 circuit for `ksHard` with `h = 2 τ`,
   `c = (4 τ)^{2 τ}`;
4. super-polynomial bound `ksN τ ^ k < size` for `τ ≥ 8 k + 16`. -/
theorem unrestricted_homog_depth4_lb_suite :
    (∀ (F : Type) [Field F] (m c h ℓ : ℕ), ℓ ≤ m * (c * (h + 1)) - m * h →
      c ^ m * (m * (c * (h + 1)) - m * h).choose ℓ * (m * (c * (h + 1)) - m * h) ^ (h * m) ≤
        pspdDim F m ℓ (ksCore F m c h) *
          ((m * (c * (h + 1)) - m * h) ^ h + (c - 1) * ℓ ^ h) ^ m) ∧
    (∀ (F : Type) [Field F] (m c h b : ℕ),
      ksHard F m c h b =
        ∏ β : Fin m, ∑ x : Fin c, ∏ t : Fin (h + 1), ∑ e : Fin b, X ((β, x, t), e)) ∧
    (∀ (F : Type) [Field F] {τ m b d : ℕ}, 1 ≤ τ → 1 ≤ m → 1 ≤ b →
      ∀ Φ : D4Circuit F (KSVar m ((4 * τ) ^ (2 * τ)) (2 * τ) × Fin b), Φ.IsHomog d →
        Φ.eval = ksHard F m ((4 * τ) ^ (2 * τ)) (2 * τ) b →
          b ^ (τ + 1) ≤ Φ.size ∨
            τ ^ (m * τ) ≤ Φ.size * (4 * (m * (2 * τ + 1) + 1)) ^ m * (m * τ + 1)) ∧
    (∀ (F : Type) [Field F] (k τ : ℕ), 8 * k + 16 ≤ τ →
      ∀ Φ : D4Circuit F (KSVar τ ((4 * τ) ^ (2 * τ)) (2 * τ) × Fin (τ ^ τ)), ∀ {d : ℕ},
        Φ.IsHomog d → Φ.eval = ksHard F τ ((4 * τ) ^ (2 * τ)) (2 * τ) (τ ^ τ) →
          ksN τ ^ k < Φ.size) :=
  ⟨fun F _ m c h ℓ hℓ => ksCore_pspdDim_lb F m c h ℓ hℓ,
    fun F _ m c h b => ksHard_eq_formula F m c h b,
    fun F _ _ _ _ _ hτ hm hb Φ hΦ heval => ksHard_explicit_lb F hτ hm hb Φ hΦ heval,
    fun F _ k τ hτ Φ _ hΦ heval => ksHard_superpoly F k τ hτ Φ hΦ heval⟩

/-! ## Section 4: Published depth-4 and homogeneous-formula context -/

/-- **Published context (`published_depth4_context`):** the master statements of
`PNP.ShiftedPartialDerivativesAtlas` (bottom-degree-bounded depth-4 lower bounds via shifted
partial derivatives) and `PNP.HomogeneousFormulaComplexityAtlas` (homogeneous formulas and
homogeneous depth 3), restated through `type_of%`. -/
theorem published_depth4_context :
    type_of% @PNP.ShiftedPartialDerivativesAtlas.shifted_pd_upper_and_lower_bound_suite ∧
    type_of% @PNP.HomogeneousFormulaComplexityAtlas.homogeneous_formula_complexity_grand_atlas :=
  ⟨PNP.ShiftedPartialDerivativesAtlas.shifted_pd_upper_and_lower_bound_suite,
    PNP.HomogeneousFormulaComplexityAtlas.homogeneous_formula_complexity_grand_atlas⟩

/-! ## Section 5: Grand atlas -/

/-- **Unrestricted homogeneous depth-4 grand atlas (`unrestricted_homog_depth4_grand_atlas`):**
the conjunction of `pspd_core_suite`, `support_restriction_suite`,
`unrestricted_homog_depth4_lb_suite`, and `published_depth4_context`. -/
theorem unrestricted_homog_depth4_grand_atlas :
    type_of% @pspd_core_suite ∧ type_of% @support_restriction_suite ∧
      type_of% @unrestricted_homog_depth4_lb_suite ∧ type_of% @published_depth4_context :=
  ⟨pspd_core_suite, support_restriction_suite, unrestricted_homog_depth4_lb_suite,
    published_depth4_context⟩

end PNP.UnrestrictedHomogDepth4Atlas
