/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShiftedPartialDerivativesCore

/-!
# Projected Shifted Partial Derivatives

This module develops the characteristic-free **projected shifted partial-derivative** measure
used by Mrinal Kumar and Shubhangi Saraf (*On the Power of Homogeneous Depth 4 Arithmetic
Circuits*, *SIAM J. Comput.* **46**(1):336–391, 2017, `doi:10.1137/140999335`; conf. *FOCS*
2014) and by Neeraj Kayal, Nutan Limaye, Chandan Saha and Srikanth Srinivasan (*FOCS* 2014) to
handle depth-4 circuits **without** a bound on the degree of the bottom polynomials. Everything
is over an arbitrary field `[Field F]` and an arbitrary variable type `ι`.

1. **Multilinear monomials (Section 1).** `mlMono F U = ∏_{i ∈ U} x_i`, with exponent vector
   `setExp U`. Derivatives act combinatorially: `∂_i x^U = x^{U \ {i}}` or `0`
   (`pderiv_mlMono`), with coefficient `1` in every characteristic.
2. **The multilinear projection (Section 2).** `mlProj F` (`π_mult`) is the `F`-linear map that
   deletes every monomial with some exponent `≥ 2`. The key identity is the absorption law
   `π_mult (f · π_mult g) = π_mult (f · g)` (`mlProj_mul_mlProj`).
3. **Bounded monomial support (Section 3).** `suppLe F D` is the subspace of polynomials whose
   monomials each involve at most `D` distinct variables, with *no* degree bound. It is closed
   under partial derivatives and adds under products (`pderiv_mem_suppLe`, `mul_mem_suppLe`).
4. **The measure (Section 4).** `pspdSpace F k ℓ f` is the span of `π_mult (x^U · ∂_w f)` over
   `k`-tuples `w` (via the list derivative `ldv`) and `#U = ℓ`; `pspdDim F k ℓ f` is its
   dimension (`PSPD_{k,ℓ}`). It is finite-dimensional over a finite variable set and subadditive
   (`pspdDim_add_le`, `pspdDim_list_sum_le_mul`, `pspdDim_C_mul_le`). `ldv_mlMono` computes
   iterated derivatives of multilinear monomials exactly.
5. **Comparison (Section 5).** Over `Fin N`, `pspdSpace` sits inside the `π_mult`-image of
   `spdSpace` from `PNP.ShiftedPartialDerivativesCore`, so `pspdDim ≤ spdDim`
   (`pspdDim_le_spdDim`).
6. **Product gates of bounded support (Section 6).** If every factor `Q j` of `c · ∏_j Q j` lies in
   `suppLe F τ` (arbitrary degree), then
   `PSPD_{k,ℓ} ≤ nSmall a k · nShift #ι ℓ (k τ)` (`pspdDim_prod_le`, `pspdDim_list_prod_le`),
   where `nSmall a k = ∑_{r ≤ k} C(a, r)` counts removed factors and
   `nShift V ℓ D = ∑_{ℓ ≤ j ≤ ℓ + D} C(V, j)` counts multilinear shifts. The proof tracks
   `∂_l ∏_j Q j` inside the span of `(∏_{j ∉ A} Q j) · R` with `#A ≤ |l|` and
   `R ∈ suppLe F (|l| τ)` (`ldv_prod_mem_prodRemSpan`); `π_mult` then turns `x^U · R` into
   multilinear monomials of degree at most `ℓ + |l| τ`.
7. **Restrictions (Section 7).** `optSubst F g` sends each variable to a variable or to `0`. It
   never increases monomial support (`optSubst_monomial_mem`) and kills every monomial touching a
   zeroed variable (`optSubst_monomial_eq_zero`), giving the support-killing criterion
   `optSubst_mem_suppLe`.
-/

namespace PNP.ProjectedShiftedPartialDerivsCore

open scoped BigOperators
open MvPolynomial

/-- Rewrite an `if` whose condition holds. -/
theorem ite_of_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

/-- Rewrite an `if` whose condition fails. -/
theorem ite_of_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

/-! ## Section 1: Multilinear monomials -/

section Multilinear

variable {ι : Type} [DecidableEq ι]

/-- The exponent vector of the multilinear monomial `∏_{i ∈ U} x_i`: value `1` on `U` and `0`
elsewhere. -/
noncomputable def setExp (U : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ U, Finsupp.single i 1

/-- Pointwise value of `setExp U`. -/
theorem setExp_apply (U : Finset ι) (i : ι) : setExp U i = if i ∈ U then 1 else 0 := by
  simp [setExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The support of `setExp U` is `U`. -/
theorem support_setExp (U : Finset ι) : (setExp U).support = U := by
  ext i
  rw [Finsupp.mem_support_iff, setExp_apply]
  split_ifs with h <;> simp [h]

/-- `setExp` is injective. -/
theorem setExp_injective : Function.Injective (setExp (ι := ι)) := by
  intro U W h
  rw [← support_setExp U, ← support_setExp W, h]

/-- The total degree of `setExp U` is `#U`. -/
theorem degree_setExp (U : Finset ι) : (setExp U).degree = U.card := by
  rw [Finsupp.degree_apply, support_setExp]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [setExp_apply, hi]

/-- `setExp` turns disjoint unions into sums. -/
theorem setExp_union {U W : Finset ι} (h : Disjoint U W) :
    setExp (U ∪ W) = setExp U + setExp W := by
  rw [setExp, setExp, setExp, Finset.sum_union h]

/-- An exponent vector is **multilinear** when every variable occurs with exponent at most `1`. -/
def IsMLExp (μ : ι →₀ ℕ) : Prop :=
  ∀ i, μ i ≤ 1

/-- Multilinearity only needs to be checked on the (finite) support. -/
theorem isMLExp_iff_support (μ : ι →₀ ℕ) : IsMLExp μ ↔ ∀ i ∈ μ.support, μ i ≤ 1 := by
  constructor
  · intro h i _
    exact h i
  · intro h i
    by_cases hi : i ∈ μ.support
    · exact h i hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le 1

/-- Decidability of `IsMLExp`, through its finite-support characterization. -/
instance instDecidablePredIsMLExp : DecidablePred (IsMLExp (ι := ι)) := fun μ =>
  decidable_of_iff _ (isMLExp_iff_support μ).symm

/-- `setExp U` is multilinear. -/
theorem isMLExp_setExp (U : Finset ι) : IsMLExp (setExp U) := by
  intro i
  rw [setExp_apply]
  split_ifs <;> omega

/-- A multilinear exponent vector is the indicator of its support. -/
theorem setExp_support_of_isMLExp {μ : ι →₀ ℕ} (h : IsMLExp μ) : setExp μ.support = μ := by
  ext i
  rw [setExp_apply]
  split_ifs with hi
  · have h1 := h i
    have h0 : μ i ≠ 0 := Finsupp.mem_support_iff.mp hi
    omega
  · exact (Finsupp.notMem_support_iff.mp hi).symm

omit [DecidableEq ι] in
/-- Exponent vectors below a multilinear one are multilinear. -/
theorem IsMLExp.of_le {μ ν : ι →₀ ℕ} (h : IsMLExp μ) (hle : ν ≤ μ) : IsMLExp ν :=
  fun i => (hle i).trans (h i)

variable (F : Type) [Field F]

/-- The multilinear monomial `x^U = ∏_{i ∈ U} x_i`. -/
noncomputable def mlMono (U : Finset ι) : MvPolynomial ι F :=
  monomial (setExp U) 1

omit [DecidableEq ι] in
/-- `x^∅ = 1`. -/
theorem mlMono_empty : mlMono F (∅ : Finset ι) = 1 := by
  simp [mlMono, setExp]

/-- Multiplying disjoint multilinear monomials takes the union. -/
theorem mlMono_mul_of_disjoint {U W : Finset ι} (h : Disjoint U W) :
    mlMono F U * mlMono F W = mlMono F (U ∪ W) := by
  rw [mlMono, mlMono, mlMono, monomial_mul_monomial, setExp_union h, one_mul]

/-- `x^{insert a U} = x_a · x^U` for `a ∉ U`. -/
theorem mlMono_insert {a : ι} {U : Finset ι} (ha : a ∉ U) :
    mlMono F (insert a U) = X a * mlMono F U := by
  have hd : Disjoint ({a} : Finset ι) U := Finset.disjoint_singleton_left.mpr ha
  rw [Finset.insert_eq, ← mlMono_mul_of_disjoint F hd]
  congr 1
  simp [mlMono, setExp, X]

/-- `x^U` is the product of its variables. -/
theorem mlMono_eq_prod (U : Finset ι) : mlMono F U = ∏ i ∈ U, (X i : MvPolynomial ι F) := by
  induction U using Finset.induction_on with
  | empty => rw [mlMono_empty, Finset.prod_empty]
  | insert a U ha ih => rw [mlMono_insert F ha, Finset.prod_insert ha, ih]

/-- A monomial with multilinear exponent `μ` is a scalar multiple of `x^{supp μ}`. -/
theorem monomial_eq_smul_mlMono {μ : ι →₀ ℕ} (h : IsMLExp μ) (c : F) :
    monomial μ c = c • mlMono F μ.support := by
  rw [mlMono, setExp_support_of_isMLExp h, smul_monomial, smul_eq_mul, mul_one]

/-- **Partial derivative of a multilinear monomial:** `∂_i x^U = x^{U \ {i}}` if `i ∈ U`, and
`0` otherwise; the coefficient is `1` in every characteristic. -/
theorem pderiv_mlMono (i : ι) (U : Finset ι) :
    pderiv i (mlMono F U) = if i ∈ U then mlMono F (U.erase i) else 0 := by
  rw [mlMono, pderiv_monomial, one_mul, setExp_apply]
  split_ifs with hi
  · have hexp : setExp U - Finsupp.single i 1 = setExp (U.erase i) := by
      ext j
      rw [Finsupp.tsub_apply, setExp_apply, setExp_apply, Finsupp.single_apply]
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [Finset.mem_erase, hj, Ne.symm hj]
    rw [mlMono, hexp, Nat.cast_one]
  · simp

end Multilinear

/-! ## Section 2: The multilinear projection `π_mult` -/

section Projection

variable {ι : Type} [DecidableEq ι] (F : Type) [Field F]

/-- The underlying function of the multilinear projection: keep exactly the monomials whose
exponent vectors are multilinear. -/
noncomputable def mlProjFun (p : MvPolynomial ι F) : MvPolynomial ι F :=
  ∑ μ ∈ p.support, if IsMLExp μ then monomial μ (p.coeff μ) else 0

/-- Coefficients of `mlProjFun p`. -/
theorem coeff_mlProjFun (p : MvPolynomial ι F) (ν : ι →₀ ℕ) :
    (mlProjFun F p).coeff ν = if IsMLExp ν then p.coeff ν else 0 := by
  rw [mlProjFun, coeff_sum]
  by_cases hν : ν ∈ p.support
  · rw [Finset.sum_eq_single ν]
    · split_ifs <;> simp
    · intro μ _ hμ
      split_ifs <;> simp [coeff_monomial, hμ]
    · intro h
      exact absurd hν h
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hν]
      simp
    · intro μ hμ
      have hne : μ ≠ ν := fun h => hν (h ▸ hμ)
      split_ifs <;> simp [coeff_monomial, hne]

/-- The **multilinear projection** `π_mult : F[x] → F[x]`, an `F`-linear map that deletes every
monomial in which some variable has exponent at least `2`. -/
noncomputable def mlProj : MvPolynomial ι F →ₗ[F] MvPolynomial ι F where
  toFun := mlProjFun F
  map_add' p q := by
    ext ν
    have hadd : ∀ r s : MvPolynomial ι F, (r + s).coeff ν = r.coeff ν + s.coeff ν :=
      fun r s => by simp
    rw [hadd, coeff_mlProjFun, coeff_mlProjFun, coeff_mlProjFun, hadd]
    split_ifs <;> simp
  map_smul' c p := by
    ext ν
    simp only [coeff_smul, coeff_mlProjFun, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Coefficients of `π_mult p`. -/
theorem coeff_mlProj (p : MvPolynomial ι F) (ν : ι →₀ ℕ) :
    (mlProj F p).coeff ν = if IsMLExp ν then p.coeff ν else 0 :=
  coeff_mlProjFun F p ν

/-- `π_mult` on a single monomial. -/
theorem mlProj_monomial (μ : ι →₀ ℕ) (c : F) :
    mlProj F (monomial μ c) = if IsMLExp μ then monomial μ c else 0 := by
  ext ν
  rw [coeff_mlProj]
  by_cases h : μ = ν
  · subst h
    split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, h]

/-- `π_mult` fixes multilinear monomials. -/
theorem mlProj_mlMono (U : Finset ι) : mlProj F (mlMono F U) = mlMono F U := by
  rw [mlMono, mlProj_monomial]
  simp [isMLExp_setExp U]

/-- **Key absorption identity:** `π_mult (f · π_mult g) = π_mult (f · g)`. A monomial of `g` that
is not multilinear stays non-multilinear after multiplication by any monomial of `f`. -/
theorem mlProj_mul_mlProj (f g : MvPolynomial ι F) :
    mlProj F (f * mlProj F g) = mlProj F (f * g) := by
  ext μ
  rw [coeff_mlProj, coeff_mlProj]
  split_ifs with hμ
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hle : x.2 ≤ μ := by
      rw [← hx]
      exact le_add_self
    rw [coeff_mlProj]
    simp [hμ.of_le hle]
  · rfl

/-- The symmetric absorption identity `π_mult (π_mult f · g) = π_mult (f · g)`. -/
theorem mlProj_mlProj_mul (f g : MvPolynomial ι F) :
    mlProj F (mlProj F f * g) = mlProj F (f * g) := by
  rw [mul_comm, mlProj_mul_mlProj, mul_comm]

/-- `π_mult` is idempotent. -/
theorem mlProj_mlProj (f : MvPolynomial ι F) : mlProj F (mlProj F f) = mlProj F f := by
  have h := mlProj_mul_mlProj F 1 f
  rwa [one_mul, one_mul] at h

end Projection

/-! ## Section 3: Polynomials with bounded monomial support -/

section Support

variable {ι : Type} [DecidableEq ι] (F : Type) [Field F]

/-- `suppLe F D` is the space of polynomials all of whose monomials involve at most `D` distinct
variables (with arbitrary individual degrees). -/
def suppLe (D : ℕ) : Submodule F (MvPolynomial ι F) where
  carrier := {p | ∀ μ ∈ p.support, μ.support.card ≤ D}
  add_mem' {p q} hp hq μ hμ := by
    rcases Finset.mem_union.mp (support_add hμ) with h | h
    · exact hp μ h
    · exact hq μ h
  zero_mem' μ hμ := by simp at hμ
  smul_mem' c p hp μ hμ := hp μ (support_smul hμ)

/-- Membership in `suppLe F D`. -/
theorem mem_suppLe {D : ℕ} {p : MvPolynomial ι F} :
    p ∈ suppLe F D ↔ ∀ μ ∈ p.support, μ.support.card ≤ D :=
  Iff.rfl

/-- A monomial whose exponent vector has at most `D` variables lies in `suppLe F D`. -/
theorem monomial_mem_suppLe {D : ℕ} {μ : ι →₀ ℕ} (h : μ.support.card ≤ D) (c : F) :
    monomial μ c ∈ suppLe F D := by
  intro ν hν
  rw [Finset.mem_singleton.mp (support_monomial_subset hν)]
  exact h

/-- `suppLe F D` is monotone in `D`. -/
theorem suppLe_mono {D D' : ℕ} (h : D ≤ D') : suppLe (ι := ι) F D ≤ suppLe F D' :=
  fun _ hp μ hμ => (hp μ hμ).trans h

/-- `1 ∈ suppLe F 0`. -/
theorem one_mem_suppLe_zero : (1 : MvPolynomial ι F) ∈ suppLe F 0 := by
  rw [← C_1, C_apply]
  exact monomial_mem_suppLe F (by simp) 1

/-- `x^U ∈ suppLe F #U`. -/
theorem mlMono_mem_suppLe (U : Finset ι) : mlMono F U ∈ suppLe F U.card :=
  monomial_mem_suppLe F (by rw [support_setExp]) 1

/-- Support sizes add under multiplication:
`suppLe F a · suppLe F b ⊆ suppLe F (a + b)`. -/
theorem mul_mem_suppLe {a b : ℕ} {p q : MvPolynomial ι F} (hp : p ∈ suppLe F a)
    (hq : q ∈ suppLe F b) : p * q ∈ suppLe F (a + b) := by
  intro μ hμ
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (support_mul p q hμ)
  calc (α + β).support.card ≤ (α.support ∪ β.support).card :=
        Finset.card_le_card Finsupp.support_add
    _ ≤ α.support.card + β.support.card := Finset.card_union_le _ _
    _ ≤ a + b := Nat.add_le_add (hp α hα) (hq β hβ)

/-- Finite products: if `h i ∈ suppLe F (D i)` for `i ∈ s`, then
`∏_{i ∈ s} h i ∈ suppLe F (∑_{i ∈ s} D i)`. -/
theorem prod_mem_suppLe {κ : Type} [DecidableEq κ] (s : Finset κ)
    (h : κ → MvPolynomial ι F) (D : κ → ℕ) (hh : ∀ i ∈ s, h i ∈ suppLe F (D i)) :
    ∏ i ∈ s, h i ∈ suppLe F (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact one_mem_suppLe_zero F
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact mul_mem_suppLe F (hh a (Finset.mem_insert_self a s))
        (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

/-- Partial derivatives never increase the number of variables of a monomial, so they preserve
`suppLe F D`. -/
theorem pderiv_mem_suppLe {D : ℕ} (i : ι) {p : MvPolynomial ι F} (hp : p ∈ suppLe F D) :
    pderiv i p ∈ suppLe F D := by
  intro μ hμ
  rw [mem_support_iff, coeff_pderiv] at hμ
  have hne : p.coeff (μ + Finsupp.single i 1) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hμ
    exact hμ rfl
  have h := hp _ (mem_support_iff.mpr hne)
  exact (Finset.card_le_card (Finsupp.support_mono le_self_add)).trans h

/-- The multilinear projection of a bounded-support polynomial, after shifting by `x^U`, is a
combination of multilinear monomials `x^W` with `#U ≤ #W ≤ #U + D`. -/
theorem mlProj_mlMono_mul_mem_span {D : ℕ} (U : Finset ι) {R : MvPolynomial ι F}
    (hR : R ∈ suppLe F D) :
    mlProj F (mlMono F U * R) ∈ Submodule.span F
      {g | ∃ W : Finset ι, U.card ≤ W.card ∧ W.card ≤ U.card + D ∧ g = mlMono F W} := by
  rw [as_sum R, Finset.mul_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hμD := hR μ hμ
  rw [mlMono, monomial_mul_monomial, one_mul, mlProj_monomial]
  split_ifs with hml
  · rw [monomial_eq_smul_mlMono F hml]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, ?_, rfl⟩)
    · calc U.card = (setExp U).support.card := by rw [support_setExp]
        _ ≤ (setExp U + μ).support.card := Finset.card_le_card (Finsupp.support_mono le_self_add)
    · calc (setExp U + μ).support.card ≤ ((setExp U).support ∪ μ.support).card :=
            Finset.card_le_card Finsupp.support_add
        _ ≤ (setExp U).support.card + μ.support.card := Finset.card_union_le _ _
        _ ≤ U.card + D := by rw [support_setExp]; omega
  · exact Submodule.zero_mem _

end Support

/-! ## Section 4: Iterated derivatives and the projected shifted partial-derivative space -/

section PSPD

variable {ι : Type} [DecidableEq ι] (F : Type) [Field F]

/-- Iterated partial derivative along a list of variables, innermost derivative last:
`ldv [i₁, …, i_k] f = ∂_{i₁} ⋯ ∂_{i_k} f`. -/
noncomputable def ldv (l : List ι) (f : MvPolynomial ι F) : MvPolynomial ι F :=
  l.foldr (fun i q => pderiv i q) f

omit [DecidableEq ι] in
/-- `ldv [] f = f`. -/
@[simp] theorem ldv_nil (f : MvPolynomial ι F) : ldv F [] f = f := rfl

omit [DecidableEq ι] in
/-- `ldv (i :: l) f = ∂_i (ldv l f)`. -/
@[simp] theorem ldv_cons (i : ι) (l : List ι) (f : MvPolynomial ι F) :
    ldv F (i :: l) f = pderiv i (ldv F l f) := rfl

omit [DecidableEq ι] in
/-- `ldv l` is additive. -/
theorem ldv_add (l : List ι) (f g : MvPolynomial ι F) :
    ldv F l (f + g) = ldv F l f + ldv F l g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [ldv_cons, ldv_cons, ldv_cons, ih, map_add]

omit [DecidableEq ι] in
/-- `ldv l` commutes with scalar multiplication. -/
theorem ldv_smul (l : List ι) (c : F) (f : MvPolynomial ι F) :
    ldv F l (c • f) = c • ldv F l f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [ldv_cons, ldv_cons, ih, Derivation.map_smul]

omit [DecidableEq ι] in
/-- `ldv l 0 = 0`. -/
@[simp] theorem ldv_zero (l : List ι) : ldv F l (0 : MvPolynomial ι F) = 0 := by
  have h := ldv_smul F l 0 0
  rwa [zero_smul, zero_smul] at h

/-- **Iterated derivatives of a multilinear monomial:** for a list `l` of variables,
`ldv l x^A = x^{A \ l}` when `l` is duplicate-free and contained in `A`, and `0` otherwise. -/
theorem ldv_mlMono (l : List ι) (A : Finset ι) :
    ldv F l (mlMono F A) =
      if l.Nodup ∧ ∀ i ∈ l, i ∈ A then mlMono F (A \ l.toFinset) else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rw [ldv_cons, ih]
      by_cases hc : l.Nodup ∧ ∀ j ∈ l, j ∈ A
      · rw [ite_of_pos hc, pderiv_mlMono]
        by_cases hi : i ∈ A \ l.toFinset
        · have hi' := Finset.mem_sdiff.mp hi
          have hc' : (i :: l).Nodup ∧ ∀ j ∈ i :: l, j ∈ A := by
            refine ⟨List.nodup_cons.mpr ⟨fun h => hi'.2 (List.mem_toFinset.mpr h), hc.1⟩, ?_⟩
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hi'.1
            · exact hc.2 j hj
          rw [ite_of_pos hi, ite_of_pos hc']
          congr 1
          ext j
          simp only [Finset.mem_erase, Finset.mem_sdiff, List.mem_toFinset, List.toFinset_cons,
            Finset.mem_insert]
          tauto
        · have hc' : ¬ ((i :: l).Nodup ∧ ∀ j ∈ i :: l, j ∈ A) := by
            rintro ⟨hn, hA⟩
            apply hi
            refine Finset.mem_sdiff.mpr ⟨hA i List.mem_cons_self, ?_⟩
            rw [List.mem_toFinset]
            exact (List.nodup_cons.mp hn).1
          rw [ite_of_neg hi, ite_of_neg hc']
      · have hc' : ¬ ((i :: l).Nodup ∧ ∀ j ∈ i :: l, j ∈ A) := by
          rintro ⟨hn, hA⟩
          exact hc ⟨(List.nodup_cons.mp hn).2, fun j hj => hA j (List.mem_cons_of_mem i hj)⟩
        rw [ite_of_neg hc, ite_of_neg hc', map_zero]

/-- Generators of the projected shifted partial-derivative space: `π_mult (x^U · ∂_w f)` for
`k`-tuples of variables `w` and multilinear shifts `x^U` with `#U = ℓ`. -/
def pspdGens (k ℓ : ℕ) (f : MvPolynomial ι F) : Set (MvPolynomial ι F) :=
  {g | ∃ w : Fin k → ι, ∃ U : Finset ι, U.card = ℓ ∧
    g = mlProj F (mlMono F U * ldv F (List.ofFn w) f)}

/-- The **projected shifted partial-derivative space** `π_mult ⟨∂^{=k} f⟩_{=ℓ}` (Kumar–Saraf;
Kayal–Limaye–Saha–Srinivasan): the `F`-span of `π_mult (x^U · ∂_w f)` over all `k`-tuples `w` and
all multilinear shifts `x^U` of degree `ℓ`. -/
noncomputable def pspdSpace (k ℓ : ℕ) (f : MvPolynomial ι F) : Submodule F (MvPolynomial ι F) :=
  Submodule.span F (pspdGens F k ℓ f)

/-- The **projected shifted partial-derivative dimension** `PSPD_{k,ℓ}(f)`. -/
noncomputable def pspdDim (k ℓ : ℕ) (f : MvPolynomial ι F) : ℕ :=
  Module.finrank F (pspdSpace F k ℓ f)

/-- Every generator lies in the space. -/
theorem mlProj_mul_ldv_mem_pspdSpace {k ℓ : ℕ} (w : Fin k → ι) {U : Finset ι} (hU : U.card = ℓ)
    (f : MvPolynomial ι F) :
    mlProj F (mlMono F U * ldv F (List.ofFn w) f) ∈ pspdSpace F k ℓ f :=
  Submodule.subset_span ⟨w, U, hU, rfl⟩

/-- Over a finite variable set the projected shifted partial-derivative space is
finite-dimensional. -/
instance pspdSpace_finite [Fintype ι] (k ℓ : ℕ) (f : MvPolynomial ι F) :
    Module.Finite F (pspdSpace F k ℓ f) := by
  refine Module.Finite.span_of_finite F ?_
  refine (Set.finite_range fun p : (Fin k → ι) × Finset ι =>
    mlProj F (mlMono F p.2 * ldv F (List.ofFn p.1) f)).subset ?_
  rintro g ⟨w, U, _, rfl⟩
  exact ⟨(w, U), rfl⟩

/-- `PSPD_{k,ℓ}(0) = 0`. -/
@[simp] theorem pspdSpace_zero (k ℓ : ℕ) : pspdSpace F k ℓ (0 : MvPolynomial ι F) = ⊥ := by
  rw [eq_bot_iff, pspdSpace, Submodule.span_le]
  rintro g ⟨w, U, _, rfl⟩
  simp

/-- `PSPD_{k,ℓ}(0) = 0`. -/
@[simp] theorem pspdDim_zero (k ℓ : ℕ) : pspdDim F k ℓ (0 : MvPolynomial ι F) = 0 := by
  rw [pspdDim, pspdSpace_zero, finrank_bot]

/-- Subspace subadditivity: `π⟨∂ (f + g)⟩ ≤ π⟨∂ f⟩ ⊔ π⟨∂ g⟩`. -/
theorem pspdSpace_add_le (k ℓ : ℕ) (f g : MvPolynomial ι F) :
    pspdSpace F k ℓ (f + g) ≤ pspdSpace F k ℓ f ⊔ pspdSpace F k ℓ g := by
  rw [pspdSpace, Submodule.span_le]
  rintro x ⟨w, U, hU, rfl⟩
  rw [ldv_add, mul_add, map_add]
  exact Submodule.add_mem_sup (mlProj_mul_ldv_mem_pspdSpace F w hU f)
    (mlProj_mul_ldv_mem_pspdSpace F w hU g)

/-- **Subadditivity of `PSPD_{k,ℓ}`:** `PSPD(f + g) ≤ PSPD(f) + PSPD(g)`. -/
theorem pspdDim_add_le [Fintype ι] (k ℓ : ℕ) (f g : MvPolynomial ι F) :
    pspdDim F k ℓ (f + g) ≤ pspdDim F k ℓ f + pspdDim F k ℓ g :=
  (Submodule.finrank_mono (pspdSpace_add_le F k ℓ f g)).trans
    (PNP.ShiftedPartialDerivativesCore.finrank_sup_le_add _ _)

/-- Scalar multiplication cannot enlarge the space. -/
theorem pspdSpace_smul_le (k ℓ : ℕ) (c : F) (f : MvPolynomial ι F) :
    pspdSpace F k ℓ (c • f) ≤ pspdSpace F k ℓ f := by
  rw [pspdSpace, Submodule.span_le]
  rintro x ⟨w, U, hU, rfl⟩
  rw [ldv_smul, mul_smul_comm, map_smul]
  exact Submodule.smul_mem _ c (mlProj_mul_ldv_mem_pspdSpace F w hU f)

/-- `PSPD(C c · f) ≤ PSPD(f)`. -/
theorem pspdDim_C_mul_le [Fintype ι] (k ℓ : ℕ) (c : F) (f : MvPolynomial ι F) :
    pspdDim F k ℓ (C c * f) ≤ pspdDim F k ℓ f := by
  rw [← smul_eq_C_mul]
  exact Submodule.finrank_mono (pspdSpace_smul_le F k ℓ c f)

/-- List-sum subadditivity of `PSPD`. -/
theorem pspdDim_list_sum_le [Fintype ι] (k ℓ : ℕ) (ps : List (MvPolynomial ι F)) :
    pspdDim F k ℓ ps.sum ≤ (ps.map (pspdDim F k ℓ)).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (pspdDim_add_le F k ℓ p tl.sum).trans (Nat.add_le_add_left ih _)

/-- A list of polynomials, each with `PSPD ≤ B`, sums to a polynomial with
`PSPD ≤ length · B`. -/
theorem pspdDim_list_sum_le_mul [Fintype ι] (k ℓ B : ℕ) (ps : List (MvPolynomial ι F))
    (h : ∀ p ∈ ps, pspdDim F k ℓ p ≤ B) :
    pspdDim F k ℓ ps.sum ≤ ps.length * B := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.length_cons]
      have h1 := h p List.mem_cons_self
      have h2 := ih fun q hq => h q (List.mem_cons_of_mem p hq)
      calc pspdDim F k ℓ (p + tl.sum) ≤ pspdDim F k ℓ p + pspdDim F k ℓ tl.sum :=
            pspdDim_add_le F k ℓ p tl.sum
        _ ≤ B + tl.length * B := Nat.add_le_add h1 h2
        _ = (tl.length + 1) * B := by ring

end PSPD

/-! ## Section 5: Comparison with the unprojected shifted partial derivatives -/

section Comparison

variable (F : Type) [Field F]

open PNP.Depth3HomogeneousCircuitAndPDCore PNP.ShiftedPartialDerivativesCore in
/-- Over `Fin N`, the list derivative of `List.ofFn w` is the tuple derivative `tuplePDeriv w` of
`PNP.Depth3HomogeneousCircuitAndPDCore`. -/
theorem ldv_ofFn_eq_tuplePDeriv {N : ℕ} :
    ∀ {k : ℕ} (w : Fin k → Fin N) (f : MvPolynomial (Fin N) F),
      ldv F (List.ofFn w) f = tuplePDeriv w f
  | 0, w, f => by simp
  | k + 1, w, f => by
      rw [List.ofFn_succ, ldv_cons, tuplePDeriv_succ, ldv_ofFn_eq_tuplePDeriv]

open PNP.Depth3HomogeneousCircuitAndPDCore PNP.ShiftedPartialDerivativesCore in
/-- **Connection to `PNP.ShiftedPartialDerivativesCore`:** over `Fin N`, the projected space is
contained in the `π_mult`-image of the shifted partial-derivative space `spdSpace F k ℓ f`. -/
theorem pspdSpace_le_map_spdSpace {N : ℕ} (k ℓ : ℕ) (f : MvPolynomial (Fin N) F) :
    pspdSpace F k ℓ f ≤ (spdSpace F k ℓ f).map (mlProj F) := by
  rw [pspdSpace, Submodule.span_le]
  rintro x ⟨w, U, hU, rfl⟩
  refine Submodule.mem_map_of_mem ?_
  rw [ldv_ofFn_eq_tuplePDeriv, mlMono]
  refine mul_mem_spdSpace (monomial_mem_degLe ?_ 1) (tuplePDeriv_mem_pdSpaceEq w f)
  rw [degree_setExp, hU]

open PNP.ShiftedPartialDerivativesCore in
/-- Over `Fin N`: `PSPD_{k,ℓ}(f) ≤ spdDim F k ℓ f`. -/
theorem pspdDim_le_spdDim {N : ℕ} (k ℓ : ℕ) (f : MvPolynomial (Fin N) F) :
    pspdDim F k ℓ f ≤ spdDim F k ℓ f :=
  (Submodule.finrank_mono (pspdSpace_le_map_spdSpace F k ℓ f)).trans
    (Submodule.finrank_map_le _ _)

end Comparison

/-! ## Section 6: The product-gate upper bound without any degree bound -/

section ProductBound

variable {ι : Type} [DecidableEq ι] (F : Type) [Field F]

omit [DecidableEq ι] in
/-- Leibniz rule for finite products. -/
theorem pderiv_finset_prod {κ : Type} [DecidableEq κ] (i : ι) (s : Finset κ)
    (Q : κ → MvPolynomial ι F) :
    pderiv i (∏ j ∈ s, Q j) = ∑ j ∈ s, (∏ j' ∈ s.erase j, Q j') * pderiv i (Q j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
        Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hja : a ≠ j := fun h => ha (h ▸ hj)
        rw [Finset.erase_insert_of_ne hja,
          Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h)]
        ring

/-- The invariant span for derivatives of a product `∏_j Q j`: combinations of
`(∏_{j ∉ A} Q j) · R` with at most `r` factors removed (`#A ≤ r`) and `R ∈ suppLe F D`. -/
noncomputable def prodRemSpan {a : ℕ} (Q : Fin a → MvPolynomial ι F) (r D : ℕ) :
    Submodule F (MvPolynomial ι F) :=
  Submodule.span F {g | ∃ A : Finset (Fin a), ∃ R : MvPolynomial ι F,
    A.card ≤ r ∧ R ∈ suppLe F D ∧ g = (∏ j ∈ Finset.univ \ A, Q j) * R}

/-- One more partial derivative removes at most one more factor and multiplies the remainder by
a derivative of a factor of support `≤ τ`. -/
theorem pderiv_mem_prodRemSpan {a τ r D : ℕ} {Q : Fin a → MvPolynomial ι F}
    (hQ : ∀ j, Q j ∈ suppLe F τ) (i : ι) {g : MvPolynomial ι F} (hg : g ∈ prodRemSpan F Q r D) :
    pderiv i g ∈ prodRemSpan F Q (r + 1) (D + τ) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨A, R, hA, hR, rfl⟩ := hx
      rw [pderiv_mul, pderiv_finset_prod, Finset.sum_mul]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) ?_
      · refine Submodule.subset_span ⟨insert j A, pderiv i (Q j) * R, ?_, ?_, ?_⟩
        · exact (Finset.card_insert_le j A).trans (by omega)
        · rw [add_comm D τ]
          exact mul_mem_suppLe F (pderiv_mem_suppLe F i (hQ j)) hR
        · rw [Finset.sdiff_insert, mul_assoc]
      · exact Submodule.subset_span ⟨A, pderiv i R, by omega,
          suppLe_mono F (by omega) (pderiv_mem_suppLe F i hR), rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hx

/-- **Derivatives of a product of bounded-support polynomials:** for factors `Q j ∈ suppLe F τ`
(of arbitrary degree), `∂_l (∏_j Q j)` is a combination of `(∏_{j ∉ A} Q j) · R` with
`#A ≤ |l|` and `R ∈ suppLe F (|l| · τ)`. -/
theorem ldv_prod_mem_prodRemSpan {a τ : ℕ} {Q : Fin a → MvPolynomial ι F}
    (hQ : ∀ j, Q j ∈ suppLe F τ) :
    ∀ l : List ι, ldv F l (∏ j, Q j) ∈ prodRemSpan F Q l.length (l.length * τ)
  | [] => by
      rw [ldv_nil]
      exact Submodule.subset_span ⟨∅, 1, le_refl _, by simpa using one_mem_suppLe_zero F,
        by rw [Finset.sdiff_empty, mul_one]⟩
  | i :: l => by
      have h := pderiv_mem_prodRemSpan F hQ i (ldv_prod_mem_prodRemSpan hQ l)
      rw [ldv_cons, List.length_cons, Nat.succ_mul]
      exact h

/-- Index set for the spanning family of a product gate: pairs `(A, W)` of a set `A` of at most `k`
removed factors and a multilinear shift `W` with `ℓ ≤ #W ≤ ℓ + D`. -/
def gateIdx [Fintype ι] (a k ℓ D : ℕ) : Finset (Finset (Fin a) × Finset ι) :=
  ((Finset.univ : Finset (Finset (Fin a))).filter (fun A => A.card ∈ Finset.range (k + 1))) ×ˢ
    ((Finset.univ : Finset (Finset ι)).filter (fun W => W.card ∈ Finset.Icc ℓ (ℓ + D)))

/-- The finite-dimensional space spanned by `π_mult ((∏_{j ∉ A} Q j) · x^W)` for `(A, W)` in
`gateIdx a k ℓ D`. -/
noncomputable def gateTarget [Fintype ι] {a : ℕ} (Q : Fin a → MvPolynomial ι F) (k ℓ D : ℕ) :
    Submodule F (MvPolynomial ι F) :=
  Submodule.span F (Set.range fun p : gateIdx (ι := ι) a k ℓ D =>
    mlProj F ((∏ j ∈ Finset.univ \ p.1.1, Q j) * mlMono F p.1.2))

/-- Shifting an invariant-span element by `x^U` (`#U = ℓ`) and projecting lands in
`gateTarget`. -/
theorem mlProj_shift_mem_gateTarget [Fintype ι] {a k D ℓ : ℕ} (Q : Fin a → MvPolynomial ι F)
    {U : Finset ι} (hU : U.card = ℓ) {g : MvPolynomial ι F} (hg : g ∈ prodRemSpan F Q k D) :
    mlProj F (mlMono F U * g) ∈ gateTarget F Q k ℓ D := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨A, R, hA, hR, rfl⟩ := hx
      set P := ∏ j ∈ Finset.univ \ A, Q j
      have h1 : mlProj F (mlMono F U * (P * R)) = mlProj F (P * mlProj F (mlMono F U * R)) := by
        rw [mlProj_mul_mlProj]
        congr 1
        ring
      rw [h1]
      let L : MvPolynomial ι F →ₗ[F] MvPolynomial ι F := (mlProj F).comp (LinearMap.mulLeft F P)
      have hmem := Submodule.mem_map_of_mem (f := L) (mlProj_mlMono_mul_mem_span F U hR)
      rw [Submodule.map_span] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨W, hW1, hW2, rfl⟩, rfl⟩
      have hidx : (A, W) ∈ gateIdx (ι := ι) a k ℓ D := by
        simp only [gateIdx, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Finset.mem_Icc]
        omega
      exact ⟨⟨(A, W), hidx⟩, rfl⟩
  | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ c hx

/-- Number of subsets of an `a`-element set with at most `k` elements: `∑_{r ≤ k} C(a, r)`. -/
def nSmall (a k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (k + 1), a.choose r

/-- Number of subsets of a `V`-element set with between `ℓ` and `ℓ + D` elements. -/
def nShift (V ℓ D : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc ℓ (ℓ + D), V.choose j

/-- Subsets with cardinality in a prescribed set `S` are counted by `∑_{j ∈ S} C(#α, j)`. -/
theorem card_filter_card_mem {α : Type} [Fintype α] [DecidableEq α] (S : Finset ℕ) :
    ((Finset.univ : Finset (Finset α)).filter (fun W => W.card ∈ S)).card =
      ∑ j ∈ S, (Fintype.card α).choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := S)
    (s := (Finset.univ : Finset (Finset α)).filter (fun W => W.card ∈ S))
    (fun W hW => (Finset.mem_filter.mp hW).2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.filter_filter]
  have : ((Finset.univ : Finset (Finset α)).filter (fun W => W.card ∈ S ∧ W.card = j)) =
      (Finset.univ : Finset α).powersetCard j := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hj, h⟩
  rw [this, Finset.card_powersetCard, Finset.card_univ]

/-- `#gateIdx a k ℓ D = nSmall a k · nShift #ι ℓ D`. -/
theorem card_gateIdx [Fintype ι] (a k ℓ D : ℕ) :
    (gateIdx (ι := ι) a k ℓ D).card = nSmall a k * nShift (Fintype.card ι) ℓ D := by
  rw [gateIdx, Finset.card_product, card_filter_card_mem, card_filter_card_mem, Fintype.card_fin]
  rfl

/-- **Kumar–Saraf / KLSS product-gate bound (no degree bound on the factors):** if every factor
`Q j` has monomials with at most `τ` distinct variables, then
`PSPD_{k,ℓ}(c · ∏_j Q j) ≤ nSmall a k · nShift #ι ℓ (k τ)`, where `a` is the number of
factors. The individual degrees of the `Q j` are irrelevant, because `π_mult` annihilates every
non-multilinear shifted derivative. -/
theorem pspdDim_prod_le [Fintype ι] {a τ : ℕ} (Q : Fin a → MvPolynomial ι F)
    (hQ : ∀ j, Q j ∈ suppLe F τ) (c : F) (k ℓ : ℕ) :
    pspdDim F k ℓ (C c * ∏ j, Q j) ≤ nSmall a k * nShift (Fintype.card ι) ℓ (k * τ) := by
  have hle : pspdSpace F k ℓ (C c * ∏ j, Q j) ≤ gateTarget F Q k ℓ (k * τ) := by
    rw [pspdSpace, Submodule.span_le]
    rintro x ⟨w, U, hU, rfl⟩
    rw [← smul_eq_C_mul, ldv_smul, mul_smul_comm, map_smul]
    refine Submodule.smul_mem _ c ?_
    have h := ldv_prod_mem_prodRemSpan F hQ (List.ofFn w)
    rw [List.length_ofFn] at h
    exact mlProj_shift_mem_gateTarget F Q hU h
  have hfin : Module.Finite F (gateTarget F Q k ℓ (k * τ)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  calc pspdDim F k ℓ (C c * ∏ j, Q j)
      ≤ Module.finrank F (gateTarget F Q k ℓ (k * τ)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (gateIdx (ι := ι) a k ℓ (k * τ)) := finrank_range_le_card _
    _ = nSmall a k * nShift (Fintype.card ι) ℓ (k * τ) := by
        rw [Fintype.card_coe, card_gateIdx]

/-- `nSmall` is monotone in the number of factors. -/
theorem nSmall_mono {a a' : ℕ} (h : a ≤ a') (k : ℕ) : nSmall a k ≤ nSmall a' k :=
  Finset.sum_le_sum fun r _ => Nat.choose_le_choose r h

/-- **List form of the product-gate bound:** a gate `C c · ∏ Qs` with at most `a` factors, each
in `suppLe F τ`, has `PSPD_{k,ℓ} ≤ nSmall a k · nShift #ι ℓ (k τ)`. -/
theorem pspdDim_list_prod_le [Fintype ι] {a τ : ℕ} (Qs : List (MvPolynomial ι F))
    (hlen : Qs.length ≤ a) (hQ : ∀ Q ∈ Qs, Q ∈ suppLe F τ) (c : F) (k ℓ : ℕ) :
    pspdDim F k ℓ (C c * Qs.prod) ≤ nSmall a k * nShift (Fintype.card ι) ℓ (k * τ) := by
  rw [PNP.ShiftedPartialDerivativesCore.list_prod_eq_prod_get]
  exact (pspdDim_prod_le F (fun j => Qs.get j) (fun j => hQ _ (List.get_mem _ _)) c k ℓ).trans
    (Nat.mul_le_mul_right _ (nSmall_mono hlen k))

end ProductBound

/-! ## Section 7: Variable-zeroing and variable-renaming restrictions -/

section Restriction

variable {ι κ : Type} [DecidableEq ι] (F : Type) [Field F]

/-- The restriction that sends `x_v ↦ x_{g v}` when `g v = some i`, and `x_v ↦ 0` when
`g v = none`. It covers zeroing restrictions (`g v ∈ {some v, none}`) and the copy-collapsing
restrictions of `PNP.KumarSarafSupportRestrictionCore`. -/
noncomputable def optSubst (g : κ → Option ι) : MvPolynomial κ F →ₐ[F] MvPolynomial ι F :=
  aeval fun v => (g v).elim 0 X

/-- The image of a variable power under `optSubst` involves at most one variable. -/
theorem optSubst_X_pow_mem (g : κ → Option ι) (v : κ) (e : ℕ) :
    ((g v).elim 0 X : MvPolynomial ι F) ^ e ∈ suppLe F 1 := by
  cases hv : g v with
  | none =>
      cases e with
      | zero => exact suppLe_mono F (Nat.zero_le 1) (by simpa using one_mem_suppLe_zero F)
      | succ e =>
          rw [Option.elim_none, zero_pow (Nat.succ_ne_zero e)]
          exact Submodule.zero_mem _
  | some i =>
      rw [Option.elim_some, X_pow_eq_monomial]
      refine monomial_mem_suppLe F ?_ 1
      exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

/-- **Restrictions never increase monomial support:** the image of a monomial `x^μ` under
`optSubst g` lies in `suppLe F #(supp μ)`. -/
theorem optSubst_monomial_mem (g : κ → Option ι) (μ : κ →₀ ℕ) (c : F) :
    optSubst F g (monomial μ c) ∈ suppLe F μ.support.card := by
  classical
  rw [optSubst, aeval_monomial, algebraMap_eq, ← smul_eq_C_mul, Finsupp.prod]
  refine Submodule.smul_mem _ c ?_
  have h := prod_mem_suppLe F μ.support (fun v => ((g v).elim 0 X : MvPolynomial ι F) ^ μ v)
    (fun _ => 1) (fun v _ => optSubst_X_pow_mem F g v (μ v))
  simpa using h

omit [DecidableEq ι] in
/-- **Restrictions kill monomials touching a zeroed variable:** if some variable of `x^μ` is sent
to `0`, then `optSubst g x^μ = 0`. -/
theorem optSubst_monomial_eq_zero (g : κ → Option ι) {μ : κ →₀ ℕ}
    (h : ∃ v ∈ μ.support, g v = none) (c : F) : optSubst F g (monomial μ c) = 0 := by
  obtain ⟨v, hv, hg⟩ := h
  rw [optSubst, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
  rw [hg, Option.elim_none, zero_pow (Finsupp.mem_support_iff.mp hv)]

/-- **Support-killing criterion:** if every monomial of `p` either involves at most `D` variables
or touches a zeroed variable, then `optSubst g p ∈ suppLe F D`. -/
theorem optSubst_mem_suppLe (g : κ → Option ι) {D : ℕ} (p : MvPolynomial κ F)
    (h : ∀ μ ∈ p.support, μ.support.card ≤ D ∨ ∃ v ∈ μ.support, g v = none) :
    optSubst F g p ∈ suppLe F D := by
  rw [as_sum p, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rcases h μ hμ with h1 | h2
  · exact suppLe_mono F h1 (optSubst_monomial_mem F g μ _)
  · rw [optSubst_monomial_eq_zero F g h2]
    exact Submodule.zero_mem _

end Restriction

end PNP.ProjectedShiftedPartialDerivsCore
