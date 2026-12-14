/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Shafiei12ApolarIdealCore
import PNP.Shafiei12ApolarDetPerm
import PNP.Shafiei12ApolarPfaffHaf
import PNP.DGIJL24LocalBorderWaringCore

/-!
# Shafiei (2015) Apolarity Atlas: Diagonal Gröbner Bases, Border-Rank Lower Bounds, and Summary

This module provides the consolidated top-level atlas for the formalization of Sections 1, 2, 4,
and 5 of Masoumeh (Sepideh) Shafiei, *Apolarity for determinants and permanents of generic
matrices* (*Journal of Commutative Algebra* **7**(1):89–117, 2015, arXiv:1212.0515), together
with zero-black-box border Waring rank, exact Waring rank, and homogeneous depth-3 circuit lower
bounds via `PNP.DGIJL24LocalBorderWaringCore` and `PNP.Depth3HomogeneousCircuitAndPDCore`.

## Main Contents

1. **Section 1 — Diagonal Monomial Orders and Universal Diagonal Gröbner Basis (`Definition 5.1`,
   `Theorem 5.3`, and Permanent Dual):**
   - Defines `MonomOrder σ`, `IsDiagonalOrder n`, `leadingMonomial`, and `IsGroebnerBasis`, with an
     explicit row-major lexicographic witness `lexDiagonalOrder n`.
   - Proves `Theorem 5.3` (`thm5_3_det_diagonal_groebner` and `thm5_3_perm_diagonal_groebner`) for
     **every** diagonal monomial order and **every** `[Field F]` via the Buchberger-free Macaulay
     cardinality squeeze comparing standard anti-diagonal monomials `Std_k ≃ SubsetPair n k`
     against `hilbertFunc`.
   - Proves explicit `n = 3` S-polynomial witnesses demonstrating `S(F, G) ∉ idealUD F 3` (with
     2-step reduction via `P_D`) for both shared-top-left pairs and the top-left/bottom-right
     overlap case.
2. **Section 2 — Zero-Black-Box Border Waring Rank, Exact Waring Rank, and Depth-3 Circuit Lower
   Bounds:**
   - Transports `detPoly`, `permPoly`, `pfaffianPoly`, `hafnianPoly`, and `hafnianFullSymmPoly` to
     `Fin`-indexed polynomial rings and proves exact `pdDimEq` identities over every `[Field F]`.
   - Derives characteristic-free lower bounds on weighted border rank, raw unweighted border rank,
     weighted Waring rank, unweighted Waring rank, and homogeneous `ΣΠΣ` circuit top fan-in.
3. **Section 3 — Concrete Small-`n` Witnesses and Consolidated Master Bundles:**
   - Verifies exact Hilbert vectors and quotient dimensions for `det_2`, `det_3`, `det_4`, `Pf_4`,
     `Pf_6`, and `Pf_8`, including characteristic-2 (`ZMod 2`) instances.
   - Exports consolidated master bundles for determinant/permanent apolar ideals, Pfaffian/Hafnian
     apolar ideals, universal diagonal Gröbner bases, border/Waring rank lower bounds, and audited
     errata regressions.
-/

set_option autoImplicit false

namespace PNP.Shafiei12ApolarIdealAtlas

open scoped BigOperators
open PNP.CaiChenLiCharNe2HessianCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.DGIJL24LocalBorderWaringCore
open PNP.Shafiei12ApolarIdealCore
open PNP.Shafiei12ApolarDetPerm
open PNP.Shafiei12ApolarPfaffHaf

private theorem ite_pos {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_neg {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private theorem coeff_zero' {σ R : Type*} [CommSemiring R] (μ : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by simp

private theorem coeff_add' {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_sub' {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p - q).coeff μ = p.coeff μ - q.coeff μ := by
  rw [sub_eq_add_neg, coeff_add', MvPolynomial.coeff_neg, ← sub_eq_add_neg]

/-! ## Section 1: Diagonal Monomial Orders and Universal Diagonal Gröbner Basis (`Definition 5.1`,
`Theorem 5.3`, and Permanent Dual) -/

/-- A multiplicative (additive on exponent vectors) total monomial order on `σ →₀ ℕ`, storing a
`LinearOrder (σ →₀ ℕ)` together with additive translation invariance (`α ≺ β → α + γ ≺ β + γ`). -/
structure MonomOrder (σ : Type*) where
  -- Total linear order on exponent vectors `σ →₀ ℕ`.
  lo : LinearOrder (σ →₀ ℕ)
  -- Additive translation invariance: `α ≺ β → α + γ ≺ β + γ`.
  add_lt_add_right : ∀ a b c : σ →₀ ℕ, @LT.lt _ lo.toLT a b → @LT.lt _ lo.toLT (a + c) (b + c)

/-- Strict comparison `a ≺ b` under a `MonomOrder`. -/
def MonomOrder.lt {σ : Type*} (ord : MonomOrder σ) (a b : σ →₀ ℕ) : Prop :=
  @LT.lt _ ord.lo.toLT a b

/-- Non-strict comparison `a ≼ b` under a `MonomOrder`. -/
def MonomOrder.le {σ : Type*} (ord : MonomOrder σ) (a b : σ →₀ ℕ) : Prop :=
  @LE.le _ ord.lo.toLE a b

/-- Reflexivity of `MonomOrder.le`. -/
private theorem MonomOrder.le_refl' {σ : Type*} (ord : MonomOrder σ) (a : σ →₀ ℕ) : ord.le a a :=
  ord.lo.le_refl a

/-- Antisymmetry of `MonomOrder.le`. -/
private theorem MonomOrder.le_antisymm' {σ : Type*} (ord : MonomOrder σ) {a b : σ →₀ ℕ}
    (h1 : ord.le a b) (h2 : ord.le b a) : a = b :=
  ord.lo.le_antisymm a b h1 h2

/-- Weakening `ord.lt` to `ord.le`. -/
private theorem MonomOrder.le_of_lt' {σ : Type*} (ord : MonomOrder σ) {a b : σ →₀ ℕ}
    (h : ord.lt a b) : ord.le a b :=
  ((ord.lo.lt_iff_le_not_ge a b).mp h).1

/-- Asymmetry between `ord.le` and `ord.lt`. -/
private theorem MonomOrder.not_lt_of_le' {σ : Type*} (ord : MonomOrder σ) {a b : σ →₀ ℕ}
    (h1 : ord.le b a) (h2 : ord.lt a b) : False :=
  ((ord.lo.lt_iff_le_not_ge a b).mp h2).2 h1

/-- Splitting `ord.le` into equality or strict inequality. -/
private theorem MonomOrder.eq_or_lt_of_le' {σ : Type*} (ord : MonomOrder σ) {a b : σ →₀ ℕ}
    (h : ord.le a b) : a = b ∨ ord.lt a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr ((ord.lo.lt_iff_le_not_ge a b).mpr
      ⟨h, fun hba => hab (ord.lo.le_antisymm a b h hba)⟩)

/-- **Definition 5.1 (`IsDiagonalOrder`):** A monomial order on `Fin n × Fin n` is *diagonal*
iff for every `2 × 2` submatrix (`i < k`, `j < l`), the main diagonal monomial `d_{ij} d_{kl}`
is strictly greater than the anti-diagonal monomial `d_{il} d_{kj}`. -/
def IsDiagonalOrder {n : ℕ} (ord : MonomOrder (Fin n × Fin n)) : Prop :=
  ∀ {i k j l : Fin n}, i < k → j < l →
    ord.lt (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1)
      (Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1)

/-- Row-major linear index `i * n + j` for matrix entries `(i, j) : Fin n × Fin n`. -/
private def rowMajorIdx {n : ℕ} (p : Fin n × Fin n) : ℕ :=
  p.1.1 * n + p.2.1

private theorem rowMajorIdx_injective {n : ℕ} : Function.Injective (rowMajorIdx (n := n)) := by
  intro p q h
  simp only [rowMajorIdx] at h
  have hp2 := p.2.2
  have hq2 := q.2.2
  have h1 : p.1.1 = q.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (p.1.1 + 1) * n ≤ q.1.1 * n := Nat.mul_le_mul_right n hlt
      nlinarith
    · have : (q.1.1 + 1) * n ≤ p.1.1 * n := Nat.mul_le_mul_right n hgt
      nlinarith
  have h2 : p.2.1 = q.2.1 := by rw [h1] at h; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Strict row-major lexicographic relation on `(Fin n × Fin n) →₀ ℕ` where `(0, 0)` is most
significant. -/
private def rowMajorLexLt {n : ℕ} (α β : (Fin n × Fin n) →₀ ℕ) : Prop :=
  ∃ p : Fin n × Fin n, (∀ q : Fin n × Fin n, rowMajorIdx q < rowMajorIdx p → α q = β q) ∧ α p < β p

private theorem rowMajorLexLt_irrefl {n : ℕ} (α : (Fin n × Fin n) →₀ ℕ) : ¬ rowMajorLexLt α α := by
  rintro ⟨p, _, hlt⟩; exact Nat.lt_irrefl _ hlt

private theorem rowMajorLexLt_trans {n : ℕ} {α β γ : (Fin n × Fin n) →₀ ℕ}
    (h1 : rowMajorLexLt α β) (h2 : rowMajorLexLt β γ) : rowMajorLexLt α γ := by
  rcases h1 with ⟨p₁, hp1, hlt1⟩
  rcases h2 with ⟨p₂, hp2, hlt2⟩
  rcases lt_trichotomy (rowMajorIdx p₁) (rowMajorIdx p₂) with hlt | heq | hgt
  · refine ⟨p₁, fun q hq => (hp1 q hq).trans (hp2 q (lt_trans hq hlt)), ?_⟩
    rw [← hp2 p₁ hlt]; exact hlt1
  · have hp : p₁ = p₂ := rowMajorIdx_injective heq
    subst hp
    exact ⟨p₁, fun q hq => (hp1 q hq).trans (hp2 q hq), lt_trans hlt1 hlt2⟩
  · refine ⟨p₂, fun q hq => (hp1 q (lt_trans hq hgt)).trans (hp2 q hq), ?_⟩
    rw [hp1 p₂ hgt]; exact hlt2

private theorem rowMajorLexLt_trichotomous {n : ℕ} (α β : (Fin n × Fin n) →₀ ℕ) :
    rowMajorLexLt α β ∨ α = β ∨ rowMajorLexLt β α := by
  classical
  by_cases hEq : α = β
  · exact Or.inr (Or.inl hEq)
  · let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p => α p ≠ β p
    have hD : D.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hEq; ext p; by_contra hne
      have : p ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
      rw [h] at this; exact Finset.notMem_empty p this
    obtain ⟨p, hpD, hpMin⟩ := Finset.exists_min_image D rowMajorIdx hD
    have hne : α p ≠ β p := (Finset.mem_filter.mp hpD).2
    have hprev : ∀ q, rowMajorIdx q < rowMajorIdx p → α q = β q := by
      intro q hq; by_contra hqne
      have hle := hpMin q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqne⟩)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨p, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨p, fun q hq => (hprev q hq).symm, hgt⟩)

/-- Explicit row-major lexicographic monomial order on `Fin n × Fin n`, witnessing the existence
of a diagonal monomial order for every `n`. -/
noncomputable def lexDiagonalOrder (n : ℕ) : MonomOrder (Fin n × Fin n) :=
  let leRel : ((Fin n × Fin n) →₀ ℕ) → ((Fin n × Fin n) →₀ ℕ) → Prop :=
    fun α β => α = β ∨ rowMajorLexLt α β
  let decLE : DecidableRel leRel := Classical.decRel leRel
  { lo :=
      { le := leRel
        lt := rowMajorLexLt
        le_refl := fun _ => Or.inl rfl
        le_trans := fun _ _ _ h1 h2 => by
          rcases h1 with rfl | h1
          · exact h2
          · rcases h2 with rfl | h2
            · exact Or.inr h1
            · exact Or.inr (rowMajorLexLt_trans h1 h2)
        lt_iff_le_not_ge := fun α β => by
          constructor
          · intro h
            refine ⟨Or.inr h, ?_⟩
            rintro (rfl | h')
            · exact rowMajorLexLt_irrefl _ h
            · exact rowMajorLexLt_irrefl _ (rowMajorLexLt_trans h h')
          · rintro ⟨rfl | h, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact h
        le_antisymm := fun α β h1 h2 => by
          rcases h1 with rfl | h1
          · rfl
          · rcases h2 with rfl | h2
            · rfl
            · exact absurd (rowMajorLexLt_trans h1 h2) (rowMajorLexLt_irrefl _)
        le_total := fun α β => by
          rcases rowMajorLexLt_trichotomous α β with h | rfl | h
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        min := fun a b => @ite _ (leRel a b) (decLE a b) a b
        max := fun a b => @ite _ (leRel a b) (decLE a b) b a
        min_def := fun _ _ => rfl
        max_def := fun _ _ => rfl
        toDecidableLE := decLE }
    add_lt_add_right := fun a b c hab => by
      rcases hab with ⟨p, hp, hlt⟩
      refine ⟨p, fun q hq => ?_, ?_⟩
      · simp only [Finsupp.add_apply, hp q hq]
      · simp only [Finsupp.add_apply]; omega }

/-- `lexDiagonalOrder n` is a diagonal monomial order (`Definition 5.1`) for every `n`. -/
theorem lexDiagonalOrder_isDiagonal (n : ℕ) : IsDiagonalOrder (lexDiagonalOrder n) := by
  intro i k j l hik hjl
  change rowMajorLexLt _ _
  refine ⟨(i, j), ?_, ?_⟩
  · intro q hq
    have hq_ij : q ≠ (i, j) := fun h => by rw [h] at hq; exact Nat.lt_irrefl _ hq
    have hq_il : q ≠ (i, l) := fun h => by
      rw [h] at hq; simp only [rowMajorIdx] at hq
      have : j.1 < l.1 := hjl; omega
    have hq_kj : q ≠ (k, j) := fun h => by
      rw [h] at hq; simp only [rowMajorIdx] at hq
      have h1 : (i.1 + 1) * n ≤ k.1 * n := Nat.mul_le_mul_right n hik
      have h2 := j.2; nlinarith
    have hq_kl : q ≠ (k, l) := fun h => by
      rw [h] at hq; simp only [rowMajorIdx] at hq
      have h1 : (i.1 + 1) * n ≤ k.1 * n := Nat.mul_le_mul_right n hik
      have h2 := j.2; nlinarith
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hq_ij, Finsupp.single_eq_of_ne hq_il,
      Finsupp.single_eq_of_ne hq_kj, Finsupp.single_eq_of_ne hq_kl]
  · have hne1 : ((i, j) : Fin n × Fin n) ≠ (i, l) := fun h => ne_of_lt hjl (Prod.mk.inj h).2
    have hne2 : ((i, j) : Fin n × Fin n) ≠ (k, j) := fun h => ne_of_lt hik (Prod.mk.inj h).1
    have hne3 : ((i, j) : Fin n × Fin n) ≠ (k, l) := fun h => ne_of_lt hik (Prod.mk.inj h).1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne1,
      Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne3]
    omega

/-- Leading monomial `LM_≺(f)` of a nonzero polynomial `f` with respect to `ord`. -/
noncomputable def leadingMonomial {σ F : Type*} [Field F] (ord : MonomOrder σ)
    (f : MvPolynomial σ F) (hf : f ≠ 0) : σ →₀ ℕ :=
  @Finset.max' (σ →₀ ℕ) ord.lo f.support (MvPolynomial.support_nonempty.mpr hf)

/-- The leading monomial of `f ≠ 0` lies in `f.support`. -/
theorem leadingMonomial_mem_support {σ F : Type*} [Field F] (ord : MonomOrder σ)
    {f : MvPolynomial σ F} (hf : f ≠ 0) :
    leadingMonomial ord f hf ∈ f.support :=
  @Finset.max'_mem (σ →₀ ℕ) ord.lo f.support (MvPolynomial.support_nonempty.mpr hf)

/-- Every monomial in `f.support` is `≼ leadingMonomial ord f hf`. -/
theorem le_leadingMonomial {σ F : Type*} [Field F] (ord : MonomOrder σ)
    {f : MvPolynomial σ F} (hf : f ≠ 0) {μ : σ →₀ ℕ} (hμ : μ ∈ f.support) :
    ord.le μ (leadingMonomial ord f hf) :=
  @Finset.le_max' (σ →₀ ℕ) ord.lo f.support μ hμ

/-- Uniqueness characterization of `leadingMonomial`: if `μ ∈ f.support` dominates every other
monomial in `f.support`, then `leadingMonomial ord f hf = μ`. -/
theorem leadingMonomial_eq_of_max {σ F : Type*} [Field F] (ord : MonomOrder σ)
    {f : MvPolynomial σ F} (hf : f ≠ 0) {μ : σ →₀ ℕ} (hμ : μ ∈ f.support)
    (hmax : ∀ ν ∈ f.support, ord.le ν μ) :
    leadingMonomial ord f hf = μ :=
  ord.le_antisymm'
    (@Finset.max'_le (σ →₀ ℕ) ord.lo f.support (MvPolynomial.support_nonempty.mpr hf) μ hmax)
    (@Finset.le_max' (σ →₀ ℕ) ord.lo f.support μ hμ)

/-- Multiplying a nonzero polynomial `f` by a monic monomial `monomial α 1` shifts its leading
monomial by `+ α`. -/
theorem leadingMonomial_monomial_mul {σ F : Type*} [Field F] (ord : MonomOrder σ)
    (α : σ →₀ ℕ) {f : MvPolynomial σ F} (hf : f ≠ 0) :
    ∃ hmul : MvPolynomial.monomial α (1 : F) * f ≠ 0,
      leadingMonomial ord (MvPolynomial.monomial α (1 : F) * f) hmul =
        α + leadingMonomial ord f hf := by
  classical
  let μ := leadingMonomial ord f hf
  have hμ_mem : μ ∈ f.support := leadingMonomial_mem_support ord hf
  have hcoeff : ∀ ν : σ →₀ ℕ,
      (MvPolynomial.monomial α (1 : F) * f).coeff (α + ν) = f.coeff ν := by
    intro ν
    rw [MvPolynomial.coeff_monomial_mul']
    have hle : α ≤ α + ν := le_self_add
    rw [ite_pos hle, one_mul, add_tsub_cancel_left]
  have hsupp_sub : ∀ γ ∈ (MvPolynomial.monomial α (1 : F) * f).support,
      ∃ ν ∈ f.support, γ = α + ν := by
    intro γ hγ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hγ
    split_ifs at hγ with hle
    · rw [one_mul] at hγ
      exact ⟨γ - α, MvPolynomial.mem_support_iff.mpr hγ, (add_tsub_cancel_of_le hle).symm⟩
    · exact absurd rfl hγ
  have hαμ_mem : α + μ ∈ (MvPolynomial.monomial α (1 : F) * f).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff μ]
    exact MvPolynomial.mem_support_iff.mp hμ_mem
  have hmul : MvPolynomial.monomial α (1 : F) * f ≠ 0 :=
    MvPolynomial.support_nonempty.mp ⟨α + μ, hαμ_mem⟩
  refine ⟨hmul, leadingMonomial_eq_of_max ord hmul hαμ_mem fun γ hγ => ?_⟩
  rcases hsupp_sub γ hγ with ⟨ν, hν, rfl⟩
  have hle : ord.le ν μ := le_leadingMonomial ord hf hν
  rcases ord.eq_or_lt_of_le' hle with rfl | hlt
  · exact ord.le_refl' _
  · rw [add_comm α ν, add_comm α μ]
    exact ord.le_of_lt' (ord.add_lt_add_right ν μ α hlt)

/-- **Gröbner Basis Predicate (`IsGroebnerBasis`):**
A subset `G ⊆ I` is a Gröbner basis of `I` with respect to `ord` iff every nonzero `f ∈ I` has its
leading monomial divisible (pointwise `≤`) by the leading monomial of some nonzero `g ∈ G`. -/
def IsGroebnerBasis {σ F : Type*} [Field F] (ord : MonomOrder σ)
    (I : Ideal (MvPolynomial σ F)) (G : Set (MvPolynomial σ F)) : Prop :=
  G ⊆ (I : Set (MvPolynomial σ F)) ∧
  ∀ f ∈ I, ∀ hf : f ≠ 0, ∃ g ∈ G, ∃ hg : g ≠ 0,
    leadingMonomial ord g hg ≤ leadingMonomial ord f hf

/-- **Max-LM Linear Independence Bound (`card_leadingMonomials_le_finrank`):**
In any finite-dimensional `F`-subspace `V` of polynomials, the number of distinct leading monomials
realized by nonzero elements of `V` is bounded above by `Module.finrank F V`. -/
theorem card_leadingMonomials_le_finrank {σ F : Type*} [Field F] (ord : MonomOrder σ)
    (V : Submodule F (MvPolynomial σ F)) [Module.Finite F V]
    (L : Finset (σ →₀ ℕ))
    (hL : ∀ μ ∈ L, ∃ f ∈ V, ∃ hf : f ≠ 0, leadingMonomial ord f hf = μ) :
    L.card ≤ Module.finrank F V := by
  classical
  have hex : ∀ μ : L, ∃ f : V, ∃ hf : f.1 ≠ 0, leadingMonomial ord f.1 hf = μ.1 := by
    intro μ
    obtain ⟨f, hfV, hf, hlm⟩ := hL μ.1 μ.2
    exact ⟨⟨f, hfV⟩, hf, hlm⟩
  choose f hf hlm using hex
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex_nz : ∃ μ : L, c μ ≠ 0 := by
      push Not at hne; exact hne
    let S : Finset L := Finset.univ.filter fun μ => c μ ≠ 0
    have hS : S.Nonempty := by
      rcases hex_nz with ⟨μ, hμ⟩
      exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩⟩
    obtain ⟨μ₀, hμ₀S, hμ₀_max⟩ :=
      @Finset.exists_max_image (σ →₀ ℕ) L ord.lo S (fun μ : L => μ.1) hS
    have hc0 : c μ₀ ≠ 0 := (Finset.mem_filter.mp hμ₀S).2
    have hval0 : (∑ μ : L, c μ • (f μ).1).coeff μ₀.1 = 0 := by
      have hsub : (∑ μ : L, c μ • (f μ).1) = (∑ μ : L, c μ • f μ).1 := by simp
      rw [hsub, hc, Submodule.coe_zero, coeff_zero']
    rw [MvPolynomial.coeff_sum] at hval0
    rw [Finset.sum_eq_single μ₀] at hval0
    · rw [MvPolynomial.coeff_smul, smul_eq_mul] at hval0
      have hnz : (f μ₀).1.coeff μ₀.1 ≠ 0 := by
        rw [← hlm μ₀]
        exact MvPolynomial.mem_support_iff.mp (leadingMonomial_mem_support ord (hf μ₀))
      exact mul_ne_zero hc0 hnz hval0
    · intro μ _ hneμ
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hcμ : c μ = 0
      · rw [hcμ, zero_mul]
      · have hle : ord.le μ.1 μ₀.1 := hμ₀_max μ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hcμ⟩)
        have hlt : ord.lt μ.1 μ₀.1 :=
          (ord.eq_or_lt_of_le' hle).resolve_left (fun h => hneμ (Subtype.ext h))
        have hzero : (f μ).1.coeff μ₀.1 = 0 := by
          by_contra hnz
          have hle2 : ord.le μ₀.1 μ.1 := by
            rw [← hlm μ]; exact le_leadingMonomial ord (hf μ) (MvPolynomial.mem_support_iff.mpr hnz)
          exact ord.not_lt_of_le' hle2 hlt
        rw [hzero, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ μ₀) habs
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe] using hcard

/-- Standard anti-diagonal monomials: acceptable exponent vectors whose entries are strictly
anti-diagonal (`p.1 < q.1 → q.2 < p.2`), i.e., not divisible by any main-diagonal `2 × 2` pair
or any unacceptable pair. -/
def IsDiagFreeMono {n : ℕ} (μ : (Fin n × Fin n) →₀ ℕ) : Prop :=
  IsAcceptableMono μ ∧ ∀ p ∈ μ.support, ∀ q ∈ μ.support, p.1 < q.1 → q.2 < p.2

/-- Canonical anti-diagonal exponent vector on row subset `I` and column subset `J` (`|I| = |J| = k`):
pairs the `r`-th smallest row with the `r`-th largest column (`Fin.rev r`). -/
noncomputable def antiDiagFinsupp {n k : ℕ} {I J : Finset (Fin n)}
    (hI : I.card = k) (hJ : J.card = k) : (Fin n × Fin n) →₀ ℕ :=
  ∑ r : Fin k, Finsupp.single (I.orderEmbOfFin hI r, J.orderEmbOfFin hJ (Fin.rev r)) 1

/-- Helper: support, degree, row/col projections, and `IsDiagFreeMono` of `antiDiagFinsupp`. -/
private theorem antiDiagFinsupp_props {n k : ℕ} {I J : Finset (Fin n)}
    (hI : I.card = k) (hJ : J.card = k) :
    let μ := antiDiagFinsupp hI hJ
    μ.degree = k ∧ IsDiagFreeMono μ ∧
      μ.support.image Prod.fst = I ∧ μ.support.image Prod.snd = J := by
  classical
  intro μ
  let g : Fin k → Fin n × Fin n := fun r => (I.orderEmbOfFin hI r, J.orderEmbOfFin hJ (Fin.rev r))
  have hg_inj : Function.Injective g := fun r₁ r₂ h =>
    (I.orderEmbOfFin hI).injective (Prod.mk.inj h).1
  have hsupp : μ.support = Finset.univ.image g := by
    ext p
    dsimp only [μ, antiDiagFinsupp]
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.mem_image]
    constructor
    · intro hne; by_contra hall; push Not at hall; apply hne
      exact Finset.sum_eq_zero fun r _ => Finsupp.single_eq_of_ne (Ne.symm (hall r (Finset.mem_univ r)))
    · rintro ⟨r, _, rfl⟩
      rw [Finset.sum_eq_single r]
      · simp [g]
      · intro s _ hs; exact Finsupp.single_eq_of_ne (fun h => hs (hg_inj h.symm))
      · intro habs; exact absurd (Finset.mem_univ r) habs
  have hle1 : ∀ p, μ p ≤ 1 := by
    intro p; dsimp only [μ, antiDiagFinsupp]; rw [Finsupp.finsetSum_apply]
    by_cases hex : ∃ r : Fin k, g r = p
    · rcases hex with ⟨r, rfl⟩
      rw [Finset.sum_eq_single r]
      · simp [g]
      · intro s _ hs; exact Finsupp.single_eq_of_ne (fun h => hs (hg_inj h.symm))
      · intro habs; exact absurd (Finset.mem_univ r) habs
    · push Not at hex
      rw [Finset.sum_eq_zero fun r _ => Finsupp.single_eq_of_ne (Ne.symm (hex r))]; omega
  have hdeg : μ.degree = k := by
    unfold μ antiDiagFinsupp
    rw [← weight_one_eq_degree, map_sum]
    simp [weight_one_eq_degree]
  have hdf : IsDiagFreeMono μ := by
    refine ⟨⟨hle1, fun p hp q hq hpq => ?_⟩, fun p hp q hq hlt => ?_⟩
    · rw [hsupp, Finset.mem_image] at hp hq
      rcases hp with ⟨r₁, _, rfl⟩; rcases hq with ⟨r₂, _, rfl⟩
      have hr : r₁ ≠ r₂ := fun h => hpq (h ▸ rfl)
      exact ⟨fun h => hr ((I.orderEmbOfFin hI).injective h),
        fun h => hr (Fin.rev_injective ((J.orderEmbOfFin hJ).injective h))⟩
    · rw [hsupp, Finset.mem_image] at hp hq
      rcases hp with ⟨r₁, _, rfl⟩; rcases hq with ⟨r₂, _, rfl⟩
      have hr : r₁ < r₂ := (I.orderEmbOfFin hI).lt_iff_lt.mp hlt
      exact (J.orderEmbOfFin hJ).strictMono (Fin.rev_lt_rev.mpr hr)
  have hrow : μ.support.image Prod.fst = I := by
    rw [hsupp, Finset.image_image]
    ext x; simp only [Finset.mem_image, Function.comp_apply, Finset.mem_univ, true_and, g]
    constructor
    · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem I hI r
    · intro hx
      have hr : x ∈ Set.range (I.orderEmbOfFin hI) := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact hr
  have hcol : μ.support.image Prod.snd = J := by
    rw [hsupp, Finset.image_image]
    ext y; simp only [Finset.mem_image, Function.comp_apply, Finset.mem_univ, true_and, g]
    constructor
    · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem J hJ (Fin.rev r)
    · intro hy
      have hr : y ∈ Set.range (J.orderEmbOfFin hJ) := by rw [Finset.range_orderEmbOfFin]; exact hy
      rcases hr with ⟨s, rfl⟩
      exact ⟨Fin.rev s, by simp⟩
  exact ⟨hdeg, hdf, hrow, hcol⟩

/-- **Standard Anti-Diagonal Monomial Bijection (`Std_k ≃ SubsetPair n k`):**
The number of degree-`k` anti-diagonal standard monomials in `Fin n × Fin n` is `(n.choose k)^2`. -/
theorem card_diagFreeMonomials (n k : ℕ) :
    ((degreeMonomials (Fin n × Fin n) k).filter (fun μ => @Decidable.decide (IsDiagFreeMono μ)
      (Classical.propDecidable _))).card = (n.choose k) ^ 2 := by
  classical
  have hbij : (Finset.univ : Finset (SubsetPair n k)).card =
      ((degreeMonomials (Fin n × Fin n) k).filter (fun μ => @Decidable.decide (IsDiagFreeMono μ)
        (Classical.propDecidable _))).card := by
    refine Finset.card_bij (fun p _ => antiDiagFinsupp p.2.1 p.2.2) ?_ ?_ ?_
    · intro p _
      obtain ⟨hdeg, hdf, _, _⟩ := antiDiagFinsupp_props p.2.1 p.2.2
      exact Finset.mem_filter.mpr ⟨mem_degreeMonomials.mpr hdeg, by simp [hdf]⟩
    · intro p₁ _ p₂ _ hEq
      obtain ⟨_, _, h1r, h1c⟩ := antiDiagFinsupp_props p₁.2.1 p₁.2.2
      obtain ⟨_, _, h2r, h2c⟩ := antiDiagFinsupp_props p₂.2.1 p₂.2.2
      rw [hEq] at h1r h1c
      exact Subtype.ext (Prod.ext (h1r.symm.trans h2r) (h1c.symm.trans h2c))
    · intro μ hμ
      rw [Finset.mem_filter] at hμ
      have hdeg : μ.degree = k := mem_degreeMonomials.mp hμ.1
      have hdf : IsDiagFreeMono μ := by simpa using hμ.2
      obtain ⟨_, hI, hJ⟩ := acceptable_support_card_eq hdf.1
      rw [hdeg] at hI hJ
      let I := μ.support.image Prod.fst
      let J := μ.support.image Prod.snd
      refine ⟨⟨(I, J), hI, hJ⟩, Finset.mem_univ _, ?_⟩
      -- Show `μ` matches `antiDiagFinsupp hI hJ` by uniqueness of monotone bijection onto `J`.
      have hex : ∀ r : Fin k, ∃ c : Fin n, (I.orderEmbOfFin hI r, c) ∈ μ.support := by
        intro r
        have hr : I.orderEmbOfFin hI r ∈ I := Finset.orderEmbOfFin_mem I hI r
        rcases Finset.mem_image.mp hr with ⟨p, hp, hp1⟩
        exact ⟨p.2, by rwa [← hp1, Prod.mk.eta]⟩
      choose colFn hcolFn using hex
      have hcol_anti : ∀ r₁ r₂ : Fin k, r₁ < r₂ → colFn r₂ < colFn r₁ := fun r₁ r₂ hlt =>
        hdf.2 _ (hcolFn r₁) _ (hcolFn r₂) ((I.orderEmbOfFin hI).strictMono hlt)
      have hcol_mono : StrictMono (fun s : Fin k => colFn (Fin.rev s)) := fun s₁ s₂ hlt =>
        hcol_anti (Fin.rev s₂) (Fin.rev s₁) (Fin.rev_lt_rev.mpr hlt)
      have hcol_eq : (fun s : Fin k => colFn (Fin.rev s)) = J.orderEmbOfFin hJ :=
        Finset.orderEmbOfFin_unique (s := J) hJ
          (f := OrderEmbedding.ofStrictMono (fun s => colFn (Fin.rev s)) hcol_mono)
          (fun s => Finset.mem_image.mpr ⟨(_, colFn (Fin.rev s)), hcolFn (Fin.rev s), rfl⟩)
          (fun _ _ h => hcol_mono h)
      have hcol_rev : ∀ r : Fin k, colFn r = J.orderEmbOfFin hJ (Fin.rev r) := fun r => by
        have := congrFun hcol_eq (Fin.rev r)
        simpa using this
      -- Compare supports and use `≤ 1` on both `antiDiagFinsupp hI hJ` and `μ`.
      obtain ⟨_, hdf_a, _, _⟩ := antiDiagFinsupp_props hI hJ
      have hsupp_eq : (antiDiagFinsupp hI hJ).support = μ.support := by
        have hsub : (antiDiagFinsupp hI hJ).support ⊆ μ.support := by
          intro p hp
          rw [Finsupp.mem_support_iff, antiDiagFinsupp, Finsupp.finsetSum_apply] at hp
          have hexr : ∃ r : Fin k,
              (Finsupp.single (I.orderEmbOfFin hI r, J.orderEmbOfFin hJ (Fin.rev r)) (1 : ℕ)) p ≠ 0 := by
            by_contra hall; push Not at hall; exact hp (Finset.sum_eq_zero fun r _ => hall r)
          rcases hexr with ⟨r, hr⟩
          have hp_eq : p = (I.orderEmbOfFin hI r, J.orderEmbOfFin hJ (Fin.rev r)) := by
            by_contra hne; exact hr (Finsupp.single_eq_of_ne hne)
          rw [hp_eq, ← hcol_rev r]
          exact hcolFn r
        have hc1 : (antiDiagFinsupp hI hJ).support.card = k := by
          rw [(acceptable_support_card_eq hdf_a.1).1, (antiDiagFinsupp_props hI hJ).1]
        have hc2 : μ.support.card = k := by
          rw [(acceptable_support_card_eq hdf.1).1, hdeg]
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
      ext p
      have h1 := hdf_a.1.1 p
      have h2 := hdf.1.1 p
      by_cases hp : p ∈ μ.support
      · have hp1 : p ∈ (antiDiagFinsupp hI hJ).support := hsupp_eq.symm ▸ hp
        have pos1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp1)
        have pos2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        omega
      · have hp1 : p ∉ (antiDiagFinsupp hI hJ).support := hsupp_eq.symm ▸ hp
        rw [Finsupp.notMem_support_iff.mp hp1, Finsupp.notMem_support_iff.mp hp]
  rw [← hbij, Finset.card_univ, card_subsetPair]

/-- Helper: every non-`IsDiagFreeMono` exponent vector `μ` is divisible by the leading monomial of
some degree-2 generator in `perm2x2GenSet ∪ unacceptableGenSet` (and symmetrically in
`det2x2GenSet ∪ unacceptableGenSet`) under any diagonal monomial order `ord`. -/
private theorem exists_gen_lm_le_of_not_diagFree (F : Type*) [Field F] {n : ℕ}
    {ord : MonomOrder (Fin n × Fin n)} (hdiag : IsDiagonalOrder ord)
    {μ : (Fin n × Fin n) →₀ ℕ} (hnot : ¬ IsDiagFreeMono μ) :
    (∃ g ∈ perm2x2GenSet F n ∪ unacceptableGenSet F n, ∃ hg : g ≠ 0,
      leadingMonomial ord g hg ≤ μ) ∧
    (∃ g ∈ det2x2GenSet F n ∪ unacceptableGenSet F n, ∃ hg : g ≠ 0,
      leadingMonomial ord g hg ≤ μ) := by
  classical
  have hX : ∀ p q : Fin n × Fin n,
      (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F) =
        MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := fun p q => by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hlm_unacc : ∀ p q : Fin n × Fin n,
      ∃ hg : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F) ≠ 0,
        leadingMonomial ord (MvPolynomial.X p * MvPolynomial.X q) hg =
          Finsupp.single p 1 + Finsupp.single q 1 := by
    intro p q
    have hnz : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F) ≠ 0 := by
      rw [hX]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
    refine ⟨hnz, leadingMonomial_eq_of_max ord hnz ?_ ?_⟩
    · rw [hX, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ite_pos rfl]; exact one_ne_zero
    · intro ν hν; rw [hX] at hν
      have hEq : ν = Finsupp.single p 1 + Finsupp.single q 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)
      rw [hEq]; exact ord.le_refl' _
  by_cases hacc : IsAcceptableMono μ
  · -- Acceptable but not anti-diagonal: find `p, q ∈ μ.support` with `p.1 < q.1 ∧ p.2 < q.2`.
    have hex : ∃ p ∈ μ.support, ∃ q ∈ μ.support, p.1 < q.1 ∧ p.2 < q.2 := by
      by_contra hall; push Not at hall
      apply hnot
      refine ⟨hacc, fun p hp q hq h1 => ?_⟩
      have hne : p ≠ q := fun h => ne_of_lt h1 (congrArg Prod.fst h)
      have hcol := (hacc.2 p hp q hq hne).2
      have hle := hall p hp q hq h1
      exact lt_of_le_of_ne hle hcol.symm
    rcases hex with ⟨p, hp, q, hq, h1, h2⟩
    have hle_pq : Finsupp.single p 1 + Finsupp.single q 1 ≤ μ := by
      intro r
      rw [Finsupp.add_apply]
      have hp1 : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hq1 : 1 ≤ μ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      have hpq : p ≠ q := fun h => ne_of_lt h1 (congrArg Prod.fst h)
      by_cases hrp : r = p
      · subst hrp; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq]; omega
      · by_cases hrq : r = q
        · subst hrq; rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq]; omega
    have hne_pair : Finsupp.single (p.1, q.2) (1 : ℕ) + Finsupp.single (q.1, p.2) 1 ≠
        Finsupp.single p 1 + Finsupp.single q 1 := by
      intro h
      have hval := congrArg (fun f : (Fin n × Fin n) →₀ ℕ => f p) h
      have hne1 : p ≠ (p.1, q.2) := fun he => by have := congrArg Prod.snd he; exact ne_of_lt h2 this
      have hne2 : p ≠ (q.1, p.2) := fun he => by have := congrArg Prod.fst he; exact ne_of_lt h1 this
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne1,
        Finsupp.single_eq_of_ne hne2] at hval
      omega
    have hlt_diag : ord.lt (Finsupp.single (p.1, q.2) 1 + Finsupp.single (q.1, p.2) 1)
        (Finsupp.single p 1 + Finsupp.single q 1) := by
      simpa [Prod.mk.eta] using hdiag h1 h2
    constructor
    · let g := perm2x2 F p.1 q.1 p.2 q.2
      have hcoeff_main : g.coeff (Finsupp.single p 1 + Finsupp.single q 1) = 1 := by
        simp only [g, perm2x2, Prod.mk.eta, coeff_add', hX, MvPolynomial.coeff_monomial,
          ite_true, ite_neg hne_pair, add_zero]
      have hg : g ≠ 0 := fun h0 => one_ne_zero (hcoeff_main.symm.trans (by rw [h0, coeff_zero']))
      have hlm : leadingMonomial ord g hg = Finsupp.single p 1 + Finsupp.single q 1 := by
        refine leadingMonomial_eq_of_max ord hg
          (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_main]; exact one_ne_zero)) ?_
        intro ν hν
        rw [show g = MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 +
            MvPolynomial.monomial (Finsupp.single (p.1, q.2) 1 + Finsupp.single (q.1, p.2) 1) 1 by
          simp [g, perm2x2, Prod.mk.eta, hX]] at hν
        rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with hA | hB
        · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hA)]
          exact ord.le_refl' _
        · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hB)]
          exact ord.le_of_lt' hlt_diag
      exact ⟨g, Or.inl ⟨p.1, q.1, p.2, q.2, h1, h2, rfl⟩, hg, hlm ▸ hle_pq⟩
    · let g := det2x2 F p.1 q.1 p.2 q.2
      have hcoeff_main : g.coeff (Finsupp.single p 1 + Finsupp.single q 1) = 1 := by
        simp only [g, det2x2, Prod.mk.eta, coeff_sub', hX, MvPolynomial.coeff_monomial,
          ite_true, ite_neg hne_pair, sub_zero]
      have hg : g ≠ 0 := fun h0 => one_ne_zero (hcoeff_main.symm.trans (by rw [h0, coeff_zero']))
      have hlm : leadingMonomial ord g hg = Finsupp.single p 1 + Finsupp.single q 1 := by
        refine leadingMonomial_eq_of_max ord hg
          (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_main]; exact one_ne_zero)) ?_
        intro ν hν
        rw [show g = MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 +
            MvPolynomial.monomial (Finsupp.single (p.1, q.2) 1 + Finsupp.single (q.1, p.2) 1) (-1) by
          simp [g, det2x2, Prod.mk.eta, hX, sub_eq_add_neg]] at hν
        rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with hA | hB
        · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hA)]
          exact ord.le_refl' _
        · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hB)]
          exact ord.le_of_lt' hlt_diag
      exact ⟨g, Or.inl ⟨p.1, q.1, p.2, q.2, h1, h2, rfl⟩, hg, hlm ▸ hle_pq⟩
  · -- Unacceptable monomial: divisible by some `X p * X q ∈ unacceptableGenSet F n`.
    have hcases : (∃ p : Fin n × Fin n, 2 ≤ μ p) ∨
        (∃ p ∈ μ.support, ∃ q ∈ μ.support, p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)) := by
      by_contra h; push Not at h; apply hacc
      exact ⟨fun p => by have := h.1 p; omega, fun p hp q hq hpq => h.2 p hp q hq hpq⟩
    have hunacc : ∃ g ∈ unacceptableGenSet F n, ∃ hg : g ≠ 0, leadingMonomial ord g hg ≤ μ := by
      rcases hcases with ⟨p, hp⟩ | ⟨p, hp, q, hq, hpq, hrc⟩
      · obtain ⟨hg, hlm⟩ := hlm_unacc p p
        refine ⟨MvPolynomial.X p * MvPolynomial.X p, ⟨p, p, Or.inl rfl, rfl⟩, hg, ?_⟩
        rw [hlm]; intro r; rw [Finsupp.add_apply]
        by_cases hr : r = p
        · subst hr; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hr]
      · obtain ⟨hg, hlm⟩ := hlm_unacc p q
        refine ⟨MvPolynomial.X p * MvPolynomial.X q, ⟨p, q, hrc, rfl⟩, hg, ?_⟩
        rw [hlm]; intro r; rw [Finsupp.add_apply]
        have hp1 : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hq1 : 1 ≤ μ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
        by_cases hrp : r = p
        · subst hrp; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq]; omega
        · by_cases hrq : r = q
          · subst hrq; rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq]; omega
    rcases hunacc with ⟨g, hgU, hg, hle⟩
    exact ⟨⟨g, Or.inr hgU, hg, hle⟩, ⟨g, Or.inr hgU, hg, hle⟩⟩

/-- **Universal Buchberger-Free Macaulay Cardinality Squeeze (`Theorem 5.3` Engine):**
For either `detPoly F n` (with `G = perm2x2GenSet ∪ unacceptableGenSet`) or `permPoly F n` (with
`G = det2x2GenSet ∪ unacceptableGenSet`), every diagonal monomial order `ord` makes `G` a Gröbner
basis of `apolarIdeal f` over every `[Field F]`. -/
private theorem diagonal_groebner_of_hilbert (F : Type*) [Field F] {n : ℕ}
    {ord : MonomOrder (Fin n × Fin n)}
    {f : MvPolynomial (Fin n × Fin n) F} (hf_hom : f.IsHomogeneous n)
    (hhf : ∀ k : ℕ, hilbertFunc F f k = (n.choose k) ^ 2)
    {G : Set (MvPolynomial (Fin n × Fin n) F)}
    (hG_sub : G ⊆ (apolarIdeal f : Set (MvPolynomial (Fin n × Fin n) F)))
    (hG_hom : ∀ g ∈ G, g.IsHomogeneous 2)
    (hG_div : ∀ μ : (Fin n × Fin n) →₀ ℕ, ¬ IsDiagFreeMono μ →
      ∃ g ∈ G, ∃ hg : g ≠ 0, leadingMonomial ord g hg ≤ μ) :
    IsGroebnerBasis ord (apolarIdeal f) G := by
  classical
  refine ⟨hG_sub, fun p hp hp0 => ?_⟩
  -- Step 1: Pass from arbitrary `p ∈ apolarIdeal f` to its leading homogeneous component `h`.
  let μ₀ := leadingMonomial ord p hp0
  let k := μ₀.degree
  let h := MvPolynomial.homogeneousComponent k p
  have hh_hom : h.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k p
  have hh_ann : h ∈ apolarIdeal f :=
    (mem_apolarIdeal_iff_homogeneousComponent hf_hom p).mp hp k
  have hμ₀_h : μ₀ ∈ h.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent, ite_pos rfl]
    exact MvPolynomial.mem_support_iff.mp (leadingMonomial_mem_support ord hp0)
  have hh0 : h ≠ 0 := MvPolynomial.support_nonempty.mp ⟨μ₀, hμ₀_h⟩
  have hlm_h : leadingMonomial ord h hh0 = μ₀ := by
    refine leadingMonomial_eq_of_max ord hh0 hμ₀_h fun ν hν => ?_
    have hνp : ν ∈ p.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hν
      split_ifs at hν
      · exact MvPolynomial.mem_support_iff.mpr hν
      · exact absurd rfl hν
    exact le_leadingMonomial ord hp0 hνp
  -- Step 2: Show `¬ IsDiagFreeMono μ₀` via exact Macaulay cardinality squeeze in degree `k`.
  have hnot_df : ¬ IsDiagFreeMono μ₀ := by
    intro hdf0
    let All := degreeMonomials (Fin n × Fin n) k
    let Std := All.filter (fun μ => @Decidable.decide (IsDiagFreeMono μ) (Classical.propDecidable _))
    let Div := All.filter (fun μ => ¬ @Decidable.decide (IsDiagFreeMono μ) (Classical.propDecidable _))
    have hpart : Std.card + Div.card = All.card := Finset.card_filter_add_card_filter_not _
    have hStd_card : Std.card = (n.choose k) ^ 2 := card_diagFreeMonomials n k
    let V : Submodule F (MvPolynomial (Fin n × Fin n) F) :=
      Submodule.map (MvPolynomial.homogeneousSubmodule (Fin n × Fin n) F k).subtype (annHomog F k f)
    have hV_fin : Module.Finite F V := by
      have : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin n × Fin n) F k) :=
        finite_homogeneousSubmodule (Fin n × Fin n) F k
      exact Module.Finite.map _ _
    have hV_dim : Module.finrank F V = Div.card := by
      have h1 := finrank_annHomog_add_hilbertFunc F f k
      rw [← Submodule.finrank_map_subtype_eq _ (annHomog F k f), hhf k] at h1
      change Module.finrank F V + (n.choose k) ^ 2 = All.card at h1
      omega
    have hμ₀_not_Div : μ₀ ∉ Div := by
      rw [Finset.mem_filter]; intro hmem; exact hmem.2 (by simp [hdf0])
    let L := insert μ₀ Div
    have hL_real : ∀ μ ∈ L, ∃ q ∈ V, ∃ hq : q ≠ 0, leadingMonomial ord q hq = μ := by
      intro μ hμ
      rcases Finset.mem_insert.mp hμ with rfl | hμD
      · refine ⟨h, ⟨⟨h, (MvPolynomial.mem_homogeneousSubmodule k h).mpr hh_hom⟩,
          mem_apolarIdeal.mp hh_ann, rfl⟩, hh0, hlm_h⟩
      · rw [Finset.mem_filter] at hμD
        have hdegμ : μ.degree = k := mem_degreeMonomials.mp hμD.1
        have hnotμ : ¬ IsDiagFreeMono μ := fun hdf => hμD.2 (by simp [hdf])
        obtain ⟨g, hgG, hg0, hle⟩ := hG_div μ hnotμ
        let α := μ - leadingMonomial ord g hg0
        obtain ⟨hmul, hlm_mul⟩ := leadingMonomial_monomial_mul ord α hg0
        have hadd : α + leadingMonomial ord g hg0 = μ := tsub_add_cancel_of_le hle
        have hlm_g_deg : (leadingMonomial ord g hg0).degree = 2 :=
          (weight_one_eq_degree _).symm.trans
            (hG_hom g hgG (MvPolynomial.mem_support_iff.mp (leadingMonomial_mem_support ord hg0)))
        have hα_deg : α.degree + 2 = k := by
          have := congrArg Finsupp.degree hadd
          rw [finsupp_degree_add, hlm_g_deg, hdegμ] at this
          exact this
        have hq_hom : (MvPolynomial.monomial α (1 : F) * g).IsHomogeneous k := by
          rw [← hα_deg]
          exact (isHomogeneous_monomial_degree α (1 : F)).mul (hG_hom g hgG)
        have hq_ann : MvPolynomial.monomial α (1 : F) * g ∈ apolarIdeal f :=
          (apolarIdeal f).mul_mem_left _ (hG_sub hgG)
        exact ⟨MvPolynomial.monomial α (1 : F) * g,
          ⟨⟨_, (MvPolynomial.mem_homogeneousSubmodule k _).mpr hq_hom⟩, mem_apolarIdeal.mp hq_ann, rfl⟩,
          hmul, hlm_mul.trans hadd⟩
    have hcard_le := @card_leadingMonomials_le_finrank _ _ _ ord V hV_fin L hL_real
    rw [Finset.card_insert_of_notMem hμ₀_not_Div, hV_dim] at hcard_le
    omega
  exact hG_div μ₀ hnot_df

/-- **Theorem 5.3 (Shafiei 2015, Determinant Universal Diagonal Gröbner Basis, arbitrary `[Field F]`):**
For every `[Field F]`, every `n : ℕ`, and **every** diagonal monomial order `ord`, the degree-2
generators `perm2x2GenSet F n ∪ unacceptableGenSet F n` (`P_D ∪ U_D`) form a Gröbner basis of
`apolarIdeal (detPoly F n)`. -/
theorem thm5_3_det_diagonal_groebner (F : Type*) [Field F] (n : ℕ)
    {ord : MonomOrder (Fin n × Fin n)} (hdiag : IsDiagonalOrder ord) :
    IsGroebnerBasis ord (apolarIdeal (detPoly F n))
      (perm2x2GenSet F n ∪ unacceptableGenSet F n) := by
  have hXhom : ∀ p q : Fin n × Fin n,
      (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F).IsHomogeneous 2 :=
    fun p q => by simpa using (MvPolynomial.isHomogeneous_X F p).mul (MvPolynomial.isHomogeneous_X F q)
  refine diagonal_groebner_of_hilbert F (detPoly_isHomogeneous F n)
    (hilbertFunc_detPoly F n) ?_ ?_ (fun μ hnot => (exists_gen_lm_le_of_not_diagFree F hdiag hnot).1)
  · intro g hg; exact idealPDUD_le_apolarIdeal_detPoly F n (Ideal.subset_span hg)
  · rintro g (⟨i, k, j, l, _, _, rfl⟩ | ⟨p, q, _, rfl⟩)
    · exact (hXhom (i, j) (k, l)).add (hXhom (i, l) (k, j))
    · exact hXhom p q

/-- **Theorem 5.3 (Permanent Dual, Universal Diagonal Gröbner Basis, arbitrary `[Field F]`):**
For every `[Field F]`, every `n : ℕ`, and **every** diagonal monomial order `ord`, the degree-2
generators `det2x2GenSet F n ∪ unacceptableGenSet F n` (`M_D ∪ U_D`) form a Gröbner basis of
`apolarIdeal (permPoly F n)`. -/
theorem thm5_3_perm_diagonal_groebner (F : Type*) [Field F] (n : ℕ)
    {ord : MonomOrder (Fin n × Fin n)} (hdiag : IsDiagonalOrder ord) :
    IsGroebnerBasis ord (apolarIdeal (permPoly F n))
      (det2x2GenSet F n ∪ unacceptableGenSet F n) := by
  have hXhom : ∀ p q : Fin n × Fin n,
      (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F).IsHomogeneous 2 :=
    fun p q => by simpa using (MvPolynomial.isHomogeneous_X F p).mul (MvPolynomial.isHomogeneous_X F q)
  refine diagonal_groebner_of_hilbert F (Shafiei12ApolarIdealCore.permPoly_isHomogeneous F n)
    (hilbertFunc_permPoly F n) ?_ ?_ (fun μ hnot => (exists_gen_lm_le_of_not_diagFree F hdiag hnot).2)
  · intro g hg; exact idealMDUD_le_apolarIdeal_permPoly F n (Ideal.subset_span hg)
  · rintro g (⟨i, k, j, l, _, _, rfl⟩ | ⟨p, q, _, rfl⟩)
    · exact (hXhom (i, j) (k, l)).sub (hXhom (i, l) (k, j))
    · exact hXhom p q

/-- Helper: every element of `idealUD F n` has `0` coefficient on every acceptable monomial of
degree `n` (in particular, `contract g (permPoly F n) = 0`, and for a single permutation `σ`,
`g.coeff (permFinsupp σ) = 0`). -/
private theorem coeff_eq_zero_of_mem_idealUD_of_acceptable (F : Type*) [Field F] {n : ℕ}
    {g : MvPolynomial (Fin n × Fin n) F} (hg : g ∈ idealUD F n)
    {μ : (Fin n × Fin n) →₀ ℕ} (hacc : IsAcceptableMono μ) :
    g.coeff μ = 0 := by
  have hsub : ∀ p ∈ idealUD F n, ∀ ν : (Fin n × Fin n) →₀ ℕ, IsAcceptableMono ν → p.coeff ν = 0 := by
    intro p hp
    refine Submodule.span_induction (p := fun p _ => ∀ ν, IsAcceptableMono ν → p.coeff ν = 0)
      ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨u, v, hrc, rfl⟩ ν hν
      have hX : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin n × Fin n) F) =
          MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, MvPolynomial.coeff_monomial]
      refine ite_neg fun hEq => ?_
      by_cases huv : u = v
      · have h2 := hν.1 u
        rw [← hEq, huv, Finsupp.add_apply, Finsupp.single_eq_same] at h2; omega
      · have hu : u ∈ ν.support := Finsupp.mem_support_iff.mpr (by
          rw [← hEq, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
        have hv : v ∈ ν.support := Finsupp.mem_support_iff.mpr (by
          rw [← hEq, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
        have hdisj := hν.2 u hu v hv huv
        rcases hrc with h | h
        · exact hdisj.1 h
        · exact hdisj.2 h
    · intro ν _; exact coeff_zero' ν
    · intro p q _ _ ihp ihq ν hν; rw [coeff_add', ihp ν hν, ihq ν hν, add_zero]
    · intro r p _ ihp ν hν
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = ν := by simpa using hab
      have hacc2 : IsAcceptableMono ab.2 := by
        have hle : ab.2 ≤ ν := hsum ▸ le_add_self
        refine ⟨fun x => (hle x).trans (hν.1 x), fun x hx y hy hxy => ?_⟩
        have hx' : x ∈ ν.support := Finsupp.mem_support_iff.mpr (by
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx); have := hle x; omega)
        have hy' : y ∈ ν.support := Finsupp.mem_support_iff.mpr (by
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy); have := hle y; omega)
        exact hν.2 x hx' y hy' hxy
      rw [ihp ab.2 hacc2, mul_zero]
  exact hsub g hg μ hacc

/-- **Erratum `[SH12-E5]` S-Polynomial Witness (`n = 3`, Shared Top-Left Entry):**
For `F = P_{01,01}` and `G = P_{02,02}` in `Fin 3 × Fin 3`, their S-polynomial
`S(F, G) = X(2,2)*F - X(1,1)*G` does **not** belong to `idealUD F 3` (refuting the printed claim
that all S-polynomials land in `(U_D)`), and instead reduces to `0` in two steps via `P_D`:
`S(F, G) = X(1,0) * P_{02,12} - X(0,2) * P_{12,01}`. -/
theorem erratum_E5_Spoly_not_in_idealUD (F : Type*) [Field F] :
    let spoly : MvPolynomial (Fin 3 × Fin 3) F :=
      MvPolynomial.X ((2 : Fin 3), (2 : Fin 3)) * perm2x2 F (0 : Fin 3) 1 0 1 -
      MvPolynomial.X ((1 : Fin 3), (1 : Fin 3)) * perm2x2 F (0 : Fin 3) 2 0 2
    spoly ∉ idealUD F 3 ∧
    spoly = MvPolynomial.X ((1 : Fin 3), (0 : Fin 3)) * perm2x2 F (0 : Fin 3) 2 1 2 -
      MvPolynomial.X ((0 : Fin 3), (2 : Fin 3)) * perm2x2 F (1 : Fin 3) 2 0 1 := by
  intro spoly
  have hred : spoly = MvPolynomial.X ((1 : Fin 3), (0 : Fin 3)) * perm2x2 F (0 : Fin 3) 2 1 2 -
      MvPolynomial.X ((0 : Fin 3), (2 : Fin 3)) * perm2x2 F (1 : Fin 3) 2 0 1 := by
    dsimp only [spoly]; unfold perm2x2; ring
  refine ⟨?_, hred⟩
  intro hmem
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ_acc : IsAcceptableMono (permFinsupp σ) := by
    refine ⟨fun p => by rw [permFinsupp_apply]; split_ifs <;> omega, fun p hp q hq hpq => ?_⟩
    have h1 := (mem_support_permFinsupp σ p).mp hp
    have h2 := (mem_support_permFinsupp σ q).mp hq
    exact ⟨fun hr => hpq (Prod.ext hr (h1.trans (hr ▸ h2.symm))),
      fun hc => hpq (Prod.ext (σ.injective (h1.symm.trans (hc.trans h2))) hc)⟩
  have h0 := coeff_eq_zero_of_mem_idealUD_of_acceptable F hmem hσ_acc
  have hsw2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hfs1 : permFinsupp σ =
      Finsupp.single ((2 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (0, 1) 1 +
        Finsupp.single (1, 0) 1 := by
    ext p; rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> simp [permFinsupp_apply, hsw2, σ]
  have hexp : spoly =
      MvPolynomial.monomial (Finsupp.single ((2 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (0, 1) 1 +
        Finsupp.single (1, 0) 1) 1 -
      MvPolynomial.monomial (Finsupp.single ((1 : Fin 3), (1 : Fin 3)) 1 + Finsupp.single (0, 2) 1 +
        Finsupp.single (2, 0) 1) 1 := by
    have hX3 : ∀ a b c : Fin 3 × Fin 3,
        (MvPolynomial.X a * (MvPolynomial.X b * MvPolynomial.X c) : MvPolynomial (Fin 3 × Fin 3) F) =
          MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1 :=
      fun a b c => by simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc]
    have hs : spoly = MvPolynomial.X ((2 : Fin 3), (2 : Fin 3)) * (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) -
        MvPolynomial.X ((1 : Fin 3), (1 : Fin 3)) * (MvPolynomial.X (0, 2) * MvPolynomial.X (2, 0)) := by
      dsimp only [spoly]; unfold perm2x2; ring
    rw [hs, hX3, hX3]
  have hne : Finsupp.single ((1 : Fin 3), (1 : Fin 3)) (1 : ℕ) + Finsupp.single (0, 2) 1 +
      Finsupp.single (2, 0) 1 ≠
      Finsupp.single ((2 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (0, 1) 1 +
        Finsupp.single (1, 0) 1 := by
    intro h; have := congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (1, 1)) h; simp at this
  rw [hexp, hfs1, coeff_sub', MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    ite_pos rfl, ite_neg hne, sub_zero] at h0
  exact one_ne_zero h0

/-- **Erratum `[SH12-P2-1]` Omitted Top-Left/Bottom-Right Overlap S-Polynomial Witness (`n = 3`):**
For `F = P_{12,12}` and `G = P_{01,01}` overlapping at `(1, 1)` (top-left of `F` = bottom-right of
`G`), `S(F, G) = X(0,0)*F - X(2,2)*G ∉ idealUD F 3`, and reduces in two steps via `P_D`:
`S(F, G) = X(2,1) * P_{01,02} - X(1,0) * P_{02,12}`. -/
theorem erratum_P2_1_topLeft_botRight_overlap (F : Type*) [Field F] :
    let spoly : MvPolynomial (Fin 3 × Fin 3) F :=
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) * perm2x2 F (1 : Fin 3) 2 1 2 -
      MvPolynomial.X ((2 : Fin 3), (2 : Fin 3)) * perm2x2 F (0 : Fin 3) 1 0 1
    spoly ∉ idealUD F 3 ∧
    spoly = MvPolynomial.X ((2 : Fin 3), (1 : Fin 3)) * perm2x2 F (0 : Fin 3) 1 0 2 -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 3)) * perm2x2 F (0 : Fin 3) 2 1 2 := by
  intro spoly
  have hred : spoly = MvPolynomial.X ((2 : Fin 3), (1 : Fin 3)) * perm2x2 F (0 : Fin 3) 1 0 2 -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 3)) * perm2x2 F (0 : Fin 3) 2 1 2 := by
    dsimp only [spoly]; unfold perm2x2; ring
  refine ⟨?_, hred⟩
  intro hmem
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ_acc : IsAcceptableMono (permFinsupp σ) := by
    refine ⟨fun p => by rw [permFinsupp_apply]; split_ifs <;> omega, fun p hp q hq hpq => ?_⟩
    have h1 := (mem_support_permFinsupp σ p).mp hp
    have h2 := (mem_support_permFinsupp σ q).mp hq
    exact ⟨fun hr => hpq (Prod.ext hr (h1.trans (hr ▸ h2.symm))),
      fun hc => hpq (Prod.ext (σ.injective (h1.symm.trans (hc.trans h2))) hc)⟩
  have h0 := coeff_eq_zero_of_mem_idealUD_of_acceptable F hmem hσ_acc
  have hsw0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hfs1 : permFinsupp σ =
      Finsupp.single ((0 : Fin 3), (0 : Fin 3)) 1 + Finsupp.single (1, 2) 1 +
        Finsupp.single (2, 1) 1 := by
    ext p; rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> simp [permFinsupp_apply, hsw0, σ]
  have hexp : spoly =
      MvPolynomial.monomial (Finsupp.single ((0 : Fin 3), (0 : Fin 3)) 1 + Finsupp.single (1, 2) 1 +
        Finsupp.single (2, 1) 1) 1 -
      MvPolynomial.monomial (Finsupp.single ((2 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (0, 1) 1 +
        Finsupp.single (1, 0) 1) 1 := by
    have hX3 : ∀ a b c : Fin 3 × Fin 3,
        (MvPolynomial.X a * (MvPolynomial.X b * MvPolynomial.X c) : MvPolynomial (Fin 3 × Fin 3) F) =
          MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1 :=
      fun a b c => by simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc]
    have hs : spoly = MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) * (MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1)) -
        MvPolynomial.X ((2 : Fin 3), (2 : Fin 3)) * (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) := by
      dsimp only [spoly]; unfold perm2x2; ring
    rw [hs, hX3, hX3]
  have hne : Finsupp.single ((2 : Fin 3), (2 : Fin 3)) (1 : ℕ) + Finsupp.single (0, 1) 1 +
      Finsupp.single (1, 0) 1 ≠
      Finsupp.single ((0 : Fin 3), (0 : Fin 3)) 1 + Finsupp.single (1, 2) 1 +
        Finsupp.single (2, 1) 1 := by
    intro h; have := congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 0)) h; simp at this
  rw [hexp, hfs1, coeff_sub', MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    ite_pos rfl, ite_neg hne, sub_zero] at h0
  exact one_ne_zero h0

/-! ## Section 2: Zero-Black-Box Border Waring Rank, Exact Waring Rank, and Depth-3 Circuit Lower
Bounds (`DGIJL24LocalBorderWaringCore` + `Depth3HomogeneousCircuitAndPDCore`) -/

/-- Canonical equivalence indexing strictly upper-triangular entries `UpperIdx m` by
`Fin (m.choose 2)`. -/
noncomputable def upperIdxFinEquiv (m : ℕ) : UpperIdx m ≃ Fin (m.choose 2) :=
  Fintype.equivFinOfCardEq (card_upperIdx m)

/-- Canonical equivalence indexing full upper-triangular entries `UpperLeIdx m` by
`Fin (Fintype.card (UpperLeIdx m))`. -/
noncomputable def upperLeIdxFinEquiv (m : ℕ) :
    UpperLeIdx m ≃ Fin (Fintype.card (UpperLeIdx m)) :=
  Fintype.equivFin (UpperLeIdx m)

/-- `Fin (n * n)`-indexed generic `n × n` determinant polynomial. -/
noncomputable def detPolyFin (F : Type) [Field F] (n : ℕ) : MvPolynomial (Fin (n * n)) F :=
  MvPolynomial.rename finProdFinEquiv (detPoly F n)

/-- `Fin (n * n)`-indexed generic `n × n` permanent polynomial. -/
noncomputable def permPolyFin (F : Type) [Field F] (n : ℕ) : MvPolynomial (Fin (n * n)) F :=
  MvPolynomial.rename finProdFinEquiv (permPoly F n)

/-- `Fin ((2 * n).choose 2)`-indexed generic `2n × 2n` skew-symmetric Pfaffian polynomial. -/
noncomputable def pfaffianPolyFin (F : Type) [Field F] (n : ℕ) :
    MvPolynomial (Fin ((2 * n).choose 2)) F :=
  MvPolynomial.rename (upperIdxFinEquiv (2 * n)) (pfaffianPoly F n)

/-- `Fin ((2 * n).choose 2)`-indexed generic zero-diagonal `2n × 2n` symmetric Hafnian polynomial. -/
noncomputable def hafnianPolyFin (F : Type) [Field F] (n : ℕ) :
    MvPolynomial (Fin ((2 * n).choose 2)) F :=
  MvPolynomial.rename (upperIdxFinEquiv (2 * n)) (hafnianPoly F n)

/-- `Fin (Fintype.card (UpperLeIdx (2 * n)))`-indexed full symmetric `2n × 2n` Hafnian polynomial. -/
noncomputable def hafnianFullSymmPolyFin (F : Type) [Field F] (n : ℕ) :
    MvPolynomial (Fin (Fintype.card (UpperLeIdx (2 * n)))) F :=
  MvPolynomial.rename (upperLeIdxFinEquiv (2 * n)) (hafnianFullSymmPoly F n)

/-- Exact `k`-th partial derivative space dimension of `detPolyFin F n` over every `[Field F]`. -/
theorem pdDimEq_detPolyFin (F : Type) [Field F] (n k : ℕ) :
    pdDimEq F k (detPolyFin F n) = (n.choose k) ^ 2 := by
  rw [detPolyFin, ← hilbertFunc_eq_pdDimEq_of_multilinear k
      (isMultilinear_rename finProdFinEquiv (detPoly_isMultilinear F n)),
    hilbertFunc_rename finProdFinEquiv, hilbertFunc_detPoly]

/-- Exact `k`-th partial derivative space dimension of `permPolyFin F n` over every `[Field F]`. -/
theorem pdDimEq_permPolyFin (F : Type) [Field F] (n k : ℕ) :
    pdDimEq F k (permPolyFin F n) = (n.choose k) ^ 2 := by
  rw [permPolyFin, ← hilbertFunc_eq_pdDimEq_of_multilinear k
      (isMultilinear_rename finProdFinEquiv (permPoly_isMultilinear F n)),
    hilbertFunc_rename finProdFinEquiv, hilbertFunc_permPoly]

/-- Exact `k`-th partial derivative space dimension of `pfaffianPolyFin F n` over every `[Field F]`. -/
theorem pdDimEq_pfaffianPolyFin (F : Type) [Field F] (n k : ℕ) :
    pdDimEq F k (pfaffianPolyFin F n) = (2 * n).choose (2 * k) := by
  rw [pfaffianPolyFin, ← hilbertFunc_eq_pdDimEq_of_multilinear k
      (isMultilinear_rename (upperIdxFinEquiv (2 * n)) (pfaffianPoly_isMultilinear F n)),
    hilbertFunc_rename (upperIdxFinEquiv (2 * n)), hilbertFunc_pfaffianPoly]

/-- Exact `k`-th partial derivative space dimension of `hafnianPolyFin F n` over every `[Field F]`. -/
theorem pdDimEq_hafnianPolyFin (F : Type) [Field F] (n k : ℕ) :
    pdDimEq F k (hafnianPolyFin F n) = (2 * n).choose (2 * k) := by
  rw [hafnianPolyFin, ← hilbertFunc_eq_pdDimEq_of_multilinear k
      (isMultilinear_rename (upperIdxFinEquiv (2 * n)) (hafnianPoly_isMultilinear F n)),
    hilbertFunc_rename (upperIdxFinEquiv (2 * n)), hilbertFunc_hafnianPoly]

/-- Exact `k`-th partial derivative space dimension of `hafnianFullSymmPolyFin F n` over every
`[Field F]`. -/
theorem pdDimEq_hafnianFullSymmPolyFin (F : Type) [Field F] (n k : ℕ) :
    pdDimEq F k (hafnianFullSymmPolyFin F n) = (2 * n).choose (2 * k) := by
  rw [hafnianFullSymmPolyFin, ← hilbertFunc_eq_pdDimEq_of_multilinear k
      (isMultilinear_rename (upperLeIdxFinEquiv (2 * n)) (hafnianFullSymmPoly_isMultilinear F n)),
    hilbertFunc_rename (upperLeIdxFinEquiv (2 * n)),
    (thm4_14_apolarIdeal_hafnianFullSymmPoly F n).2.1]

/-- **Zero-Black-Box Border & Waring Rank Lower Bounds for `det_n` (arbitrary `[Field F]`):**
For every `n`, `k`, and `r`, every weighted border, raw unweighted border (`1 ≤ n`), weighted
Waring (`1 ≤ n`), or unweighted Waring (`1 ≤ n`) decomposition of `detPolyFin F n` uses at least
`(n.choose k) ^ 2` summands (maximizing at `k = n / 2`). -/
theorem detPolyFin_rank_lower_bounds (F : Type) [Field F] {n r : ℕ} (k : ℕ) :
    (HasWeightedBorderRankLe F (n * n) n (detPolyFin F n) r → (n.choose k) ^ 2 ≤ r) ∧
    (1 ≤ n → HasRawUnweightedBorderRankLe F (n * n) n (detPolyFin F n) r → (n.choose k) ^ 2 ≤ r) ∧
    (1 ≤ n → HasWeightedWaringRankLe (n * n) n (detPolyFin F n) r → (n.choose k) ^ 2 ≤ r) ∧
    (1 ≤ n → HasWaringRankLe (n * n) n (detPolyFin F n) r → (n.choose k) ^ 2 ≤ r) := by
  have h1 : HasWeightedBorderRankLe F (n * n) n (detPolyFin F n) r → (n.choose k) ^ 2 ≤ r := by
    intro h; rw [← pdDimEq_detPolyFin F n k]; exact pdDimEq_le_of_borderRank h
  refine ⟨h1, fun hn h => h1 (hasWeightedBorderRankLe_of_rawUnweighted (by nlinarith) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (by nlinarith) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (by nlinarith) hn
      (hasWeightedWaringRankLe_of_hasWaringRankLe h))⟩

/-- **Zero-Black-Box Border & Waring Rank Lower Bounds for `perm_n` (arbitrary `[Field F]`):**
Every weighted border, raw unweighted border (`1 ≤ n`), weighted Waring (`1 ≤ n`), or unweighted
Waring (`1 ≤ n`) decomposition of `permPolyFin F n` uses at least `(n.choose k) ^ 2` summands. -/
theorem permPolyFin_rank_lower_bounds (F : Type) [Field F] {n r : ℕ} (k : ℕ) :
    (HasWeightedBorderRankLe F (n * n) n (permPolyFin F n) r → (n.choose k) ^ 2 ≤ r) ∧
    (1 ≤ n → HasRawUnweightedBorderRankLe F (n * n) n (permPolyFin F n) r → (n.choose k) ^ 2 ≤ r) ∧
    (1 ≤ n → HasWeightedWaringRankLe (n * n) n (permPolyFin F n) r → (n.choose k) ^ 2 ≤ r) ∧
    (1 ≤ n → HasWaringRankLe (n * n) n (permPolyFin F n) r → (n.choose k) ^ 2 ≤ r) := by
  have h1 : HasWeightedBorderRankLe F (n * n) n (permPolyFin F n) r → (n.choose k) ^ 2 ≤ r := by
    intro h; rw [← pdDimEq_permPolyFin F n k]; exact pdDimEq_le_of_borderRank h
  refine ⟨h1, fun hn h => h1 (hasWeightedBorderRankLe_of_rawUnweighted (by nlinarith) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (by nlinarith) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (by nlinarith) hn
      (hasWeightedWaringRankLe_of_hasWaringRankLe h))⟩

/-- Helper: `1 ≤ (2 * n).choose 2` whenever `1 ≤ n`. -/
private theorem one_le_choose_two_mul {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (2 * n).choose 2 := by
  have h1 : 2 ≤ 2 * n := by omega
  have h2 := Nat.choose_le_choose 2 h1
  simpa using h2

/-- **Zero-Black-Box Border & Waring Rank Lower Bounds for `Pf_{2n}` (arbitrary `[Field F]`):**
Every weighted border, raw unweighted border (`1 ≤ n`), weighted Waring (`1 ≤ n`), or unweighted
Waring (`1 ≤ n`) decomposition of `pfaffianPolyFin F n` uses at least `(2 * n).choose (2 * k)`
summands (maximizing at `k = n / 2`). -/
theorem pfaffianPolyFin_rank_lower_bounds (F : Type) [Field F] {n r : ℕ} (k : ℕ) :
    (HasWeightedBorderRankLe F ((2 * n).choose 2) n (pfaffianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasRawUnweightedBorderRankLe F ((2 * n).choose 2) n (pfaffianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasWeightedWaringRankLe ((2 * n).choose 2) n (pfaffianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasWaringRankLe ((2 * n).choose 2) n (pfaffianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) := by
  have h1 : HasWeightedBorderRankLe F ((2 * n).choose 2) n (pfaffianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r := by
    intro h; rw [← pdDimEq_pfaffianPolyFin F n k]; exact pdDimEq_le_of_borderRank h
  refine ⟨h1,
    fun hn h => h1 (hasWeightedBorderRankLe_of_rawUnweighted (one_le_choose_two_mul hn) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (one_le_choose_two_mul hn) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (one_le_choose_two_mul hn) hn
      (hasWeightedWaringRankLe_of_hasWaringRankLe h))⟩

/-- **Zero-Black-Box Border & Waring Rank Lower Bounds for `Hf_{2n}` (Zero-Diagonal, arbitrary
`[Field F]`):**
Every weighted border, raw unweighted border (`1 ≤ n`), weighted Waring (`1 ≤ n`), or unweighted
Waring (`1 ≤ n`) decomposition of `hafnianPolyFin F n` uses at least `(2 * n).choose (2 * k)`
summands. -/
theorem hafnianPolyFin_rank_lower_bounds (F : Type) [Field F] {n r : ℕ} (k : ℕ) :
    (HasWeightedBorderRankLe F ((2 * n).choose 2) n (hafnianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasRawUnweightedBorderRankLe F ((2 * n).choose 2) n (hafnianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasWeightedWaringRankLe ((2 * n).choose 2) n (hafnianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasWaringRankLe ((2 * n).choose 2) n (hafnianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r) := by
  have h1 : HasWeightedBorderRankLe F ((2 * n).choose 2) n (hafnianPolyFin F n) r →
      (2 * n).choose (2 * k) ≤ r := by
    intro h; rw [← pdDimEq_hafnianPolyFin F n k]; exact pdDimEq_le_of_borderRank h
  refine ⟨h1,
    fun hn h => h1 (hasWeightedBorderRankLe_of_rawUnweighted (one_le_choose_two_mul hn) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (one_le_choose_two_mul hn) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (one_le_choose_two_mul hn) hn
      (hasWeightedWaringRankLe_of_hasWaringRankLe h))⟩

/-- **Zero-Black-Box Border & Waring Rank Lower Bounds for Full Symmetric `Hf_{2n}`:**
Every weighted border, raw unweighted border (`1 ≤ n`), weighted Waring (`1 ≤ n`), or unweighted
Waring (`1 ≤ n`) decomposition of `hafnianFullSymmPolyFin F n` uses at least
`(2 * n).choose (2 * k)` summands. -/
theorem hafnianFullSymmPolyFin_rank_lower_bounds (F : Type) [Field F] {n r : ℕ} (k : ℕ) :
    (HasWeightedBorderRankLe F (Fintype.card (UpperLeIdx (2 * n))) n
        (hafnianFullSymmPolyFin F n) r → (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasRawUnweightedBorderRankLe F (Fintype.card (UpperLeIdx (2 * n))) n
        (hafnianFullSymmPolyFin F n) r → (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasWeightedWaringRankLe (Fintype.card (UpperLeIdx (2 * n))) n
        (hafnianFullSymmPolyFin F n) r → (2 * n).choose (2 * k) ≤ r) ∧
    (1 ≤ n → HasWaringRankLe (Fintype.card (UpperLeIdx (2 * n))) n
        (hafnianFullSymmPolyFin F n) r → (2 * n).choose (2 * k) ≤ r) := by
  have hcard1 : 1 ≤ n → 1 ≤ Fintype.card (UpperLeIdx (2 * n)) := fun hn => by
    have hle : Fintype.card (UpperIdx (2 * n)) ≤ Fintype.card (UpperLeIdx (2 * n)) :=
      Fintype.card_le_of_injective (upperToLeEmb (2 * n)) (upperToLeEmb (2 * n)).injective
    rw [card_upperIdx] at hle
    exact (one_le_choose_two_mul hn).trans hle
  have h1 : HasWeightedBorderRankLe F (Fintype.card (UpperLeIdx (2 * n))) n
      (hafnianFullSymmPolyFin F n) r → (2 * n).choose (2 * k) ≤ r := by
    intro h; rw [← pdDimEq_hafnianFullSymmPolyFin F n k]; exact pdDimEq_le_of_borderRank h
  refine ⟨h1,
    fun hn h => h1 (hasWeightedBorderRankLe_of_rawUnweighted (hcard1 hn) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (hcard1 hn) hn h),
    fun hn h => h1 (hasWeightedBorderRankLe_of_hasWeightedWaringRankLe (hcard1 hn) hn
      (hasWeightedWaringRankLe_of_hasWaringRankLe h))⟩

/-- **Homogeneous Depth-3 `ΣΠΣ` Circuit Lower Bounds (arbitrary `[Field F]`):**
Via `Depth3HomogeneousCircuitAndPDCore.homogSigmaPiSigma_pdDimEq_le`, every homogeneous depth-3
circuit `C` computing `det_n`, `perm_n`, `Pf_{2n}`, or `Hf_{2n}` satisfies the exact Nisan–Wigderson
partial-derivative lower bound at every order `k`. -/
theorem homogSigmaPiSigma_lower_bounds (F : Type) [Field F] (n k : ℕ) :
    (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = detPolyFin F n →
      (n.choose k) ^ 2 ≤ C.size * n.choose k) ∧
    (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = permPolyFin F n →
      (n.choose k) ^ 2 ≤ C.size * n.choose k) ∧
    (∀ C : HomogSigmaPiSigma F ((2 * n).choose 2) n, C.eval = pfaffianPolyFin F n →
      (2 * n).choose (2 * k) ≤ C.size * n.choose k) ∧
    (∀ C : HomogSigmaPiSigma F ((2 * n).choose 2) n, C.eval = hafnianPolyFin F n →
      (2 * n).choose (2 * k) ≤ C.size * n.choose k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC; rw [← pdDimEq_detPolyFin F n k, ← hC]; exact homogSigmaPiSigma_pdDimEq_le F C k
  · intro C hC; rw [← pdDimEq_permPolyFin F n k, ← hC]; exact homogSigmaPiSigma_pdDimEq_le F C k
  · intro C hC; rw [← pdDimEq_pfaffianPolyFin F n k, ← hC]; exact homogSigmaPiSigma_pdDimEq_le F C k
  · intro C hC; rw [← pdDimEq_hafnianPolyFin F n k, ← hC]; exact homogSigmaPiSigma_pdDimEq_le F C k

/-! ## Section 3: Concrete Small-`n` Witnesses and Consolidated Master Atlas Bundles -/

/-- **Concrete Small-`n` Hilbert Vectors & Quotient Dimensions (`det_2`, `det_3`, `det_4`):**
Verifies `(1, 4, 1)` / `6` for `n = 2`, `(1, 9, 9, 1)` / `20` for `n = 3`, and
`(1, 16, 36, 16, 1)` / `70` for `n = 4` over every `[Field F]` (including `ZMod 2`). -/
theorem concrete_small_n_det_perm_witnesses (F : Type*) [Field F] :
    (hilbertFunc F (detPoly F 2) 0 = 1 ∧ hilbertFunc F (detPoly F 2) 1 = 4 ∧
      hilbertFunc F (detPoly F 2) 2 = 1 ∧
      Module.finrank F (MvPolynomial (Fin 2 × Fin 2) F ⧸ apolarIdeal (detPoly F 2)) = 6) ∧
    (hilbertFunc F (detPoly F 3) 0 = 1 ∧ hilbertFunc F (detPoly F 3) 1 = 9 ∧
      hilbertFunc F (detPoly F 3) 2 = 9 ∧ hilbertFunc F (detPoly F 3) 3 = 1 ∧
      Module.finrank F (MvPolynomial (Fin 3 × Fin 3) F ⧸ apolarIdeal (detPoly F 3)) = 20) ∧
    (hilbertFunc F (detPoly F 4) 0 = 1 ∧ hilbertFunc F (detPoly F 4) 1 = 16 ∧
      hilbertFunc F (detPoly F 4) 2 = 36 ∧ hilbertFunc F (detPoly F 4) 3 = 16 ∧
      hilbertFunc F (detPoly F 4) 4 = 1 ∧
      Module.finrank F (MvPolynomial (Fin 4 × Fin 4) F ⧸ apolarIdeal (detPoly F 4)) = 70) := by
  simp only [hilbertFunc_detPoly, finrank_quotient_apolarIdeal_detPoly]
  decide

/-- **Concrete Small-`n` Hilbert Vectors & Quotient Dimensions (`Pf_4`, `Pf_6`, `Pf_8`):**
Verifies `(1, 6, 1)` / `8` for `Pf_4`, `(1, 15, 15, 1)` / `32` for `Pf_6`, and
`(1, 28, 70, 28, 1)` / `128` for `Pf_8` over every `[Field F]` (including `ZMod 2`). -/
theorem concrete_small_n_pfaff_haf_witnesses (F : Type*) [Field F] :
    (hilbertFunc F (pfaffianPoly F 2) 0 = 1 ∧ hilbertFunc F (pfaffianPoly F 2) 1 = 6 ∧
      hilbertFunc F (pfaffianPoly F 2) 2 = 1 ∧
      Module.finrank F (MvPolynomial (UpperIdx 4) F ⧸ apolarIdeal (pfaffianPoly F 2)) = 8) ∧
    (hilbertFunc F (pfaffianPoly F 3) 0 = 1 ∧ hilbertFunc F (pfaffianPoly F 3) 1 = 15 ∧
      hilbertFunc F (pfaffianPoly F 3) 2 = 15 ∧ hilbertFunc F (pfaffianPoly F 3) 3 = 1 ∧
      Module.finrank F (MvPolynomial (UpperIdx 6) F ⧸ apolarIdeal (pfaffianPoly F 3)) = 32) ∧
    (hilbertFunc F (pfaffianPoly F 4) 0 = 1 ∧ hilbertFunc F (pfaffianPoly F 4) 1 = 28 ∧
      hilbertFunc F (pfaffianPoly F 4) 2 = 70 ∧ hilbertFunc F (pfaffianPoly F 4) 3 = 28 ∧
      hilbertFunc F (pfaffianPoly F 4) 4 = 1 ∧
      Module.finrank F (MvPolynomial (UpperIdx 8) F ⧸ apolarIdeal (pfaffianPoly F 4)) = 128) := by
  simp only [hilbertFunc_pfaffianPoly, finrank_quotient_apolarIdeal_pfaffianPoly F (by decide : 1 ≤ 2),
    finrank_quotient_apolarIdeal_pfaffianPoly F (by decide : 1 ≤ 3),
    finrank_quotient_apolarIdeal_pfaffianPoly F (by decide : 1 ≤ 4)]
  decide

/-- **Characteristic-2 (`ZMod 2`) Witness Bundle:**
Demonstrates that Theorems 2.12, 2.13, 4.11, 4.14, and 5.3 hold unconditionally over `ZMod 2`,
while Lemma 2.6 (`P_D ∩ M_D = ⊥`) genuinely fails over `ZMod 2`. -/
theorem characteristic_two_witness_bundle (n : ℕ) :
    apolarIdeal (detPoly (ZMod 2) n) = idealPDUD (ZMod 2) n ∧
    apolarIdeal (permPoly (ZMod 2) n) = idealMDUD (ZMod 2) n ∧
    apolarIdeal (pfaffianPoly (ZMod 2) n) = idealWPf (ZMod 2) n ∧
    apolarIdeal (hafnianPoly (ZMod 2) n) = idealWHf (ZMod 2) n ∧
    IsGroebnerBasis (lexDiagonalOrder n) (apolarIdeal (detPoly (ZMod 2) n))
      (perm2x2GenSet (ZMod 2) n ∪ unacceptableGenSet (ZMod 2) n) ∧
    spacePD (ZMod 2) 2 ⊓ spaceMD (ZMod 2) 2 ≠ ⊥ :=
  ⟨thm2_12_apolarIdeal_detPoly (ZMod 2) n,
   thm2_13_apolarIdeal_permPoly (ZMod 2) n,
   thm4_11_apolarIdeal_pfaffianPoly (ZMod 2) n,
   thm4_14_apolarIdeal_hafnianPoly (ZMod 2) n,
   thm5_3_det_diagonal_groebner (ZMod 2) n (lexDiagonalOrder_isDiagonal n),
   lem2_6_fails_char2⟩

/-- **Master Bundle 1 — Determinant & Permanent Apolar Ideals (`Section 1` & `Section 2`):**
Consolidates Lemma 1.3, Eqs (5)–(6), Theorems 2.12 & 2.13, and Corollary 2.14 (with permanent dual)
over every `[Field F]`. -/
theorem shafiei12_det_perm_apolar_bundle (F : Type*) [Field F] (n : ℕ) :
    (∀ k ≤ n, contractSpace F k (detPoly F n) = minorSpace F n (n - k)) ∧
    (∀ k ≤ n, contractSpace F k (permPoly F n) = permMinorSpace F n (n - k)) ∧
    (∀ k, hilbertFunc F (detPoly F n) k = (n.choose k) ^ 2) ∧
    (∀ k, hilbertFunc F (permPoly F n) k = (n.choose k) ^ 2) ∧
    Module.finrank F (MvPolynomial (Fin n × Fin n) F ⧸ apolarIdeal (detPoly F n)) =
      (2 * n).choose n ∧
    Module.finrank F (MvPolynomial (Fin n × Fin n) F ⧸ apolarIdeal (permPoly F n)) =
      (2 * n).choose n ∧
    apolarIdeal (detPoly F n) = idealPDUD F n ∧
    apolarIdeal (permPoly F n) = idealMDUD F n ∧
    (∀ m ≤ n, (⨅ J : ColSubset m n, apolarIdeal (rectDetMinor F J.2)) = idealPDUDRect F m n) ∧
    (∀ m ≤ n, (⨅ J : ColSubset m n, apolarIdeal (rectPermMinor F J.2)) = idealMDUDRect F m n) :=
  ⟨fun _ hk => contractSpace_detPoly_eq_minorSpace F hk,
   fun _ hk => contractSpace_permPoly_eq_permMinorSpace F hk,
   hilbertFunc_detPoly F n,
   hilbertFunc_permPoly F n,
   finrank_quotient_apolarIdeal_detPoly F n,
   finrank_quotient_apolarIdeal_permPoly F n,
   thm2_12_apolarIdeal_detPoly F n,
   thm2_13_apolarIdeal_permPoly F n,
   fun _ hmn => cor2_14_rect_det_minors F hmn,
   fun _ hmn => cor2_14_rect_perm_minors F hmn⟩

/-- **Master Bundle 2 — Pfaffian & Hafnian Apolar Ideals (`Section 4`):**
Consolidates Lemmas 4.6–4.8, Corollary 4.4, Theorem 4.11, and Theorem 4.14 (both zero-diagonal
and full symmetric matrix rings) over every `[Field F]`. -/
theorem shafiei12_pfaff_haf_apolar_bundle (F : Type*) [Field F] (n : ℕ) :
    (∀ k ≤ n, contractSpace F k (pfaffianPoly F n) = pfaffianMinorSpace F n (n - k)) ∧
    (∀ k ≤ n, contractSpace F k (hafnianPoly F n) = hafnianMinorSpace F n (n - k)) ∧
    (∀ t, hilbertFunc F (pfaffianPoly F n) t = (2 * n).choose (2 * t)) ∧
    (∀ t, hilbertFunc F (hafnianPoly F n) t = (2 * n).choose (2 * t)) ∧
    (1 ≤ n → Module.finrank F (MvPolynomial (UpperIdx (2 * n)) F ⧸
      apolarIdeal (pfaffianPoly F n)) = 2 ^ (2 * n - 1)) ∧
    (1 ≤ n → Module.finrank F (MvPolynomial (UpperIdx (2 * n)) F ⧸
      apolarIdeal (hafnianPoly F n)) = 2 ^ (2 * n - 1)) ∧
    apolarIdeal (pfaffianPoly F n) = idealWPf F n ∧
    apolarIdeal (hafnianPoly F n) = idealWHf F n ∧
    apolarIdeal (hafnianFullSymmPoly F n) = idealWHfFull F n ∧
    Module.finrank F (spaceWPf F n) + (2 * n).choose 4 = ((2 * n).choose 2 + 1).choose 2 :=
  ⟨fun _ hk => lem4_8_contractSpace_pfaffianPoly F hk,
   fun _ hk => lem4_8_contractSpace_hafnianPoly F hk,
   hilbertFunc_pfaffianPoly F n,
   hilbertFunc_hafnianPoly F n,
   fun hn => finrank_quotient_apolarIdeal_pfaffianPoly F hn,
   fun hn => finrank_quotient_apolarIdeal_hafnianPoly F hn,
   thm4_11_apolarIdeal_pfaffianPoly F n,
   thm4_14_apolarIdeal_hafnianPoly F n,
   (thm4_14_apolarIdeal_hafnianFullSymmPoly F n).1,
   (lem4_6_spaceWPf_WHf_dim F n).2.2.1⟩

/-- **Master Bundle 3 — Universal Diagonal Gröbner Bases (`Section 5`):**
Consolidates `lexDiagonalOrder_isDiagonal`, `thm5_3_det_diagonal_groebner`, and
`thm5_3_perm_diagonal_groebner` over every `[Field F]`. -/
theorem shafiei12_diagonal_grobner_bundle (F : Type*) [Field F] (n : ℕ) :
    IsDiagonalOrder (lexDiagonalOrder n) ∧
    (∀ ord : MonomOrder (Fin n × Fin n), IsDiagonalOrder ord →
      IsGroebnerBasis ord (apolarIdeal (detPoly F n))
        (perm2x2GenSet F n ∪ unacceptableGenSet F n)) ∧
    (∀ ord : MonomOrder (Fin n × Fin n), IsDiagonalOrder ord →
      IsGroebnerBasis ord (apolarIdeal (permPoly F n))
        (det2x2GenSet F n ∪ unacceptableGenSet F n)) :=
  ⟨lexDiagonalOrder_isDiagonal n,
   fun _ h => thm5_3_det_diagonal_groebner F n h,
   fun _ h => thm5_3_perm_diagonal_groebner F n h⟩

/-- **Master Bundle 4 — Audited Errata & Regression Witnesses:**
Packages the formal negative witnesses and constructive repairs covering all documented errata
across Sections 2, 4, and 5 (`E1`–`E6` and the omitted top-left/bottom-right S-polynomial case). -/
theorem shafiei12_errata_regression_bundle (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    (contract (det2x2 F (1 : Fin 3) 2 1 2) (detPoly F 3) ≠ 0) ∧
    (spacePD (ZMod 2) 2 ⊓ spaceMD (ZMod 2) 2 ≠ ⊥) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n), ∀ σ τ : Equiv.Perm (Fin n), (∀ i, σ i ≠ τ i) →
      ∃ (β : Equiv.Perm (Fin n)) (j : Fin n),
        j ≠ ⟨0, by omega⟩ ∧ β ⟨0, by omega⟩ = σ ⟨0, by omega⟩ ∧ β j = τ j) ∧
    (∀ n ≥ 2, ¬ (2 ^ (2 * n - 2) ≤ 2 ^ (n - 1))) ∧
    ((MvPolynomial.X ((2 : Fin 3), (2 : Fin 3)) * perm2x2 F (0 : Fin 3) 1 0 1 -
      MvPolynomial.X ((1 : Fin 3), (1 : Fin 3)) * perm2x2 F (0 : Fin 3) 2 0 2) ∉ idealUD F 3) ∧
    ((MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) * perm2x2 F (1 : Fin 3) 2 1 2 -
      MvPolynomial.X ((2 : Fin 3), (2 : Fin 3)) * perm2x2 F (0 : Fin 3) 1 0 1) ∉ idealUD F 3) :=
  ⟨(erratum_E1_minor_fails_annihilate_det3 F h2).2,
   lem2_6_fails_char2,
   fun _ hn σ τ hdisj => erratum_E2_constructive_bridge_perm hn σ τ hdisj,
   fun _ hn => erratum_Cor4_12_false_bound_refuted hn,
   (erratum_E5_Spoly_not_in_idealUD F).1,
   (erratum_P2_1_topLeft_botRight_overlap F).1⟩

/-- **Consolidated Top-Level Shafiei (2015) Master Atlas Theorem (`Sections 1, 2, 4, 5 + DGIJL24`):**
Unified entry point collecting the exact apolar ideal presentations, Hilbert functions, Artinian
quotient dimensions, universal diagonal Gröbner bases, and zero-black-box border/Waring rank lower
bounds for `det_n`, `perm_n`, `Pf_{2n}`, and `Hf_{2n}` over an arbitrary field `F : Type`. -/
theorem shafiei12_master_atlas_bundle (F : Type) [Field F] (n : ℕ) :
    (apolarIdeal (detPoly F n) = idealPDUD F n ∧
      apolarIdeal (permPoly F n) = idealMDUD F n ∧
      apolarIdeal (pfaffianPoly F n) = idealWPf F n ∧
      apolarIdeal (hafnianPoly F n) = idealWHf F n ∧
      apolarIdeal (hafnianFullSymmPoly F n) = idealWHfFull F n) ∧
    (∀ ord : MonomOrder (Fin n × Fin n), IsDiagonalOrder ord →
      IsGroebnerBasis ord (apolarIdeal (detPoly F n))
        (perm2x2GenSet F n ∪ unacceptableGenSet F n) ∧
      IsGroebnerBasis ord (apolarIdeal (permPoly F n))
        (det2x2GenSet F n ∪ unacceptableGenSet F n)) ∧
    (∀ r : ℕ,
      (HasWeightedBorderRankLe F (n * n) n (detPolyFin F n) r → (n.choose (n / 2)) ^ 2 ≤ r) ∧
      (HasWeightedBorderRankLe F (n * n) n (permPolyFin F n) r → (n.choose (n / 2)) ^ 2 ≤ r) ∧
      (HasWeightedBorderRankLe F ((2 * n).choose 2) n (pfaffianPolyFin F n) r →
        (2 * n).choose (2 * (n / 2)) ≤ r) ∧
      (HasWeightedBorderRankLe F ((2 * n).choose 2) n (hafnianPolyFin F n) r →
        (2 * n).choose (2 * (n / 2)) ≤ r)) :=
  ⟨⟨thm2_12_apolarIdeal_detPoly F n,
    thm2_13_apolarIdeal_permPoly F n,
    thm4_11_apolarIdeal_pfaffianPoly F n,
    thm4_14_apolarIdeal_hafnianPoly F n,
    (thm4_14_apolarIdeal_hafnianFullSymmPoly F n).1⟩,
   fun _ h => ⟨thm5_3_det_diagonal_groebner F n h, thm5_3_perm_diagonal_groebner F n h⟩,
   fun _ => ⟨(detPolyFin_rank_lower_bounds F (n / 2)).1,
     (permPolyFin_rank_lower_bounds F (n / 2)).1,
     (pfaffianPolyFin_rank_lower_bounds F (n / 2)).1,
     (hafnianPolyFin_rank_lower_bounds F (n / 2)).1⟩⟩

end PNP.Shafiei12ApolarIdealAtlas
