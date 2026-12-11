/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3HomogeneousCircuitAndPDCore
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Combinatorial Nullstellensatz, Multilinear Independence, and Downward-Closed Shift Covering

This module formalizes the foundational polynomial-method and finite-group covering machinery from
Sections 3, 5, and 6 of Suryajith Chillara and Partha Mukhopadhyay (*On the Limits of Depth
Reduction at Depth 3 Over Small Finite Fields*, `arXiv:1401.0189v1`, *Inf. Comput.* 253(2):274–285,
2017, `doi:10.1016/j.ic.2017.04.007`), with zero black boxes:

1. **Evaluation & Inductive Combinatorial Nullstellensatz (`Section 1`):**
   - Defines `evalAlgHom` and `evalLinear` mapping `MvPolynomial (Fin N) F` to `(Fin N → F) → F`.
   - Proves Alon's Combinatorial Nullstellensatz (`alonNullstellensatz`, Theorem 7) by induction on
     the number of variables `N` via `MvPolynomial.finSuccEquiv` and univariate root counting.
2. **Multilinear Monomial Linear Independence over `𝔽_q` (`Section 2`):**
   - Proves `monomial_fn_linearIndependent` (and `monoFn_linearIndependent`, Lemma 9): any set of
     distinct monomials with exponents `< |F|` (in particular all multilinear monomials, since
     `2 ≤ |F|`) is linearly independent as functions `F^N → F`.
3. **Downward-Closed Subspaces & Affine Shift Operators (`Section 3`):**
   - Defines `DownwardClosed`, the multilinear span `monoSubspace F M` (of dimension `M.card`),
     the affine shift operator `shiftOp u` (`(T_u f)(x) = f(x - u)`), and vanishing subspaces
     `vanishSubspace M a` (`H_a`).
   - Proves `shiftOp_maps_monoSubspace` (Proposition 11: `T_u(H) = H`),
     `shiftEquiv_map_vanishSubspace` (Proposition 13: `T_u(H_a) = H_{a+u}`), and the covering
     codimension bound `downwardClosed_covering_dim_bound` (`|M| ≤ |S| · codim(⋂_{a ∈ A} H_a)`).
4. **Log-Free Greedy Pigeonhole Shift Covering (`Section 4`):**
   - Replaces the external Lovász fractional-cover bound with a completely self-contained finite
     greedy pigeonhole averaging proof (`exists_shift_cover_log_free`): any `A ⊆ F_q^N` of density
     at least `1/2` admits a shift cover `S` with `S.card ≤ N * q ≤ 2 * N * q` (for `1 ≤ N`),
     working uniformly for all finite fields including `𝔽_2`.
-/

set_option autoImplicit false

namespace PNP.CM14AlonNogaAndLovaszShifts

open scoped BigOperators
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.PartialDerivMatrixRankBounds (subsetMono subsetMono_apply)

/-! ## Section 1: Exact Evaluation and Combinatorial Nullstellensatz -/

/-- Exact `F`-algebra homomorphism evaluating a formal polynomial in `MvPolynomial (Fin N) F` as a
function `(Fin N → F) → F`. -/
noncomputable def evalAlgHom (F : Type) [CommSemiring F] (N : Nat) :
    MvPolynomial (Fin N) F →ₐ[F] ((Fin N → F) → F) where
  toFun p x := MvPolynomial.eval x p
  map_one' := by funext x; simp
  map_mul' p q := by funext x; simp
  map_zero' := by funext x; simp
  map_add' p q := by funext x; simp
  commutes' c := by funext x; simp

/-- `F`-linear evaluation map `MvPolynomial (Fin N) F →ₗ[F] ((Fin N → F) → F)`. -/
noncomputable def evalLinear (F : Type) [CommSemiring F] (N : Nat) :
    MvPolynomial (Fin N) F →ₗ[F] ((Fin N → F) → F) :=
  (evalAlgHom F N).toLinearMap

/-- Unfolding `evalLinear` at a point `x : Fin N → F`. -/
@[simp] theorem evalLinear_apply (F : Type) [CommSemiring F] {N : Nat}
    (p : MvPolynomial (Fin N) F) (x : Fin N → F) :
    evalLinear F N p x = MvPolynomial.eval x p := rfl

/-- Over any integral domain `R`, if `f : MvPolynomial (Fin N) R` has individual degrees
`f.degreeOf i ≤ t i` and vanishes on a Cartesian grid `∏ i, S i` with `t i + 1 ≤ (S i).card`,
then `f = 0` formally (Combinatorial Nullstellensatz, Alon 1999 / Theorem 7). -/
theorem alonNullstellensatz {R : Type} [CommRing R] [IsDomain R] :
    ∀ {N : Nat} (f : MvPolynomial (Fin N) R) (t : Fin N → Nat) (S : Fin N → Finset R),
      (∀ i : Fin N, f.degreeOf i ≤ t i) →
      (∀ i : Fin N, t i + 1 ≤ (S i).card) →
      (∀ x : Fin N → R, (∀ i : Fin N, x i ∈ S i) → MvPolynomial.eval x f = 0) →
      f = 0
  | 0, f, _, _, _, _, heval => by
      have hC := f.eq_C_of_isEmpty
      have h0 := heval (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      rw [hC, MvPolynomial.eval_C] at h0
      rw [hC, h0, map_zero]
  | N + 1, f, t, S, hdeg, hcard, heval => by
      classical
      by_contra hf_ne
      let f' : Polynomial (MvPolynomial (Fin N) R) := MvPolynomial.finSuccEquiv R N f
      have hf'_ne : f' ≠ 0 :=
        (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv R N)).mpr hf_ne
      let k := f'.natDegree
      let lc := f'.leadingCoeff
      have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf'_ne
      have hdeg_lc : ∀ j : Fin N, lc.degreeOf j ≤ t j.succ := by
        intro j
        refine le_trans (MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_) (hdeg j.succ)
        have hcoeff_ne : f.coeff (m.cons k) ≠ 0 := by
          rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hm
        have hmem_f : m.cons k ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
        simpa using MvPolynomial.monomial_le_degreeOf j.succ hmem_f
      have hxt : ∃ xt : Fin N → R,
          (∀ j : Fin N, xt j ∈ S j.succ) ∧ MvPolynomial.eval xt lc ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hlc_ne (alonNullstellensatz lc (fun j => t j.succ) (fun j => S j.succ)
          hdeg_lc (fun j => hcard j.succ) hnone)
      obtain ⟨xt, hxt_mem, hxt_ne⟩ := hxt
      let g : Polynomial R := f'.map (MvPolynomial.eval xt)
      have hg_deg : g.natDegree = k :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval xt) hxt_ne
      have hg_ne : g ≠ 0 := by
        intro hg0
        have hlc0 : g.leadingCoeff = 0 := by rw [hg0, Polynomial.leadingCoeff_zero]
        rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval xt) hxt_ne]
          at hlc0
        exact hxt_ne hlc0
      have hk_lt : g.natDegree < (S 0).card := by
        have h0 := hdeg 0
        have hc0 := hcard 0
        have hk_le : k ≤ f.degreeOf 0 := by
          simp only [k, f', MvPolynomial.natDegree_finSuccEquiv]
          exact le_rfl
        omega
      have hroots_sub : S 0 ⊆ g.roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
        have hev := heval (Fin.cons y xt) (fun i => by
          cases i using Fin.cases with
          | zero => exact hy
          | succ j => exact hxt_mem j)
        rwa [MvPolynomial.eval_eq_eval_mv_eval'] at hev
      have hcard_le : (S 0).card ≤ g.natDegree :=
        le_trans (Finset.card_le_card hroots_sub)
          (le_trans g.roots.toFinset_card_le g.card_roots')
      omega

/-! ## Section 2: Multilinear Monomials and `𝔽_q`-Linear Independence -/

/-- Every finite field has cardinality at least `2`. -/
theorem two_le_card_finiteField (F : Type) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

/-- Formal multilinear monomial `∏ v ∈ S, X v` associated to variable subset `S : Finset (Fin N)`. -/
noncomputable def monoPoly (F : Type) [CommSemiring F] {N : Nat} (S : Finset (Fin N)) :
    MvPolynomial (Fin N) F :=
  MvPolynomial.monomial (subsetMono S) (1 : F)

/-- `monoPoly F S` equals the explicit product `∏ v ∈ S, MvPolynomial.X v`. -/
theorem monoPoly_eq_prod (F : Type) [CommSemiring F] {N : Nat} (S : Finset (Fin N)) :
    monoPoly F S = ∏ v ∈ S, MvPolynomial.X v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [monoPoly]
  | insert a T ha ih =>
      rw [Finset.prod_insert ha, ← ih, monoPoly, monoPoly, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
      have hmono : subsetMono (insert a T) = Finsupp.single a 1 + subsetMono T := by
        ext v
        simp only [Finsupp.add_apply, Finsupp.single_apply, subsetMono_apply, Finset.mem_insert]
        by_cases hva : v = a
        · subst hva; simp [ha]
        · have hav : a ≠ v := Ne.symm hva
          simp [hva, hav]
      rw [hmono]

/-- Evaluation function `x ↦ ∏ v ∈ S, x v` of the multilinear monomial `S` on `F^N`. -/
def monoFn (F : Type) [CommSemiring F] {N : Nat} (S : Finset (Fin N)) : (Fin N → F) → F :=
  fun x => ∏ v ∈ S, x v

/-- `evalLinear` maps `monoPoly F S` to `monoFn F S`. -/
@[simp] theorem eval_monoPoly (F : Type) [CommSemiring F] {N : Nat} (S : Finset (Fin N))
    (x : Fin N → F) :
    MvPolynomial.eval x (monoPoly F S) = monoFn F S x := by
  rw [monoPoly_eq_prod, map_prod]
  simp [monoFn]

/-- `monoPoly` at `∅` is `1` and `monoFn` at `∅` is the constant `1` function. -/
@[simp] theorem monoFn_empty (F : Type) [CommSemiring F] {N : Nat} :
    monoFn F (∅ : Finset (Fin N)) = 1 := by
  funext x; simp [monoFn]

/-- Degree of a single monomial `MvPolynomial.monomial μ c` in variable `i` is at most `μ i`. -/
private theorem degreeOf_monomial_le {F : Type} [CommSemiring F] {N : Nat}
    (μ : Fin N →₀ Nat) (c : F) (i : Fin N) :
    (MvPolynomial.monomial μ c).degreeOf i ≤ μ i := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro ν hν
  have hsup := MvPolynomial.support_monomial_subset hν
  rw [Finset.mem_singleton] at hsup
  subst hsup
  exact le_rfl

/-- Distinct monomials `E : Finset (Fin N →₀ Nat)` whose individual exponents are strictly below
`|F|` evaluate to `F`-linearly independent functions `(Fin N → F) → F` (Lemma 9 generalized). -/
theorem monomial_fn_linearIndependent (F : Type) [Field F] [Fintype F] {N : Nat}
    (E : Finset (Fin N →₀ Nat)) (hE : ∀ μ ∈ E, ∀ i : Fin N, μ i < Fintype.card F) :
    LinearIndependent F (fun μ : E => fun x : Fin N → F =>
      MvPolynomial.eval x (MvPolynomial.monomial μ.1 (1 : F))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc μ₀
  let p : MvPolynomial (Fin N) F := ∑ μ : E, c μ • MvPolynomial.monomial μ.1 (1 : F)
  have hp_eval : ∀ x : Fin N → F, MvPolynomial.eval x p = 0 := by
    intro x
    have hx := congrFun hc x
    simpa [p, MvPolynomial.eval_sum, smul_eq_mul, Finset.sum_apply, Pi.smul_apply] using hx
  have hp_deg : ∀ i : Fin N, p.degreeOf i ≤ Fintype.card F - 1 := by
    intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro ν hν
    by_contra hnot
    push Not at hnot
    have hcz : p.coeff ν = 0 := by
      simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun μ _ => ?_
      split_ifs with heq
      · subst heq
        have hlt := hE μ.1 μ.2 i
        omega
      · simp
    exact (MvPolynomial.mem_support_iff.mp hν) hcz
  have hp_zero : p = 0 :=
    alonNullstellensatz p (fun _ => Fintype.card F - 1) (fun _ => Finset.univ)
      hp_deg (fun _ => by have := two_le_card_finiteField F; simp; omega)
      (fun x _ => hp_eval x)
  have hcoeff := congrArg (fun q : MvPolynomial (Fin N) F => q.coeff μ₀.1) hp_zero
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single μ₀] at hcoeff
  · simpa using hcoeff
  · intro μ _ hne
    have hne' : μ.1 ≠ μ₀.1 := fun h => hne (Subtype.ext h)
    simp [hne']
  · intro hm
    exact absurd (Finset.mem_univ μ₀) hm

/-- **Lemma 9 (`CM14`):** Any finite family of distinct multilinear monomials `M : Finset (Finset (Fin N))`
is `F`-linearly independent as functions `(Fin N → F) → F` over every finite field `F` (including `𝔽_2`). -/
theorem monoFn_linearIndependent (F : Type) [Field F] [Fintype F] {N : Nat}
    (M : Finset (Finset (Fin N))) :
    LinearIndependent F (fun S : M => monoFn F S.1) := by
  classical
  let E : Finset (Fin N →₀ Nat) := M.image subsetMono
  have hE : ∀ μ ∈ E, ∀ i : Fin N, μ i < Fintype.card F := by
    intro μ hμ i
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hμ
    have h2 : 2 ≤ Fintype.card F := two_le_card_finiteField F
    simp only [subsetMono_apply]
    split_ifs <;> omega
  have hlin := monomial_fn_linearIndependent F E hE
  let emb : M → E := fun S => ⟨subsetMono S.1, Finset.mem_image_of_mem _ S.2⟩
  have hemb_inj : Function.Injective emb := by
    intro S₁ S₂ h
    apply Subtype.ext
    have hsub : subsetMono S₁.1 = subsetMono S₂.1 := congrArg Subtype.val h
    ext v
    have hv := congrFun (congrArg DFunLike.coe hsub) v
    simp only [subsetMono_apply] at hv
    by_cases h1 : v ∈ S₁.1 <;> by_cases h2 : v ∈ S₂.1 <;> simp_all
  have hcomp : (fun S : M => monoFn F S.1) =
      (fun μ : E => fun x : Fin N → F => MvPolynomial.eval x (MvPolynomial.monomial μ.1 (1 : F))) ∘ emb := by
    funext S x
    exact (eval_monoPoly F S.1 x).symm
  rw [hcomp]
  exact hlin.comp emb hemb_inj

/-! ## Section 3: Downward-Closed Subspaces & Affine Shifts `T_u` -/

/-- Definition 10 (`CM14`): a set `M` of multilinear monomials (represented by variable subsets) is
**downward closed** if whenever `S ∈ M` and `T ⊆ S`, also `T ∈ M`. -/
def DownwardClosed {N : Nat} (M : Finset (Finset (Fin N))) : Prop :=
  ∀ ⦃S T : Finset (Fin N)⦄, S ∈ M → T ⊆ S → T ∈ M

/-- Subspace `H_M ≤ ((Fin N → F) → F)` spanned by the monomial functions `monoFn F S` for `S ∈ M`. -/
noncomputable def monoSubspace (F : Type) [Field F] {N : Nat}
    (M : Finset (Finset (Fin N))) : Submodule F ((Fin N → F) → F) :=
  Submodule.span F (Set.range fun S : M => monoFn F S.1)

/-- Over any finite field `F`, the dimension of `monoSubspace F M` equals `M.card`. -/
theorem monoSubspace_finrank (F : Type) [Field F] [Fintype F] {N : Nat}
    (M : Finset (Finset (Fin N))) :
    Module.finrank F (monoSubspace F M) = M.card := by
  rw [monoSubspace, finrank_span_eq_card (monoFn_linearIndependent F M), Fintype.card_coe]

/-- Affine shift operator `(T_u f)(x) = f(x - u)` on `((Fin N → F) → F)`. -/
def shiftOp {F : Type} [Field F] {N : Nat} (u : Fin N → F) :
    ((Fin N → F) → F) →ₗ[F] ((Fin N → F) → F) where
  toFun f x := f (x - u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding `shiftOp`. -/
@[simp] theorem shiftOp_apply {F : Type} [Field F] {N : Nat} (u : Fin N → F)
    (f : (Fin N → F) → F) (x : Fin N → F) :
    shiftOp u f x = f (x - u) := rfl

/-- Composition law `T_u ∘ T_v = T_{u + v}`. -/
@[simp] theorem shiftOp_comp_apply {F : Type} [Field F] {N : Nat} (u v : Fin N → F)
    (f : (Fin N → F) → F) :
    shiftOp u (shiftOp v f) = shiftOp (u + v) f := by
  funext x
  simp [shiftOp, sub_sub]

/-- Identity law `T_0 = id`. -/
@[simp] theorem shiftOp_zero_apply {F : Type} [Field F] {N : Nat} (f : (Fin N → F) → F) :
    shiftOp (0 : Fin N → F) f = f := by
  funext x
  simp [shiftOp]

/-- Expanding `T_u(monoFn F S)` into a linear combination of `monoFn F T` over `T ∈ S.powerset`. -/
theorem shiftOp_monoFn_eq_sum {F : Type} [Field F] {N : Nat} (u : Fin N → F)
    (S : Finset (Fin N)) :
    shiftOp u (monoFn F S) =
      ∑ T ∈ S.powerset, (∏ v ∈ S \ T, (-u v)) • monoFn F T := by
  classical
  funext x
  simp only [shiftOp_apply, monoFn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsub : (∏ v ∈ S, (x - u) v) = ∏ v ∈ S, (x v + (-u v)) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    simp [sub_eq_add_neg]
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

/-- **Proposition 11 (`CM14`, monomial step):** If `M` is downward closed and `S ∈ M`, then
`T_u(monoFn F S) ∈ monoSubspace F M`. -/
theorem shiftOp_monoFn_mem {F : Type} [Field F] {N : Nat} {M : Finset (Finset (Fin N))}
    (hM : DownwardClosed M) (u : Fin N → F) {S : Finset (Fin N)} (hS : S ∈ M) :
    shiftOp u (monoFn F S) ∈ monoSubspace F M := by
  rw [shiftOp_monoFn_eq_sum]
  refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
  have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
  have hT_mem : T ∈ M := hM hS hT_sub
  exact Submodule.subset_span ⟨⟨T, hT_mem⟩, rfl⟩

/-- **Proposition 11 (`CM14`, invariance):** If `M` is downward closed, `T_u` maps `monoSubspace F M`
into itself. -/
theorem shiftOp_mem_monoSubspace {F : Type} [Field F] {N : Nat} {M : Finset (Finset (Fin N))}
    (hM : DownwardClosed M) (u : Fin N → F) {f : (Fin N → F) → F}
    (hf : f ∈ monoSubspace F M) :
    shiftOp u f ∈ monoSubspace F M := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨S, rfl⟩ := hy
      exact shiftOp_monoFn_mem hM u S.2
  | zero => simp
  | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

/-- Linear automorphism of `monoSubspace F M` induced by `T_u` when `M` is downward closed. -/
noncomputable def shiftEquiv {F : Type} [Field F] {N : Nat} {M : Finset (Finset (Fin N))}
    (hM : DownwardClosed M) (u : Fin N → F) :
    monoSubspace F M ≃ₗ[F] monoSubspace F M where
  toFun f := ⟨shiftOp u f.1, shiftOp_mem_monoSubspace hM u f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨shiftOp (-u) f.1, shiftOp_mem_monoSubspace hM (-u) f.2⟩
  left_inv f := by
    apply Subtype.ext
    change shiftOp (-u) (shiftOp u f.1) = f.1
    rw [shiftOp_comp_apply, neg_add_cancel, shiftOp_zero_apply]
  right_inv f := by
    apply Subtype.ext
    change shiftOp u (shiftOp (-u) f.1) = f.1
    rw [shiftOp_comp_apply, add_neg_cancel, shiftOp_zero_apply]

/-- Evaluation functional `f ↦ f a` on `monoSubspace F M`. -/
def evalPtLinear {F : Type} [Field F] {N : Nat} (M : Finset (Finset (Fin N)))
    (a : Fin N → F) : monoSubspace F M →ₗ[F] F where
  toFun f := f.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Subspace `H_a := { f ∈ H_M | f(a) = 0 }` as a submodule of `monoSubspace F M`. -/
noncomputable def vanishSubspace {F : Type} [Field F] {N : Nat} (M : Finset (Finset (Fin N)))
    (a : Fin N → F) : Submodule F (monoSubspace F M) :=
  LinearMap.ker (evalPtLinear M a)

/-- Membership in `vanishSubspace M a` is pointwise vanishing at `a`. -/
@[simp] theorem mem_vanishSubspace {F : Type} [Field F] {N : Nat}
    {M : Finset (Finset (Fin N))} {a : Fin N → F} {f : monoSubspace F M} :
    f ∈ vanishSubspace M a ↔ f.1 a = 0 :=
  Iff.rfl

/-- **Proposition 13 (`CM14`):** `T_u(H_a) = H_{a + u}` inside `monoSubspace F M`. -/
theorem shiftEquiv_map_vanishSubspace {F : Type} [Field F] {N : Nat}
    {M : Finset (Finset (Fin N))} (hM : DownwardClosed M) (u a : Fin N → F) :
    Submodule.map (shiftEquiv hM u : monoSubspace F M →ₗ[F] monoSubspace F M)
        (vanishSubspace M a) =
      vanishSubspace M (a + u) := by
  ext g
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_vanishSubspace]
  constructor
  · rintro ⟨f, hfa, rfl⟩
    change shiftOp u f.1 (a + u) = 0
    simpa [shiftOp_apply] using hfa
  · intro hgau
    refine ⟨shiftEquiv hM (-u) g, ?_, ?_⟩
    · change shiftOp (-u) g.1 a = 0
      simpa [shiftOp_apply, sub_neg_eq_add] using hgau
    · apply Subtype.ext
      change shiftOp u (shiftOp (-u) g.1) = g.1
      rw [shiftOp_comp_apply, add_neg_cancel, shiftOp_zero_apply]

/-- Only the zero function in `H_M` vanishes at every point of `F^N`. -/
theorem iInf_vanishSubspace_univ_eq_bot {F : Type} [Field F] {N : Nat}
    (M : Finset (Finset (Fin N))) :
    (⨅ b : Fin N → F, vanishSubspace M b) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_iInf] at hf
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext b
  exact hf b

/-- Codimension of a submodule `K ≤ V`: `Module.finrank F (V ⧸ K)`. -/
noncomputable def codim {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (K : Submodule F V) : Nat :=
  Module.finrank F (V ⧸ K)

/-- `codim ⊥ = Module.finrank F V`. -/
theorem codim_bot {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] :
    codim (⊥ : Submodule F V) = Module.finrank F V := by
  have h := Submodule.finrank_quotient_add_finrank (⊥ : Submodule F V)
  simp only [finrank_bot, add_zero] at h
  exact h

/-- A linear equivalence preserves codimension. -/
theorem codim_map_equiv {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (e : V ≃ₗ[F] V) (K : Submodule F V) :
    codim (Submodule.map (e : V →ₗ[F] V) K) = codim K := by
  have h1 := Submodule.finrank_quotient_add_finrank K
  have h2 := Submodule.finrank_quotient_add_finrank (Submodule.map (e : V →ₗ[F] V) K)
  have hdim : Module.finrank F (Submodule.map (e : V →ₗ[F] V) K) = Module.finrank F K :=
    LinearEquiv.finrank_eq (e.submoduleMap K).symm
  dsimp only [codim]
  omega

/-- Subadditivity of codimension under finite intersection: `codim (K₁ ⊓ K₂) ≤ codim K₁ + codim K₂`. -/
theorem codim_inf_le {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (K₁ K₂ : Submodule F V) :
    codim (K₁ ⊓ K₂) ≤ codim K₁ + codim K₂ := by
  let φ : V →ₗ[F] (V ⧸ K₁) × (V ⧸ K₂) := LinearMap.prod K₁.mkQ K₂.mkQ
  have hker : LinearMap.ker φ = K₁ ⊓ K₂ := by
    ext v
    simp [φ, Submodule.mem_inf]
  have hinj : Function.Injective (Submodule.liftQ (K₁ ⊓ K₂) φ (le_of_eq hker.symm)) :=
    LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ_eq_bot]; exact le_of_eq hker)
  have hle : Module.finrank F (V ⧸ (K₁ ⊓ K₂)) ≤ Module.finrank F ((V ⧸ K₁) × (V ⧸ K₂)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simpa [codim, Module.finrank_prod] using hle

/-- Codimension of an indexed intersection over a `Finset` is at most the sum of codimensions. -/
theorem codim_iInf_le {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {ι : Type*} (S : Finset ι) (K : ι → Submodule F V) :
    codim (⨅ u ∈ S, K u) ≤ ∑ u ∈ S, codim (K u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, iInf_false, iInf_top, Finset.sum_empty]
      dsimp only [codim]
      have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule F V)
      simp only [finrank_top] at h
      omega
  | insert u S hu ih =>
      rw [Finset.iInf_insert, Finset.sum_insert hu]
      exact (codim_inf_le _ _).trans (Nat.add_le_add_left ih _)

/-- Linear map `Submodule.map e` distributes over finite intersections for any linear equivalence `e`. -/
private theorem submodule_map_equiv_iInf {F : Type} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] {ι : Type*} (e : V ≃ₗ[F] V) (A : Finset ι) (K : ι → Submodule F V) :
    Submodule.map (e : V →ₗ[F] V) (⨅ a ∈ A, K a) = ⨅ a ∈ A, Submodule.map (e : V →ₗ[F] V) (K a) := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_iInf]
  constructor
  · rintro ⟨x, hx, rfl⟩ a ha
    exact ⟨x, hx a ha, rfl⟩
  · intro hy
    refine ⟨e.symm y, fun a ha => ?_, e.apply_symm_apply y⟩
    obtain ⟨x, hx, hxy⟩ := hy a ha
    have hxe : x = e.symm y := by rw [← hxy, e.symm_apply_apply]
    rwa [← hxe]

/-- **Equations (2)–(3) (`CM14`):** If `M` is downward closed and `S` shift-covers `F^N` using `A`
(`∀ b, ∃ u ∈ S, ∃ a ∈ A, u + a = b`), then
`M.card ≤ S.card * codim (⨅ a ∈ A, vanishSubspace M a)`. -/
theorem downwardClosed_covering_dim_bound (F : Type) [Field F] [Fintype F] {N : Nat}
    {M : Finset (Finset (Fin N))} (hM : DownwardClosed M)
    (A S : Finset (Fin N → F)) (hcover : ∀ b : Fin N → F, ∃ u ∈ S, ∃ a ∈ A, u + a = b) :
    M.card ≤ S.card * codim (⨅ a ∈ A, vanishSubspace M a) := by
  classical
  let P : Submodule F (monoSubspace F M) := ⨅ a ∈ A, vanishSubspace M a
  have hfin : Module.Finite F (monoSubspace F M) := Module.Finite.span_of_finite F (Set.finite_range _)
  have hEq2 : (⨅ u ∈ S, Submodule.map (shiftEquiv hM u : monoSubspace F M →ₗ[F] monoSubspace F M) P) =
      ⊥ := by
    apply le_antisymm _ bot_le
    rw [← iInf_vanishSubspace_univ_eq_bot M]
    refine le_iInf fun b => ?_
    obtain ⟨u, hu, a, ha, rfl⟩ := hcover b
    refine iInf₂_le_of_le u hu ?_
    rw [submodule_map_equiv_iInf]
    refine iInf₂_le_of_le a ha ?_
    rw [shiftEquiv_map_vanishSubspace, add_comm u a]
  calc M.card
      = Module.finrank F (monoSubspace F M) := (monoSubspace_finrank F M).symm
    _ = codim (⊥ : Submodule F (monoSubspace F M)) := codim_bot.symm
    _ = codim (⨅ u ∈ S, Submodule.map (shiftEquiv hM u : monoSubspace F M →ₗ[F] monoSubspace F M) P) := by
          rw [hEq2]
    _ ≤ ∑ u ∈ S, codim (Submodule.map (shiftEquiv hM u : monoSubspace F M →ₗ[F] monoSubspace F M) P) :=
          codim_iInf_le S _
    _ = ∑ _u ∈ S, codim P := by
          refine Finset.sum_congr rfl fun u _ => codim_map_equiv (shiftEquiv hM u) P
    _ = S.card * codim P := by
          rw [Finset.sum_const, smul_eq_mul]

/-! ## Section 4: Log-Free Greedy Pigeonhole Covering -/

/-- Double-counting shift intersections over any finite additive group `G`:
`∑ u : G, ((A.image (u + ·)) ∩ R).card = A.card * R.card`. -/
theorem double_count_shift_inter {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A R : Finset G) :
    (∑ u : G, ((A.image (u + ·)) ∩ R).card) = A.card * R.card := by
  have hstep : ∀ u : G, ((A.image (u + ·)) ∩ R).card = (A.filter fun a => u + a ∈ R).card := by
    intro u
    rw [← Finset.card_image_of_injective (A.filter fun a => u + a ∈ R) (add_right_injective u)]
    congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hxR⟩
      exact ⟨a, ⟨ha, hxR⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hxR⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hxR⟩
  simp_rw [hstep, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ A, (∑ u : G, if u + a ∈ R then (1 : Nat) else 0) = R.card := by
    intro a _
    rw [← Finset.sum_filter]
    have himg : (Finset.univ.filter fun u : G => u + a ∈ R) = R.image (· - a) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨u + a, hu, by simp⟩
      · rintro ⟨r, hr, rfl⟩
        simpa using hr
    rw [himg, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_image_of_injective R (sub_left_injective)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Greedy halving step: if `Fintype.card G ≤ 2 * A.card` and `0 < R.card`, there exists a shift
`u : G` covering at least half of `R`. -/
theorem exists_greedy_shift_halving {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A R : Finset G) (hA : Fintype.card G ≤ 2 * A.card) (hR : 0 < R.card) :
    ∃ u : G, 2 * (R \ A.image (u + ·)).card ≤ R.card := by
  have hsum := double_count_shift_inter A R
  have hG_pos : 0 < Fintype.card G :=
    Nat.pos_of_ne_zero (fun h0 => by
      have : R.card = 0 := by
        have := Finset.card_le_univ R
        omega
      omega)
  have hmax : ∃ u : G, A.card * R.card ≤ Fintype.card G * ((A.image (u + ·)) ∩ R).card := by
    by_contra hnone
    push Not at hnone
    have hsum_lt : (∑ u : G, Fintype.card G * ((A.image (u + ·)) ∩ R).card) <
        ∑ _u : G, A.card * R.card := by
      exact Finset.sum_lt_sum (fun u _ => le_of_lt (hnone u))
        ⟨0, Finset.mem_univ 0, hnone 0⟩
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
    rw [Nat.mul_comm (Fintype.card G) (A.card * R.card)] at hsum_lt
    exact Nat.lt_irrefl _ hsum_lt
  obtain ⟨u, hu⟩ := hmax
  refine ⟨u, ?_⟩
  have h2 : Fintype.card G * R.card ≤ Fintype.card G * (2 * ((A.image (u + ·)) ∩ R).card) := by
    calc Fintype.card G * R.card ≤ (2 * A.card) * R.card := Nat.mul_le_mul_right R.card hA
      _ = 2 * (A.card * R.card) := by ring
      _ ≤ 2 * (Fintype.card G * ((A.image (u + ·)) ∩ R).card) := Nat.mul_le_mul_left 2 hu
      _ = Fintype.card G * (2 * ((A.image (u + ·)) ∩ R).card) := by ring
  have hcov : R.card ≤ 2 * ((A.image (u + ·)) ∩ R).card := Nat.le_of_mul_le_mul_left h2 hG_pos
  have hpart : (R \ A.image (u + ·)).card + ((A.image (u + ·)) ∩ R).card = R.card := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
  omega

/-- Iterated greedy shift covering: in `t` steps, at most `R.card / 2 ^ t` elements remain uncovered. -/
theorem exists_shift_cover_iter {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : Fintype.card G ≤ 2 * A.card) :
    ∀ (t : Nat), ∃ S : Finset G, S.card ≤ t ∧
      (Finset.univ \ S.biUnion (fun u => A.image (u + ·))).card ≤ Fintype.card G / 2 ^ t
  | 0 => by
      refine ⟨∅, le_rfl, ?_⟩
      simp
  | t + 1 => by
      obtain ⟨S, hScard, hR⟩ := exists_shift_cover_iter A hA t
      let R := Finset.univ \ S.biUnion (fun u => A.image (u + ·))
      by_cases hR0 : R.card = 0
      · refine ⟨S, by omega, ?_⟩
        change R.card ≤ _
        rw [hR0]
        exact Nat.zero_le _
      · obtain ⟨u, hu⟩ := exists_greedy_shift_halving A R hA (Nat.pos_of_ne_zero hR0)
        refine ⟨insert u S, (Finset.card_insert_le u S).trans (by omega), ?_⟩
        have hsdiff : Finset.univ \ (insert u S).biUnion (fun v => A.image (v + ·)) =
            R \ A.image (u + ·) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
            exists_eq_or_imp, not_or, R]
          tauto
        rw [hsdiff]
        have hdiv : (R \ A.image (u + ·)).card ≤ R.card / 2 := by omega
        calc (R \ A.image (u + ·)).card ≤ R.card / 2 := hdiv
          _ ≤ (Fintype.card G / 2 ^ t) / 2 := Nat.div_le_div_right hR
          _ = Fintype.card G / (2 ^ t * 2) := Nat.div_div_eq_div_mul _ _ _
          _ = Fintype.card G / 2 ^ (t + 1) := by rw [← Nat.pow_succ]

/-- Every natural number `q` satisfies `q < 2 ^ q`. -/
theorem nat_lt_two_pow : ∀ q : Nat, q < 2 ^ q
  | 0 => by decide
  | 1 => by decide
  | q + 2 => by
      have ih := nat_lt_two_pow (q + 1)
      rw [Nat.pow_succ]
      omega

/-- **Log-Free Finite Greedy Pigeonhole Shift Covering:**
Over any finite field `F` of size `q = Fintype.card F` and dimension `1 ≤ N`, any subset `A ⊆ F^N`
with `q^N ≤ 2 * A.card` admits a shift-covering set `S` of cardinality `S.card ≤ N * q ≤ 2 * N * q`. -/
theorem exists_shift_cover_log_free (F : Type) [Field F] [Fintype F] {N : Nat}
    (hN : 1 ≤ N) (A : Finset (Fin N → F))
    (hA : Fintype.card (Fin N → F) ≤ 2 * A.card) :
    ∃ S : Finset (Fin N → F),
      S.card ≤ N * Fintype.card F ∧
      S.card ≤ 2 * N * Fintype.card F ∧
      ∀ b : Fin N → F, ∃ u ∈ S, ∃ a ∈ A, u + a = b := by
  let q := Fintype.card F
  classical
  obtain ⟨S, hScard, hR⟩ := exists_shift_cover_iter A hA (N * q)
  have hlt : q ^ N < 2 ^ (N * q) := by
    have hq : q < 2 ^ q := nat_lt_two_pow q
    calc q ^ N < (2 ^ q) ^ N := Nat.pow_lt_pow_left hq (by omega)
      _ = 2 ^ (q * N) := (Nat.pow_mul 2 q N).symm
      _ = 2 ^ (N * q) := by rw [Nat.mul_comm]
  have hcardG : Fintype.card (Fin N → F) = q ^ N := by simp [q]
  rw [hcardG] at hR
  have hzero : (Finset.univ \ S.biUnion (fun u => A.image (u + ·))).card = 0 := by
    have := Nat.div_eq_of_lt hlt
    omega
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hzero
  refine ⟨S, hScard, hScard.trans (by nlinarith), fun b => ?_⟩
  have hb := hzero (Finset.mem_univ b)
  rw [Finset.mem_biUnion] at hb
  obtain ⟨u, hu, hbu⟩ := hb
  rw [Finset.mem_image] at hbu
  obtain ⟨a, ha, rfl⟩ := hbu
  exact ⟨u, hu, a, ha, rfl⟩

end PNP.CM14AlonNogaAndLovaszShifts
