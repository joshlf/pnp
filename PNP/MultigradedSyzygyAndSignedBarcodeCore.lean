/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiparameterInterleavingHardnessCore
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Multigraded modules, continuous moduli, and signed rank barcodes

This module formalizes two classical facts about invariants of multiparameter persistence modules,
on top of the persistence-module framework of `PNP.MultiparameterInterleavingHardnessCore`:

* Gunnar Carlsson and Afra Zomorodian, *The theory of multidimensional persistence*, Discrete
  Comput. Geom. 42 (2009), 71–93, `doi:10.1007/s00454-009-9176-0`: persistence modules with
  `r` parameters are multigraded modules over `K[x₁, …, x_r]`, and for `r ≥ 2` their isomorphism
  classes have continuous moduli, so no discrete invariant is complete;
* Magnus Bakke Botnan, Steffen Oppermann, and Steve Oudot, *Signed barcodes for multi-parameter
  persistence via rank decompositions and rank-exact resolutions*, Found. Comput. Math. 25 (2025),
  1815–1874 (published online 2024), `doi:10.1007/s10208-024-09672-9`: the rank invariant has a
  unique minimal decomposition as a signed sum of rank invariants of rectangle modules.

## Contents

1. **Rank invariant** (`rankInv`, `PersIso`, `rankInv_eq_of_iso`, `subFunctor`,
   `rankInv_subFunctor`, `rankInv_intervalSum`): the rank invariant is an isomorphism invariant;
   for an interval-decomposable module it counts the intervals containing both grades.
2. **Signed rank decompositions** (`Seg`, `segRank`, `rankInv_segment`, `upSum`,
   `upSum_injective`, `mobiusCoeff`, `upSum_mobiusCoeff`, `existsUnique_signed_decomposition`,
   `signed_decomposition_minimal`, `no_positive_decomposition`): on a finite poset, the rank
   functions of the segment modules form a basis of the integer functions on segments; the
   coefficients are given by Möbius inversion in the incidence algebra of the containment order,
   and the resulting signed barcode is minimal.
3. **Line arrangement modules** (`lineModule`, `finrank_lineSub`, `rankInv_lineModule`,
   `exists_linear_of_lineModule_iso`, `fourLine_param_eq_of_iso`): `n` lines of the plane born
   along an antidiagonal.  All nondegenerate arrangements share one rank invariant, while an
   isomorphism must carry lines to lines.
4. **No complete discrete invariant** (`fourLine`, `rankInv_fourLine`, `fourLine_iso_iff`,
   `rank_invariant_incomplete`, `complete_invariant_injective`, `no_finite_complete_invariant`,
   `fourLineMulti`, `multiparameter_no_finite_complete_invariant`): the four-line family is
   parametrized by a point of the projective line (the Grassmannian of lines of `K²`) and
   `fourLine λ ≅ fourLine μ` exactly when `λ = μ`.
5. **The three-line module** (`threeLine`, `threeLine_signed_barcode`, `threeLine_coeff_unique`,
   `threeLine_no_positive_barcode`): its signed rectangle barcode on `Fin 3 × Fin 3` is
   `[0,2]×[2,2] + [1,2]×[1,2] + [2,2]×[0,2] - [2,2]×[2,2]`, and the negative bar cannot be avoided.
6. **Multigraded modules** (`Tot`, `shiftEnd`, `gradedAction`, `gradedAction_monomial`,
   `gradedAction_X`, `gradedModule`, `gradedAction_transition`): the action of `K[x₁, …, x_r]` on
   the total space of an `ℕʳ`-indexed persistence module.

## Scope of the formalization

* The correspondence with multigraded modules is formalized on the level of objects: the algebra
  action, its gradedness, and the recovery of the transition maps from the action.  The
  quasi-inverse construction and the equivalence of categories are not formalized.
* "No complete discrete invariant" is formalized as two statements about isomorphism invariants:
  the rank invariant is incomplete over every field with a scalar outside `{0, 1}`, and over an
  infinite field no invariant with finitely many values is complete, in every number `r ≥ 2` of
  parameters.  The field-independence formulation of discreteness of Carlsson–Zomorodian is not
  formalized.
* Signed barcodes are treated for finite posets and for decompositions over segments (the
  rectangles of a grid); the rank-exact resolutions of Botnan–Oppermann–Oudot are not formalized.

## Related Lean developments

The three-line module appears in `https://github.com/google-deepmind/formal-papers`
(`PersistentHomology/RankInvariant`), where it is shown to be a non-interval indecomposable module
whose rank invariant agrees with that of a sum of two non-rectangular interval modules; generalized
rank invariants and fibered barcodes are developed there as well (`GeneralizedRank`,
`FiberedBarcode`).  Multigraded Betti numbers of monomial ideals are developed in
`https://github.com/facebookresearch/atlas-lean` (`MultigradedBetti`).  The present module is
independent of these developments; its results on rectangle signed barcodes (the forced negative
bar) and on continuous moduli are complementary to them.
-/

namespace PNP.MultigradedSyzygyAndSignedBarcodeCore

open PNP.MultiparameterInterleavingHardnessCore
open scoped BigOperators

/-! ## Section 1. Isomorphisms and the rank invariant -/

section Rank

variable {K : Type} [Field K] {P : Type} [Preorder P]

/-- The rank invariant of a persistence module: the rank of the transition map along `s ≤ t`. -/
noncomputable def rankInv (M : PersMod K P) {s t : P} (h : s ≤ t) : ℕ :=
  Module.finrank K (LinearMap.range (M.map h))

/-- An isomorphism of persistence modules: a natural family of linear equivalences. -/
structure PersIso (M N : PersMod K P) where
  -- The component at the grade `p`.
  app : ∀ p, M.V p ≃ₗ[K] N.V p
  -- Naturality with respect to the transition maps.
  natural : ∀ {p q : P} (h : p ≤ q) (x : M.V p), app q (M.map h x) = N.map h (app p x)

/-- The identity isomorphism. -/
def PersIso.refl (M : PersMod K P) : PersIso M M where
  app p := LinearEquiv.refl K (M.V p)
  natural _ _ := rfl

/-- The inverse isomorphism. -/
def PersIso.symm {M N : PersMod K P} (e : PersIso M N) : PersIso N M where
  app p := (e.app p).symm
  natural {p q} h y := by
    apply (e.app q).injective
    rw [LinearEquiv.apply_symm_apply, e.natural h, LinearEquiv.apply_symm_apply]

/-- **The rank invariant is an isomorphism invariant.** -/
theorem rankInv_eq_of_iso {M N : PersMod K P} (e : PersIso M N) {s t : P} (h : s ≤ t) :
    rankInv M h = rankInv N h := by
  have hrange : LinearMap.range (N.map h) =
      (LinearMap.range (M.map h)).map (e.app t).toLinearMap := by
    ext y
    constructor
    · rintro ⟨x', rfl⟩
      refine ⟨M.map h ((e.app s).symm x'), ⟨_, rfl⟩, ?_⟩
      show e.app t (M.map h ((e.app s).symm x')) = N.map h x'
      rw [e.natural h, LinearEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e.app s x, (e.natural h x).symm⟩
  unfold rankInv
  rw [hrange]
  exact (LinearEquiv.finrank_map_eq (e.app t) _).symm

/-- The persistence module given by an increasing family of subspaces of a fixed vector space,
with inclusions as transition maps. -/
def subFunctor {V : Type} [AddCommGroup V] [Module K V] (W : P → Submodule K V)
    (hW : Monotone W) : PersMod K P where
  V p := W p
  map := fun {_ _} h => Submodule.inclusion (hW h)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The rank invariant of a module of subspaces is the dimension at the source grade. -/
theorem rankInv_subFunctor {V : Type} [AddCommGroup V] [Module K V] (W : P → Submodule K V)
    (hW : Monotone W) {s t : P} (h : s ≤ t) :
    rankInv (subFunctor W hW) h = Module.finrank K (W s) :=
  LinearMap.finrank_range_of_inj (Submodule.inclusion_injective (hW h))

variable {ι : Type}

/-- The coordinate subspace of `ι → K` supported on a set `S` of coordinates. -/
def coordSub (K : Type) [Field K] (S : Set ι) : Submodule K (ι → K) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]

open Classical in
/-- A coordinate subspace is isomorphic to the space of functions on its support. -/
noncomputable def coordEquiv (K : Type) [Field K] (S : Set ι) : coordSub K S ≃ₗ[K] (S → K) where
  toFun v := fun i => (v : ι → K) i
  invFun w := ⟨fun i => if h : i ∈ S then w ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h, v.2 i h]
  right_inv w := by
    funext i
    simp [i.2]

/-- The dimension of a coordinate subspace is the size of its support. -/
theorem finrank_coordSub [Finite ι] (S : Set ι) :
    Module.finrank K (coordSub K S) = Nat.card S := by
  classical
  have := Fintype.ofFinite ι
  rw [(coordEquiv K S).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- **Rank invariant of an interval-decomposable module**: the rank of the transition map of
`⊕ᵢ k[X i]` along `s ≤ t` is the number of intervals containing both `s` and `t`. -/
theorem rankInv_intervalSum [Finite ι] (X : ι → Set P) (hX : ∀ i, (X i).OrdConnected)
    {s t : P} (h : s ≤ t) :
    rankInv (intervalSum K X hX) h = Nat.card {i // s ∈ X i ∧ t ∈ X i} := by
  classical
  have hmap : (LinearMap.range (trunc K X s t)).map (fiber K X t).subtype =
      coordSub K {i | s ∈ X i ∧ t ∈ X i} := by
    ext v
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      intro i hi
      show ((trunc K X s t u : fiber K X t) : ι → K) i = 0
      rw [trunc_apply]
      by_cases ht : t ∈ X i
      · have hs : s ∉ X i := fun hs => hi ⟨hs, ht⟩
        simp [ht, u.2 i hs]
      · simp [ht]
    · intro hv
      have hvs : v ∈ fiber K X s := fun i hi => hv i (fun h' => hi h'.1)
      refine ⟨trunc K X s t ⟨v, hvs⟩, ⟨_, rfl⟩, ?_⟩
      funext i
      show ((trunc K X s t ⟨v, hvs⟩ : fiber K X t) : ι → K) i = v i
      rw [trunc_apply]
      by_cases ht : t ∈ X i
      · simp [ht]
      · simp [ht, hv i (fun h' => ht h'.2)]
  have h1 : Module.finrank K (LinearMap.range (trunc K X s t)) =
      Module.finrank K (coordSub K {i | s ∈ X i ∧ t ∈ X i}) := by
    rw [← hmap]
    exact (Submodule.finrank_map_subtype_eq (fiber K X t) _).symm
  have h2 := finrank_coordSub (K := K) {i | s ∈ X i ∧ t ∈ X i}
  exact h1.trans h2

end Rank

/-! ## Section 2. Segments and signed rank decompositions by Möbius inversion -/

section Signed

/-- A segment `[lo, hi]` of a poset; for a product of chains these are the rectangles. -/
structure Seg (P : Type) [Preorder P] where
  -- Lower endpoint.
  lo : P
  -- Upper endpoint.
  hi : P
  -- Segments are nonempty.
  le : lo ≤ hi
  deriving DecidableEq

variable {P : Type} [PartialOrder P]

/-- Segments are ordered by containment: `x ≤ y` when the segment `x` lies inside `y`. -/
instance : PartialOrder (Seg P) where
  le x y := y.lo ≤ x.lo ∧ x.hi ≤ y.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  le_antisymm x y h1 h2 := by
    cases x
    cases y
    simp only [Seg.mk.injEq]
    exact ⟨le_antisymm h2.1 h1.1, le_antisymm h1.2 h2.2⟩

/-- Containment of segments, unfolded. -/
theorem Seg.le_def (x y : Seg P) : x ≤ y ↔ y.lo ≤ x.lo ∧ x.hi ≤ y.hi :=
  Iff.rfl

instance [DecidableLE P] : DecidableLE (Seg P) :=
  fun x y => inferInstanceAs (Decidable (y.lo ≤ x.lo ∧ x.hi ≤ y.hi))

instance [DecidableLE P] : DecidableLT (Seg P) :=
  fun x y => decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

instance [Fintype P] [DecidableLE P] : Fintype (Seg P) :=
  Fintype.ofEquiv {st : P × P // st.1 ≤ st.2}
    ⟨fun st => ⟨st.1.1, st.1.2, st.2⟩, fun x => ⟨(x.lo, x.hi), x.le⟩, fun _ => rfl, fun _ => rfl⟩

/-- The rank function of the segment module `k[R]`: `1` on the segments contained in `R` and `0`
elsewhere. -/
def segRank [DecidableLE P] (R x : Seg P) : ℤ :=
  if x ≤ R then 1 else 0

/-- **The rank invariant of a segment module is its segment rank function.** -/
theorem rankInv_segment [DecidableLE P] (K : Type) [Field K] (R : Seg P) {s t : P} (h : s ≤ t) :
    (rankInv (intervalSum K (fun _ : Unit => Set.Icc R.lo R.hi) fun _ => Set.ordConnected_Icc) h :
      ℤ) = segRank R ⟨s, t, h⟩ := by
  classical
  rw [rankInv_intervalSum]
  unfold segRank
  by_cases hR : (⟨s, t, h⟩ : Seg P) ≤ R
  · have hall : ∀ i : Unit, s ∈ Set.Icc R.lo R.hi ∧ t ∈ Set.Icc R.lo R.hi :=
      fun _ => ⟨⟨hR.1, h.trans hR.2⟩, ⟨hR.1.trans h, hR.2⟩⟩
    simp only [hR, ↓reduceIte]
    have hone : Nat.card {i : Unit // s ∈ Set.Icc R.lo R.hi ∧ t ∈ Set.Icc R.lo R.hi} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => Subtype.ext rfl⟩, ⟨⟨(), hall ()⟩⟩⟩
    rw [hone]
    rfl
  · have hnone : ∀ i : Unit, ¬ (s ∈ Set.Icc R.lo R.hi ∧ t ∈ Set.Icc R.lo R.hi) :=
      fun _ hst => hR ⟨hst.1.1, hst.2.2⟩
    simp only [hR, ↓reduceIte]
    have : IsEmpty {i : Unit // s ∈ Set.Icc R.lo R.hi ∧ t ∈ Set.Icc R.lo R.hi} :=
      ⟨fun i => hnone i.1 i.2⟩
    rw [Nat.card_of_isEmpty]
    rfl

end Signed

section Mobius

variable {Q : Type} [PartialOrder Q] [Fintype Q] [DecidableEq Q] [DecidableLE Q]

/-- The function `x ↦ ∑_{y ≥ x} c y` attached to a coefficient function `c` on a finite poset.
For `Q` the poset of segments this is the rank function `∑_R c R · rk_R` of the signed barcode
`c`. -/
def upSum (c : Q → ℤ) (x : Q) : ℤ :=
  ∑ y, if x ≤ y then c y else 0

omit [DecidableEq Q] in
/-- `upSum` is additive. -/
theorem upSum_add (c c' : Q → ℤ) (x : Q) : upSum (c + c') x = upSum c x + upSum c' x := by
  unfold upSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

omit [DecidableEq Q] in
/-- `upSum` is compatible with subtraction. -/
theorem upSum_sub (c c' : Q → ℤ) (x : Q) : upSum (c - c') x = upSum c x - upSum c' x := by
  unfold upSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- The rank function of a single segment with multiplicity `a`. -/
theorem upSum_single (r : Q) (a : ℤ) (x : Q) :
    upSum (Pi.single r a) x = if x ≤ r then a else 0 := by
  unfold upSum
  rw [Finset.sum_eq_single r]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

omit [DecidableEq Q] in
/-- **Uniqueness of signed decompositions**: the functions `x ↦ [x ≤ r]` are linearly independent,
so a function on a finite poset has at most one expression `∑ c r · [· ≤ r]`. -/
theorem upSum_injective : Function.Injective (upSum : (Q → ℤ) → Q → ℤ) := by
  classical
  intro c c' hcc
  by_contra hne
  have hS : (Finset.univ.filter fun x => c x - c' x ≠ 0).Nonempty := by
    by_contra hemp
    apply hne
    funext x
    by_contra hx
    exact hemp ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_ne_zero.2 hx⟩⟩
  obtain ⟨m, hm⟩ := Finset.exists_maximal hS
  have hm0 : c m - c' m ≠ 0 := (Finset.mem_filter.1 hm.1).2
  have h0 : upSum (c - c') m = 0 := by
    rw [upSum_sub, hcc, sub_self]
  have h1 : upSum (c - c') m = c m - c' m := by
    unfold upSum
    rw [Finset.sum_eq_single m]
    · simp
    · intro y _ hy
      by_cases hmy : m ≤ y
      · have hy0 : c y - c' y = 0 := by
          by_contra hy0
          exact hy (le_antisymm (hm.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy0⟩) hmy) hmy)
        simp [hmy, hy0]
      · simp [hmy]
    · simp
  exact hm0 (h1.symm.trans h0)

variable [DecidableLT Q]

attribute [local instance] Fintype.toLocallyFiniteOrder

/-- The Möbius-inversion coefficients of a function `r` on a finite poset:
`c x = ∑_{y ≥ x} μ(x, y) r y`. -/
noncomputable def mobiusCoeff (r : Q → ℤ) (x : Q) : ℤ :=
  ∑ y, if x ≤ y then IncidenceAlgebra.mu ℤ x y * r y else 0

/-- **Existence of signed decompositions by Möbius inversion**: `r = ∑ c x · [· ≤ x]` for the
Möbius coefficients `c` of `r`. -/
theorem upSum_mobiusCoeff (r : Q → ℤ) : upSum (mobiusCoeff r) = r := by
  funext x
  have hzm : ∀ z, (∑ y, if x ≤ y ∧ y ≤ z then IncidenceAlgebra.mu ℤ y z else 0) =
      if x = z then 1 else 0 := by
    intro z
    have h1 := congrFun (congrFun (congrArg DFunLike.coe
      (IncidenceAlgebra.zeta_mul_mu (𝕜 := ℤ) (α := Q))) x) z
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at h1
    rw [← h1, ← Finset.sum_filter]
    have hfil : (Finset.univ.filter fun y => x ≤ y ∧ y ≤ z) = Finset.Icc x z := by
      ext y
      simp [Finset.mem_Icc]
    rw [hfil]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [IncidenceAlgebra.zeta_apply, ite_eq_left (Finset.mem_Icc.1 hy).1, one_mul]
  unfold upSum mobiusCoeff
  have hswap : (∑ y, if x ≤ y then
      ∑ z, (if y ≤ z then IncidenceAlgebra.mu ℤ y z * r z else 0) else 0) =
      ∑ z, (∑ y, if x ≤ y ∧ y ≤ z then IncidenceAlgebra.mu ℤ y z else 0) * r z := by
    have hterm : ∀ y ∈ Finset.univ, (if x ≤ y then
        ∑ z, (if y ≤ z then IncidenceAlgebra.mu ℤ y z * r z else 0) else 0) =
        ∑ z, (if x ≤ y ∧ y ≤ z then IncidenceAlgebra.mu ℤ y z else 0) * r z := by
      intro y _
      by_cases hxy : x ≤ y
      · simp only [hxy, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
      · simp [hxy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  simp only [hzm]
  simp

/-- **Unique signed decomposition** (the rank decomposition theorem of Botnan–Oppermann–Oudot, for finite posets): every
integer function on a finite poset is `∑ c x · [· ≤ x]` for exactly one coefficient function,
given by Möbius inversion. -/
theorem existsUnique_signed_decomposition (r : Q → ℤ) : ∃! c : Q → ℤ, upSum c = r :=
  ⟨mobiusCoeff r, upSum_mobiusCoeff r,
    fun _ hc => upSum_injective (hc.trans (upSum_mobiusCoeff r).symm)⟩

omit [DecidableLT Q] [DecidableEq Q] in
/-- **Minimality of the signed barcode**: if `r = rk_A - rk_B` for multisets `A`, `B` of segments,
then `A` contains the positive part and `B` the negative part of the unique coefficient
function `c`. -/
theorem signed_decomposition_minimal (r c : Q → ℤ) (hc : upSum c = r) (A B : Q → ℕ)
    (hAB : upSum (fun x => (A x : ℤ) - B x) = r) (x : Q) :
    (c x).toNat ≤ A x ∧ (-c x).toNat ≤ B x := by
  have h : (A x : ℤ) - B x = c x := congrFun (upSum_injective (hAB.trans hc.symm)) x
  constructor <;> omega

omit [DecidableLT Q] [DecidableEq Q] in
/-- A function whose unique coefficient function has a negative entry is not a nonnegative
combination of the functions `[· ≤ x]`. -/
theorem no_positive_decomposition (r c : Q → ℤ) (hc : upSum c = r) (x : Q) (hx : c x < 0) :
    ¬ ∃ A : Q → ℕ, upSum (fun y => (A y : ℤ)) = r := by
  rintro ⟨A, hA⟩
  have h : (A x : ℤ) = c x := congrFun (upSum_injective (hA.trans hc.symm)) x
  omega

end Mobius

/-! ## Section 3. Line arrangement modules: identical rank invariants, continuous moduli -/

section Lines

variable {K : Type} [Field K] {Q : Type}

/-- The `t`-th of `n` generators, placed on the antidiagonal at coordinates `(t, n - 1 - t)` of
the two monotone coordinate functions `x`, `y`, is born at the grade `q`. -/
def born (x y : Q → ℕ) (n : ℕ) (t : Fin n) (q : Q) : Prop :=
  (t : ℕ) ≤ x q ∧ n ≤ t + y q + 1

/-- The subspace of `K²` spanned by the lines `K · v t` of the generators born at `q`. -/
def lineSub (x y : Q → ℕ) {n : ℕ} (v : Fin n → Fin 2 → K) (q : Q) : Submodule K (Fin 2 → K) :=
  Submodule.span K {u | ∃ t, born x y n t q ∧ u = v t}

/-- The spans of the born lines increase with the grade. -/
theorem lineSub_mono [Preorder Q] {x y : Q → ℕ} (hx : Monotone x) (hy : Monotone y) {n : ℕ}
    (v : Fin n → Fin 2 → K) : Monotone (lineSub x y v) := by
  intro p q hpq
  apply Submodule.span_mono
  rintro u ⟨t, ⟨h1, h2⟩, rfl⟩
  have h3 := hy hpq
  exact ⟨t, ⟨h1.trans (hx hpq), by omega⟩, rfl⟩

/-- The **line arrangement module**: `n` lines of the plane `K²`, born along an antidiagonal and
all included in `K²`.  For `n = 3` this is the classical indecomposable "three lines" module, and
for `n = 4` its isomorphism class remembers the cross-ratio of the four lines. -/
def lineModule (K : Type) [Field K] [Preorder Q] {x y : Q → ℕ} (hx : Monotone x) (hy : Monotone y) {n : ℕ}
    (v : Fin n → Fin 2 → K) : PersMod K Q :=
  subFunctor (lineSub x y v) (lineSub_mono hx hy v)

/-- Below the antidiagonal no line is born. -/
theorem lineSub_eq_bot {x y : Q → ℕ} {n : ℕ} (v : Fin n → Fin 2 → K) {q : Q}
    (h : x q + y q + 1 < n) : lineSub x y v q = ⊥ := by
  rw [lineSub, Submodule.span_eq_bot]
  rintro u ⟨t, ⟨h1, h2⟩, rfl⟩
  omega

/-- On the antidiagonal exactly one line is born. -/
theorem lineSub_eq_span_singleton {x y : Q → ℕ} {n : ℕ} (v : Fin n → Fin 2 → K) {q : Q}
    (h : x q + y q + 1 = n) (t₀ : Fin n) (ht₀ : (t₀ : ℕ) = x q) :
    lineSub x y v q = Submodule.span K {v t₀} := by
  rw [lineSub]
  congr 1
  ext u
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have ht : t = t₀ := Fin.ext (by omega)
    rw [ht]
    exact Set.mem_singleton _
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    exact ⟨t₀, ⟨by omega, by omega⟩, hu⟩

/-- Two vectors of `K²` with nonzero determinant span the plane. -/
theorem span_pair_eq_top (u w : Fin 2 → K) (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0) :
    Submodule.span K {u, w} = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  rw [Submodule.mem_span_pair]
  refine ⟨(z 0 * w 1 - z 1 * w 0) / (u 0 * w 1 - u 1 * w 0),
    (u 0 * z 1 - u 1 * z 0) / (u 0 * w 1 - u 1 * w 0), ?_⟩
  funext k
  fin_cases k
  · show (z 0 * w 1 - z 1 * w 0) / (u 0 * w 1 - u 1 * w 0) * u 0 +
      (u 0 * z 1 - u 1 * z 0) / (u 0 * w 1 - u 1 * w 0) * w 0 = z 0
    have h1 : (z 0 * w 1 - z 1 * w 0) / (u 0 * w 1 - u 1 * w 0) * u 0 +
        (u 0 * z 1 - u 1 * z 0) / (u 0 * w 1 - u 1 * w 0) * w 0 =
        z 0 * ((u 0 * w 1 - u 1 * w 0) * (u 0 * w 1 - u 1 * w 0)⁻¹) := by ring
    rw [h1, mul_inv_cancel₀ hdet, mul_one]
  · show (z 0 * w 1 - z 1 * w 0) / (u 0 * w 1 - u 1 * w 0) * u 1 +
      (u 0 * z 1 - u 1 * z 0) / (u 0 * w 1 - u 1 * w 0) * w 1 = z 1
    have h1 : (z 0 * w 1 - z 1 * w 0) / (u 0 * w 1 - u 1 * w 0) * u 1 +
        (u 0 * z 1 - u 1 * z 0) / (u 0 * w 1 - u 1 * w 0) * w 1 =
        z 1 * ((u 0 * w 1 - u 1 * w 0) * (u 0 * w 1 - u 1 * w 0)⁻¹) := by ring
    rw [h1, mul_inv_cancel₀ hdet, mul_one]

/-- Above the antidiagonal two adjacent lines are born, and they span the plane. -/
theorem lineSub_eq_top {x y : Q → ℕ} {n : ℕ} (v : Fin n → Fin 2 → K) {q : Q}
    (h : n < x q + y q + 1) (hxq : x q < n) (hyq : y q + 1 ≤ n)
    (hadj : ∀ t t' : Fin n, (t' : ℕ) = t + 1 → v t 0 * v t' 1 - v t 1 * v t' 0 ≠ 0) :
    lineSub x y v q = ⊤ := by
  have hx1 : 1 ≤ x q := by omega
  have ht : x q - 1 < n := by omega
  have hsub : ({v ⟨x q - 1, ht⟩, v ⟨x q, hxq⟩} : Set (Fin 2 → K)) ⊆
      {u | ∃ t, born x y n t q ∧ u = v t} := by
    intro u hu
    rcases hu with hu | hu
    · exact ⟨⟨x q - 1, ht⟩, ⟨by show x q - 1 ≤ x q; omega, by show n ≤ x q - 1 + y q + 1; omega⟩,
        hu⟩
    · rw [Set.mem_singleton_iff] at hu
      exact ⟨⟨x q, hxq⟩, ⟨le_rfl, by show n ≤ x q + y q + 1; omega⟩, hu⟩
  have htop := span_pair_eq_top (v ⟨x q - 1, ht⟩) (v ⟨x q, hxq⟩)
    (hadj ⟨x q - 1, ht⟩ ⟨x q, hxq⟩ (by show x q = x q - 1 + 1; omega))
  exact top_le_iff.1 (htop ▸ Submodule.span_mono hsub)

/-- The dimension function shared by all nondegenerate arrangements of `n` lines: `0` below the
antidiagonal, `1` on it, and `2` above it. -/
def lineDim (n a b : ℕ) : ℕ :=
  if a + b + 1 < n then 0 else if a + b + 1 = n then 1 else 2

/-- **The dimensions of a nondegenerate line arrangement module do not depend on the lines.** -/
theorem finrank_lineSub {x y : Q → ℕ} {n : ℕ} (v : Fin n → Fin 2 → K) {q : Q} (hxq : x q < n)
    (hyq : y q + 1 ≤ n) (hv : ∀ t, v t ≠ 0)
    (hadj : ∀ t t' : Fin n, (t' : ℕ) = t + 1 → v t 0 * v t' 1 - v t 1 * v t' 0 ≠ 0) :
    Module.finrank K (lineSub x y v q) = lineDim n (x q) (y q) := by
  unfold lineDim
  split_ifs with h1 h2
  · rw [lineSub_eq_bot v h1]
    exact finrank_bot K (Fin 2 → K)
  · rw [lineSub_eq_span_singleton v h2 ⟨x q, hxq⟩ rfl]
    exact finrank_span_singleton (hv _)
  · rw [lineSub_eq_top v (by omega) hxq hyq hadj, finrank_top, Module.finrank_pi]
    rfl

/-- **Rank invariant of a line arrangement module**: it is the dimension function `lineDim` at
the source grade, independently of the chosen (nondegenerate) lines. -/
theorem rankInv_lineModule [Preorder Q] {x y : Q → ℕ} (hx : Monotone x) (hy : Monotone y) {n : ℕ}
    (v : Fin n → Fin 2 → K) (hxn : ∀ q, x q < n) (hyn : ∀ q, y q + 1 ≤ n) (hv : ∀ t, v t ≠ 0)
    (hadj : ∀ t t' : Fin n, (t' : ℕ) = t + 1 → v t 0 * v t' 1 - v t 1 * v t' 0 ≠ 0)
    {s t : Q} (h : s ≤ t) : rankInv (lineModule K hx hy v) h = lineDim n (x s) (y s) := by
  unfold lineModule
  rw [rankInv_subFunctor, finrank_lineSub v (hxn s) (hyn s) hv hadj]

/-- **Isomorphisms of line arrangement modules act on the lines.**  If the arrangement has a
grade `qtop` at which the whole plane is present and grades `qt t ≤ qtop` at which exactly the
`t`-th line is present, then an isomorphism between the modules of two arrangements `v`, `v'`
induces an injective linear map `g` of the plane with `g (v t) ∈ K^× · v' t` for all `t`. -/
theorem exists_linear_of_lineModule_iso [Preorder Q] {x y : Q → ℕ} (hx : Monotone x) (hy : Monotone y)
    {n : ℕ} (v v' : Fin n → Fin 2 → K) (hv : ∀ t, v t ≠ 0)
    (hadj : ∀ t t' : Fin n, (t' : ℕ) = t + 1 → v t 0 * v t' 1 - v t 1 * v t' 0 ≠ 0)
    (qtop : Q) (htop : n < x qtop + y qtop + 1) (hxtop : x qtop < n) (hytop : y qtop + 1 ≤ n)
    (qt : Fin n → Q) (hqt : ∀ t, qt t ≤ qtop) (hxqt : ∀ t, x (qt t) = t)
    (hyqt : ∀ t, x (qt t) + y (qt t) + 1 = n)
    (e : PersIso (lineModule K hx hy v) (lineModule K hx hy v')) :
    ∃ g : (Fin 2 → K) →ₗ[K] (Fin 2 → K), Function.Injective g ∧
      ∀ t, ∃ c : K, c ≠ 0 ∧ g (v t) = c • v' t := by
  have hWtop : lineSub x y v qtop = ⊤ := lineSub_eq_top v htop hxtop hytop hadj
  have hmem : ∀ z : Fin 2 → K, z ∈ lineSub x y v qtop := by
    intro z
    rw [hWtop]
    exact Submodule.mem_top
  let eTop : lineSub x y v qtop ≃ₗ[K] lineSub x y v' qtop := e.app qtop
  let g : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    (lineSub x y v' qtop).subtype ∘ₗ eTop.toLinearMap ∘ₗ
      LinearMap.codRestrict (lineSub x y v qtop) LinearMap.id hmem
  have hg : ∀ z, g z = (eTop ⟨z, hmem z⟩ : Fin 2 → K) := fun z => rfl
  have hginj : Function.Injective g := by
    intro z z' hzz
    rw [hg, hg] at hzz
    have h1 := eTop.injective (Subtype.ext hzz)
    exact congrArg Subtype.val h1
  refine ⟨g, hginj, fun t => ?_⟩
  have hWt : lineSub x y v (qt t) = Submodule.span K {v t} :=
    lineSub_eq_span_singleton v (hyqt t) t (hxqt t).symm
  have hWt' : lineSub x y v' (qt t) = Submodule.span K {v' t} :=
    lineSub_eq_span_singleton v' (hyqt t) t (hxqt t).symm
  have hvt : v t ∈ lineSub x y v (qt t) := by
    rw [hWt]
    exact Submodule.mem_span_singleton_self _
  let eT : lineSub x y v (qt t) ≃ₗ[K] lineSub x y v' (qt t) := e.app (qt t)
  have himg : (eT ⟨v t, hvt⟩ : Fin 2 → K) ∈ Submodule.span K {v' t} := by
    rw [← hWt']
    exact (eT ⟨v t, hvt⟩).2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 himg
  have hnat : eTop (Submodule.inclusion (lineSub_mono hx hy v (hqt t)) ⟨v t, hvt⟩) =
      Submodule.inclusion (lineSub_mono hx hy v' (hqt t)) (eT ⟨v t, hvt⟩) :=
    e.natural (hqt t) ⟨v t, hvt⟩
  have hgv : g (v t) = c • v' t := by
    rw [hg, hc]
    exact congrArg Subtype.val hnat
  refine ⟨c, fun hc0 => ?_, hgv⟩
  rw [hc0, zero_smul] at hgv
  exact hv t (hginj (hgv.trans (map_zero g).symm))

/-- The four lines `K · e₁`, `K · e₂`, `K · (e₁ + e₂)`, `K · (e₁ + λ e₂)` of the plane; the last
one is the moving point of the projective line (the Grassmannian of lines in `K²`). -/
def fourLineVec (K : Type) [Field K] (lam : K) : Fin 4 → Fin 2 → K :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, lam]]

omit Q in
/-- The four lines are nonzero. -/
theorem fourLineVec_ne_zero (lam : K) (t : Fin 4) : fourLineVec K lam t ≠ 0 := by
  intro h
  fin_cases t
  · have h0 := congrFun h 0
    simp [fourLineVec] at h0
  · have h0 := congrFun h 1
    simp [fourLineVec] at h0
  · have h0 := congrFun h 0
    simp [fourLineVec] at h0
  · have h0 := congrFun h 0
    simp [fourLineVec] at h0

omit Q in
/-- Adjacent lines of the four-line arrangement are distinct as soon as `λ ≠ 1`. -/
theorem fourLineVec_adjacent (lam : K) (hl : lam ≠ 1) (t t' : Fin 4) (htt : (t' : ℕ) = t + 1) :
    fourLineVec K lam t 0 * fourLineVec K lam t' 1 -
      fourLineVec K lam t 1 * fourLineVec K lam t' 0 ≠ 0 := by
  fin_cases t <;> fin_cases t' <;> simp [fourLineVec] at htt ⊢
  exact sub_ne_zero.2 hl

/-- **Cross-ratio rigidity.**  Over any poset carrying the antidiagonal grades `qt t` and a top
grade, an isomorphism between the four-line modules with parameters `λ ≠ 1` and `μ` forces
`λ = μ`: the parameter is a complete invariant of the isomorphism class within the family. -/
theorem fourLine_param_eq_of_iso [Preorder Q] {x y : Q → ℕ} (hx : Monotone x) (hy : Monotone y)
    (qtop : Q) (htop : 4 < x qtop + y qtop + 1) (hxtop : x qtop < 4) (hytop : y qtop + 1 ≤ 4)
    (qt : Fin 4 → Q) (hqt : ∀ t, qt t ≤ qtop) (hxqt : ∀ t, x (qt t) = t)
    (hyqt : ∀ t, x (qt t) + y (qt t) + 1 = 4) (lam mu : K) (hl : lam ≠ 1)
    (e : PersIso (lineModule K hx hy (fourLineVec K lam))
      (lineModule K hx hy (fourLineVec K mu))) : lam = mu := by
  obtain ⟨g, _, hg⟩ := exists_linear_of_lineModule_iso hx hy (fourLineVec K lam)
    (fourLineVec K mu) (fourLineVec_ne_zero lam) (fourLineVec_adjacent lam hl) qtop htop hxtop
    hytop qt hqt hxqt hyqt e
  obtain ⟨c0, hc0, h0⟩ := hg 0
  obtain ⟨c1, _, h1⟩ := hg 1
  obtain ⟨c2, _, h2⟩ := hg 2
  obtain ⟨c3, _, h3⟩ := hg 3
  have h0' : g ![1, 0] = c0 • ![1, 0] := h0
  have h1' : g ![0, 1] = c1 • ![0, 1] := h1
  have h2' : g ![1, 1] = c2 • ![1, 1] := h2
  have h3' : g ![1, lam] = c3 • ![1, mu] := h3
  have hsum : (![1, 1] : Fin 2 → K) = ![1, 0] + ![0, 1] := by
    funext i
    fin_cases i <;> simp
  have hlam : (![1, lam] : Fin 2 → K) = ![1, 0] + lam • ![0, 1] := by
    funext i
    fin_cases i <;> simp
  rw [hsum, map_add, h0', h1'] at h2'
  rw [hlam, map_add, map_smul, h0', h1'] at h3'
  have a0 : c0 * 1 + c1 * 0 = c2 * (1 + 0) := congrFun h2' 0
  have a1 : c0 * 0 + c1 * 1 = c2 * (0 + 1) := congrFun h2' 1
  have b0 : c0 * 1 + lam * (c1 * 0) = c3 * 1 := congrFun h3' 0
  have b1 : c0 * 0 + lam * (c1 * 1) = c3 * mu := congrFun h3' 1
  exact mul_left_cancel₀ hc0 (by linear_combination b1 + lam * (a0 - a1) - mu * b0)

end Lines

/-! ## Section 4. The grid instances: no complete discrete invariant for `r ≥ 2` parameters -/

section Grid

variable (K : Type) [Field K]

/-- First coordinate of a grade of the square grid. -/
def gridX (n : ℕ) (q : Fin n × Fin n) : ℕ := q.1

/-- Second coordinate of a grade of the square grid. -/
def gridY (n : ℕ) (q : Fin n × Fin n) : ℕ := q.2

/-- The first coordinate is monotone. -/
theorem gridX_mono (n : ℕ) : Monotone (gridX n) := fun _ _ h => h.1

/-- The second coordinate is monotone. -/
theorem gridY_mono (n : ℕ) : Monotone (gridY n) := fun _ _ h => h.2

/-- The two-parameter four-line module with parameter `λ` over the grid `Fin 4 × Fin 4`. -/
def fourLine (lam : K) : PersMod K (Fin 4 × Fin 4) :=
  lineModule K (gridX_mono 4) (gridY_mono 4) (fourLineVec K lam)

/-- **All four-line modules with `λ ≠ 1` have the same rank invariant.** -/
theorem rankInv_fourLine (lam : K) (hl : lam ≠ 1) {s t : Fin 4 × Fin 4} (h : s ≤ t) :
    rankInv (fourLine K lam) h = lineDim 4 s.1 s.2 :=
  rankInv_lineModule (gridX_mono 4) (gridY_mono 4) (fourLineVec K lam) (fun q => q.1.isLt)
    (fun q => q.2.isLt) (fourLineVec_ne_zero lam) (fourLineVec_adjacent lam hl) h

/-- **Isomorphic four-line modules have equal parameters.** -/
theorem fourLine_param_eq (lam mu : K) (e : PersIso (fourLine K lam) (fourLine K mu)) :
    lam = mu := by
  have key : ∀ a b : K, a ≠ 1 → PersIso (fourLine K a) (fourLine K b) → a = b := by
    intro a b ha e'
    refine fourLine_param_eq_of_iso (gridX_mono 4) (gridY_mono 4) (3, 3) (by decide) (by decide)
      (by decide) (fun t => (t, Fin.rev t)) (fun t => ⟨?_, ?_⟩) (fun t => rfl) (fun t => ?_) a b
      ha e'
    · exact Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 t.isLt)
    · exact Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 (Fin.rev t).isLt)
    · show (t : ℕ) + (Fin.rev t : ℕ) + 1 = 4
      rw [Fin.val_rev]
      omega
  by_cases hl : lam = 1
  · by_cases hm : mu = 1
    · rw [hl, hm]
    · exact (key mu lam hm e.symm).symm
  · exact key lam mu hl e

/-- **The four-line family realizes a continuous modulus**: `fourLine λ ≅ fourLine μ` exactly when
`λ = μ`. -/
theorem fourLine_iso_iff (lam mu : K) :
    Nonempty (PersIso (fourLine K lam) (fourLine K mu)) ↔ lam = mu := by
  constructor
  · rintro ⟨e⟩
    exact fourLine_param_eq K lam mu e
  · rintro rfl
    exact ⟨PersIso.refl _⟩

/-- **The rank invariant is not a complete invariant of two-parameter persistence modules**: for
any scalar `a ∉ {0, 1}` the modules `fourLine 0` and `fourLine a` have equal rank invariants but
are not isomorphic. -/
theorem rank_invariant_incomplete (a : K) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ M N : PersMod K (Fin 4 × Fin 4), (∀ s t (h : s ≤ t), rankInv M h = rankInv N h) ∧
      ¬ Nonempty (PersIso M N) :=
  ⟨fourLine K 0, fourLine K a,
    fun _ _ h => (rankInv_fourLine K 0 zero_ne_one h).trans (rankInv_fourLine K a h1 h).symm,
    fun he => h0 ((fourLine_iso_iff K 0 a).1 he).symm⟩

/-- **A complete invariant is injective on the parameter line** (Carlsson–Zomorodian): any
isomorphism invariant `Φ` of two-parameter modules that separates isomorphism classes takes
pairwise distinct values on the family `fourLine λ`, `λ ∈ K`. -/
theorem complete_invariant_injective {D : Type} (Φ : PersMod K (Fin 4 × Fin 4) → D)
    (hΦ : ∀ M N, Φ M = Φ N → Nonempty (PersIso M N)) :
    Function.Injective fun lam : K => Φ (fourLine K lam) :=
  fun lam mu h => (fourLine_iso_iff K lam mu).1 (hΦ _ _ h)

/-- **No complete discrete invariant in two parameters**: over an infinite field there is no
complete invariant of two-parameter persistence modules with values in a finite set. -/
theorem no_finite_complete_invariant [Infinite K] {D : Type} [Finite D]
    (Φ : PersMod K (Fin 4 × Fin 4) → D) : ¬ ∀ M N, Φ M = Φ N → Nonempty (PersIso M N) :=
  fun hΦ => not_injective_infinite_finite _ (complete_invariant_injective K Φ hΦ)

/-- The first coordinate index of the `r`-parameter grid (`r ≥ 2`). -/
def idx0 {r : ℕ} (hr : 2 ≤ r) : Fin r := ⟨0, by omega⟩

/-- The second coordinate index of the `r`-parameter grid (`r ≥ 2`). -/
def idx1 {r : ℕ} (hr : 2 ≤ r) : Fin r := ⟨1, by omega⟩

/-- Coordinate functions of the grid `(Fin 4)ʳ` are monotone. -/
theorem coord_mono (r : ℕ) (i : Fin r) :
    Monotone fun q : Fin r → Fin 4 => ((q i : Fin 4) : ℕ) :=
  fun _ _ h => Fin.le_iff_val_le_val.1 (h i)

/-- The `r`-parameter four-line module (`r ≥ 2`): the two-parameter module pulled back along the
first two coordinates of the grid `(Fin 4)ʳ`. -/
def fourLineMulti (r : ℕ) (hr : 2 ≤ r) (lam : K) : PersMod K (Fin r → Fin 4) :=
  lineModule K (coord_mono r (idx0 hr)) (coord_mono r (idx1 hr)) (fourLineVec K lam)

/-- **Cross-ratio rigidity in `r ≥ 2` parameters.** -/
theorem fourLineMulti_param_eq (r : ℕ) (hr : 2 ≤ r) (lam mu : K)
    (e : PersIso (fourLineMulti K r hr lam) (fourLineMulti K r hr mu)) : lam = mu := by
  have h01 : idx1 hr ≠ idx0 hr := by
    intro h
    exact absurd (congrArg Fin.val h) Nat.one_ne_zero
  have hqt : ∀ t : Fin 4, (fun i : Fin r =>
      if i = idx0 hr then t else if i = idx1 hr then Fin.rev t else 0) ≤ fun _ => 3 := by
    intro t i
    exact Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 (Fin.isLt _))
  have hxqt : ∀ t : Fin 4, (((fun i : Fin r =>
      if i = idx0 hr then t else if i = idx1 hr then Fin.rev t else 0) (idx0 hr) : Fin 4) : ℕ) =
      t := by
    intro t
    simp
  have hyqt : ∀ t : Fin 4, (((fun i : Fin r =>
      if i = idx0 hr then t else if i = idx1 hr then Fin.rev t else 0) (idx0 hr) : Fin 4) : ℕ) +
      (((fun i : Fin r =>
        if i = idx0 hr then t else if i = idx1 hr then Fin.rev t else 0) (idx1 hr) : Fin 4) : ℕ) +
      1 = 4 := by
    intro t
    simp only [↓reduceIte, h01, Fin.val_rev]
    omega
  have key : ∀ a b : K, a ≠ 1 → PersIso (fourLineMulti K r hr a) (fourLineMulti K r hr b) →
      a = b := fun a b ha e' =>
    fourLine_param_eq_of_iso (coord_mono r (idx0 hr)) (coord_mono r (idx1 hr)) (fun _ => 3)
      (show 4 < 3 + 3 + 1 by omega) (show 3 < 4 by omega) (show 3 + 1 ≤ 4 by omega) _ hqt hxqt hyqt
      a b ha e'
  by_cases hl : lam = 1
  · by_cases hm : mu = 1
    · rw [hl, hm]
    · exact (key mu lam hm e.symm).symm
  · exact key lam mu hl e

/-- **No complete discrete invariant for `r ≥ 2` parameters** (Carlsson–Zomorodian): over an
infinite field and for every `r ≥ 2`, no invariant of `r`-parameter persistence modules with
values in a finite set separates isomorphism classes. -/
theorem multiparameter_no_finite_complete_invariant (r : ℕ) (hr : 2 ≤ r) [Infinite K] {D : Type}
    [Finite D] (Φ : PersMod K (Fin r → Fin 4) → D) :
    ¬ ∀ M N, Φ M = Φ N → Nonempty (PersIso M N) := by
  intro hΦ
  have hinj : Function.Injective fun lam : K => Φ (fourLineMulti K r hr lam) := by
    intro lam mu h
    obtain ⟨e⟩ := hΦ _ _ h
    exact fourLineMulti_param_eq K r hr lam mu e
  exact not_injective_infinite_finite _ hinj

end Grid

/-! ## Section 5. The three-line module and its signed rank barcode -/

section ThreeLine

/-- The three lines `K · e₁`, `K · (e₁ + e₂)`, `K · e₂` of the plane. -/
def threeLineVec (K : Type) [Field K] : Fin 3 → Fin 2 → K :=
  ![![1, 0], ![1, 1], ![0, 1]]

/-- The three lines are nonzero. -/
theorem threeLineVec_ne_zero (K : Type) [Field K] (t : Fin 3) : threeLineVec K t ≠ 0 := by
  intro h
  fin_cases t
  · have h0 := congrFun h 0
    simp [threeLineVec] at h0
  · have h0 := congrFun h 0
    simp [threeLineVec] at h0
  · have h0 := congrFun h 1
    simp [threeLineVec] at h0

/-- Adjacent lines of the three-line arrangement are distinct. -/
theorem threeLineVec_adjacent (K : Type) [Field K] (t t' : Fin 3) (htt : (t' : ℕ) = t + 1) :
    threeLineVec K t 0 * threeLineVec K t' 1 - threeLineVec K t 1 * threeLineVec K t' 0 ≠ 0 := by
  fin_cases t <;> fin_cases t' <;> simp [threeLineVec] at htt ⊢

/-- The **three-line module** over the grid `Fin 3 × Fin 3`: the lines `K · e₁`, `K · (e₁ + e₂)`,
`K · e₂` are born at `(0, 2)`, `(1, 1)`, `(2, 0)` and included in `K²`.  It is supported on the
upper set `{x + y ≥ 2}` with dimensions `1` on the antidiagonal and `2` above it. -/
def threeLine (K : Type) [Field K] : PersMod K (Fin 3 × Fin 3) :=
  lineModule K (gridX_mono 3) (gridY_mono 3) (threeLineVec K)

/-- The rank invariant of the three-line module. -/
theorem rankInv_threeLine (K : Type) [Field K] {s t : Fin 3 × Fin 3} (h : s ≤ t) :
    rankInv (threeLine K) h = lineDim 3 s.1 s.2 :=
  rankInv_lineModule (gridX_mono 3) (gridY_mono 3) (threeLineVec K) (fun q => q.1.isLt)
    (fun q => q.2.isLt) (threeLineVec_ne_zero K) (threeLineVec_adjacent K) h

/-- The top row `[0, 2] × [2, 2]`. -/
def tlR1 : Seg (Fin 3 × Fin 3) := ⟨(0, 2), (2, 2), by decide⟩

/-- The upper right square `[1, 2] × [1, 2]`. -/
def tlR2 : Seg (Fin 3 × Fin 3) := ⟨(1, 1), (2, 2), by decide⟩

/-- The right column `[2, 2] × [0, 2]`. -/
def tlR3 : Seg (Fin 3 × Fin 3) := ⟨(2, 0), (2, 2), by decide⟩

/-- The top right corner `[2, 2] × [2, 2]`. -/
def tlR4 : Seg (Fin 3 × Fin 3) := ⟨(2, 2), (2, 2), by decide⟩

/-- The signed barcode of the three-line module:
`+ [0,2]×[2,2] + [1,2]×[1,2] + [2,2]×[0,2] - [2,2]×[2,2]`. -/
def threeLineCoeff : Seg (Fin 3 × Fin 3) → ℤ :=
  Pi.single tlR1 1 + Pi.single tlR2 1 + Pi.single tlR3 1 + Pi.single tlR4 (-1)

/-- Kernel-checked: on all `36` comparable pairs `s ≤ t` of the grid, the dimension function of the
three-line module is the signed sum of the four rectangle rank functions. -/
theorem threeLine_decide :
    ∀ st : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), st.1 ≤ st.2 →
      (lineDim 3 st.1.1 st.1.2 : ℤ) =
        (if tlR1.lo ≤ st.1 ∧ st.2 ≤ tlR1.hi then 1 else 0) +
          (if tlR2.lo ≤ st.1 ∧ st.2 ≤ tlR2.hi then 1 else 0) +
          (if tlR3.lo ≤ st.1 ∧ st.2 ≤ tlR3.hi then 1 else 0) -
          (if tlR4.lo ≤ st.1 ∧ st.2 ≤ tlR4.hi then 1 else 0) := by
  decide

/-- The grid `Fin 3 × Fin 3` has exactly `36` segments. -/
theorem card_seg_grid3 : Fintype.card (Seg (Fin 3 × Fin 3)) = 36 := by
  decide

/-- The signed barcode `threeLineCoeff` has rank function the dimension function of the
three-line module. -/
theorem threeLine_upSum (x : Seg (Fin 3 × Fin 3)) :
    upSum threeLineCoeff x = (lineDim 3 x.lo.1 x.lo.2 : ℤ) := by
  unfold threeLineCoeff
  rw [upSum_add, upSum_add, upSum_add, upSum_single, upSum_single, upSum_single, upSum_single,
    threeLine_decide (x.lo, x.hi) x.le]
  simp only [Seg.le_def]
  have hneg : (if tlR4.lo ≤ x.lo ∧ x.hi ≤ tlR4.hi then (-1 : ℤ) else 0) =
      -(if tlR4.lo ≤ x.lo ∧ x.hi ≤ tlR4.hi then (1 : ℤ) else 0) := by
    split_ifs <;> simp
  rw [hneg]
  ring

/-- **Signed rank barcode of the three-line module** (Botnan–Oppermann–Oudot): its rank invariant
is `rk[0,2]×[2,2] + rk[1,2]×[1,2] + rk[2,2]×[0,2] - rk[2,2]×[2,2]`. -/
theorem threeLine_signed_barcode (K : Type) [Field K] {s t : Fin 3 × Fin 3} (h : s ≤ t) :
    (rankInv (threeLine K) h : ℤ) =
      segRank tlR1 ⟨s, t, h⟩ + segRank tlR2 ⟨s, t, h⟩ + segRank tlR3 ⟨s, t, h⟩ -
        segRank tlR4 ⟨s, t, h⟩ := by
  rw [rankInv_threeLine, threeLine_decide (s, t) h]
  rfl

/-- **Uniqueness of the signed barcode of the three-line module**: any integer combination of
rectangle rank functions equal to its rank invariant has exactly the coefficients
`threeLineCoeff`. -/
theorem threeLine_coeff_unique (c : Seg (Fin 3 × Fin 3) → ℤ)
    (hc : ∀ x, upSum c x = (lineDim 3 x.lo.1 x.lo.2 : ℤ)) : c = threeLineCoeff :=
  upSum_injective (funext fun x => (hc x).trans (threeLine_upSum x).symm)

/-- The coefficient of the corner rectangle `[2,2]×[2,2]` is `-1`. -/
theorem threeLineCoeff_corner : threeLineCoeff tlR4 = -1 := by
  decide

/-- **No positive rectangle barcode**: the rank invariant of the three-line module is not the rank
invariant of any rectangle-decomposable module; equivalently there is no decomposition
`rk = ∑ A R · rk_R` with multiplicities `A R ∈ ℕ`.  The negative bar is forced. -/
theorem threeLine_no_positive_barcode :
    ¬ ∃ A : Seg (Fin 3 × Fin 3) → ℕ,
      upSum (fun y => (A y : ℤ)) = fun x => (lineDim 3 x.lo.1 x.lo.2 : ℤ) :=
  no_positive_decomposition _ threeLineCoeff (funext threeLine_upSum) tlR4
    (by rw [threeLineCoeff_corner]; decide)

end ThreeLine

/-! ## Section 6. Persistence modules as multigraded modules over `K[x₁, …, x_r]` -/

section Graded

variable {K : Type} [Field K] {r : ℕ} (M : PersMod K (Fin r → ℕ))

/-- The total space `⊕_v M_v` of an `ℕʳ`-indexed persistence module. -/
abbrev Tot : Type := DirectSum (Fin r → ℕ) fun v => M.V v

omit [Field K] in
/-- Adding an exponent vector increases the grade. -/
theorem le_add_exp (v : Fin r → ℕ) (a : Fin r →₀ ℕ) : v ≤ v + ⇑a :=
  fun _ => Nat.le_add_right _ _

/-- Homogeneous elements only depend on the target grade up to equality. -/
theorem lof_map_congr {v w w' : Fin r → ℕ} (h : w = w') (hw : v ≤ w) (hw' : v ≤ w')
    (x : M.V v) :
    DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) w (M.map hw x) =
      DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) w' (M.map hw' x) := by
  subst h
  rfl

/-- Multiplication by the monomial `x^a` on the total space: the transition maps
`M_v → M_{v + a}` on each homogeneous piece. -/
noncomputable def shiftEnd (a : Fin r →₀ ℕ) : Module.End K (Tot M) :=
  DirectSum.toModule K (Fin r → ℕ) (Tot M) fun v =>
    (DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) (v + ⇑a)).comp (M.map (le_add_exp v a))

/-- The monomial `x^a` acts on a homogeneous element by the transition map. -/
theorem shiftEnd_lof (a : Fin r →₀ ℕ) (v : Fin r → ℕ) (x : M.V v) :
    shiftEnd M a (DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) v x) =
      DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) (v + ⇑a) (M.map (le_add_exp v a) x) := by
  unfold shiftEnd
  rw [DirectSum.toModule_lof]
  rfl

/-- The monomial `x^0` acts as the identity. -/
theorem shiftEnd_zero : shiftEnd M 0 = 1 := by
  apply DirectSum.linearMap_ext
  intro v
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, shiftEnd_lof, LinearMap.comp_apply]
  have h0 : v + ⇑(0 : Fin r →₀ ℕ) = v := by simp
  rw [lof_map_congr M h0 (le_add_exp v 0) le_rfl, M.map_id]
  rfl

/-- The monomials act multiplicatively: `x^(a + b) = x^a · x^b`. -/
theorem shiftEnd_add (a b : Fin r →₀ ℕ) : shiftEnd M (a + b) = shiftEnd M a * shiftEnd M b := by
  apply DirectSum.linearMap_ext
  intro v
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, shiftEnd_lof, LinearMap.comp_apply]
  show _ = shiftEnd M a (shiftEnd M b (DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) v x))
  rw [shiftEnd_lof, shiftEnd_lof, M.map_comp]
  have h0 : v + ⇑(a + b) = v + ⇑b + ⇑a := by
    funext i
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact lof_map_congr M h0 _ _ x

/-- The action of the monoid of monomials on the total space. -/
noncomputable def shiftHom : Multiplicative (Fin r →₀ ℕ) →* Module.End K (Tot M) where
  toFun a := shiftEnd M (Multiplicative.toAdd a)
  map_one' := shiftEnd_zero M
  map_mul' a b := shiftEnd_add M (Multiplicative.toAdd a) (Multiplicative.toAdd b)

/-- **The Carlsson–Zomorodian correspondence (object level).**  The polynomial ring
`K[x₁, …, x_r]` acts on the total space of an `r`-parameter persistence module, each monomial
acting through the transition maps. -/
noncomputable def gradedAction : MvPolynomial (Fin r) K →ₐ[K] Module.End K (Tot M) :=
  AddMonoidAlgebra.lift K (Module.End K (Tot M)) (Fin r →₀ ℕ) (shiftHom M)

/-- **Monomials act by transition maps**: `(c x^a) · m = c · M(v ≤ v + a)(m)` for `m ∈ M_v`.  In
particular the action is graded: `x^a M_v ⊆ M_{v + a}`. -/
theorem gradedAction_monomial (a : Fin r →₀ ℕ) (c : K) (v : Fin r → ℕ) (x : M.V v) :
    gradedAction M (MvPolynomial.monomial a c)
        (DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) v x) =
      DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) (v + ⇑a) (c • M.map (le_add_exp v a) x) := by
  have h1 : gradedAction M (MvPolynomial.monomial a c) = c • shiftEnd M a := by
    rw [← MvPolynomial.single_eq_monomial]
    exact AddMonoidAlgebra.lift_single (shiftHom M) a c
  rw [h1, LinearMap.smul_apply, shiftEnd_lof, map_smul]

/-- The variable `xᵢ` acts by the transition map `M_v → M_{v + eᵢ}`. -/
theorem gradedAction_X (i : Fin r) (v : Fin r → ℕ) (x : M.V v) :
    gradedAction M (MvPolynomial.X i) (DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) v x) =
      DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) (v + ⇑(Finsupp.single i 1))
        (M.map (le_add_exp v (Finsupp.single i 1)) x) := by
  have h := gradedAction_monomial M (Finsupp.single i 1) 1 v x
  rw [one_smul] at h
  exact h

/-- The multigraded `K[x₁, …, x_r]`-module structure on the total space of a persistence
module. -/
@[instance_reducible]
noncomputable def gradedModule : Module (MvPolynomial (Fin r) K) (Tot M) :=
  Module.compHom (Tot M) (gradedAction M).toRingHom

/-- **The persistence module is recovered from its multigraded module**: for `v ≤ w` the
transition map `M_v → M_w` is the action of the monomial `x^(w - v)` on the homogeneous piece of
degree `v`. -/
theorem gradedAction_transition (v w : Fin r → ℕ) (h : v ≤ w) (x : M.V v) :
    gradedAction M (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (w - v)) 1)
        (DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) v x) =
      DirectSum.lof K (Fin r → ℕ) (fun v => M.V v) w (M.map h x) := by
  rw [gradedAction_monomial, one_smul]
  have h0 : v + ⇑(Finsupp.equivFunOnFinite.symm (w - v)) = w := by
    funext i
    have hi : v i ≤ w i := h i
    simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.add_apply, Pi.sub_apply]
    omega
  exact lof_map_congr M h0 _ h x

end Graded

end PNP.MultigradedSyzygyAndSignedBarcodeCore
