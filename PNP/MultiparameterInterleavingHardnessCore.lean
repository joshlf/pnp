/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic

/-!
# Multiparameter interleaving distance: constrained invertibility and `< 3`-inapproximability

This module formalizes the reduction chain behind the hardness of the interleaving distance of
two-parameter persistence modules, following

* Håvard Bakke Bjerkevik, Magnus Bakke Botnan, and Michael Kerber, *Computing the interleaving
  distance is NP-hard*, Found. Comput. Math. 20 (2020), 1237–1271,
  `doi:10.1007/s10208-019-09442-y`;
* Håvard Bakke Bjerkevik and Magnus Bakke Botnan, *Computational complexity of the interleaving
  distance*, 34th International Symposium on Computational Geometry (SoCG 2018), LIPIcs 99,
  13:1–13:15, `doi:10.4230/LIPIcs.SoCG.2018.13`;
* Michael Lesnick, *The theory of the interleaving distance on multidimensional persistence
  modules*, Found. Comput. Math. 15 (2015), 613–650, `doi:10.1007/s10208-015-9255-y`
  (interleavings and the interleaving distance).

## Contents

1. **Persistence modules and interleavings** (`PersMod`, `Shift`, `ShiftHom`, `Interleaving`,
   `IsInterleaved`, `IsInterleaved.mono`): persistence modules as functors on an arbitrary
   preorder, `ε`-interleavings relative to an abstract shift, and their monotonicity in `ε`.
2. **Interval sums and the matrix calculus** (`intervalSum`, `HomOK`, `MatInterleaved`,
   `isInterleaved_of_matInterleaved`, `matInterleaved_of_isInterleaved`,
   `isInterleaved_iff_matInterleaved`): direct sums `⊕ᵢ k[X i]` of interval modules, and the
   theorem that their interleavings are exactly pairs of matrices respecting the combinatorial
   `HomOK` condition (soundness for all order-convex families, completeness whenever the pairwise
   intersections `X i ∩ Y j (ε)` are upward directed).  This calculus is reused by the companion
   modules on rectangle stability and on signed barcodes.
3. **Staircase-decomposable modules** (`upperSum_isInterleaved_iff`): for upper sets, an
   `ε`-interleaving is a pair of mutually inverse matrices supported on the containments
   `X i + ε ⊆ Y j` and `Y j + ε ⊆ X i` (Bjerkevik–Botnan–Kerber, Lemmas 9–12).
4. **`CI ≤ 1-Interleaving` with a `1`-versus-`3` gap** (`CIInstance`, `CISolvable`, `ciModuleM`,
   `ciModuleN`, `ci_gridInterleaved_iff`, `ci_interleavingDistance`, `ci_approx_lt_three_iff`):
   to a constrained invertibility instance we attach two finite sums of staircase modules over the
   integer grid `ℤ × ℤ` whose interleaving distance is `1` if the instance is solvable and `3`
   otherwise (Theorems 6 and 13 of Bjerkevik–Botnan–Kerber).
5. **`GCI ≤ CI`** (`exists_square_completion`, `gciToCI`, `gciSolvable_iff_ciSolvable`): Lemmas 1
   and 2 of Bjerkevik–Botnan–Kerber.
6. **`3-SAT ≤ GCI`** (`satGCI`, `satisfiable_of_gciSolvable`, `gciSolvable_of_satisfiable`): the
   variable and clause gadgets, Lemmas 3 and 4, over an arbitrary field.
7. **The chain and inapproximability** (`satisfiable_iff_ciSolvable`,
   `satisfiable_iff_interleavingDistanceLeOne`, `sat_interleavingDistance`,
   `interleaving_oracle_decides_threeSAT`, `approx_oracle_decides_threeSAT`, `satCI_card`).
8. **Concrete witnesses** over `ZMod 2` checked by kernel evaluation (`bbkExampleCI_solvable`,
   `bbkBadCI_not_solvable`, `sat_gap_witness`, `gadget_decide_witnesses`).

## Scope of the formalization

* The indexing poset of Sections 4–8 is the integer grid `ℤ × ℤ` with integer shifts, and all
  modules are finite sums of staircase modules with finitely many corners; the interleaving
  distance is correspondingly the least integer shift (`IsInterleavingDistance`).
* The staircases use one corner per row index and one per column index (`2 |ι|` corners), a
  streamlined variant of the corner-shifting construction of Bjerkevik–Botnan–Kerber that realizes
  the same directed shift distances (`1` on free entries, `3` on constrained ones).
* Numbered references (Lemma 1, Theorem 13, …) follow the numbering of the authors' manuscript
  of the cited article.
* The reductions are explicit many-one reductions with a linear size bound (`satCI_card`) and
  machine-checked correctness.  We do not formalize a machine model of polynomial time, so
  "`NP`-hardness" is expressed as: every exact decision procedure for `1`-interleaving, and every
  `c`-approximation of the interleaving distance with `c < 3`, decides 3-SAT through these
  reductions.

## Related Lean developments

One-parameter persistence, the isometry theorem, and rank invariants have been developed in Lean 4
in `https://github.com/google-deepmind/formal-papers` (`PersistentHomology/*`),
`https://github.com/facebookresearch/atlas-lean` (`PersistenceConverseStability`,
`MultigradedBetti`), `https://github.com/TauCetiProject/TauCeti` (`Persistence/Module`), and
`https://github.com/quantum-atlas-ai/qatlib` (`PersistentNullity`).  The present module is
independent of these developments and treats the multiparameter interleaving distance and its
hardness, which they do not cover.
-/

namespace PNP.MultiparameterInterleavingHardnessCore

open scoped BigOperators Matrix

/-! ## Section 1. Persistence modules, shifts, and interleavings over a preorder -/

section General

variable {K : Type} [Field K] {P : Type} [Preorder P]

/-- A persistence module over a preorder `P` with coefficients in the field `K`: a functor from the
poset category `P` to `K`-vector spaces, given by a family of vector spaces `V p` and functorial
transition maps `map : V p → V q` for `p ≤ q`. -/
structure PersMod (K : Type) [Field K] (P : Type) [Preorder P] where
  -- The vector space at the grade `p`.
  V : P → Type
  [instACG : ∀ p, AddCommGroup (V p)]
  [instMod : ∀ p, Module K (V p)]
  -- The transition map along `p ≤ q`.
  map : ∀ {p q : P}, p ≤ q → V p →ₗ[K] V q
  -- Transition maps along `p ≤ p` are identities.
  map_id : ∀ (p : P) (x : V p), map (le_refl p) x = x
  -- Transition maps compose.
  map_comp : ∀ {p q r : P} (h₁ : p ≤ q) (h₂ : q ≤ r) (x : V p),
    map h₂ (map h₁ x) = map (h₁.trans h₂) x

attribute [instance] PersMod.instACG PersMod.instMod

/-- A shift of the indexing preorder: a monotone inflationary self-map `p ↦ p + ε`.  All
interleaving notions below are stated relative to such a shift. -/
structure Shift (P : Type) [Preorder P] where
  -- The underlying map `p ↦ p + ε`.
  toFun : P → P
  -- Shifts are monotone.
  mono : Monotone toFun
  -- Shifts are inflationary.
  le_apply : ∀ p, p ≤ toFun p

/-- A morphism `M → N(ε)` of persistence modules: a natural family of linear maps
`M.V p → N.V (p + ε)`. -/
structure ShiftHom (s : Shift P) (M N : PersMod K P) where
  -- The component at the grade `p`.
  app : ∀ p, M.V p →ₗ[K] N.V (s.toFun p)
  -- Naturality with respect to the transition maps.
  natural : ∀ {p q : P} (h : p ≤ q) (x : M.V p),
    app q (M.map h x) = N.map (s.mono h) (app p x)

/-- An `ε`-interleaving between `M` and `N`: morphisms `f : M → N(ε)` and `g : N → M(ε)` whose two
composites are the internal `2ε`-transition morphisms of `M` and of `N`. -/
structure Interleaving (s : Shift P) (M N : PersMod K P) where
  -- The morphism `M → N(ε)`.
  f : ShiftHom s M N
  -- The morphism `N → M(ε)`.
  g : ShiftHom s N M
  -- `g(ε) ∘ f` is the `2ε`-transition morphism of `M`.
  gf : ∀ p (x : M.V p),
    g.app (s.toFun p) (f.app p x) = M.map ((s.le_apply p).trans (s.le_apply (s.toFun p))) x
  -- `f(ε) ∘ g` is the `2ε`-transition morphism of `N`.
  fg : ∀ p (y : N.V p),
    f.app (s.toFun p) (g.app p y) = N.map ((s.le_apply p).trans (s.le_apply (s.toFun p))) y

/-- `M` and `N` are `ε`-interleaved (for the shift `s` playing the role of `ε`). -/
def IsInterleaved (s : Shift P) (M N : PersMod K P) : Prop :=
  Nonempty (Interleaving s M N)

/-- Interleavings persist along larger shifts: an `ε`-interleaving induces a `δ`-interleaving for
every `δ ≥ ε`, by post-composition with the transition maps. -/
theorem IsInterleaved.mono {s s' : Shift P} {M N : PersMod K P}
    (h : ∀ p, s.toFun p ≤ s'.toFun p) (hI : IsInterleaved s M N) : IsInterleaved s' M N := by
  obtain ⟨I⟩ := hI
  refine ⟨⟨⟨fun p => (N.map (h p)).comp (I.f.app p), ?_⟩,
    ⟨fun p => (M.map (h p)).comp (I.g.app p), ?_⟩, ?_, ?_⟩⟩
  · intro p q hpq x
    simp only [LinearMap.comp_apply]
    rw [I.f.natural hpq, N.map_comp, N.map_comp]
  · intro p q hpq y
    simp only [LinearMap.comp_apply]
    rw [I.g.natural hpq, M.map_comp, M.map_comp]
  · intro p x
    simp only [LinearMap.comp_apply]
    rw [I.g.natural (h p), I.gf, M.map_comp, M.map_comp]
  · intro p y
    simp only [LinearMap.comp_apply]
    rw [I.f.natural (h p), I.fg, N.map_comp, N.map_comp]

end General

/-! ## Section 2. Direct sums of interval modules and their matrix calculus -/

section Fibers

variable {K : Type} [Field K] {P : Type} {ι κ : Type}

/-- The fibre at `p` of the direct sum `⊕ᵢ k[X i]` of interval modules, realized inside `ι → K` as
the coordinate subspace spanned by the summands whose interval contains `p`. -/
def fiber (K : Type) [Field K] (X : ι → Set P) (p : P) : Submodule K (ι → K) where
  carrier := {v | ∀ i, p ∉ X i → v i = 0}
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
/-- The transition map of `⊕ᵢ k[X i]` from grade `p` to grade `q`: the identity on the summands
alive at `q` and zero on the others. -/
noncomputable def trunc (K : Type) [Field K] (X : ι → Set P) (p q : P) :
    fiber K X p →ₗ[K] fiber K X q where
  toFun v := ⟨fun i => if q ∈ X i then (v : ι → K) i else 0, fun i hi => by simp [hi]⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext i
    by_cases h : q ∈ X i <;> simp [h]
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext i
    by_cases h : q ∈ X i <;> simp [h]

open Classical in
/-- Coordinate formula for the transition maps of an interval sum. -/
theorem trunc_apply (X : ι → Set P) (p q : P) (v : fiber K X p) (i : ι) :
    ((trunc K X p q v : fiber K X q) : ι → K) i = if q ∈ X i then (v : ι → K) i else 0 :=
  rfl

end Fibers

section IntervalSums

variable {K : Type} [Field K] {P : Type} [Preorder P] {ι κ : Type}

/-- The persistence module `⊕ᵢ k[X i]` for a family of order-convex subsets `X i` of the indexing
preorder (convexity is exactly what makes the transition maps functorial). -/
noncomputable def intervalSum (K : Type) [Field K] (X : ι → Set P)
    (hX : ∀ i, (X i).OrdConnected) : PersMod K P where
  V p := fiber K X p
  map := fun {p q} _ => trunc K X p q
  map_id p x := by
    apply Subtype.ext
    funext i
    rw [trunc_apply]
    split_ifs with h
    · rfl
    · exact (x.2 i h).symm
  map_comp {p q r} h₁ h₂ x := by
    apply Subtype.ext
    funext i
    simp only [trunc_apply]
    by_cases hr : r ∈ X i
    · by_cases hq : q ∈ X i
      · simp [hr, hq]
      · have hx : (x : ι → K) i = 0 := by
          by_contra hne
          have hp : p ∈ X i := by
            by_contra hp
            exact hne (x.2 i hp)
          exact hq ((hX i).out hp hr ⟨h₁, h₂⟩)
        simp [hr, hq, hx]
    · simp [hr]

/-- The combinatorial condition under which the interval module `k[X]` has a nonzero morphism to
the shifted interval module `k[Y](ε)`: the intersection `X ∩ Y(ε)` is nonempty, inside `Y(ε)` one
cannot leave `X` going up from `X ∩ Y(ε)`, and inside `X` one cannot leave `Y(ε)` going down from
`X ∩ Y(ε)`. -/
def HomOK (s : Shift P) (X Y : Set P) : Prop :=
  (∃ p, p ∈ X ∧ s.toFun p ∈ Y) ∧
  (∀ ⦃p q : P⦄, p ≤ q → p ∈ X → s.toFun p ∈ Y → s.toFun q ∈ Y → q ∈ X) ∧
  (∀ ⦃p q : P⦄, p ≤ q → p ∈ X → q ∈ X → s.toFun q ∈ Y → s.toFun p ∈ Y)

/-- A natural family of linear maps between the fibres of two interval sums, i.e. a morphism
`⊕ᵢ k[X i] → (⊕ⱼ k[Y j])(ε)` written without the `PersMod` wrapper. -/
structure FiberHom (K : Type) [Field K] (s : Shift P) (X : ι → Set P) (Y : κ → Set P) where
  -- The component at the grade `p`.
  app : ∀ p, fiber K X p →ₗ[K] fiber K Y (s.toFun p)
  -- Naturality with respect to the truncation maps.
  natural : ∀ {p q : P} (_ : p ≤ q) (x : fiber K X p),
    app q (trunc K X p q x) = trunc K Y (s.toFun p) (s.toFun q) (app p x)

open Classical in
/-- The grade-`p` component of the morphism of interval sums described by the matrix `c`. -/
noncomputable def matApp [Fintype ι] (s : Shift P) (X : ι → Set P) (Y : κ → Set P)
    (c : Matrix κ ι K) (p : P) : fiber K X p →ₗ[K] fiber K Y (s.toFun p) where
  toFun v := ⟨fun j => if s.toFun p ∈ Y j then ∑ i, c j i * (v : ι → K) i else 0,
    fun j hj => by simp [hj]⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext j
    by_cases h : s.toFun p ∈ Y j <;> simp [h, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    apply Subtype.ext
    funext j
    by_cases h : s.toFun p ∈ Y j <;> simp [h, Finset.mul_sum, mul_left_comm]

open Classical in
/-- Coordinate formula for `matApp`. -/
theorem matApp_apply [Fintype ι] (s : Shift P) (X : ι → Set P) (Y : κ → Set P)
    (c : Matrix κ ι K) (p : P) (v : fiber K X p) (j : κ) :
    ((matApp s X Y c p v : fiber K Y (s.toFun p)) : κ → K) j =
      if s.toFun p ∈ Y j then ∑ i, c j i * (v : ι → K) i else 0 :=
  rfl

/-- A matrix whose nonzero entries respect `HomOK` defines a morphism of interval sums. -/
noncomputable def matFiberHom [Fintype ι] (s : Shift P) (X : ι → Set P) (Y : κ → Set P)
    (c : Matrix κ ι K) (hc : ∀ j i, c j i ≠ 0 → HomOK s (X i) (Y j)) : FiberHom K s X Y where
  app p := matApp s X Y c p
  natural {p q} hpq x := by
    classical
    apply Subtype.ext
    funext j
    rw [matApp_apply, trunc_apply, matApp_apply]
    by_cases hq : s.toFun q ∈ Y j
    · simp only [hq, ↓reduceIte]
      by_cases hp : s.toFun p ∈ Y j
      · simp only [hp, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [trunc_apply]
        by_cases hci : c j i = 0
        · simp [hci]
        by_cases hxi : (x : ι → K) i = 0
        · simp [hxi]
        have hpi : p ∈ X i := by
          by_contra h
          exact hxi (x.2 i h)
        simp only [(hc j i hci).2.1 hpq hpi hp hq, ↓reduceIte]
      · simp only [hp, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [trunc_apply]
        by_cases hci : c j i = 0
        · simp [hci]
        by_cases hxi : (x : ι → K) i = 0
        · simp [hxi]
        have hpi : p ∈ X i := by
          by_contra h
          exact hxi (x.2 i h)
        by_cases hqi : q ∈ X i
        · exact absurd ((hc j i hci).2.2 hpq hpi hqi hq) hp
        · simp [hqi]
    · simp only [hq, ↓reduceIte]

open Classical in
/-- Coordinate formula for the composite of two matrix morphisms. -/
theorem matApp_matApp [Fintype ι] [Fintype κ] (s : Shift P) (X : ι → Set P) (Y : κ → Set P)
    (c : Matrix κ ι K) (d : Matrix ι κ K) (p : P) (v : fiber K X p) (i' : ι) :
    ((matApp s Y X d (s.toFun p) (matApp s X Y c p v) : fiber K X _) : ι → K) i' =
      if s.toFun (s.toFun p) ∈ X i' then
        ∑ i, (∑ j, if s.toFun p ∈ Y j then d i' j * c j i else 0) * (v : ι → K) i
      else 0 := by
  rw [matApp_apply]
  by_cases h : s.toFun (s.toFun p) ∈ X i'
  · simp only [h, ↓reduceIte]
    simp only [matApp_apply, mul_ite, mul_zero, Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  · simp only [h, ↓reduceIte]

open Classical in
/-- Matrix-level `ε`-interleavings of two interval sums: a pair of matrices `c : X → Y(ε)` and
`d : Y → X(ε)` whose nonzero entries respect `HomOK` and whose pointwise composites are the
internal `2ε`-transition morphisms.  This is the "interleavings as pairs of matrices" calculus of
Bjerkevik and of Bjerkevik–Botnan–Kerber. -/
def MatInterleaved (K : Type) [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Shift P) (X : ι → Set P) (Y : κ → Set P) : Prop :=
  ∃ (c : Matrix κ ι K) (d : Matrix ι κ K),
    (∀ j i, c j i ≠ 0 → HomOK s (X i) (Y j)) ∧
    (∀ i j, d i j ≠ 0 → HomOK s (Y j) (X i)) ∧
    (∀ p i i', p ∈ X i → s.toFun (s.toFun p) ∈ X i' →
      (∑ j, if s.toFun p ∈ Y j then d i' j * c j i else 0) = if i = i' then 1 else 0) ∧
    (∀ p j j', p ∈ Y j → s.toFun (s.toFun p) ∈ Y j' →
      (∑ i, if s.toFun p ∈ X i then c j' i * d i j else 0) = if j = j' then 1 else 0)

/-- Soundness of the matrix calculus: a matrix-level interleaving yields a genuine interleaving
of the persistence modules `⊕ᵢ k[X i]` and `⊕ⱼ k[Y j]`. -/
theorem isInterleaved_of_matInterleaved [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Shift P) (X : ι → Set P) (Y : κ → Set P) (hX : ∀ i, (X i).OrdConnected)
    (hY : ∀ j, (Y j).OrdConnected) (h : MatInterleaved K s X Y) :
    IsInterleaved s (intervalSum K X hX) (intervalSum K Y hY) := by
  classical
  obtain ⟨c, d, hc, hd, hgf, hfg⟩ := h
  let F := matFiberHom s X Y c hc
  let G := matFiberHom s Y X d hd
  refine ⟨⟨⟨F.app, F.natural⟩, ⟨G.app, G.natural⟩, ?_, ?_⟩⟩
  · intro p (x : fiber K X p)
    apply Subtype.ext
    funext i'
    show ((matApp s Y X d (s.toFun p) (matApp s X Y c p x) : fiber K X _) : ι → K) i' =
      ((trunc K X p _ x : fiber K X _) : ι → K) i'
    rw [matApp_matApp, trunc_apply]
    by_cases h : s.toFun (s.toFun p) ∈ X i'
    · simp only [h, ↓reduceIte]
      have hterm : ∀ i ∈ Finset.univ,
          (∑ j, if s.toFun p ∈ Y j then d i' j * c j i else 0) * (x : ι → K) i =
            (if i = i' then 1 else 0) * (x : ι → K) i := by
        intro i _
        by_cases hxi : (x : ι → K) i = 0
        · simp [hxi]
        · have hpi : p ∈ X i := by
            by_contra h'
            exact hxi (x.2 i h')
          rw [hgf p i i' hpi h]
      rw [Finset.sum_congr rfl hterm]
      simp
    · simp only [h, ↓reduceIte]
  · intro p (y : fiber K Y p)
    apply Subtype.ext
    funext j'
    show ((matApp s X Y c (s.toFun p) (matApp s Y X d p y) : fiber K Y _) : κ → K) j' =
      ((trunc K Y p _ y : fiber K Y _) : κ → K) j'
    rw [matApp_matApp, trunc_apply]
    by_cases h : s.toFun (s.toFun p) ∈ Y j'
    · simp only [h, ↓reduceIte]
      have hterm : ∀ j ∈ Finset.univ,
          (∑ i, if s.toFun p ∈ X i then c j' i * d i j else 0) * (y : κ → K) j =
            (if j = j' then 1 else 0) * (y : κ → K) j := by
        intro j _
        by_cases hyj : (y : κ → K) j = 0
        · simp [hyj]
        · have hpj : p ∈ Y j := by
            by_contra h'
            exact hyj (y.2 j h')
          rw [hfg p j j' hpj h]
      rw [Finset.sum_congr rfl hterm]
      simp
    · simp only [h, ↓reduceIte]

/-- The `i`-th standard basis vector, as an element of the fibre at a grade `p ∈ X i`. -/
def unitVec (K : Type) [Field K] [DecidableEq ι] (X : ι → Set P) {p : P} {i : ι}
    (hp : p ∈ X i) : fiber K X p :=
  ⟨Pi.single i 1, fun i' hi' => by
    have hne : i' ≠ i := fun h => hi' (h ▸ hp)
    simp [hne]⟩

omit [Preorder P] in
/-- Coordinates of a standard basis vector of a fibre. -/
theorem unitVec_apply [DecidableEq ι] (X : ι → Set P) {p : P} {i : ι} (hp : p ∈ X i) (i' : ι) :
    ((unitVec K X hp : fiber K X p) : ι → K) i' = if i' = i then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

omit [Preorder P] in
/-- Truncation carries a basis vector to the corresponding basis vector while its summand lives. -/
theorem trunc_unitVec [DecidableEq ι] (X : ι → Set P) {p q : P} {i : ι} (hp : p ∈ X i)
    (hq : q ∈ X i) : trunc K X p q (unitVec K X hp) = unitVec K X hq := by
  classical
  apply Subtype.ext
  funext i'
  rw [trunc_apply, unitVec_apply, unitVec_apply]
  by_cases h : i' = i
  · subst h
    simp [hq]
  · simp [h]

omit [Preorder P] in
/-- Truncation kills a basis vector once its summand has died. -/
theorem trunc_unitVec_of_notMem [DecidableEq ι] (X : ι → Set P) {p q : P} {i : ι} (hp : p ∈ X i)
    (hq : q ∉ X i) : trunc K X p q (unitVec K X hp) = 0 := by
  classical
  apply Subtype.ext
  funext i'
  rw [trunc_apply, unitVec_apply]
  by_cases h : i' = i
  · subst h
    simp [hq]
  · simp [h]

omit [Preorder P] in
open Classical in
/-- Every element of a fibre is the combination of the basis vectors of the summands alive there. -/
theorem fiber_eq_sum [Fintype ι] [DecidableEq ι] (X : ι → Set P) {p : P} (v : fiber K X p) :
    v = ∑ i, (v : ι → K) i • (if h : p ∈ X i then unitVec K X h else 0) := by
  apply Subtype.ext
  funext i'
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single i']
  · by_cases h : p ∈ X i'
    · simp [h, unitVec_apply]
    · simp [h, v.2 i' h]
  · intro i _ hne
    by_cases h : p ∈ X i
    · simp [h, unitVec_apply, hne.symm]
    · simp [h]
  · simp

/-- The intersection `X ∩ Y(ε)` is upward directed.  This is the connectivity hypothesis under
which morphisms `k[X] → k[Y](ε)` are scalars; it holds for upper sets, for rectangles, and for
triangles in a lattice-ordered grid. -/
def MeetDirected (s : Shift P) (X Y : Set P) : Prop :=
  ∀ ⦃p q : P⦄, p ∈ X → s.toFun p ∈ Y → q ∈ X → s.toFun q ∈ Y →
    ∃ r, p ≤ r ∧ q ≤ r ∧ r ∈ X ∧ s.toFun r ∈ Y

/-- Along `p ≤ r` inside `X i ∩ Y j (ε)`, the `(j, i)` coefficient of a morphism does not change. -/
theorem app_unitVec_mono [DecidableEq ι] {s : Shift P} {X : ι → Set P} {Y : κ → Set P}
    (φ : FiberHom K s X Y) {i : ι} {j : κ} {p r : P} (hpr : p ≤ r) (hp : p ∈ X i) (hr : r ∈ X i)
    (hr' : s.toFun r ∈ Y j) :
    ((φ.app r (unitVec K X hr) : fiber K Y _) : κ → K) j =
      ((φ.app p (unitVec K X hp) : fiber K Y _) : κ → K) j := by
  classical
  have h := φ.natural hpr (unitVec K X hp)
  rw [trunc_unitVec X hp hr] at h
  have h2 := congrArg (fun w : fiber K Y (s.toFun r) => (w : κ → K) j) h
  simp only [trunc_apply, hr', ↓reduceIte] at h2
  exact h2

open Classical in
/-- The scalar by which a morphism of interval sums maps the summand `k[X i]` to `k[Y j](ε)`. -/
noncomputable def coeff [DecidableEq ι] {s : Shift P} {X : ι → Set P} {Y : κ → Set P}
    (φ : FiberHom K s X Y) (j : κ) (i : ι) : K :=
  if h : ∃ p, p ∈ X i ∧ s.toFun p ∈ Y j then
    ((φ.app h.choose (unitVec K X h.choose_spec.1) : fiber K Y _) : κ → K) j
  else 0

/-- Under directedness the coefficient can be read off at any grade of `X i ∩ Y j (ε)`
(Bjerkevik, Lemma 4.3; Bjerkevik–Botnan–Kerber, Lemma 9). -/
theorem coeff_eq [DecidableEq ι] {s : Shift P} {X : ι → Set P} {Y : κ → Set P}
    (φ : FiberHom K s X Y) {i : ι} {j : κ} (hdir : MeetDirected s (X i) (Y j)) {p : P}
    (hp : p ∈ X i) (hp' : s.toFun p ∈ Y j) :
    coeff φ j i = ((φ.app p (unitVec K X hp) : fiber K Y _) : κ → K) j := by
  classical
  have hex : ∃ p, p ∈ X i ∧ s.toFun p ∈ Y j := ⟨p, hp, hp'⟩
  unfold coeff
  rw [dite_eq_left hex]
  obtain ⟨r, hqr, hpr, hr, hr'⟩ := hdir hex.choose_spec.1 hex.choose_spec.2 hp hp'
  rw [← app_unitVec_mono φ hqr hex.choose_spec.1 hr hr', ← app_unitVec_mono φ hpr hp hr hr']

/-- A nonzero coefficient forces the `HomOK` condition (Bjerkevik, Corollary 4.4;
Bjerkevik–Botnan–Kerber, Lemma 10). -/
theorem homOK_of_coeff_ne_zero [DecidableEq ι] {s : Shift P} {X : ι → Set P} {Y : κ → Set P}
    (φ : FiberHom K s X Y) {i : ι} {j : κ} (hdir : MeetDirected s (X i) (Y j))
    (h : coeff φ j i ≠ 0) : HomOK s (X i) (Y j) := by
  classical
  have hex : ∃ p, p ∈ X i ∧ s.toFun p ∈ Y j := by
    by_contra hne
    exact h (by unfold coeff; rw [dite_eq_right hne])
  refine ⟨hex, ?_, ?_⟩
  · intro p q hpq hp hp' hq'
    by_contra hq
    have hnat := φ.natural hpq (unitVec K X hp)
    rw [trunc_unitVec_of_notMem X hp hq, map_zero] at hnat
    have h2 := congrArg (fun w : fiber K Y (s.toFun q) => (w : κ → K) j) hnat
    simp only [trunc_apply, hq', ↓reduceIte] at h2
    rw [coeff_eq φ hdir hp hp'] at h
    exact h (by simpa using h2.symm)
  · intro p q hpq hp hq hq'
    by_contra hp'
    have hnat := φ.natural hpq (unitVec K X hp)
    rw [trunc_unitVec X hp hq] at hnat
    have h2 := congrArg (fun w : fiber K Y (s.toFun q) => (w : κ → K) j) hnat
    simp only [trunc_apply, hq', ↓reduceIte] at h2
    have h3 : ((φ.app p (unitVec K X hp) : fiber K Y _) : κ → K) j = 0 :=
      (φ.app p (unitVec K X hp)).2 j hp'
    rw [coeff_eq φ hdir hq hq', h2, h3] at h
    exact h rfl

/-- Under directedness every morphism of interval sums is given by its coefficient matrix
(Bjerkevik–Botnan–Kerber, Lemma 11). -/
theorem app_eq_sum_coeff [Fintype ι] [DecidableEq ι] {s : Shift P} {X : ι → Set P}
    {Y : κ → Set P} (φ : FiberHom K s X Y) {j : κ} (hdir : ∀ i, MeetDirected s (X i) (Y j))
    (p : P) (v : fiber K X p) (hp' : s.toFun p ∈ Y j) :
    ((φ.app p v : fiber K Y _) : κ → K) j = ∑ i, coeff φ j i * (v : ι → K) i := by
  classical
  conv_lhs => rw [fiber_eq_sum X v]
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  by_cases h : p ∈ X i
  · rw [dite_eq_left h, coeff_eq φ (hdir i) h hp']
  · rw [dite_eq_right h, map_zero]
    simp [v.2 i h]

/-- Completeness of the matrix calculus: when all pairwise intersections `X i ∩ Y j (ε)` and
`Y j ∩ X i (ε)` are upward directed, every interleaving of `⊕ᵢ k[X i]` and `⊕ⱼ k[Y j]` comes from
a matrix-level interleaving (Bjerkevik–Botnan–Kerber, Lemmas 11 and 12). -/
theorem matInterleaved_of_isInterleaved [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Shift P) (X : ι → Set P) (Y : κ → Set P) (hX : ∀ i, (X i).OrdConnected)
    (hY : ∀ j, (Y j).OrdConnected) (hXY : ∀ i j, MeetDirected s (X i) (Y j))
    (hYX : ∀ j i, MeetDirected s (Y j) (X i))
    (h : IsInterleaved s (intervalSum K X hX) (intervalSum K Y hY)) : MatInterleaved K s X Y := by
  classical
  obtain ⟨I⟩ := h
  let F : FiberHom K s X Y := ⟨I.f.app, I.f.natural⟩
  let G : FiberHom K s Y X := ⟨I.g.app, I.g.natural⟩
  refine ⟨fun j i => coeff F j i, fun i j => coeff G i j,
    fun j i h => homOK_of_coeff_ne_zero F (hXY i j) h,
    fun i j h => homOK_of_coeff_ne_zero G (hYX j i) h, ?_, ?_⟩
  · intro p i i' hp hss
    have h1 := I.gf p (unitVec K X hp)
    have h2 : ((G.app (s.toFun p) (F.app p (unitVec K X hp)) : fiber K X _) : ι → K) i' =
        ((trunc K X p _ (unitVec K X hp) : fiber K X _) : ι → K) i' :=
      congrArg (fun w : fiber K X (s.toFun (s.toFun p)) => (w : ι → K) i') h1
    rw [app_eq_sum_coeff G (fun j => hYX j i') _ _ hss, trunc_apply, unitVec_apply] at h2
    simp only [hss, ↓reduceIte] at h2
    have hterm : ∀ j ∈ Finset.univ,
        coeff G i' j * ((F.app p (unitVec K X hp) : fiber K Y _) : κ → K) j =
          if s.toFun p ∈ Y j then coeff G i' j * coeff F j i else 0 := by
      intro j _
      by_cases hj : s.toFun p ∈ Y j
      · simp only [hj, ↓reduceIte]
        rw [coeff_eq F (hXY i j) hp hj]
      · simp only [hj, ↓reduceIte]
        rw [(F.app p (unitVec K X hp)).2 j hj, mul_zero]
    rw [Finset.sum_congr rfl hterm] at h2
    rw [h2]
    simp [eq_comm]
  · intro p j j' hp hss
    have h1 := I.fg p (unitVec K Y hp)
    have h2 : ((F.app (s.toFun p) (G.app p (unitVec K Y hp)) : fiber K Y _) : κ → K) j' =
        ((trunc K Y p _ (unitVec K Y hp) : fiber K Y _) : κ → K) j' :=
      congrArg (fun w : fiber K Y (s.toFun (s.toFun p)) => (w : κ → K) j') h1
    rw [app_eq_sum_coeff F (fun i => hXY i j') _ _ hss, trunc_apply, unitVec_apply] at h2
    simp only [hss, ↓reduceIte] at h2
    have hterm : ∀ i ∈ Finset.univ,
        coeff F j' i * ((G.app p (unitVec K Y hp) : fiber K X _) : ι → K) i =
          if s.toFun p ∈ X i then coeff F j' i * coeff G i j else 0 := by
      intro i _
      by_cases hi : s.toFun p ∈ X i
      · simp only [hi, ↓reduceIte]
        rw [coeff_eq G (hYX j i) hp hi]
      · simp only [hi, ↓reduceIte]
        rw [(G.app p (unitVec K Y hp)).2 i hi, mul_zero]
    rw [Finset.sum_congr rfl hterm] at h2
    rw [h2]
    simp [eq_comm]

/-- **Matrix characterization of interleavings of interval sums** under pairwise directedness of
the intersections `X i ∩ Y j (ε)` and `Y j ∩ X i (ε)`. -/
theorem isInterleaved_iff_matInterleaved [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Shift P) (X : ι → Set P) (Y : κ → Set P) (hX : ∀ i, (X i).OrdConnected)
    (hY : ∀ j, (Y j).OrdConnected) (hXY : ∀ i j, MeetDirected s (X i) (Y j))
    (hYX : ∀ j i, MeetDirected s (Y j) (X i)) :
    IsInterleaved s (intervalSum K X hX) (intervalSum K Y hY) ↔ MatInterleaved K s X Y :=
  ⟨matInterleaved_of_isInterleaved s X Y hX hY hXY hYX,
    isInterleaved_of_matInterleaved s X Y hX hY⟩

end IntervalSums

/-! ## Section 3. Staircase (upper-set) decomposable modules -/

section UpperSets

variable {K : Type} [Field K] {P : Type} [SemilatticeSup P] {ι κ : Type}

/-- Intersections of upper sets are upward directed. -/
theorem meetDirected_of_isUpperSet (s : Shift P) {X Y : Set P} (hX : IsUpperSet X)
    (hY : IsUpperSet Y) : MeetDirected s X Y := by
  intro p q hp hp' _ _
  exact ⟨p ⊔ q, le_sup_left, le_sup_right, hX le_sup_left hp, hY (s.mono le_sup_left) hp'⟩

/-- For nonempty upper sets, a containment `X + ε ⊆ Y` gives the `HomOK` condition. -/
theorem homOK_of_subset (s : Shift P) {X Y : Set P} (hX : IsUpperSet X) (hXne : X.Nonempty)
    (h : ∀ p ∈ X, s.toFun p ∈ Y) : HomOK s X Y :=
  ⟨⟨hXne.some, hXne.some_mem, h _ hXne.some_mem⟩, fun _ _ hpq hp _ _ => hX hpq hp,
    fun p _ _ hp _ _ => h p hp⟩

/-- For nonempty upper sets, the `HomOK` condition is exactly the containment `X + ε ⊆ Y`
(Bjerkevik–Botnan–Kerber, Lemma 10: the directed shift distance of two staircases). -/
theorem subset_of_homOK (s : Shift P) {X Y : Set P} (hX : IsUpperSet X) (hY : IsUpperSet Y)
    (hYne : Y.Nonempty) (h : HomOK s X Y) : ∀ p ∈ X, s.toFun p ∈ Y := by
  intro p hp
  obtain ⟨y, hy⟩ := hYne
  have hq : p ⊔ y ∈ X := hX le_sup_left hp
  have hq' : s.toFun (p ⊔ y) ∈ Y := hY (le_sup_right.trans (s.le_apply _)) hy
  exact h.2.2 le_sup_left hp hq hq'

/-- **Interleavings of staircase-decomposable modules are pairs of mutually inverse matrices**
(Bjerkevik–Botnan–Kerber, Lemmas 9–12).  For finite families of nonempty upper sets `X i`, `Y j`,
the modules `⊕ᵢ k[X i]` and `⊕ⱼ k[Y j]` are `ε`-interleaved exactly when there are mutually inverse
matrices `c`, `d` whose nonzero entries sit at pairs with `X i + ε ⊆ Y j`, respectively
`Y j + ε ⊆ X i`. -/
theorem upperSum_isInterleaved_iff [Nonempty P] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (s : Shift P) (X : ι → Set P) (Y : κ → Set P) (hX : ∀ i, IsUpperSet (X i))
    (hY : ∀ j, IsUpperSet (Y j)) (hXne : ∀ i, (X i).Nonempty) (hYne : ∀ j, (Y j).Nonempty) :
    IsInterleaved s (intervalSum K X fun i => (hX i).ordConnected)
        (intervalSum K Y fun j => (hY j).ordConnected) ↔
      ∃ (c : Matrix κ ι K) (d : Matrix ι κ K),
        (∀ j i, c j i ≠ 0 → ∀ p ∈ X i, s.toFun p ∈ Y j) ∧
        (∀ i j, d i j ≠ 0 → ∀ p ∈ Y j, s.toFun p ∈ X i) ∧ d * c = 1 ∧ c * d = 1 := by
  classical
  rw [isInterleaved_iff_matInterleaved s X Y _ _
    (fun i j => meetDirected_of_isUpperSet s (hX i) (hY j))
    (fun j i => meetDirected_of_isUpperSet s (hY j) (hX i))]
  constructor
  · rintro ⟨c, d, hc, hd, hgf, hfg⟩
    choose x hx using hXne
    choose y hy using hYne
    obtain ⟨p₀, hp₀⟩ := Finite.exists_le (Sum.elim x y)
    have hpX : ∀ i, p₀ ∈ X i := fun i => hX i (hp₀ (Sum.inl i)) (hx i)
    have hpY : ∀ j, p₀ ∈ Y j := fun j => hY j (hp₀ (Sum.inr j)) (hy j)
    have hsX : ∀ i, s.toFun p₀ ∈ X i := fun i => hX i (s.le_apply _) (hpX i)
    have hsY : ∀ j, s.toFun p₀ ∈ Y j := fun j => hY j (s.le_apply _) (hpY j)
    have hssX : ∀ i, s.toFun (s.toFun p₀) ∈ X i := fun i => hX i (s.le_apply _) (hsX i)
    have hssY : ∀ j, s.toFun (s.toFun p₀) ∈ Y j := fun j => hY j (s.le_apply _) (hsY j)
    refine ⟨c, d, fun j i h => subset_of_homOK s (hX i) (hY j) ⟨y j, hy j⟩ (hc j i h),
      fun i j h => subset_of_homOK s (hY j) (hX i) ⟨x i, hx i⟩ (hd i j h), ?_, ?_⟩
    · ext i' i
      have h := hgf p₀ i i' (hpX i) (hssX i')
      simp only [hsY, ↓reduceIte] at h
      rw [Matrix.mul_apply, h, Matrix.one_apply]
      simp [eq_comm]
    · ext j' j
      have h := hfg p₀ j j' (hpY j) (hssY j')
      simp only [hsX, ↓reduceIte] at h
      rw [Matrix.mul_apply, h, Matrix.one_apply]
      simp [eq_comm]
  · rintro ⟨c, d, hc, hd, hdc, hcd⟩
    refine ⟨c, d, fun j i h => homOK_of_subset s (hX i) (hXne i) (hc j i h),
      fun i j h => homOK_of_subset s (hY j) (hYne j) (hd i j h), ?_, ?_⟩
    · intro p i i' hp _
      have hterm : ∀ j ∈ Finset.univ,
          (if s.toFun p ∈ Y j then d i' j * c j i else 0) = d i' j * c j i := by
        intro j _
        by_cases hcji : c j i = 0
        · simp [hcji]
        · simp only [hc j i hcji p hp, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, ← Matrix.mul_apply, hdc, Matrix.one_apply]
      simp [eq_comm]
    · intro p j j' hp _
      have hterm : ∀ i ∈ Finset.univ,
          (if s.toFun p ∈ X i then c j' i * d i j else 0) = c j' i * d i j := by
        intro i _
        by_cases hdij : d i j = 0
        · simp [hdij]
        · simp only [hd i j hdij p hp, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, ← Matrix.mul_apply, hcd, Matrix.one_apply]
      simp [eq_comm]

end UpperSets

/-! ## Section 4. Constrained invertibility and the Bjerkevik–Botnan–Kerber staircase reduction -/

section Grid

/-- The diagonal shift `p ↦ p + (ε, ε)` of the integer grid `ℤ × ℤ`. -/
def diagShift (ε : ℕ) : Shift (ℤ × ℤ) where
  toFun p := (p.1 + ε, p.2 + ε)
  mono := by
    intro p q h
    have h1 := h.1
    have h2 := h.2
    exact Prod.mk_le_mk.2 ⟨by omega, by omega⟩
  le_apply := fun p => Prod.le_def.2 ⟨by simp, by simp⟩

/-- First coordinate of a diagonally shifted grade. -/
@[simp] theorem diagShift_fst (ε : ℕ) (p : ℤ × ℤ) : ((diagShift ε).toFun p).1 = p.1 + ε :=
  rfl

/-- Second coordinate of a diagonally shifted grade. -/
@[simp] theorem diagShift_snd (ε : ℕ) (p : ℤ × ℤ) : ((diagShift ε).toFun p).2 = p.2 + ε :=
  rfl

/-- Two-parameter persistence modules over the integer grid are `ε`-interleaved. -/
def GridInterleaved {K : Type} [Field K] (ε : ℕ) (M N : PersMod K (ℤ × ℤ)) : Prop :=
  IsInterleaved (diagShift ε) M N

/-- The (integer-grid) interleaving distance of `M` and `N` equals `d`: `d` is the least shift
`ε` for which `M` and `N` are `ε`-interleaved. -/
def IsInterleavingDistance {K : Type} [Field K] (M N : PersMod K (ℤ × ℤ)) (d : ℕ) : Prop :=
  IsLeast {ε : ℕ | GridInterleaved ε M N} d

/-- Grid interleavings persist along larger shifts. -/
theorem gridInterleaved_mono {K : Type} [Field K] {M N : PersMod K (ℤ × ℤ)} {ε δ : ℕ}
    (h : ε ≤ δ) (hI : GridInterleaved ε M N) : GridInterleaved δ M N := by
  refine IsInterleaved.mono (fun p => Prod.le_def.2 ⟨?_, ?_⟩) hI
  · show p.1 + (ε : ℤ) ≤ p.1 + (δ : ℤ)
    omega
  · show p.2 + (ε : ℤ) ≤ p.2 + (δ : ℤ)
    omega

/-- The decision problem `InterleavingDistanceLeOne`: the interleaving distance of `M` and `N`
exists and is at most `1`. -/
def InterleavingDistanceLeOne {K : Type} [Field K] (M N : PersMod K (ℤ × ℤ)) : Prop :=
  ∃ d, IsInterleavingDistance M N d ∧ d ≤ 1

/-- The interleaving distance is at most `1` exactly when the modules are `1`-interleaved. -/
theorem interleavingDistanceLeOne_iff {K : Type} [Field K] (M N : PersMod K (ℤ × ℤ)) :
    InterleavingDistanceLeOne M N ↔ GridInterleaved 1 M N := by
  constructor
  · rintro ⟨d, hd, hd1⟩
    exact gridInterleaved_mono hd1 hd.1
  · intro h
    classical
    have hne : ∃ ε, GridInterleaved ε M N := ⟨1, h⟩
    exact ⟨Nat.find hne, ⟨Nat.find_spec hne, fun ε hε => Nat.find_min' hne hε⟩,
      Nat.find_min' hne h⟩

/-- The staircase with one corner `(8 · pos t + d t, -8 · pos t + d t)` per index `t`: corners sit
on a spread-out antidiagonal, each pushed along the diagonal by its depth `d t`. -/
def stair {τ : Type} (pos d : τ → ℤ) : Set (ℤ × ℤ) :=
  {p | ∃ t, 8 * pos t + d t ≤ p.1 ∧ -8 * pos t + d t ≤ p.2}

/-- Staircases are upper sets. -/
theorem stair_isUpperSet {τ : Type} (pos d : τ → ℤ) : IsUpperSet (stair pos d) := by
  rintro p q hpq ⟨t, h1, h2⟩
  exact ⟨t, h1.trans hpq.1, h2.trans hpq.2⟩

/-- Staircases with at least one corner are nonempty. -/
theorem stair_nonempty {τ : Type} [Nonempty τ] (pos d : τ → ℤ) : (stair pos d).Nonempty := by
  obtain ⟨t⟩ := ‹Nonempty τ›
  exact ⟨(8 * pos t + d t, -8 * pos t + d t), t, le_rfl, le_rfl⟩

/-- Pointwise depth domination gives containment of the shifted staircase. -/
theorem stair_shift_subset {τ : Type} (pos d d' : τ → ℤ) (ε : ℕ) (h : ∀ t, d' t ≤ d t + ε) :
    ∀ p ∈ stair pos d, (diagShift ε).toFun p ∈ stair pos d' := by
  rintro p ⟨t, h1, h2⟩
  have ht := h t
  refine ⟨t, ?_, ?_⟩
  · show 8 * pos t + d' t ≤ p.1 + (ε : ℤ)
    omega
  · show -8 * pos t + d' t ≤ p.2 + (ε : ℤ)
    omega

/-- For shifts `ε ≤ 2` and depths in `[-1, 2]` the corners do not interfere, so containment of the
shifted staircase forces pointwise depth domination. -/
theorem le_of_stair_shift_subset {τ : Type} (pos d d' : τ → ℤ) (hpos : Function.Injective pos)
    (hd : ∀ t, d t ≤ 2) (hd' : ∀ t, -1 ≤ d' t) (ε : ℕ) (hε : ε ≤ 2)
    (h : ∀ p ∈ stair pos d, (diagShift ε).toFun p ∈ stair pos d') : ∀ t, d' t ≤ d t + ε := by
  intro t
  obtain ⟨t', h1, h2⟩ := h (8 * pos t + d t, -8 * pos t + d t) ⟨t, le_rfl, le_rfl⟩
  have h1' : 8 * pos t' + d' t' ≤ 8 * pos t + d t + (ε : ℤ) := h1
  have h2' : -8 * pos t' + d' t' ≤ -8 * pos t + d t + (ε : ℤ) := h2
  by_cases htt : t' = t
  · subst htt
    omega
  · have hne : pos t' ≠ pos t := fun h => htt (hpos h)
    have hdt := hd t
    have hdt' := hd' t'
    omega

variable {ι : Type}

/-- An instance of the constrained invertibility problem `CI` of Bjerkevik–Botnan–Kerber: two
`ι × ι` zero patterns, recorded by the Boolean masks of the entries that are *free* (`true`) as
opposed to *forced to zero* (`false`). -/
structure CIInstance (ι : Type) where
  -- Free entries of the left factor `A`.
  freeA : ι → ι → Bool
  -- Free entries of the right factor `B`.
  freeB : ι → ι → Bool

/-- The instance is in `CI` over the field `K`: there are matrices `A`, `B` respecting the two
zero patterns with `A * B = 1`. -/
def CISolvable (K : Type) [Field K] [Fintype ι] [DecidableEq ι] (I : CIInstance ι) : Prop :=
  ∃ A B : Matrix ι ι K, (∀ i j, I.freeA i j = false → A i j = 0) ∧
    (∀ i j, I.freeB i j = false → B i j = 0) ∧ A * B = 1

/-- Antidiagonal positions of the `2 |ι|` staircase corners: one per column index (left summand)
and one per row index (right summand). -/
noncomputable def anchor (ι : Type) [Fintype ι] : ι ⊕ ι → ℤ :=
  fun t => ((Fintype.equivFin (ι ⊕ ι) t : ℕ) : ℤ)

/-- Distinct corners get distinct antidiagonal positions. -/
theorem anchor_injective (ι : Type) [Fintype ι] : Function.Injective (anchor ι) := by
  intro a b h
  have h0 : ((Fintype.equivFin (ι ⊕ ι) a : ℕ) : ℤ) = ((Fintype.equivFin (ι ⊕ ι) b : ℕ) : ℤ) := h
  have h' : (Fintype.equivFin (ι ⊕ ι) a : ℕ) = Fintype.equivFin (ι ⊕ ι) b := by
    exact_mod_cast h0
  exact (Fintype.equivFin _).injective (Fin.ext h')

/-- The `2 |ι|` corner positions lie in the finite grid range `[0, 2 |ι|)`, so every staircase of
the reduction is generated by `2 |ι|` corners with coordinates of absolute value at most
`16 |ι| + 2`. -/
theorem anchor_bounds (ι : Type) [Fintype ι] (t : ι ⊕ ι) :
    0 ≤ anchor ι t ∧ anchor ι t < 2 * (Fintype.card ι : ℤ) := by
  have h := (Fintype.equivFin (ι ⊕ ι) t).isLt
  have h2 : Fintype.card (ι ⊕ ι) = Fintype.card ι + Fintype.card ι := Fintype.card_sum
  unfold anchor
  constructor
  · positivity
  · omega

/-- Corner depths of the staircase `S i` of the `i`-th summand of `M`. -/
def depthS [DecidableEq ι] (I : CIInstance ι) (i : ι) : ι ⊕ ι → ℤ
  | Sum.inl j => if I.freeA i j then 1 else -1
  | Sum.inr i' => if i' = i then 2 else 0

/-- Corner depths of the staircase `T j` of the `j`-th summand of `N`. -/
def depthT [DecidableEq ι] (I : CIInstance ι) (j : ι) : ι ⊕ ι → ℤ
  | Sum.inl j' => if j' = j then 2 else 0
  | Sum.inr i => if I.freeB j i then 1 else -1

/-- The depths of `S i` lie in `[-1, 2]`. -/
theorem depthS_bounds [DecidableEq ι] (I : CIInstance ι) (i : ι) (t : ι ⊕ ι) :
    -1 ≤ depthS I i t ∧ depthS I i t ≤ 2 := by
  cases t <;> simp only [depthS] <;> split_ifs <;> omega

/-- The depths of `T j` lie in `[-1, 2]`. -/
theorem depthT_bounds [DecidableEq ι] (I : CIInstance ι) (j : ι) (t : ι ⊕ ι) :
    -1 ≤ depthT I j t ∧ depthT I j t ≤ 2 := by
  cases t <;> simp only [depthT] <;> split_ifs <;> omega

/-- Depth domination `T j ≤ S i + ε` holds exactly when `ε ≥ 1` and either the entry `(i, j)` of
`A` is free or `ε ≥ 3`. -/
theorem depthT_le_depthS_add_iff [DecidableEq ι] (I : CIInstance ι) (i j : ι) (ε : ℕ) :
    (∀ t, depthT I j t ≤ depthS I i t + ε) ↔ 1 ≤ ε ∧ (I.freeA i j = true ∨ 3 ≤ ε) := by
  constructor
  · intro h
    have h1 := h (Sum.inl j)
    by_cases hf : I.freeA i j = true
    · simp [depthT, depthS, hf] at h1
      exact ⟨by omega, Or.inl hf⟩
    · simp [depthT, depthS, hf] at h1
      exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨h1, h3⟩ t
    cases t with
    | inl j' =>
      simp only [depthT, depthS]
      by_cases hj : j' = j
      · subst hj
        rcases h3 with h3 | h3
        · simp only [h3, ↓reduceIte]
          omega
        · split_ifs <;> omega
      · simp only [hj, ↓reduceIte]
        split_ifs <;> omega
    | inr i' =>
      simp only [depthT, depthS]
      split_ifs <;> omega

/-- Depth domination `S i ≤ T j + ε` holds exactly when `ε ≥ 1` and either the entry `(j, i)` of
`B` is free or `ε ≥ 3`. -/
theorem depthS_le_depthT_add_iff [DecidableEq ι] (I : CIInstance ι) (i j : ι) (ε : ℕ) :
    (∀ t, depthS I i t ≤ depthT I j t + ε) ↔ 1 ≤ ε ∧ (I.freeB j i = true ∨ 3 ≤ ε) := by
  constructor
  · intro h
    have h1 := h (Sum.inr i)
    by_cases hf : I.freeB j i = true
    · simp [depthT, depthS, hf] at h1
      exact ⟨by omega, Or.inl hf⟩
    · simp [depthT, depthS, hf] at h1
      exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨h1, h3⟩ t
    cases t with
    | inl j' =>
      simp only [depthT, depthS]
      split_ifs <;> omega
    | inr i' =>
      simp only [depthT, depthS]
      by_cases hi : i' = i
      · subst hi
        rcases h3 with h3 | h3
        · simp only [h3, ↓reduceIte]
          omega
        · split_ifs <;> omega
      · simp only [hi, ↓reduceIte]
        split_ifs <;> omega

end Grid

section CIReduction

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The staircase `S i` carrying the `i`-th summand of the module `M` attached to a `CI`
instance. -/
noncomputable def stairS (I : CIInstance ι) (i : ι) : Set (ℤ × ℤ) :=
  stair (anchor ι) (depthS I i)

/-- The staircase `T j` carrying the `j`-th summand of the module `N` attached to a `CI`
instance. -/
noncomputable def stairT (I : CIInstance ι) (j : ι) : Set (ℤ × ℤ) :=
  stair (anchor ι) (depthT I j)

/-- For `ε ≤ 2`: `S i + ε ⊆ T j` exactly when `ε ≥ 1` and the entry `(i, j)` of `A` is free, i.e.
the directed shift distance from `S i` to `T j` is `1` on free entries and `3` on constrained
ones (the hypothesis of Bjerkevik–Botnan–Kerber, Theorem 13). -/
theorem stairS_shift_subset_stairT_iff (I : CIInstance ι) (i j : ι) (ε : ℕ) (hε : ε ≤ 2) :
    (∀ p ∈ stairS I i, (diagShift ε).toFun p ∈ stairT I j) ↔ 1 ≤ ε ∧ I.freeA i j = true := by
  constructor
  · intro h
    have h' := le_of_stair_shift_subset (anchor ι) (depthS I i) (depthT I j) (anchor_injective ι)
      (fun t => (depthS_bounds I i t).2) (fun t => (depthT_bounds I j t).1) ε hε h
    obtain ⟨h1, h3⟩ := (depthT_le_depthS_add_iff I i j ε).1 h'
    exact ⟨h1, h3.resolve_right (by omega)⟩
  · rintro ⟨h1, hf⟩
    exact stair_shift_subset _ _ _ ε ((depthT_le_depthS_add_iff I i j ε).2 ⟨h1, Or.inl hf⟩)

/-- For `ε ≤ 2`: `T j + ε ⊆ S i` exactly when `ε ≥ 1` and the entry `(j, i)` of `B` is free. -/
theorem stairT_shift_subset_stairS_iff (I : CIInstance ι) (i j : ι) (ε : ℕ) (hε : ε ≤ 2) :
    (∀ p ∈ stairT I j, (diagShift ε).toFun p ∈ stairS I i) ↔ 1 ≤ ε ∧ I.freeB j i = true := by
  constructor
  · intro h
    have h' := le_of_stair_shift_subset (anchor ι) (depthT I j) (depthS I i) (anchor_injective ι)
      (fun t => (depthT_bounds I j t).2) (fun t => (depthS_bounds I i t).1) ε hε h
    obtain ⟨h1, h3⟩ := (depthS_le_depthT_add_iff I i j ε).1 h'
    exact ⟨h1, h3.resolve_right (by omega)⟩
  · rintro ⟨h1, hf⟩
    exact stair_shift_subset _ _ _ ε ((depthS_le_depthT_add_iff I i j ε).2 ⟨h1, Or.inl hf⟩)

/-- Every `S i` shifted by `ε ≥ 3` lies in every `T j`. -/
theorem stairS_shift_subset_stairT_of_three_le (I : CIInstance ι) (i j : ι) (ε : ℕ)
    (hε : 3 ≤ ε) : ∀ p ∈ stairS I i, (diagShift ε).toFun p ∈ stairT I j :=
  stair_shift_subset _ _ _ ε ((depthT_le_depthS_add_iff I i j ε).2 ⟨by omega, Or.inr hε⟩)

/-- Every `T j` shifted by `ε ≥ 3` lies in every `S i`. -/
theorem stairT_shift_subset_stairS_of_three_le (I : CIInstance ι) (i j : ι) (ε : ℕ)
    (hε : 3 ≤ ε) : ∀ p ∈ stairT I j, (diagShift ε).toFun p ∈ stairS I i :=
  stair_shift_subset _ _ _ ε ((depthS_le_depthT_add_iff I i j ε).2 ⟨by omega, Or.inr hε⟩)

/-- The staircase-decomposable module `M = ⊕ᵢ k[S i]` attached to a `CI` instance. -/
noncomputable def ciModuleM (K : Type) [Field K] (I : CIInstance ι) : PersMod K (ℤ × ℤ) :=
  intervalSum K (stairS I) fun _ => (stair_isUpperSet _ _).ordConnected

/-- The staircase-decomposable module `N = ⊕ⱼ k[T j]` attached to a `CI` instance. -/
noncomputable def ciModuleN (K : Type) [Field K] (I : CIInstance ι) : PersMod K (ℤ × ℤ) :=
  intervalSum K (stairT I) fun _ => (stair_isUpperSet _ _).ordConnected

/-- Interleavings of the two modules of a `CI` instance are pairs of mutually inverse matrices
supported on the staircase containments. -/
theorem ci_gridInterleaved_iff_matrices [Nonempty ι] (I : CIInstance ι) (ε : ℕ) :
    GridInterleaved ε (ciModuleM K I) (ciModuleN K I) ↔
      ∃ (c d : Matrix ι ι K),
        (∀ j i, c j i ≠ 0 → ∀ p ∈ stairS I i, (diagShift ε).toFun p ∈ stairT I j) ∧
        (∀ i j, d i j ≠ 0 → ∀ p ∈ stairT I j, (diagShift ε).toFun p ∈ stairS I i) ∧
        d * c = 1 ∧ c * d = 1 :=
  upperSum_isInterleaved_iff (diagShift ε) (stairS I) (stairT I)
    (fun _ => stair_isUpperSet _ _) (fun _ => stair_isUpperSet _ _)
    (fun _ => stair_nonempty _ _) (fun _ => stair_nonempty _ _)

/-- **`CI ≤ ε`-Interleaving for `ε ∈ {1, 2}`** (Bjerkevik–Botnan–Kerber, Theorem 13): the modules
`M`, `N` of a `CI` instance are `1`-interleaved, equivalently `2`-interleaved, exactly when the
instance is solvable. -/
theorem ci_gridInterleaved_iff [Nonempty ι] (I : CIInstance ι) (ε : ℕ) (h1 : 1 ≤ ε)
    (h2 : ε ≤ 2) : GridInterleaved ε (ciModuleM K I) (ciModuleN K I) ↔ CISolvable K I := by
  rw [ci_gridInterleaved_iff_matrices]
  constructor
  · rintro ⟨c, d, hc, hd, hdc, _⟩
    refine ⟨cᵀ, dᵀ, ?_, ?_, ?_⟩
    · intro i j hf
      by_contra hne
      have h := ((stairS_shift_subset_stairT_iff I i j ε h2).1 (hc j i hne)).2
      rw [hf] at h
      exact Bool.false_ne_true h
    · intro j i hf
      by_contra hne
      have h := ((stairT_shift_subset_stairS_iff I i j ε h2).1 (hd i j hne)).2
      rw [hf] at h
      exact Bool.false_ne_true h
    · rw [← Matrix.transpose_mul, hdc, Matrix.transpose_one]
  · rintro ⟨A, B, hA, hB, hAB⟩
    have hBA : B * A = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).1 hAB
    refine ⟨Aᵀ, Bᵀ, ?_, ?_, ?_, ?_⟩
    · intro j i hne
      have hf : I.freeA i j = true := by
        by_contra hf
        exact hne (hA i j (by simpa using hf))
      exact (stairS_shift_subset_stairT_iff I i j ε h2).2 ⟨h1, hf⟩
    · intro i j hne
      have hf : I.freeB j i = true := by
        by_contra hf
        exact hne (hB j i (by simpa using hf))
      exact (stairT_shift_subset_stairS_iff I i j ε h2).2 ⟨h1, hf⟩
    · rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]

/-- The two modules of a `CI` instance are always `ε`-interleaved for `ε ≥ 3`, by the identity
matrices. -/
theorem ci_gridInterleaved_of_three_le [Nonempty ι] (I : CIInstance ι) (ε : ℕ) (hε : 3 ≤ ε) :
    GridInterleaved ε (ciModuleM K I) (ciModuleN K I) := by
  rw [ci_gridInterleaved_iff_matrices]
  exact ⟨1, 1, fun j i _ => stairS_shift_subset_stairT_of_three_le I i j ε hε,
    fun i j _ => stairT_shift_subset_stairS_of_three_le I i j ε hε, by simp, by simp⟩

/-- The two modules of a `CI` instance are never `0`-interleaved (i.e. never isomorphic). -/
theorem ci_not_gridInterleaved_zero [Nonempty ι] (I : CIInstance ι) :
    ¬ GridInterleaved 0 (ciModuleM K I) (ciModuleN K I) := by
  rw [ci_gridInterleaved_iff_matrices]
  rintro ⟨c, d, hc, _, hdc, _⟩
  have hc0 : c = 0 := by
    ext j i
    by_contra hne
    have h := ((stairS_shift_subset_stairT_iff I i j 0 (by omega)).1 (hc j i hne)).1
    omega
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := congrFun (congrFun hdc i) i
  rw [hc0] at h
  simp at h

open Classical in
/-- **Bjerkevik–Botnan–Kerber, Theorem 6** (integer-grid form): the interleaving distance of the
staircase-decomposable modules attached to a `CI` instance is `1` if the instance is solvable and
`3` otherwise. -/
theorem ci_interleavingDistance [Nonempty ι] (I : CIInstance ι) :
    IsInterleavingDistance (ciModuleM K I) (ciModuleN K I) (if CISolvable K I then 1 else 3) := by
  by_cases hsol : CISolvable K I
  · simp only [hsol, ↓reduceIte]
    refine ⟨(ci_gridInterleaved_iff I 1 le_rfl (by omega)).2 hsol, ?_⟩
    intro ε hε
    by_contra hlt
    have h0 : ε = 0 := by omega
    subst h0
    exact ci_not_gridInterleaved_zero I hε
  · simp only [hsol, ↓reduceIte]
    refine ⟨ci_gridInterleaved_of_three_le I 3 le_rfl, ?_⟩
    intro ε hε
    by_contra hlt
    by_cases h0 : ε = 0
    · subst h0
      exact ci_not_gridInterleaved_zero I hε
    · exact hsol ((ci_gridInterleaved_iff I ε (by omega) (by omega)).1 hε)

/-- **`< 3`-approximation of the interleaving distance decides `CI`** (Bjerkevik–Botnan–Kerber,
Theorem 8): if `r` is any value with `d_I ≤ r ≤ c · d_I` for an approximation factor `c < 3`,
then comparing `r` with `3` decides whether the `CI` instance is solvable. -/
theorem ci_approx_lt_three_iff [Nonempty ι] (I : CIInstance ι) (d : ℕ)
    (hd : IsInterleavingDistance (ciModuleM K I) (ciModuleN K I) d) (c r : ℚ) (hc : c < 3)
    (hlo : (d : ℚ) ≤ r) (hhi : r ≤ c * d) : r < 3 ↔ CISolvable K I := by
  classical
  have hd' := hd.unique (ci_interleavingDistance (K := K) I)
  by_cases hsol : CISolvable K I
  · simp only [hsol, ↓reduceIte] at hd'
    subst hd'
    simp only [hsol, iff_true]
    have : r ≤ c := by simpa using hhi
    linarith
  · simp only [hsol, ↓reduceIte] at hd'
    subst hd'
    simp only [hsol, iff_false, not_lt]
    exact_mod_cast hlo

end CIReduction

/-! ## Section 5. Generalized constrained invertibility and the reduction `GCI ≤ CI` -/

section Completion

variable {K : Type} [Field K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Bjerkevik–Botnan–Kerber, Lemma 1.**  A right-invertible `|ι| × (|ι| + |κ|)` matrix `M` with
right inverse `N` extends to a pair of mutually inverse square matrices having `M` as top rows and
`N` as left columns. -/
theorem exists_square_completion (M : Matrix ι (ι ⊕ κ) K) (N : Matrix (ι ⊕ κ) ι K)
    (h : M * N = 1) :
    ∃ E E' : Matrix (ι ⊕ κ) (ι ⊕ κ) K, E * E' = 1 ∧ (∀ i c, E (Sum.inl i) c = M i c) ∧
      ∀ r i, E' r (Sum.inl i) = N r i := by
  classical
  let f : ((ι ⊕ κ) → K) →ₗ[K] (ι → K) := M.mulVecLin
  let g : (ι → K) →ₗ[K] ((ι ⊕ κ) → K) := N.mulVecLin
  have hfg : ∀ x, f (g x) = x := by
    intro x
    simp only [f, g, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have hsurj : Function.Surjective f := fun x => ⟨g x, hfg x⟩
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K (κ → K) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_sum] at h1
    rw [Module.finrank_pi]
    omega
  let φ : LinearMap.ker f ≃ₗ[K] (κ → K) := LinearEquiv.ofFinrankEq _ _ hker
  let q : ((ι ⊕ κ) → K) →ₗ[K] ((ι ⊕ κ) → K) := LinearMap.id - g ∘ₗ f
  have hπ : ∀ v, q v ∈ LinearMap.ker f := by
    intro v
    rw [LinearMap.mem_ker]
    simp [q, hfg]
  let π : ((ι ⊕ κ) → K) →ₗ[K] LinearMap.ker f := q.codRestrict (LinearMap.ker f) hπ
  have hπg : ∀ x, π (g x) = 0 := by
    intro x
    apply Subtype.ext
    simp [π, q, hfg]
  have hπk : ∀ w : LinearMap.ker f, π (w : (ι ⊕ κ) → K) = w := by
    intro w
    apply Subtype.ext
    have hw : f (w : (ι ⊕ κ) → K) = 0 := LinearMap.mem_ker.1 w.2
    simp [π, q, hw]
  let e : ((ι ⊕ κ) → K) →ₗ[K] ((ι ⊕ κ) → K) :=
    LinearMap.pi fun r => Sum.elim (fun i => LinearMap.proj i ∘ₗ f)
      (fun k => LinearMap.proj k ∘ₗ φ.toLinearMap ∘ₗ π) r
  let e' : ((ι ⊕ κ) → K) →ₗ[K] ((ι ⊕ κ) → K) :=
    g ∘ₗ LinearMap.funLeft K K Sum.inl +
      (LinearMap.ker f).subtype ∘ₗ φ.symm.toLinearMap ∘ₗ LinearMap.funLeft K K Sum.inr
  have he' : ∀ v, e' v = g (v ∘ Sum.inl) + ((φ.symm (v ∘ Sum.inr) : LinearMap.ker f) :
      (ι ⊕ κ) → K) := fun v => rfl
  have hee' : e ∘ₗ e' = LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext r
    rw [LinearMap.comp_apply, he', LinearMap.id_apply]
    cases r with
    | inl i =>
      show f (g (v ∘ Sum.inl) + ((φ.symm (v ∘ Sum.inr) : LinearMap.ker f) : (ι ⊕ κ) → K)) i = _
      have hw : f ((φ.symm (v ∘ Sum.inr) : LinearMap.ker f) : (ι ⊕ κ) → K) = 0 :=
        LinearMap.mem_ker.1 (φ.symm (v ∘ Sum.inr)).2
      rw [map_add, hfg, hw, add_zero]
      rfl
    | inr k =>
      show φ (π (g (v ∘ Sum.inl) + ((φ.symm (v ∘ Sum.inr) : LinearMap.ker f) : (ι ⊕ κ) → K))) k = _
      rw [map_add, hπg, hπk, zero_add, LinearEquiv.apply_symm_apply]
      rfl
  refine ⟨LinearMap.toMatrix' e, LinearMap.toMatrix' e', ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hee', LinearMap.toMatrix'_id]
  · intro i c
    rw [LinearMap.toMatrix'_apply]
    show f (Pi.single c 1) i = M i c
    simp [f]
  · intro r i
    rw [LinearMap.toMatrix'_apply, he']
    have h1 : (Pi.single (Sum.inl i) (1 : K) : (ι ⊕ κ) → K) ∘ Sum.inl = Pi.single i 1 := by
      funext i'
      simp [Pi.single_apply]
    have h2 : (Pi.single (Sum.inl i) (1 : K) : (ι ⊕ κ) → K) ∘ Sum.inr = 0 := by
      funext k
      simp
    rw [h1, h2, map_zero]
    simp [g]

/-- An instance of the generalized constrained invertibility problem `GCI`: rectangular zero
patterns for `A` (`ι × κ`) and `B` (`κ × ι`), again recorded by the masks of the free entries,
together with the set `req` of entries of `A * B` that are required to agree with the identity. -/
structure GCIInstance (ι κ : Type) where
  -- Free entries of the left factor `A`.
  freeA : ι → κ → Bool
  -- Free entries of the right factor `B`.
  freeB : κ → ι → Bool
  -- Entries of `A * B` required to agree with the identity matrix.
  req : ι → ι → Bool

/-- The instance is in `GCI` over the field `K`. -/
def GCISolvable (K : Type) [Field K] (G : GCIInstance ι κ) : Prop :=
  ∃ (A : Matrix ι κ K) (B : Matrix κ ι K), (∀ i k, G.freeA i k = false → A i k = 0) ∧
    (∀ k i, G.freeB k i = false → B k i = 0) ∧
    ∀ i i', G.req i i' = true → (A * B) i i' = (1 : Matrix ι ι K) i i'

/-- **Bjerkevik–Botnan–Kerber, Lemma 2 (construction).**  The square `CI` instance on `ι ⊕ κ`
attached to a `GCI` instance: the left factor is `[[I*, A], [∗, ∗]]` and the right factor is
`[[C̄, ∗], [B, ∗]]`, where `I*` is a free diagonal and `C̄` is free exactly off the required
entries. -/
def gciToCI (G : GCIInstance ι κ) : CIInstance (ι ⊕ κ) where
  freeA := fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl i' => decide (i = i')
    | Sum.inl i, Sum.inr k => G.freeA i k
    | Sum.inr _, _ => true
  freeB := fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl i' => !G.req i i'
    | Sum.inr k, Sum.inl i' => G.freeB k i'
    | _, Sum.inr _ => true

/-- **Bjerkevik–Botnan–Kerber, Lemma 2 (`GCI ≤ CI`).**  A `GCI` instance is solvable exactly when
its associated square `CI` instance is. -/
theorem gciSolvable_iff_ciSolvable (G : GCIInstance ι κ) :
    GCISolvable K G ↔ CISolvable K (gciToCI G) := by
  constructor
  · rintro ⟨A, B, hA, hB, hreq⟩
    let M : Matrix ι (ι ⊕ κ) K := fun i c =>
      Sum.elim (fun i' => (1 : Matrix ι ι K) i i') (fun k => A i k) c
    let N : Matrix (ι ⊕ κ) ι K := fun r i' =>
      Sum.elim (fun i => (1 - A * B : Matrix ι ι K) i i') (fun k => B k i') r
    have hMN : M * N = 1 := by
      ext i i'
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [M, N, Matrix.one_apply, Matrix.mul_apply]
    obtain ⟨E, E', hEE', hE, hE'⟩ := exists_square_completion M N hMN
    refine ⟨E, E', ?_, ?_, hEE'⟩
    · intro r c hf
      cases r with
      | inl i =>
        cases c with
        | inl i' =>
          have hne : i ≠ i' := by simpa [gciToCI] using hf
          rw [hE]
          simp [M, Matrix.one_apply, hne]
        | inr k =>
          rw [hE]
          exact hA i k hf
      | inr k => simp [gciToCI] at hf
    · intro r c hf
      cases c with
      | inl i' =>
        rw [hE']
        cases r with
        | inl i =>
          have hr : G.req i i' = true := by simpa [gciToCI] using hf
          simp [N, hreq i i' hr]
        | inr k => exact hB k i' hf
      | inr k => cases r <;> simp [gciToCI] at hf
  · rintro ⟨A', B', hA', hB', hAB⟩
    refine ⟨fun i k => A' (Sum.inl i) (Sum.inr k), fun k i' => B' (Sum.inr k) (Sum.inl i'),
      fun i k hf => hA' _ _ hf, fun k i hf => hB' _ _ hf, ?_⟩
    intro i i' hr
    have h := congrFun (congrFun hAB (Sum.inl i)) (Sum.inl i')
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    have h0 : ∑ i'', A' (Sum.inl i) (Sum.inl i'') * B' (Sum.inl i'') (Sum.inl i') = 0 := by
      refine Finset.sum_eq_zero fun i'' _ => ?_
      by_cases hii : i = i''
      · subst hii
        rw [hB' (Sum.inl i) (Sum.inl i') (by simp [gciToCI, hr]), mul_zero]
      · rw [hA' (Sum.inl i) (Sum.inl i'') (by simp [gciToCI, hii]), zero_mul]
    rw [h0, zero_add] at h
    show (∑ k, A' (Sum.inl i) (Sum.inr k) * B' (Sum.inr k) (Sum.inl i')) = (1 : Matrix ι ι K) i i'
    rw [h]
    simp [Matrix.one_apply]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- Entries of a product of two pattern-respecting matrices only receive contributions from the
positions that are free in both factors. -/
theorem masked_mul_apply (A : Matrix ι κ K) (B : Matrix κ ι K) (fA : ι → κ → Bool)
    (fB : κ → ι → Bool) (hA : ∀ i k, fA i k = false → A i k = 0)
    (hB : ∀ k i, fB k i = false → B k i = 0) (r r' : ι) :
    (A * B) r r' = ∑ c, if (fA r c && fB c r') = true then A r c * B c r' else 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h1 : fA r c = true
  · by_cases h2 : fB c r' = true
    · simp [h1, h2]
    · simp [h1, h2, hB c r' (by simpa using h2)]
  · simp [h1, hA r c (by simpa using h1)]

end Completion

/-! ## Section 6. The Bjerkevik–Botnan–Kerber gadget reduction `3-SAT ≤ GCI` -/

section ThreeSAT

variable {K : Type} [Field K] {n m : ℕ}

/-- A 3-CNF formula with `n` variables and `m` clauses: clause `j` consists of the three literals
`lit j 0`, `lit j 1`, `lit j 2`, each a variable together with its polarity (`true` = positive). -/
structure CNF3 (n m : ℕ) where
  -- The `t`-th literal of the `j`-th clause.
  lit : Fin m → Fin 3 → Fin n × Bool

/-- The assignment `σ` satisfies the formula: every clause contains a true literal. -/
def CNF3.Satisfies (φ : CNF3 n m) (σ : Fin n → Bool) : Prop :=
  ∀ j, ∃ t, σ (φ.lit j t).1 = (φ.lit j t).2

/-- The formula is satisfiable. -/
def CNF3.Satisfiable (φ : CNF3 n m) : Prop :=
  ∃ σ, φ.Satisfies σ

/-- Rows of the left factor of the gadget (equivalently columns of the right factor): a top row,
two rows per variable, and one row per clause. -/
abbrev SatRow (n m : ℕ) : Type := Unit ⊕ (Fin n ⊕ (Fin n ⊕ Fin m))

/-- Columns of the left factor of the gadget (equivalently rows of the right factor): three
columns per variable (positive, negative, auxiliary) and one last column. -/
abbrev SatCol (n : ℕ) : Type := Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Unit))

/-- The top row. -/
@[match_pattern] abbrev rTop : SatRow n m := Sum.inl ()

/-- The first row of the gadget of variable `k`. -/
@[match_pattern] abbrev rOne (k : Fin n) : SatRow n m := Sum.inr (Sum.inl k)

/-- The second row of the gadget of variable `k`. -/
@[match_pattern] abbrev rTwo (k : Fin n) : SatRow n m := Sum.inr (Sum.inr (Sum.inl k))

/-- The row of clause `j`. -/
@[match_pattern] abbrev rCls (j : Fin m) : SatRow n m := Sum.inr (Sum.inr (Sum.inr j))

/-- The column recording that variable `k` is true. -/
@[match_pattern] abbrev cPos (k : Fin n) : SatCol n := Sum.inl k

/-- The column recording that variable `k` is false. -/
@[match_pattern] abbrev cNeg (k : Fin n) : SatCol n := Sum.inr (Sum.inl k)

/-- The auxiliary column of the gadget of variable `k`. -/
@[match_pattern] abbrev cAux (k : Fin n) : SatCol n := Sum.inr (Sum.inr (Sum.inl k))

/-- The last column. -/
@[match_pattern] abbrev cLast : SatCol n := Sum.inr (Sum.inr (Sum.inr ()))

/-- Free entries of the left factor `A` of the gadget instance. -/
def satFreeA : SatRow n m → SatCol n → Bool
  | rTop, cPos _ => true
  | rTop, cNeg _ => true
  | rTop, cAux _ => false
  | rTop, cLast => true
  | rOne k, cPos k' => decide (k = k')
  | rOne _, cNeg _ => false
  | rOne k, cAux k' => decide (k = k')
  | rOne _, cLast => false
  | rTwo _, cPos _ => false
  | rTwo k, cNeg k' => decide (k = k')
  | rTwo k, cAux k' => decide (k = k')
  | rTwo _, cLast => false
  | rCls _, cPos _ => false
  | rCls _, cNeg _ => false
  | rCls _, cAux _ => false
  | rCls _, cLast => true

/-- Free entries of the right factor `B` of the gadget instance; the column of clause `j` is free
at the last row and at the rows of the literals occurring in the clause. -/
def satFreeB (φ : CNF3 n m) : SatCol n → SatRow n m → Bool
  | cPos _, rTop => false
  | cNeg _, rTop => false
  | cAux _, rTop => false
  | cLast, rTop => true
  | cPos k', rOne k => decide (k = k')
  | cNeg _, rOne _ => false
  | cAux k', rOne k => decide (k = k')
  | cLast, rOne _ => false
  | cPos _, rTwo _ => false
  | cNeg k', rTwo k => decide (k = k')
  | cAux k', rTwo k => decide (k = k')
  | cLast, rTwo _ => false
  | cPos k, rCls j => decide (∃ t, φ.lit j t = (k, true))
  | cNeg k, rCls j => decide (∃ t, φ.lit j t = (k, false))
  | cAux _, rCls _ => false
  | cLast, rCls _ => true

/-- Entries of `A * B` required to agree with the identity: the whole top row, the variable
block (against the top and the variable rows), and the diagonal of the clause block. -/
def satReq : SatRow n m → SatRow n m → Bool
  | rTop, rTop => true
  | rTop, rOne _ => true
  | rTop, rTwo _ => true
  | rTop, rCls _ => true
  | rOne _, rTop => true
  | rOne _, rOne _ => true
  | rOne _, rTwo _ => true
  | rOne _, rCls _ => false
  | rTwo _, rTop => true
  | rTwo _, rOne _ => true
  | rTwo _, rTwo _ => true
  | rTwo _, rCls _ => false
  | rCls _, rTop => false
  | rCls _, rOne _ => false
  | rCls _, rTwo _ => false
  | rCls j, rCls j' => decide (j = j')

/-- **Bjerkevik–Botnan–Kerber, Section 2 (construction).**  The `GCI` instance attached to a 3-CNF
formula: `2n + 1 + m` rows and `3n + 1` columns. -/
def satGCI (φ : CNF3 n m) : GCIInstance (SatRow n m) (SatCol n) where
  freeA := satFreeA
  freeB := satFreeB φ
  req := satReq

/-- Sums over the gadget columns split into the three variable blocks and the last column. -/
theorem sum_satCol (f : SatCol n → K) :
    ∑ c, f c = ∑ k, f (cPos k) + (∑ k, f (cNeg k) + (∑ k, f (cAux k) + f cLast)) := by
  simp [Fintype.sum_sum_type]

/-- **Bjerkevik–Botnan–Kerber, Lemmas 3 and 4 (soundness).**  A solution of the gadget instance
yields a satisfying assignment: variable `k` is true when the top-row entry in column `cPos k` is
nonzero. -/
theorem satisfiable_of_gciSolvable (φ : CNF3 n m) (h : GCISolvable K (satGCI φ)) :
    φ.Satisfiable := by
  classical
  obtain ⟨A, B, hA, hB, hreq⟩ := h
  have key : ∀ r r', satReq r r' = true →
      (∑ c, if (satFreeA r c && satFreeB φ c r') = true then A r c * B c r' else 0) =
        (1 : Matrix (SatRow n m) (SatRow n m) K) r r' := by
    intro r r' hr
    rw [← masked_mul_apply A B satFreeA (satFreeB φ) hA hB]
    exact hreq r r' hr
  have hγ : A rTop cLast * B cLast rTop = 1 := by
    have h := key rTop rTop rfl
    rw [sum_satCol] at h
    simpa [satFreeA, satFreeB] using h
  have hvar : ∀ k, A rTop (cPos k) = 0 ∨ A rTop (cNeg k) = 0 := by
    intro k
    have E1 : A rTop (cPos k) * B (cPos k) (rOne k) = 0 := by
      have h := key rTop (rOne k) rfl
      rw [sum_satCol] at h
      simpa [satFreeA, satFreeB] using h
    have E2 : A rTop (cNeg k) * B (cNeg k) (rTwo k) = 0 := by
      have h := key rTop (rTwo k) rfl
      rw [sum_satCol] at h
      simpa [satFreeA, satFreeB] using h
    have E3 : A (rOne k) (cPos k) * B (cPos k) (rOne k) +
        A (rOne k) (cAux k) * B (cAux k) (rOne k) = 1 := by
      have h := key (rOne k) (rOne k) rfl
      rw [sum_satCol] at h
      simpa [satFreeA, satFreeB] using h
    have E4 : A (rOne k) (cAux k) * B (cAux k) (rTwo k) = 0 := by
      have h := key (rOne k) (rTwo k) rfl
      rw [sum_satCol] at h
      simpa [satFreeA, satFreeB] using h
    have E6 : A (rTwo k) (cNeg k) * B (cNeg k) (rTwo k) +
        A (rTwo k) (cAux k) * B (cAux k) (rTwo k) = 1 := by
      have h := key (rTwo k) (rTwo k) rfl
      rw [sum_satCol] at h
      simpa [satFreeA, satFreeB] using h
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hx : B (cPos k) (rOne k) = 0 := (mul_eq_zero.1 E1).resolve_left ha
    have hy : B (cNeg k) (rTwo k) = 0 := (mul_eq_zero.1 E2).resolve_left hb
    rw [hx, mul_zero, zero_add] at E3
    rw [hy, mul_zero, zero_add] at E6
    have h1 : A (rOne k) (cAux k) ≠ 0 := left_ne_zero_of_mul_eq_one E3
    have h2 : B (cAux k) (rTwo k) ≠ 0 := right_ne_zero_of_mul_eq_one E6
    exact mul_ne_zero h1 h2 E4
  have hcls : ∀ j, ∃ k, (A rTop (cPos k) ≠ 0 ∧ ∃ t, φ.lit j t = (k, true)) ∨
      (A rTop (cNeg k) ≠ 0 ∧ ∃ t, φ.lit j t = (k, false)) := by
    intro j
    have hl : A (rCls j) cLast * B cLast (rCls j) = 1 := by
      have h := key (rCls j) (rCls j) (by simp [satReq])
      rw [sum_satCol] at h
      simpa [satFreeA, satFreeB] using h
    have h0 := key rTop (rCls j) rfl
    rw [sum_satCol] at h0
    simp only [satFreeA, satFreeB, Bool.true_and, Bool.false_and, decide_eq_true_eq] at h0
    by_contra hcon
    push Not at hcon
    have s1 : (∑ k, if ∃ t, φ.lit j t = (k, true) then A rTop (cPos k) * B (cPos k) (rCls j)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hex
      · by_cases ha : A rTop (cPos k) = 0
        · rw [ha, zero_mul]
        · obtain ⟨t, ht⟩ := hex
          exact absurd ht ((hcon k).1 ha t)
      · rfl
    have s2 : (∑ k, if ∃ t, φ.lit j t = (k, false) then A rTop (cNeg k) * B (cNeg k) (rCls j)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hex
      · by_cases ha : A rTop (cNeg k) = 0
        · rw [ha, zero_mul]
        · obtain ⟨t, ht⟩ := hex
          exact absurd ht ((hcon k).2 ha t)
      · rfl
    rw [s1, s2] at h0
    have h0' : A rTop cLast * B cLast (rCls j) = 0 := by simpa using h0
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hγ) (right_ne_zero_of_mul_eq_one hl) h0'
  refine ⟨fun k => decide (A rTop (cPos k) ≠ 0), fun j => ?_⟩
  obtain ⟨k, ⟨ha, t, ht⟩ | ⟨hb, t, ht⟩⟩ := hcls j
  · exact ⟨t, by simp [ht, ha]⟩
  · have ha : A rTop (cPos k) = 0 := (hvar k).resolve_right hb
    exact ⟨t, by simp [ht, ha]⟩

/-- The left factor of the solution of the gadget instance built from an assignment `σ`. -/
def satWitnessA (K : Type) [Field K] (σ : Fin n → Bool) : Matrix (SatRow n m) (SatCol n) K
  | rTop, cPos k => if σ k = true then 1 else 0
  | rTop, cNeg k => if σ k = true then 0 else 1
  | rTop, cAux _ => 0
  | rTop, cLast => 1
  | rOne k, cPos k' => if k = k' then (if σ k = true then 0 else 1) else 0
  | rOne _, cNeg _ => 0
  | rOne k, cAux k' => if k = k' then (if σ k = true then 1 else 0) else 0
  | rOne _, cLast => 0
  | rTwo _, cPos _ => 0
  | rTwo k, cNeg k' => if k = k' then (if σ k = true then 1 else 0) else 0
  | rTwo k, cAux k' => if k = k' then (if σ k = true then 0 else 1) else 0
  | rTwo _, cLast => 0
  | rCls _, cPos _ => 0
  | rCls _, cNeg _ => 0
  | rCls _, cAux _ => 0
  | rCls _, cLast => 1

/-- The right factor of the solution of the gadget instance built from an assignment `σ` and a
choice `w j` of a true literal in each clause. -/
def satWitnessB (K : Type) [Field K] (φ : CNF3 n m) (σ : Fin n → Bool) (w : Fin m → Fin 3) :
    Matrix (SatCol n) (SatRow n m) K
  | cPos _, rTop => 0
  | cNeg _, rTop => 0
  | cAux _, rTop => 0
  | cLast, rTop => 1
  | cPos k', rOne k => if k = k' then (if σ k = true then 0 else 1) else 0
  | cNeg _, rOne _ => 0
  | cAux k', rOne k => if k = k' then (if σ k = true then 1 else 0) else 0
  | cLast, rOne _ => 0
  | cPos _, rTwo _ => 0
  | cNeg k', rTwo k => if k = k' then (if σ k = true then 1 else 0) else 0
  | cAux k', rTwo k => if k = k' then (if σ k = true then 0 else 1) else 0
  | cLast, rTwo _ => 0
  | cPos k, rCls j => if φ.lit j (w j) = (k, true) then -1 else 0
  | cNeg k, rCls j => if φ.lit j (w j) = (k, false) then -1 else 0
  | cAux _, rCls _ => 0
  | cLast, rCls _ => 1

/-- **Bjerkevik–Botnan–Kerber, Lemmas 3 and 4 (completeness).**  A satisfying assignment yields a
solution of the gadget instance. -/
theorem gciSolvable_of_satisfiable (φ : CNF3 n m) (h : φ.Satisfiable) :
    GCISolvable K (satGCI φ) := by
  classical
  obtain ⟨σ, hσ⟩ := h
  choose w hw using hσ
  refine ⟨satWitnessA K σ, satWitnessB K φ σ w, ?_, ?_, ?_⟩
  · intro r c hf
    rcases r with (_ | k | k | j) <;> rcases c with (k' | k' | k' | _) <;>
      simp_all [satGCI, satFreeA, satWitnessA]
  · intro c r hf
    rcases r with (_ | k | k | j) <;> rcases c with (k' | k' | k' | _) <;>
      simp_all [satGCI, satFreeB, satWitnessB]
  · intro r r' hr
    rw [Matrix.mul_apply, sum_satCol]
    rcases r with (_ | k | k | j) <;> rcases r' with (_ | k' | k' | j')
    all_goals simp [satGCI, satReq] at hr
    all_goals simp [satWitnessA, satWitnessB, Matrix.one_apply]
    · have hw' := hw j'
      rcases hl : φ.lit j' (w j') with ⟨k₀, b₀⟩
      rw [hl] at hw'
      cases b₀ <;> simp_all
    · by_cases hk : k = k' <;> cases hσ : σ k' <;> simp_all
    · rintro h rfl
      exact h
    · rintro h rfl
      exact h
    · by_cases hk : k = k' <;> cases hσ : σ k' <;> simp_all
    · exact hr

end ThreeSAT

/-! ## Section 7. The reduction chain `3-SAT ≤ GCI ≤ CI ≤ 1-Interleaving` and `< 3`-inapproximability -/

section Chain

variable (K : Type) [Field K] {n m : ℕ}

/-- **`3-SAT ≤ GCI`** (Bjerkevik–Botnan–Kerber, Lemma 4). -/
theorem satisfiable_iff_gciSolvable (φ : CNF3 n m) : φ.Satisfiable ↔ GCISolvable K (satGCI φ) :=
  ⟨gciSolvable_of_satisfiable φ, satisfiable_of_gciSolvable φ⟩

/-- The square `CI` instance attached to a 3-CNF formula, of dimension `5n + m + 2`. -/
def satCI (φ : CNF3 n m) : CIInstance (SatRow n m ⊕ SatCol n) :=
  gciToCI (satGCI φ)

/-- **`3-SAT ≤ CI`** (Bjerkevik–Botnan–Kerber, Theorem 5): a 3-CNF formula is satisfiable exactly
when its `CI` instance is solvable, over every field. -/
theorem satisfiable_iff_ciSolvable (φ : CNF3 n m) : φ.Satisfiable ↔ CISolvable K (satCI φ) :=
  (satisfiable_iff_gciSolvable K φ).trans (gciSolvable_iff_ciSolvable _)

/-- The reduction is linear-size: the `CI` instance of a formula with `n` variables and `m` clauses
has dimension `5n + m + 2`, so the two modules have `5n + m + 2` staircase summands, each with
`2 (5n + m + 2)` corners. -/
theorem satCI_card : Fintype.card (SatRow n m ⊕ SatCol n) = 5 * n + m + 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- **`3-SAT ≤ 1-Interleaving`** (Bjerkevik–Botnan–Kerber, Theorem 7): a formula is satisfiable
exactly when its two staircase-decomposable modules are `1`-interleaved. -/
theorem satisfiable_iff_gridInterleaved_one (φ : CNF3 n m) :
    φ.Satisfiable ↔ GridInterleaved 1 (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ)) :=
  (satisfiable_iff_ciSolvable K φ).trans (ci_gridInterleaved_iff (satCI φ) 1 le_rfl (by omega)).symm

/-- **`3-SAT ≤ InterleavingDistanceLeOne`**: a formula is satisfiable exactly when the
interleaving distance of its two modules is at most `1`. -/
theorem satisfiable_iff_interleavingDistanceLeOne (φ : CNF3 n m) :
    φ.Satisfiable ↔
      InterleavingDistanceLeOne (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ)) :=
  (satisfiable_iff_gridInterleaved_one K φ).trans (interleavingDistanceLeOne_iff _ _).symm

open Classical in
/-- The interleaving distance of the two modules of a formula is `1` if the formula is
satisfiable and `3` otherwise: a gap that no value in between can bridge. -/
theorem sat_interleavingDistance (φ : CNF3 n m) :
    IsInterleavingDistance (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ))
      (if φ.Satisfiable then 1 else 3) := by
  have h := ci_interleavingDistance (K := K) (satCI φ)
  by_cases hs : φ.Satisfiable
  · simpa only [hs, (satisfiable_iff_ciSolvable K φ).1 hs, ↓reduceIte] using h
  · have hc : ¬ CISolvable K (satCI φ) := fun hc => hs ((satisfiable_iff_ciSolvable K φ).2 hc)
    simpa only [hs, hc, ↓reduceIte] using h

/-- **Any exact decision procedure for `1`-interleaving decides 3-SAT** through the reduction. -/
theorem interleaving_oracle_decides_threeSAT
    (dec : PersMod K (ℤ × ℤ) → PersMod K (ℤ × ℤ) → Bool)
    (hdec : ∀ M N, dec M N = true ↔ GridInterleaved 1 M N) (φ : CNF3 n m) :
    dec (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ)) = true ↔ φ.Satisfiable :=
  (hdec _ _).trans (satisfiable_iff_gridInterleaved_one K φ).symm

/-- **`< 3`-approximating the interleaving distance decides 3-SAT** (Bjerkevik–Botnan–Kerber,
Theorem 8): any map `approx` with `d_I ≤ approx ≤ c · d_I` for a factor `c < 3` separates
satisfiable from unsatisfiable formulas at the threshold `3`. -/
theorem approx_oracle_decides_threeSAT (c : ℚ) (hc : c < 3)
    (approx : PersMod K (ℤ × ℤ) → PersMod K (ℤ × ℤ) → ℚ)
    (happrox : ∀ M N d, IsInterleavingDistance M N d →
      (d : ℚ) ≤ approx M N ∧ approx M N ≤ c * d) (φ : CNF3 n m) :
    approx (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ)) < 3 ↔ φ.Satisfiable := by
  classical
  obtain ⟨hlo, hhi⟩ := happrox _ _ _ (sat_interleavingDistance K φ)
  exact (ci_approx_lt_three_iff (satCI φ) _ (sat_interleavingDistance K φ) c _ hc hlo hhi).trans
    (satisfiable_iff_ciSolvable K φ).symm

end Chain

/-! ## Section 8. Concrete machine-checked witnesses -/

section Witnesses

/-- The solvable `3 × 3` example instance of Bjerkevik–Botnan–Kerber, Section 2: `A` is
constrained at the entries `(2, 2)`, `(3, 3)` and `B` at the entries `(2, 3)`, `(3, 2)`
(one-based). -/
def bbkExampleCI : CIInstance (Fin 3) where
  freeA := fun i j => !(decide (i = 1 ∧ j = 1) || decide (i = 2 ∧ j = 2))
  freeB := fun i j => !(decide (i = 1 ∧ j = 2) || decide (i = 2 ∧ j = 1))

/-- The example instance is solvable over `ZMod 2`, by an explicit pair of matrices. -/
theorem bbkExampleCI_solvable : CISolvable (ZMod 2) bbkExampleCI :=
  ⟨!![1, 1, 1; 1, 0, 1; 1, 1, 0], !![1, 1, 1; 1, 1, 0; 1, 0, 1],
    fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide, by decide⟩

/-- The unsolvable `3 × 3` example instance of Bjerkevik–Botnan–Kerber, Section 2: the first row
of `A` is free only in the middle, where the first column of `B` is constrained. -/
def bbkBadCI : CIInstance (Fin 3) where
  freeA := fun i j => !decide (i = 0 ∧ j ≠ 1)
  freeB := fun i j => !decide (i = 1 ∧ j = 0)

/-- The second example instance is unsolvable over every field: the `(1, 1)` entry of `A * B`
vanishes identically. -/
theorem bbkBadCI_not_solvable (K : Type) [Field K] : ¬ CISolvable K bbkBadCI := by
  rintro ⟨A, B, hA, hB, hAB⟩
  have h := congrFun (congrFun hAB 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_three, hA 0 0 (by decide), hA 0 2 (by decide),
    hB 1 0 (by decide)] at h
  simp at h

/-- Consequently the interleaving distance of the modules of the solvable example is `1`. -/
theorem bbkExampleCI_interleavingDistance :
    IsInterleavingDistance (ciModuleM (ZMod 2) bbkExampleCI) (ciModuleN (ZMod 2) bbkExampleCI)
      1 := by
  classical
  simpa only [bbkExampleCI_solvable, ↓reduceIte] using
    ci_interleavingDistance (K := ZMod 2) bbkExampleCI

/-- ... and the interleaving distance of the modules of the unsolvable example is `3`. -/
theorem bbkBadCI_interleavingDistance (K : Type) [Field K] :
    IsInterleavingDistance (ciModuleM K bbkBadCI) (ciModuleN K bbkBadCI) 3 := by
  classical
  simpa only [bbkBadCI_not_solvable K, ↓reduceIte] using
    ci_interleavingDistance (K := K) bbkBadCI

/-- The one-clause formula `x₀ ∨ x₀ ∨ x₀`. -/
def cnfTrivial : CNF3 1 1 where
  lit := fun _ _ => (0, true)

/-- The two-clause contradiction `(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)`. -/
def cnfContradiction : CNF3 1 2 where
  lit := fun j _ => (0, decide (j = 0))

/-- The one-clause formula is satisfiable. -/
theorem cnfTrivial_satisfiable : cnfTrivial.Satisfiable :=
  ⟨fun _ => true, fun _ => ⟨0, rfl⟩⟩

/-- The contradiction is unsatisfiable. -/
theorem cnfContradiction_not_satisfiable : ¬ cnfContradiction.Satisfiable := by
  rintro ⟨σ, h⟩
  obtain ⟨t0, h0⟩ := h 0
  obtain ⟨t1, h1⟩ := h 1
  simp [cnfContradiction] at h0 h1
  rw [h0] at h1
  exact Bool.noConfusion h1

/-- Gap witness: over `ZMod 2` the modules of the satisfiable formula are at interleaving
distance `1`, and those of the contradiction are at interleaving distance `3`. -/
theorem sat_gap_witness :
    IsInterleavingDistance (ciModuleM (ZMod 2) (satCI cnfTrivial))
        (ciModuleN (ZMod 2) (satCI cnfTrivial)) 1 ∧
      IsInterleavingDistance (ciModuleM (ZMod 2) (satCI cnfContradiction))
        (ciModuleN (ZMod 2) (satCI cnfContradiction)) 3 := by
  classical
  constructor
  · simpa only [cnfTrivial_satisfiable, ↓reduceIte] using
      sat_interleavingDistance (ZMod 2) cnfTrivial
  · simpa only [cnfContradiction_not_satisfiable, ↓reduceIte] using
      sat_interleavingDistance (ZMod 2) cnfContradiction

/-- Pattern checks of the gadget by kernel evaluation: the top row of the left factor is free in
the positive, negative, and last columns and constrained in the auxiliary column, and the
dimension of the `CI` instance of a formula with `2` variables and `3` clauses is `15`. -/
theorem gadget_decide_witnesses :
    satFreeA (n := 2) (m := 3) rTop (cPos 0) = true ∧
      satFreeA (n := 2) (m := 3) rTop (cNeg 1) = true ∧
      satFreeA (n := 2) (m := 3) rTop (cAux 0) = false ∧
      satFreeA (n := 2) (m := 3) rTop cLast = true ∧
      satFreeA (n := 2) (m := 3) (rOne 0) (cPos 1) = false ∧
      satReq (n := 2) (m := 3) (rCls 0) (rCls 1) = false ∧
      Fintype.card (SatRow 2 3 ⊕ SatCol 2) = 15 := by
  decide

end Witnesses

end PNP.MultiparameterInterleavingHardnessCore
