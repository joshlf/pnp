/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaurStrassenReverseGradientCore
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Elusive Polynomial Maps and Circuit Parametrization

This module sets up the basic theory of *elusive* polynomial maps from Ran Raz, *Elusive Functions
and Lower Bounds for Arithmetic Circuits*, Theory of Computing 6(7):135–177, 2010
(`doi:10.4086/toc.2010.v006a007`; conference version STOC 2008).

A polynomial map `f : F^n → F^m` is given by `m` coordinate polynomials
`f j : MvPolynomial (Fin n) F` (the type `PolyMap F n m`). Raz calls `f` *`(s, r)`-elusive* if
for every polynomial map `Γ : F^s → F^m` all of whose coordinates have total degree at most `r`,
the image of `f` is **not** contained in the image of `Γ`. In this file that is `IsElusive f s r`.

The point of the definition is the following *parametrization principle*: whenever a
computation of `f` passes through a "narrow waist" of `s` intermediate values, after which the
outputs are computed by a polynomial map of degree at most `r`, the image of `f` sits inside the
image of that degree-`r` map. An `(s, r)`-elusive `f` therefore cannot be computed that way.

Contents:

1. **Basic notions.** `PolyMap`, pointwise evaluation `PolyMap.evalAt`, `PolyMap.image`, degree
   bounds `PolyMap.DegLE`, composition `PolyMap.comp` (via `MvPolynomial.bind₁`), and the degree
   bound `totalDegree_bind₁_le` for composition.
2. **Closure and monotonicity.** `elusive_anti_mono` (smaller `s` and `r` keep elusiveness),
   `elusive_coord_projection` (if some re-indexed sub-family of coordinates is elusive then so is
   the whole map), `elusive_linear_equiv_invariant` (invariance under invertible linear changes of
   output coordinates), `elusive_of_comp_input` (precomposition can only shrink the image), and the
   sanity facts `not_elusive_self` and `not_elusive_of_le` (an `(s, r)`-elusive map with `r ≥ 1`
   needs `s < m`).
3. **The factorization principle.** `not_elusive_of_factor`: if `f(x) = T(φ(x))` for a degree-`r`
   map `T` in `s` variables and *any* function `φ`, then `f` is not `(s, r)`-elusive.
4. **Layered circuits.** `LayeredCircuit F n m` stacks polynomial layers. Cutting it `k` layers
   below the outputs (`LayeredCircuit.exists_cut`) exhibits the outputs as a degree-`δ ^ k`
   polynomial map of the `cutWidth k` values on the cut, when every layer has degree `≤ δ`.
   Consequently (`layered_cut_width_gt`, `layered_size_lb`) an `(s, δ ^ k)`-elusive map forces
   every one of the top `k + 1` layers to have more than `s` gates.
5. **Top fan-in circuits.** `TopSumCircuit` covers `ΣΠ`, `ΣΠΣ`, `ΣΠΣΠ`, … circuits: an affine
   output layer over `k` arbitrary sub-polynomials. `topSum_fanin_gt` shows that an
   `(s, 1)`-elusive map needs top fan-in `k > s`.
6. **Straight-line circuits.** For the division-free straight-line circuits
   `MultiOutLinArithDAG` of `PNP.BaurStrassenReverseGradientCore`:
   - `StraightLine.compose` glues a top circuit with `s` inputs onto a bottom circuit with
     `s` outputs; `evalVec_compose` proves the glued circuit evaluates as the composition.
   - `totalDegree_wire_le` bounds the degree of each wire by its formal syntactic degree.
   - `arithCircuit_eval_in_poly_image` (the parametrization lemma): the output vector of a circuit
     cut at `s` wires lies in the image of the degree-`r` polynomial map in `s` variables computed
     by the part above the cut, where `r` bounds the syntactic degree of that part.
   - `circuit_image_parametrized_by_deg_one`: any well-formed circuit with `S` gates computes a map
     whose image lies in the image of a degree-1 map in `S` variables (cut at every wire), so an
     `(s, 1)`-elusive map needs more than `s` gates.
7. **Cutting at the multiplication gates.** Every wire is an affine function of the inputs and of
   the outputs of the multiplication gates (`StraightLine.affWires`). With the variable-compression
   lemma `not_elusive_of_vars`, `circuit_mult_cut` shows that a circuit with `M` non-scalar
   multiplications computing `f : F^n → F^m` forces `f` to be non-`(n + M, 1)`-elusive.
-/

namespace PNP.ElusivePolynomialMapsCore

open MvPolynomial
open scoped BigOperators
open PNP.BaurStrassenReverseGradientCore

/-! ## Section 1: Polynomial maps, images, and degree -/

/-- A polynomial map `F^n → F^m`, given by its `m` coordinate polynomials in `n` variables. -/
abbrev PolyMap (F : Type) [CommSemiring F] (n m : ℕ) : Type :=
  Fin m → MvPolynomial (Fin n) F

namespace PolyMap

variable {F : Type} [Field F]

/-- Pointwise evaluation of a polynomial map at `x : F^n`. -/
def evalAt {n m : ℕ} (f : PolyMap F n m) (x : Fin n → F) : Fin m → F :=
  fun j => eval x (f j)

/-- The image `{f(x) : x ∈ F^n} ⊆ F^m` of a polynomial map. -/
def image {n m : ℕ} (f : PolyMap F n m) : Set (Fin m → F) :=
  Set.range f.evalAt

/-- Every coordinate polynomial of `f` has total degree at most `r`. -/
def DegLE {n m : ℕ} (f : PolyMap F n m) (r : ℕ) : Prop :=
  ∀ j, (f j).totalDegree ≤ r

/-- Composition `T ∘ B` of polynomial maps, computed by substituting `B` into `T`. -/
noncomputable def comp {n s m : ℕ} (T : PolyMap F s m) (B : PolyMap F n s) : PolyMap F n m :=
  fun j => bind₁ B (T j)

/-- Re-indexing (selecting, repeating, or permuting) the coordinates of a map along
`σ : Fin m' → Fin m`. -/
def reindex {n m m' : ℕ} (σ : Fin m' → Fin m) (f : PolyMap F n m) : PolyMap F n m' :=
  fun j => f (σ j)

/-- Post-composition with the linear map `v ↦ A v` given by a matrix `A`. -/
noncomputable def linComp {n m m' : ℕ} (A : Matrix (Fin m') (Fin m) F) (f : PolyMap F n m) :
    PolyMap F n m' :=
  fun j => ∑ k, C (A j k) * f k

/-- The identity map of `F^n`, whose coordinates are the variables. -/
noncomputable def ident (n : ℕ) : PolyMap F n n :=
  fun j => X j

/-- Evaluation of a composition is the composition of evaluations. -/
theorem evalAt_comp {n s m : ℕ} (T : PolyMap F s m) (B : PolyMap F n s) (x : Fin n → F) :
    (T.comp B).evalAt x = T.evalAt (B.evalAt x) := by
  funext j
  exact eval₂Hom_bind₁ (RingHom.id F) x B (T j)

/-- Evaluation of a re-indexed map. -/
theorem evalAt_reindex {n m m' : ℕ} (σ : Fin m' → Fin m) (f : PolyMap F n m) (x : Fin n → F) :
    (f.reindex σ).evalAt x = fun j => f.evalAt x (σ j) :=
  rfl

/-- Evaluation of `linComp A f` is matrix-vector multiplication by `A`. -/
theorem evalAt_linComp {n m m' : ℕ} (A : Matrix (Fin m') (Fin m) F) (f : PolyMap F n m)
    (x : Fin n → F) : (f.linComp A).evalAt x = A.mulVec (f.evalAt x) := by
  funext j
  simp [evalAt, linComp, Matrix.mulVec, dotProduct, map_sum]

/-- The identity map evaluates to its argument. -/
theorem evalAt_ident (n : ℕ) (x : Fin n → F) : (ident n : PolyMap F n n).evalAt x = x := by
  funext j
  simp [evalAt, ident]

/-- Degree bounds are monotone in the bound. -/
theorem DegLE.mono {n m : ℕ} {f : PolyMap F n m} {r r' : ℕ} (h : f.DegLE r) (hr : r ≤ r') :
    f.DegLE r' :=
  fun j => (h j).trans hr

/-- The identity map has degree at most one. -/
theorem degLE_ident (n : ℕ) : (ident n : PolyMap F n n).DegLE 1 := by
  intro j
  simp [ident, totalDegree_X]

/-- Substituting polynomials of degree `≤ b` into a polynomial of degree `≤ a` gives degree
`≤ a * b`. -/
theorem totalDegree_bind₁_le {σ τ : Type} (g : σ → MvPolynomial τ F) (p : MvPolynomial σ F)
    {b : ℕ} (hg : ∀ i, (g i).totalDegree ≤ b) :
    (bind₁ g p).totalDegree ≤ p.totalDegree * b := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hle : (∑ i ∈ d.support, d i) ≤ p.totalDegree := le_totalDegree hd
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i * b :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ = (∑ i ∈ d.support, d i) * b := by rw [Finset.sum_mul]
    _ ≤ p.totalDegree * b := Nat.mul_le_mul_right _ hle

/-- Composing a degree-`≤ a` map after a degree-`≤ b` map gives a degree-`≤ a * b` map. -/
theorem DegLE.comp {n s m : ℕ} {T : PolyMap F s m} {B : PolyMap F n s} {a b : ℕ}
    (hT : T.DegLE a) (hB : B.DegLE b) : (T.comp B).DegLE (a * b) :=
  fun j => (totalDegree_bind₁_le B (T j) hB).trans (Nat.mul_le_mul_right _ (hT j))

/-- Re-indexing preserves degree bounds. -/
theorem DegLE.reindex {n m m' : ℕ} {f : PolyMap F n m} {r : ℕ} (h : f.DegLE r)
    (σ : Fin m' → Fin m) : (f.reindex σ).DegLE r :=
  fun j => h (σ j)

/-- Linear post-composition preserves degree bounds. -/
theorem DegLE.linComp {n m m' : ℕ} {f : PolyMap F n m} {r : ℕ} (h : f.DegLE r)
    (A : Matrix (Fin m') (Fin m) F) : (f.linComp A).DegLE r := by
  intro j
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact h k

/-- The image of a composition lies in the image of the outer map. -/
theorem image_comp_subset {n s m : ℕ} (T : PolyMap F s m) (B : PolyMap F n s) :
    (T.comp B).image ⊆ T.image := by
  rintro v ⟨x, rfl⟩
  exact ⟨B.evalAt x, (evalAt_comp T B x).symm⟩

end PolyMap

/-! ## Section 2: Elusive maps and their closure properties -/

open PolyMap

variable {F : Type} [Field F]

/-- **Raz's `(s, r)`-elusive maps.** A polynomial map `f : F^n → F^m` is `(s, r)`-elusive if no
polynomial map `Γ : F^s → F^m` of degree at most `r` has an image containing the image of `f`. -/
def IsElusive {n m : ℕ} (f : PolyMap F n m) (s r : ℕ) : Prop :=
  ∀ Γ : PolyMap F s m, Γ.DegLE r → ¬ f.image ⊆ Γ.image

/-- Pointwise unfolding of elusiveness: for every degree-`r` map `Γ` of `s` variables there is a
point `x` such that `f(x)` is never a value of `Γ`. -/
theorem isElusive_iff_exists_point {n m : ℕ} (f : PolyMap F n m) (s r : ℕ) :
    IsElusive f s r ↔
      ∀ Γ : PolyMap F s m, Γ.DegLE r → ∃ x : Fin n → F, ∀ y : Fin s → F,
        Γ.evalAt y ≠ f.evalAt x := by
  constructor
  · intro h Γ hΓ
    by_contra hcon
    refine h Γ hΓ ?_
    rintro v ⟨x, rfl⟩
    by_contra hx
    exact hcon ⟨x, fun y hy => hx ⟨y, hy⟩⟩
  · intro h Γ hΓ hsub
    obtain ⟨x, hx⟩ := h Γ hΓ
    obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
    exact hx y hy

/-- If the image of `g` is contained in the image of `f` and `g` is elusive, then so is `f`. -/
theorem IsElusive.of_image_subset {n n' m : ℕ} {f : PolyMap F n m} {g : PolyMap F n' m}
    {s r : ℕ} (hsub : g.image ⊆ f.image) (hg : IsElusive g s r) : IsElusive f s r :=
  fun Γ hΓ hf => hg Γ hΓ (hsub.trans hf)

/-- **The factorization principle.** If `f(x) = T(φ(x))` for every `x`, where `T` is a polynomial
map of degree at most `r` in `s` variables and `φ` is an arbitrary function, then `f` is not
`(s, r)`-elusive. -/
theorem not_elusive_of_factor {n s m r : ℕ} (f : PolyMap F n m) (T : PolyMap F s m)
    (hT : T.DegLE r) (φ : (Fin n → F) → (Fin s → F)) (hf : ∀ x, f.evalAt x = T.evalAt (φ x)) :
    ¬ IsElusive f s r := by
  intro he
  refine he T hT ?_
  rintro v ⟨x, rfl⟩
  exact ⟨φ x, (hf x).symm⟩

/-- **Monotonicity (`elusive_anti_mono`).** An `(s, r)`-elusive map is `(s', r')`-elusive for all
`s' ≤ s` and `r' ≤ r`: a degree-`r'` map in `s'` variables is a degree-`r` map in `s` variables
that ignores the extra variables. -/
theorem elusive_anti_mono {n m : ℕ} {f : PolyMap F n m} {s s' r r' : ℕ} (hs : s' ≤ s)
    (hr : r' ≤ r) (h : IsElusive f s r) : IsElusive f s' r' := by
  intro Γ hΓ hsub
  refine h (fun j => rename (Fin.castLE hs) (Γ j)) (fun j => ?_) ?_
  · exact (totalDegree_rename_le _ _).trans ((hΓ j).trans hr)
  · intro v hv
    obtain ⟨y', hy'⟩ := hsub hv
    refine ⟨fun i => if h : i.val < s' then y' ⟨i.val, h⟩ else 0, ?_⟩
    rw [← hy']
    funext j
    simp only [evalAt, eval_rename]
    have hy : ((fun i : Fin s => if h : i.val < s' then y' ⟨i.val, h⟩ else 0) ∘ Fin.castLE hs) =
        y' := by
      funext i
      simp [Fin.castLE]
    rw [hy]

/-- **Coordinate projection (`elusive_coord_projection`).** If the re-indexed map
`j ↦ f (σ j)` is `(s, r)`-elusive, then `f` itself is `(s, r)`-elusive. In particular every map
having an elusive sub-family of coordinates is elusive. -/
theorem elusive_coord_projection {n m m' : ℕ} {f : PolyMap F n m} {s r : ℕ}
    (σ : Fin m' → Fin m) (h : IsElusive (f.reindex σ) s r) : IsElusive f s r := by
  intro Γ hΓ hsub
  refine h (Γ.reindex σ) (hΓ.reindex σ) ?_
  rintro v ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
  exact ⟨y, by funext j; exact congrFun hy (σ j)⟩

/-- Linear post-composition by a left-invertible matrix preserves elusiveness. -/
theorem elusive_of_linComp {n m m' : ℕ} {f : PolyMap F n m} {s r : ℕ}
    (A : Matrix (Fin m') (Fin m) F) (B : Matrix (Fin m) (Fin m') F) (hBA : B * A = 1)
    (h : IsElusive f s r) : IsElusive (f.linComp A) s r := by
  intro Γ hΓ hsub
  refine h (Γ.linComp B) (hΓ.linComp B) ?_
  rintro v ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
  refine ⟨y, ?_⟩
  rw [evalAt_linComp, hy, evalAt_linComp, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]

/-- **Linear invariance (`elusive_linear_equiv_invariant`).** For an invertible matrix `A`
(with inverse `B`), `v ↦ A v` applied after `f` neither creates nor destroys elusiveness. -/
theorem elusive_linear_equiv_invariant {n m : ℕ} {f : PolyMap F n m} {s r : ℕ}
    (A B : Matrix (Fin m) (Fin m) F) (hAB : A * B = 1) (hBA : B * A = 1) :
    IsElusive (f.linComp A) s r ↔ IsElusive f s r := by
  constructor
  · intro h
    refine IsElusive.of_image_subset ?_ (elusive_of_linComp B A hAB h)
    rintro v ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [evalAt_linComp, evalAt_linComp, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  · exact elusive_of_linComp A B hBA

/-- **Input reparametrization (`elusive_of_comp_input`).** Precomposing with a polynomial map can
only shrink the image, so if `f ∘ g` is elusive then so is `f`. -/
theorem elusive_of_comp_input {n n' m : ℕ} {f : PolyMap F n m} {s r : ℕ} (g : PolyMap F n' n)
    (h : IsElusive (f.comp g) s r) : IsElusive f s r :=
  IsElusive.of_image_subset (image_comp_subset f g) h

/-- A map of degree at most `r` in `n` variables is never `(n, r)`-elusive (take `Γ = f`). -/
theorem not_elusive_self {n m r : ℕ} (f : PolyMap F n m) (hf : f.DegLE r) :
    ¬ IsElusive f n r :=
  fun h => h f hf subset_rfl

/-- If `m ≤ s` then no map into `F^m` is `(s, 1)`-elusive: a coordinate projection
`F^s → F^m` of degree one is onto. -/
theorem not_elusive_of_le {n m s : ℕ} (f : PolyMap F n m) (hm : m ≤ s) : ¬ IsElusive f s 1 := by
  intro h
  refine h (fun j => X (Fin.castLE hm j)) (fun j => by simp [totalDegree_X]) ?_
  intro v _
  refine ⟨fun i => if hi : i.val < m then v ⟨i.val, hi⟩ else 0, ?_⟩
  funext j
  simp [evalAt, Fin.castLE]

/-- An `(s, r)`-elusive map with `r ≥ 1` into `F^m` must have `s < m`. -/
theorem IsElusive.lt_of_one_le {n m s r : ℕ} {f : PolyMap F n m} (h : IsElusive f s r)
    (hr : 1 ≤ r) : s < m := by
  by_contra hle
  exact not_elusive_of_le f (Nat.le_of_not_lt hle) (elusive_anti_mono le_rfl hr h)

/-! ## Section 3: Layered polynomial circuits -/

/-- A layered polynomial circuit with `n` inputs and an output layer of width `m`: either the
input layer itself, or a circuit of width `w` followed by one more polynomial layer
`F^w → F^{w'}`. -/
inductive LayeredCircuit (F : Type) [Field F] (n : ℕ) : ℕ → Type
  | inputs : LayeredCircuit F n n
  | push {w w' : ℕ} (C : LayeredCircuit F n w) (L : PolyMap F w w') : LayeredCircuit F n w'

namespace LayeredCircuit

/-- Pointwise evaluation of a layered circuit. -/
def evalAt {n : ℕ} : {m : ℕ} → LayeredCircuit F n m → (Fin n → F) → (Fin m → F)
  | _, inputs, x => x
  | _, push C L, x => L.evalAt (C.evalAt x)

/-- Number of non-input layers. -/
def depth {n : ℕ} : {m : ℕ} → LayeredCircuit F n m → ℕ
  | _, inputs => 0
  | _, push C _ => C.depth + 1

/-- Size of a layered circuit: the total width of all non-input layers. -/
def size {n : ℕ} : {m : ℕ} → LayeredCircuit F n m → ℕ
  | _, inputs => 0
  | w', push C _ => C.size + w'

/-- Every layer of the circuit is a polynomial map of degree at most `δ`. -/
def LayerDegLE {n : ℕ} (δ : ℕ) : {m : ℕ} → LayeredCircuit F n m → Prop
  | _, inputs => True
  | _, push C L => C.LayerDegLE δ ∧ L.DegLE δ

/-- Width of the layer `k` levels below the output layer (the input width `n` once `k` reaches
the depth). -/
def cutWidth {n : ℕ} : ℕ → {m : ℕ} → LayeredCircuit F n m → ℕ
  | 0, m, _ => m
  | _ + 1, _, inputs => n
  | k + 1, _, push C _ => cutWidth k C

/-- **Cutting a layered circuit.** If every layer has degree `≤ δ` (with `δ ≥ 1`), then for every
`k` the outputs are a polynomial map of degree `≤ δ ^ k` applied to the values on the layer `k`
levels below the outputs. -/
theorem exists_cut {n : ℕ} {δ : ℕ} (hδ : 1 ≤ δ) :
    ∀ (k : ℕ) {m : ℕ} (C : LayeredCircuit F n m), C.LayerDegLE δ →
      ∃ T : PolyMap F (C.cutWidth k) m, T.DegLE (δ ^ k) ∧
        ∃ φ : (Fin n → F) → (Fin (C.cutWidth k) → F), ∀ x, C.evalAt x = T.evalAt (φ x)
  | 0, m, C, _ => ⟨ident m, by rw [pow_zero]; exact degLE_ident m, C.evalAt,
      fun x => (evalAt_ident m (C.evalAt x)).symm⟩
  | k + 1, _, inputs, _ =>
      ⟨ident n, (degLE_ident n).mono (Nat.one_le_pow _ _ hδ), id,
        fun x => (evalAt_ident n x).symm⟩
  | k + 1, _, push C L, hC => by
      obtain ⟨T, hT, φ, hφ⟩ := exists_cut hδ k C hC.1
      refine ⟨L.comp T, ?_, φ, fun x => ?_⟩
      · have h := hC.2.comp hT
        rwa [← pow_succ'] at h
      · show L.evalAt (C.evalAt x) = _
        rw [hφ x]
        exact (evalAt_comp L T (φ x)).symm

/-- The widths of the top `depth` layers add up to the size. -/
theorem sum_cutWidth_depth {n : ℕ} :
    ∀ {m : ℕ} (C : LayeredCircuit F n m),
      ∑ k ∈ Finset.range C.depth, C.cutWidth k = C.size
  | _, inputs => by simp [depth, size]
  | _, push C _ => by
      rw [show (push C _).depth = C.depth + 1 from rfl, Finset.sum_range_succ']
      simp only [cutWidth, size]
      rw [sum_cutWidth_depth C]

end LayeredCircuit

/-- **Layer widths of circuits computing elusive maps (`layered_cut_width_gt`).** If a layered
circuit with all layers of degree `≤ δ` (`δ ≥ 1`) computes `f`, and `f` is `(s, δ ^ k)`-elusive,
then the layer `k` levels below the outputs has more than `s` gates. -/
theorem layered_cut_width_gt {n m s δ k : ℕ} {f : PolyMap F n m} (C : LayeredCircuit F n m)
    (hC : C.LayerDegLE δ) (hδ : 1 ≤ δ) (hf : ∀ x, C.evalAt x = f.evalAt x)
    (he : IsElusive f s (δ ^ k)) : s < C.cutWidth k := by
  by_contra hle
  obtain ⟨T, hT, φ, hφ⟩ := LayeredCircuit.exists_cut hδ k C hC
  exact not_elusive_of_factor f T hT φ (fun x => (hf x).symm.trans (hφ x))
    (elusive_anti_mono (Nat.le_of_not_lt hle) le_rfl he)

/-- **Size lower bound for layered circuits (`layered_size_lb`).** If a layered circuit of depth
`≥ K` with layers of degree `≤ δ` computes an `(s, δ ^ (K - 1))`-elusive map, then each of its top
`K` layers has more than `s` gates, so its size is at least `K * (s + 1)`. -/
theorem layered_size_lb {n m s δ K : ℕ} {f : PolyMap F n m} (C : LayeredCircuit F n m)
    (hC : C.LayerDegLE δ) (hδ : 1 ≤ δ) (hf : ∀ x, C.evalAt x = f.evalAt x)
    (hK : K ≤ C.depth) (he : IsElusive f s (δ ^ (K - 1))) : K * (s + 1) ≤ C.size := by
  have hlt : ∀ k ∈ Finset.range K, s + 1 ≤ C.cutWidth k := by
    intro k hk
    have hk' : k ≤ K - 1 := by
      have := Finset.mem_range.mp hk
      omega
    exact layered_cut_width_gt C hC hδ hf
      (elusive_anti_mono le_rfl (Nat.pow_le_pow_right hδ hk') he)
  calc K * (s + 1) = ∑ _k ∈ Finset.range K, (s + 1) := by simp
    _ ≤ ∑ k ∈ Finset.range K, C.cutWidth k := Finset.sum_le_sum hlt
    _ ≤ ∑ k ∈ Finset.range C.depth, C.cutWidth k :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hK)
    _ = C.size := LayeredCircuit.sum_cutWidth_depth C

/-! ## Section 4: Circuits with an affine top layer (`ΣΠ`, `ΣΠΣ`, `ΣΠΣΠ`, …) -/

/-- A multi-output circuit whose output gates are affine combinations of `k` sub-polynomials
`sub i` (the top fan-in). Choosing `sub i` to be monomials, products of affine forms, or sums of
products gives `ΣΠ`, `ΣΠΣ`, and `ΣΠΣΠ` circuits respectively. -/
structure TopSumCircuit (F : Type) [Field F] (n m k : ℕ) where
  -- The `k` sub-polynomials feeding the top sum gates.
  sub : Fin k → MvPolynomial (Fin n) F
  -- Coefficient of `sub i` in output `j`.
  coef : Fin m → Fin k → F
  -- Constant term of output `j`.
  bias : Fin m → F

namespace TopSumCircuit

/-- Pointwise evaluation of a top-sum circuit. -/
def evalAt {n m k : ℕ} (Φ : TopSumCircuit F n m k) (x : Fin n → F) : Fin m → F :=
  fun j => Φ.bias j + ∑ i, Φ.coef j i * eval x (Φ.sub i)

/-- The affine top layer of a top-sum circuit, as a degree-1 polynomial map in `k` variables. -/
noncomputable def top {n m k : ℕ} (Φ : TopSumCircuit F n m k) : PolyMap F k m :=
  fun j => C (Φ.bias j) + ∑ i, C (Φ.coef j i) * X i

/-- The top layer has degree at most one. -/
theorem top_degLE {n m k : ℕ} (Φ : TopSumCircuit F n m k) : Φ.top.DegLE 1 := by
  intro j
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

/-- A top-sum circuit evaluates as its top layer applied to the values of its sub-polynomials. -/
theorem evalAt_eq_top {n m k : ℕ} (Φ : TopSumCircuit F n m k) (x : Fin n → F) :
    Φ.evalAt x = Φ.top.evalAt (fun i => eval x (Φ.sub i)) := by
  funext j
  simp [evalAt, top, PolyMap.evalAt, map_sum]

end TopSumCircuit

/-- **Top fan-in lower bound (`topSum_fanin_gt`).** If a top-sum circuit (e.g. a `ΣΠ`, `ΣΠΣ`, or
`ΣΠΣΠ` circuit) with top fan-in `k` computes an `(s, 1)`-elusive map, then `s < k`. -/
theorem topSum_fanin_gt {n m k s : ℕ} {f : PolyMap F n m} (Φ : TopSumCircuit F n m k)
    (hf : ∀ x, Φ.evalAt x = f.evalAt x) (he : IsElusive f s 1) : s < k := by
  by_contra hle
  exact not_elusive_of_factor f Φ.top Φ.top_degLE _
    (fun x => (hf x).symm.trans (Φ.evalAt_eq_top x))
    (elusive_anti_mono (Nat.le_of_not_lt hle) le_rfl he)

/-! ## Section 5: Straight-line circuits — cutting and degree -/

namespace StraightLine

/-- Syntactic degree of output `j` of a multi-output straight-line circuit. -/
def outDeg {R : Type} {n m : ℕ} (C : MultiOutLinArithDAG R n m) (j : Fin m) : ℕ :=
  (degLinWires C.gates).getD (C.outputs j) 0

/-- Relocate a gate of a top circuit (with `s` inputs) so that it can be appended after a bottom
circuit with `off` gates whose outputs are the wires `outs`: input `k` becomes a copy
(`1 • ·`) of wire `outs k`, and every wire reference is shifted by `off`. -/
def shiftGate {R : Type} [One R] {n s : ℕ} (off : ℕ) (outs : Fin s → ℕ) :
    LinArithGate R s → LinArithGate R n
  | .const c => .const c
  | .var k => .smul 1 (outs k)
  | .add u v => .add (u + off) (v + off)
  | .sub u v => .sub (u + off) (v + off)
  | .smul c u => .smul c (u + off)
  | .mul u v => .mul (u + off) (v + off)

/-- **Cut-gluing.** Append a top circuit `T` with `s` inputs after a bottom circuit `B` with `s`
outputs; the `s` outputs of `B` form the cut. -/
def compose {R : Type} [One R] {n s m : ℕ} (T : MultiOutLinArithDAG R s m)
    (B : MultiOutLinArithDAG R n s) : MultiOutLinArithDAG R n m where
  gates := B.gates ++ T.gates.map (shiftGate B.gates.length B.outputs)
  outputs := fun j => T.outputs j + B.gates.length

private theorem getD_append_right' {α : Type} (xs ys : List α) (d : α) (u : ℕ) :
    (xs ++ ys).getD (u + xs.length) d = ys.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp

private theorem getD_append_left' {α : Type} (xs ys : List α) (d : α) {u : ℕ}
    (hu : u < xs.length) : (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem evalStep_shiftGate {R S : Type} [Ring R] [Ring S] {n s : ℕ} (φ : R →+* S)
    (x : Fin n → S) (base : List S) (outs : Fin s → ℕ) (houts : ∀ k, outs k < base.length)
    (ws : List S) (g : LinArithGate R s) :
    (shiftGate base.length outs g).evalStep φ x (base ++ ws) =
      g.evalStep φ (fun k => base.getD (outs k) 0) ws := by
  cases g with
  | const c => rfl
  | var k =>
      simp only [shiftGate, LinArithGate.evalStep, map_one, one_mul]
      exact getD_append_left' _ _ _ (houts k)
  | add u v => simp only [shiftGate, LinArithGate.evalStep, getD_append_right']
  | sub u v => simp only [shiftGate, LinArithGate.evalStep, getD_append_right']
  | smul c u => simp only [shiftGate, LinArithGate.evalStep, getD_append_right']
  | mul u v => simp only [shiftGate, LinArithGate.evalStep, getD_append_right']

private theorem foldl_shift {R S : Type} [Ring R] [Ring S] {n s : ℕ} (φ : R →+* S)
    (x : Fin n → S) (base : List S) (outs : Fin s → ℕ) (houts : ∀ k, outs k < base.length) :
    ∀ (gs : List (LinArithGate R s)) (ws : List S),
      (gs.map (shiftGate base.length outs)).foldl
          (fun vals g => vals ++ [g.evalStep φ x vals]) (base ++ ws) =
        base ++ gs.foldl
          (fun vals g => vals ++ [g.evalStep φ (fun k => base.getD (outs k) 0) vals]) ws
  | [], ws => rfl
  | g :: gs, ws => by
      simp only [List.map_cons, List.foldl_cons]
      rw [evalStep_shiftGate φ x base outs houts ws g, List.append_assoc]
      exact foldl_shift φ x base outs houts gs _

/-- **Evaluation of a glued circuit.** If the bottom circuit is well formed, the glued circuit
evaluates (in any ring, via any ring homomorphism) as the top circuit applied to the outputs of the
bottom circuit. -/
theorem evalRingVec_compose {R S : Type} [Ring R] [Ring S] {n s m : ℕ}
    (T : MultiOutLinArithDAG R s m) (B : MultiOutLinArithDAG R n s) (hB : B.WellFormed = true)
    (φ : R →+* S) (x : Fin n → S) :
    (compose T B).evalRingVec φ x = T.evalRingVec φ (B.evalRingVec φ x) := by
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hB
  have hlen : (evalLinWires φ x B.gates).length = B.gates.length := evalLinWires_length _ _ _
  have houts : ∀ k, B.outputs k < (evalLinWires φ x B.gates).length := by
    intro k; rw [hlen]; exact hB.2 k
  funext j
  simp only [MultiOutLinArithDAG.evalRingVec, compose, evalLinWires, List.foldl_append]
  have h := foldl_shift φ x (evalLinWires φ x B.gates) B.outputs houts T.gates []
  rw [List.append_nil, hlen] at h
  unfold evalLinWires at h
  rw [h, ← hlen]
  exact getD_append_right' _ _ _ _

/-- Pointwise version of `evalRingVec_compose`. -/
theorem evalVec_compose {R : Type} [Ring R] {n s m : ℕ}
    (T : MultiOutLinArithDAG R s m) (B : MultiOutLinArithDAG R n s) (hB : B.WellFormed = true)
    (x : Fin n → R) : (compose T B).evalVec x = T.evalVec (B.evalVec x) :=
  evalRingVec_compose T B hB (RingHom.id R) x

private theorem getD_snoc_cases {α : Type} (xs : List α) (v d : α) (i : ℕ) :
    (xs ++ [v]).getD i d = if i < xs.length then xs.getD i d
      else if i = xs.length then v else d := by
  split_ifs with h1 h2
  · exact getD_append_left' _ _ _ h1
  · subst h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

/-- Lengths of `evalLinWires` and `degLinWires` agree after a snoc. -/
private theorem degLinWires_snoc {R : Type} {n : ℕ} (gs : List (LinArithGate R n))
    (g : LinArithGate R n) :
    degLinWires (gs ++ [g]) = degLinWires gs ++ [g.degStep (degLinWires gs)] := by
  simp [degLinWires, List.foldl_append]

private theorem evalLinWires_snoc {R S : Type} [Ring S] {n : ℕ} (φ : R → S) (x : Fin n → S)
    (gs : List (LinArithGate R n)) (g : LinArithGate R n) :
    evalLinWires φ x (gs ++ [g]) = evalLinWires φ x gs ++ [g.evalStep φ x (evalLinWires φ x gs)] := by
  simp [evalLinWires, List.foldl_append]

/-- **Syntactic degree bound.** Every wire of a straight-line circuit computes a polynomial whose
total degree is at most the formal syntactic degree of the wire. -/
theorem totalDegree_wire_le {R : Type} [Field R] {n : ℕ} (gs : List (LinArithGate R n)) :
    ∀ i, ((evalLinWires (C : R → MvPolynomial (Fin n) R) X gs).getD i 0).totalDegree ≤
      (degLinWires gs).getD i 0 := by
  induction gs using List.reverseRecOn with
  | nil => intro i; simp [evalLinWires]
  | append_singleton gs g ih =>
      intro i
      rw [evalLinWires_snoc, degLinWires_snoc, getD_snoc_cases, getD_snoc_cases]
      simp only [evalLinWires_length, degLinWires_length]
      split_ifs with h1 h2
      · exact ih i
      · cases g with
        | const c => simp [LinArithGate.evalStep, LinArithGate.degStep]
        | var k => simp [LinArithGate.evalStep, LinArithGate.degStep, totalDegree_X]
        | add u v =>
            simp only [LinArithGate.evalStep, LinArithGate.degStep]
            exact (totalDegree_add _ _).trans (max_le_max (ih u) (ih v))
        | sub u v =>
            simp only [LinArithGate.evalStep, LinArithGate.degStep]
            exact (totalDegree_sub _ _).trans (max_le_max (ih u) (ih v))
        | smul c u =>
            simp only [LinArithGate.evalStep, LinArithGate.degStep]
            refine (totalDegree_mul _ _).trans ?_
            simpa using ih u
        | mul u v =>
            simp only [LinArithGate.evalStep, LinArithGate.degStep]
            exact (totalDegree_mul _ _).trans (Nat.add_le_add (ih u) (ih v))
      · simp

/-- The polynomial map computed by a circuit has degree bounded by its output syntactic
degrees. -/
theorem toMvPolyVec_degLE {R : Type} [Field R] {n m : ℕ} (C : MultiOutLinArithDAG R n m) {r : ℕ}
    (hr : ∀ j, outDeg C j ≤ r) : PolyMap.DegLE (C.toMvPolyVec : PolyMap R n m) r :=
  fun j => (totalDegree_wire_le C.gates (C.outputs j)).trans (hr j)

end StraightLine

/-- **Raz's parametrization lemma for straight-line circuits
(`arithCircuit_eval_in_poly_image`).** Let a circuit be cut at `s` wires: it is the gluing
`compose T B` of a well-formed bottom part `B` (computing the `s` cut values) and a top part `T`
with `s` inputs whose outputs have syntactic degree at most `r`. Then the output vector of the
circuit at every point is the value of the degree-`≤ r` polynomial map `T.toMvPolyVec` in `s`
variables at the cut values; so the image of the computed map lies in the image of a degree-`r`
map of `s` variables, and the computed map is not `(s, r)`-elusive. -/
theorem arithCircuit_eval_in_poly_image {n s m r : ℕ} (T : MultiOutLinArithDAG F s m)
    (B : MultiOutLinArithDAG F n s) (hB : B.WellFormed = true)
    (hT : ∀ j, StraightLine.outDeg T j ≤ r) :
    PolyMap.DegLE (T.toMvPolyVec : PolyMap F s m) r ∧
    (∀ x, PolyMap.evalAt ((StraightLine.compose T B).toMvPolyVec : PolyMap F n m) x =
        PolyMap.evalAt (T.toMvPolyVec : PolyMap F s m) (B.evalVec x)) ∧
    PolyMap.image ((StraightLine.compose T B).toMvPolyVec : PolyMap F n m) ⊆
        PolyMap.image (T.toMvPolyVec : PolyMap F s m) ∧
    ¬ IsElusive ((StraightLine.compose T B).toMvPolyVec : PolyMap F n m) s r := by
  have hdeg := StraightLine.toMvPolyVec_degLE T hT
  have heval : ∀ x, PolyMap.evalAt ((StraightLine.compose T B).toMvPolyVec :
      PolyMap F n m) x = PolyMap.evalAt (T.toMvPolyVec : PolyMap F s m) (B.evalVec x) := by
    intro x
    funext j
    simp only [PolyMap.evalAt, MultiOutLinArithDAG.eval_toMvPolyVec]
    rw [StraightLine.evalVec_compose T B hB x]
  refine ⟨hdeg, heval, ?_, not_elusive_of_factor _ _ hdeg _ heval⟩
  rintro v ⟨x, rfl⟩
  exact ⟨B.evalVec x, (heval x).symm⟩

/-- **Cutting at every wire (`circuit_image_parametrized_by_deg_one`).** A well-formed circuit
with `S` gates computing `f` exhibits `f(x)` as a coordinate projection (a degree-1 map in `S`
variables) of its wire-value vector. Hence `f` is not `(S, 1)`-elusive, and an `(s, 1)`-elusive map
needs more than `s` gates. -/
theorem circuit_image_parametrized_by_deg_one {n m s : ℕ} {f : PolyMap F n m}
    (G : MultiOutLinArithDAG F n m) (hG : G.WellFormed = true)
    (hf : ∀ j, G.toMvPolyVec j = f j) :
    ¬ IsElusive f G.size 1 ∧ (IsElusive f s 1 → s < G.size) := by
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hG
  let T : PolyMap F G.size m := fun j => X ⟨G.outputs j, hG.2 j⟩
  have hT : T.DegLE 1 := fun j => by simp [T, totalDegree_X]
  have hfac : ∀ x, f.evalAt x =
      T.evalAt (fun w => (evalLinWires (RingHom.id F) x G.gates).getD w.val 0) := by
    intro x
    funext j
    simp only [PolyMap.evalAt, T, eval_X, ← hf j, MultiOutLinArithDAG.eval_toMvPolyVec]
    rfl
  have hne := not_elusive_of_factor f T hT _ hfac
  refine ⟨hne, fun he => ?_⟩
  by_contra hle
  exact hne (elusive_anti_mono (Nat.le_of_not_lt hle) le_rfl he)

/-! ## Section 6: Cutting at the multiplication gates -/

/-- **Variable compression.** Suppose `f(x) = Γ(φ(x))` for every `x`, where `Γ` is a polynomial map
of degree `≤ r` whose variables range over an arbitrary type `σ` but all actually lie in a finite
set `V` with `|V| ≤ s`. Then `f` is not `(s, r)`-elusive. -/
theorem not_elusive_of_vars {σ : Type} {n m s r : ℕ} (f : PolyMap F n m)
    (Γ : Fin m → MvPolynomial σ F) (hΓ : ∀ j, (Γ j).totalDegree ≤ r) (V : Finset σ)
    (hV : ∀ j, (Γ j).vars ⊆ V) (hs : V.card ≤ s) (φ : (Fin n → F) → σ → F)
    (hf : ∀ x j, f.evalAt x j = eval (φ x) (Γ j)) : ¬ IsElusive f s r := by
  classical
  let e := V.equivFin
  let G : σ → MvPolynomial (Fin s) F := fun i =>
    if h : i ∈ V then X (Fin.castLE hs (e ⟨i, h⟩)) else 0
  have hG : ∀ i, (G i).totalDegree ≤ 1 := by
    intro i
    simp only [G]
    split_ifs <;> simp [totalDegree_X]
  refine not_elusive_of_factor f (fun j => bind₁ G (Γ j)) (fun j => ?_)
    (fun x k => if h : (k : ℕ) < V.card then φ x (e.symm ⟨k, h⟩) else 0) (fun x => ?_)
  · have h := totalDegree_bind₁_le G (Γ j) hG
    rw [mul_one] at h
    exact h.trans (hΓ j)
  · funext j
    rw [hf x j]
    show eval (φ x) (Γ j) = eval₂Hom (RingHom.id F) _ (bind₁ G (Γ j))
    rw [eval₂Hom_bind₁]
    refine hom_congr_vars (by ext; simp) (fun i hi _ => ?_) rfl
    have hiV := hV j hi
    simp [G, hiV, e]

namespace StraightLine

/-- One step of the affine wire representation: an input gate becomes its `x`-variable, the
multiplication gate at wire index `idx` becomes the fresh variable `w_idx`, and linear gates
combine the representations of earlier wires. -/
noncomputable def affStep {n : ℕ} (idx : ℕ) (reps : List (MvPolynomial (Fin n ⊕ ℕ) F)) :
    LinArithGate F n → MvPolynomial (Fin n ⊕ ℕ) F
  | .const c => C c
  | .var i => X (Sum.inl i)
  | .add u v => reps.getD u 0 + reps.getD v 0
  | .sub u v => reps.getD u 0 - reps.getD v 0
  | .smul c u => C c * reps.getD u 0
  | .mul _ _ => X (Sum.inr idx)

/-- Affine representations of all wires of a gate list, in the variables `x_i` (inputs) and `w_u`
(outputs of multiplication gates). -/
noncomputable def affWires {n : ℕ} (gs : List (LinArithGate F n)) :
    List (MvPolynomial (Fin n ⊕ ℕ) F) :=
  gs.foldl (fun reps g => reps ++ [affStep reps.length reps g]) []

private theorem affWires_snoc {n : ℕ} (gs : List (LinArithGate F n)) (g : LinArithGate F n) :
    affWires (gs ++ [g]) = affWires gs ++ [affStep (affWires gs).length (affWires gs) g] := by
  simp [affWires, List.foldl_append]

/-- `affWires` produces one representation per gate. -/
theorem affWires_length {n : ℕ} (gs : List (LinArithGate F n)) :
    (affWires gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [affWires_snoc, ih]

/-- The wire indices (offset by `idx`) of the multiplication gates in a gate list. -/
def mulSetFrom {n : ℕ} : ℕ → List (LinArithGate F n) → Finset ℕ
  | _, [] => ∅
  | idx, g :: gs => (if g.mulWeight = 1 then {idx} else ∅) ∪ mulSetFrom (idx + 1) gs

omit [Field F] in
/-- There are at most `countMulGates gs` multiplication-gate indices. -/
theorem card_mulSetFrom_le {n : ℕ} :
    ∀ (idx : ℕ) (gs : List (LinArithGate F n)), (mulSetFrom idx gs).card ≤ countMulGates gs
  | _, [] => by simp [mulSetFrom, countMulGates]
  | idx, g :: gs => by
      simp only [mulSetFrom, countMulGates]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_mulSetFrom_le _ _))
      cases g <;> simp [LinArithGate.mulWeight]

omit [Field F] in
private theorem mulSetFrom_snoc {n : ℕ} :
    ∀ (idx : ℕ) (gs : List (LinArithGate F n)) (g : LinArithGate F n),
      mulSetFrom idx (gs ++ [g]) =
        mulSetFrom idx gs ∪ (if g.mulWeight = 1 then {idx + gs.length} else ∅)
  | idx, [], g => by simp [mulSetFrom]
  | idx, g' :: gs, g => by
      simp only [List.cons_append, mulSetFrom, mulSetFrom_snoc (idx + 1) gs g, List.length_cons,
        Finset.union_assoc]
      rw [show idx + 1 + gs.length = idx + (gs.length + 1) by omega]

/-- Every affine wire representation has degree at most one. -/
theorem totalDegree_affWires_le {n : ℕ} (gs : List (LinArithGate F n)) :
    ∀ u, ((affWires gs).getD u 0).totalDegree ≤ 1 := by
  induction gs using List.reverseRecOn with
  | nil => intro u; simp [affWires]
  | append_singleton gs g ih =>
      intro u
      rw [affWires_snoc, getD_snoc_cases]
      split_ifs with h1 h2
      · exact ih u
      · cases g with
        | const c => simp [affStep]
        | var i => simp [affStep, totalDegree_X]
        | add a b =>
            simp only [affStep]
            exact (totalDegree_add _ _).trans (max_le (ih a) (ih b))
        | sub a b =>
            simp only [affStep]
            exact (totalDegree_sub _ _).trans (max_le (ih a) (ih b))
        | smul c a =>
            simp only [affStep]
            exact (totalDegree_mul _ _).trans (by simpa using ih a)
        | mul a b => simp [affStep, totalDegree_X]
      · simp

/-- The affine wire representations only use the `n` input variables and one variable per
multiplication gate. -/
theorem vars_affWires_subset {n : ℕ} (gs : List (LinArithGate F n)) :
    ∀ u, ((affWires gs).getD u 0).vars ⊆
      Finset.univ.image Sum.inl ∪ (mulSetFrom 0 gs).image Sum.inr := by
  classical
  induction gs using List.reverseRecOn with
  | nil => intro u; simp [affWires]
  | append_singleton gs g ih =>
      have hmono : (Finset.univ.image Sum.inl ∪ (mulSetFrom 0 gs).image Sum.inr :
          Finset (Fin n ⊕ ℕ)) ⊆
          Finset.univ.image Sum.inl ∪ (mulSetFrom 0 (gs ++ [g])).image Sum.inr := by
        rw [mulSetFrom_snoc]
        exact Finset.union_subset_union subset_rfl
          (Finset.image_subset_image Finset.subset_union_left)
      intro u
      rw [affWires_snoc, getD_snoc_cases]
      split_ifs with h1 h2
      · exact (ih u).trans hmono
      · cases g with
        | const c => simp [affStep]
        | var i => simp [affStep, vars_X]
        | add a b =>
            simp only [affStep]
            exact (vars_add_subset _ _).trans
              (Finset.union_subset ((ih a).trans hmono) ((ih b).trans hmono))
        | sub a b =>
            simp only [affStep]
            exact (vars_sub_subset _).trans
              (Finset.union_subset ((ih a).trans hmono) ((ih b).trans hmono))
        | smul c a =>
            simp only [affStep]
            exact (vars_mul _ _).trans (Finset.union_subset (by simp) ((ih a).trans hmono))
        | mul a b =>
            simp only [affStep, vars_X, affWires_length]
            intro z hz
            rw [Finset.mem_singleton] at hz
            subst hz
            rw [mulSetFrom_snoc]
            simp [LinArithGate.mulWeight]
      · simp

/-- Evaluating the affine representations at the inputs and at the actual values of the
multiplication gates recovers every wire value. -/
theorem eval_affWires {n : ℕ} (x : Fin n → F) (y : Fin n ⊕ ℕ → F)
    (hx : ∀ i, y (Sum.inl i) = x i) (gs : List (LinArithGate F n)) :
    (∀ u < gs.length, y (Sum.inr u) = (evalLinWires (RingHom.id F) x gs).getD u 0) →
      ∀ u, eval y ((affWires gs).getD u 0) = (evalLinWires (RingHom.id F) x gs).getD u 0 := by
  induction gs using List.reverseRecOn with
  | nil => intro _ u; simp [affWires, evalLinWires]
  | append_singleton gs g ih =>
      intro hw
      have hw' : ∀ u < gs.length,
          y (Sum.inr u) = (evalLinWires (RingHom.id F) x gs).getD u 0 := by
        intro u hu
        rw [hw u (by rw [List.length_append, List.length_singleton]; omega), evalLinWires_snoc,
          getD_append_left' _ _ _ (by rw [evalLinWires_length]; exact hu)]
      have ih' := ih hw'
      intro u
      rw [affWires_snoc, evalLinWires_snoc, getD_snoc_cases, getD_snoc_cases]
      simp only [affWires_length, evalLinWires_length]
      split_ifs with h1 h2
      · exact ih' u
      · cases g with
        | const c => simp [affStep, LinArithGate.evalStep]
        | var i => simp [affStep, LinArithGate.evalStep, hx]
        | add a b => simp only [affStep, LinArithGate.evalStep, map_add, ih' a, ih' b]
        | sub a b => simp only [affStep, LinArithGate.evalStep, map_sub, ih' a, ih' b]
        | smul c a =>
            simp only [affStep, LinArithGate.evalStep, map_mul, eval_C, ih' a, RingHom.id_apply]
        | mul a b =>
            simp only [affStep, eval_X]
            rw [hw gs.length (by simp), evalLinWires_snoc, getD_snoc_cases]
            simp
      · simp

end StraightLine

/-- **Cutting at the multiplication gates (`circuit_mult_cut`).** Every wire of a straight-line
circuit is an affine function of the `n` inputs and of the outputs of its `M` multiplication
gates. Hence a circuit with `M = multCost` non-scalar multiplications computing `f` exhibits `f`
inside the image of a degree-1 map in `n + M` variables: `f` is not `(n + M, 1)`-elusive, and an
`(s, 1)`-elusive map needs `s < n + M`. -/
theorem circuit_mult_cut {n m s : ℕ} {f : PolyMap F n m} (G : MultiOutLinArithDAG F n m)
    (hf : ∀ j, G.toMvPolyVec j = f j) :
    ¬ IsElusive f (n + G.multCost) 1 ∧ (IsElusive f s 1 → s < n + G.multCost) := by
  classical
  have hne : ¬ IsElusive f (n + G.multCost) 1 := by
    refine not_elusive_of_vars f (fun j => (StraightLine.affWires G.gates).getD (G.outputs j) 0)
      (fun j => StraightLine.totalDegree_affWires_le _ _)
      (Finset.univ.image Sum.inl ∪ (StraightLine.mulSetFrom 0 G.gates).image Sum.inr)
      (fun j => StraightLine.vars_affWires_subset _ _) ?_
      (fun x => Sum.elim x fun u => (evalLinWires (RingHom.id F) x G.gates).getD u 0) ?_
    · calc _ ≤ (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ ℕ)).card +
            ((StraightLine.mulSetFrom 0 G.gates).image Sum.inr).card := Finset.card_union_le _ _
        _ ≤ n + (StraightLine.mulSetFrom 0 G.gates).card :=
            Nat.add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_image_le
        _ ≤ n + G.multCost := Nat.add_le_add_left (StraightLine.card_mulSetFrom_le 0 _) n
    · intro x j
      rw [StraightLine.eval_affWires x _ (fun _ => rfl) G.gates (fun _ _ => rfl)]
      simp only [PolyMap.evalAt, ← hf j, MultiOutLinArithDAG.eval_toMvPolyVec]
      rfl
  refine ⟨hne, fun he => ?_⟩
  by_contra hle
  exact hne (elusive_anti_mono (Nat.le_of_not_lt hle) le_rfl he)

end PNP.ElusivePolynomialMapsCore
