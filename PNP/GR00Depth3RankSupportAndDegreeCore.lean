/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Grigoriev–Razborov (2000) Depth-3 Rank–Support–Degree Decomposition Core

This module formalizes the unrestricted (non-homogeneous) depth-3 `ΣΠΣ` arithmetic circuit
model over prime finite fields `ZMod p` and proves the foundational Grigoriev–Razborov
rank–support–degree decomposition of Dima Grigoriev and Alexander A. Razborov,
*"Exponential Lower Bounds for Depth 3 Arithmetic Circuits in Algebras of Functions over
Finite Fields"*, *Applicable Algebra in Engineering, Communication and Computing*
10(6):465–487 (2000, `doi:10.1007/s002009900021`; preliminary version in *39th IEEE FOCS*,
1998, pp. 269–278, `doi:10.1109/sfcs.1998.743456`).

## Main Results

1. **Concrete Non-Homogeneous `ΣΠΣ` Model (`AffineForm`, `ProductGate`, `Depth3Circuit`):**
   Models depth-3 arithmetic circuits `C(x) = ∑_i c_i · ∏_j (a_{i,j} · x + b_{i,j})`
   evaluating as functions `(Fin n → ZMod p) → ZMod p` in the algebra of functions modulo
   `x_k^p - x_k`, together with coordinate restriction (`restrictLast`) and linear-algebraic
   factor rank (`ProductGate.rank`).
2. **High-Rank Support Decay (`gr00_high_rank_product_support_le`):**
   If a product gate `G` over `ZMod p` (`Fact (Nat.Prime p)`) has linear-algebraic rank
   `G.rank ≥ r`, then its nonzero support on `Fin n → ZMod p` has cardinality at most
   `(p - 1)^r * p^(n - r)` (and at most `2^(n - r)` over `ZMod 2`). For a nonzero gate
   whose factors are linearly independent, this bound is achieved with exact equality
   (`gr00_indep_product_support_card_eq`).
3. **Low-Rank Fermat Degree Reduction (`gr00_low_rank_product_deg_le`):**
   Every product gate `G` of rank `k = G.rank` over `ZMod p` agrees pointwise on all of
   `Fin n → ZMod p` with a multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)` of
   total degree at most `(p - 1) * k`, constructed via finite-field Lagrange indicators
   `∏_j (1 - (Y_j - a_j)^(p - 1))` and degree-`≤ 1` basis substitution.
4. **Master Decomposition (`gr00_depth3_low_degree_plus_sparse_error`):**
   For every non-homogeneous `C : Depth3Circuit p n` and every rank threshold `r : ℕ`, there
   exists a polynomial `P` of total degree at most `(p - 1) * (r - 1)` (hence `≤ (p - 1) * r`)
   agreeing with `C` everywhere on `Fin n → ZMod p` outside an error set of cardinality at
   most `C.topFanIn * ((p - 1)^r * p^(n - r))`.
-/

namespace PNP.GR00Depth3RankSupportAndDegreeCore

open scoped BigOperators

/-! ## Section 1: Affine Forms, Product Gates, and Non-Homogeneous Depth-3 Circuits -/

/-- An affine linear form `x ↦ (∑ i, coeff i * x i) + const` over `ZMod p` in `n` variables,
specified by its linear coefficient vector `coeff` and affine shift `const`. -/
structure AffineForm (p n : ℕ) where
  coeff : Fin n → ZMod p
  const : ZMod p

/-- Evaluates an affine linear form `L` at a point `x : Fin n → ZMod p`. -/
def AffineForm.eval {p n : ℕ} (L : AffineForm p n) (x : Fin n → ZMod p) : ZMod p :=
  (∑ i : Fin n, L.coeff i * x i) + L.const

/-- Converts an affine linear form `L` into a multivariate polynomial over `ZMod p`. -/
noncomputable def AffineForm.toMvPoly {p n : ℕ} (L : AffineForm p n) :
    MvPolynomial (Fin n) (ZMod p) :=
  (∑ i : Fin n, MvPolynomial.C (L.coeff i) * MvPolynomial.X i) + MvPolynomial.C L.const

/-- Evaluating `L.toMvPoly` at `x` agrees identically with `L.eval x`. -/
theorem AffineForm.eval_toMvPoly {p n : ℕ} (L : AffineForm p n) (x : Fin n → ZMod p) :
    MvPolynomial.eval x L.toMvPoly = L.eval x := by
  simp [AffineForm.toMvPoly, AffineForm.eval, map_add, map_sum, map_mul]

/-- Every single variable `MvPolynomial.X i` has total degree at most `1`. -/
theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  have h := MvPolynomial.totalDegree_monomial_le (R := R) (Finsupp.single i 1) (1 : R)
  simpa [MvPolynomial.X, Finsupp.sum_single_index] using h

/-- Negation does not increase polynomial total degree. -/
theorem totalDegree_neg_le {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = MvPolynomial.C (-1 : R) * p := by simp
  rw [h]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

/-- Every affine linear form has polynomial total degree at most `1`. -/
theorem AffineForm.totalDegree_toMvPoly_le {p n : ℕ} (L : AffineForm p n) :
    L.toMvPoly.totalDegree ≤ 1 := by
  unfold AffineForm.toMvPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  refine max_le ?_ (by simp)
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro i _
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_X_le_one i

/-- Fixes the last variable `Fin.last n` of an `(n + 1)`-variable affine form to constant `c`. -/
def AffineForm.restrictLast {p n : ℕ} (L : AffineForm p (n + 1)) (c : ZMod p) :
    AffineForm p n where
  coeff := fun i => L.coeff i.castSucc
  const := L.coeff (Fin.last n) * c + L.const

/-- Evaluating `L.restrictLast c` at `x` equals evaluating `L` at `Fin.snoc x c`. -/
theorem AffineForm.eval_restrictLast {p n : ℕ} (L : AffineForm p (n + 1)) (c : ZMod p)
    (x : Fin n → ZMod p) :
    (L.restrictLast c).eval x = L.eval (Fin.snoc x c) := by
  unfold AffineForm.eval AffineForm.restrictLast
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, add_assoc]

/-- A product gate (`Π`-gate) computing a scalar multiple `scale` of the product of its affine
linear form `factors`. -/
structure ProductGate (p n : ℕ) where
  scale : ZMod p
  factors : List (AffineForm p n)

/-- Evaluates a product gate `G` at `x : Fin n → ZMod p`. -/
def ProductGate.eval {p n : ℕ} (G : ProductGate p n) (x : Fin n → ZMod p) : ZMod p :=
  G.scale * (G.factors.map (fun L => L.eval x)).prod

/-- The set of linear coefficient vectors appearing in the factors of `G`. -/
def ProductGate.coeffSet {p n : ℕ} (G : ProductGate p n) : Set (Fin n → ZMod p) :=
  {v | ∃ L ∈ G.factors, L.coeff = v}

/-- The `ZMod p`-linear span of the coefficient vectors of all affine factors of `G`. -/
noncomputable def ProductGate.coeffSpan {p n : ℕ} [Fact (Nat.Prime p)] (G : ProductGate p n) :
    Submodule (ZMod p) (Fin n → ZMod p) :=
  Submodule.span (ZMod p) G.coeffSet

/-- The linear-algebraic rank of `G`, defined as `finrank (ZMod p) G.coeffSpan`. -/
noncomputable def ProductGate.rank {p n : ℕ} [Fact (Nat.Prime p)] (G : ProductGate p n) : ℕ :=
  Module.finrank (ZMod p) G.coeffSpan

/-- The nonzero support finset `{x : Fin n → ZMod p | G.eval x ≠ 0}` of a product gate `G`. -/
def ProductGate.support {p n : ℕ} [NeZero p] (G : ProductGate p n) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun x => G.eval x ≠ 0)

/-- The rank of any product gate in `n` variables is at most `n`. -/
theorem ProductGate.rank_le_dim {p n : ℕ} [Fact (Nat.Prime p)] (G : ProductGate p n) :
    G.rank ≤ n := by
  unfold ProductGate.rank
  have h := Submodule.finrank_le G.coeffSpan
  simpa [Module.finrank_fin_fun] using h

/-- If `G.eval x ≠ 0`, then every affine factor `L ∈ G.factors` evaluates to a nonzero value. -/
theorem ProductGate.eval_ne_zero_implies_factor_ne_zero {p n : ℕ} {G : ProductGate p n}
    {x : Fin n → ZMod p} (hx : G.eval x ≠ 0) {L : AffineForm p n} (hL : L ∈ G.factors) :
    L.eval x ≠ 0 := by
  intro hzero
  apply hx
  unfold ProductGate.eval
  have hmem : (0 : ZMod p) ∈ G.factors.map (fun F => F.eval x) :=
    List.mem_map.mpr ⟨L, hL, hzero⟩
  rw [List.prod_eq_zero hmem, mul_zero]

/-- If `G.eval x ≠ 0`, then the leading scalar `G.scale` is nonzero. -/
theorem ProductGate.eval_ne_zero_implies_scale_ne_zero {p n : ℕ} {G : ProductGate p n}
    {x : Fin n → ZMod p} (hx : G.eval x ≠ 0) : G.scale ≠ 0 := by
  intro h0
  apply hx
  simp [ProductGate.eval, h0]

/-- Fixes the last variable of every affine factor of `G` to constant `c`. -/
def ProductGate.restrictLast {p n : ℕ} (G : ProductGate p (n + 1)) (c : ZMod p) :
    ProductGate p n where
  scale := G.scale
  factors := G.factors.map (fun L => L.restrictLast c)

/-- Evaluating `G.restrictLast c` at `x` equals evaluating `G` at `Fin.snoc x c`. -/
theorem ProductGate.eval_restrictLast {p n : ℕ} (G : ProductGate p (n + 1)) (c : ZMod p)
    (x : Fin n → ZMod p) :
    (G.restrictLast c).eval x = G.eval (Fin.snoc x c) := by
  unfold ProductGate.eval ProductGate.restrictLast
  congr 1
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun L _ => L.eval_restrictLast c x)

/-- An unrestricted (non-homogeneous) depth-3 `ΣΠΣ` arithmetic circuit over `ZMod p`, given by
its list `terms` of product gates summed at the top `Σ` gate. -/
structure Depth3Circuit (p n : ℕ) where
  terms : List (ProductGate p n)

/-- Top fan-in `s` of a depth-3 `ΣΠΣ` circuit, counting the number of product gates. -/
def Depth3Circuit.topFanIn {p n : ℕ} (C : Depth3Circuit p n) : ℕ :=
  C.terms.length

/-- Total number of affine linear factor occurrences across all product gates of `C`. -/
def Depth3Circuit.totalFactors {p n : ℕ} (C : Depth3Circuit p n) : ℕ :=
  (C.terms.map (fun G => G.factors.length)).sum

/-- Total gate count of a depth-3 circuit: top sum gate, product gates, and linear factors. -/
def Depth3Circuit.size {p n : ℕ} (C : Depth3Circuit p n) : ℕ :=
  1 + C.topFanIn + C.totalFactors

/-- Evaluates a depth-3 `ΣΠΣ` circuit `C` at `x : Fin n → ZMod p`. -/
def Depth3Circuit.eval {p n : ℕ} (C : Depth3Circuit p n) (x : Fin n → ZMod p) : ZMod p :=
  (C.terms.map (fun G => G.eval x)).sum

/-- Top fan-in is always bounded above by total circuit size. -/
theorem Depth3Circuit.topFanIn_le_size {p n : ℕ} (C : Depth3Circuit p n) :
    C.topFanIn ≤ C.size := by
  unfold Depth3Circuit.size
  omega

/-- Fixes the last variable of an `(n + 1)`-variable depth-3 circuit to constant `c`. -/
def Depth3Circuit.restrictLast {p n : ℕ} (C : Depth3Circuit p (n + 1)) (c : ZMod p) :
    Depth3Circuit p n where
  terms := C.terms.map (fun G => G.restrictLast c)

/-- Evaluating `C.restrictLast c` at `x` equals evaluating `C` at `Fin.snoc x c`. -/
theorem Depth3Circuit.eval_restrictLast {p n : ℕ} (C : Depth3Circuit p (n + 1)) (c : ZMod p)
    (x : Fin n → ZMod p) :
    (C.restrictLast c).eval x = C.eval (Fin.snoc x c) := by
  unfold Depth3Circuit.eval Depth3Circuit.restrictLast
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun G _ => G.eval_restrictLast c x)

/-- Coordinate restriction preserves top fan-in identically. -/
@[simp] theorem Depth3Circuit.topFanIn_restrictLast {p n : ℕ} (C : Depth3Circuit p (n + 1))
    (c : ZMod p) :
    (C.restrictLast c).topFanIn = C.topFanIn := by
  simp [Depth3Circuit.topFanIn, Depth3Circuit.restrictLast]

/-- Constant depth-3 circuit of top fan-in `1` computing `x ↦ c`. -/
def Depth3Circuit.const {p n : ℕ} (c : ZMod p) : Depth3Circuit p n where
  terms := [{ scale := c, factors := [] }]

/-- Evaluating `Depth3Circuit.const c` yields `c` at every input `x`. -/
@[simp] theorem Depth3Circuit.eval_const {p n : ℕ} (c : ZMod p) (x : Fin n → ZMod p) :
    (Depth3Circuit.const c).eval x = c := by
  simp [Depth3Circuit.const, Depth3Circuit.eval, ProductGate.eval]

/-- A single-term depth-3 circuit of top fan-in `1` computing an affine linear form `L`. -/
def Depth3Circuit.singleForm {p n : ℕ} (L : AffineForm p n) : Depth3Circuit p n where
  terms := [{ scale := 1, factors := [L] }]

/-- Evaluating `Depth3Circuit.singleForm L` yields `L.eval x`. -/
@[simp] theorem Depth3Circuit.eval_singleForm {p n : ℕ} (L : AffineForm p n)
    (x : Fin n → ZMod p) :
    (Depth3Circuit.singleForm L).eval x = L.eval x := by
  simp [Depth3Circuit.singleForm, Depth3Circuit.eval, ProductGate.eval]

/-- Top fan-in of `Depth3Circuit.singleForm L` is `1`. -/
@[simp] theorem Depth3Circuit.topFanIn_singleForm {p n : ℕ} (L : AffineForm p n) :
    (Depth3Circuit.singleForm L).topFanIn = 1 := rfl

/-- Sum of two depth-3 circuits by concatenating their lists of product gates. -/
def Depth3Circuit.add {p n : ℕ} (C₁ C₂ : Depth3Circuit p n) : Depth3Circuit p n where
  terms := C₁.terms ++ C₂.terms

/-- Evaluating `C₁.add C₂` sums the evaluations of `C₁` and `C₂`. -/
@[simp] theorem Depth3Circuit.eval_add {p n : ℕ} (C₁ C₂ : Depth3Circuit p n)
    (x : Fin n → ZMod p) :
    (C₁.add C₂).eval x = C₁.eval x + C₂.eval x := by
  simp [Depth3Circuit.add, Depth3Circuit.eval]

/-- Top fan-in of `C₁.add C₂` is the sum of the two top fan-ins. -/
@[simp] theorem Depth3Circuit.topFanIn_add {p n : ℕ} (C₁ C₂ : Depth3Circuit p n) :
    (C₁.add C₂).topFanIn = C₁.topFanIn + C₂.topFanIn := by
  simp [Depth3Circuit.add, Depth3Circuit.topFanIn]

/-- Scales every product gate of a depth-3 circuit by a field constant `a : ZMod p`. -/
def Depth3Circuit.smul {p n : ℕ} (a : ZMod p) (C : Depth3Circuit p n) : Depth3Circuit p n where
  terms := C.terms.map (fun G => { scale := a * G.scale, factors := G.factors })

/-- Evaluating `C.smul a` multiplies `C.eval x` by `a`. -/
@[simp] theorem Depth3Circuit.eval_smul {p n : ℕ} (a : ZMod p) (C : Depth3Circuit p n)
    (x : Fin n → ZMod p) :
    (C.smul a).eval x = a * C.eval x := by
  rcases C with ⟨terms⟩
  induction terms with
  | nil => simp [Depth3Circuit.smul, Depth3Circuit.eval]
  | cons G gs ih =>
    simp only [Depth3Circuit.smul, Depth3Circuit.eval, List.map_cons, List.sum_cons,
      mul_add] at ih ⊢
    rw [ih]
    simp [ProductGate.eval, mul_assoc]

/-- Scaling preserves top fan-in identically. -/
@[simp] theorem Depth3Circuit.topFanIn_smul {p n : ℕ} (a : ZMod p) (C : Depth3Circuit p n) :
    (C.smul a).topFanIn = C.topFanIn := by
  simp [Depth3Circuit.smul, Depth3Circuit.topFanIn]

/-! ## Section 2: Linear Independence Extraction and Surjective Linear Evaluation -/

/-- The `ZMod p`-linear map `x ↦ (k ↦ ∑ i, a k i * x i)` evaluating `r` linear forms. -/
def linearEvalMap {p n r : ℕ} (a : Fin r → (Fin n → ZMod p)) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) where
  toFun := fun x k => ∑ i : Fin n, a k i * x i
  map_add' := fun x y => by
    funext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := fun c x => by
    funext k
    simp [Finset.mul_sum, mul_left_comm]

/-- Evaluating an affine form `L` equals `linearEvalMap` on its coefficient plus `L.const`. -/
theorem linearEvalMap_add_const {p n r : ℕ} (L : Fin r → AffineForm p n)
    (x : Fin n → ZMod p) (k : Fin r) :
    linearEvalMap (fun j => (L j).coeff) x k + (L k).const = (L k).eval x := rfl

/-- If `a : Fin r → (Fin n → ZMod p)` is linearly independent over `ZMod p`, then the
evaluation map `linearEvalMap a : (Fin n → ZMod p) → (Fin r → ZMod p)` is surjective. -/
theorem linearEvalMap_surjective_of_linearIndependent {p n r : ℕ} [Fact (Nat.Prime p)]
    {a : Fin r → (Fin n → ZMod p)} (ha : LinearIndependent (ZMod p) a) :
    Function.Surjective (linearEvalMap a) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt : LinearMap.range (linearEvalMap a) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨ψ, hψ_ne, hψ_zero⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hcomb : ∑ k : Fin r, ψ (Pi.single k 1) • a k = 0 := by
    funext i
    have hmem : linearEvalMap a (Pi.single i 1) ∈ LinearMap.range (linearEvalMap a) :=
      LinearMap.mem_range_self _ _
    have h0 : ψ (linearEvalMap a (Pi.single i 1)) = 0 := hψ_zero hmem
    have hdecomp :
        linearEvalMap a (Pi.single i 1) =
          ∑ k : Fin r, a k i • (Pi.single k (1 : ZMod p) : Fin r → ZMod p) := by
      funext k
      simp [linearEvalMap, Pi.single_apply, Finset.sum_ite_eq']
    rw [hdecomp, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
  have hzero_coeff : ∀ k : Fin r, ψ (Pi.single k 1) = 0 := by
    have hlin := Fintype.linearIndependent_iff.mp ha (fun k => ψ (Pi.single k 1)) hcomb
    exact hlin
  apply hψ_ne
  ext k
  change ψ (Pi.single k 1) = 0
  exact hzero_coeff k

/-- Extracts `r` factors from `G.factors` with linearly independent coefficient vectors whenever
`r ≤ G.rank`. -/
theorem exists_linearIndependent_factors_of_le_rank {p n r : ℕ} [Fact (Nat.Prime p)]
    (G : ProductGate p n) (hr : r ≤ G.rank) :
    ∃ L : Fin r → AffineForm p n,
      (∀ k : Fin r, L k ∈ G.factors) ∧
      LinearIndependent (ZMod p) (fun k => (L k).coeff) := by
  classical
  obtain ⟨B, hB_sub, hB_span, hB_indep⟩ := exists_linearIndependent (ZMod p) G.coeffSet
  let Bfin : Finset (Fin n → ZMod p) := B.toFinset
  have hBfin_coe : (Bfin : Set (Fin n → ZMod p)) = B := Set.coe_toFinset B
  have hcard : Bfin.card = G.rank := by
    have hli : LinearIndependent (ZMod p) (fun x : Bfin => (x : Fin n → ZMod p)) := by
      have h1 : LinearIndependent (ZMod p) (fun x : B => (x : Fin n → ZMod p)) := hB_indep
      exact h1.comp (fun x : Bfin => ⟨x.1, hBfin_coe ▸ x.2⟩) (fun x y hxy =>
        Subtype.ext (congrArg (Subtype.val : B → Fin n → ZMod p) hxy))
    have hsp : Submodule.span (ZMod p) (Set.range (fun x : Bfin => (x : Fin n → ZMod p))) =
        G.coeffSpan := by
      have hrange : Set.range (fun x : Bfin => (x : Fin n → ZMod p)) = B := by
        ext v
        simp [Bfin]
      rw [hrange]
      exact hB_span
    have hbasis : Module.Basis Bfin (ZMod p) G.coeffSpan := by
      refine Module.Basis.mk
        (v := fun x : Bfin => ⟨x.1, hsp ▸ Submodule.subset_span ⟨x, rfl⟩⟩) ?_ ?_
      · exact hli.of_comp (Submodule.subtype G.coeffSpan)
      · intro ⟨v, hv⟩ _
        have hv_span : v ∈ Submodule.span (ZMod p)
            (Set.range (fun x : Bfin => (x : Fin n → ZMod p))) := hsp ▸ hv
        have hmap : Submodule.map G.coeffSpan.subtype
            (Submodule.span (ZMod p)
              (Set.range (fun x : Bfin =>
                (⟨x.1, hsp ▸ Submodule.subset_span ⟨x, rfl⟩⟩ : G.coeffSpan)))) =
            Submodule.span (ZMod p)
              (Set.range (fun x : Bfin => (x : Fin n → ZMod p))) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        have hv' : v ∈ Submodule.map G.coeffSpan.subtype
            (Submodule.span (ZMod p)
              (Set.range (fun x : Bfin =>
                (⟨x.1, hsp ▸ Submodule.subset_span ⟨x, rfl⟩⟩ : G.coeffSpan)))) := by
          rw [hmap]
          exact hv_span
        rcases hv' with ⟨w, hw, hwv⟩
        have hw_eq : w = ⟨v, hv⟩ := Subtype.ext hwv
        simpa [hw_eq] using hw
    have hfr := Module.finrank_eq_card_basis hbasis
    simpa [ProductGate.rank, Fintype.card_coe] using hfr.symm
  have hr_le : r ≤ Bfin.card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hr_le
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hS_card)).symm
  have hmem_coeff : ∀ k : Fin r, (e k).1 ∈ G.coeffSet := fun k =>
    hB_sub (hBfin_coe ▸ hS_sub (e k).2)
  choose L hL_mem hL_coeff using hmem_coeff
  refine ⟨L, hL_mem, ?_⟩
  have hli_B : LinearIndependent (ZMod p) (fun x : B => (x : Fin n → ZMod p)) := hB_indep
  have hcomp : (fun k : Fin r => (L k).coeff) =
      (fun x : B => (x : Fin n → ZMod p)) ∘
        (fun k : Fin r => ⟨(e k).1, hBfin_coe ▸ hS_sub (e k).2⟩) := by
    funext k
    exact hL_coeff k
  rw [hcomp]
  exact hli_B.comp _ (fun k₁ k₂ hk => by
    have hval : (e k₁).1 = (e k₂).1 := congrArg (Subtype.val : B → Fin n → ZMod p) hk
    exact e.injective (Subtype.ext hval))

/-- Every fiber of a surjective `ZMod p`-linear map `(Fin n → ZMod p) → (Fin r → ZMod p)` has
cardinality exactly `p ^ (n - r)`. -/
theorem card_fiber_linearEvalMap {p n r : ℕ} [Fact (Nat.Prime p)]
    {a : Fin r → (Fin n → ZMod p)} (hsurj : Function.Surjective (linearEvalMap a))
    (y : Fin r → ZMod p) :
    (Finset.univ.filter (fun x : Fin n → ZMod p => linearEvalMap a x = y)).card =
      p ^ (n - r) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hbij :
      (Finset.univ.filter (fun x : Fin n → ZMod p => linearEvalMap a x = y)).card =
        (Finset.univ.filter (fun z : Fin n → ZMod p => linearEvalMap a z = 0)).card := by
    refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hx₀, sub_self]
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z + x₀, ?_, add_sub_cancel_right z x₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hz, hx₀, zero_add]
  rw [hbij]
  have hker_card :
      (Finset.univ.filter (fun z : Fin n → ZMod p => linearEvalMap a z = 0)).card =
        Fintype.card (LinearMap.ker (linearEvalMap a)) := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun z => linearEvalMap a z = 0))]
    intro z
    simp [LinearMap.mem_ker]
  rw [hker_card]
  have hrk := LinearMap.finrank_range_add_finrank_ker (linearEvalMap a)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  simp only [Module.finrank_fin_fun] at hrk
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker (linearEvalMap a)) = n - r := by
    omega
  let bker := Module.finBasis (ZMod p) (LinearMap.ker (linearEvalMap a))
  rw [Fintype.card_congr bker.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    hker_dim]

/-- The set of tuples `y : Fin r → ZMod p` avoiding a fixed forbidden value `-b k` in every
coordinate has cardinality `(p - 1) ^ r`. -/
theorem card_nonvanishing_target {p r : ℕ} [Fact (Nat.Prime p)] (b : Fin r → ZMod p) :
    (Finset.univ.filter (fun y : Fin r → ZMod p => ∀ k : Fin r, y k ≠ -b k)).card =
      (p - 1) ^ r := by
  classical
  let T : Fin r → Finset (ZMod p) := fun k => Finset.univ.erase (-b k)
  have hset :
      Finset.univ.filter (fun y : Fin r → ZMod p => ∀ k : Fin r, y k ≠ -b k) =
        Fintype.piFinset T := by
    ext y
    simp [T, Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset]
  have hT : ∀ k : Fin r, (T k).card = p - 1 := by
    intro k
    simp [T, Finset.card_erase_of_mem, ZMod.card]
  simp [hT]

/-! ## Section 3: High-Rank Support Decay and Exact Independent Equality -/

/-- Exact support cardinality for `r` linearly independent affine forms over `ZMod p`:
`{x : Fin n → ZMod p | ∀ k, (L k).eval x ≠ 0}` has cardinality `(p - 1) ^ r * p ^ (n - r)`. -/
theorem gr00_indep_forms_nonvanishing_card {p n r : ℕ} [Fact (Nat.Prime p)]
    (L : Fin r → AffineForm p n)
    (hindep : LinearIndependent (ZMod p) (fun k => (L k).coeff)) :
    (Finset.univ.filter (fun x : Fin n → ZMod p => ∀ k : Fin r, (L k).eval x ≠ 0)).card =
      (p - 1) ^ r * p ^ (n - r) := by
  classical
  let a : Fin r → (Fin n → ZMod p) := fun k => (L k).coeff
  let b : Fin r → ZMod p := fun k => (L k).const
  let Φ := linearEvalMap a
  have hsurj : Function.Surjective Φ := linearEvalMap_surjective_of_linearIndependent hindep
  let S : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun x => ∀ k : Fin r, (L k).eval x ≠ 0)
  let Y : Finset (Fin r → ZMod p) :=
    Finset.univ.filter (fun y => ∀ k : Fin r, y k ≠ -b k)
  have hmaps : ∀ x ∈ S, Φ x ∈ Y := by
    intro x hx
    simp only [S, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro k hEq
    apply hx k
    have h1 : (L k).eval x = Φ x k + b k := rfl
    rw [h1, hEq, neg_add_cancel]
  have hfiber : ∀ y ∈ Y,
      (S.filter (fun x => Φ x = y)).card = p ^ (n - r) := by
    intro y hy
    have hfilt : S.filter (fun x => Φ x = y) = Finset.univ.filter (fun x => Φ x = y) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hΦ k h0
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      apply hy k
      have h1 : Φ x k + b k = 0 := h0
      rw [hΦ] at h1
      exact eq_neg_of_add_eq_zero_left h1
    rw [hfilt]
    exact card_fiber_linearEvalMap hsurj y
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [card_nonvanishing_target b]

/-- **Grigoriev–Razborov High-Rank Support Decay Theorem (`ZMod p`):**
If a product gate `G` over a prime field `ZMod p` has linear-algebraic rank `r ≤ G.rank`, then
its nonzero support on `Fin n → ZMod p` has cardinality at most `(p - 1) ^ r * p ^ (n - r)`. -/
theorem gr00_high_rank_product_support_le {p n r : ℕ} [Fact (Nat.Prime p)]
    (G : ProductGate p n) (hr : r ≤ G.rank) :
    G.support.card ≤ (p - 1) ^ r * p ^ (n - r) := by
  classical
  obtain ⟨L, hL_mem, hL_indep⟩ := exists_linearIndependent_factors_of_le_rank G hr
  have hsub : G.support ⊆
      Finset.univ.filter (fun x : Fin n → ZMod p => ∀ k : Fin r, (L k).eval x ≠ 0) := by
    intro x hx
    simp only [ProductGate.support, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro k
    exact G.eval_ne_zero_implies_factor_ne_zero hx (hL_mem k)
  calc
    G.support.card
      ≤ (Finset.univ.filter (fun x : Fin n → ZMod p => ∀ k : Fin r, (L k).eval x ≠ 0)).card :=
        Finset.card_le_card hsub
    _ = (p - 1) ^ r * p ^ (n - r) := gr00_indep_forms_nonvanishing_card L hL_indep

/-- **Binary High-Rank Support Decay Corollary (`ZMod 2`):**
Every rank-`≥ r` product gate over `ZMod 2` has at most `2 ^ (n - r)` nonzero inputs. -/
theorem gr00_high_rank_product_support_le_f2 {n r : ℕ}
    (G : ProductGate 2 n) (hr : r ≤ G.rank) :
    G.support.card ≤ 2 ^ (n - r) := by
  have h := gr00_high_rank_product_support_le G hr
  simpa using h

/-- **Exact Support Equality for Independent Product Gates:**
If `G.scale ≠ 0` and all `r = G.factors.length` affine factors of `G` have linearly independent
coefficient vectors over `ZMod p`, then `G.support.card = (p - 1) ^ r * p ^ (n - r)`. -/
theorem gr00_indep_product_support_card_eq {p n : ℕ} [Fact (Nat.Prime p)]
    (G : ProductGate p n) (hscale : G.scale ≠ 0)
    (hindep : LinearIndependent (ZMod p)
      (fun k : Fin G.factors.length => (G.factors.get k).coeff)) :
    G.support.card = (p - 1) ^ G.factors.length * p ^ (n - G.factors.length) := by
  classical
  have hset : G.support =
      Finset.univ.filter (fun x : Fin n → ZMod p =>
        ∀ k : Fin G.factors.length, (G.factors.get k).eval x ≠ 0) := by
    ext x
    simp only [ProductGate.support, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx k
      exact G.eval_ne_zero_implies_factor_ne_zero hx (List.get_mem G.factors k)
    · intro hall
      unfold ProductGate.eval
      refine mul_ne_zero hscale ?_
      have hlist_nz : ∀ (ls : List (ZMod p)), (∀ z ∈ ls, z ≠ 0) → ls.prod ≠ 0 := by
        intro ls
        induction ls with
        | nil => intro _; exact one_ne_zero
        | cons z zs ih =>
          intro h
          rw [List.prod_cons]
          exact mul_ne_zero (h z List.mem_cons_self)
            (ih (fun w hw => h w (List.mem_cons_of_mem z hw)))
      refine hlist_nz _ ?_
      intro z hz
      rcases List.mem_map.mp hz with ⟨L, hL, rfl⟩
      rcases List.mem_iff_get.mp hL with ⟨k, rfl⟩
      exact hall k
  rw [hset]
  exact gr00_indep_forms_nonvanishing_card (fun k => G.factors.get k) hindep

/-! ## Section 4: Low-Rank Fermat Degree Reduction -/

/-- Substituting multivariate polynomials of total degree at most `1` into `Q` does not increase
total degree. -/
theorem totalDegree_bind₁_le_of_le_one {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (hf : ∀ i : σ, (f i).totalDegree ≤ 1)
    (Q : MvPolynomial σ R) :
    (MvPolynomial.bind₁ f Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro d hd
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, map_finsuppProd]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (d.prod (fun i e => (MvPolynomial.bind₁ f (MvPolynomial.X i ^ e)))).totalDegree ≤
      d.sum (fun _ e => e) := by
    rw [Finsupp.prod, Finsupp.sum]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    refine Finset.sum_le_sum ?_
    intro i _
    rw [map_pow, MvPolynomial.bind₁_X_right]
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    simpa [mul_one] using Nat.mul_le_mul_left (d i) (hf i)
  refine le_trans hprod ?_
  exact MvPolynomial.le_totalDegree hd

/-- The degree-`≤ (p - 1) * k` Lagrange point-indicator polynomial on `Fin k → ZMod p`, defined
by `∏ j, (1 - (X j - C (a j)) ^ (p - 1))`. -/
noncomputable def zmodPointIndicator {p k : ℕ} (a : Fin k → ZMod p) :
    MvPolynomial (Fin k) (ZMod p) :=
  ∏ j : Fin k, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1))

/-- By Fermat's Little Theorem over `ZMod p`, `zmodPointIndicator a` evaluates to `1` at `a` and
to `0` at every other point `y ≠ a`. -/
theorem eval_zmodPointIndicator {p k : ℕ} [Fact (Nat.Prime p)]
    (a y : Fin k → ZMod p) :
    MvPolynomial.eval y (zmodPointIndicator a) = if y = a then 1 else 0 := by
  classical
  have hp : p - 1 ≠ 0 := by
    have := (Fact.out : Nat.Prime p).two_le
    omega
  unfold zmodPointIndicator
  rw [map_prod]
  by_cases hya : y = a
  · subst hya
    simp only [↓reduceIte]
    refine Finset.prod_eq_one ?_
    intro j _
    simp [map_sub, map_pow, zero_pow hp]
  · simp only [hya, ↓reduceIte]
    have hex : ∃ j : Fin k, y j ≠ a j := by
      by_contra hall
      push Not at hall
      exact hya (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have hne : y j - a j ≠ 0 := sub_ne_zero.mpr hj
    have hflt : (y j - a j) ^ (p - 1) = 1 := by
      have hcard := FiniteField.pow_card_sub_one_eq_one (y j - a j) hne
      simpa [ZMod.card] using hcard
    rw [hflt, sub_self]

/-- The point-indicator polynomial `zmodPointIndicator a` has total degree at most
`(p - 1) * k`. -/
theorem totalDegree_zmodPointIndicator_le {p k : ℕ} (a : Fin k → ZMod p) :
    (zmodPointIndicator a).totalDegree ≤ (p - 1) * k := by
  unfold zmodPointIndicator
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hterm : ∀ j : Fin k,
      (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1)).totalDegree ≤ p - 1 := by
    intro j
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    rw [MvPolynomial.totalDegree_one]
    simp only [Nat.zero_le, max_eq_right]
    refine le_trans (totalDegree_neg_le _) ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hlin : (MvPolynomial.X j - MvPolynomial.C (a j)).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      refine max_le (totalDegree_X_le_one j) ?_
      refine le_trans (totalDegree_neg_le _) ?_
      simp
    simpa [mul_one] using Nat.mul_le_mul_left (p - 1) hlin
  have hsum :
      ∑ j : Fin k, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1)).totalDegree ≤
        ∑ _j : Fin k, (p - 1) :=
    Finset.sum_le_sum (fun j _ => hterm j)
  simpa [mul_comm] using hsum

/-- Canonical Lagrange interpolation polynomial representing an arbitrary function
`F : (Fin k → ZMod p) → ZMod p` with total degree at most `(p - 1) * k`. -/
noncomputable def zmodInterpolate {p k : ℕ} [NeZero p] (F : (Fin k → ZMod p) → ZMod p) :
    MvPolynomial (Fin k) (ZMod p) :=
  ∑ a : Fin k → ZMod p, MvPolynomial.C (F a) * zmodPointIndicator a

/-- `zmodInterpolate F` agrees identically with `F` at every point `y : Fin k → ZMod p`. -/
theorem eval_zmodInterpolate {p k : ℕ} [Fact (Nat.Prime p)]
    (F : (Fin k → ZMod p) → ZMod p) (y : Fin k → ZMod p) :
    MvPolynomial.eval y (zmodInterpolate F) = F y := by
  classical
  unfold zmodInterpolate
  rw [map_sum]
  simp [map_mul, eval_zmodPointIndicator]

/-- `zmodInterpolate F` has total degree at most `(p - 1) * k`. -/
theorem totalDegree_zmodInterpolate_le {p k : ℕ} [NeZero p]
    (F : (Fin k → ZMod p) → ZMod p) :
    (zmodInterpolate F).totalDegree ≤ (p - 1) * k := by
  unfold zmodInterpolate
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro a _
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_zmodPointIndicator_le a

/-- **Grigoriev–Razborov Low-Rank Fermat Degree Reduction Theorem:**
Every product gate `G` over a prime field `ZMod p` agrees pointwise on all of `Fin n → ZMod p`
with a multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)` of total degree at most
`(p - 1) * G.rank`. -/
theorem gr00_low_rank_product_deg_le {p n : ℕ} [Fact (Nat.Prime p)] (G : ProductGate p n) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ (p - 1) * G.rank ∧
      ∀ x : Fin n → ZMod p, MvPolynomial.eval x P = G.eval x := by
  classical
  let k := G.rank
  let b : Module.Basis (Fin k) (ZMod p) G.coeffSpan := Module.finBasis (ZMod p) G.coeffSpan
  let u : Fin k → (Fin n → ZMod p) := fun j => (b j).1
  let Ψ : (Fin n → ZMod p) → (Fin k → ZMod p) := fun x j => ∑ i : Fin n, u j i * x i
  have hfactor : ∀ L ∈ G.factors, ∃ F_L : (Fin k → ZMod p) → ZMod p,
      ∀ x : Fin n → ZMod p, L.eval x = F_L (Ψ x) := by
    intro L hL
    have hmem : L.coeff ∈ G.coeffSpan := Submodule.subset_span ⟨L, hL, rfl⟩
    let coords : Fin k → ZMod p := b.repr ⟨L.coeff, hmem⟩
    refine ⟨fun y => (∑ j : Fin k, coords j * y j) + L.const, fun x => ?_⟩
    have hrepr : L.coeff = ∑ j : Fin k, coords j • u j := by
      have h1 := b.sum_repr ⟨L.coeff, hmem⟩
      have h2 : (∑ j : Fin k, coords j • u j) = L.coeff := by
        have h3 := congrArg Subtype.val h1
        rw [Submodule.coe_sum] at h3
        exact h3
      exact h2.symm
    unfold AffineForm.eval
    congr 1
    calc
      ∑ i : Fin n, L.coeff i * x i
        = ∑ i : Fin n, (∑ j : Fin k, coords j * u j i) * x i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi := congrFun hrepr i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
          rw [hi]
      _ = ∑ i : Fin n, ∑ j : Fin k, coords j * (u j i * x i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
      _ = ∑ j : Fin k, ∑ i : Fin n, coords j * (u j i * x i) := Finset.sum_comm
      _ = ∑ j : Fin k, coords j * Ψ x j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [Ψ, Finset.mul_sum]
  have hgate : ∃ F : (Fin k → ZMod p) → ZMod p,
      ∀ x : Fin n → ZMod p, G.eval x = F (Ψ x) := by
    have hlist : ∀ (ls : List (AffineForm p n)),
        (∀ L ∈ ls, ∃ F_L : (Fin k → ZMod p) → ZMod p, ∀ x, L.eval x = F_L (Ψ x)) →
        ∃ F : (Fin k → ZMod p) → ZMod p, ∀ x, (ls.map (fun L => L.eval x)).prod = F (Ψ x) := by
      intro ls
      induction ls with
      | nil =>
        intro _
        exact ⟨fun _ => 1, fun _ => rfl⟩
      | cons L ls ih =>
        intro hall
        obtain ⟨F_L, hF_L⟩ := hall L List.mem_cons_self
        obtain ⟨F_ls, hF_ls⟩ := ih (fun L' hL' => hall L' (List.mem_cons_of_mem L hL'))
        refine ⟨fun y => F_L y * F_ls y, fun x => ?_⟩
        simp [hF_L x, hF_ls x]
    obtain ⟨F_prod, hF_prod⟩ := hlist G.factors hfactor
    refine ⟨fun y => G.scale * F_prod y, fun x => ?_⟩
    simp [ProductGate.eval, hF_prod x]
  obtain ⟨F, hF⟩ := hgate
  let Q : MvPolynomial (Fin k) (ZMod p) := zmodInterpolate F
  let U : Fin k → MvPolynomial (Fin n) (ZMod p) :=
    fun j => ∑ i : Fin n, MvPolynomial.C (u j i) * MvPolynomial.X i
  let P : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.bind₁ U Q
  have hU_deg : ∀ j : Fin k, (U j).totalDegree ≤ 1 := by
    intro j
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro i _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_X_le_one i
  have hU_eval : ∀ (x : Fin n → ZMod p) (j : Fin k), MvPolynomial.eval x (U j) = Ψ x j := by
    intro x j
    simp [U, Ψ, map_sum, map_mul]
  refine ⟨P, ?_, ?_⟩
  · exact le_trans (totalDegree_bind₁_le_of_le_one U hU_deg Q) (totalDegree_zmodInterpolate_le F)
  · intro x
    change MvPolynomial.eval x (MvPolynomial.bind₁ U Q) = G.eval x
    have hbind : MvPolynomial.eval x (MvPolynomial.bind₁ U Q) =
        MvPolynomial.eval (fun j => MvPolynomial.eval x (U j)) Q := by
      exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id (ZMod p)) x U Q
    rw [hbind]
    have hfun : (fun j => MvPolynomial.eval x (U j)) = Ψ x := funext (hU_eval x)
    rw [hfun, eval_zmodInterpolate, hF x]

/-- Sharp low-rank corollary: if `G.rank < r`, then `G` agrees pointwise on `Fin n → ZMod p`
with a polynomial of total degree at most `(p - 1) * (r - 1)`. -/
theorem gr00_low_rank_product_deg_le_of_lt {p n r : ℕ} [Fact (Nat.Prime p)]
    (G : ProductGate p n) (hlt : G.rank < r) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ (p - 1) * (r - 1) ∧
      ∀ x : Fin n → ZMod p, MvPolynomial.eval x P = G.eval x := by
  obtain ⟨P, hdeg, heval⟩ := gr00_low_rank_product_deg_le G
  refine ⟨P, le_trans hdeg (Nat.mul_le_mul_left (p - 1) (by omega)), heval⟩

/-! ## Section 5: Master Grigoriev–Razborov Rank–Support–Degree Decomposition -/

/-- Auxiliary list-level decomposition: every list of product gates splits into a single
polynomial `P` of total degree at most `(p - 1) * (r - 1)` plus at most
`gs.length * ((p - 1) ^ r * p ^ (n - r))` disagreement points on `Fin n → ZMod p`. -/
theorem gr00_product_list_decomp {p n r : ℕ} [Fact (Nat.Prime p)]
    (gs : List (ProductGate p n)) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ (p - 1) * (r - 1) ∧
      (Finset.univ.filter (fun x : Fin n → ZMod p =>
        (gs.map (fun G => G.eval x)).sum ≠ MvPolynomial.eval x P)).card ≤
          gs.length * ((p - 1) ^ r * p ^ (n - r)) := by
  classical
  induction gs with
  | nil =>
    refine ⟨0, by simp, ?_⟩
    simp
  | cons G gs ih =>
    obtain ⟨P_tail, hdeg_tail, herr_tail⟩ := ih
    by_cases hlt : G.rank < r
    · obtain ⟨P_G, hdeg_G, heval_G⟩ := gr00_low_rank_product_deg_le_of_lt G hlt
      refine ⟨P_G + P_tail, ?_, ?_⟩
      · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hdeg_G hdeg_tail)
      · have hsub :
            Finset.univ.filter (fun x : Fin n → ZMod p =>
              ((G :: gs).map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x (P_G + P_tail)) ⊆
            Finset.univ.filter (fun x : Fin n → ZMod p =>
              (gs.map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x P_tail) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.sum_cons,
            map_add] at hx ⊢
          intro hEq
          apply hx
          rw [heval_G x, hEq]
        calc
          (Finset.univ.filter (fun x : Fin n → ZMod p =>
            ((G :: gs).map (fun H => H.eval x)).sum ≠
              MvPolynomial.eval x (P_G + P_tail))).card
            ≤ (Finset.univ.filter (fun x : Fin n → ZMod p =>
                (gs.map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x P_tail)).card :=
              Finset.card_le_card hsub
          _ ≤ gs.length * ((p - 1) ^ r * p ^ (n - r)) := herr_tail
          _ ≤ (G :: gs).length * ((p - 1) ^ r * p ^ (n - r)) := by
              simp only [List.length_cons]
              exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hge : r ≤ G.rank := Nat.le_of_not_lt hlt
      have hsupp : G.support.card ≤ (p - 1) ^ r * p ^ (n - r) :=
        gr00_high_rank_product_support_le G hge
      refine ⟨P_tail, hdeg_tail, ?_⟩
      have hsub :
          Finset.univ.filter (fun x : Fin n → ZMod p =>
            ((G :: gs).map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x P_tail) ⊆
          G.support ∪
            Finset.univ.filter (fun x : Fin n → ZMod p =>
              (gs.map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x P_tail) := by
        intro x hx
        simp only [Finset.mem_union, ProductGate.support, Finset.mem_filter, Finset.mem_univ,
          true_and, List.map_cons, List.sum_cons] at hx ⊢
        by_cases hG0 : G.eval x = 0
        · right
          simpa [hG0] using hx
        · left
          exact hG0
      calc
        (Finset.univ.filter (fun x : Fin n → ZMod p =>
          ((G :: gs).map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x P_tail)).card
          ≤ (G.support ∪ Finset.univ.filter (fun x : Fin n → ZMod p =>
              (gs.map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x P_tail)).card :=
            Finset.card_le_card hsub
        _ ≤ G.support.card +
              (Finset.univ.filter (fun x : Fin n → ZMod p =>
                (gs.map (fun H => H.eval x)).sum ≠ MvPolynomial.eval x P_tail)).card :=
            Finset.card_union_le _ _
        _ ≤ (p - 1) ^ r * p ^ (n - r) + gs.length * ((p - 1) ^ r * p ^ (n - r)) :=
            Nat.add_le_add hsupp herr_tail
        _ = (G :: gs).length * ((p - 1) ^ r * p ^ (n - r)) := by
            simp only [List.length_cons, Nat.succ_mul]
            ring

/-- **Sharp Grigoriev–Razborov Master Decomposition Theorem:**
For every non-homogeneous depth-3 `ΣΠΣ` circuit `C : Depth3Circuit p n` over a prime field
`ZMod p` and every rank threshold `r : ℕ`, there exists a multivariate polynomial `P` of total
degree at most `(p - 1) * (r - 1)` agreeing with `C` everywhere outside an error set of
cardinality at most `C.topFanIn * ((p - 1) ^ r * p ^ (n - r))`. -/
theorem gr00_depth3_low_degree_plus_sparse_error_sharp {p n : ℕ} [Fact (Nat.Prime p)]
    (C : Depth3Circuit p n) (r : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ (p - 1) * (r - 1) ∧
      (Finset.univ.filter (fun x : Fin n → ZMod p =>
        C.eval x ≠ MvPolynomial.eval x P)).card ≤
          C.topFanIn * ((p - 1) ^ r * p ^ (n - r)) :=
  gr00_product_list_decomp C.terms

/-- **Grigoriev–Razborov Master Decomposition Theorem (`ZMod p`):**
Weakened-degree convenience wrapper with `P.totalDegree ≤ (p - 1) * r` and error cardinality
at most `C.topFanIn * ((p - 1) ^ r * p ^ (n - r))`. -/
theorem gr00_depth3_low_degree_plus_sparse_error {p n : ℕ} [Fact (Nat.Prime p)]
    (C : Depth3Circuit p n) (r : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ (p - 1) * r ∧
      (Finset.univ.filter (fun x : Fin n → ZMod p =>
        C.eval x ≠ MvPolynomial.eval x P)).card ≤
          C.topFanIn * ((p - 1) ^ r * p ^ (n - r)) := by
  obtain ⟨P, hdeg, herr⟩ := gr00_depth3_low_degree_plus_sparse_error_sharp C r
  exact ⟨P, le_trans hdeg (Nat.mul_le_mul_left (p - 1) (Nat.sub_le r 1)), herr⟩

/-- **Binary Master Decomposition Corollary (`ZMod 2`, sharp degree `≤ r - 1`):**
Every non-homogeneous `C : Depth3Circuit 2 n` agrees with a polynomial of total degree at most
`r - 1` outside an error set of size at most `C.topFanIn * 2 ^ (n - r)`. -/
theorem gr00_depth3_f2_decomp_sharp {n : ℕ} (C : Depth3Circuit 2 n) (r : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod 2),
      P.totalDegree ≤ r - 1 ∧
      (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
        C.eval x ≠ MvPolynomial.eval x P)).card ≤ C.topFanIn * 2 ^ (n - r) := by
  obtain ⟨P, hdeg, herr⟩ := gr00_depth3_low_degree_plus_sparse_error_sharp C r
  exact ⟨P, by simpa using hdeg, by simpa using herr⟩

/-- **Binary Master Decomposition Corollary (`ZMod 2`, degree `≤ r`):**
Every non-homogeneous `C : Depth3Circuit 2 n` agrees with a polynomial of total degree at most
`r` outside an error set of size at most `C.topFanIn * 2 ^ (n - r)`. -/
theorem gr00_depth3_f2_decomp {n : ℕ} (C : Depth3Circuit 2 n) (r : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod 2),
      P.totalDegree ≤ r ∧
      (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
        C.eval x ≠ MvPolynomial.eval x P)).card ≤ C.topFanIn * 2 ^ (n - r) := by
  obtain ⟨P, hdeg, herr⟩ := gr00_depth3_f2_decomp_sharp C r
  exact ⟨P, le_trans hdeg (Nat.sub_le r 1), herr⟩

end PNP.GR00Depth3RankSupportAndDegreeCore
