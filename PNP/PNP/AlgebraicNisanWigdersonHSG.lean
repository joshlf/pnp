/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchwartzZippelAndPITCore
import PNP.HardnessVsRandomnessNW
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Algebraic Nisan–Wigderson Hitting-Set Generator & Constructive Hensel–Newton Reconstruction

This module formalizes the **Kabanets–Impagliazzo (*STOC 2003* / *Comput. Complex.* 13:1–46,
2004)** algebraic Nisan–Wigderson (`NW`) hardness-to-randomness construction and a **fully
constructive characteristic-zero circuit reconstruction** with zero black-box factoring assumptions:

1. **Algebraic Nisan–Wigderson Generator & Grid-to-Formal Vanishing (`Section 1`):**
   - Given any combinatorial `(ℓ, a)`-design `S : Fin m → Finset (Fin d)` (`IsNWDesign`) from
     `PNP.HardnessVsRandomnessNW` and a multivariate polynomial `p : MvPolynomial (Fin ℓ) R`,
     defines the coordinate projection `designProj`, generator map `algNWPoint`, formal composition
     `algNWSubst`, and hitting set `algNWHittingSet hS p T` of cardinality `≤ |T|^d`.
   - Proves `totalDegree_algNWSubst_le` and `algNW_vanish_grid_implies_formal_zero`: vanishing on
     `algNWHittingSet hS p T` for `|T| > D_C * D_p` forces `algNWSubst hS p C.toMvPoly = 0`.

2. **Algebraic Hybrid Argument & Sparse Annihilating Circuit (`Section 2`):**
   - Formalizes the algebraic hybrid polynomials `hybridPoly` over `Fin d ⊕ Fin m`, extracting an
     index `i : Fin m` with `H_i ≠ 0` and `H_{i+1} = 0` (`algNW_hybrid_step_exists`).
   - Fixes all spectator coordinates at a single non-root `(α_y, α_x)` of `H_i` (via
     `schwartz_zippel_charZero_exists`), compiles each overlap-restricted earlier coordinate `q_j`
     (`|S j ∩ S i| ≤ a`) into a sparse monomial circuit of at most `(D_p + 1)^a * (2 * D_p + 3)`
     gates, and embeds `C` to obtain an explicit circuit `C_Q : AlgCircuit F (ℓ + 1)` with
     `C_Q.toMvPoly ≠ 0` and `(MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval p = 0`
     (`algNW_hybrid_witness_circuit`).

3. **Polynomial-Size Iterated `w`-Derivative Circuit via Lagrange Interpolation (`Section 3`):**
   - Over any characteristic-zero field `F`, expresses `∂_w^r Q(w, z)` as the Lagrange combination
     `∑_{j=0}^d Q(j, z) * (∂^r L_j)(w)` (`iterate_derivative_eq_lagrange_sum`), compiling both
     `Q_r` and `∂_w Q_r` into circuits of size `O(d * C_Q.size + d^2)` completely independent of
     the derivative order `r` (`derivWCircuit`, `derivWCircuit_spec`).
   - Proves `exists_simple_root_deriv`: there exists `r ≤ q.natDegree` such that
     `(∂_w^r q)(p) = 0` and `(∂_w^{r+1} q)(p) ≠ 0`.

4. **Base-Point Shift, Strassen Homogenization, & Modified Newton–Hensel Lifting (`Section 4`):**
   - Shifts `z ↦ z + a` so `c := (∂_w Q_r)(p(a), a) ≠ 0`, proves the Cauchy convolution identity
     for `MvPolynomial.homogeneousComponent` (`homogeneousComponent_mul`) and the degree-2
     algebraic Taylor identity (`poly_taylor_order2`).
   - Builds a shared-builder Strassen homogenized circuit evaluator (`emitHomogEmbed`) and iterates
     the modified Newton–Hensel step `y_{t+1} = truncDeg D_p (y_t - c⁻¹ * Q̃(y_t, z))` for
     `t = 0 .. D_p`, avoiding all polynomial division and exponential blowup in `D_p`, yielding an
     exact circuit `C_p : AlgCircuit F ℓ` computing `p` with `C_p.formalDegree ≤ D_p` and explicit
     polynomial size (`hensel_newton_root_circuit`).

5. **Kabanets–Impagliazzo Algebraic Hardness-to-`HSG` Theorems (`Section 5`):**
   - Proves `algNW_vanishing_implies_small_circuit`, `hard_poly_implies_algNW_hsg`, concrete
     instantiation `polyNW_hard_poly_implies_explicitHSG` using `HardnessVsRandomnessNW.polyNWDesign`
     packaging an `ExplicitHSG F`, and an abstract `AlgebraicFactoringBound` interface
     (`algNW_abstract_factoring_hsg`) supporting arbitrary integral domains and positive characteristic.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlgebraicNisanWigdersonHSG

open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.HardnessVsRandomnessNW
open scoped Polynomial

/-! ## Section 1: Algebraic Nisan–Wigderson Generator & Grid-to-Formal Vanishing -/

section AlgNWGenerator

private theorem eval_bind₁ {R : Type} [CommRing R] {σ τ : Type}
    (f : σ → MvPolynomial τ R) (y : τ → R) (P : MvPolynomial σ R) :
    MvPolynomial.eval y (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval y (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih => simp [map_mul, MvPolynomial.bind₁_X_right, ih]

private theorem rename_eq_bind₁ {R : Type} [CommRing R] {σ τ : Type}
    (f : σ → τ) (P : MvPolynomial σ R) :
    MvPolynomial.rename f P = MvPolynomial.bind₁ (fun i => MvPolynomial.X (f i)) P :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => by simp) P

private theorem totalDegree_X_le {R : Type} [CommRing R] {σ : Type} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : (1 : R) = 0
  · have h0 : (MvPolynomial.X i : MvPolynomial σ R) = 0 := by
      rw [← one_mul (MvPolynomial.X i), ← MvPolynomial.C_1, h, MvPolynomial.C_0, zero_mul]
    rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
  · have : Nontrivial R := ⟨⟨1, 0, h⟩⟩
    rw [MvPolynomial.totalDegree_X]

private theorem list_prod_flatMap {S : Type} [CommRing S] {α : Type}
    (xs : List α) (f : α → List S) :
    (xs.flatMap f).prod = (xs.map fun a => (f a).prod).prod := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem finSuccEquiv_C {R : Type} [CommRing R] {ℓ : Nat} (c : R) :
    MvPolynomial.finSuccEquiv R ℓ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  have h := (MvPolynomial.finSuccEquiv R ℓ).commutes c
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using h

/-- Order-preserving coordinate projection `Fin ℓ → Fin d` enumerating the `ℓ` elements of `S i`
for a combinatorial `(ℓ, a)`-design `S`. -/
def designProj {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) (k : Fin ℓ) : Fin d :=
  let xs := finsetElems (S i)
  xs[k.val]'(by dsimp only [xs]; rw [finsetElems_length, hS.1 i]; exact k.isLt)

/-- Every coordinate produced by `designProj hS i` belongs to `S i`. -/
theorem designProj_mem {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) (k : Fin ℓ) :
    designProj hS i k ∈ S i := by
  exact mem_finsetElems.mp (List.getElem_mem _)

/-- `designProj hS i` is injective on `Fin ℓ`. -/
theorem designProj_injective {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) :
    Function.Injective (designProj hS i) := by
  intro k₁ k₂ heq
  have hnd := finsetElems_nodup (S i)
  have h1 : k₁.val < (finsetElems (S i)).length := by
    rw [finsetElems_length, hS.1 i]; exact k₁.isLt
  have h2 : k₂.val < (finsetElems (S i)).length := by
    rw [finsetElems_length, hS.1 i]; exact k₂.isLt
  have hval : k₁.val = k₂.val := (List.Nodup.getElem_inj_iff hnd).mp heq
  exact Fin.ext hval

/-- Membership in `S i` is equivalent to lying in the range of `designProj hS i`. -/
theorem mem_design_iff_exists_proj {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) {u : Fin d} :
    u ∈ S i ↔ ∃ k : Fin ℓ, designProj hS i k = u := by
  constructor
  · intro hu
    have hmem : u ∈ finsetElems (S i) := mem_finsetElems.mpr hu
    obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hmem
    have hlt : idx < ℓ := by rw [finsetElems_length, hS.1 i] at hidx_lt; exact hidx_lt
    exact ⟨⟨idx, hlt⟩, hget⟩
  · rintro ⟨k, rfl⟩
    exact designProj_mem hS i k

/-- Algebraic Nisan–Wigderson generator map `R^d → R^m` induced by design `S` and polynomial `p`. -/
noncomputable def algNWPoint {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (y : Fin d → R) : Fin m → R :=
  fun i => MvPolynomial.eval (fun k => y (designProj hS i k)) p

/-- Formal polynomial substitution `P(p(y|_{S_0}), ..., p(y|_{S_{m-1}}))` in `MvPolynomial (Fin d) R`. -/
noncomputable def algNWSubst {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin d) R :=
  MvPolynomial.bind₁ (fun i => MvPolynomial.rename (designProj hS i) p) P

/-- Pointwise evaluation of `algNWSubst hS p P` at `y` equals evaluating `P` at `algNWPoint hS p y`. -/
theorem eval_algNWSubst {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (P : MvPolynomial (Fin m) R) (y : Fin d → R) :
    MvPolynomial.eval y (algNWSubst hS p P) = MvPolynomial.eval (algNWPoint hS p y) P := by
  unfold algNWSubst algNWPoint
  rw [eval_bind₁]
  congr 2
  funext i
  exact MvPolynomial.eval_rename (designProj hS i) y p

/-- Total-degree bound for general polynomial substitution `MvPolynomial.bind₁`. -/
theorem totalDegree_bind₁_le {R : Type} [CommRing R] {σ τ : Type} [Fintype σ]
    (f : σ → MvPolynomial τ R) (D : Nat) (hf : ∀ i : σ, (f i).totalDegree ≤ D)
    (P : MvPolynomial σ R) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ P.totalDegree * D := by
  have hpow : ∀ (q : MvPolynomial τ R) (k : Nat), (q ^ k).totalDegree ≤ k * q.totalDegree := by
    intro q k
    induction k with
    | zero =>
        simp only [pow_zero, Nat.zero_mul]
        exact le_trans (MvPolynomial.totalDegree_C (1 : R)).le (Nat.zero_le _)
    | succ k ih =>
        rw [pow_succ, Nat.succ_mul]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add ih (le_refl _))
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod_fintype _ _ (by simp)]
  rw [map_prod]
  have h1 : (MvPolynomial.C (P.coeff s) * ∏ i : σ, MvPolynomial.bind₁ f (MvPolynomial.X i ^ s i)).totalDegree
      ≤ (∏ i : σ, MvPolynomial.bind₁ f (MvPolynomial.X i ^ s i)).totalDegree := by
    calc _ ≤ (MvPolynomial.C (P.coeff s)).totalDegree +
              (∏ i : σ, MvPolynomial.bind₁ f (MvPolynomial.X i ^ s i)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ = (∏ i : σ, MvPolynomial.bind₁ f (MvPolynomial.X i ^ s i)).totalDegree := by
            rw [MvPolynomial.totalDegree_C, Nat.zero_add]
  refine le_trans h1 ?_
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ i : σ, (MvPolynomial.bind₁ f (MvPolynomial.X i ^ s i)).totalDegree
      = ∑ i : σ, (f i ^ s i).totalDegree := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_pow, MvPolynomial.bind₁_X_right]
    _ ≤ ∑ i : σ, s i * D := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_trans (hpow (f i) (s i)) (Nat.mul_le_mul_left _ (hf i))
    _ = (∑ i : σ, s i) * D := (Finset.sum_mul Finset.univ (fun i => s i) D).symm
    _ = (s.sum fun _ e => e) * D := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    _ ≤ P.totalDegree * D := by
          exact Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree hs)

/-- Degree bound for `algNWSubst`: `totalDegree (algNWSubst hS p P) ≤ P.totalDegree * p.totalDegree`. -/
theorem totalDegree_algNWSubst_le {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (P : MvPolynomial (Fin m) R) :
    (algNWSubst hS p P).totalDegree ≤ P.totalDegree * p.totalDegree := by
  exact totalDegree_bind₁_le _ p.totalDegree
    (fun i => MvPolynomial.totalDegree_rename_le (designProj hS i) p) P

/-- Algebraic Nisan–Wigderson hitting set `NW_{S, p}(T^d) ⊆ R^m` evaluated on grid `T^d`. -/
noncomputable def algNWHittingSet {R : Type} [CommRing R] [DecidableEq R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (T : Finset R) : Finset (Fin m → R) :=
  (gridPoints d T).image (algNWPoint hS p)

/-- Cardinality of `algNWHittingSet hS p T` is at most `|T|^d`. -/
theorem card_algNWHittingSet_le {R : Type} [CommRing R] [DecidableEq R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (T : Finset R) :
    (algNWHittingSet hS p T).card ≤ T.card ^ d := by
  calc (algNWHittingSet hS p T).card
      ≤ (gridPoints d T).card := Finset.card_image_le
    _ = T.card ^ d := card_gridPoints d T

/-- **Grid-to-Formal Vanishing (`algNW_vanish_grid_implies_formal_zero`):**
If `C : AlgCircuit R m` of formal degree `≤ D_C` vanishes on `algNWHittingSet hS p T` where
`D_C * p.totalDegree < |T|`, then `algNWSubst hS p C.toMvPoly = 0` formally. -/
theorem algNW_vanish_grid_implies_formal_zero {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {m d ℓ a D_C : Nat} {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (C : AlgCircuit R m)
    (hdegC : C.formalDegree ≤ D_C) {T : Finset R} (hT : D_C * p.totalDegree < T.card)
    (hvanish : ∀ pt ∈ algNWHittingSet hS p T, C.eval pt = 0) :
    algNWSubst hS p C.toMvPoly = 0 := by
  by_contra hnz
  have hdeg_sub : (algNWSubst hS p C.toMvPoly).totalDegree ≤ D_C * p.totalDegree := by
    calc (algNWSubst hS p C.toMvPoly).totalDegree
        ≤ C.toMvPoly.totalDegree * p.totalDegree := totalDegree_algNWSubst_le hS p C.toMvPoly
      _ ≤ C.formalDegree * p.totalDegree := Nat.mul_le_mul_right _ C.totalDegree_toMvPoly_le
      _ ≤ D_C * p.totalDegree := Nat.mul_le_mul_right _ hdegC
  obtain ⟨y, hy_mem, hy_ne⟩ := schwartz_zippel_nonzero_point_exists hnz hdeg_sub hT
  rw [eval_algNWSubst, eval_toMvPoly_eq_eval] at hy_ne
  exact hy_ne (hvanish (algNWPoint hS p y) (Finset.mem_image_of_mem _ hy_mem))

end AlgNWGenerator

/-! ## Section 2: Algebraic Hybrid Argument & Explicit Annihilating Circuit `C_Q` -/

section AlgebraicHybrid

/-- Hybrid polynomial `H_k ∈ R[y_0, ..., y_{d-1}, x_0, ..., x_{m-1}]` replacing the first `k`
inputs of `P` with `p(y|_{S_j})` and keeping the remaining `m - k` inputs as fresh `x_j`. -/
noncomputable def hybridPoly {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (P : MvPolynomial (Fin m) R) (k : Nat) :
    MvPolynomial (Fin d ⊕ Fin m) R :=
  MvPolynomial.bind₁
    (fun j : Fin m =>
      if j.val < k then MvPolynomial.rename (Sum.inl ∘ designProj hS j) p
      else MvPolynomial.X (Sum.inr j))
    P

/-- At `k = 0`, `hybridPoly hS p P 0 = MvPolynomial.rename Sum.inr P`. -/
theorem hybridPoly_zero {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (P : MvPolynomial (Fin m) R) :
    hybridPoly hS p P 0 = MvPolynomial.rename Sum.inr P := by
  unfold hybridPoly
  have hfun : (fun j : Fin m =>
      if j.val < 0 then MvPolynomial.rename (Sum.inl ∘ designProj hS j) p
      else MvPolynomial.X (Sum.inr j)) = fun j => MvPolynomial.X (Sum.inr j) := by
    funext j; simp
  rw [hfun]
  exact (rename_eq_bind₁ Sum.inr P).symm

/-- At `k = m`, `hybridPoly hS p P m = MvPolynomial.rename Sum.inl (algNWSubst hS p P)`. -/
theorem hybridPoly_full {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (P : MvPolynomial (Fin m) R) :
    hybridPoly hS p P m = MvPolynomial.rename Sum.inl (algNWSubst hS p P) := by
  unfold hybridPoly algNWSubst
  have hfun : (fun j : Fin m =>
      if j.val < m then MvPolynomial.rename (Sum.inl ∘ designProj hS j) p
      else MvPolynomial.X (Sum.inr j)) =
      fun j => MvPolynomial.rename Sum.inl (MvPolynomial.rename (designProj hS j) p) := by
    funext j
    simp only [j.isLt, ↓reduceIte]
    exact (MvPolynomial.rename_rename (designProj hS j) Sum.inl p).symm
  rw [hfun]
  have hcomp : (MvPolynomial.rename Sum.inl : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d ⊕ Fin m) R).comp
      (MvPolynomial.bind₁ fun j => MvPolynomial.rename (designProj hS j) p) =
      MvPolynomial.bind₁ fun j => MvPolynomial.rename Sum.inl (MvPolynomial.rename (designProj hS j) p) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.bind₁_X_right]
  exact (AlgHom.congr_fun hcomp P).symm

/-- **Algebraic Hybrid Step Existence (`algNW_hybrid_step_exists`):**
If `P ≠ 0` and `algNWSubst hS p P = 0`, there is an index `i : Fin m` where `hybridPoly hS p P i ≠ 0`
and `hybridPoly hS p P (i + 1) = 0`. -/
theorem algNW_hybrid_step_exists {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) {P : MvPolynomial (Fin m) R}
    (hP : P ≠ 0) (hvanish : algNWSubst hS p P = 0) :
    ∃ i : Fin m, hybridPoly hS p P i.val ≠ 0 ∧ hybridPoly hS p P (i.val + 1) = 0 := by
  have h0 : hybridPoly hS p P 0 ≠ 0 := by
    rw [hybridPoly_zero]
    intro hz
    exact hP (MvPolynomial.rename_injective Sum.inr Sum.inr_injective (by simpa using hz))
  have hm : hybridPoly hS p P m = 0 := by
    rw [hybridPoly_full, hvanish, map_zero]
  have hstep : ∀ k : Nat, k ≤ m → hybridPoly hS p P k = 0 →
      ∃ i : Fin m, hybridPoly hS p P i.val ≠ 0 ∧ hybridPoly hS p P (i.val + 1) = 0 := by
    intro k
    induction k with
    | zero => intro _ hz; exact absurd hz h0
    | succ k ih =>
        intro hk hzk
        by_cases hprev : hybridPoly hS p P k = 0
        · exact ih (Nat.le_of_succ_le hk) hprev
        · exact ⟨⟨k, hk⟩, hprev, hzk⟩
  exact hstep m (Nat.le_refl m) hm

/-- Non-vanishing over `Fin d ⊕ Fin m` in characteristic zero, transporting
`schwartz_zippel_charZero_exists` via `finSumFinEquiv`. -/
theorem schwartz_zippel_charZero_sum_exists {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [DecidableEq R] {d m : Nat} {H : MvPolynomial (Fin d ⊕ Fin m) R} (hH : H ≠ 0) :
    ∃ (α_y : Fin d → R) (α_x : Fin m → R), MvPolynomial.eval (Sum.elim α_y α_x) H ≠ 0 := by
  let H' : MvPolynomial (Fin (d + m)) R := MvPolynomial.rename finSumFinEquiv H
  have hH' : H' ≠ 0 := fun hz =>
    hH (MvPolynomial.rename_injective finSumFinEquiv finSumFinEquiv.injective (by simpa [H'] using hz))
  obtain ⟨pt, _, hpt⟩ := schwartz_zippel_charZero_exists hH'
  refine ⟨fun u => pt (finSumFinEquiv (Sum.inl u)), fun j => pt (finSumFinEquiv (Sum.inr j)), ?_⟩
  have heq : Sum.elim (fun u => pt (finSumFinEquiv (Sum.inl u)))
      (fun j => pt (finSumFinEquiv (Sum.inr j))) = pt ∘ finSumFinEquiv := by
    funext s; cases s <;> rfl
  rw [heq, ← MvPolynomial.eval_rename]
  exact hpt

/-- Lookup of the unique index `r : Fin ℓ` with `designProj hS i r = u`, or `none` if `u ∉ S i`. -/
def findProjIndex {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) (u : Fin d) : Option (Fin ℓ) :=
  (List.finRange ℓ).find? fun r => decide (designProj hS i r = u)

/-- If `findProjIndex hS i u = some r`, then `designProj hS i r = u`. -/
theorem findProjIndex_eq_some {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) {u : Fin d} {r : Fin ℓ}
    (h : findProjIndex hS i u = some r) : designProj hS i r = u := by
  have hp := List.find?_some h
  exact of_decide_eq_true hp

/-- `findProjIndex hS i (designProj hS i r) = some r` by injectivity of `designProj hS i`. -/
theorem findProjIndex_designProj {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) (r : Fin ℓ) :
    findProjIndex hS i (designProj hS i r) = some r := by
  cases h : findProjIndex hS i (designProj hS i r) with
  | none =>
      have hnot := List.find?_eq_none.mp h r (List.mem_finRange r)
      simp at hnot
  | some r' =>
      have heq := findProjIndex_eq_some hS i h
      exact congrArg some (designProj_injective hS i heq)

/-- If `findProjIndex hS i u = none`, then `u ∉ S i`. -/
theorem findProjIndex_eq_none {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i : Fin m) {u : Fin d}
    (h : findProjIndex hS i u = none) : u ∉ S i := by
  intro hu
  obtain ⟨r, hr⟩ := (mem_design_iff_exists_proj hS i).mp hu
  have hnot := List.find?_eq_none.mp h r (List.mem_finRange r)
  simp [hr] at hnot

/-- Restricted polynomial `q_j(w, z)` obtained from `p(y|_{S_j})` by fixing every coordinate
`u ∉ S_i` to `α_y u` and mapping every overlap coordinate `u = designProj hS i r ∈ S_i` to
variable `r.succ` in `Fin (ℓ + 1)` (leaving variable `0` for `w`). -/
noncomputable def restrictedCoordPoly {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (α_y : Fin d → R) (i j : Fin m) :
    MvPolynomial (Fin (ℓ + 1)) R :=
  MvPolynomial.bind₁
    (fun k : Fin ℓ =>
      match findProjIndex hS i (designProj hS j k) with
      | some r => MvPolynomial.X r.succ
      | none => MvPolynomial.C (α_y (designProj hS j k)))
    p

/-- Active variable set of `restrictedCoordPoly hS p α_y i j` inside `Fin (ℓ + 1)`. -/
def overlapActiveVars {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) (i j : Fin m) : Finset (Fin (ℓ + 1)) :=
  Finset.univ.filter fun v : Fin (ℓ + 1) =>
    ∃ r : Fin ℓ, v = r.succ ∧ designProj hS i r ∈ S j

/-- The number of active variables of `restrictedCoordPoly hS p α_y i j` for `j ≠ i` is at most `a`. -/
theorem card_overlapActiveVars_le {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) {i j : Fin m} (hij : j ≠ i) :
    (overlapActiveVars hS i j).card ≤ a := by
  let A_ell : Finset (Fin ℓ) := Finset.univ.filter fun r : Fin ℓ => designProj hS i r ∈ S j
  have himg : overlapActiveVars hS i j = A_ell.image Fin.succ := by
    ext v
    simp only [overlapActiveVars, A_ell, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨r, rfl, hr⟩; exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, rfl, hr⟩
  have hsub : A_ell.image (designProj hS i) ⊆ S i ∩ S j := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter] at hr
    exact Finset.mem_inter.mpr ⟨designProj_mem hS i r, hr.2⟩
  calc (overlapActiveVars hS i j).card
      = (A_ell.image Fin.succ).card := by rw [himg]
    _ ≤ A_ell.card := Finset.card_image_le
    _ = (A_ell.image (designProj hS i)).card :=
          (Finset.card_image_of_injective A_ell (designProj_injective hS i)).symm
    _ ≤ (S i ∩ S j).card := Finset.card_le_card hsub
    _ ≤ a := hS.2 i j (Ne.symm hij)

/-- Every monomial in `restrictedCoordPoly hS p α_y i j` has total degree `≤ p.totalDegree` and
only uses variables inside `overlapActiveVars hS i j`. -/
theorem restrictedCoordPoly_deg_and_vars {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (α_y : Fin d → R) (i j : Fin m) :
    (restrictedCoordPoly hS p α_y i j).totalDegree ≤ p.totalDegree ∧
    ∀ s ∈ (restrictedCoordPoly hS p α_y i j).support, ∀ v : Fin (ℓ + 1),
      s v ≠ 0 → v ∈ overlapActiveVars hS i j := by
  let g : Fin ℓ → MvPolynomial (Fin (ℓ + 1)) R := fun k =>
    match findProjIndex hS i (designProj hS j k) with
    | some r => MvPolynomial.X r.succ
    | none => MvPolynomial.C (α_y (designProj hS j k))
  have hg_deg : ∀ k : Fin ℓ, (g k).totalDegree ≤ 1 := by
    intro k
    dsimp only [g]
    cases findProjIndex hS i (designProj hS j k) with
    | none => rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    | some r => exact totalDegree_X_le r.succ
  have hdeg : (restrictedCoordPoly hS p α_y i j).totalDegree ≤ p.totalDegree := by
    simpa [restrictedCoordPoly, Nat.mul_one] using totalDegree_bind₁_le g 1 hg_deg p
  have hvars : ∀ q : MvPolynomial (Fin ℓ) R,
      ∀ s ∈ (MvPolynomial.bind₁ g q).support, ∀ v : Fin (ℓ + 1),
        s v ≠ 0 → v ∈ overlapActiveVars hS i j := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
        intro s hs v hsv
        rw [MvPolynomial.bind₁_C_right] at hs
        have hs0 : s = 0 := by
          by_contra hne
          have hc := MvPolynomial.mem_support_iff.mp hs
          rw [MvPolynomial.coeff_C] at hc
          simp [Ne.symm hne] at hc
        subst hs0
        exact absurd rfl hsv
    | add p₁ p₂ ih₁ ih₂ =>
        intro s hs v hsv
        rw [map_add] at hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
        · exact ih₁ s h1 v hsv
        · exact ih₂ s h2 v hsv
    | mul_X q k ih =>
        intro s hs v hsv
        rw [map_mul, MvPolynomial.bind₁_X_right] at hs
        obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ :=
          Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
        have hsum : a₁ v + a₂ v ≠ 0 := by simpa using hsv
        by_cases ha1v : a₁ v ≠ 0
        · exact ih a₁ ha₁ v ha1v
        · have ha2v : a₂ v ≠ 0 := by omega
          dsimp only [g] at ha₂
          cases hfind : findProjIndex hS i (designProj hS j k) with
          | none =>
              rw [hfind] at ha₂
              have ha20 : a₂ = 0 := by
                by_contra hne
                have hc := MvPolynomial.mem_support_iff.mp ha₂
                rw [MvPolynomial.coeff_C] at hc
                simp [Ne.symm hne] at hc
              subst ha20; exact absurd rfl ha2v
          | some r =>
              rw [hfind] at ha₂
              have hmem := MvPolynomial.mem_support_iff.mp ha₂
              rw [MvPolynomial.coeff_X] at hmem
              have ha2_eq : Finsupp.single r.succ 1 = a₂ := by
                by_contra hne; simp [hne] at hmem
              rw [← ha2_eq] at ha2v
              have hvr : v = r.succ := by
                by_contra hne
                rw [Finsupp.single_eq_of_ne hne] at ha2v
                exact ha2v rfl
              rw [hvr]
              simp only [overlapActiveVars, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨r, rfl, by rw [findProjIndex_eq_some hS i hfind]; exact designProj_mem hS j k⟩
  exact ⟨hdeg, hvars p⟩

/-- Cardinality bound on the monomial support of any polynomial of total degree `≤ D` whose
variables all lie inside a set `A` of cardinality `≤ a`: `q.support.card ≤ (D + 1) ^ a`. -/
theorem card_support_le_of_activeVars {R : Type} [CommRing R] {n D a : Nat}
    {q : MvPolynomial (Fin n) R} {A : Finset (Fin n)}
    (hdeg : q.totalDegree ≤ D) (hA : A.card ≤ a)
    (hvars : ∀ s ∈ q.support, ∀ v : Fin n, s v ≠ 0 → v ∈ A) :
    q.support.card ≤ (D + 1) ^ a := by
  let enc : (Fin n →₀ Nat) → (A → Fin (D + 1)) := fun s v =>
    if h : s v.1 < D + 1 then ⟨s v.1, h⟩ else ⟨0, Nat.succ_pos D⟩
  have hinj : Set.InjOn enc (q.support : Set (Fin n →₀ Nat)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    ext v
    by_cases hv : v ∈ A
    · have h1 : s₁ v < D + 1 := by
        have hle : s₁ v ≤ s₁.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have htd : s₁.sum (fun _ e => e) ≤ D := le_trans (MvPolynomial.le_totalDegree hs₁) hdeg
        omega
      have h2 : s₂ v < D + 1 := by
        have hle : s₂ v ≤ s₂.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have htd : s₂.sum (fun _ e => e) ≤ D := le_trans (MvPolynomial.le_totalDegree hs₂) hdeg
        omega
      have hv_eq := congrArg Fin.val (congrFun heq ⟨v, hv⟩)
      simp only [enc, h1, h2, ↓reduceDIte] at hv_eq
      exact hv_eq
    · have h10 : s₁ v = 0 := by
        by_contra hnz; exact hv (hvars s₁ hs₁ v hnz)
      have h20 : s₂ v = 0 := by
        by_contra hnz; exact hv (hvars s₂ hs₂ v hnz)
      rw [h10, h20]
  calc q.support.card
      = (q.support.image enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (A → Fin (D + 1))).card := Finset.card_le_univ _
    _ = (D + 1) ^ A.card := by simp
    _ ≤ (D + 1) ^ a := Nat.pow_le_pow_right (Nat.succ_pos D) hA

/-! ### Explicit Monomial-Sum Circuit Compiler for Sparse Polynomials -/

private def emitVarList {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List (Fin n) → AlgBuilder R n × List Nat
  | [] => (b, [])
  | v :: vs =>
      let s1 := b.emitVar v
      let s2 := emitVarList s1.1 vs
      (s2.1, s1.2 :: s2.2)

private theorem emitVarList_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (vs : List (Fin n)) (b : AlgBuilder R n),
      let res := emitVarList b vs
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + vs.length ∧
      res.2.length = vs.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      res.2.map (res.1.evalWire ι x) = vs.map x ∧
      (∀ w ∈ res.2, res.1.wireDeg w = 1)
  | [], b => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, rfl, ?_⟩
      · intro _ h; simp [emitVarList] at h
      · intro _ h; simp [emitVarList] at h
  | v :: vs, b => by
      have hv := b.emitVar_spec v ι x
      have hih := emitVarList_spec ι x vs (b.emitVar v).1
      dsimp only [emitVarList]
      refine ⟨hv.1.trans hih.1, by rw [hih.2.1, hv.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le hv.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq hv.2.2.1, hv.2.2.2.1, hih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq hv.2.2.1, hv.2.2.2.2]
        · exact hih.2.2.2.2.2 w hw'

/-- Variable multiset of a monomial `s : Fin n →₀ Nat` expanded as a list of length `s.sum`. -/
def monomialVarList {n : Nat} (s : Fin n →₀ Nat) : List (Fin n) :=
  (List.finRange n).flatMap fun v => List.replicate (s v) v

/-- Length of `monomialVarList s` equals the total degree `s.sum (fun _ e => e)`. -/
theorem monomialVarList_length {n : Nat} (s : Fin n →₀ Nat) :
    (monomialVarList s).length = s.sum (fun _ e => e) := by
  unfold monomialVarList
  rw [List.length_flatMap]
  have h1 : ((List.finRange n).map fun v => (List.replicate (s v) v).length).sum =
      ∑ v : Fin n, s v := by
    simp only [List.length_replicate]
    rw [← Fin.sum_univ_def]
  rw [h1, Finsupp.sum_fintype _ _ (fun _ => rfl)]

/-- Product of `x` along `monomialVarList s` equals `s.prod (fun v e => x v ^ e)`. -/
theorem prod_map_monomialVarList {S : Type} [CommRing S] {n : Nat}
    (x : Fin n → S) (s : Fin n →₀ Nat) :
    ((monomialVarList s).map x).prod = s.prod (fun v e => x v ^ e) := by
  unfold monomialVarList
  rw [List.map_flatMap, list_prod_flatMap]
  have h1 : ((List.finRange n).map fun v => ((List.replicate (s v) v).map x).prod).prod =
      ∏ v : Fin n, x v ^ s v := by
    have hrep : ∀ v : Fin n, ((List.replicate (s v) v).map x).prod = x v ^ s v := fun v => by
      rw [List.map_replicate, List.prod_replicate]
    simp only [hrep]
    rw [← Fin.prod_univ_def]
  rw [h1, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- Emit a single monomial `c * ∏ v, X_v^(s v)` onto a seeded `AlgBuilder R n`. -/
def emitMonomial {R : Type} {n : Nat} (b : AlgBuilder R n) (c : R) (s : Fin n →₀ Nat) :
    AlgBuilder R n × Nat :=
  let s1 := emitVarList b (monomialVarList s)
  let s2 := s1.1.emitProd s1.2
  let s3 := s2.1.emitConst c
  s3.1.emitMul s3.2 s2.2

/-- Exact specification of `emitMonomial`. -/
theorem emitMonomial_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) (c : R) (s : Fin n →₀ Nat)
    (ι : R →+* S) (x : Fin n → S) :
    let res := emitMonomial b c s
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + 2 * (s.sum fun _ e => e) + 2 ∧
    res.2 < res.1.gates.length ∧
    res.1.evalWire ι x res.2 = ι c * s.prod (fun v e => x v ^ e) ∧
    res.1.wireDeg res.2 ≤ s.sum (fun _ e => e) := by
  dsimp only [emitMonomial]
  have h1 := emitVarList_spec ι x (monomialVarList s) b
  set s1 := emitVarList b (monomialVarList s)
  have hs1 : s1.1.Seeded := hs.mono h1.1
  have h2 := AlgBuilder.emitProd_spec s1.2 hs1 h1.2.2.2.1 ι x
  set s2 := s1.1.emitProd s1.2
  have h3 := s2.1.emitConst_spec c ι x
  set s3 := s2.1.emitConst c
  have h4 := s3.1.emitMul_spec s3.2 s2.2 ι x
  have hlen : (monomialVarList s).length = s.sum (fun _ e => e) := monomialVarList_length s
  refine ⟨h1.1.trans (h2.1.trans (h3.1.trans h4.1)), ?_, h4.2.2.1, ?_, ?_⟩
  · rw [h4.2.1, h3.2.1, h2.2.1, h1.2.1, h1.2.2.1, hlen]; omega
  · rw [h4.2.2.2.1, h3.2.2.2.1, h3.1.evalWire_eq h2.2.2.1, h2.2.2.2.1, h1.2.2.2.2.1,
      prod_map_monomialVarList]
  · rw [h4.2.2.2.2, h3.2.2.2.2, h3.1.wireDeg_eq h2.2.2.1, Nat.zero_add]
    have hdeg2 := h2.2.2.2.2 1 (fun w hw => le_of_eq (h1.2.2.2.2.2 w hw))
    rw [h1.2.2.1, hlen, Nat.mul_one] at hdeg2
    exact hdeg2

private def emitMonomialList {R : Type} {n : Nat} (b : AlgBuilder R n)
    (coeffFn : (Fin n →₀ Nat) → R) : List (Fin n →₀ Nat) → AlgBuilder R n × List Nat
  | [] => (b, [])
  | s :: ss =>
      let st := emitMonomial b (coeffFn s) s
      let rest := emitMonomialList st.1 coeffFn ss
      (rest.1, st.2 :: rest.2)

private theorem emitMonomialList_spec {R S : Type} [CommRing R] [CommRing S] {n D : Nat}
    (coeffFn : (Fin n →₀ Nat) → R) (ι : R →+* S) (x : Fin n → S) :
    ∀ (ss : List (Fin n →₀ Nat)) {b : AlgBuilder R n}, b.Seeded →
      (∀ s ∈ ss, (s.sum fun _ e => e) ≤ D) →
      let res := emitMonomialList b coeffFn ss
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + ss.length * (2 * D + 2) ∧
      res.2.length = ss.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (res.2.map (res.1.evalWire ι x)).sum =
        (ss.map fun s => ι (coeffFn s) * s.prod (fun v e => x v ^ e)).sum ∧
      (∀ w ∈ res.2, res.1.wireDeg w ≤ D)
  | [], b, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitMonomialList], rfl, ?_, rfl, ?_⟩
      · intro _ h; simp [emitMonomialList] at h
      · intro _ h; simp [emitMonomialList] at h
  | s :: ss, b, hs, hD => by
      have hm := emitMonomial_spec hs (coeffFn s) s ι x
      set st := emitMonomial b (coeffFn s) s
      have hih := emitMonomialList_spec coeffFn ι x ss (hs.mono hm.1)
        (fun t ht => hD t (List.mem_cons_of_mem s ht))
      have hsD : (s.sum fun _ e => e) ≤ D := hD s List.mem_cons_self
      have hdef : emitMonomialList b coeffFn (s :: ss) =
          ((emitMonomialList st.1 coeffFn ss).1, st.2 :: (emitMonomialList st.1 coeffFn ss).2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hm.1.trans hih.1, ?_, by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · have h1 : st.1.gates.length = b.gates.length + 2 * (s.sum fun _ e => e) + 2 := hm.2.1
        have h2 : (emitMonomialList st.1 coeffFn ss).1.gates.length ≤
            st.1.gates.length + ss.length * (2 * D + 2) := hih.2.1
        have h3 : 2 * (s.sum fun _ e => e) ≤ 2 * D := by omega
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le hm.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons, List.sum_cons]
        rw [hih.1.evalWire_eq hm.2.2.1, hm.2.2.2.1, hih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq hm.2.2.1]; exact le_trans hm.2.2.2.2 hsD
        · exact hih.2.2.2.2.2 w hw'

/-- Compile an arbitrary multivariate polynomial `q : MvPolynomial (Fin n) R` into a seeded
`AlgBuilder R n` by emitting and summing all monomials in `q.support`. -/
noncomputable def emitSparsePoly {R : Type} [CommRing R] {n : Nat}
    (b : AlgBuilder R n) (q : MvPolynomial (Fin n) R) : AlgBuilder R n × Nat :=
  let s1 := emitMonomialList b (fun s => q.coeff s) q.support.toList
  s1.1.emitSum s1.2

/-- Exact semantics, size, and degree specification of `emitSparsePoly`. -/
theorem emitSparsePoly_spec {R S : Type} [CommRing R] [CommRing S] {n D : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) (q : MvPolynomial (Fin n) R) (hD : q.totalDegree ≤ D)
    (ι : R →+* S) (x : Fin n → S) :
    let res := emitSparsePoly b q
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + q.support.card * (2 * D + 3) ∧
    res.2 < res.1.gates.length ∧
    res.1.evalWire ι x res.2 = MvPolynomial.eval₂ ι x q ∧
    res.1.wireDeg res.2 ≤ D := by
  dsimp only [emitSparsePoly]
  have hmemD : ∀ s ∈ q.support.toList, (s.sum fun _ e => e) ≤ D := fun s hs_mem =>
    le_trans (MvPolynomial.le_totalDegree (Finset.mem_toList.mp hs_mem)) hD
  have h1 := emitMonomialList_spec (D := D) (fun s => q.coeff s) ι x q.support.toList hs hmemD
  set s1 := emitMonomialList b (fun s => q.coeff s) q.support.toList
  have h2 := AlgBuilder.emitSum_spec s1.2 (hs.mono h1.1) h1.2.2.2.1 ι x
  have hlen : q.support.toList.length = q.support.card := Finset.length_toList q.support
  refine ⟨h1.1.trans h2.1, ?_, h2.2.2.1, ?_, h2.2.2.2.2 D h1.2.2.2.2.2⟩
  · have ha := h1.2.1; have hb := h2.2.1; have hc := h1.2.2.1
    rw [hlen] at ha
    rw [hb, hc, hlen]
    have : q.support.card * (2 * D + 3) = q.support.card * (2 * D + 2) + q.support.card := by ring
    omega
  · rw [h2.2.2.2.1, h1.2.2.2.2.1]
    have hsum : (q.support.toList.map fun s => ι (q.coeff s) * s.prod fun v e => x v ^ e).sum =
        ∑ s ∈ q.support, ι (q.coeff s) * s.prod (fun v e => x v ^ e) := by
      change (q.support.toList.map fun s => ι (q.coeff s) * s.prod fun v e => x v ^ e).sum =
        (q.support.val.map fun s => ι (q.coeff s) * s.prod fun v e => x v ^ e).sum
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rw [hsum, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-! ### Explicit Annihilating Circuit `C_Q` from the Algebraic Hybrid Argument -/

private noncomputable def emitHybridStep {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S) (p : MvPolynomial (Fin ℓ) R)
    (α_y : Fin d → R) (α_x : Fin m → R) (i j : Fin m) (wWire : Nat)
    (b : AlgBuilder R (ℓ + 1)) : AlgBuilder R (ℓ + 1) × Nat :=
  if j.val < i.val then emitSparsePoly b (restrictedCoordPoly hS p α_y i j)
  else if j.val = i.val then (b, wWire)
  else b.emitConst (α_x j)

private noncomputable def emitHybridInputs {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S) (p : MvPolynomial (Fin ℓ) R)
    (α_y : Fin d → R) (α_x : Fin m → R) (i : Fin m) (wWire : Nat)
    (b : AlgBuilder R (ℓ + 1)) : List (Fin m) → AlgBuilder R (ℓ + 1) × List Nat
  | [] => (b, [])
  | j :: js =>
      let st := emitHybridStep hS p α_y α_x i j wWire b
      let rest := emitHybridInputs hS p α_y α_x i wWire st.1 js
      (rest.1, st.2 :: rest.2)

private theorem emitHybridInputs_spec {R : Type} [CommRing R] {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R) (α_y : Fin d → R) (α_x : Fin m → R) (i : Fin m)
    (wWire : Nat) :
    ∀ (js : List (Fin m)) {b : AlgBuilder R (ℓ + 1)}, b.Seeded →
      wWire < b.gates.length → b.evalWire MvPolynomial.C MvPolynomial.X wWire = MvPolynomial.X 0 →
      b.wireDeg wWire ≤ 1 →
      let res := emitHybridInputs hS p α_y α_x i wWire b js
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤
        b.gates.length + js.length * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) ∧
      res.2.length = js.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ idx (hidx : idx < js.length),
        let j := js[idx]'hidx
        let w := res.2.getD idx 0
        res.1.evalWire MvPolynomial.C MvPolynomial.X w =
          (if j.val < i.val then restrictedCoordPoly hS p α_y i j
           else if j.val = i.val then MvPolynomial.X 0
           else MvPolynomial.C (α_x j)) ∧
        res.1.wireDeg w ≤ max 1 p.totalDegree)
  | [], b, _, _, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitHybridInputs], rfl, ?_, ?_⟩
      · intro _ h; simp [emitHybridInputs] at h
      · intro idx hidx; cases hidx
  | j :: js, b, hs, hw_lt, hw_val, hw_deg => by
      set Bstep := (p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1
      set st := emitHybridStep hS p α_y α_x i j wWire b
      have hst : b.IsPrefix st.1 ∧
          st.1.gates.length ≤ b.gates.length + Bstep ∧
          st.2 < st.1.gates.length ∧
          st.1.evalWire MvPolynomial.C MvPolynomial.X st.2 =
            (if j.val < i.val then restrictedCoordPoly hS p α_y i j
             else if j.val = i.val then MvPolynomial.X 0
             else MvPolynomial.C (α_x j)) ∧
          st.1.wireDeg st.2 ≤ max 1 p.totalDegree := by
        dsimp only [st, emitHybridStep]
        split_ifs with hlt heq
        · have hij : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          set qj := restrictedCoordPoly hS p α_y i j
          have hdv := restrictedCoordPoly_deg_and_vars hS p α_y i j
          have hcard : qj.support.card ≤ (p.totalDegree + 1) ^ a :=
            card_support_le_of_activeVars hdv.1 (card_overlapActiveVars_le hS hij) hdv.2
          have hsp := emitSparsePoly_spec hs qj hdv.1 MvPolynomial.C MvPolynomial.X
          refine ⟨hsp.1, ?_, hsp.2.2.1, ?_, le_trans hsp.2.2.2.2 (le_max_right _ _)⟩
          · have h1 : (emitSparsePoly b qj).1.gates.length ≤
                b.gates.length + qj.support.card * (2 * p.totalDegree + 3) := hsp.2.1
            have h2 : qj.support.card * (2 * p.totalDegree + 3) ≤
                (p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) :=
              Nat.mul_le_mul_right (2 * p.totalDegree + 3) hcard
            dsimp only [Bstep]; omega
          · rw [hsp.2.2.2.1]
            have hid : ∀ P : MvPolynomial (Fin (ℓ + 1)) R,
                MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X P = P := fun P => by
              induction P using MvPolynomial.induction_on with
              | C _ => simp
              | add _ _ ih1 ih2 => simp [MvPolynomial.eval₂_add, ih1, ih2]
              | mul_X _ _ ih => simp [MvPolynomial.eval₂_mul, ih]
            exact hid qj
        · refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, hw_lt, hw_val,
            le_trans hw_deg (le_max_left _ _)⟩
        · have hc := b.emitConst_spec (α_x j) MvPolynomial.C MvPolynomial.X
          refine ⟨hc.1, by rw [hc.2.1]; dsimp only [Bstep]; omega, hc.2.2.1, hc.2.2.2.1,
            by rw [hc.2.2.2.2]; exact Nat.zero_le _⟩
      have hih := emitHybridInputs_spec hS p α_y α_x i wWire js (hs.mono hst.1)
        (Nat.lt_of_lt_of_le hw_lt hst.1.length_le)
        (by rw [hst.1.evalWire_eq hw_lt]; exact hw_val)
        (by rw [hst.1.wireDeg_eq hw_lt]; exact hw_deg)
      have hdef : emitHybridInputs hS p α_y α_x i wWire b (j :: js) =
          ((emitHybridInputs hS p α_y α_x i wWire st.1 js).1,
            st.2 :: (emitHybridInputs hS p α_y α_x i wWire st.1 js).2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hst.1.trans hih.1, ?_, by simp [hih.2.2.1], ?_, ?_⟩
      · have h1 : st.1.gates.length ≤ b.gates.length + Bstep := hst.2.1
        have h2 : (emitHybridInputs hS p α_y α_x i wWire st.1 js).1.gates.length ≤
            st.1.gates.length + js.length * Bstep := hih.2.1
        simp only [List.length_cons, Nat.succ_mul]
        dsimp only [Bstep] at h1 h2 ⊢; omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le hst.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            refine ⟨?_, ?_⟩
            · rw [hih.1.evalWire_eq hst.2.2.1]; exact hst.2.2.2.1
            · rw [hih.1.wireDeg_eq hst.2.2.1]; exact hst.2.2.2.2
        | succ k =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            exact hih.2.2.2.2 k (Nat.lt_of_succ_lt_succ hidx)

/-- **Constructive Algebraic Hybrid Annihilator (`algNW_hybrid_witness_circuit`):**
Over any characteristic-zero integral domain `F`, if `C : AlgCircuit F m` is nonzero
(`C.toMvPoly ≠ 0`) yet `algNWSubst hS p C.toMvPoly = 0`, then there exists an explicit circuit
`C_Q : AlgCircuit F (ℓ + 1)` (variable `0` is `w`, variables `1 .. ℓ` are `z`) such that:
1. `C_Q.toMvPoly ≠ 0`,
2. `(MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval p = 0`,
3. `C_Q.numGates ≤ C.numGates + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 4`,
4. `C_Q.formalDegree ≤ C.formalDegree * max 1 p.totalDegree`. -/
theorem algNW_hybrid_witness_circuit {F : Type} [CommRing F] [IsDomain F] [CharZero F]
    [DecidableEq F] {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) F) (C : AlgCircuit F m)
    (hC_nz : C.toMvPoly ≠ 0) (hvanish : algNWSubst hS p C.toMvPoly = 0) :
    ∃ C_Q : AlgCircuit F (ℓ + 1),
      C_Q.toMvPoly ≠ 0 ∧
      (MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval p = 0 ∧
      C_Q.numGates ≤ C.numGates + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 4 ∧
      C_Q.formalDegree ≤ C.formalDegree * max 1 p.totalDegree := by
  obtain ⟨i, hi_nz, hi_zero⟩ := algNW_hybrid_step_exists hS p hC_nz hvanish
  obtain ⟨α_y, α_x, hα_nz⟩ := schwartz_zippel_charZero_sum_exists hi_nz
  let b0 := AlgBuilder.init F (ℓ + 1)
  have hinit := AlgBuilder.init_seeded F (ℓ + 1)
  let sw := b0.emitVar 0
  have hsw := b0.emitVar_spec 0 MvPolynomial.C MvPolynomial.X
  let sIn := emitHybridInputs hS p α_y α_x i sw.2 sw.1 (List.finRange m)
  have hsIn := emitHybridInputs_spec hS p α_y α_x i sw.2 (List.finRange m)
    (hinit.1.mono hsw.1) hsw.2.2.1 hsw.2.2.2.1 (le_of_eq hsw.2.2.2.2)
  let varWires : Fin m → Nat := fun j => sIn.2.getD j.val 0
  have hvarWires_eq : ∀ j : Fin m,
      varWires j = sIn.2[j.val]'(by rw [hsIn.2.2.1, List.length_finRange]; exact j.isLt) := fun j => by
    have hlt : j.val < sIn.2.length := by rw [hsIn.2.2.1, List.length_finRange]; exact j.isLt
    simp only [varWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hvar_lt : ∀ j : Fin m, varWires j < sIn.1.gates.length := fun j => by
    rw [hvarWires_eq j]
    exact hsIn.2.2.2.1 _ (List.getElem_mem _)
  let sOut := sIn.1.embedCircuit C varWires
  have hsOut := AlgBuilder.embedCircuit_spec ((hinit.1.mono hsw.1).mono hsIn.1)
    C varWires hvar_lt MvPolynomial.C MvPolynomial.X
  let C_Q : AlgCircuit F (ℓ + 1) := sOut.1.toCircuit sOut.2
  have hvar_eval : ∀ j : Fin m,
      sIn.1.evalWire MvPolynomial.C MvPolynomial.X (varWires j) =
        (if j.val < i.val then restrictedCoordPoly hS p α_y i j
         else if j.val = i.val then MvPolynomial.X 0
         else MvPolynomial.C (α_x j)) := fun j => by
    have hj := (hsIn.2.2.2.2 j.val (by rw [List.length_finRange]; exact j.isLt)).1
    simpa [varWires, List.getElem_finRange] using hj
  have hvar_deg : ∀ j : Fin m, sIn.1.wireDeg (varWires j) ≤ max 1 p.totalDegree := fun j => by
    exact (hsIn.2.2.2.2 j.val (by rw [List.length_finRange]; exact j.isLt)).2
  have hCQ_poly : C_Q.toMvPoly = MvPolynomial.bind₁
      (fun j : Fin m =>
        if j.val < i.val then restrictedCoordPoly hS p α_y i j
        else if j.val = i.val then MvPolynomial.X 0
        else MvPolynomial.C (α_x j)) C.toMvPoly := by
    change (sOut.1.toCircuit sOut.2).evalHom MvPolynomial.C MvPolynomial.X = _
    rw [AlgBuilder.evalHom_toCircuit, hsOut.2.2.2.1, ← C.eval₂Hom_toMvPoly]
    change MvPolynomial.bind₁ _ C.toMvPoly = _
    rw [show (fun v => sIn.1.evalWire MvPolynomial.C MvPolynomial.X (varWires v)) =
      (fun j : Fin m =>
        if j.val < i.val then restrictedCoordPoly hS p α_y i j
        else if j.val = i.val then MvPolynomial.X 0
        else MvPolynomial.C (α_x j)) from funext hvar_eval]
  -- (1) Non-vanishing of `C_Q.toMvPoly` via evaluation at `(α_x i, α_y ∘ designProj hS i)`.
  have hCQ_nz : C_Q.toMvPoly ≠ 0 := by
    intro h0
    apply hα_nz
    let pt : Fin (ℓ + 1) → F := Fin.cons (α_x i) (fun r => α_y (designProj hS i r))
    have hev0 : MvPolynomial.eval pt C_Q.toMvPoly = 0 := by rw [h0, map_zero]
    rw [hCQ_poly, eval_bind₁] at hev0
    have hEq : MvPolynomial.eval (Sum.elim α_y α_x) (hybridPoly hS p C.toMvPoly i.val) =
        MvPolynomial.eval
          (fun j : Fin m => MvPolynomial.eval pt
            (if j.val < i.val then restrictedCoordPoly hS p α_y i j
             else if j.val = i.val then MvPolynomial.X 0
             else MvPolynomial.C (α_x j))) C.toMvPoly := by
      unfold hybridPoly
      rw [eval_bind₁]
      congr 2
      funext j
      split_ifs with hlt heq
      · rw [MvPolynomial.eval_rename]
        unfold restrictedCoordPoly
        rw [eval_bind₁]
        congr 2; funext k
        cases hfind : findProjIndex hS i (designProj hS j k) with
        | none => simp [MvPolynomial.eval_C]
        | some r =>
            simp only [MvPolynomial.eval_X, pt, Fin.cons_succ, Function.comp_apply,
              Sum.elim_inl]
            rw [findProjIndex_eq_some hS i hfind]
      · have hji : j = i := Fin.ext heq
        subst hji
        simp [pt]
      · simp
    rw [hEq]; exact hev0
  -- (2) Annihilation `(finSuccEquiv F ℓ C_Q.toMvPoly).eval p = 0` from `hybridPoly ... (i + 1) = 0`.
  have hCQ_root : (MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval p = 0 := by
    let φ : MvPolynomial (Fin (ℓ + 1)) F →ₐ[F] MvPolynomial (Fin ℓ) F :=
      MvPolynomial.bind₁ (Fin.cons p MvPolynomial.X)
    have hfin : (MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval p = φ C_Q.toMvPoly := by
      have haux : ∀ Q : MvPolynomial (Fin (ℓ + 1)) F,
          (MvPolynomial.finSuccEquiv F ℓ Q).eval p = φ Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp [φ, finSuccEquiv_C]
        | add q₁ q₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
        | mul_X q v ih =>
            rw [map_mul, Polynomial.eval_mul, map_mul, ih]
            refine congrArg (φ q * ·) ?_
            refine Fin.cases ?_ (fun k => ?_) v
            · simp [φ, MvPolynomial.finSuccEquiv_X_zero]
            · simp [φ, MvPolynomial.finSuccEquiv_X_succ]
      exact haux C_Q.toMvPoly
    rw [hfin]
    let ψ : MvPolynomial (Fin d ⊕ Fin m) F →ₐ[F] MvPolynomial (Fin ℓ) F :=
      MvPolynomial.bind₁ (Sum.elim
        (fun u : Fin d =>
          match findProjIndex hS i u with
          | some r => MvPolynomial.X r
          | none => MvPolynomial.C (α_y u))
        (fun j : Fin m => MvPolynomial.C (α_x j)))
    have hcomp_eq : φ C_Q.toMvPoly = ψ (hybridPoly hS p C.toMvPoly (i.val + 1)) := by
      rw [hCQ_poly]
      unfold hybridPoly φ ψ
      have hbind : ∀ (g₁ : Fin m → MvPolynomial (Fin (ℓ + 1)) F)
          (g₂ : Fin m → MvPolynomial (Fin d ⊕ Fin m) F),
          (∀ j : Fin m, MvPolynomial.bind₁ (Fin.cons p MvPolynomial.X) (g₁ j) =
            MvPolynomial.bind₁ (Sum.elim
              (fun u => match findProjIndex hS i u with
                | some r => MvPolynomial.X r
                | none => MvPolynomial.C (α_y u))
              (fun j => MvPolynomial.C (α_x j))) (g₂ j)) →
          MvPolynomial.bind₁ (Fin.cons p MvPolynomial.X) (MvPolynomial.bind₁ g₁ C.toMvPoly) =
          MvPolynomial.bind₁ (Sum.elim
              (fun u => match findProjIndex hS i u with
                | some r => MvPolynomial.X r
                | none => MvPolynomial.C (α_y u))
              (fun j => MvPolynomial.C (α_x j))) (MvPolynomial.bind₁ g₂ C.toMvPoly) := by
        intro g₁ g₂ hg
        have heq : (MvPolynomial.bind₁ (Fin.cons p MvPolynomial.X)).comp (MvPolynomial.bind₁ g₁) =
            (MvPolynomial.bind₁ (Sum.elim
              (fun u => match findProjIndex hS i u with
                | some r => MvPolynomial.X r
                | none => MvPolynomial.C (α_y u))
              (fun j => MvPolynomial.C (α_x j)))).comp (MvPolynomial.bind₁ g₂) := by
          apply MvPolynomial.algHom_ext
          intro j
          simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.bind₁_X_right]
          exact hg j
        exact AlgHom.congr_fun heq C.toMvPoly
      apply hbind
      intro j
      by_cases hlt : j.val < i.val
      · have hlt' : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt', ↓reduceIte]
        unfold restrictedCoordPoly
        have heq1 : (MvPolynomial.bind₁ (Fin.cons p MvPolynomial.X)).comp
            (MvPolynomial.bind₁ fun k : Fin ℓ =>
              match findProjIndex hS i (designProj hS j k) with
              | some r => MvPolynomial.X r.succ
              | none => MvPolynomial.C (α_y (designProj hS j k))) =
            (MvPolynomial.bind₁ (Sum.elim
              (fun u => match findProjIndex hS i u with
                | some r => MvPolynomial.X r
                | none => MvPolynomial.C (α_y u))
              (fun j => MvPolynomial.C (α_x j)))).comp
            (MvPolynomial.rename (Sum.inl ∘ designProj hS j)) := by
          apply MvPolynomial.algHom_ext
          intro k
          simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.bind₁_X_right,
            MvPolynomial.rename_X, Sum.elim_inl]
          cases findProjIndex hS i (designProj hS j k) with
          | none => simp [MvPolynomial.bind₁_C_right]
          | some r => simp [MvPolynomial.bind₁_X_right]
        exact AlgHom.congr_fun heq1 p
      · by_cases heq : j.val = i.val
        · have hlt' : j.val < i.val + 1 := by omega
          have hji : j = i := Fin.ext heq
          subst hji
          simp only [hlt, heq, hlt', ↓reduceIte, MvPolynomial.bind₁_X_right, Fin.cons_zero]
          have hid : (MvPolynomial.bind₁ (Sum.elim
              (fun u => match findProjIndex hS j u with
                | some r => MvPolynomial.X r
                | none => MvPolynomial.C (α_y u))
              (fun k => MvPolynomial.C (α_x k)))).comp
              (MvPolynomial.rename (Sum.inl ∘ designProj hS j)) = AlgHom.id F _ := by
            apply MvPolynomial.algHom_ext
            intro k
            simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.rename_X,
              MvPolynomial.bind₁_X_right, Sum.elim_inl, findProjIndex_designProj, AlgHom.id_apply]
          exact (AlgHom.congr_fun hid p).symm
        · have hnot : ¬ j.val < i.val + 1 := by omega
          simp only [hlt, heq, hnot, ↓reduceIte, MvPolynomial.bind₁_C_right,
            MvPolynomial.bind₁_X_right, Sum.elim_inr]
    rw [hcomp_eq, hi_zero, map_zero]
  refine ⟨C_Q, hCQ_nz, hCQ_root, ?_, ?_⟩
  · change sOut.1.gates.length ≤ _
    rw [hsOut.2.1]
    have h1 := hsIn.2.1
    rw [List.length_finRange] at h1
    have h2 := hsw.2.1
    have h3 : b0.gates.length = 3 := hinit.2
    omega
  · change sOut.1.wireDeg sOut.2 ≤ _
    exact hsOut.2.2.2.2 (max 1 p.totalDegree) hvar_deg

end AlgebraicHybrid

/-! ## Section 3: Polynomial-Size Iterated `w`-Derivative Circuit via Lagrange Interpolation -/

section LagrangeDerivativeCircuit

/-- Canonical characteristic-zero interpolation nodes `0, 1, ..., d : F`. -/
def natNodes (F : Type) [CommRing F] (d : Nat) (j : Fin (d + 1)) : F :=
  (j.val : F)

/-- `natNodes F d` is injective in characteristic zero. -/
theorem natNodes_injective (F : Type) [CommRing F] [CharZero F] (d : Nat) :
    Function.Injective (natNodes F d) := by
  intro j₁ j₂ heq
  exact Fin.ext (Nat.cast_injective heq)

/-- **Univariate Lagrange Representation over `MvPolynomial (Fin ℓ) F`:**
Any `q : Polynomial (MvPolynomial (Fin ℓ) F)` of `natDegree ≤ d` equals
`∑ j : Fin (d + 1), C (q.eval (C (j : F))) * (Lagrange.basis univ (natNodes F d) j).map C`. -/
theorem poly_eq_lagrange_sum_mvPoly {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ d : Nat} (q : Polynomial (MvPolynomial (Fin ℓ) F)) (hdeg : q.natDegree ≤ d) :
    q = ∑ j : Fin (d + 1),
      Polynomial.C (q.eval (MvPolynomial.C (natNodes F d j))) *
        (Lagrange.basis Finset.univ (natNodes F d) j).map MvPolynomial.C := by
  let rhs : Polynomial (MvPolynomial (Fin ℓ) F) :=
    ∑ j : Fin (d + 1),
      Polynomial.C (q.eval (MvPolynomial.C (natNodes F d j))) *
        (Lagrange.basis Finset.univ (natNodes F d) j).map MvPolynomial.C
  have hinj : Set.InjOn (natNodes F d) (Finset.univ : Finset (Fin (d + 1))) :=
    (natNodes_injective F d).injOn
  have hbasis_deg : ∀ j : Fin (d + 1),
      (Lagrange.basis Finset.univ (natNodes F d) j).natDegree ≤ d := fun j => by
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j)]
    simp
  have hrhs_deg : rhs.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans Polynomial.natDegree_map_le (hbasis_deg j))
  have hdiff_deg : (rhs - q).natDegree ≤ d := by
    rw [sub_eq_add_neg]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hrhs_deg (by simpa using hdeg))
  have heval_eq : ∀ k : Fin (d + 1), (rhs - q).eval (MvPolynomial.C (natNodes F d k)) = 0 := by
    intro k
    rw [Polynomial.eval_sub, sub_eq_zero]
    dsimp only [rhs]
    rw [Polynomial.eval_finsetSum]
    have hterm : ∀ j : Fin (d + 1),
        (Polynomial.C (q.eval (MvPolynomial.C (natNodes F d j))) *
          (Lagrange.basis Finset.univ (natNodes F d) j).map MvPolynomial.C).eval
            (MvPolynomial.C (natNodes F d k)) =
        if j = k then q.eval (MvPolynomial.C (natNodes F d k)) else 0 := fun j => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
      have hev : Polynomial.eval₂ (MvPolynomial.C (σ := Fin ℓ))
          (MvPolynomial.C (σ := Fin ℓ) (natNodes F d k))
          (Lagrange.basis Finset.univ (natNodes F d) j) =
          MvPolynomial.C (σ := Fin ℓ)
            ((Lagrange.basis Finset.univ (natNodes F d) j).eval (natNodes F d k)) :=
        (Polynomial.hom_eval₂ (Lagrange.basis Finset.univ (natNodes F d) j)
          (RingHom.id F) (MvPolynomial.C (σ := Fin ℓ)) (natNodes F d k)).symm
      rw [hev]
      by_cases hjk : j = k
      · subst hjk
        simp [Lagrange.eval_basis_self hinj (Finset.mem_univ j)]
      · simp [hjk, Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)]
    simp_rw [hterm]
    simp
  by_contra hne
  have hdiff_ne : rhs - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let S : Finset (MvPolynomial (Fin ℓ) F) :=
    Finset.univ.image (fun k : Fin (d + 1) => MvPolynomial.C (natNodes F d k))
  have hScard : S.card = d + 1 := by
    have hinjC : Function.Injective (fun k : Fin (d + 1) =>
        (MvPolynomial.C (natNodes F d k) : MvPolynomial (Fin ℓ) F)) := by
      intro k₁ k₂ h
      exact natNodes_injective F d (MvPolynomial.C_injective (Fin ℓ) F h)
    rw [Finset.card_image_of_injective _ hinjC, Finset.card_univ, Fintype.card_fin]
  have hfilter : S.filter (fun r => (rhs - q).eval r = 0) = S := by
    rw [Finset.filter_eq_self]
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    exact heval_eq k
  have hbd := card_filter_poly_eval_zero_le (rhs - q) hdiff_ne S
  rw [hfilter, hScard] at hbd
  omega

/-- **Iterated `w`-Derivative Lagrange Identity (`iterate_derivative_eq_lagrange_sum`):**
Applying `Polynomial.derivative^[r]` to `q` differentiates only the scalar Lagrange basis
polynomials `L_j ∈ F[X]`, keeping all `q(j, z)` terms untouched. -/
theorem iterate_derivative_eq_lagrange_sum {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ d : Nat} (q : Polynomial (MvPolynomial (Fin ℓ) F)) (hdeg : q.natDegree ≤ d) (r : Nat) :
    Polynomial.derivative^[r] q =
      ∑ j : Fin (d + 1),
        Polynomial.C (q.eval (MvPolynomial.C (natNodes F d j))) *
          (Polynomial.derivative^[r] (Lagrange.basis Finset.univ (natNodes F d) j)).map
            MvPolynomial.C := by
  conv_lhs => rw [poly_eq_lagrange_sum_mvPoly q hdeg]
  rw [Polynomial.iterate_derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_map]

/-- Horner circuit compiler for a univariate polynomial `f : Polynomial F` of degree `≤ d`
evaluated at ambient wire `wWire`, using at most `2 * (d + 1)` gates and keeping `wireDeg ≤ d`. -/
noncomputable def emitHornerPoly {F : Type} [CommRing F] {n : Nat}
    (b : AlgBuilder F n) (wWire : Nat) (f : Polynomial F) : Nat → AlgBuilder F n × Nat
  | 0 => b.emitConst (f.coeff 0)
  | k + 1 =>
      let s1 := emitHornerPoly b wWire f.divX k
      let s2 := s1.1.emitMul wWire s1.2
      let s3 := s2.1.emitConst (f.coeff 0)
      s3.1.emitAdd s3.2 s2.2

/-- Exact semantics, size, and degree specification of `emitHornerPoly`. -/
theorem emitHornerPoly_spec {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (wWire : Nat) (ι : F →+* S) (x : Fin n → S) :
    ∀ (d : Nat) (f : Polynomial F) (b : AlgBuilder F n),
      f.natDegree ≤ d → wWire < b.gates.length → b.wireDeg wWire ≤ 1 →
      let res := emitHornerPoly b wWire f d
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * d + 1 ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = Polynomial.eval₂ ι (b.evalWire ι x wWire) f ∧
      res.1.wireDeg res.2 ≤ d
  | 0, f, b, hdeg, _, _ => by
      have hc := b.emitConst_spec (f.coeff 0) ι x
      have hf : f = Polynomial.C (f.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      have hdef : emitHornerPoly b wWire f 0 = b.emitConst (f.coeff 0) := rfl
      rw [hdef]; dsimp only
      refine ⟨hc.1, by rw [hc.2.1], hc.2.2.1, ?_, by rw [hc.2.2.2.2]⟩
      conv_rhs => rw [hf]
      rw [Polynomial.eval₂_C, hc.2.2.2.1]
  | k + 1, f, b, hdeg, hw_lt, hw_deg => by
      have hdiv_deg : f.divX.natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [Polynomial.coeff_divX]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hih := emitHornerPoly_spec wWire ι x k f.divX b hdiv_deg hw_lt hw_deg
      set s1 := emitHornerPoly b wWire f.divX k
      have h2 := s1.1.emitMul_spec wWire s1.2 ι x
      set s2 := s1.1.emitMul wWire s1.2
      have h3 := s2.1.emitConst_spec (f.coeff 0) ι x
      set s3 := s2.1.emitConst (f.coeff 0)
      have h4 := s3.1.emitAdd_spec s3.2 s2.2 ι x
      dsimp only [emitHornerPoly]
      refine ⟨hih.1.trans (h2.1.trans (h3.1.trans h4.1)), ?_, h4.2.2.1, ?_, ?_⟩
      · have ha := hih.2.1; rw [h4.2.1, h3.2.1, h2.2.1]; omega
      · rw [h4.2.2.2.1, h3.2.2.2.1, h3.1.evalWire_eq h2.2.2.1, h2.2.2.2.1,
          hih.1.evalWire_eq hw_lt, hih.2.2.2.1]
        have hf_decomp : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
          have h := (Polynomial.divX_mul_X_add f).symm; rw [mul_comm, add_comm] at h; exact h
        conv_rhs => rw [hf_decomp]
        rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
      · rw [h4.2.2.2.2, h3.2.2.2.2, h3.1.wireDeg_eq h2.2.2.1, h2.2.2.2.2,
          hih.1.wireDeg_eq hw_lt]
        have hdeg1 := hih.2.2.2.2
        omega

private noncomputable def emitDerivWTerms {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ : Nat} (d r : Nat) (C_Q : AlgCircuit F (ℓ + 1)) (wWire : Nat) (zWires : Fin ℓ → Nat)
    (b : AlgBuilder F (ℓ + 1)) : List (Fin (d + 1)) → AlgBuilder F (ℓ + 1) × List Nat
  | [] => (b, [])
  | j :: js =>
      let s1 := b.emitConst (natNodes F d j)
      let s2 := s1.1.embedCircuit C_Q (Fin.cons s1.2 zWires)
      let basisDeriv : Polynomial F :=
        Polynomial.derivative^[r] (Lagrange.basis Finset.univ (natNodes F d) j)
      let s3 := emitHornerPoly s2.1 wWire basisDeriv d
      let s4 := s3.1.emitMul s2.2 s3.2
      let rest := emitDerivWTerms d r C_Q wWire zWires s4.1 js
      (rest.1, s4.2 :: rest.2)

private theorem emitDerivWTerms_spec {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ : Nat} (d r : Nat) (C_Q : AlgCircuit F (ℓ + 1)) (wWire : Nat) (zWires : Fin ℓ → Nat) :
    ∀ (js : List (Fin (d + 1))) {b : AlgBuilder F (ℓ + 1)}, b.Seeded →
      wWire < b.gates.length → (∀ k : Fin ℓ, zWires k < b.gates.length) →
      b.evalWire MvPolynomial.C MvPolynomial.X wWire = MvPolynomial.X 0 →
      (∀ k : Fin ℓ, b.evalWire MvPolynomial.C MvPolynomial.X (zWires k) = MvPolynomial.X k.succ) →
      b.wireDeg wWire ≤ 1 → (∀ k : Fin ℓ, b.wireDeg (zWires k) ≤ 1) →
      let res := emitDerivWTerms d r C_Q wWire zWires b js
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + js.length * (C_Q.numGates + 3 * d + 3) ∧
      res.2.length = js.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      MvPolynomial.finSuccEquiv F ℓ ((res.2.map (res.1.evalWire MvPolynomial.C MvPolynomial.X)).sum) =
        (js.map fun j =>
          Polynomial.C ((MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval
            (MvPolynomial.C (natNodes F d j))) *
          (Polynomial.derivative^[r] (Lagrange.basis Finset.univ (natNodes F d) j)).map
            MvPolynomial.C).sum ∧
      (∀ w ∈ res.2, res.1.wireDeg w ≤ C_Q.formalDegree + d)
  | [], b, _, _, _, _, _, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitDerivWTerms], rfl, ?_, by simp [emitDerivWTerms], ?_⟩
      · intro _ h; simp [emitDerivWTerms] at h
      · intro _ h; simp [emitDerivWTerms] at h
  | j :: js, b, hs, hw_lt, hz_lt, hw_val, hz_val, hw_deg, hz_deg => by
      have hinj : Set.InjOn (natNodes F d) (Finset.univ : Finset (Fin (d + 1))) :=
        (natNodes_injective F d).injOn
      let basisDeriv : Polynomial F :=
        Polynomial.derivative^[r] (Lagrange.basis Finset.univ (natNodes F d) j)
      have hbd_deg : basisDeriv.natDegree ≤ d := by
        calc basisDeriv.natDegree
            ≤ (Lagrange.basis Finset.univ (natNodes F d) j).natDegree - r :=
              Polynomial.natDegree_iterate_derivative _ _
          _ ≤ (Lagrange.basis Finset.univ (natNodes F d) j).natDegree := Nat.sub_le _ _
          _ = d := by rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j)]; simp
      have h1 := b.emitConst_spec (natNodes F d j) MvPolynomial.C MvPolynomial.X
      set s1 := b.emitConst (natNodes F d j)
      have hvars1 : ∀ v : Fin (ℓ + 1),
          (Fin.cons (α := fun _ => Nat) s1.2 zWires) v < s1.1.gates.length := fun v => by
        refine Fin.cases ?_ (fun k => ?_) v
        · exact h1.2.2.1
        · exact Nat.lt_of_lt_of_le (hz_lt k) h1.1.length_le
      have h2 := AlgBuilder.embedCircuit_spec (hs.mono h1.1) C_Q (Fin.cons s1.2 zWires) hvars1
        MvPolynomial.C MvPolynomial.X
      set s2 := s1.1.embedCircuit C_Q (Fin.cons s1.2 zWires)
      have hw_lt2 : wWire < s2.1.gates.length :=
        Nat.lt_of_lt_of_le hw_lt (h1.1.trans h2.1).length_le
      have hw_deg2 : s2.1.wireDeg wWire ≤ 1 := by
        rw [(h1.1.trans h2.1).wireDeg_eq hw_lt]; exact hw_deg
      have h3 := emitHornerPoly_spec wWire MvPolynomial.C MvPolynomial.X d basisDeriv s2.1
        hbd_deg hw_lt2 hw_deg2
      set s3 := emitHornerPoly s2.1 wWire basisDeriv d
      have h4 := s3.1.emitMul_spec s2.2 s3.2 MvPolynomial.C MvPolynomial.X
      set s4 := s3.1.emitMul s2.2 s3.2
      have hpre4 : b.IsPrefix s4.1 := h1.1.trans (h2.1.trans (h3.1.trans h4.1))
      have hih := emitDerivWTerms_spec d r C_Q wWire zWires js (hs.mono hpre4)
        (Nat.lt_of_lt_of_le hw_lt hpre4.length_le)
        (fun k => Nat.lt_of_lt_of_le (hz_lt k) hpre4.length_le)
        (by rw [hpre4.evalWire_eq hw_lt]; exact hw_val)
        (fun k => by rw [hpre4.evalWire_eq (hz_lt k)]; exact hz_val k)
        (by rw [hpre4.wireDeg_eq hw_lt]; exact hw_deg)
        (fun k => by rw [hpre4.wireDeg_eq (hz_lt k)]; exact hz_deg k)
      -- Evaluate `finSuccEquiv` on the single term wire `s4.2`.
      have hs2_fin : MvPolynomial.finSuccEquiv F ℓ
          (s2.1.evalWire MvPolynomial.C MvPolynomial.X s2.2) =
          Polynomial.C ((MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval
            (MvPolynomial.C (natNodes F d j))) := by
        rw [h2.2.2.2.1, ← C_Q.eval₂Hom_toMvPoly]
        have harg : (fun v : Fin (ℓ + 1) =>
            s1.1.evalWire MvPolynomial.C MvPolynomial.X
              (Fin.cons (α := fun _ => Nat) s1.2 zWires v)) =
            Fin.cons (MvPolynomial.C (natNodes F d j)) (fun k : Fin ℓ => MvPolynomial.X k.succ) := by
          funext v
          refine Fin.cases ?_ (fun k => ?_) v
          · simp only [Fin.cons_zero]; exact h1.2.2.2.1
          · simp only [Fin.cons_succ]; rw [h1.1.evalWire_eq (hz_lt k)]; exact hz_val k
        rw [harg]
        have haux : ∀ Q : MvPolynomial (Fin (ℓ + 1)) F,
            MvPolynomial.finSuccEquiv F ℓ
              ((MvPolynomial.eval₂Hom MvPolynomial.C
                (Fin.cons (MvPolynomial.C (natNodes F d j)) (fun k : Fin ℓ => MvPolynomial.X k.succ))) Q) =
            Polynomial.C ((MvPolynomial.finSuccEquiv F ℓ Q).eval
              (MvPolynomial.C (natNodes F d j))) := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C c => simp [finSuccEquiv_C]
          | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
          | mul_X q v ih =>
              rw [map_mul, map_mul, ih, map_mul, Polynomial.eval_mul, map_mul]
              refine congrArg (_ * ·) ?_
              refine Fin.cases ?_ (fun k => ?_) v
              · simp [MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_C]
              · simp [MvPolynomial.finSuccEquiv_X_succ]
        exact haux C_Q.toMvPoly
      have hs3_fin : MvPolynomial.finSuccEquiv F ℓ
          (s3.1.evalWire MvPolynomial.C MvPolynomial.X s3.2) =
          basisDeriv.map MvPolynomial.C := by
        rw [h3.2.2.2.1, (h1.1.trans h2.1).evalWire_eq hw_lt, hw_val]
        have haux : ∀ f : Polynomial F,
            MvPolynomial.finSuccEquiv F ℓ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) f) =
            f.map MvPolynomial.C := by
          intro f
          induction f using Polynomial.induction_on' with
          | add f₁ f₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, map_add, ih₁, ih₂]
          | monomial m c =>
              simp [Polynomial.eval₂_monomial, Polynomial.map_monomial, finSuccEquiv_C,
                MvPolynomial.finSuccEquiv_X_zero, Polynomial.C_mul_X_pow_eq_monomial]
        exact haux basisDeriv
      have hs4_fin : MvPolynomial.finSuccEquiv F ℓ
          (s4.1.evalWire MvPolynomial.C MvPolynomial.X s4.2) =
          Polynomial.C ((MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval
            (MvPolynomial.C (natNodes F d j))) * basisDeriv.map MvPolynomial.C := by
        rw [h4.2.2.2.1, map_mul, h3.1.evalWire_eq h2.2.2.1, hs2_fin, hs3_fin]
      have hs4_deg : s4.1.wireDeg s4.2 ≤ C_Q.formalDegree + d := by
        rw [h4.2.2.2.2, h3.1.wireDeg_eq h2.2.2.1]
        have hd2 : s2.1.wireDeg s2.2 ≤ C_Q.formalDegree := by
          have h := h2.2.2.2.2 1 (fun v => by
            refine Fin.cases ?_ (fun k => ?_) v
            · simp only [Fin.cons_zero]; rw [h1.2.2.2.2]; exact Nat.zero_le 1
            · simp only [Fin.cons_succ]; rw [h1.1.wireDeg_eq (hz_lt k)]; exact hz_deg k)
          simpa only [Nat.mul_one] using h
        exact Nat.add_le_add hd2 h3.2.2.2.2
      have hdef : emitDerivWTerms d r C_Q wWire zWires b (j :: js) =
          ((emitDerivWTerms d r C_Q wWire zWires s4.1 js).1,
            s4.2 :: (emitDerivWTerms d r C_Q wWire zWires s4.1 js).2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hpre4.trans hih.1, ?_, by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · have hlen3 : s3.1.gates.length ≤ s2.1.gates.length + 3 * d + 1 := h3.2.1
        have hlen_ih : (emitDerivWTerms d r C_Q wWire zWires s4.1 js).1.gates.length ≤
            s4.1.gates.length + js.length * (C_Q.numGates + 3 * d + 3) := hih.2.1
        have hlen4 : s4.1.gates.length ≤ b.gates.length + (C_Q.numGates + 3 * d + 3) := by
          have h1l : s1.1.gates.length = b.gates.length + 1 := h1.2.1
          have h2l : s2.1.gates.length = s1.1.gates.length + C_Q.numGates := h2.2.1
          have h4l : s4.1.gates.length = s3.1.gates.length + 1 := h4.2.1
          omega
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h4.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons, List.sum_cons, map_add]
        rw [hih.1.evalWire_eq h4.2.2.1, hs4_fin, hih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq h4.2.2.1]; exact hs4_deg
        · exact hih.2.2.2.2.2 w hw'

/-- **Lagrange-Basis `r`-th `w`-Derivative Circuit (`derivWCircuit`):**
Computes `∂_w^r (C_Q.toMvPoly)` with size `O(d * C_Q.numGates + d^2)` completely independent of `r`. -/
noncomputable def derivWCircuit {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    (d r : Nat) (C_Q : AlgCircuit F (ℓ + 1)) : AlgCircuit F (ℓ + 1) :=
  let b0 := AlgBuilder.init F (ℓ + 1)
  let sw := b0.emitVar 0
  let sz := emitVarList sw.1 ((List.finRange ℓ).map Fin.succ)
  let zWires : Fin ℓ → Nat := fun k => sz.2.getD k.val 0
  let sTerms := emitDerivWTerms d r C_Q sw.2 zWires sz.1 (List.finRange (d + 1))
  let sOut := sTerms.1.emitSum sTerms.2
  sOut.1.toCircuit sOut.2

/-- **Exact Specification of `derivWCircuit`:**
Whenever `C_Q.formalDegree ≤ d`, `derivWCircuit d r C_Q` computes `∂_w^r` of `C_Q.toMvPoly`
exactly, with gate count independent of `r` and formal degree `≤ C_Q.formalDegree + d`. -/
theorem derivWCircuit_spec {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    (d r : Nat) (C_Q : AlgCircuit F (ℓ + 1)) (hd : C_Q.formalDegree ≤ d) :
    MvPolynomial.finSuccEquiv F ℓ (derivWCircuit d r C_Q).toMvPoly =
      Polynomial.derivative^[r] (MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly) ∧
    (derivWCircuit d r C_Q).numGates ≤
      (d + 1) * (C_Q.numGates + 3 * d + 4) + ℓ + 4 ∧
    (derivWCircuit d r C_Q).formalDegree ≤ C_Q.formalDegree + d := by
  let b0 := AlgBuilder.init F (ℓ + 1)
  have hinit := AlgBuilder.init_seeded F (ℓ + 1)
  let sw := b0.emitVar 0
  have hsw := b0.emitVar_spec 0 MvPolynomial.C MvPolynomial.X
  let zVars : List (Fin (ℓ + 1)) := (List.finRange ℓ).map Fin.succ
  let sz := emitVarList sw.1 zVars
  have hsz := emitVarList_spec MvPolynomial.C MvPolynomial.X zVars sw.1
  let zWires : Fin ℓ → Nat := fun k => sz.2.getD k.val 0
  have hzLen : sz.2.length = ℓ := by rw [hsz.2.2.1, List.length_map, List.length_finRange]
  have hz_eq : ∀ k : Fin ℓ, zWires k = sz.2[k.val]'(hzLen.symm ▸ k.isLt) := fun k => by
    have hlt : k.val < sz.2.length := hzLen.symm ▸ k.isLt
    simp only [zWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hz_lt : ∀ k : Fin ℓ, zWires k < sz.1.gates.length := fun k => by
    rw [hz_eq k]; exact hsz.2.2.2.1 _ (List.getElem_mem _)
  have hz_val : ∀ k : Fin ℓ, sz.1.evalWire MvPolynomial.C MvPolynomial.X (zWires k) =
      MvPolynomial.X k.succ := fun k => by
    rw [hz_eq k]
    have hm := congrArg (fun l => l[k.val]?) hsz.2.2.2.2.1
    have hlt1 : k.val < sz.2.length := hzLen.symm ▸ k.isLt
    have hlt2 : k.val < zVars.length := by simp [zVars]
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt1,
      List.getElem?_map, List.getElem?_eq_getElem hlt2] at hm
    simp only [Option.map_some, Option.some.injEq, zVars, List.getElem_map,
      List.getElem_finRange] at hm
    exact hm
  have hz_deg : ∀ k : Fin ℓ, sz.1.wireDeg (zWires k) ≤ 1 := fun k => by
    rw [hz_eq k]; exact le_of_eq (hsz.2.2.2.2.2 _ (List.getElem_mem _))
  have hsTerms := emitDerivWTerms_spec d r C_Q sw.2 zWires (List.finRange (d + 1))
    ((hinit.1.mono hsw.1).mono hsz.1)
    (Nat.lt_of_lt_of_le hsw.2.2.1 hsz.1.length_le) hz_lt
    (by rw [hsz.1.evalWire_eq hsw.2.2.1]; exact hsw.2.2.2.1) hz_val
    (by rw [hsz.1.wireDeg_eq hsw.2.2.1]; exact le_of_eq hsw.2.2.2.2) hz_deg
  set sTerms := emitDerivWTerms d r C_Q sw.2 zWires sz.1 (List.finRange (d + 1))
  have hsOut := AlgBuilder.emitSum_spec sTerms.2
    (((hinit.1.mono hsw.1).mono hsz.1).mono hsTerms.1) hsTerms.2.2.2.1 MvPolynomial.C MvPolynomial.X
  have hqdeg : (MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).natDegree ≤ d := by
    have h1 := natDegree_add_leadingCoeff_totalDegree_le C_Q.toMvPoly
    have h2 := C_Q.totalDegree_toMvPoly_le
    omega
  refine ⟨?_, ?_, ?_⟩
  · change MvPolynomial.finSuccEquiv F ℓ
      ((sTerms.1.emitSum sTerms.2).1.evalWire MvPolynomial.C MvPolynomial.X
        (sTerms.1.emitSum sTerms.2).2) = _
    rw [hsOut.2.2.2.1, hsTerms.2.2.2.2.1,
      iterate_derivative_eq_lagrange_sum _ hqdeg r]
    rw [Fin.sum_univ_def]
  · change (sTerms.1.emitSum sTerms.2).1.gates.length ≤ _
    rw [hsOut.2.1, hsTerms.2.2.1, List.length_finRange]
    have h1 : sTerms.1.gates.length ≤ sz.1.gates.length + (d + 1) * (C_Q.numGates + 3 * d + 3) := by
      simpa [sTerms] using hsTerms.2.1
    have h2 : sz.1.gates.length = sw.1.gates.length + ℓ := by simpa [sz, zVars] using hsz.2.1
    have h3 : sw.1.gates.length = b0.gates.length + 1 := hsw.2.1
    have h4 : b0.gates.length = 3 := hinit.2
    have hmul : (d + 1) * (C_Q.numGates + 3 * d + 4) =
        (d + 1) * (C_Q.numGates + 3 * d + 3) + (d + 1) := by ring
    change sTerms.1.gates.length + (d + 1) ≤ (d + 1) * (C_Q.numGates + 3 * d + 4) + ℓ + 4
    omega
  · change (sTerms.1.emitSum sTerms.2).1.wireDeg (sTerms.1.emitSum sTerms.2).2 ≤ _
    exact hsOut.2.2.2.2 (C_Q.formalDegree + d) hsTerms.2.2.2.2.2

/-- **Simple-Root Derivative Extraction (`exists_simple_root_deriv`):**
Over any characteristic-zero integral domain `A`, if `q : Polynomial A` is nonzero and vanishes at
`p : A`, then there exists `r ≤ q.natDegree` such that `(∂^r q)(p) = 0` and `(∂^{r+1} q)(p) ≠ 0`. -/
theorem exists_simple_root_deriv {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    (q : Polynomial A) (hq : q ≠ 0) (p : A) (hroot : q.eval p = 0) :
    ∃ r : Nat, r ≤ q.natDegree ∧
      (Polynomial.derivative^[r] q).eval p = 0 ∧
      (Polynomial.derivative^[r + 1] q).eval p ≠ 0 := by
  have hmain : ∀ (n : Nat) (q : Polynomial A), q.natDegree ≤ n → q ≠ 0 → q.eval p = 0 →
      ∃ r : Nat, r ≤ q.natDegree ∧
        (Polynomial.derivative^[r] q).eval p = 0 ∧
        (Polynomial.derivative^[r + 1] q).eval p ≠ 0 := by
    intro n
    induction n with
    | zero =>
        intro q hdeg hq hr
        exfalso
        have hqC : q = Polynomial.C (q.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
        rw [hqC, Polynomial.eval_C] at hr
        rw [hr, map_zero] at hqC
        exact hq hqC
    | succ n ih =>
        intro q hdeg hq hr
        by_cases hder : q.derivative.eval p = 0
        · have hdeg_pos : q.natDegree ≠ 0 := by
            intro h0
            have hqC := Polynomial.eq_C_of_natDegree_eq_zero h0
            rw [hqC, Polynomial.eval_C] at hr
            rw [hr, map_zero] at hqC
            exact hq hqC
          have hd_nz : q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hdeg_pos
          have hd_deg : q.derivative.natDegree < q.natDegree :=
            Polynomial.natDegree_derivative_lt hdeg_pos
          obtain ⟨r', hr'_le, hr'0, hr'1⟩ := ih q.derivative (by omega) hd_nz hder
          refine ⟨r' + 1, by omega, ?_, ?_⟩
          · rw [Function.iterate_succ_apply]; exact hr'0
          · rw [Function.iterate_succ_apply]; exact hr'1
        · exact ⟨0, Nat.zero_le _, hr, by simpa using hder⟩
  exact hmain q.natDegree q (le_refl _) hq hroot

end LagrangeDerivativeCircuit

/-! ## Section 4: Base-Point Shift, Strassen Homogenization, & Modified Newton–Hensel Lifting -/

section StrassenHenselNewton

/-- Degree-2 algebraic Taylor expansion over any commutative ring `A`:
`q(u + δ) = q(u) + q'(u) * δ + δ^2 * R` for some `R : A`. -/
theorem poly_taylor_order2 {A : Type} [CommRing A] (q : Polynomial A) (u δ : A) :
    ∃ R : A, q.eval (u + δ) = q.eval u + q.derivative.eval u * δ + δ ^ 2 * R := by
  induction q using Polynomial.induction_on with
  | C a =>
      refine ⟨0, ?_⟩
      simp
  | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨R₁, h₁⟩ := ih₁
      obtain ⟨R₂, h₂⟩ := ih₂
      refine ⟨R₁ + R₂, ?_⟩
      simp only [Polynomial.eval_add, Polynomial.derivative_add, h₁, h₂]
      ring
  | monomial n a ih =>
      -- Handle `C a * X^(n + 1)` directly via the `p * X` step!
      obtain ⟨R, hR⟩ := ih
      set q0 : Polynomial A := Polynomial.C a * Polynomial.X ^ n
      have hX : Polynomial.C a * Polynomial.X ^ (n + 1) = q0 * Polynomial.X := by
        dsimp only [q0]; rw [pow_succ, mul_assoc]
      simp only [hX, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, Polynomial.eval_add]
      have hR' : q0.eval (u + δ) = q0.eval u + q0.derivative.eval u * δ + δ ^ 2 * R := hR
      rw [hR']
      refine ⟨q0.derivative.eval u + R * (u + δ), ?_⟩
      ring

/-- Cauchy convolution formula for `MvPolynomial.homogeneousComponent` of a product. -/
theorem homogeneousComponent_mul {R : Type} [CommRing R] {ℓ : Nat}
    (k : Nat) (f g : MvPolynomial (Fin ℓ) R) :
    MvPolynomial.homogeneousComponent k (f * g) =
      ∑ i ∈ Finset.range (k + 1),
        MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent (k - i) g := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  have hdeg : ∀ ab : (Fin ℓ →₀ Nat) × (Fin ℓ →₀ Nat), ab ∈ Finset.antidiagonal s →
      ab.1.degree + ab.2.degree = s.degree := by
    intro ab hab
    have hadd : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    rw [← hadd, map_add]
  by_cases hsk : s.degree = k
  · simp only [hsk, ↓reduceIte]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_sum := hdeg ab hab
    rw [hsk] at hab_sum
    have hmem : ab.1.degree ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ab.1.degree]
    · have h2 : ab.2.degree = k - ab.1.degree := by omega
      simp [h2]
    · intro i _ hne
      simp only [Ne.symm hne, ↓reduceIte, zero_mul]
    · intro hnot; exact absurd hmem hnot
  · simp only [hsk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hab_sum := hdeg ab hab
    by_cases h1 : ab.1.degree = i
    · have h2 : ab.2.degree ≠ k - i := by omega
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- Degree-`≤ D` truncation of a multivariate polynomial `f : MvPolynomial (Fin ℓ) R`. -/
noncomputable def truncDeg {R : Type} [CommRing R] {ℓ : Nat}
    (D : Nat) (f : MvPolynomial (Fin ℓ) R) : MvPolynomial (Fin ℓ) R :=
  ∑ k ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent k f

/-- Vanishing of all homogeneous components of degree strictly below `t`. -/
def VanishesBelow {R : Type} [CommRing R] {ℓ : Nat}
    (t : Nat) (f : MvPolynomial (Fin ℓ) R) : Prop :=
  ∀ k < t, MvPolynomial.homogeneousComponent k f = 0

/-- `VanishesBelow` is closed under addition. -/
theorem vanishesBelow_add {R : Type} [CommRing R] {ℓ t : Nat} {f g : MvPolynomial (Fin ℓ) R}
    (hf : VanishesBelow t f) (hg : VanishesBelow t g) : VanishesBelow t (f + g) := fun k hk => by
  rw [map_add, hf k hk, hg k hk, add_zero]

/-- `VanishesBelow` is closed under subtraction. -/
theorem vanishesBelow_sub {R : Type} [CommRing R] {ℓ t : Nat} {f g : MvPolynomial (Fin ℓ) R}
    (hf : VanishesBelow t f) (hg : VanishesBelow t g) : VanishesBelow t (f - g) := fun k hk => by
  rw [map_sub, hf k hk, hg k hk, sub_zero]

/-- `VanishesBelow` is additive under multiplication (`t₁ + t₂`). -/
theorem vanishesBelow_mul {R : Type} [CommRing R] {ℓ t₁ t₂ : Nat} {f g : MvPolynomial (Fin ℓ) R}
    (hf : VanishesBelow t₁ f) (hg : VanishesBelow t₂ g) : VanishesBelow (t₁ + t₂) (f * g) := by
  intro k hk
  rw [homogeneousComponent_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : i < t₁
  · rw [hf i h1, zero_mul]
  · have h2 : k - i < t₂ := by omega
    rw [hg (k - i) h2, mul_zero]

/-- `VanishesBelow` is preserved under left multiplication by any polynomial. -/
theorem vanishesBelow_mul_left {R : Type} [CommRing R] {ℓ t : Nat}
    (g : MvPolynomial (Fin ℓ) R) {f : MvPolynomial (Fin ℓ) R} (hf : VanishesBelow t f) :
    VanishesBelow t (g * f) := by
  simpa only [Nat.zero_add] using vanishesBelow_mul (t₁ := 0) (fun _ hk => by omega) hf

/-- `VanishesBelow` is monotone downward in `t`. -/
theorem vanishesBelow_mono {R : Type} [CommRing R] {ℓ t₁ t₂ : Nat}
    {f : MvPolynomial (Fin ℓ) R} (hle : t₁ ≤ t₂) (hf : VanishesBelow t₂ f) :
    VanishesBelow t₁ f := fun k hk => hf k (Nat.lt_of_lt_of_le hk hle)

/-- Every polynomial vanishing at the origin `0` satisfies `VanishesBelow 1`. -/
theorem vanishesBelow_one_of_eval_zero {R : Type} [CommRing R] {ℓ : Nat}
    {f : MvPolynomial (Fin ℓ) R} (h0 : MvPolynomial.eval 0 f = 0) :
    VanishesBelow 1 f := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  rw [MvPolynomial.homogeneousComponent_zero]
  have hcoeff0 : f.coeff 0 = MvPolynomial.eval 0 f := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [hcoeff0, h0, map_zero]

/-- Homogeneous component of `truncDeg D f`: agrees with `f` for `k ≤ D` and vanishes for `k > D`. -/
theorem homogeneousComponent_truncDeg {R : Type} [CommRing R] {ℓ D : Nat}
    (f : MvPolynomial (Fin ℓ) R) (k : Nat) :
    MvPolynomial.homogeneousComponent k (truncDeg D f) =
      if k ≤ D then MvPolynomial.homogeneousComponent k f else 0 := by
  unfold truncDeg
  rw [map_sum]
  have hterm : ∀ i : Nat, MvPolynomial.homogeneousComponent k (MvPolynomial.homogeneousComponent i f) =
      if i = k then MvPolynomial.homogeneousComponent k f else 0 := fun i => by
    ext s
    by_cases h1 : s.degree = k <;> by_cases h2 : i = k <;>
      simp_all [MvPolynomial.coeff_homogeneousComponent]
    intro h3; exact absurd h3.symm h2
  simp_rw [hterm]
  by_cases hk : k ≤ D
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro i _ hne; simp only [hne, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hilt : i < D + 1 := Finset.mem_range.mp hi
    have hne : i ≠ k := by omega
    simp only [hne, ↓reduceIte]

/-- `f - truncDeg D f` always satisfies `VanishesBelow (D + 1)`. -/
theorem vanishesBelow_sub_truncDeg {R : Type} [CommRing R] {ℓ D : Nat}
    (f : MvPolynomial (Fin ℓ) R) : VanishesBelow (D + 1) (f - truncDeg D f) := by
  intro k hk
  have hkD : k ≤ D := by omega
  rw [map_sub, homogeneousComponent_truncDeg]
  simp only [hkD, ↓reduceIte, sub_self]

/-- `truncDeg D f = f` whenever `f.totalDegree ≤ D`. -/
theorem truncDeg_eq_self {R : Type} [CommRing R] {ℓ D : Nat}
    {f : MvPolynomial (Fin ℓ) R} (hdeg : f.totalDegree ≤ D) :
    truncDeg D f = f := by
  unfold truncDeg
  have hsum := MvPolynomial.sum_homogeneousComponent f
  conv_rhs => rw [← hsum]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hk => ?_
  have hlt : f.totalDegree < k := by
    simp only [Finset.mem_range] at hk; omega
  exact MvPolynomial.homogeneousComponent_eq_zero k f hlt

/-- Exact equality from vanishing of all homogeneous components up to `D`. -/
theorem eq_of_vanishesBelow_of_deg_le {R : Type} [CommRing R] {ℓ D : Nat}
    {f g : MvPolynomial (Fin ℓ) R} (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (hvan : VanishesBelow (D + 1) (f - g)) : f = g := by
  have hsub : f - g = 0 := by
    have hdeg : (f - g).totalDegree ≤ D := by
      rw [sub_eq_add_neg]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le hf (by rw [MvPolynomial.totalDegree_neg g]; exact hg))
    rw [← truncDeg_eq_self hdeg]
    unfold truncDeg
    refine Finset.sum_eq_zero fun k hk => hvan k (Finset.mem_range.mp hk)
  exact sub_eq_zero.mp hsub

/-- **Modified Newton–Hensel Inductive Step (`hensel_newton_step_vanishes`):**
If `q̃.eval p̃ = 0`, `eval 0 (q̃'.eval p̃) = c ≠ 0`, and `VanishesBelow (t + 1) (p̃ - y)` with `t < D`,
then `y' := truncDeg D (y - C c⁻¹ * q̃.eval y)` satisfies `VanishesBelow (t + 2) (p̃ - y')`. -/
theorem hensel_newton_step_vanishes {F : Type} [Field F] {ℓ D t : Nat}
    (q : Polynomial (MvPolynomial (Fin ℓ) F)) (p y : MvPolynomial (Fin ℓ) F)
    {c : F} (hc : c ≠ 0) (hroot : q.eval p = 0)
    (hder0 : MvPolynomial.eval 0 (q.derivative.eval p) = c)
    (hy : VanishesBelow (t + 1) (p - y)) (ht : t < D) :
    VanishesBelow (t + 2) (p - truncDeg D (y - MvPolynomial.C c⁻¹ * q.eval y)) := by
  let δ := y - p
  have hδ : VanishesBelow (t + 1) δ := by
    have : δ = -(p - y) := by simp [δ]
    rw [this]; intro k hk; rw [map_neg, hy k hk, neg_zero]
  obtain ⟨R, hT⟩ := poly_taylor_order2 q p δ
  have hpy : p + δ = y := by dsimp only [δ]; ring
  rw [hpy, hroot, zero_add] at hT
  let E := q.derivative.eval p - MvPolynomial.C c
  have hE : VanishesBelow 1 E := by
    apply vanishesBelow_one_of_eval_zero
    simp only [E, map_sub, MvPolynomial.eval_C, hder0, sub_self]
  let raw := y - MvPolynomial.C c⁻¹ * q.eval y
  have hraw_eq : p - raw =
      MvPolynomial.C c⁻¹ * (E * δ) + MvPolynomial.C c⁻¹ * (δ * (δ * R)) := by
    dsimp only [raw]
    rw [hT]
    have hder_eq : q.derivative.eval p = MvPolynomial.C c + E := by dsimp only [E]; ring
    rw [hder_eq]
    have hinv : (MvPolynomial.C c⁻¹ : MvPolynomial (Fin ℓ) F) * MvPolynomial.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    have hpy_neg : p - y = -δ := by dsimp only [δ]; ring
    calc p - (y - MvPolynomial.C c⁻¹ * ((MvPolynomial.C c + E) * δ + δ ^ 2 * R))
        = (p - y) + (MvPolynomial.C c⁻¹ * MvPolynomial.C c) * δ +
            MvPolynomial.C c⁻¹ * (E * δ) + MvPolynomial.C c⁻¹ * (δ * (δ * R)) := by ring
      _ = (-δ) + 1 * δ + MvPolynomial.C c⁻¹ * (E * δ) +
            MvPolynomial.C c⁻¹ * (δ * (δ * R)) := by rw [hpy_neg, hinv]
      _ = MvPolynomial.C c⁻¹ * (E * δ) + MvPolynomial.C c⁻¹ * (δ * (δ * R)) := by ring
  have hraw_van : VanishesBelow (t + 2) (p - raw) := by
    rw [hraw_eq]
    refine vanishesBelow_add ?_ ?_
    · refine vanishesBelow_mul_left _ ?_
      simpa only [Nat.add_comm 1 (t + 1)] using vanishesBelow_mul hE hδ
    · refine vanishesBelow_mul_left _ ?_
      have h2 : VanishesBelow ((t + 1) + (t + 1)) (δ * (δ * R)) :=
        vanishesBelow_mul hδ (by simpa only [mul_comm] using vanishesBelow_mul_left R hδ)
      exact vanishesBelow_mono (by omega) h2
  have hsplit : p - truncDeg D raw = (p - raw) + (raw - truncDeg D raw) := by ring
  rw [hsplit]
  exact vanishesBelow_add hraw_van
    (vanishesBelow_mono (by omega) (vanishesBelow_sub_truncDeg raw))

private def emitShiftedVars {F : Type} [CommRing F] {ℓ : Nat}
    (a : Fin ℓ → F) (b : AlgBuilder F (ℓ + 1)) :
    List (Fin ℓ) → AlgBuilder F (ℓ + 1) × List Nat
  | [] => (b, [])
  | k :: ks =>
      let s1 := b.emitVar k.succ
      let s2 := s1.1.emitConst (a k)
      let s3 := s2.1.emitAdd s1.2 s2.2
      let rest := emitShiftedVars a s3.1 ks
      (rest.1, s3.2 :: rest.2)

private theorem emitShiftedVars_spec {F : Type} [CommRing F] {ℓ : Nat} (a : Fin ℓ → F) :
    ∀ (ks : List (Fin ℓ)) (b : AlgBuilder F (ℓ + 1)),
      let res := emitShiftedVars a b ks
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 3 * ks.length ∧
      res.2.length = ks.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      res.2.map (res.1.evalWire MvPolynomial.C MvPolynomial.X) =
        ks.map (fun k => MvPolynomial.X k.succ + MvPolynomial.C (a k)) ∧
      (∀ w ∈ res.2, res.1.wireDeg w ≤ 1)
  | [], b => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, rfl, ?_⟩
      · intro _ h; simp [emitShiftedVars] at h
      · intro _ h; simp [emitShiftedVars] at h
  | k :: ks, b => by
      have h1 := b.emitVar_spec k.succ MvPolynomial.C MvPolynomial.X
      set s1 := b.emitVar k.succ
      have h2 := s1.1.emitConst_spec (a k) MvPolynomial.C MvPolynomial.X
      set s2 := s1.1.emitConst (a k)
      have h3 := s2.1.emitAdd_spec s1.2 s2.2 MvPolynomial.C MvPolynomial.X
      set s3 := s2.1.emitAdd s1.2 s2.2
      have hih := emitShiftedVars_spec a ks s3.1
      have hdef : emitShiftedVars a b (k :: ks) =
          let rest := emitShiftedVars a s3.1 ks
          (rest.1, s3.2 :: rest.2) := rfl
      rw [hdef]; dsimp only
      refine ⟨h1.1.trans (h2.1.trans (h3.1.trans hih.1)),
        by rw [hih.2.1, h3.2.1, h2.2.1, h1.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h3.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq h3.2.2.1, h3.2.2.2.1, h2.1.evalWire_eq h1.2.2.1, h1.2.2.2.1,
          h2.2.2.2.1, hih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq h3.2.2.1, h3.2.2.2.2, h2.1.wireDeg_eq h1.2.2.1,
            h1.2.2.2.2, h2.2.2.2.2]; simp
        · exact hih.2.2.2.2.2 w hw'

/-- Recursive `z`-shift circuit computing `C(w, z + a)` with exact size `C.numGates + 3 * ℓ + 4`. -/
def shiftZCircuitRec {F : Type} [CommRing F] {ℓ : Nat}
    (a : Fin ℓ → F) (C : AlgCircuit F (ℓ + 1)) : AlgCircuit F (ℓ + 1) :=
  let b0 := AlgBuilder.init F (ℓ + 1)
  let sw := b0.emitVar 0
  let sZ := emitShiftedVars a sw.1 (List.finRange ℓ)
  let varWires : Fin (ℓ + 1) → Nat := Fin.cases sw.2 (fun k => sZ.2.getD k.val 0)
  let sOut := sZ.1.embedCircuit C varWires
  sOut.1.toCircuit sOut.2

/-- Algebra shift homomorphism `z_k ↦ z_k + a_k` on `MvPolynomial (Fin ℓ) F`. -/
noncomputable def shiftHom {F : Type} [CommRing F] {ℓ : Nat} (a : Fin ℓ → F) :
    MvPolynomial (Fin ℓ) F →ₐ[F] MvPolynomial (Fin ℓ) F :=
  MvPolynomial.bind₁ (fun k : Fin ℓ => MvPolynomial.X k + MvPolynomial.C (a k))

/-- `shiftHom a` commutes with `finSuccEquiv` on `shiftZCircuitRec a C`. -/
theorem shiftZCircuitRec_spec {F : Type} [CommRing F] {ℓ : Nat}
    (a : Fin ℓ → F) (C : AlgCircuit F (ℓ + 1)) :
    MvPolynomial.finSuccEquiv F ℓ (shiftZCircuitRec a C).toMvPoly =
      (MvPolynomial.finSuccEquiv F ℓ C.toMvPoly).map (shiftHom a : _ →+* _) ∧
    (shiftZCircuitRec a C).numGates = C.numGates + 3 * ℓ + 4 ∧
    (shiftZCircuitRec a C).formalDegree ≤ C.formalDegree := by
  let b0 := AlgBuilder.init F (ℓ + 1)
  have hinit := AlgBuilder.init_seeded F (ℓ + 1)
  let sw := b0.emitVar 0
  have hsw := b0.emitVar_spec 0 MvPolynomial.C MvPolynomial.X
  let sZ := emitShiftedVars a sw.1 (List.finRange ℓ)
  have hsZ := emitShiftedVars_spec a (List.finRange ℓ) sw.1
  have hzLen : sZ.2.length = ℓ := by rw [hsZ.2.2.1, List.length_finRange]
  let varWires : Fin (ℓ + 1) → Nat := Fin.cases sw.2 (fun k => sZ.2.getD k.val 0)
  have hz_eq : ∀ k : Fin ℓ, sZ.2.getD k.val 0 = sZ.2[k.val]'(hzLen.symm ▸ k.isLt) := fun k => by
    have hlt : k.val < sZ.2.length := hzLen.symm ▸ k.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hvar_lt : ∀ v : Fin (ℓ + 1), varWires v < sZ.1.gates.length := fun v =>
    Fin.cases (Nat.lt_of_lt_of_le hsw.2.2.1 hsZ.1.length_le)
      (fun k => by simp only [varWires, Fin.cases_succ, hz_eq k]; exact hsZ.2.2.2.1 _ (List.getElem_mem _)) v
  have hvar_val : ∀ v : Fin (ℓ + 1),
      sZ.1.evalWire MvPolynomial.C MvPolynomial.X (varWires v) =
        Fin.cases (MvPolynomial.X 0) (fun k : Fin ℓ => MvPolynomial.X k.succ + MvPolynomial.C (a k)) v := fun v => by
    refine Fin.cases ?_ (fun k => ?_) v
    · simp only [varWires, Fin.cases_zero]
      rw [hsZ.1.evalWire_eq hsw.2.2.1]; exact hsw.2.2.2.1
    · simp only [varWires, Fin.cases_succ, hz_eq k]
      have hm := congrArg (fun l => l[k.val]?) hsZ.2.2.2.2.1
      have hlt1 : k.val < sZ.2.length := hzLen.symm ▸ k.isLt
      have hlt2 : k.val < (List.finRange ℓ).length := by simp
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt1,
        List.getElem?_map, List.getElem?_eq_getElem hlt2] at hm
      simp only [Option.map_some, Option.some.injEq, List.getElem_finRange] at hm
      exact hm
  have hvar_deg : ∀ v : Fin (ℓ + 1), sZ.1.wireDeg (varWires v) ≤ 1 := fun v =>
    Fin.cases (by simp only [varWires, Fin.cases_zero]; rw [hsZ.1.wireDeg_eq hsw.2.2.1]; exact le_of_eq hsw.2.2.2.2)
      (fun k => by simp only [varWires, Fin.cases_succ, hz_eq k]; exact hsZ.2.2.2.2.2 _ (List.getElem_mem _)) v
  have hsOut := AlgBuilder.embedCircuit_spec ((hinit.1.mono hsw.1).mono hsZ.1)
    C varWires hvar_lt MvPolynomial.C MvPolynomial.X
  refine ⟨?_, ?_, ?_⟩
  · change MvPolynomial.finSuccEquiv F ℓ
      ((sZ.1.embedCircuit C varWires).1.evalWire MvPolynomial.C MvPolynomial.X
        (sZ.1.embedCircuit C varWires).2) = _
    rw [hsOut.2.2.2.1, ← C.eval₂Hom_toMvPoly]
    have hfun : (fun v => sZ.1.evalWire MvPolynomial.C MvPolynomial.X (varWires v)) =
        Fin.cases (MvPolynomial.X 0) (fun k : Fin ℓ => MvPolynomial.X k.succ + MvPolynomial.C (a k)) :=
      funext hvar_val
    rw [hfun]
    have haux : ∀ (σ : MvPolynomial (Fin ℓ) F →+* MvPolynomial (Fin ℓ) F),
        (∀ c : F, σ (MvPolynomial.C c) = MvPolynomial.C c) →
        (∀ k : Fin ℓ, σ (MvPolynomial.X k) = MvPolynomial.X k + MvPolynomial.C (a k)) →
        ∀ Q : MvPolynomial (Fin (ℓ + 1)) F,
          MvPolynomial.finSuccEquiv F ℓ
            ((MvPolynomial.eval₂Hom MvPolynomial.C
              (Fin.cases (MvPolynomial.X 0)
                (fun k : Fin ℓ => MvPolynomial.X k.succ + MvPolynomial.C (a k)))) Q) =
          (MvPolynomial.finSuccEquiv F ℓ Q).map σ := by
      intro σ hC hX Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
          rw [MvPolynomial.eval₂Hom_C, finSuccEquiv_C, Polynomial.map_C, hC c]
      | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, map_add, map_add, Polynomial.map_add, ih₁, ih₂]
      | mul_X q v ih =>
          rw [map_mul, map_mul, ih, map_mul, Polynomial.map_mul]
          refine congrArg (((MvPolynomial.finSuccEquiv F ℓ q).map σ) * ·) ?_
          refine Fin.cases ?_ (fun k => ?_) v
          · rw [MvPolynomial.eval₂Hom_X', Fin.cases_zero, MvPolynomial.finSuccEquiv_X_zero,
              Polynomial.map_X]
          · rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, map_add, MvPolynomial.finSuccEquiv_X_succ,
              finSuccEquiv_C, Polynomial.map_C, ← map_add, hX k]
    exact haux (shiftHom a).toRingHom
      (fun c => AlgHom.commutes (shiftHom a) c)
      (fun k => by change MvPolynomial.bind₁ _ (MvPolynomial.X k) = _; rw [MvPolynomial.bind₁_X_right])
      C.toMvPoly
  · change (sZ.1.embedCircuit C varWires).1.gates.length = _
    rw [hsOut.2.1, hsZ.2.1, List.length_finRange, hsw.2.1, hinit.2]; omega
  · change (sZ.1.embedCircuit C varWires).1.wireDeg (sZ.1.embedCircuit C varWires).2 ≤ _
    simpa only [Nat.mul_one] using hsOut.2.2.2.2 1 hvar_deg

/-- Inverse-shift `AlgCircuit F ℓ` computing `C(z + a)` with `3 * ℓ + 3` extra gates and
unchanged `formalDegree`. -/
private def emitShiftedVarsEll {F : Type} [CommRing F] {ℓ : Nat}
    (a : Fin ℓ → F) (b : AlgBuilder F ℓ) : List (Fin ℓ) → AlgBuilder F ℓ × List Nat
  | [] => (b, [])
  | k :: ks =>
      let s1 := b.emitVar k
      let s2 := s1.1.emitConst (a k)
      let s3 := s2.1.emitAdd s1.2 s2.2
      let rest := emitShiftedVarsEll a s3.1 ks
      (rest.1, s3.2 :: rest.2)

private theorem emitShiftedVarsEll_spec {F : Type} [CommRing F] {ℓ : Nat} (a : Fin ℓ → F) :
    ∀ (ks : List (Fin ℓ)) (b : AlgBuilder F ℓ),
      let res := emitShiftedVarsEll a b ks
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 3 * ks.length ∧
      res.2.length = ks.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      res.2.map (res.1.evalWire MvPolynomial.C MvPolynomial.X) =
        ks.map (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) ∧
      (∀ w ∈ res.2, res.1.wireDeg w ≤ 1)
  | [], b => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, rfl, ?_⟩
      · intro _ h; simp [emitShiftedVarsEll] at h
      · intro _ h; simp [emitShiftedVarsEll] at h
  | k :: ks, b => by
      have h1 := b.emitVar_spec k MvPolynomial.C MvPolynomial.X
      set s1 := b.emitVar k
      have h2 := s1.1.emitConst_spec (a k) MvPolynomial.C MvPolynomial.X
      set s2 := s1.1.emitConst (a k)
      have h3 := s2.1.emitAdd_spec s1.2 s2.2 MvPolynomial.C MvPolynomial.X
      set s3 := s2.1.emitAdd s1.2 s2.2
      have hih := emitShiftedVarsEll_spec a ks s3.1
      have hdef : emitShiftedVarsEll a b (k :: ks) =
          let rest := emitShiftedVarsEll a s3.1 ks
          (rest.1, s3.2 :: rest.2) := rfl
      rw [hdef]; dsimp only
      refine ⟨h1.1.trans (h2.1.trans (h3.1.trans hih.1)),
        by rw [hih.2.1, h3.2.1, h2.2.1, h1.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h3.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq h3.2.2.1, h3.2.2.2.1, h2.1.evalWire_eq h1.2.2.1, h1.2.2.2.1,
          h2.2.2.2.1, hih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq h3.2.2.1, h3.2.2.2.2, h2.1.wireDeg_eq h1.2.2.1,
            h1.2.2.2.2, h2.2.2.2.2]; simp
        · exact hih.2.2.2.2.2 w hw'

/-- Variable-shift circuit on `Fin ℓ`: maps `z_k ↦ z_k + a_k` in `C.numGates + 3 * ℓ + 3` gates. -/
def shiftCircuitEll {F : Type} [CommRing F] {ℓ : Nat}
    (a : Fin ℓ → F) (C : AlgCircuit F ℓ) : AlgCircuit F ℓ :=
  let b0 := AlgBuilder.init F ℓ
  let sZ := emitShiftedVarsEll a b0 (List.finRange ℓ)
  let varWires : Fin ℓ → Nat := fun k => sZ.2.getD k.val 0
  let sOut := sZ.1.embedCircuit C varWires
  sOut.1.toCircuit sOut.2

/-- Exact specification of `shiftCircuitEll`. -/
theorem shiftCircuitEll_spec {F : Type} [CommRing F] {ℓ : Nat}
    (a : Fin ℓ → F) (C : AlgCircuit F ℓ) :
    (shiftCircuitEll a C).toMvPoly = shiftHom a C.toMvPoly ∧
    (shiftCircuitEll a C).numGates = C.numGates + 3 * ℓ + 3 ∧
    (shiftCircuitEll a C).formalDegree ≤ C.formalDegree := by
  let b0 := AlgBuilder.init F ℓ
  have hinit := AlgBuilder.init_seeded F ℓ
  let sZ := emitShiftedVarsEll a b0 (List.finRange ℓ)
  have hsZ := emitShiftedVarsEll_spec a (List.finRange ℓ) b0
  have hzLen : sZ.2.length = ℓ := by rw [hsZ.2.2.1, List.length_finRange]
  let varWires : Fin ℓ → Nat := fun k => sZ.2.getD k.val 0
  have hz_eq : ∀ k : Fin ℓ, varWires k = sZ.2[k.val]'(hzLen.symm ▸ k.isLt) := fun k => by
    have hlt : k.val < sZ.2.length := hzLen.symm ▸ k.isLt
    simp only [varWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hvar_lt : ∀ k : Fin ℓ, varWires k < sZ.1.gates.length := fun k => by
    rw [hz_eq k]; exact hsZ.2.2.2.1 _ (List.getElem_mem _)
  have hvar_val : ∀ k : Fin ℓ, sZ.1.evalWire MvPolynomial.C MvPolynomial.X (varWires k) =
      MvPolynomial.X k + MvPolynomial.C (a k) := fun k => by
    rw [hz_eq k]
    have hm := congrArg (fun l => l[k.val]?) hsZ.2.2.2.2.1
    have hlt1 : k.val < sZ.2.length := hzLen.symm ▸ k.isLt
    have hlt2 : k.val < (List.finRange ℓ).length := by simp
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt1,
      List.getElem?_map, List.getElem?_eq_getElem hlt2] at hm
    simp only [Option.map_some, Option.some.injEq, List.getElem_finRange] at hm
    exact hm
  have hvar_deg : ∀ k : Fin ℓ, sZ.1.wireDeg (varWires k) ≤ 1 := fun k => by
    rw [hz_eq k]; exact hsZ.2.2.2.2.2 _ (List.getElem_mem _)
  have hsOut := AlgBuilder.embedCircuit_spec (hinit.1.mono hsZ.1) C varWires hvar_lt
    MvPolynomial.C MvPolynomial.X
  refine ⟨?_, ?_, ?_⟩
  · change (sZ.1.embedCircuit C varWires).1.evalWire MvPolynomial.C MvPolynomial.X
      (sZ.1.embedCircuit C varWires).2 = _
    rw [hsOut.2.2.2.1, ← C.eval₂Hom_toMvPoly]
    change MvPolynomial.bind₁ _ C.toMvPoly = _
    unfold shiftHom; rw [show (fun v => sZ.1.evalWire MvPolynomial.C MvPolynomial.X (varWires v)) =
      (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) from funext hvar_val]
  · change (sZ.1.embedCircuit C varWires).1.gates.length = _
    rw [hsOut.2.1, hsZ.2.1, List.length_finRange, hinit.2]; omega
  · change (sZ.1.embedCircuit C varWires).1.wireDeg (sZ.1.embedCircuit C varWires).2 ≤ _
    simpa only [Nat.mul_one] using hsOut.2.2.2.2 1 hvar_deg

/-- `shiftHom (-a)` is a left inverse of `shiftHom a`. -/
theorem shiftHom_neg_comp {F : Type} [CommRing F] {ℓ : Nat} (a : Fin ℓ → F)
    (p : MvPolynomial (Fin ℓ) F) :
    shiftHom (-a) (shiftHom a p) = p := by
  have heq : (shiftHom (-a)).comp (shiftHom a) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.coe_comp, Function.comp_apply, shiftHom, MvPolynomial.bind₁_X_right,
      map_add, MvPolynomial.bind₁_C_right, Pi.neg_apply, map_neg, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun heq p

/-! ### Shared-Builder Strassen Homogenized Evaluator & Newton–Hensel Iteration -/

/-- A homogeneous wire vector of degree bound `D` is a tuple of `D + 1` wire indices in an
`AlgBuilder F ℓ`, where entry `k` represents homogeneous degree `k`. -/
abbrev HomogVec (D : Nat) := Fin (D + 1) → Nat

/-- Default all-zero homogeneous wire vector (all entries point to seeded wire `0`). -/
def zeroHomogVec (D : Nat) : HomogVec D := fun _ => 0

private def emitHomogAddStep {F : Type} {ℓ D : Nat} (v₁ v₂ : HomogVec D)
    (b : AlgBuilder F ℓ) : List (Fin (D + 1)) → AlgBuilder F ℓ × List Nat
  | [] => (b, [])
  | k :: ks =>
      let s1 := b.emitAdd (v₁ k) (v₂ k)
      let rest := emitHomogAddStep v₁ v₂ s1.1 ks
      (rest.1, s1.2 :: rest.2)

private theorem emitHomogAddStep_spec {F : Type} [CommRing F] {ℓ D : Nat}
    (v₁ v₂ : HomogVec D) :
    ∀ (ks : List (Fin (D + 1))) (b : AlgBuilder F ℓ),
      (∀ k : Fin (D + 1), v₁ k < b.gates.length) → (∀ k : Fin (D + 1), v₂ k < b.gates.length) →
      let res := emitHomogAddStep v₁ v₂ b ks
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + ks.length ∧
      res.2.length = ks.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ idx (hidx : idx < ks.length),
        let k := ks[idx]'hidx
        let w := res.2.getD idx 0
        res.1.evalWire MvPolynomial.C MvPolynomial.X w =
          b.evalWire MvPolynomial.C MvPolynomial.X (v₁ k) +
          b.evalWire MvPolynomial.C MvPolynomial.X (v₂ k) ∧
        res.1.wireDeg w = max (b.wireDeg (v₁ k)) (b.wireDeg (v₂ k)))
  | [], b, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, fun _ h => by cases h⟩
      intro _ h; simp [emitHomogAddStep] at h
  | k :: ks, b, hv1, hv2 => by
      have ha := b.emitAdd_spec (v₁ k) (v₂ k) MvPolynomial.C MvPolynomial.X
      set s1 := b.emitAdd (v₁ k) (v₂ k)
      have hih := emitHomogAddStep_spec v₁ v₂ ks s1.1
        (fun j => Nat.lt_of_lt_of_le (hv1 j) ha.1.length_le)
        (fun j => Nat.lt_of_lt_of_le (hv2 j) ha.1.length_le)
      have hdef : emitHomogAddStep v₁ v₂ b (k :: ks) =
          let rest := emitHomogAddStep v₁ v₂ s1.1 ks
          (rest.1, s1.2 :: rest.2) := rfl
      rw [hdef]; dsimp only
      refine ⟨ha.1.trans hih.1, by rw [hih.2.1, ha.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le ha.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            exact ⟨by rw [hih.1.evalWire_eq ha.2.2.1]; exact ha.2.2.2.1,
              by rw [hih.1.wireDeg_eq ha.2.2.1]; exact ha.2.2.2.2⟩
        | succ r =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            have h := hih.2.2.2.2 r (Nat.lt_of_succ_lt_succ hidx)
            dsimp only at h
            rw [ha.1.evalWire_eq (hv1 _), ha.1.evalWire_eq (hv2 _),
              ha.1.wireDeg_eq (hv1 _), ha.1.wireDeg_eq (hv2 _)] at h
            exact h

/-- Emit the homogeneous-component sum of two `HomogVec D` wire tuples in `D + 1` gates. -/
def emitHomogAdd {F : Type} {ℓ D : Nat} (b : AlgBuilder F ℓ) (v₁ v₂ : HomogVec D) :
    AlgBuilder F ℓ × HomogVec D :=
  let res := emitHomogAddStep v₁ v₂ b (List.finRange (D + 1))
  (res.1, fun k => res.2.getD k.val 0)

private def emitConvProducts {F : Type} {ℓ D : Nat} (v₁ v₂ : HomogVec D)
    (k : Fin (D + 1)) (b : AlgBuilder F ℓ) : List (Fin (k.val + 1)) → AlgBuilder F ℓ × List Nat
  | [] => (b, [])
  | r :: rs =>
      let i₁ : Fin (D + 1) := ⟨r.val, by omega⟩
      let i₂ : Fin (D + 1) := ⟨k.val - r.val, by omega⟩
      let s1 := b.emitMul (v₁ i₁) (v₂ i₂)
      let rest := emitConvProducts v₁ v₂ k s1.1 rs
      (rest.1, s1.2 :: rest.2)

private theorem emitConvProducts_spec {F : Type} [CommRing F] {ℓ D : Nat}
    (v₁ v₂ : HomogVec D) (k : Fin (D + 1)) :
    ∀ (rs : List (Fin (k.val + 1))) (b : AlgBuilder F ℓ),
      (∀ j : Fin (D + 1), v₁ j < b.gates.length) → (∀ j : Fin (D + 1), v₂ j < b.gates.length) →
      (∀ j : Fin (D + 1), b.wireDeg (v₁ j) ≤ j.val) →
      (∀ j : Fin (D + 1), b.wireDeg (v₂ j) ≤ j.val) →
      let res := emitConvProducts v₁ v₂ k b rs
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + rs.length ∧
      res.2.length = rs.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (res.2.map (res.1.evalWire MvPolynomial.C MvPolynomial.X)).sum =
        (rs.map fun r =>
          b.evalWire MvPolynomial.C MvPolynomial.X (v₁ ⟨r.val, by omega⟩) *
          b.evalWire MvPolynomial.C MvPolynomial.X (v₂ ⟨k.val - r.val, by omega⟩)).sum ∧
      (∀ w ∈ res.2, res.1.wireDeg w ≤ k.val)
  | [], b, _, _, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, rfl, ?_⟩
      · intro _ h; simp [emitConvProducts] at h
      · intro _ h; simp [emitConvProducts] at h
  | r :: rs, b, hv1, hv2, hd1, hd2 => by
      let i₁ : Fin (D + 1) := ⟨r.val, by omega⟩
      let i₂ : Fin (D + 1) := ⟨k.val - r.val, by omega⟩
      have hm := b.emitMul_spec (v₁ i₁) (v₂ i₂) MvPolynomial.C MvPolynomial.X
      set s1 := b.emitMul (v₁ i₁) (v₂ i₂)
      have hih := emitConvProducts_spec v₁ v₂ k rs s1.1
        (fun j => Nat.lt_of_lt_of_le (hv1 j) hm.1.length_le)
        (fun j => Nat.lt_of_lt_of_le (hv2 j) hm.1.length_le)
        (fun j => by rw [hm.1.wireDeg_eq (hv1 j)]; exact hd1 j)
        (fun j => by rw [hm.1.wireDeg_eq (hv2 j)]; exact hd2 j)
      have hdef : emitConvProducts v₁ v₂ k b (r :: rs) =
          let rest := emitConvProducts v₁ v₂ k s1.1 rs
          (rest.1, s1.2 :: rest.2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hm.1.trans hih.1, by rw [hih.2.1, hm.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le hm.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons, List.sum_cons]
        rw [hih.1.evalWire_eq hm.2.2.1, hm.2.2.2.1, hih.2.2.2.2.1]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun r' _ => ?_)
        rw [hm.1.evalWire_eq (hv1 _), hm.1.evalWire_eq (hv2 _)]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq hm.2.2.1, hm.2.2.2.2]
          have h1 := hd1 i₁; have h2 := hd2 i₂
          have hr : r.val ≤ k.val := Nat.lt_succ_iff.mp r.isLt
          have hi1 : i₁.val = r.val := rfl
          have hi2 : i₂.val = k.val - r.val := rfl
          omega
        · exact hih.2.2.2.2.2 w hw'

private def emitHomogMulStep {F : Type} {ℓ D : Nat} (v₁ v₂ : HomogVec D)
    (b : AlgBuilder F ℓ) : List (Fin (D + 1)) → AlgBuilder F ℓ × List Nat
  | [] => (b, [])
  | k :: ks =>
      let s1 := emitConvProducts v₁ v₂ k b (List.finRange (k.val + 1))
      let s2 := s1.1.emitSum s1.2
      let rest := emitHomogMulStep v₁ v₂ s2.1 ks
      (rest.1, s2.2 :: rest.2)

private theorem emitHomogMulStep_spec {F : Type} [CommRing F] {ℓ D : Nat}
    (v₁ v₂ : HomogVec D) (f₁ f₂ : MvPolynomial (Fin ℓ) F) :
    ∀ (ks : List (Fin (D + 1))) {b : AlgBuilder F ℓ}, b.Seeded →
      (∀ j : Fin (D + 1), v₁ j < b.gates.length) → (∀ j : Fin (D + 1), v₂ j < b.gates.length) →
      (∀ j : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (v₁ j) =
        MvPolynomial.homogeneousComponent j.val f₁) →
      (∀ j : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (v₂ j) =
        MvPolynomial.homogeneousComponent j.val f₂) →
      (∀ j : Fin (D + 1), b.wireDeg (v₁ j) ≤ j.val) →
      (∀ j : Fin (D + 1), b.wireDeg (v₂ j) ≤ j.val) →
      let res := emitHomogMulStep v₁ v₂ b ks
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + ks.length * (2 * (D + 1)) ∧
      res.2.length = ks.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ idx (hidx : idx < ks.length),
        let k := ks[idx]'hidx
        let w := res.2.getD idx 0
        res.1.evalWire MvPolynomial.C MvPolynomial.X w =
          MvPolynomial.homogeneousComponent k.val (f₁ * f₂) ∧
        res.1.wireDeg w ≤ k.val)
  | [], b, _, _, _, _, _, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitHomogMulStep], rfl, ?_, fun _ h => by cases h⟩
      intro _ h; simp [emitHomogMulStep] at h
  | k :: ks, b, hs, hv1, hv2, he1, he2, hd1, hd2 => by
      have h1 := emitConvProducts_spec v₁ v₂ k (List.finRange (k.val + 1)) b hv1 hv2 hd1 hd2
      set s1 := emitConvProducts v₁ v₂ k b (List.finRange (k.val + 1))
      have h2 := AlgBuilder.emitSum_spec s1.2 (hs.mono h1.1) h1.2.2.2.1 MvPolynomial.C MvPolynomial.X
      set s2 := s1.1.emitSum s1.2
      have hpre : b.IsPrefix s2.1 := h1.1.trans h2.1
      have hih := emitHomogMulStep_spec v₁ v₂ f₁ f₂ ks (hs.mono hpre)
        (fun j => Nat.lt_of_lt_of_le (hv1 j) hpre.length_le)
        (fun j => Nat.lt_of_lt_of_le (hv2 j) hpre.length_le)
        (fun j => by rw [hpre.evalWire_eq (hv1 j)]; exact he1 j)
        (fun j => by rw [hpre.evalWire_eq (hv2 j)]; exact he2 j)
        (fun j => by rw [hpre.wireDeg_eq (hv1 j)]; exact hd1 j)
        (fun j => by rw [hpre.wireDeg_eq (hv2 j)]; exact hd2 j)
      have hs2_val : s2.1.evalWire MvPolynomial.C MvPolynomial.X s2.2 =
          MvPolynomial.homogeneousComponent k.val (f₁ * f₂) := by
        rw [h2.2.2.2.1, h1.2.2.2.2.1, homogeneousComponent_mul]
        have hmap : ((List.finRange (k.val + 1)).map fun r =>
            b.evalWire MvPolynomial.C MvPolynomial.X (v₁ ⟨r.val, by omega⟩) *
            b.evalWire MvPolynomial.C MvPolynomial.X (v₂ ⟨k.val - r.val, by omega⟩)).sum =
            ∑ r : Fin (k.val + 1),
              MvPolynomial.homogeneousComponent r.val f₁ *
              MvPolynomial.homogeneousComponent (k.val - r.val) f₂ := by
          rw [← Fin.sum_univ_def]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [he1, he2]
        rw [hmap, Fin.sum_univ_eq_sum_range
          (fun i => MvPolynomial.homogeneousComponent i f₁ * MvPolynomial.homogeneousComponent (k.val - i) f₂)]
      have hdef : emitHomogMulStep v₁ v₂ b (k :: ks) =
          ((emitHomogMulStep v₁ v₂ s2.1 ks).1,
            s2.2 :: (emitHomogMulStep v₁ v₂ s2.1 ks).2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hpre.trans hih.1, ?_, by simp [hih.2.2.1], ?_, ?_⟩
      · have ha : s1.1.gates.length = b.gates.length + (k.val + 1) := by
          simpa [s1] using h1.2.1
        have hb : s2.1.gates.length = s1.1.gates.length + s1.2.length := h2.2.1
        have hc : s1.2.length = k.val + 1 := by simpa [s1] using h1.2.2.1
        have hd : (emitHomogMulStep v₁ v₂ s2.1 ks).1.gates.length ≤
            s2.1.gates.length + ks.length * (2 * (D + 1)) := hih.2.1
        have hkle : k.val + 1 ≤ D + 1 := k.isLt
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h2.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            exact ⟨by rw [hih.1.evalWire_eq h2.2.2.1]; exact hs2_val,
              by rw [hih.1.wireDeg_eq h2.2.2.1]; exact h2.2.2.2.2 k.val h1.2.2.2.2.2⟩
        | succ r =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            exact hih.2.2.2.2 r (Nat.lt_of_succ_lt_succ hidx)

/-- Emit the homogeneous-component Cauchy product of two `HomogVec D` wire tuples in at most
`2 * (D + 1)^2` gates, preserving `wireDeg (out k) ≤ k`. -/
def emitHomogMul {F : Type} {ℓ D : Nat} (b : AlgBuilder F ℓ) (v₁ v₂ : HomogVec D) :
    AlgBuilder F ℓ × HomogVec D :=
  let res := emitHomogMulStep v₁ v₂ b (List.finRange (D + 1))
  (res.1, fun k => res.2.getD k.val 0)

/-- Shared-builder Strassen homogenization of a circuit `Q : AlgCircuit F (ℓ + 1)` with input `0`
bound to homogeneous wire vector `hy : HomogVec D` and inputs `1 .. ℓ` bound to variable wires
`zWires : Fin ℓ → Nat`. Every gate of `Q` adds at most `2 * (D + 1)^2` gates, independent of
the history size of `b`. -/
private def emitHomogGates {F : Type} {ℓ D : Nat} (hy : HomogVec D) (zWires : Fin ℓ → Nat) :
    List (AlgGate F (ℓ + 1)) → AlgBuilder F ℓ → List (HomogVec D) →
      AlgBuilder F ℓ × List (HomogVec D)
  | [], b, vecs => (b, vecs)
  | g :: gs, b, vecs =>
      let step : AlgBuilder F ℓ × HomogVec D := match g with
        | .const r =>
            let s1 := b.emitConst r
            (s1.1, fun k => if k.val = 0 then s1.2 else 0)
        | .var v =>
            Fin.cases (b, hy)
              (fun j => (b, fun k => if k.val = 1 then zWires j else 0)) v
        | .add i j =>
            emitHomogAdd b (vecs.getD i (zeroHomogVec D)) (vecs.getD j (zeroHomogVec D))
        | .mul i j =>
            emitHomogMul b (vecs.getD i (zeroHomogVec D)) (vecs.getD j (zeroHomogVec D))
      emitHomogGates hy zWires gs step.1 (vecs ++ [step.2])

/-- Embed `Q : AlgCircuit F (ℓ + 1)` into builder `b : AlgBuilder F ℓ` in Strassen homogenized form
up to total degree `D`, evaluating `w` at `hy` and `z` at `zWires`. -/
def emitHomogEmbed {F : Type} {ℓ D : Nat} (b : AlgBuilder F ℓ)
    (Q : AlgCircuit F (ℓ + 1)) (hy : HomogVec D) (zWires : Fin ℓ → Nat) :
    AlgBuilder F ℓ × HomogVec D :=
  let res := emitHomogGates hy zWires Q.gates b []
  (res.1, res.2.getD Q.out (zeroHomogVec D))

private theorem getD_snoc_cases {α : Type} (xs : List α) (y d : α) (idx : Nat) :
    (xs ++ [y]).getD idx d =
      if idx < xs.length then xs.getD idx d else if idx = xs.length then y else d := by
  by_cases h1 : idx < xs.length
  · simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : idx = xs.length
    · subst h2
      simp only [lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    · have hge : (xs ++ [y]).length ≤ idx := by simp; omega
      simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hge, Option.getD_none]

private theorem emitHomogGates_spec {F : Type} [CommRing F] {ℓ D : Nat}
    (yPoly : MvPolynomial (Fin ℓ) F) (hy : HomogVec D) (zWires : Fin ℓ → Nat) :
    ∀ (gs : List (AlgGate F (ℓ + 1))) (b : AlgBuilder F ℓ)
      (vecs : List (HomogVec D)) (vals : List (MvPolynomial (Fin ℓ) F)),
      b.Seeded →
      (∀ k : Fin (D + 1), hy k < b.gates.length) →
      (∀ k : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hy k) =
        MvPolynomial.homogeneousComponent k.val yPoly) →
      (∀ k : Fin (D + 1), b.wireDeg (hy k) ≤ k.val) →
      (∀ j : Fin ℓ, zWires j < b.gates.length) →
      (∀ j : Fin ℓ, b.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j) →
      (∀ j : Fin ℓ, b.wireDeg (zWires j) ≤ 1) →
      vecs.length = vals.length →
      (∀ idx (k : Fin (D + 1)), (vecs.getD idx (zeroHomogVec D)) k < b.gates.length) →
      (∀ idx (k : Fin (D + 1)), b.evalWire MvPolynomial.C MvPolynomial.X
        ((vecs.getD idx (zeroHomogVec D)) k) =
        MvPolynomial.homogeneousComponent k.val (vals.getD idx 0)) →
      (∀ idx (k : Fin (D + 1)), b.wireDeg ((vecs.getD idx (zeroHomogVec D)) k) ≤ k.val) →
      let res := emitHomogGates hy zWires gs b vecs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + gs.length * (2 * (D + 1) ^ 2) ∧
      (∀ idx (k : Fin (D + 1)), (res.2.getD idx (zeroHomogVec D)) k < res.1.gates.length) ∧
      (∀ idx (k : Fin (D + 1)), res.1.evalWire MvPolynomial.C MvPolynomial.X
        ((res.2.getD idx (zeroHomogVec D)) k) =
        MvPolynomial.homogeneousComponent k.val
          ((evalAlgGates MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) vals gs).getD idx 0)) ∧
      (∀ idx (k : Fin (D + 1)), res.1.wireDeg ((res.2.getD idx (zeroHomogVec D)) k) ≤ k.val)
  | [], b, vecs, vals, _, _, _, _, _, _, _, _, hlt, hev, hdeg =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitHomogGates], hlt, hev, hdeg⟩
  | g :: gs, b, vecs, vals, hs, hhy_lt, hhy_ev, hhy_deg, hz_lt, hz_ev, hz_deg,
      hlen, hlt, hev, hdeg => by
      have hb0 := hs.base_wires MvPolynomial.C MvPolynomial.X
      let newVal := evalAlgGate MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) vals g
      let step : AlgBuilder F ℓ × HomogVec D := match g with
        | .const r =>
            let s1 := b.emitConst r
            (s1.1, fun k => if k.val = 0 then s1.2 else 0)
        | .var v =>
            Fin.cases (b, hy)
              (fun j => (b, fun k => if k.val = 1 then zWires j else 0)) v
        | .add i j =>
            emitHomogAdd b (vecs.getD i (zeroHomogVec D)) (vecs.getD j (zeroHomogVec D))
        | .mul i j =>
            emitHomogMul b (vecs.getD i (zeroHomogVec D)) (vecs.getD j (zeroHomogVec D))
      have hstep : b.IsPrefix step.1 ∧
          step.1.gates.length ≤ b.gates.length + 2 * (D + 1) ^ 2 ∧
          (∀ k : Fin (D + 1), step.2 k < step.1.gates.length) ∧
          (∀ k : Fin (D + 1), step.1.evalWire MvPolynomial.C MvPolynomial.X (step.2 k) =
            MvPolynomial.homogeneousComponent k.val newVal) ∧
          (∀ k : Fin (D + 1), step.1.wireDeg (step.2 k) ≤ k.val) := by
        have hpos_sq : 1 ≤ 2 * (D + 1) ^ 2 := by
          have : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow 2 (D + 1) (Nat.succ_pos D)
          omega
        cases g with
        | const r =>
            dsimp only [step, newVal, evalAlgGate]
            have hc := b.emitConst_spec r MvPolynomial.C MvPolynomial.X
            have hb0' := (hs.mono hc.1).base_wires MvPolynomial.C MvPolynomial.X
            refine ⟨hc.1, by rw [hc.2.1]; omega, fun k => ?_, fun k => ?_, fun k => ?_⟩
            · split_ifs
              · exact hc.2.2.1
              · omega
            · split_ifs with hk0
              · rw [hk0, hc.2.2.2.1, MvPolynomial.homogeneousComponent_zero, MvPolynomial.coeff_C]
                simp only [↓reduceIte]
              · rw [hb0'.2.1]
                symm
                exact MvPolynomial.homogeneousComponent_eq_zero k.val _
                  (by rw [MvPolynomial.totalDegree_C]; omega)
            · split_ifs
              · rw [hc.2.2.2.2]; exact Nat.zero_le _
              · rw [hb0'.2.2.2.2.1]; exact Nat.zero_le _
        | var v =>
            dsimp only [step, newVal, evalAlgGate]
            refine Fin.cases ?_ (fun j => ?_) v
            · simp only [Fin.cases_zero, Fin.cons_zero]
              exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, hhy_lt, hhy_ev, hhy_deg⟩
            · simp only [Fin.cases_succ, Fin.cons_succ]
              refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, fun k => ?_, fun k => ?_,
                fun k => ?_⟩
              · split_ifs
                · exact hz_lt j
                · omega
              · split_ifs with hk1
                · rw [hk1, hz_ev j]
                  exact (MvPolynomial.homogeneousComponent_eq_self
                    (MvPolynomial.isHomogeneous_X F j)).symm
                · rw [hb0.2.1]
                  symm
                  rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X F j)]
                  simp [hk1]
              · split_ifs with hk1
                · rw [hk1]; exact hz_deg j
                · rw [hb0.2.2.2.2.1]; exact Nat.zero_le _
        | add i j =>
            dsimp only [step, newVal, evalAlgGate, emitHomogAdd]
            have ha := emitHomogAddStep_spec (vecs.getD i (zeroHomogVec D))
              (vecs.getD j (zeroHomogVec D)) (List.finRange (D + 1)) b (hlt i) (hlt j)
            set resA := emitHomogAddStep (vecs.getD i (zeroHomogVec D))
              (vecs.getD j (zeroHomogVec D)) b (List.finRange (D + 1))
            have hlenA : resA.2.length = D + 1 := by rw [ha.2.2.1, List.length_finRange]
            have hgetA : ∀ k : Fin (D + 1), resA.2.getD k.val 0 = resA.2[k.val]'(hlenA.symm ▸ k.isLt) :=
              fun k => by
                have hltA : k.val < resA.2.length := hlenA.symm ▸ k.isLt
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltA, Option.getD_some]
            refine ⟨ha.1, ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
            · rw [ha.2.1, List.length_finRange]
              have hsq : D + 1 ≤ (D + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self _
              omega
            · rw [hgetA k]; exact ha.2.2.2.1 _ (List.getElem_mem _)
            · have hk := (ha.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).1
              let fr := List.finRange (D + 1)
              have hfin : fr[k.val]'(by dsimp only [fr]; rw [List.length_finRange]; exact k.isLt) = k := by
                ext; simp [fr]
              change resA.1.evalWire MvPolynomial.C MvPolynomial.X (resA.2.getD k.val 0) = _ at hk
              rw [hfin] at hk
              rw [hk, hev i k, hev j k, map_add]
            · have hk := (ha.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).2
              let fr := List.finRange (D + 1)
              have hfin : fr[k.val]'(by dsimp only [fr]; rw [List.length_finRange]; exact k.isLt) = k := by
                ext; simp [fr]
              change resA.1.wireDeg (resA.2.getD k.val 0) = _ at hk
              rw [hfin] at hk
              rw [hk]; exact max_le (hdeg i k) (hdeg j k)
        | mul i j =>
            dsimp only [step, newVal, evalAlgGate, emitHomogMul]
            have hm := emitHomogMulStep_spec (vecs.getD i (zeroHomogVec D))
              (vecs.getD j (zeroHomogVec D)) (vals.getD i 0) (vals.getD j 0)
              (List.finRange (D + 1)) hs (hlt i) (hlt j) (hev i) (hev j) (hdeg i) (hdeg j)
            set resM := emitHomogMulStep (vecs.getD i (zeroHomogVec D))
              (vecs.getD j (zeroHomogVec D)) b (List.finRange (D + 1))
            have hlenM : resM.2.length = D + 1 := by rw [hm.2.2.1, List.length_finRange]
            have hgetM : ∀ k : Fin (D + 1), resM.2.getD k.val 0 = resM.2[k.val]'(hlenM.symm ▸ k.isLt) :=
              fun k => by
                have hltM : k.val < resM.2.length := hlenM.symm ▸ k.isLt
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltM, Option.getD_some]
            refine ⟨hm.1, ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
            · have h1 := hm.2.1
              rw [List.length_finRange] at h1
              have hsq : (D + 1) * (2 * (D + 1)) = 2 * (D + 1) ^ 2 := by ring
              omega
            · rw [hgetM k]; exact hm.2.2.2.1 _ (List.getElem_mem _)
            · have hk := (hm.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).1
              simpa [List.getElem_finRange] using hk
            · have hk := (hm.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).2
              simpa [List.getElem_finRange] using hk
      have hb_st := (hs.mono hstep.1).base_wires MvPolynomial.C MvPolynomial.X
      have hih := emitHomogGates_spec yPoly hy zWires gs step.1 (vecs ++ [step.2])
        (vals ++ [newVal]) (hs.mono hstep.1)
        (fun k => Nat.lt_of_lt_of_le (hhy_lt k) hstep.1.length_le)
        (fun k => by rw [hstep.1.evalWire_eq (hhy_lt k)]; exact hhy_ev k)
        (fun k => by rw [hstep.1.wireDeg_eq (hhy_lt k)]; exact hhy_deg k)
        (fun j => Nat.lt_of_lt_of_le (hz_lt j) hstep.1.length_le)
        (fun j => by rw [hstep.1.evalWire_eq (hz_lt j)]; exact hz_ev j)
        (fun j => by rw [hstep.1.wireDeg_eq (hz_lt j)]; exact hz_deg j)
        (by simp [hlen])
        (fun idx k => by
          rw [getD_snoc_cases]
          split_ifs with h1 h2
          · exact Nat.lt_of_lt_of_le (hlt idx k) hstep.1.length_le
          · exact hstep.2.2.1 k
          · dsimp only [zeroHomogVec]; omega)
        (fun idx k => by
          rw [getD_snoc_cases, getD_snoc_cases, hlen]
          split_ifs with h1 h2
          · rw [hstep.1.evalWire_eq (hlt idx k), hev idx k]
          · exact hstep.2.2.2.1 k
          · dsimp only [zeroHomogVec]; rw [hb_st.2.1, map_zero])
        (fun idx k => by
          rw [getD_snoc_cases]
          split_ifs with h1 h2
          · rw [hstep.1.wireDeg_eq (hlt idx k)]; exact hdeg idx k
          · exact hstep.2.2.2.2 k
          · dsimp only [zeroHomogVec]; rw [hb_st.2.2.2.2.1]; exact Nat.zero_le _)
      have hdef : emitHomogGates hy zWires (g :: gs) b vecs =
          emitHomogGates hy zWires gs step.1 (vecs ++ [step.2]) := rfl
      refine ⟨hstep.1.trans hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      have h1 := hstep.2.1; have h2 := hih.2.1
      rw [hdef, List.length_cons, Nat.succ_mul]
      omega

/-- Exact specification of `emitHomogEmbed`: computes the homogeneous parts `0 .. D` of
`(finSuccEquiv F ℓ Q.toMvPoly).eval yPoly` in at most `Q.numGates * (2 * (D + 1)^2)` gates. -/
theorem emitHomogEmbed_spec {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) (Q : AlgCircuit F (ℓ + 1))
    (yPoly : MvPolynomial (Fin ℓ) F) (hy : HomogVec D) (zWires : Fin ℓ → Nat)
    (hhy_lt : ∀ k : Fin (D + 1), hy k < b.gates.length)
    (hhy_ev : ∀ k : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hy k) =
      MvPolynomial.homogeneousComponent k.val yPoly)
    (hhy_deg : ∀ k : Fin (D + 1), b.wireDeg (hy k) ≤ k.val)
    (hz_lt : ∀ j : Fin ℓ, zWires j < b.gates.length)
    (hz_ev : ∀ j : Fin ℓ, b.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j)
    (hz_deg : ∀ j : Fin ℓ, b.wireDeg (zWires j) ≤ 1) :
    let res := emitHomogEmbed b Q hy zWires
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + Q.numGates * (2 * (D + 1) ^ 2) ∧
    (∀ k : Fin (D + 1), res.2 k < res.1.gates.length) ∧
    (∀ k : Fin (D + 1), res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 k) =
      MvPolynomial.homogeneousComponent k.val ((MvPolynomial.finSuccEquiv F ℓ Q.toMvPoly).eval yPoly)) ∧
    (∀ k : Fin (D + 1), res.1.wireDeg (res.2 k) ≤ k.val) := by
  have hb0 := hs.base_wires MvPolynomial.C MvPolynomial.X
  have hmain := emitHomogGates_spec yPoly hy zWires Q.gates b [] [] hs
    hhy_lt hhy_ev hhy_deg hz_lt hz_ev hz_deg rfl
    (fun _ _ => by change 0 < b.gates.length; have := hb0.1; omega)
    (fun _ _ => by
      simp only [List.getD_nil, zeroHomogVec, map_zero]
      exact hb0.2.1)
    (fun _ _ => by
      simp only [List.getD_nil, zeroHomogVec]
      rw [hb0.2.2.2.2.1]; exact Nat.zero_le _)
  have heval_eq : (evalAlgGates MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) [] Q.gates).getD Q.out 0 =
      (MvPolynomial.finSuccEquiv F ℓ Q.toMvPoly).eval yPoly := by
    change Q.evalHom MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) = _
    rw [← Q.eval₂Hom_toMvPoly]
    have haux : ∀ P : MvPolynomial (Fin (ℓ + 1)) F,
        (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons yPoly MvPolynomial.X)) P =
        (MvPolynomial.finSuccEquiv F ℓ P).eval yPoly := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp [finSuccEquiv_C]
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.eval_add, ih₁, ih₂]
      | mul_X p v ih =>
          rw [map_mul, map_mul, Polynomial.eval_mul, ih]
          refine congrArg (_ * ·) ?_
          refine Fin.cases ?_ (fun j => ?_) v
          · simp [MvPolynomial.finSuccEquiv_X_zero]
          · simp [MvPolynomial.finSuccEquiv_X_succ]
    exact haux Q.toMvPoly
  dsimp only [emitHomogEmbed]
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1 Q.out, ?_, hmain.2.2.2.2 Q.out⟩
  intro k
  rw [hmain.2.2.2.1 Q.out k, heval_eq]

private def emitNewtonUpdateStep {F : Type} {ℓ D : Nat} (cInvWire : Nat)
    (hy hQ : HomogVec D) (b : AlgBuilder F ℓ) : List (Fin (D + 1)) → AlgBuilder F ℓ × List Nat
  | [] => (b, [])
  | k :: ks =>
      let s1 := b.emitMul cInvWire (hQ k)
      let s2 := s1.1.emitSub (hy k) s1.2
      let rest := emitNewtonUpdateStep cInvWire hy hQ s2.1 ks
      (rest.1, s2.2 :: rest.2)

private theorem emitNewtonUpdateStep_spec {F : Type} [Field F] {ℓ D : Nat}
    (cInv : F) (cInvWire : Nat) (hy hQ : HomogVec D) (yPoly qEval : MvPolynomial (Fin ℓ) F) :
    ∀ (ks : List (Fin (D + 1))) {b : AlgBuilder F ℓ}, b.Seeded →
      cInvWire < b.gates.length →
      b.evalWire MvPolynomial.C MvPolynomial.X cInvWire = MvPolynomial.C cInv →
      b.wireDeg cInvWire = 0 →
      (∀ k : Fin (D + 1), hy k < b.gates.length) →
      (∀ k : Fin (D + 1), hQ k < b.gates.length) →
      (∀ k : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hy k) =
        MvPolynomial.homogeneousComponent k.val yPoly) →
      (∀ k : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hQ k) =
        MvPolynomial.homogeneousComponent k.val qEval) →
      (∀ k : Fin (D + 1), b.wireDeg (hy k) ≤ k.val) →
      (∀ k : Fin (D + 1), b.wireDeg (hQ k) ≤ k.val) →
      let res := emitNewtonUpdateStep cInvWire hy hQ b ks
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 3 * ks.length ∧
      res.2.length = ks.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ idx (hidx : idx < ks.length),
        let k := ks[idx]'hidx
        let w := res.2.getD idx 0
        res.1.evalWire MvPolynomial.C MvPolynomial.X w =
          MvPolynomial.homogeneousComponent k.val (truncDeg D (yPoly - MvPolynomial.C cInv * qEval)) ∧
        res.1.wireDeg w ≤ k.val)
  | [], b, _, _, _, _, _, _, _, _, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, fun _ h => by cases h⟩
      intro _ h; simp [emitNewtonUpdateStep] at h
  | k :: ks, b, hs, hc_lt, hc_ev, hc_deg, hylt, hQlt, hyev, hQev, hydeg, hQdeg => by
      have h1 := b.emitMul_spec cInvWire (hQ k) MvPolynomial.C MvPolynomial.X
      set s1 := b.emitMul cInvWire (hQ k)
      have h2 := AlgBuilder.emitSub_spec (hs.mono h1.1)
        (Nat.lt_of_lt_of_le (hylt k) h1.1.length_le) s1.2 MvPolynomial.C MvPolynomial.X
      set s2 := s1.1.emitSub (hy k) s1.2
      have hpre : b.IsPrefix s2.1 := h1.1.trans h2.1
      have hih := emitNewtonUpdateStep_spec cInv cInvWire hy hQ yPoly qEval ks (hs.mono hpre)
        (Nat.lt_of_lt_of_le hc_lt hpre.length_le)
        (by rw [hpre.evalWire_eq hc_lt]; exact hc_ev)
        (by rw [hpre.wireDeg_eq hc_lt]; exact hc_deg)
        (fun j => Nat.lt_of_lt_of_le (hylt j) hpre.length_le)
        (fun j => Nat.lt_of_lt_of_le (hQlt j) hpre.length_le)
        (fun j => by rw [hpre.evalWire_eq (hylt j)]; exact hyev j)
        (fun j => by rw [hpre.evalWire_eq (hQlt j)]; exact hQev j)
        (fun j => by rw [hpre.wireDeg_eq (hylt j)]; exact hydeg j)
        (fun j => by rw [hpre.wireDeg_eq (hQlt j)]; exact hQdeg j)
      have hdef : emitNewtonUpdateStep cInvWire hy hQ b (k :: ks) =
          let rest := emitNewtonUpdateStep cInvWire hy hQ s2.1 ks
          (rest.1, s2.2 :: rest.2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hpre.trans hih.1, by rw [hih.2.1, h2.2.1, h1.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h2.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            refine ⟨?_, ?_⟩
            · rw [hih.1.evalWire_eq h2.2.2.1, h2.2.2.2.1, h1.1.evalWire_eq (hylt k),
                h1.2.2.2.1, hyev k, hc_ev, hQev k]
              have hkD : k.val ≤ D := Nat.lt_succ_iff.mp k.isLt
              rw [homogeneousComponent_truncDeg]
              simp only [hkD, ↓reduceIte]
              rw [
                map_sub, MvPolynomial.homogeneousComponent_C_mul]
            · rw [hih.1.wireDeg_eq h2.2.2.1, h2.2.2.2.2, h1.1.wireDeg_eq (hylt k),
                h1.2.2.2.2, hc_deg, Nat.zero_add]
              exact max_le (hydeg k) (hQdeg k)
        | succ r =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            exact hih.2.2.2.2 r (Nat.lt_of_succ_lt_succ hidx)

/-- Perform `steps` shared-builder Newton–Hensel iterations on `Q̃`. -/
def emitNewtonIter {F : Type} {ℓ D : Nat} (Q : AlgCircuit F (ℓ + 1))
    (cInvWire : Nat) (zWires : Fin ℓ → Nat) :
    Nat → AlgBuilder F ℓ → HomogVec D → AlgBuilder F ℓ × HomogVec D
  | 0, b, hy => (b, hy)
  | t + 1, b, hy =>
      let sQ := emitHomogEmbed b Q hy zWires
      let sUp := emitNewtonUpdateStep cInvWire hy sQ.2 sQ.1 (List.finRange (D + 1))
      let hyNext : HomogVec D := fun k => sUp.2.getD k.val 0
      emitNewtonIter Q cInvWire zWires t sUp.1 hyNext

/-- Reference polynomial sequence `y_t` of the modified Newton–Hensel iteration. -/
noncomputable def newtonPolySeq {F : Type} [Field F] {ℓ : Nat} (D : Nat)
    (q : Polynomial (MvPolynomial (Fin ℓ) F)) (c : F) (y0 : MvPolynomial (Fin ℓ) F) :
    Nat → MvPolynomial (Fin ℓ) F
  | 0 => y0
  | t + 1 =>
      let prev := newtonPolySeq D q c y0 t
      truncDeg D (prev - MvPolynomial.C c⁻¹ * q.eval prev)

private theorem emitNewtonIter_spec {F : Type} [Field F] {ℓ D : Nat}
    (Q : AlgCircuit F (ℓ + 1)) (c : F) (cInvWire : Nat) (zWires : Fin ℓ → Nat) :
    ∀ (steps : Nat) (b : AlgBuilder F ℓ) (hy : HomogVec D) (y0 : MvPolynomial (Fin ℓ) F),
      b.Seeded →
      cInvWire < b.gates.length →
      b.evalWire MvPolynomial.C MvPolynomial.X cInvWire = MvPolynomial.C c⁻¹ →
      b.wireDeg cInvWire = 0 →
      (∀ j : Fin ℓ, zWires j < b.gates.length) →
      (∀ j : Fin ℓ, b.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j) →
      (∀ j : Fin ℓ, b.wireDeg (zWires j) ≤ 1) →
      (∀ k : Fin (D + 1), hy k < b.gates.length) →
      (∀ k : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hy k) =
        MvPolynomial.homogeneousComponent k.val y0) →
      (∀ k : Fin (D + 1), b.wireDeg (hy k) ≤ k.val) →
      let res := emitNewtonIter Q cInvWire zWires steps b hy
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤
        b.gates.length + steps * (Q.numGates * (2 * (D + 1) ^ 2) + 3 * (D + 1)) ∧
      (∀ k : Fin (D + 1), res.2 k < res.1.gates.length) ∧
      (∀ k : Fin (D + 1), res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 k) =
        MvPolynomial.homogeneousComponent k.val
          (newtonPolySeq D (MvPolynomial.finSuccEquiv F ℓ Q.toMvPoly) c y0 steps)) ∧
      (∀ k : Fin (D + 1), res.1.wireDeg (res.2 k) ≤ k.val)
  | 0, b, hy, y0, _, _, _, _, _, _, _, hylt, hyev, hydeg =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitNewtonIter], hylt, hyev, hydeg⟩
  | t + 1, b, hy, y0, hs, hc_lt, hc_ev, hc_deg, hz_lt, hz_ev, hz_deg, hylt, hyev, hydeg => by
      have hQ := emitHomogEmbed_spec hs Q y0 hy zWires hylt hyev hydeg hz_lt hz_ev hz_deg
      set sQ := emitHomogEmbed b Q hy zWires
      have hUp := emitNewtonUpdateStep_spec c⁻¹ cInvWire hy sQ.2 y0
        ((MvPolynomial.finSuccEquiv F ℓ Q.toMvPoly).eval y0) (List.finRange (D + 1))
        (hs.mono hQ.1)
        (Nat.lt_of_lt_of_le hc_lt hQ.1.length_le)
        (by rw [hQ.1.evalWire_eq hc_lt]; exact hc_ev)
        (by rw [hQ.1.wireDeg_eq hc_lt]; exact hc_deg)
        (fun k => Nat.lt_of_lt_of_le (hylt k) hQ.1.length_le) hQ.2.2.1
        (fun k => by rw [hQ.1.evalWire_eq (hylt k)]; exact hyev k) hQ.2.2.2.1
        (fun k => by rw [hQ.1.wireDeg_eq (hylt k)]; exact hydeg k) hQ.2.2.2.2
      set sUp := emitNewtonUpdateStep cInvWire hy sQ.2 sQ.1 (List.finRange (D + 1))
      have hUpLen : sUp.2.length = D + 1 := by rw [hUp.2.2.1, List.length_finRange]
      let hyNext : HomogVec D := fun k => sUp.2.getD k.val 0
      have hget : ∀ k : Fin (D + 1), hyNext k = sUp.2[k.val]'(hUpLen.symm ▸ k.isLt) := fun k => by
        have hlt : k.val < sUp.2.length := hUpLen.symm ▸ k.isLt
        simp only [hyNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hpre : b.IsPrefix sUp.1 := hQ.1.trans hUp.1
      let y1 := truncDeg D (y0 - MvPolynomial.C c⁻¹ * (MvPolynomial.finSuccEquiv F ℓ Q.toMvPoly).eval y0)
      have hih := emitNewtonIter_spec Q c cInvWire zWires t sUp.1 hyNext y1 (hs.mono hpre)
        (Nat.lt_of_lt_of_le hc_lt hpre.length_le)
        (by rw [hpre.evalWire_eq hc_lt]; exact hc_ev)
        (by rw [hpre.wireDeg_eq hc_lt]; exact hc_deg)
        (fun j => Nat.lt_of_lt_of_le (hz_lt j) hpre.length_le)
        (fun j => by rw [hpre.evalWire_eq (hz_lt j)]; exact hz_ev j)
        (fun j => by rw [hpre.wireDeg_eq (hz_lt j)]; exact hz_deg j)
        (fun k => by rw [hget k]; exact hUp.2.2.2.1 _ (List.getElem_mem _))
        (fun k => by
          have hk := (hUp.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).1
          simpa [hyNext, List.getElem_finRange, y1] using hk)
        (fun k => by
          have hk := (hUp.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).2
          simpa [hyNext, List.getElem_finRange] using hk)
      have hseq : ∀ s : Nat,
          newtonPolySeq D (MvPolynomial.finSuccEquiv F ℓ Q.toMvPoly) c y1 s =
          newtonPolySeq D (MvPolynomial.finSuccEquiv F ℓ Q.toMvPoly) c y0 (s + 1) := by
        intro s
        induction s with
        | zero => rfl
        | succ s ihs =>
            simp only [newtonPolySeq, ihs]
      dsimp only [emitNewtonIter]
      refine ⟨hpre.trans hih.1, ?_, hih.2.2.1, ?_, hih.2.2.2.2⟩
      · have h1 : sQ.1.gates.length ≤ b.gates.length + Q.numGates * (2 * (D + 1) ^ 2) := hQ.2.1
        have h2 : sUp.1.gates.length = sQ.1.gates.length + 3 * (D + 1) := by
          simpa [sUp] using hUp.2.1
        have h3 : (emitNewtonIter Q cInvWire zWires t sUp.1 hyNext).1.gates.length ≤
            sUp.1.gates.length + t * (Q.numGates * (2 * (D + 1) ^ 2) + 3 * (D + 1)) := hih.2.1
        change (emitNewtonIter Q cInvWire zWires t sUp.1 hyNext).1.gates.length ≤ _
        rw [Nat.succ_mul]
        omega
      · intro k; rw [hih.2.2.2.1 k, hseq t]

/-- Convergence of `newtonPolySeq`: after `D` steps, `newtonPolySeq D q c (C (eval 0 p)) D = p`
whenever `p.totalDegree ≤ D`, `q.eval p = 0`, and `eval 0 (q'.eval p) = c ≠ 0`. -/
theorem newtonPolySeq_converges {F : Type} [Field F] {ℓ D : Nat}
    (q : Polynomial (MvPolynomial (Fin ℓ) F)) (p : MvPolynomial (Fin ℓ) F)
    {c : F} (hc : c ≠ 0) (hpdeg : p.totalDegree ≤ D)
    (hroot : q.eval p = 0) (hder0 : MvPolynomial.eval 0 (q.derivative.eval p) = c) :
    newtonPolySeq D q c (MvPolynomial.C (MvPolynomial.eval 0 p)) D = p := by
  have hvan : ∀ t : Nat, t ≤ D →
      VanishesBelow (t + 1) (p - newtonPolySeq D q c (MvPolynomial.C (MvPolynomial.eval 0 p)) t) := by
    intro t
    induction t with
    | zero =>
        intro _
        apply vanishesBelow_one_of_eval_zero
        simp [newtonPolySeq]
    | succ t ih =>
        intro ht
        exact hensel_newton_step_vanishes q p _ hc hroot hder0
          (ih (Nat.le_of_succ_le ht)) (Nat.lt_of_succ_le ht)
  have hdeg_seq : ∀ t : Nat,
      (newtonPolySeq D q c (MvPolynomial.C (MvPolynomial.eval 0 p)) t).totalDegree ≤ D := by
    intro t
    cases t with
    | zero =>
        simp only [newtonPolySeq, MvPolynomial.totalDegree_C, Nat.zero_le]
    | succ t =>
        simp only [newtonPolySeq, truncDeg]
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k hk => ?_)
        have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine le_trans ?_ hkD
        exact (MvPolynomial.homogeneousComponent_isHomogeneous k _).totalDegree_le
  symm
  exact eq_of_vanishesBelow_of_deg_le hpdeg (hdeg_seq D) (hvan D (le_refl D))

/-- **Constructive Hensel–Newton Root Circuit (`hensel_newton_root_circuit`):**
Over any characteristic-zero field `F`, given a circuit `C_Q : AlgCircuit F (ℓ + 1)` with
`C_Q.toMvPoly ≠ 0` and `(finSuccEquiv F ℓ C_Q.toMvPoly).eval p = 0`, constructs an explicit
circuit `C_p : AlgCircuit F ℓ` computing `p` with `C_p.formalDegree ≤ p.totalDegree` and explicit
polynomial size in `(C_Q.numGates, C_Q.formalDegree, p.totalDegree, ℓ)`. -/
theorem hensel_newton_root_circuit {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    (p : MvPolynomial (Fin ℓ) F) (C_Q : AlgCircuit F (ℓ + 1))
    (hQ_nz : C_Q.toMvPoly ≠ 0)
    (hQ_root : (MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly).eval p = 0) :
    ∃ C_p : AlgCircuit F ℓ,
      C_p.toMvPoly = p ∧
      C_p.formalDegree ≤ p.totalDegree ∧
      C_p.numGates ≤
        p.totalDegree *
          (((C_Q.formalDegree + 1) * (C_Q.numGates + 3 * C_Q.formalDegree + 4) + 4 * ℓ + 8) *
            (2 * (p.totalDegree + 1) ^ 2) + 3 * (p.totalDegree + 1)) +
          p.totalDegree + 4 * ℓ + 9 := by
  let q := MvPolynomial.finSuccEquiv F ℓ C_Q.toMvPoly
  have hq_nz : q ≠ 0 := fun h0 =>
    hQ_nz ((MvPolynomial.finSuccEquiv F ℓ).injective (by simpa [q] using h0))
  obtain ⟨r, _, hr0, hr1⟩ := exists_simple_root_deriv q hq_nz p hQ_root
  let d := C_Q.formalDegree
  let Q_r := derivWCircuit d r C_Q
  have hQr := derivWCircuit_spec d r C_Q (le_refl d)
  let q_r := MvPolynomial.finSuccEquiv F ℓ Q_r.toMvPoly
  have hqr_eq : q_r = Polynomial.derivative^[r] q := hQr.1
  have hqr_root : q_r.eval p = 0 := by rw [hqr_eq]; exact hr0
  have hqr_der_nz : q_r.derivative.eval p ≠ 0 := by
    rw [hqr_eq, ← Function.iterate_succ_apply' Polynomial.derivative r q]; exact hr1
  obtain ⟨a, _, ha_nz⟩ := schwartz_zippel_charZero_exists hqr_der_nz
  let c : F := MvPolynomial.eval a (q_r.derivative.eval p)
  have hc : c ≠ 0 := ha_nz
  let pTilde : MvPolynomial (Fin ℓ) F := shiftHom a p
  have hpTilde_deg : pTilde.totalDegree ≤ p.totalDegree := by
    have hdeg1 : ∀ k : Fin ℓ, (MvPolynomial.X k + MvPolynomial.C (a k) : MvPolynomial (Fin ℓ) F).totalDegree ≤ 1 :=
      fun k => le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (totalDegree_X_le k) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
    simpa [pTilde, shiftHom, Nat.mul_one] using totalDegree_bind₁_le _ 1 hdeg1 p
  let QTilde : AlgCircuit F (ℓ + 1) := shiftZCircuitRec a Q_r
  have hQTilde := shiftZCircuitRec_spec a Q_r
  let qTilde := MvPolynomial.finSuccEquiv F ℓ QTilde.toMvPoly
  have hqTilde_root : qTilde.eval pTilde = 0 := by
    dsimp only [qTilde, pTilde]
    rw [hQTilde.1, Polynomial.eval_map]
    have hev : Polynomial.eval₂ (shiftHom a).toRingHom ((shiftHom a).toRingHom p) q_r =
        (shiftHom a).toRingHom (q_r.eval p) :=
      (Polynomial.hom_eval₂ q_r (RingHom.id _) (shiftHom a).toRingHom p).symm
    change Polynomial.eval₂ (shiftHom a).toRingHom ((shiftHom a).toRingHom p) q_r = 0
    rw [hev, hqr_root, map_zero]
  have hqTilde_der0 : MvPolynomial.eval 0 (qTilde.derivative.eval pTilde) = c := by
    dsimp only [qTilde, pTilde]
    rw [hQTilde.1, Polynomial.derivative_map, Polynomial.eval_map]
    have hev : Polynomial.eval₂ (shiftHom a).toRingHom ((shiftHom a).toRingHom p) q_r.derivative =
        (shiftHom a).toRingHom (q_r.derivative.eval p) :=
      (Polynomial.hom_eval₂ q_r.derivative (RingHom.id _) (shiftHom a).toRingHom p).symm
    change MvPolynomial.eval 0
      (Polynomial.eval₂ (shiftHom a).toRingHom ((shiftHom a).toRingHom p) q_r.derivative) = c
    rw [hev]
    change MvPolynomial.eval 0 (MvPolynomial.bind₁
      (fun k : Fin ℓ => MvPolynomial.X k + MvPolynomial.C (a k)) (q_r.derivative.eval p)) = c
    rw [eval_bind₁]
    dsimp only [c]; congr 2; funext k; simp
  -- Build `C_pTilde` via shared-builder Strassen-homogenized Newton–Hensel iteration.
  let D := p.totalDegree
  let b0 := AlgBuilder.init F ℓ
  have hinit := AlgBuilder.init_seeded F ℓ
  let sZ := emitVarList b0 (List.finRange ℓ)
  have hsZ := emitVarList_spec MvPolynomial.C MvPolynomial.X (List.finRange ℓ) b0
  have hzLen : sZ.2.length = ℓ := by rw [hsZ.2.2.1, List.length_finRange]
  let zWires : Fin ℓ → Nat := fun j => sZ.2.getD j.val 0
  have hz_eq : ∀ j : Fin ℓ, zWires j = sZ.2[j.val]'(hzLen.symm ▸ j.isLt) := fun j => by
    have hlt : j.val < sZ.2.length := hzLen.symm ▸ j.isLt
    simp only [zWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  let sCinv := sZ.1.emitConst c⁻¹
  have hsCinv := sZ.1.emitConst_spec c⁻¹ MvPolynomial.C MvPolynomial.X
  let sY0 := sCinv.1.emitConst (MvPolynomial.eval 0 pTilde)
  have hsY0 := sCinv.1.emitConst_spec (MvPolynomial.eval 0 pTilde) MvPolynomial.C MvPolynomial.X
  have hpre0 : b0.IsPrefix sY0.1 := hsZ.1.trans (hsCinv.1.trans hsY0.1)
  have hsY0_seeded : sY0.1.Seeded := hinit.1.mono hpre0
  have hbY0 := hsY0_seeded.base_wires MvPolynomial.C MvPolynomial.X
  let hy0 : HomogVec D := fun k => if k.val = 0 then sY0.2 else 0
  have hIter := emitNewtonIter_spec QTilde c sCinv.2 zWires D sY0.1 hy0
    (MvPolynomial.C (MvPolynomial.eval 0 pTilde)) hsY0_seeded
    (Nat.lt_of_lt_of_le hsCinv.2.2.1 hsY0.1.length_le)
    (by rw [hsY0.1.evalWire_eq hsCinv.2.2.1]; exact hsCinv.2.2.2.1)
    (by rw [hsY0.1.wireDeg_eq hsCinv.2.2.1]; exact hsCinv.2.2.2.2)
    (fun j => Nat.lt_of_lt_of_le (by rw [hz_eq j]; exact hsZ.2.2.2.1 _ (List.getElem_mem _))
      (hsCinv.1.trans hsY0.1).length_le)
    (fun j => by
      have hltj : zWires j < sZ.1.gates.length := by
        rw [hz_eq j]; exact hsZ.2.2.2.1 _ (List.getElem_mem _)
      rw [(hsCinv.1.trans hsY0.1).evalWire_eq hltj, hz_eq j]
      have hm := congrArg (fun l => l[j.val]?) hsZ.2.2.2.2.1
      have hlt1 : j.val < sZ.2.length := hzLen.symm ▸ j.isLt
      have hlt2 : j.val < (List.finRange ℓ).length := by simp
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt1,
        List.getElem?_map, List.getElem?_eq_getElem hlt2] at hm
      simp only [Option.map_some, Option.some.injEq, List.getElem_finRange] at hm
      exact hm)
    (fun j => by
      have hltj : zWires j < sZ.1.gates.length := by
        rw [hz_eq j]; exact hsZ.2.2.2.1 _ (List.getElem_mem _)
      rw [(hsCinv.1.trans hsY0.1).wireDeg_eq hltj, hz_eq j]
      exact le_of_eq (hsZ.2.2.2.2.2 _ (List.getElem_mem _)))
    (fun k => by
      dsimp only [hy0]
      split_ifs
      · exact hsY0.2.2.1
      · have := hbY0.1; omega)
    (fun k => by
      dsimp only [hy0]
      split_ifs with hk0
      · rw [hk0, hsY0.2.2.2.1, MvPolynomial.homogeneousComponent_zero, MvPolynomial.coeff_C]
        simp only [↓reduceIte]
      · rw [hbY0.2.1]; symm
        exact MvPolynomial.homogeneousComponent_eq_zero k.val _
          (by rw [MvPolynomial.totalDegree_C]; omega))
    (fun k => by
      dsimp only [hy0]
      split_ifs
      · rw [hsY0.2.2.2.2]; exact Nat.zero_le _
      · rw [hbY0.2.2.2.2.1]; exact Nat.zero_le _)
  set sIter := emitNewtonIter QTilde sCinv.2 zWires D sY0.1 hy0
  let sumWires : List Nat := (List.finRange (D + 1)).map sIter.2
  have hsSum := AlgBuilder.emitSum_spec sumWires (hsY0_seeded.mono hIter.1)
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
      exact hIter.2.2.1 k)
    MvPolynomial.C MvPolynomial.X
  let C_pTilde : AlgCircuit F ℓ := (sIter.1.emitSum sumWires).1.toCircuit (sIter.1.emitSum sumWires).2
  have hCpTilde_poly : C_pTilde.toMvPoly = pTilde := by
    change (sIter.1.emitSum sumWires).1.evalWire MvPolynomial.C MvPolynomial.X
      (sIter.1.emitSum sumWires).2 = pTilde
    rw [hsSum.2.2.2.1]
    have hmap : (sumWires.map (sIter.1.evalWire MvPolynomial.C MvPolynomial.X)).sum =
        ∑ k : Fin (D + 1), MvPolynomial.homogeneousComponent k.val
          (newtonPolySeq D qTilde c (MvPolynomial.C (MvPolynomial.eval 0 pTilde)) D) := by
      dsimp only [sumWires]
      rw [List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => hIter.2.2.2.1 k
    rw [hmap, newtonPolySeq_converges qTilde pTilde hc hpTilde_deg hqTilde_root hqTilde_der0,
      Fin.sum_univ_eq_sum_range (fun k => MvPolynomial.homogeneousComponent k pTilde)]
    exact truncDeg_eq_self hpTilde_deg
  have hCpTilde_deg : C_pTilde.formalDegree ≤ D := by
    change (sIter.1.emitSum sumWires).1.wireDeg (sIter.1.emitSum sumWires).2 ≤ D
    refine hsSum.2.2.2.2 D fun w hw => ?_
    rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
    exact le_trans (hIter.2.2.2.2 k) (Nat.lt_succ_iff.mp k.isLt)
  -- Shift back `z ↦ z - a` to recover `p`!
  let C_p : AlgCircuit F ℓ := shiftCircuitEll (-a) C_pTilde
  have hCp := shiftCircuitEll_spec (-a) C_pTilde
  refine ⟨C_p, ?_, le_trans hCp.2.2 hCpTilde_deg, ?_⟩
  · rw [hCp.1, hCpTilde_poly]; exact shiftHom_neg_comp a p
  · rw [hCp.2.1]
    change (sIter.1.emitSum sumWires).1.gates.length + 3 * ℓ + 3 ≤ _
    have h1 : (sIter.1.emitSum sumWires).1.gates.length = sIter.1.gates.length + sumWires.length :=
      hsSum.2.1
    have h2 : sIter.1.gates.length ≤
        sY0.1.gates.length + D * (QTilde.numGates * (2 * (D + 1) ^ 2) + 3 * (D + 1)) := hIter.2.1
    have h3 : sumWires.length = D + 1 := by simp [sumWires]
    have h4 : sY0.1.gates.length = ℓ + 5 := by
      rw [hsY0.2.1, hsCinv.2.1, hsZ.2.1, List.length_finRange, hinit.2]; omega
    have hQr_g : Q_r.numGates ≤ (d + 1) * (C_Q.numGates + 3 * d + 4) + ℓ + 4 := hQr.2.1
    have hQT_g : QTilde.numGates = Q_r.numGates + 3 * ℓ + 4 := hQTilde.2.1
    have hQT_bd : QTilde.numGates ≤ (d + 1) * (C_Q.numGates + 3 * d + 4) + 4 * ℓ + 8 := by omega
    have hmul_le : D * (QTilde.numGates * (2 * (D + 1) ^ 2) + 3 * (D + 1)) ≤
        D * (((d + 1) * (C_Q.numGates + 3 * d + 4) + 4 * ℓ + 8) * (2 * (D + 1) ^ 2) +
          3 * (D + 1)) := by
      refine Nat.mul_le_mul_left D (Nat.add_le_add_right (Nat.mul_le_mul_right _ hQT_bd) _)
    change (sIter.1.emitSum sumWires).1.gates.length + 3 * ℓ + 3 ≤
      D * (((d + 1) * (C_Q.numGates + 3 * d + 4) + 4 * ℓ + 8) * (2 * (D + 1) ^ 2) +
        3 * (D + 1)) + D + 4 * ℓ + 9
    omega

end StrassenHenselNewton

/-! ## Section 5: Kabanets–Impagliazzo Algebraic Hardness-to-`HSG` Theorems -/

section AlgebraicHardnessToHSG

/-- Explicit closed-form polynomial reconstruction size bound for the constructive characteristic-zero
Kabanets–Impagliazzo algebraic Nisan–Wigderson reconstruction. -/
def algNWReconSizeBound (m ℓ a D_p s_C D_C : Nat) : Nat :=
  let dQ := D_C * max 1 D_p
  let gQ := s_C + m * ((D_p + 1) ^ a * (2 * D_p + 3) + 1) + 4
  D_p * (((dQ + 1) * (gQ + 3 * dQ + 4) + 4 * ℓ + 8) * (2 * (D_p + 1) ^ 2) + 3 * (D_p + 1)) +
    D_p + 4 * ℓ + 10

/-- **Constructive Kabanets–Impagliazzo Reconstruction (`algNW_vanishing_implies_small_circuit`):**
Over any characteristic-zero field `F`, if a nonzero `m`-variate circuit `C` of size `≤ s_C` and
formal degree `≤ D_C` vanishes on `algNWHittingSet hS p T` where `D_C * p.totalDegree < |T|`,
then `p` has an explicit algebraic circuit `C_p : AlgCircuit F ℓ` of formal degree `≤ p.totalDegree`
and size `≤ algNWReconSizeBound m ℓ a p.totalDegree s_C D_C`. -/
theorem algNW_vanishing_implies_small_circuit {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) F) (C : AlgCircuit F m)
    (hC_nz : ¬ C.IsZeroPoly) (hC_size : C.size ≤ s_C) (hC_deg : C.formalDegree ≤ D_C)
    {T : Finset F} (hT : D_C * p.totalDegree < T.card)
    (hvanish : ∀ pt ∈ algNWHittingSet hS p T, C.eval pt = 0) :
    ∃ C_p : AlgCircuit F ℓ,
      C_p.toMvPoly = p ∧
      C_p.formalDegree ≤ p.totalDegree ∧
      C_p.size ≤ algNWReconSizeBound m ℓ a p.totalDegree s_C D_C := by
  have hC_mv : C.toMvPoly ≠ 0 := fun h0 => hC_nz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  have hformal := algNW_vanish_grid_implies_formal_zero hS p C hC_deg hT hvanish
  obtain ⟨C_Q, hQ_nz, hQ_root, hQ_gates, hQ_deg⟩ :=
    algNW_hybrid_witness_circuit hS p C hC_mv hformal
  obtain ⟨C_p, hCp_poly, hCp_deg, hCp_gates⟩ :=
    hensel_newton_root_circuit p C_Q hQ_nz hQ_root
  refine ⟨C_p, hCp_poly, hCp_deg, ?_⟩
  have hCg : C.numGates ≤ s_C := by unfold AlgCircuit.size AlgCircuit.numGates at *; omega
  have hQ_g_le : C_Q.numGates ≤ s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 4 :=
    by omega
  have hQ_d_le : C_Q.formalDegree ≤ D_C * max 1 p.totalDegree :=
    le_trans hQ_deg (Nat.mul_le_mul_right _ hC_deg)
  dsimp only [algNWReconSizeBound]
  set dQ := D_C * max 1 p.totalDegree
  set gQ := s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 4
  have hinner : (C_Q.formalDegree + 1) * (C_Q.numGates + 3 * C_Q.formalDegree + 4) ≤
      (dQ + 1) * (gQ + 3 * dQ + 4) :=
    Nat.mul_le_mul (Nat.add_le_add_right hQ_d_le 1) (by omega)
  have hmul_le : p.totalDegree *
      (((C_Q.formalDegree + 1) * (C_Q.numGates + 3 * C_Q.formalDegree + 4) + 4 * ℓ + 8) *
        (2 * (p.totalDegree + 1) ^ 2) + 3 * (p.totalDegree + 1)) ≤
      p.totalDegree *
      (((dQ + 1) * (gQ + 3 * dQ + 4) + 4 * ℓ + 8) *
        (2 * (p.totalDegree + 1) ^ 2) + 3 * (p.totalDegree + 1)) := by
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  unfold AlgCircuit.size AlgCircuit.numGates at *
  omega

/-- **Algebraic Hardness Implies Hitting-Set Generator (`hard_poly_implies_algNW_hsg`):**
Over any characteristic-zero field `F`, if `p : MvPolynomial (Fin ℓ) F` cannot be computed by any
algebraic circuit of formal degree `≤ p.totalDegree` and size `≤ algNWReconSizeBound m ℓ a D_p s_C D_C`,
then `algNWHittingSet hS p T` (`|T| > D_C * D_p`) is a hitting set of cardinality `≤ |T|^d` for
every nonzero `m`-variate circuit of size `≤ s_C` and formal degree `≤ D_C`. -/
theorem hard_poly_implies_algNW_hsg {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) F)
    (hhard : ∀ C_p : AlgCircuit F ℓ,
      C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
      algNWReconSizeBound m ℓ a p.totalDegree s_C D_C < C_p.size)
    {T : Finset F} (hT : D_C * p.totalDegree < T.card) :
    (algNWHittingSet hS p T).card ≤ T.card ^ d ∧
    IsHittingSetFor F (algNWHittingSet hS p T)
      (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C) := by
  refine ⟨card_algNWHittingSet_le hS p T, ?_⟩
  intro C ⟨hsize, hdeg⟩ hnz
  by_contra hnone
  push Not at hnone
  obtain ⟨C_p, hpoly, hdegp, hsizep⟩ :=
    algNW_vanishing_implies_small_circuit hS p C hnz hsize hdeg hT hnone
  exact Nat.not_lt_of_ge hsizep (hhard C_p hpoly hdegp)

/-- Enumerate all points of `gridPoints d (natCastGrid F B)` as an explicit `Fin ((B + 1)^d)` table. -/
def natGridPoint (F : Type) [CommRing F] (d B : Nat) (idx : Fin ((B + 1) ^ d)) : Fin d → F :=
  fun u => (((idx.val / (B + 1) ^ u.val) % (B + 1) : Nat) : F)

/-- Surjectivity of `natGridPoint F d B` onto `gridPoints d (natCastGrid F B)`. -/
theorem natGridPoint_surj {F : Type} [CommRing F] [DecidableEq F] :
    ∀ (d B : Nat) (y : Fin d → F), y ∈ gridPoints d (natCastGrid F B) →
      ∃ idx : Fin ((B + 1) ^ d), natGridPoint F d B idx = y
  | 0, B, y, _ => ⟨⟨0, by simp⟩, funext fun u => u.elim0⟩
  | d + 1, B, y, hy => by
      rw [mem_gridPoints] at hy
      obtain ⟨c0, hc0_mem, hc0_eq⟩ := Finset.mem_image.mp (hy 0)
      have hc0_lt : c0 < B + 1 := Finset.mem_range.mp hc0_mem
      have htail : Fin.tail y ∈ gridPoints d (natCastGrid F B) :=
        mem_gridPoints.mpr fun u => hy u.succ
      obtain ⟨idxT, hidxT⟩ := natGridPoint_surj d B (Fin.tail y) htail
      have hlt : c0 + (B + 1) * idxT.val < (B + 1) ^ (d + 1) := by
        rw [Nat.pow_succ]
        have h1 : idxT.val + 1 ≤ (B + 1) ^ d := idxT.isLt
        calc c0 + (B + 1) * idxT.val
            < (B + 1) + (B + 1) * idxT.val := Nat.add_lt_add_right hc0_lt _
          _ = (B + 1) * (idxT.val + 1) := by ring
          _ ≤ (B + 1) * (B + 1) ^ d := Nat.mul_le_mul_left _ h1
          _ = (B + 1) ^ d * (B + 1) := Nat.mul_comm _ _
      refine ⟨⟨c0 + (B + 1) * idxT.val, hlt⟩, funext fun u => ?_⟩
      refine Fin.cases ?_ (fun v => ?_) u
      · dsimp only [natGridPoint]
        simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hc0_lt]
        exact hc0_eq
      · dsimp only [natGridPoint]
        have hdiv : (c0 + (B + 1) * idxT.val) / (B + 1) ^ v.succ.val =
            idxT.val / (B + 1) ^ v.val := by
          rw [Fin.val_succ, Nat.pow_succ, Nat.mul_comm ((B + 1) ^ v.val) (B + 1),
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.succ_pos B),
            Nat.div_eq_of_lt hc0_lt, Nat.zero_add]
        rw [hdiv]
        exact congrFun hidxT v

/-- **Concrete Explicit `HSG` from `HardnessVsRandomnessNW.polyNWDesign` (`polyNW_hard_poly_implies_explicitHSG`):**
Instantiates `hard_poly_implies_algNW_hsg` with the algebraic finite-field Nisan–Wigderson design
`polyNWDesign` (`m = q^(a+1)`, `d = q^2`, `ℓ ≤ q`), packaging a complete `SchwartzZippelPIT.ExplicitHSG F`
hitting all circuits of `size ≤ sizeB n` and `formalDegree ≤ degB n` in `(degB n * D_p n + 1)^(q n ^ 2)`
points. -/
noncomputable def polyNW_hard_poly_implies_explicitHSG {F : Type} [Field F] [CharZero F]
    [DecidableEq F]
    (q ℓ a sizeB degB : Nat → Nat)
    (hq_prime : ∀ n, Nat.Prime (q n))
    (hℓ_le : ∀ n, ℓ n ≤ q n)
    (p : (n : Nat) → MvPolynomial (Fin (ℓ n)) F)
    (hhard : ∀ (n : Nat) (C_p : AlgCircuit F (ℓ n)),
      C_p.toMvPoly = p n → C_p.formalDegree ≤ (p n).totalDegree →
      algNWReconSizeBound (q n ^ (a n + 1)) (ℓ n) (a n) (p n).totalDegree (sizeB n) (degB n) <
        C_p.size) :
    ExplicitHSG F where
  numVars := fun n => q n ^ (a n + 1)
  sizeBound := sizeB
  degBound := degB
  card := fun n => (degB n * (p n).totalDegree + 1) ^ (q n ^ 2)
  pts := fun n idx =>
    algNWPoint (polyNWDesign_isNWDesign (a := a n) (hq_prime n) (hℓ_le n)) (p n)
      (natGridPoint F (q n ^ 2) (degB n * (p n).totalDegree) idx)
  hits := fun n C hsize hdeg hnz => by
    let hS := polyNWDesign_isNWDesign (a := a n) (hq_prime n) (hℓ_le n)
    let T := natCastGrid F (degB n * (p n).totalDegree)
    have hT : degB n * (p n).totalDegree < T.card := by
      rw [card_natCastGrid]; exact Nat.lt_succ_self _
    have hhsg := (hard_poly_implies_algNW_hsg hS (p n) (hhard n) hT).2 C ⟨hsize, hdeg⟩ hnz
    obtain ⟨pt, hpt_mem, hpt_nz⟩ := hhsg
    rcases Finset.mem_image.mp hpt_mem with ⟨y, hy_mem, rfl⟩
    obtain ⟨idx, hidx⟩ := natGridPoint_surj (q n ^ 2) (degB n * (p n).totalDegree) y hy_mem
    exact ⟨idx, by rwa [hidx]⟩

/-! ### Abstract General-Domain Factoring Interface (Positive Characteristic / Arbitrary Domains) -/

/-- Abstract algebraic circuit factoring bound over an arbitrary commutative ring `R`:
captures Kaltofen's polynomial-size circuit factoring theorem (`Q(p(z), z) = 0`, `Q ≠ 0` implies
a small circuit computing `p`) as a clean interface for general domains and finite fields where
inseparable roots can obstruct characteristic-zero Hensel–Newton lifting. -/
structure AlgebraicFactoringBound (R : Type) [CommRing R] where
  factorSizeBound : Nat → Nat → Nat → Nat → Nat
  factor_root_circuit :
    ∀ {ℓ : Nat} (p : MvPolynomial (Fin ℓ) R) (C_Q : AlgCircuit R (ℓ + 1)),
      C_Q.toMvPoly ≠ 0 →
      (MvPolynomial.finSuccEquiv R ℓ C_Q.toMvPoly).eval p = 0 →
      ∃ C_p : AlgCircuit R ℓ,
        C_p.toMvPoly = p ∧
        C_p.formalDegree ≤ p.totalDegree ∧
        C_p.size ≤ factorSizeBound ℓ p.totalDegree C_Q.size C_Q.formalDegree

/-- Characteristic-zero fields instantiate `AlgebraicFactoringBound F` unconditionally via our
constructive Lagrange-derivative + Strassen-homogenized Newton–Hensel lifting theorem. -/
noncomputable def charZeroFactoringBound (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    AlgebraicFactoringBound F where
  factorSizeBound := fun ℓ D_p s_Q d_Q =>
    D_p * (((d_Q + 1) * (s_Q + 3 * d_Q + 4) + 4 * ℓ + 8) * (2 * (D_p + 1) ^ 2) + 3 * (D_p + 1)) +
      D_p + 4 * ℓ + 10
  factor_root_circuit := fun {ℓ} p C_Q hQ_nz hQ_root => by
    obtain ⟨C_p, hp, hd, hg⟩ := hensel_newton_root_circuit p C_Q hQ_nz hQ_root
    refine ⟨C_p, hp, hd, ?_⟩
    unfold AlgCircuit.size AlgCircuit.numGates at *
    have hmul : (C_Q.formalDegree + 1) * (C_Q.gates.length + 3 * C_Q.formalDegree + 4) ≤
        (C_Q.formalDegree + 1) * (C_Q.gates.length + 1 + 3 * C_Q.formalDegree + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have houter : p.totalDegree *
        (((C_Q.formalDegree + 1) * (C_Q.gates.length + 3 * C_Q.formalDegree + 4) + 4 * ℓ + 8) *
          (2 * (p.totalDegree + 1) ^ 2) + 3 * (p.totalDegree + 1)) ≤
        p.totalDegree *
        (((C_Q.formalDegree + 1) * (C_Q.gates.length + 1 + 3 * C_Q.formalDegree + 4) + 4 * ℓ + 8) *
          (2 * (p.totalDegree + 1) ^ 2) + 3 * (p.totalDegree + 1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    omega

/-- **Abstract-Factoring Algebraic NW `HSG` Theorem (`algNW_abstract_factoring_hsg`):**
Over any characteristic-zero integral domain `R` equipped with an `AlgebraicFactoringBound R`
(including `ℤ`, `ℚ`, or any field via `charZeroFactoringBound`), hardness against circuits of size
`F.factorSizeBound ℓ D_p (s_C + m * ((D_p + 1)^a * (2 * D_p + 3) + 1) + 5) (D_C * max 1 D_p)`
yields an explicit hitting set `algNWHittingSet hS p T` of size `≤ |T|^d`. -/
theorem algNW_abstract_factoring_hsg {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [DecidableEq R] (FB : AlgebraicFactoringBound R)
    {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (p : MvPolynomial (Fin ℓ) R)
    (hmono : ∀ ℓ' dp s₁ s₂ d₁ d₂, s₁ ≤ s₂ → d₁ ≤ d₂ →
      FB.factorSizeBound ℓ' dp s₁ d₁ ≤ FB.factorSizeBound ℓ' dp s₂ d₂)
    (hhard : ∀ C_p : AlgCircuit R ℓ,
      C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
      FB.factorSizeBound ℓ p.totalDegree
        (s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 5)
        (D_C * max 1 p.totalDegree) < C_p.size)
    {T : Finset R} (hT : D_C * p.totalDegree < T.card) :
    (algNWHittingSet hS p T).card ≤ T.card ^ d ∧
    IsHittingSetFor R (algNWHittingSet hS p T)
      (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C) := by
  refine ⟨card_algNWHittingSet_le hS p T, ?_⟩
  intro C ⟨hsize, hdeg⟩ hnz
  by_contra hnone
  push Not at hnone
  have hC_mv : C.toMvPoly ≠ 0 := fun h0 => hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  have hformal := algNW_vanish_grid_implies_formal_zero hS p C hdeg hT hnone
  obtain ⟨C_Q, hQ_nz, hQ_root, hQ_gates, hQ_deg⟩ :=
    algNW_hybrid_witness_circuit hS p C hC_mv hformal
  obtain ⟨C_p, hpoly, hdegp, hsizep⟩ := FB.factor_root_circuit p C_Q hQ_nz hQ_root
  have hQ_s_le : C_Q.size ≤ s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 5 := by
    unfold AlgCircuit.size AlgCircuit.numGates at *; omega
  have hQ_d_le : C_Q.formalDegree ≤ D_C * max 1 p.totalDegree :=
    le_trans hQ_deg (Nat.mul_le_mul_right _ hdeg)
  have hle := le_trans hsizep (hmono ℓ p.totalDegree _ _ _ _ hQ_s_le hQ_d_le)
  exact Nat.not_lt_of_ge hle (hhard C_p hpoly hdegp)

end AlgebraicHardnessToHSG

end PNP.AlgebraicNisanWigdersonHSG
