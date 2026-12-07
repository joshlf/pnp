/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HeltonMcCulloughNCPositzCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Free Convex LMI Representability (`HM '12`, `HKM '12`) & Free Left-Ideal Nullstellensatz (`CHMN '13`)

This module formalizes free matrix convexity, monic linear matrix inequality (LMI) representability,
the Helton–Klep–McCullough convex Positivstellensatz, commutative Helton–Vinnikov rigidity, and
the Cimprič–Helton–McCullough–Nelson free real left-ideal Nullstellensatz:

1. **Matrix Convex Sets & Free Spectrahedra (`Section 1`):**
   - Defines matrix-convex tuple families `IsMatrixConvex` (closed under direct sums
     `tupleBlockDiag` and isometric compressions `tupleCompress V X := fun j => Vᵀ * X j * V`
     for `Vᵀ * V = 1`), proving `isMatrixConvex_implies_convex` (ordinary levelwise convexity).
   - Defines free semialgebraic domains `FreeSemialgDomain Q d`, symmetric monic linear pencils
     `evalMonicPencil L X := 1 + ∑ j, L j ⊗ₖ X j`, and `FreeSpectrahedron L d`, proving
     `freeSpectrahedron_isMatrixConvex` and finite intersection representability
     `freeSpectrahedron_inter` / `freeSpectrahedron_iInter_fin`.

2. **Degree-2 Matrix-Concave Schur LMI & Effros–Winkler Separation (`Section 2`):**
   - Proves **Schur-complement LMI representability (`matrixConcave_quad_eq_freeSpectrahedron` and
     `freeSemialgDomain_quad_list_eq_freeSpectrahedron`)**: every symmetric matrix-concave
     quadratic polynomial `c + ∑ a_j x_j - ∑ (∑ b_{k,j} x_j)^2` with `c > 0` defines at EVERY
     matrix dimension `d` the exact same domain as a single monic LMI of size `1 + r`.
   - Proves **Effros–Winkler / Helton–McCullough ('12, *Ann. Math. '12*,
     `doi:10.4007/annals.2012.176.2.6`) LMI separation and representation
     (`effros_winkler_lmi_separation`, `bounded_matrixConvex_eq_iInter_freeSpectrahedron`)**:
     every closed bounded matrix-convex set `K` containing `0` is an exact intersection of monic
     free spectrahedra, with `d × d` separating monic pencils built directly via Hahn–Banach
     cone separation, finite-rank orthonormal reduction, and spectral congruence.

3. **Helton–Klep–McCullough ('12, *Adv. Math. '12*, `doi:10.1016/j.aim.2012.04.028`) Convex
   Positivstellensatz & Free Spectrahedral Inclusion (`Section 3`):**
   - Proves `hkm12_convex_positivstellensatz` for arbitrary symmetric linear pencils
     `B₀ + ∑ B_j ⊗ X_j` nonnegative on a monic free spectrahedron `D_A` via Choi matrices
     (`B₀ = Sᵀ * S + ∑ V_tᵀ * V_t`, `B_j = ∑ V_tᵀ * A_j * V_t`, linear degree `1` and zero
     `q_i q_j` cross-products) and `hkm12_monic_ucp_inclusion` (exact unital completely positive
     characterization `∑ V_tᵀ * V_t = 1` for bounded `D_A` with `0 < m₁`, showing level-`m₂`
     inclusion already implies all-level inclusion).

4. **Commutative Helton–Vinnikov TV-Screen Rigidity Contrast (`Section 4`):**
   - Proves `tvScreen_not_matrixConvex_2x2` via an explicit rational `2 × 2` pair violating
     midpoint matrix convexity on `{1 - X^4 - Y^4 ≽ 0}`, and `tvScreen_no_comm_lmi_rep`: NO
     finite-size commutative monic LMI `1 + x A₁ + y A₂ ≽ 0` can represent the convex planar
     TV screen `{(x, y) : ℝ² | 1 - x^4 - y^4 ≥ 0}`.

5. **Cimprič–Helton–McCullough–Nelson ('13, *PLMS '13*, `doi:10.1112/plms/pds060`) Free Real
   Left-Ideal Nullstellensatz (`Section 5`):**
   - Proves `chmn13_leftIdeal_nullstellensatz`: for EVERY finitely generated left ideal `Q` in
     `FreeStarPoly ℝ α` and EVERY `p`, `p ∈ ⟨Q⟩` iff `(evalMat X p) *ᵥ v = 0` on every common
     real-matrix left zero `(X, v)` of `Q` (**zero real-radical / power needed**), contrasting
     cleanly with both the symmetric-matrix obstruction (`symMatrix_leftZero_x_sq_add_one`) and
     the commutative real-radical gaps (`comm_nilpotent_not_radical`, `comm_sum_sq_not_radical`).

## Prior-Art Credit

We explicitly credit `https://github.com/google-deepmind/formal-papers` (`FreeDuality.lean` for
`freeSpectrahedron_le_iff_exists_kraus` on already-linear pencils, `FreeSpectrahedra/Basic.lean`,
`FreeSpectrahedra/Inclusion.lean`, `MatrixPutinar.lean`, and `MatrixPutinarExt.lean`). Beyond that
prior art, this module formalizes matrix convexity `IsMatrixConvex` (`blockDiag` + isometric
compressions), degree-2 Schur LMI representability across all `d`, Effros–Winkler separation for
arbitrary bounded matrix-convex sets containing `0`, the exact `2 × 2` and general-size
Helton–Vinnikov TV-screen rigidity theorems, and the CHMN '13 Free Real Left-Ideal Nullstellensatz.
-/

namespace PNP.FreeConvexLMIRepresentability

open scoped BigOperators Matrix RealInnerProductSpace Kronecker
open Matrix PNP.HeltonMcCulloughNCPositz

/-! ## Section 1: Matrix Convexity, Free Semialgebraic Domains, & Monic Linear Pencils -/

section MatrixConvexity

/-- Symmetry predicate for a `g`-tuple of `d × d` real matrices: `∀ j, (X j)ᵀ = X j`. -/
def IsSymTuple {g d : Nat} (X : Fin g → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ j : Fin g, (X j)ᵀ = X j

/-- Equivalence between `IsSymTuple X` and `IsStarTuple id X` from Module 1. -/
lemma isSymTuple_iff_isStarTuple {g d : Nat} (X : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    IsSymTuple X ↔ IsStarTuple id X := by
  exact ⟨fun h j => (h j).symm, fun h j => (h j).symm⟩

/-- Free semialgebraic domain `D_Q(d)` of symmetric `d × d` matrix tuples making every
`q ∈ Q` positive semidefinite. -/
def FreeSemialgDomain {g : Nat} (Q : List (SymNCPoly ℝ g)) (d : Nat) :
    Set (Fin g → Matrix (Fin d) (Fin d) ℝ) :=
  { X | IsSymTuple X ∧ ∀ q ∈ Q, (evalMat X q).PosSemidef }

/-- Levelwise block-diagonal sum `X ⊕ Y` of matrix tuples of sizes `d₁` and `d₂`. -/
def tupleBlockDiag {g d₁ d₂ : Nat} (X : Fin g → Matrix (Fin d₁) (Fin d₁) ℝ)
    (Y : Fin g → Matrix (Fin d₂) (Fin d₂) ℝ) : Fin g → Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ :=
  fun j => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X j) 0 0 (Y j))

/-- Isometric column-orthonormal matrix condition `Vᵀ * V = 1`. -/
def IsIsoCompression {d k : Nat} (V : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  Vᵀ * V = 1

/-- Matrix compression `Vᵀ X V := fun j => Vᵀ * X j * V` of a `g`-tuple. -/
def tupleCompress {g d k : Nat} (V : Matrix (Fin d) (Fin k) ℝ)
    (X : Fin g → Matrix (Fin d) (Fin d) ℝ) : Fin g → Matrix (Fin k) (Fin k) ℝ :=
  fun j => Vᵀ * X j * V

/-- A graded family `K d ⊆ (Fin g → Matrix (Fin d) (Fin d) ℝ)` is **matrix convex** iff every
member is symmetric, and `K` is closed under block diagonals `tupleBlockDiag` and isometric
compressions `tupleCompress V` (`Vᵀ * V = 1`). -/
def IsMatrixConvex {g : Nat} (K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  (∀ d X, X ∈ K d → IsSymTuple X) ∧
  (∀ d₁ d₂ X Y, X ∈ K d₁ → Y ∈ K d₂ → tupleBlockDiag X Y ∈ K (d₁ + d₂)) ∧
  (∀ d k (V : Matrix (Fin d) (Fin k) ℝ), IsIsoCompression V → ∀ X ∈ K d, tupleCompress V X ∈ K k)

/-- `tupleBlockDiag` preserves symmetry. -/
lemma isSymTuple_tupleBlockDiag {g d₁ d₂ : Nat} {X : Fin g → Matrix (Fin d₁) (Fin d₁) ℝ}
    {Y : Fin g → Matrix (Fin d₂) (Fin d₂) ℝ} (hX : IsSymTuple X) (hY : IsSymTuple Y) :
    IsSymTuple (tupleBlockDiag X Y) := by
  intro j
  simp only [tupleBlockDiag, Matrix.transpose_reindex]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, hX j, hY j]
  rfl

/-- `tupleCompress` preserves symmetry. -/
lemma isSymTuple_tupleCompress {g d k : Nat} (V : Matrix (Fin d) (Fin k) ℝ)
    {X : Fin g → Matrix (Fin d) (Fin d) ℝ} (hX : IsSymTuple X) :
    IsSymTuple (tupleCompress V X) := by
  intro j
  simp only [tupleCompress, Matrix.transpose_mul, Matrix.transpose_transpose, hX j, Matrix.mul_assoc]

/-- Zero tuple is symmetric. -/
lemma isSymTuple_zero (g d : Nat) : IsSymTuple (0 : Fin g → Matrix (Fin d) (Fin d) ℝ) :=
  fun _ => Matrix.transpose_zero

/-- Clean standalone proof that `Wᵀ * M * W` is PSD for any real rectangular `W`. -/
lemma posSemidef_transpose_cong {n m : Type*} [Fintype n] [Fintype m]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (W : Matrix n m ℝ) :
    (Wᵀ * M * W).PosSemidef := by
  classical
  have hsym : (Wᵀ * M * W).IsHermitian := by
    change (Wᵀ * M * W)ᴴ = Wᵀ * M * W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      show Wᴴ = Wᵀ by ext i j; simp, show (Wᵀ)ᴴ = W by ext i j; simp,
      hM.isHermitian.eq, Matrix.mul_assoc]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x => ?_⟩
  have hid : star x ⬝ᵥ ((Wᵀ * M * W) *ᵥ x) = star (W *ᵥ x) ⬝ᵥ (M *ᵥ (W *ᵥ x)) := by
    rw [star_trivial, star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [hid]
  exact hM.dotProduct_mulVec_nonneg (W *ᵥ x)

/-- Finite sum of positive semidefinite matrices is positive semidefinite. -/
private lemma posSemidef_finset_sum {ι n : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix n n ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Block-diagonal matrix `fromBlocks A 0 0 D` is `PosSemidef` iff both `A` and `D` are `PosSemidef`. -/
lemma posSemidef_fromBlocks_diag_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hh, hq⟩
    have hsymA : A.IsHermitian := (Matrix.isHermitian_fromBlocks_iff.mp hh).1
    have hsymD : D.IsHermitian := (Matrix.isHermitian_fromBlocks_iff.mp hh).2.2.2
    refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymA, fun x => ?_⟩,
      Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymD, fun y => ?_⟩⟩
    · have hx := hq (Sum.elim x 0)
      simpa [dotProduct, Matrix.fromBlocks_mulVec, star_trivial] using hx
    · have hy := hq (Sum.elim 0 y)
      simpa [dotProduct, Matrix.fromBlocks_mulVec, star_trivial] using hy
  · rintro ⟨hA, hD⟩
    refine ⟨Matrix.IsHermitian.fromBlocks hA.isHermitian rfl hD.isHermitian, fun x => ?_⟩
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext i; cases i <;> rfl
    rw [hx, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hsum : star (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) ⬝ᵥ
        Sum.elim (A *ᵥ (x ∘ Sum.inl)) (D *ᵥ (x ∘ Sum.inr)) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hsum]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- Reindex equivalence preserves `PosSemidef`. -/
lemma posSemidef_reindex_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℝ) :
    (Matrix.reindex e e M).PosSemidef ↔ M.PosSemidef := by
  have h1 : Matrix.reindex e e M = M.submatrix e.symm e.symm := rfl
  rw [h1]
  exact ⟨fun h => by simpa using h.submatrix e, fun h => h.submatrix e.symm⟩

/-- Any matrix-convex family `K` is convex at every fixed dimension `d`. -/
theorem isMatrixConvex_implies_convex {g : Nat}
    {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)} (hK : IsMatrixConvex K) (d : Nat) :
    Convex ℝ (K d) := by
  intro X hX Y hY a b ha hb hab
  let V : Matrix (Fin (d + d)) (Fin d) ℝ :=
    Matrix.of fun r j => match finSumFinEquiv.symm r with
      | Sum.inl i => if i = j then Real.sqrt a else 0
      | Sum.inr i => if i = j then Real.sqrt b else 0
  have hV_iso : IsIsoCompression V := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← Fintype.sum_equiv (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d + d))
      (fun r => (V (finSumFinEquiv r) i) * (V (finSumFinEquiv r) j)) _ (fun _ => rfl),
      Fintype.sum_sum_type]
    simp only [V, Matrix.of_apply, Equiv.symm_apply_apply]
    have hL : (∑ k : Fin d, (if k = i then Real.sqrt a else 0) * (if k = j then Real.sqrt a else 0)) =
        if i = j then a else 0 := by
      by_cases hij : i = j
      · subst hij
        have hs : ∀ k : Fin d,
            (if k = i then Real.sqrt a else 0) * (if k = i then Real.sqrt a else 0) =
              if k = i then a else 0 := fun k => by
          by_cases hki : k = i <;> simp [hki, Real.mul_self_sqrt ha]
        simp_rw [hs]; simp
      · simp only [hij, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ => by
          by_cases hki : k = i
          · subst hki; simp [hij]
          · simp [hki]
    have hR : (∑ k : Fin d, (if k = i then Real.sqrt b else 0) * (if k = j then Real.sqrt b else 0)) =
        if i = j then b else 0 := by
      by_cases hij : i = j
      · subst hij
        have hs : ∀ k : Fin d,
            (if k = i then Real.sqrt b else 0) * (if k = i then Real.sqrt b else 0) =
              if k = i then b else 0 := fun k => by
          by_cases hki : k = i <;> simp [hki, Real.mul_self_sqrt hb]
        simp_rw [hs]; simp
      · simp only [hij, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ => by
          by_cases hki : k = i
          · subst hki; simp [hij]
          · simp [hki]
    rw [hL, hR]
    by_cases hij : i = j <;> simp [hij, hab]
  have hcomp := hK.2.2 (d + d) d V hV_iso (tupleBlockDiag X Y) (hK.2.1 d d X Y hX hY)
  have heq : tupleCompress V (tupleBlockDiag X Y) = a • X + b • Y := by
    ext c i j
    simp only [tupleCompress, Matrix.mul_apply, Matrix.transpose_apply, tupleBlockDiag,
      Matrix.reindex_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Fintype.sum_equiv (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d + d))
      _ _ (fun _ => rfl), Fintype.sum_sum_type]
    have hV_inl : ∀ x k : Fin d, V (finSumFinEquiv (Sum.inl x)) k =
        if x = k then Real.sqrt a else 0 := fun x k => by
      change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x)) with
        | Sum.inl i => if i = k then Real.sqrt a else 0
        | Sum.inr i => if i = k then Real.sqrt b else 0) = _
      rw [Equiv.symm_apply_apply]
    have hV_inr : ∀ x k : Fin d, V (finSumFinEquiv (Sum.inr x)) k =
        if x = k then Real.sqrt b else 0 := fun x k => by
      change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr x)) with
        | Sum.inl i => if i = k then Real.sqrt a else 0
        | Sum.inr i => if i = k then Real.sqrt b else 0) = _
      rw [Equiv.symm_apply_apply]
    have hl_sum : ∀ r : Fin d ⊕ Fin d,
        (∑ s : Fin (d + d), V s i * (Matrix.fromBlocks (X c) 0 0 (Y c))
          (finSumFinEquiv.symm s) r) =
        match r with
        | Sum.inl r₀ => Real.sqrt a * X c i r₀
        | Sum.inr r₀ => Real.sqrt b * Y c i r₀ := by
      intro r
      rw [← Fintype.sum_equiv (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d + d))
        _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, hV_inl, hV_inr]
      cases r with
      | inl r₀ =>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, eq_comm]
      | inr r₀ =>
        simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, eq_comm]
    simp_rw [hl_sum]
    simp only [Equiv.symm_apply_apply]
    have hL : (∑ x : Fin d, Real.sqrt a * X c i x * V (finSumFinEquiv (Sum.inl x)) j) =
        a * X c i j := by
      simp only [hV_inl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc
        Real.sqrt a * X c i j * Real.sqrt a = (Real.sqrt a * Real.sqrt a) * X c i j := by ring
        _ = a * X c i j := by rw [Real.mul_self_sqrt ha]
    have hR : (∑ x : Fin d, Real.sqrt b * Y c i x * V (finSumFinEquiv (Sum.inr x)) j) =
        b * Y c i j := by
      simp only [hV_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc
        Real.sqrt b * Y c i j * Real.sqrt b = (Real.sqrt b * Real.sqrt b) * Y c i j := by ring
        _ = b * Y c i j := by rw [Real.mul_self_sqrt hb]
    rw [hL, hR]
  rwa [heq] at hcomp

/-- Evaluation of a symmetric monic linear pencil `L(X) = I + ∑ j, L j ⊗ₖ X j`. -/
noncomputable def evalMonicPencil {m g d : Nat} (L : Fin g → Matrix (Fin m) (Fin m) ℝ)
    (X : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  1 + ∑ j : Fin g, L j ⊗ₖ X j

/-- Free spectrahedron `D_L(d)` cut out by a monic linear pencil `L`. -/
def FreeSpectrahedron {m g : Nat} (L : Fin g → Matrix (Fin m) (Fin m) ℝ) (d : Nat) :
    Set (Fin g → Matrix (Fin d) (Fin d) ℝ) :=
  { X | IsSymTuple X ∧ (evalMonicPencil L X).PosSemidef }

/-- `0 ∈ FreeSpectrahedron L d` for every pencil `L` and dimension `d`. -/
lemma zero_mem_freeSpectrahedron {m g d : Nat} (L : Fin g → Matrix (Fin m) (Fin m) ℝ) :
    (0 : Fin g → Matrix (Fin d) (Fin d) ℝ) ∈ FreeSpectrahedron L d := by
  refine ⟨isSymTuple_zero g d, ?_⟩
  simp [evalMonicPencil, Matrix.PosSemidef.one]

/-- Block-diagonal combination of two monic pencils `L₁` and `L₂`. -/
def blockDiagPencil {m₁ m₂ g : Nat} (L₁ : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ)
    (L₂ : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ) :
    Fin g → Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ :=
  fun j => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (L₁ j) 0 0 (L₂ j))

/-- Block-diagonal combination preserves symmetry of pencils. -/
lemma isSymTuple_blockDiagPencil {m₁ m₂ g : Nat} {L₁ : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ}
    {L₂ : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ} (h₁ : IsSymTuple L₁) (h₂ : IsSymTuple L₂) :
    IsSymTuple (blockDiagPencil L₁ L₂) :=
  isSymTuple_tupleBlockDiag h₁ h₂

/-- Kronecker congruence: `(1_m ⊗ₖ V)ᵀ = 1_m ⊗ₖ Vᵀ` over `ℝ`. -/
lemma transpose_one_kronecker {m d k : Nat} (V : Matrix (Fin d) (Fin k) ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ V)ᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Vᵀ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]

/-- Monic pencil commutes with isometric compression:
`L(Vᵀ X V) = (1_m ⊗ₖ V)ᵀ * L(X) * (1_m ⊗ₖ V)` when `Vᵀ * V = 1`. -/
lemma evalMonicPencil_compress {m g d k : Nat} (L : Fin g → Matrix (Fin m) (Fin m) ℝ)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : IsIsoCompression V)
    (X : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    evalMonicPencil L (tupleCompress V X) =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ V)ᵀ * evalMonicPencil L X *
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ V) := by
  let W : Matrix (Fin m × Fin d) (Fin m × Fin k) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ V
  have hWt : Wᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Vᵀ := transpose_one_kronecker V
  have h1 : Wᵀ * (1 : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) * W =
      (1 : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) := by
    rw [Matrix.mul_one, hWt, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hV,
      Matrix.one_kronecker_one]
  have hsum : Wᵀ * (∑ j : Fin g, L j ⊗ₖ X j) * W =
      ∑ j : Fin g, L j ⊗ₖ tupleCompress V X j := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hWt, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rfl
  calc
    evalMonicPencil L (tupleCompress V X) = 1 + ∑ j : Fin g, L j ⊗ₖ tupleCompress V X j := rfl
    _ = Wᵀ * (1 : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) * W +
          Wᵀ * (∑ j : Fin g, L j ⊗ₖ X j) * W := by rw [h1, hsum]
    _ = Wᵀ * (1 + ∑ j : Fin g, L j ⊗ₖ X j) * W := by
        rw [Matrix.mul_add, Matrix.add_mul]

/-- Every monic `FreeSpectrahedron L` is matrix convex (`IsMatrixConvex`). -/
theorem freeSpectrahedron_isMatrixConvex {m g : Nat}
    (L : Fin g → Matrix (Fin m) (Fin m) ℝ) :
    IsMatrixConvex (FreeSpectrahedron L) := by
  refine ⟨fun _ _ h => h.1, fun d₁ d₂ X Y hX hY => ?_, fun d k V hV X hX => ?_⟩
  · refine ⟨isSymTuple_tupleBlockDiag hX.1 hY.1, ?_⟩
    let e : (Fin m × Fin d₁) ⊕ (Fin m × Fin d₂) ≃ Fin m × Fin (d₁ + d₂) :=
      (Equiv.prodSumDistrib (Fin m) (Fin d₁) (Fin d₂)).symm.trans
        (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)
    rw [← posSemidef_reindex_iff e.symm (evalMonicPencil L (tupleBlockDiag X Y))]
    have hblocks : Matrix.reindex e.symm e.symm (evalMonicPencil L (tupleBlockDiag X Y)) =
        Matrix.fromBlocks (evalMonicPencil L X) 0 0 (evalMonicPencil L Y) := by
      have hne : ∀ (x₁ : Fin d₁) (x₂ : Fin d₂),
          Fin.castAdd d₂ x₁ ≠ Fin.natAdd d₁ x₂ := fun x₁ x₂ h => by
        have hv := congrArg Fin.val h; simp at hv; omega
      ext (⟨a₁, b₁⟩ | ⟨a₁, b₁⟩) (⟨a₂, b₂⟩ | ⟨a₂, b₂⟩)
      · simp [e, evalMonicPencil, tupleBlockDiag, Matrix.fromBlocks, Matrix.one_apply,
          Matrix.sum_apply, Prod.ext_iff]
      · simp [e, evalMonicPencil, tupleBlockDiag, Matrix.fromBlocks,
          Matrix.sum_apply, Prod.ext_iff, hne]
      · simp [e, evalMonicPencil, tupleBlockDiag, Matrix.fromBlocks,
          Matrix.sum_apply, Prod.ext_iff, (hne _ _).symm]
      · simp [e, evalMonicPencil, tupleBlockDiag, Matrix.fromBlocks, Matrix.one_apply,
          Matrix.sum_apply, Prod.ext_iff]
    rw [hblocks]
    exact (posSemidef_fromBlocks_diag_iff _ _).mpr ⟨hX.2, hY.2⟩
  · refine ⟨isSymTuple_tupleCompress V hX.1, ?_⟩
    rw [evalMonicPencil_compress L hV X]
    exact posSemidef_transpose_cong hX.2 _

/-- Intersection of two free spectrahedra equals `FreeSpectrahedron (blockDiagPencil L₁ L₂)`. -/
theorem freeSpectrahedron_inter {m₁ m₂ g d : Nat}
    (L₁ : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ) (L₂ : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ) :
    FreeSpectrahedron L₁ d ∩ FreeSpectrahedron L₂ d =
      FreeSpectrahedron (blockDiagPencil L₁ L₂) d := by
  ext X
  simp only [Set.mem_inter_iff, FreeSpectrahedron, Set.mem_ofPred_eq]
  have hre : ∀ (X : Fin g → Matrix (Fin d) (Fin d) ℝ),
      let e : (Fin m₁ × Fin d) ⊕ (Fin m₂ × Fin d) ≃ Fin (m₁ + m₂) × Fin d :=
        (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin d)).symm.trans
          (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))
      Matrix.reindex e.symm e.symm (evalMonicPencil (blockDiagPencil L₁ L₂) X) =
        Matrix.fromBlocks (evalMonicPencil L₁ X) 0 0 (evalMonicPencil L₂ X) := fun X => by
    ext (⟨a₁, b₁⟩ | ⟨a₁, b₁⟩) (⟨a₂, b₂⟩ | ⟨a₂, b₂⟩)
    · simp [evalMonicPencil, blockDiagPencil, Matrix.fromBlocks, Matrix.one_apply,
        Matrix.sum_apply, Prod.ext_iff]
    · simp [evalMonicPencil, blockDiagPencil, Matrix.fromBlocks, Matrix.one_apply,
        Matrix.sum_apply, Prod.ext_iff]
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    · simp [evalMonicPencil, blockDiagPencil, Matrix.fromBlocks, Matrix.one_apply,
        Matrix.sum_apply, Prod.ext_iff]
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    · simp [evalMonicPencil, blockDiagPencil, Matrix.fromBlocks, Matrix.one_apply,
        Matrix.sum_apply, Prod.ext_iff]
  constructor
  · rintro ⟨⟨hX, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hX, ?_⟩
    let e : (Fin m₁ × Fin d) ⊕ (Fin m₂ × Fin d) ≃ Fin (m₁ + m₂) × Fin d :=
      (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin d)).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))
    rw [← posSemidef_reindex_iff e.symm (evalMonicPencil (blockDiagPencil L₁ L₂) X), hre X]
    exact (posSemidef_fromBlocks_diag_iff _ _).mpr ⟨h1, h2⟩
  · rintro ⟨hX, hboth⟩
    let e : (Fin m₁ × Fin d) ⊕ (Fin m₂ × Fin d) ≃ Fin (m₁ + m₂) × Fin d :=
      (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin d)).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))
    have hboth' := (posSemidef_reindex_iff e.symm (evalMonicPencil (blockDiagPencil L₁ L₂) X)).mpr hboth
    rw [hre X, posSemidef_fromBlocks_diag_iff] at hboth'
    exact ⟨⟨hX, hboth'.1⟩, ⟨hX, hboth'.2⟩⟩

end MatrixConvexity

/-! ## Section 2: Degree-2 Schur LMI & Effros–Winkler Separation / Representability -/

section EffrosWinkler

/-- Degree-`≤ 2` symmetric matrix-concave polynomial:
`q(x) = c + ∑_j a_j x_j - ∑_{k=1}^r (∑_j b_{k,j} x_j)²`. -/
noncomputable def quadConcavePoly {g : Nat} (c : ℝ) (a : Fin g → ℝ)
    (bs : List (Fin g → ℝ)) : SymNCPoly ℝ g :=
  freeC c + (∑ j : Fin g, a j • freeX j) -
    (bs.map fun b => (∑ j : Fin g, b j • freeX j) ^ 2).sum

/-- Explicit `(1 + bs.length) × (1 + bs.length)` symmetric monic pencil representing
`quadConcavePoly c a bs` (`c > 0`) via Schur complement. -/
noncomputable def quadConcavePencil {g : Nat} (c : ℝ) (a : Fin g → ℝ)
    (bs : List (Fin g → ℝ)) :
    Fin g → Matrix (Fin (1 + bs.length)) (Fin (1 + bs.length)) ℝ :=
  fun j => Matrix.reindex finSumFinEquiv finSumFinEquiv <|
    Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) => a j / c)
      (Matrix.of fun (_ : Fin 1) (k : Fin bs.length) => bs[k] j / Real.sqrt c)
      (Matrix.of fun (k : Fin bs.length) (_ : Fin 1) => bs[k] j / Real.sqrt c)
      (0 : Matrix (Fin bs.length) (Fin bs.length) ℝ)

/-- Symmetry of `quadConcavePencil c a bs`. -/
lemma isSymTuple_quadConcavePencil {g : Nat} (c : ℝ) (a : Fin g → ℝ)
    (bs : List (Fin g → ℝ)) :
    IsSymTuple (quadConcavePencil c a bs) := by
  intro j
  simp only [quadConcavePencil, Matrix.transpose_reindex]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  congr 1

/-- **Degree-2 Schur LMI Representability (`matrixConcave_quad_eq_freeSpectrahedron`):**
for `c > 0`, every symmetric matrix-concave quadratic polynomial `quadConcavePoly c a bs` has its
free semialgebraic domain EQUAL to the monic `FreeSpectrahedron (quadConcavePencil c a bs)` at
ALL matrix dimensions `d : Nat` simultaneously. -/
theorem matrixConcave_quad_eq_freeSpectrahedron {g d : Nat} {c : ℝ} (hc : 0 < c)
    (a : Fin g → ℝ) (bs : List (Fin g → ℝ)) :
    FreeSemialgDomain [quadConcavePoly c a bs] d =
      FreeSpectrahedron (quadConcavePencil c a bs) d := by
  ext X
  simp only [FreeSemialgDomain, FreeSpectrahedron, List.mem_singleton, forall_eq,
    Set.mem_ofPred_eq]
  refine and_congr_right fun hX => ?_
  let A₀ : Matrix (Fin d) (Fin d) ℝ := 1 + ∑ j : Fin g, (a j / c) • X j
  let B₀ : Matrix (Fin d) (Fin bs.length × Fin d) ℝ :=
    Matrix.of fun i (k, l) => (∑ j : Fin g, (bs[k] j / Real.sqrt c) • X j) i l
  let D₀ : Matrix (Fin bs.length × Fin d) (Fin bs.length × Fin d) ℝ := 1
  let e : Fin d ⊕ (Fin bs.length × Fin d) ≃ Fin (1 + bs.length) × Fin d :=
    (Equiv.sumCongr (Equiv.uniqueProd (Fin d) (Fin 1)).symm (Equiv.refl _)).trans
      ((Equiv.sumProdDistrib (Fin 1) (Fin bs.length) (Fin d)).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)))
  have hblocks :
      Matrix.reindex e.symm e.symm (evalMonicPencil (quadConcavePencil c a bs) X) =
        Matrix.fromBlocks A₀ B₀ B₀ᴴ D₀ := by
    have hB_star : B₀ᴴ = Matrix.of fun (k, l) i =>
        (∑ j : Fin g, (bs[k] j / Real.sqrt c) • X j) l i := by
      ext ⟨k, l⟩ i
      simp only [B₀, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hX1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i l) (hX j)
      simp only [Matrix.transpose_apply] at hX1; rw [hX1]
    ext (i | ⟨k, i⟩) (j | ⟨k', j⟩)
    · simp only [e, A₀, evalMonicPencil, quadConcavePencil, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Prod.ext_iff]
      simp [mul_comm]
    · simp only [e, B₀, evalMonicPencil, quadConcavePencil, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.one_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Prod.ext_iff]
      have hne : Fin.castAdd bs.length (0 : Fin 1) ≠ Fin.natAdd 1 k' := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp [hne, mul_comm]
    · simp only [e, hB_star, evalMonicPencil, quadConcavePencil, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.one_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Prod.ext_iff]
      have hne : Fin.natAdd 1 k ≠ Fin.castAdd bs.length (0 : Fin 1) := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      simp [hne, mul_comm]
    · simp only [e, D₀, evalMonicPencil, quadConcavePencil, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply,
        Matrix.sum_apply, Prod.ext_iff]
      simp [Fin.ext_iff]
  have hD_pos : D₀.PosDef := Matrix.PosDef.one
  have : Invertible D₀ := invertibleOne
  have hschur : (evalMonicPencil (quadConcavePencil c a bs) X).PosSemidef ↔
      (A₀ - B₀ * D₀⁻¹ * B₀ᴴ).PosSemidef := by
    rw [← posSemidef_reindex_iff e.symm (evalMonicPencil (quadConcavePencil c a bs) X),
      hblocks]
    exact Matrix.PosDef.fromBlocks₂₂ A₀ B₀ hD_pos
  have heval_q : evalMat X (quadConcavePoly c a bs) =
      c • (A₀ - B₀ * D₀⁻¹ * B₀ᴴ) := by
    have hDinv : D₀⁻¹ = 1 := inv_one
    rw [hDinv, Matrix.mul_one]
    have hBB : B₀ * B₀ᴴ =
        (c⁻¹) • ∑ k : Fin bs.length, (∑ j : Fin g, bs[k] j • X j) ^ 2 := by
      ext i p
      simp only [B₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_trivial, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, sq]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym_k : (∑ j : Fin g, bs[k] j • X j)ᵀ = ∑ j : Fin g, bs[k] j • X j := by
        simp [Matrix.transpose_sum, Matrix.transpose_smul, hX _]
      have hprod_sum : (∑ l : Fin d,
            (∑ j : Fin g, bs[k] j / Real.sqrt c * X j i l) *
              (∑ j : Fin g, bs[k] j / Real.sqrt c * X j p l)) =
          c⁻¹ * ∑ l : Fin d,
            (∑ j : Fin g, bs[k] j * X j i l) * (∑ j : Fin g, bs[k] j * X j l p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hrev : (∑ j : Fin g, bs[k] j * X j p l) = ∑ j : Fin g, bs[k] j * X j l p := by
          have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M l p) hsym_k
          simpa [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
        have hf1 : (∑ j : Fin g, bs[k] j / Real.sqrt c * X j i l) =
            (Real.sqrt c)⁻¹ * ∑ j : Fin g, bs[k] j * X j i l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        have hf2 : (∑ j : Fin g, bs[k] j / Real.sqrt c * X j p l) =
            (Real.sqrt c)⁻¹ * ∑ j : Fin g, bs[k] j * X j p l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        rw [hf1, hf2, hrev]
        have halg : ((Real.sqrt c)⁻¹ * ∑ j : Fin g, bs[k] j * X j i l) *
              ((Real.sqrt c)⁻¹ * ∑ j : Fin g, bs[k] j * X j l p) =
            ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) *
              ((∑ j : Fin g, bs[k] j * X j i l) * ∑ j : Fin g, bs[k] j * X j l p) := by ring
        rw [halg, ← mul_inv, Real.mul_self_sqrt hc.le]
      simpa [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hprod_sum
    have hsmul_q : evalMat X (quadConcavePoly c a bs) =
        c • (1 : Matrix (Fin d) (Fin d) ℝ) + (∑ j : Fin g, a j • X j) -
          ∑ k : Fin bs.length, (∑ j : Fin g, bs[k] j • X j) ^ 2 := by
      simp only [quadConcavePoly, evalMat, map_sub, map_add, map_sum, map_smul, evalAlg_freeC,
        evalAlg_freeX, map_list_sum, List.map_map]
      have hl : (List.map ((fun x : SymNCPoly ℝ g => evalAlg X x) ∘
          fun b : Fin g → ℝ => (∑ j : Fin g, b j • freeX j) ^ 2) bs).sum =
          ∑ k : Fin bs.length, (∑ j : Fin g, bs[k] j • X j) ^ 2 := by
        rw [list_map_sum_eq_fin_sum bs]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Function.comp_apply, map_pow, map_sum, map_smul]
      rw [hl, Matrix.algebraMap_eq_diagonal]
      congr 1; congr 1
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hsmul_q, hBB, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    congr 1
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_div_cancel₀ _ hc.ne']
  rw [hschur, heval_q]
  constructor
  · intro h
    have h1 := h.smul (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1
  · intro h
    exact h.smul hc.le

/-- Helper vertical block stacking `[A; B]` for real matrices with `n` columns. -/
private def stackRows {m₁ m₂ n : Nat} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ :=
  Matrix.of fun i j => match finSumFinEquiv.symm i with
    | Sum.inl i₁ => A i₁ j
    | Sum.inr i₂ => B i₂ j

/-- Helper inner product pairing `trace (Aᵀ * B)` on `(Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ)`. -/
private def matPairInner {g d : Nat}
    (P : Fin d → Fin d → ℝ) (Φ : Fin g → Fin d → Fin d → ℝ)
    (C : Fin d → Fin d → ℝ) (Y : Fin g → Fin d → Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, ∑ k : Fin d, P i k * C i k) +
    ∑ j : Fin g, ∑ i : Fin d, ∑ k : Fin d, Φ j i k * Y j i k

/-- Closedness of `{ M : Matrix n n ℝ | M.PosSemidef }` in entrywise product topology. -/
private lemma isClosed_posSemidef_set {n : Type*} [Fintype n] [DecidableEq n] :
    IsClosed { M : Matrix n n ℝ | M.PosSemidef } := by
  have heq : { M : Matrix n n ℝ | M.PosSemidef } =
      (⋂ u, ⋂ v, { M | M v u = M u v }) ∩ (⋂ v : n → ℝ, { M | 0 ≤ star v ⬝ᵥ (M *ᵥ v) }) := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hh, hq⟩; exact ⟨fun u v => (hh.apply v u).symm, hq⟩
    · rintro ⟨hsym, hq⟩
      exact ⟨by change Mᴴ = M; ext u v; simpa [Matrix.conjTranspose_apply] using hsym u v, hq⟩
  rw [heq]
  refine (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq
    (f := fun M : Matrix n n ℝ => M v u) (g := fun M : Matrix n n ℝ => M u v)
    ((continuous_apply u).comp (continuous_apply v))
    ((continuous_apply v).comp (continuous_apply u))).inter
    (isClosed_iInter fun v => isClosed_le continuous_const ?_)
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  exact continuous_finsetSum _ fun u _ => Continuous.mul continuous_const
    (continuous_finsetSum _ fun w _ => Continuous.mul
      ((continuous_apply w : Continuous fun r : n → ℝ => r w).comp
        (continuous_apply u : Continuous fun M : Matrix n n ℝ => M u))
      continuous_const)

/-- Entrywise bound `[-1, 1]` for a real PSD matrix with `trace ≤ 1`. -/
private lemma posSemidef_entry_mem_Icc_of_trace_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (hM_le : M.trace ≤ 1) (u v : n) :
    M u v ∈ Set.Icc (-1 : ℝ) 1 := by
  have he : ∀ w z : n, (Pi.single w (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single z (1 : ℝ)) = M w z := fun w z => by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag : ∀ i, 0 ≤ M i i := fun i => by
    simpa [he i i] using hM.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hle1 : ∀ i, M i i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hdiag j) (Finset.mem_univ i)).trans hM_le
  have hsym : M v u = M u v := (hM.isHermitian.apply v u).symm
  have hp := hM.dotProduct_mulVec_nonneg (Pi.single u 1 + Pi.single v 1)
  have hm := hM.dotProduct_mulVec_nonneg (Pi.single u 1 - Pi.single v 1)
  rw [star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    he u u, he v u, he u v, he v v, hsym] at hp
  rw [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    he u u, he v u, he u v, he v v, hsym] at hm
  have hu := hle1 u; have hv := hle1 v
  exact ⟨by linarith, by linarith⟩

/-- A real PSD matrix with zero trace is the zero matrix. -/
private lemma posSemidef_eq_zero_of_trace_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  have he : ∀ w z : n, (Pi.single w (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single z (1 : ℝ)) = M w z := fun w z => by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag : ∀ i, 0 ≤ M i i := fun i => by
    simpa [he i i] using hM.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hdiag0 : ∀ i, M i i = 0 := fun i =>
    le_antisymm ((Finset.single_le_sum (fun j _ => hdiag j) (Finset.mem_univ i)).trans htr.le)
      (hdiag i)
  ext u v
  have hsym : M v u = M u v := (hM.isHermitian.apply v u).symm
  have hp := hM.dotProduct_mulVec_nonneg (Pi.single u 1 + Pi.single v 1)
  have hm := hM.dotProduct_mulVec_nonneg (Pi.single u 1 - Pi.single v 1)
  rw [star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    he u u, he v u, he u v, he v v, hsym, hdiag0 u, hdiag0 v] at hp
  rw [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    he u u, he v u, he u v, he v v, hsym, hdiag0 u, hdiag0 v] at hm
  change M u v = 0
  linarith

private lemma prod_fst_sum {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α × β) : (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 :=
  map_sum ({ toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl } : α × β →+ α) f s

private lemma prod_snd_sum {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α × β) : (∑ x ∈ s, f x).2 = ∑ x ∈ s, (f x).2 :=
  map_sum ({ toFun := Prod.snd, map_zero' := rfl, map_add' := fun _ _ => rfl } : α × β →+ β) f s

/-- Symmetrized trace pairing representation of any continuous linear functional on matrix pairs. -/
private lemma extract_sym_functional_pairing {g d : Nat}
    (f : ((Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ)) →L[ℝ] ℝ) :
    ∃ (P : Matrix (Fin d) (Fin d) ℝ) (Φ : Fin g → Matrix (Fin d) (Fin d) ℝ),
      Pᵀ = P ∧ IsSymTuple Φ ∧
      ∀ (C : Matrix (Fin d) (Fin d) ℝ) (Y : Fin g → Matrix (Fin d) (Fin d) ℝ),
        Cᵀ = C → IsSymTuple Y → f (C, Y) = matPairInner P Φ C Y := by
  let P_raw : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => f (Pi.single i (Pi.single k 1), 0)
  let Φ_raw : Fin g → Matrix (Fin d) (Fin d) ℝ := fun j =>
    Matrix.of fun i k => f (0, Pi.single j (Pi.single i (Pi.single k 1)))
  let P : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (P_raw + P_rawᵀ)
  let Φ : Fin g → Matrix (Fin d) (Fin d) ℝ := fun j => (1 / 2 : ℝ) • (Φ_raw j + (Φ_raw j)ᵀ)
  refine ⟨P, Φ, by ext i k; simp [P, P_raw]; ring, fun j => by ext i k; simp [Φ, Φ_raw]; ring, ?_⟩
  intro C Y hC hY
  let C' : Fin d → Fin d → ℝ := C
  let Y' : Fin g → Fin d → Fin d → ℝ := Y
  have hdecomp : (C', Y') =
      (∑ i : Fin d, ∑ k : Fin d, C' i k • (Pi.single i (Pi.single k (1 : ℝ)), 0)) +
      ∑ j : Fin g, ∑ i : Fin d, ∑ k : Fin d,
        Y' j i k • (0, Pi.single j (Pi.single i (Pi.single k (1 : ℝ)))) := by
    apply Prod.ext
    · simp_rw [Prod.fst_add, prod_fst_sum]
      ext a b
      simp [Pi.single_apply, Finset.mem_univ]
    · simp_rw [Prod.snd_add, prod_snd_sum]
      ext j a b
      simp [Pi.single_apply, Finset.mem_univ]
  have hraw : f (C', Y') = (∑ i, ∑ k, P_raw i k * C i k) +
      ∑ j, ∑ i, ∑ k, Φ_raw j i k * Y j i k := by
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, P_raw, Φ_raw, Matrix.of_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => mul_comm _ _
  change f (C', Y') = matPairInner P Φ C Y
  rw [hraw]
  simp only [matPairInner, P, Φ, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  have hP_eq : ∑ i : Fin d, ∑ k : Fin d, (1 / 2 : ℝ) * (P_raw i k + P_raw k i) * C i k =
      ∑ i : Fin d, ∑ k : Fin d, P_raw i k * C i k := by
    have hswap : ∑ i : Fin d, ∑ k : Fin d, P_raw k i * C i k =
        ∑ i : Fin d, ∑ k : Fin d, P_raw i k * C i k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      have hCik : C i k = C k i := by simpa using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k i) hC
      rw [hCik]
    calc
      ∑ i : Fin d, ∑ k : Fin d, (1 / 2 : ℝ) * (P_raw i k + P_raw k i) * C i k
          = (1 / 2 : ℝ) * ((∑ i, ∑ k, P_raw i k * C i k) + (∑ i, ∑ k, P_raw k i * C i k)) := by
            simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = ∑ i : Fin d, ∑ k : Fin d, P_raw i k * C i k := by rw [hswap]; ring
  have hΦ_eq : ∀ j : Fin g,
      ∑ i : Fin d, ∑ k : Fin d, (1 / 2 : ℝ) * (Φ_raw j i k + Φ_raw j k i) * Y j i k =
        ∑ i : Fin d, ∑ k : Fin d, Φ_raw j i k * Y j i k := fun j => by
    have hswap : ∑ i : Fin d, ∑ k : Fin d, Φ_raw j k i * Y j i k =
        ∑ i : Fin d, ∑ k : Fin d, Φ_raw j i k * Y j i k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      have hYik : Y j i k = Y j k i := by
        simpa using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k i) (hY j)
      rw [hYik]
    calc
      ∑ i : Fin d, ∑ k : Fin d, (1 / 2 : ℝ) * (Φ_raw j i k + Φ_raw j k i) * Y j i k
          = (1 / 2 : ℝ) * ((∑ i, ∑ k, Φ_raw j i k * Y j i k) +
              (∑ i, ∑ k, Φ_raw j k i * Y j i k)) := by
            simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = ∑ i : Fin d, ∑ k : Fin d, Φ_raw j i k * Y j i k := by rw [hswap]; ring
  rw [hP_eq]; congr 1; exact Finset.sum_congr rfl fun j _ => (hΦ_eq j).symm

/-- Rank reduction for Effros–Winkler: any `V : Matrix (Fin m) (Fin d) ℝ` and `X ∈ K m` reduce
under matrix convexity (`0 ∈ K`) to `X' ∈ K d` and `B : Matrix (Fin d) (Fin d) ℝ` with matching
Gram forms `Bᵀ * B = Vᵀ * V` and `Bᵀ * X' j * B = Vᵀ * X j * V`. -/
private lemma effrosWinkler_rank_reduce {g : Nat}
    {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)}
    (hK : IsMatrixConvex K) (hK0 : ∀ d, (0 : Fin g → Matrix (Fin d) (Fin d) ℝ) ∈ K d)
    {d m : Nat} (X : Fin g → Matrix (Fin m) (Fin m) ℝ) (hX : X ∈ K m)
    (V : Matrix (Fin m) (Fin d) ℝ) :
    ∃ X' ∈ K d, ∃ B : Matrix (Fin d) (Fin d) ℝ,
      Bᵀ * B = Vᵀ * V ∧ ∀ j : Fin g, Bᵀ * X' j * B = Vᵀ * X j * V := by
  classical
  let colVec : Fin d → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 (fun i => V i j)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range colVec)
  let r : Nat := Module.finrank ℝ S
  have hr_le : r ≤ d := (finrank_range_le_card colVec).trans (by simp)
  let b := stdOrthonormalBasis ℝ S
  let Q : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i k => (b k : EuclideanSpace ℝ (Fin m)) i
  have hQ_iso : IsIsoCompression Q := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hinner : inner ℝ (b k₁ : EuclideanSpace ℝ (Fin m)) (b k₂ : EuclideanSpace ℝ (Fin m)) =
        ∑ i : Fin m, Q i k₁ * Q i k₂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((b k₂ : EuclideanSpace ℝ (Fin m)) i) * ((b k₁ : EuclideanSpace ℝ (Fin m)) i) = _
      dsimp [Q]; ring
    have hsub : inner ℝ (b k₁ : EuclideanSpace ℝ (Fin m)) (b k₂ : EuclideanSpace ℝ (Fin m)) =
        inner ℝ (b k₁) (b k₂) := rfl
    rw [← hinner, hsub]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k₁]
      simp
    · rw [b.orthonormal.2 hk]
      simp [hk]
  let B₀ : Matrix (Fin r) (Fin d) ℝ := Qᵀ * V
  have hQB : Q * B₀ = V := by
    ext i j
    have hmem : colVec j ∈ S := Submodule.subset_span (Set.mem_range_self j)
    have hrepr := b.sum_repr ⟨colVec j, hmem⟩
    have hcoeff : ∀ k : Fin r, b.repr ⟨colVec j, hmem⟩ k = B₀ k j := fun k => by
      rw [b.repr_apply_apply]
      change inner ℝ (b k : EuclideanSpace ℝ (Fin m)) (colVec j) = (Qᵀ * V) k j
      rw [Matrix.mul_apply]
      simp [Q, colVec, PiLp.inner_apply, mul_comm]
    have hi := congrArg (fun v : S => ((v : EuclideanSpace ℝ (Fin m)) i)) hrepr
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hcoeff] at hi
    rw [Matrix.mul_apply]
    have hi' : (∑ k : Fin r, Q i k * B₀ k j) = (colVec j).ofLp i := by
      simpa [Q, mul_comm] using hi
    exact hi'
  let X₀ := tupleCompress Q X
  have hX₀ : X₀ ∈ K r := hK.2.2 m r Q hQ_iso X hX
  let X_pad := tupleBlockDiag X₀ (0 : Fin g → Matrix (Fin (d - r)) (Fin (d - r)) ℝ)
  have hX_pad : X_pad ∈ K (r + (d - r)) := hK.2.1 r (d - r) X₀ 0 hX₀ (hK0 (d - r))
  let e : Fin (r + (d - r)) ≃ Fin d := finCongr (Nat.add_sub_cancel' hr_le)
  let P : Matrix (Fin (r + (d - r))) (Fin d) ℝ := Matrix.of fun a c => if e a = c then 1 else 0
  have hP_iso : IsIsoCompression P := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (e.symm c)]
    · simp [eq_comm]
    · intro s _ hs
      have hne : e s ≠ c := fun h => hs (e.injective (by simpa using h))
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨tupleCompress P X_pad, hK.2.2 _ d P hP_iso X_pad hX_pad, ?_⟩
  let B_top : Matrix (Fin (r + (d - r))) (Fin d) ℝ := stackRows B₀ 0
  let B : Matrix (Fin d) (Fin d) ℝ := Pᵀ * B_top
  refine ⟨B, ?_, ?_⟩
  · have hPtP : P * Pᵀ = 1 := by
      ext a c
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp [P, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, eq_comm]
    have hBBt : B_topᵀ * B_top = B₀ᵀ * B₀ := by
      ext i j
      simp only [Matrix.mul_apply, B_top, stackRows, Matrix.transpose_apply, Matrix.of_apply]
      rw [← Fintype.sum_equiv (finSumFinEquiv : Fin r ⊕ Fin (d - r) ≃ Fin (r + (d - r)))
        _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp
    calc
      Bᵀ * B = B_topᵀ * (P * Pᵀ) * B_top := by
        simp [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = B_topᵀ * B_top := by rw [hPtP, Matrix.mul_one]
      _ = B₀ᵀ * B₀ := hBBt
      _ = B₀ᵀ * (Qᵀ * Q) * B₀ := by rw [hQ_iso, Matrix.mul_one]
      _ = (Q * B₀)ᵀ * (Q * B₀) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hQB]
  · intro j
    have hPP : P * Pᵀ = 1 := by
      ext a c
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp [P, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, eq_comm]
    have hXB : X_pad j * B_top = stackRows (X₀ j * B₀) 0 := by
      ext a c
      simp only [Matrix.mul_apply, X_pad, tupleBlockDiag, B_top, stackRows,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      rw [← Fintype.sum_equiv (finSumFinEquiv : Fin r ⊕ Fin (d - r) ≃ Fin (r + (d - r)))
        _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply]
      rcases finSumFinEquiv.symm a with i₁ | i₂
      · simp
      · simp
    have hmid : B_topᵀ * X_pad j * B_top = B₀ᵀ * X₀ j * B₀ := by
      rw [Matrix.mul_assoc, hXB, Matrix.mul_assoc (B₀ᵀ) (X₀ j) B₀]
      ext i k
      simp only [Matrix.mul_apply, B_top, stackRows, Matrix.transpose_apply, Matrix.of_apply]
      rw [← Fintype.sum_equiv (finSumFinEquiv : Fin r ⊕ Fin (d - r) ≃ Fin (r + (d - r)))
        _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp
    calc
      Bᵀ * tupleCompress P X_pad j * B =
          B_topᵀ * (P * Pᵀ) * X_pad j * (P * Pᵀ) * B_top := by
        simp [B, tupleCompress, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = B_topᵀ * X_pad j * B_top := by rw [hPP, Matrix.mul_one, Matrix.mul_one]
      _ = B₀ᵀ * X₀ j * B₀ := hmid
      _ = B₀ᵀ * (Qᵀ * X j * Q) * B₀ := rfl
      _ = (Q * B₀)ᵀ * X j * (Q * B₀) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * X j * V := by rw [hQB]

/-- Unit-trace compact slice of the Effros–Winkler compression cone at dimension `d`. -/
private def effrosWinklerSlice {g : Nat}
    (K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)) (d : Nat) :
    Set ((Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ)) :=
  { p | ∃ X ∈ K d, ∃ B : Matrix (Fin d) (Fin d) ℝ,
    (Bᵀ * B).trace = 1 ∧ p.1 = Bᵀ * B ∧ p.2 = fun j => Bᵀ * X j * B }

/-- `effrosWinklerSlice K d` is compact whenever `K d` is closed and entrywise bounded. -/
private lemma isCompact_effrosWinklerSlice {g d : Nat}
    {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)}
    (hK_closed : IsClosed (K d)) (R : ℝ) (hR : ∀ X ∈ K d, ∀ j a b, |X j a b| ≤ R) :
    IsCompact (effrosWinklerSlice K d) := by
  let S_B : Set (Matrix (Fin d) (Fin d) ℝ) := { B | (Bᵀ * B).trace = 1 }
  have hS_B_closed : IsClosed S_B :=
    isClosed_eq (Continuous.matrix_trace (continuous_id.matrix_transpose.mul continuous_id))
      continuous_const
  have hS_B_sub : S_B ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro B hB a _ b _
    have htr : ∑ i : Fin d, ∑ k : Fin d, B k i * B k i = 1 := by
      simpa [S_B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] using hB
    have hsq_le : B a b * B a b ≤ 1 := by
      have h1 : B a b * B a b ≤ ∑ k : Fin d, B k b * B k b :=
        Finset.single_le_sum (f := fun k : Fin d => B k b * B k b)
          (fun k _ => mul_self_nonneg _) (Finset.mem_univ a)
      have h2 : (∑ k : Fin d, B k b * B k b) ≤ ∑ i : Fin d, ∑ k : Fin d, B k i * B k i :=
        Finset.single_le_sum (f := fun i : Fin d => ∑ k : Fin d, B k i * B k i)
          (fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _) (Finset.mem_univ b)
      linarith
    have habs : |B a b| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    exact abs_le.mp habs
  have hS_B_compact : IsCompact S_B :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      hS_B_closed hS_B_sub
  have hK_sub : K d ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ =>
      Set.Icc (-R) R :=
    fun X hX j _ a _ b _ => abs_le.mp (hR X hX j a b)
  have hK_compact : IsCompact (K d) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let Φ : (Fin g → Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin d) ℝ →
      (Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ) :=
    fun p => (p.2ᵀ * p.2, fun j => p.2ᵀ * p.1 j * p.2)
  have hΦ_cont : Continuous Φ := by
    refine Continuous.prodMk ?_ (continuous_pi fun j => ?_)
    · exact continuous_snd.matrix_transpose.mul continuous_snd
    · exact (continuous_snd.matrix_transpose.mul ((continuous_apply j).comp continuous_fst)).mul
        continuous_snd
  have himg : effrosWinklerSlice K d = Φ '' (K d ×ˢ S_B) := by
    ext ⟨C, Y⟩
    simp only [effrosWinklerSlice, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨X, hX, B, hB, rfl, rfl⟩; exact ⟨X, B, ⟨hX, hB⟩, rfl⟩
    · rintro ⟨X, B, ⟨hX, hB⟩, heq⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact ⟨X, hX, B, hB, h1.symm, h2.symm⟩
  rw [himg]
  exact (hK_compact.prod hS_B_compact).image hΦ_cont

/-- Full Effros–Winkler compression cone at dimension `d`:
`{ (Vᵀ * V, fun j => Vᵀ * X j * V) | X ∈ K m, V : Matrix (Fin m) (Fin d) ℝ }`. -/
private def effrosWinklerCone {g : Nat}
    (K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)) (d : Nat) :
    Set ((Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ)) :=
  { p | ∃ (m : Nat) (X : Fin g → Matrix (Fin m) (Fin m) ℝ),
    X ∈ K m ∧ ∃ V : Matrix (Fin m) (Fin d) ℝ,
      p.1 = Vᵀ * V ∧ p.2 = fun j => Vᵀ * X j * V }

/-- `effrosWinklerCone K d` is convex. -/
private lemma convex_effrosWinklerCone {g : Nat}
    {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)} (hK : IsMatrixConvex K) (d : Nat) :
    Convex ℝ (effrosWinklerCone K d) := by
  rintro p₁ ⟨m₁, X₁, hX₁, V₁, hp11, hp12⟩ p₂ ⟨m₂, X₂, hX₂, V₂, hp21, hp22⟩ a b ha hb _
  let V : Matrix (Fin (m₁ + m₂)) (Fin d) ℝ :=
    stackRows (Real.sqrt a • V₁) (Real.sqrt b • V₂)
  refine ⟨m₁ + m₂, tupleBlockDiag X₁ X₂, hK.2.1 m₁ m₂ X₁ X₂ hX₁ hX₂, V, ?_, ?_⟩
  · ext i j
    change a * p₁.1 i j + b * p₂.1 i j = (Vᵀ * V) i j
    rw [hp11, hp21]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, stackRows, Matrix.of_apply]
    rw [← Fintype.sum_equiv (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂))
      _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (∑ k : Fin m₁, (Real.sqrt a * V₁ k i) * (Real.sqrt a * V₁ k j)) =
        a * ∑ k : Fin m₁, V₁ k i * V₁ k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      calc
        (Real.sqrt a * V₁ k i) * (Real.sqrt a * V₁ k j)
            = (Real.sqrt a * Real.sqrt a) * (V₁ k i * V₁ k j) := by ring
        _ = a * (V₁ k i * V₁ k j) := by rw [Real.mul_self_sqrt ha]
    have h2 : (∑ k : Fin m₂, (Real.sqrt b * V₂ k i) * (Real.sqrt b * V₂ k j)) =
        b * ∑ k : Fin m₂, V₂ k i * V₂ k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      calc
        (Real.sqrt b * V₂ k i) * (Real.sqrt b * V₂ k j)
            = (Real.sqrt b * Real.sqrt b) * (V₂ k i * V₂ k j) := by ring
        _ = b * (V₂ k i * V₂ k j) := by rw [Real.mul_self_sqrt hb]
    rw [h1, h2]
  · ext c i j
    change a * p₁.2 c i j + b * p₂.2 c i j = (Vᵀ * tupleBlockDiag X₁ X₂ c * V) i j
    rw [hp12, hp22]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, stackRows, tupleBlockDiag,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    rw [← Fintype.sum_equiv (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂))
      _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    let rowFn : Fin (m₁ + m₂) → ℝ := fun r =>
      match finSumFinEquiv.symm r with
      | Sum.inl i₁ => (Real.sqrt a • V₁) i₁ i
      | Sum.inr i₂ => (Real.sqrt b • V₂) i₂ i
    have hl : ∀ s : Fin m₁ ⊕ Fin m₂,
        (∑ r : Fin (m₁ + m₂), rowFn r *
          (Matrix.fromBlocks (X₁ c) 0 0 (X₂ c)) (finSumFinEquiv.symm r) s) =
        match s with
        | Sum.inl s₀ => Real.sqrt a * ∑ r₀, V₁ r₀ i * X₁ c r₀ s₀
        | Sum.inr s₀ => Real.sqrt b * ∑ r₀, V₂ r₀ i * X₂ c r₀ s₀ := by
      intro s
      rw [← Fintype.sum_equiv (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂))
        _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp only [rowFn, Equiv.symm_apply_apply]
      cases s with
      | inl s₀ =>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Finset.mul_sum, mul_assoc]
      | inr s₀ =>
        simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Finset.mul_sum, mul_assoc]
    change _ = (∑ s : Fin m₁, (∑ r, rowFn r *
          (Matrix.fromBlocks (X₁ c) 0 0 (X₂ c)) (finSumFinEquiv.symm r) (Sum.inl s)) *
          (Real.sqrt a • V₁) s j) +
        (∑ s : Fin m₂, (∑ r, rowFn r *
          (Matrix.fromBlocks (X₁ c) 0 0 (X₂ c)) (finSumFinEquiv.symm r) (Sum.inr s)) *
          (Real.sqrt b • V₂) s j)
    simp_rw [hl]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h1 : (∑ s : Fin m₁, (Real.sqrt a * ∑ r₀, V₁ r₀ i * X₁ c r₀ s) * (Real.sqrt a * V₁ s j)) =
        a * ∑ s : Fin m₁, (∑ r₀, V₁ r₀ i * X₁ c r₀ s) * V₁ s j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      calc
        (Real.sqrt a * ∑ r₀, V₁ r₀ i * X₁ c r₀ s) * (Real.sqrt a * V₁ s j)
            = (Real.sqrt a * Real.sqrt a) * ((∑ r₀, V₁ r₀ i * X₁ c r₀ s) * V₁ s j) := by ring
        _ = a * ((∑ r₀, V₁ r₀ i * X₁ c r₀ s) * V₁ s j) := by rw [Real.mul_self_sqrt ha]
    have h2 : (∑ s : Fin m₂, (Real.sqrt b * ∑ r₀, V₂ r₀ i * X₂ c r₀ s) * (Real.sqrt b * V₂ s j)) =
        b * ∑ s : Fin m₂, (∑ r₀, V₂ r₀ i * X₂ c r₀ s) * V₂ s j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      calc
        (Real.sqrt b * ∑ r₀, V₂ r₀ i * X₂ c r₀ s) * (Real.sqrt b * V₂ s j)
            = (Real.sqrt b * Real.sqrt b) * ((∑ r₀, V₂ r₀ i * X₂ c r₀ s) * V₂ s j) := by ring
        _ = b * ((∑ r₀, V₂ r₀ i * X₂ c r₀ s) * V₂ s j) := by rw [Real.mul_self_sqrt hb]
    rw [h1, h2]

/-- `effrosWinklerCone K d` is closed whenever `K d` is closed, bounded, and `∀ m, 0 ∈ K m`. -/
private lemma isClosed_effrosWinklerCone {g d : Nat}
    {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)}
    (hK : IsMatrixConvex K) (hK0 : ∀ m, (0 : Fin g → Matrix (Fin m) (Fin m) ℝ) ∈ K m)
    (hK_closed : IsClosed (K d)) (R : ℝ) (hR : ∀ X ∈ K d, ∀ j a b, |X j a b| ≤ R) :
    IsClosed (effrosWinklerCone K d) := by
  refine IsSeqClosed.isClosed fun seq w hseq hlim => ?_
  have hred : ∀ n, ∃ c : ℝ, 0 ≤ c ∧
      (c = 0 ∧ seq n = 0 ∨ ∃ u ∈ effrosWinklerSlice K d, seq n = c • u) := by
    intro n
    rcases hseq n with ⟨m, X, hX, V, hp1, hp2⟩
    obtain ⟨X', hX', B, hB1, hB2⟩ := effrosWinkler_rank_reduce hK hK0 X hX V
    let tr := (Bᵀ * B).trace
    have htr_nonneg : 0 ≤ tr := by
      simp only [tr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg (B k i)
    rcases eq_or_lt_of_le htr_nonneg with h0 | hpos
    · have hB0 : B = 0 := by
        have hsum0 : ∑ i : Fin d, ∑ k : Fin d, B k i * B k i = 0 := by
          simpa [tr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] using h0.symm
        ext k i
        have hi0 := Finset.sum_eq_zero_iff_of_nonneg
          (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (B b a)) |>.mp hsum0 i
            (Finset.mem_univ _)
        have hk0 := Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_self_nonneg (B b i))
          |>.mp hi0 k (Finset.mem_univ _)
        exact mul_self_eq_zero.mp hk0
      refine ⟨0, le_rfl, Or.inl ⟨rfl, ?_⟩⟩
      apply Prod.ext
      · ext i j; simp [hp1, ← hB1, hB0]
      · ext c i j; simp [hp2, ← hB2, hB0]
    · let B₁ : Matrix (Fin d) (Fin d) ℝ := (Real.sqrt tr)⁻¹ • B
      have hid1 : B₁ᵀ * B₁ = tr⁻¹ • (Bᵀ * B) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← mul_inv, Real.mul_self_sqrt hpos.le]
      have hB1_tr : (B₁ᵀ * B₁).trace = 1 := by
        rw [hid1, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
      refine ⟨tr, htr_nonneg, Or.inr ⟨(B₁ᵀ * B₁, fun j => B₁ᵀ * X' j * B₁),
        ⟨X', hX', B₁, hB1_tr, rfl, rfl⟩, ?_⟩⟩
      apply Prod.ext
      · change (seq n).1 = tr • (B₁ᵀ * B₁)
        rw [hp1, ← hB1, hid1, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      · change (seq n).2 = tr • fun j => B₁ᵀ * X' j * B₁
        ext j i k
        rw [hp2]; dsimp only; rw [← hB2]
        simp only [B₁, Matrix.transpose_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul]
        calc
          (Bᵀ * X' j * B) i k = (tr * ((Real.sqrt tr)⁻¹ * (Real.sqrt tr)⁻¹)) * (Bᵀ * X' j * B) i k := by
            rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', one_mul]
          _ = tr * ((Real.sqrt tr)⁻¹ * ((Real.sqrt tr)⁻¹ * (Bᵀ * X' j * B) i k)) := by ring
  choose c hc_nn hcases using hred
  let seqTr : ℕ → ℝ := fun n => Matrix.trace ((seq n).1 : Matrix (Fin d) (Fin d) ℝ)
  let wTr : ℝ := Matrix.trace (w.1 : Matrix (Fin d) (Fin d) ℝ)
  have htr_lim : Filter.Tendsto seqTr Filter.atTop (nhds wTr) :=
    (Continuous.matrix_trace (continuous_fst : Continuous fun
      p : (Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ) =>
        (p.1 : Matrix (Fin d) (Fin d) ℝ))).continuousAt.tendsto.comp hlim
  have htr_eq : ∀ n, seqTr n = c n := fun n => by
    rcases hcases n with ⟨hc0, h0⟩ | ⟨u, hu, hcu⟩
    · dsimp [seqTr]
      rw [h0, Prod.fst_zero]
      change Matrix.trace (0 : Matrix (Fin d) (Fin d) ℝ) = c n
      rw [Matrix.trace_zero, hc0]
    · rcases hu with ⟨_, _, B, hB, h1, _⟩
      calc
        seqTr n = Matrix.trace ((seq n).1 : Matrix (Fin d) (Fin d) ℝ) := rfl
        _ = Matrix.trace (c n • (Bᵀ * B)) := by
          congr 1; ext i k
          have h1' := congrFun (congrFun h1 i) k
          have hcu' := congrFun (congrFun (congrArg Prod.fst hcu) i) k
          change (seq n).1 i k = c n * (Bᵀ * B) i k
          rw [hcu']
          change c n * u.1 i k = _
          rw [h1']
        _ = c n * (Bᵀ * B).trace := Matrix.trace_smul (c n) (Bᵀ * B)
        _ = c n := by rw [hB, mul_one]
  have hc_lim : Filter.Tendsto c Filter.atTop (nhds wTr) := htr_lim.congr htr_eq
  have hw_nn : 0 ≤ wTr := ge_of_tendsto hc_lim (Filter.Eventually.of_forall hc_nn)
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · by_cases hsub : ∃ N, ∀ n ≥ N, c n = 0
    · obtain ⟨N, hN⟩ := hsub
      have hw_zero : w = 0 := tendsto_nhds_unique (hlim.comp (Filter.tendsto_add_atTop_nat N))
        (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => by
          rcases hcases (k + N) with ⟨_, h0⟩ | ⟨u, _, hcu⟩
          · exact h0.symm
          · exact (by rw [hcu, hN _ (Nat.le_add_left _ _), zero_smul] : (0 : _) = seq (k + N))))
      rw [hw_zero]
      exact ⟨d, 0, hK0 d, 0, by ext i j; simp, by ext c' i j; simp⟩
    · push Not at hsub
      have hfreq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ u ∈ effrosWinklerSlice K d,
          seq (φ k) = c (φ k) • u := by
        have hstep : ∀ M, ∃ n ≥ M, 0 < c n ∧ seq n ≠ 0 := by
          intro M
          obtain ⟨n, hn, hcn⟩ := hsub M
          refine ⟨n, hn, lt_of_le_of_ne (hc_nn n) (Ne.symm hcn), ?_⟩
          intro hz
          have hseq0 := htr_eq n
          have hz1 : (seq n).1 = 0 := congrArg Prod.fst hz
          dsimp [seqTr] at hseq0
          rw [hz1, show Matrix.trace ((0 : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ) = 0
            from Matrix.trace_zero _ _] at hseq0
          exact hcn hseq0.symm
        choose f hf_ge hf_pos hf_ne using hstep
        let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f (prev + 1))
        have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf_ge (φ k + 1))
        refine ⟨φ, hφ_mono, fun k => ?_⟩
        rcases hcases (φ k) with ⟨hc0, _⟩ | ⟨u, hu, hcu⟩
        · exact False.elim (by cases k with | zero => exact (hf_pos 0).ne' hc0 | succ m =>
            exact (hf_pos (φ m + 1)).ne' hc0)
        · exact ⟨u, hu, hcu⟩
      obtain ⟨φ, hφ_mono, hu_ex⟩ := hfreq
      choose u hu_mem hu_eq using hu_ex
      obtain ⟨u₀, hu₀_mem, ψ, hψ_mono, hu_lim⟩ :=
        (isCompact_effrosWinklerSlice hK_closed R hR).tendsto_subseq hu_mem
      have hc_sub : Filter.Tendsto (fun k => c (φ (ψ k))) Filter.atTop (nhds (0 : ℝ)) :=
        hw0 ▸ (hc_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      have hsmul_lim : Filter.Tendsto (fun k => seq (φ (ψ k))) Filter.atTop
          (nhds ((0 : ℝ) • u₀)) := by
        simp_rw [hu_eq]
        exact hc_sub.smul hu_lim
      have hw_zero : w = 0 := by
        simpa [zero_smul] using tendsto_nhds_unique
          (hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hsmul_lim
      rw [hw_zero]
      exact ⟨d, 0, hK0 d, 0, by ext i j; simp, by ext c' i j; simp⟩
  · have hev : ∀ᶠ n in Filter.atTop, c n ≠ 0 := hc_lim.eventually_ne hw_pos.ne'
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hu_ex : ∀ k, ∃ u ∈ effrosWinklerSlice K d, seq (N + k) = c (N + k) • u := fun k => by
      rcases hcases (N + k) with ⟨hc0, _⟩ | ⟨u, hu, hcu⟩
      · exact False.elim (hN (N + k) (Nat.le_add_right _ _) hc0)
      · exact ⟨u, hu, hcu⟩
    choose u hu_mem hu_eq using hu_ex
    obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hu_lim⟩ :=
      (isCompact_effrosWinklerSlice hK_closed R hR).tendsto_subseq hu_mem
    have hc_sub : Filter.Tendsto (fun k => c (N + φ k)) Filter.atTop (nhds wTr) :=
      hc_lim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
        |>.congr fun k => add_comm (φ k) N)
    have hseq_sub : Filter.Tendsto (fun k => seq (N + φ k)) Filter.atTop (nhds w) :=
      hlim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
        |>.congr fun k => add_comm (φ k) N)
    have hw_eq : w = wTr • u₀ := by
      refine tendsto_nhds_unique hseq_sub ?_
      simp_rw [hu_eq]
      exact hc_sub.smul hu_lim
    rcases hu₀_mem with ⟨X, hX, B, _, hB1, hB2⟩
    refine ⟨d, X, hX, Real.sqrt wTr • B, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hw_eq
      change (w.1 : Matrix (Fin d) (Fin d) ℝ) =
        (Real.sqrt wTr • B)ᵀ * (Real.sqrt wTr • B)
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Real.mul_self_sqrt hw_pos.le, ← hB1]
      exact h1
    · ext c' i j
      have h2 := congrFun (congrArg Prod.snd hw_eq) c'
      change w.2 c' i j = ((Real.sqrt wTr • B)ᵀ * X c' * (Real.sqrt wTr • B)) i j
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Real.mul_self_sqrt hw_pos.le]
      have hB2' := congrFun hB2 c'
      change w.2 c' i j = wTr * (Bᵀ * X c' * B) i j
      rw [← hB2']
      exact congrFun (congrFun h2 i) j

/-- **Effros–Winkler ('97) / Helton–McCullough ('12, *Ann. Math. '12*) Matrix-Convex LMI
Separation (`effros_winkler_lmi_separation`):**
for any closed bounded matrix-convex set `K` containing `0` and any symmetric `d`-dimensional tuple
`Z ∉ K d`, there exists a symmetric `d × d` monic pencil `L` such that `K m ⊆ FreeSpectrahedron L m`
at ALL matrix dimensions `m` simultaneously, yet `Z ∉ FreeSpectrahedron L d`. -/
theorem effros_winkler_lmi_separation {g : Nat}
    {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)}
    (hK : IsMatrixConvex K) (hK0 : ∀ d, (0 : Fin g → Matrix (Fin d) (Fin d) ℝ) ∈ K d)
    (hK_closed : ∀ d, IsClosed (K d))
    (hK_bdd : ∀ d, ∃ R : ℝ, ∀ X ∈ K d, ∀ j a b, |X j a b| ≤ R)
    {d : Nat} {Z : Fin g → Matrix (Fin d) (Fin d) ℝ} (hZ_sym : IsSymTuple Z) (hZ_not : Z ∉ K d) :
    ∃ L : Fin g → Matrix (Fin d) (Fin d) ℝ,
      IsSymTuple L ∧ (∀ m : Nat, K m ⊆ FreeSpectrahedron L m) ∧ Z ∉ FreeSpectrahedron L d := by
  classical
  have hd_pos : 0 < d := by
    by_contra! hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_le_zero hd0
    subst hd_eq
    have hZ0 : Z = 0 := by ext j i; exact Fin.elim0 i
    exact hZ_not (hZ0 ▸ hK0 0)
  let pt1Z : (Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ) :=
    ((1 : Matrix (Fin d) (Fin d) ℝ), Z)
  have h1Z_not : pt1Z ∉ effrosWinklerCone K d := by
    rintro ⟨m, X, hX, V, hp1, hp2⟩
    have hV_iso : IsIsoCompression V := hp1.symm
    have heq : Z = tupleCompress V X := hp2
    exact hZ_not (heq ▸ hK.2.2 m d V hV_iso X hX)
  obtain ⟨R, hR⟩ := hK_bdd d
  obtain ⟨f, α, hf_neg, hf_cone⟩ := geometric_hahn_banach_point_closed
    (convex_effrosWinklerCone hK d) (isClosed_effrosWinklerCone hK hK0 (hK_closed d) R hR) h1Z_not
  have hcone_nonneg : ∀ p ∈ effrosWinklerCone K d, 0 ≤ f p := fun p hp => by
    by_contra! hfp
    let t : ℝ := (|α| + 1) / (-f p)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hfp)
    rcases hp with ⟨m, X, hX, V, hp1, hp2⟩
    have htp : t • p ∈ effrosWinklerCone K d := by
      refine ⟨m, X, hX, Real.sqrt t • V, ?_, ?_⟩
      · ext i j
        change t * p.1 i j = ((Real.sqrt t • V)ᵀ * (Real.sqrt t • V)) i j
        rw [hp1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Real.mul_self_sqrt ht_pos.le]
        rfl
      · ext c i j
        change t * p.2 c i j = ((Real.sqrt t • V)ᵀ * X c * (Real.sqrt t • V)) i j
        rw [hp2, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, Real.mul_self_sqrt ht_pos.le]
        rfl
    have hlt := hf_cone (t • p) htp
    rw [map_smul, smul_eq_mul] at hlt
    have hval : t * f p = -(|α| + 1) := by
      dsimp [t]; field_simp [hfp.ne]
    have habs := neg_abs_le α
    linarith
  have hf_Z_neg : f pt1Z < 0 := by
    have h0mem : (0 : (Fin d → Fin d → ℝ) × (Fin g → Fin d → Fin d → ℝ)) ∈
        effrosWinklerCone K d := ⟨d, 0, hK0 d, 0, by ext i j; simp, by ext c i j; simp⟩
    have hα : α < 0 := by simpa using hf_cone 0 h0mem
    exact hf_neg.trans hα
  obtain ⟨P, Φ, hP_sym, hΦ_sym, hf_sym_eq⟩ := extract_sym_functional_pairing f
  have hP_psd : P.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hP_sym, fun u => ?_⟩
    let V : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ a => u a
    have hmem : (((Vᵀ * V : Matrix (Fin d) (Fin d) ℝ) : Fin d → Fin d → ℝ),
        ((0 : Fin g → Matrix (Fin d) (Fin d) ℝ) : Fin g → Fin d → Fin d → ℝ)) ∈
        effrosWinklerCone K d := by
      refine ⟨1, 0, hK0 1, V, rfl, ?_⟩
      ext c i j; simp
    have hnn := hcone_nonneg _ hmem
    have hnn' : 0 ≤ matPairInner P Φ (Vᵀ * V) 0 :=
      (hf_sym_eq (Vᵀ * V) 0 (by simp [Matrix.transpose_mul]) (isSymTuple_zero g d)) ▸ hnn
    have hq : star u ⬝ᵥ (P *ᵥ u) = matPairInner P Φ (Vᵀ * V) 0 := by
      have h0 : (∑ j : Fin g, ∑ i : Fin d, ∑ k : Fin d,
          Φ j i k * (0 : Fin g → Fin d → Fin d → ℝ) j i k) = 0 := by simp
      calc
        star u ⬝ᵥ (P *ᵥ u) = ∑ i : Fin d, ∑ k : Fin d, u i * (P i k * u k) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ i : Fin d, ∑ k : Fin d, P i k * (u i * u k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin d, ∑ k : Fin d, P i k * (Vᵀ * V) i k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
            simp [V, Matrix.mul_apply]
        _ = matPairInner P Φ (Vᵀ * V) 0 := by unfold matPairInner; rw [h0, add_zero]
    rw [hq]; exact hnn'
  let ε : ℝ := (-f pt1Z) / (2 * (d : ℝ))
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hf_Z_neg) (by positivity)
  let P_ε : Matrix (Fin d) (Fin d) ℝ := P + ε • 1
  have hPε_pos : P_ε.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun u hu => ?_⟩
    · change P_εᴴ = P_ε
      ext i k
      have hP1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i k) hP_sym
      simp only [Matrix.transpose_apply] at hP1
      by_cases hik : i = k <;> simp [P_ε, hP1, hik, eq_comm]
    · have h1 := hP_psd.dotProduct_mulVec_nonneg u
      have h2 : 0 < star u ⬝ᵥ ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u) := by
        have heq : star u ⬝ᵥ ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u) =
            ε * ∑ i : Fin d, u i * u i := by
          simp only [star_trivial, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq]
        refine mul_pos hε_pos ?_
        by_contra! hle
        have hsum0 : ∑ i : Fin d, u i * u i = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        apply hu; ext i
        have := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (u k)) |>.mp hsum0 i
          (Finset.mem_univ _)
        exact mul_self_eq_zero.mp this
      have hadd : star u ⬝ᵥ (P_ε *ᵥ u) = star u ⬝ᵥ (P *ᵥ u) +
          star u ⬝ᵥ ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u) := by
        simp [P_ε, Matrix.add_mulVec, dotProduct_add]
      linarith
  obtain ⟨R_mat, Rinv, hRRinv, hRinvR, hRtR⟩ := posDef_factor_transpose_mul_self hPε_pos
  let L : Fin g → Matrix (Fin d) (Fin d) ℝ := fun j => Rinvᵀ * Φ j * Rinv
  have hL_sym : IsSymTuple L := fun j => by
    simp only [L, Matrix.transpose_mul, Matrix.transpose_transpose, hΦ_sym j, Matrix.mul_assoc]
  refine ⟨L, hL_sym, fun m X hX => ⟨hK.1 m X hX, ?_⟩, ?_⟩
  · -- Prove `(evalMonicPencil L X).PosSemidef` via congruence `(Rinv ⊗ₖ 1_m)` on `M_inner`
    let M_inner : Matrix (Fin d × Fin m) (Fin d × Fin m) ℝ :=
      P_ε ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) + ∑ j : Fin g, Φ j ⊗ₖ X j
    have hM_psd : M_inner.PosSemidef := by
      have hM_sym : M_inner.IsHermitian := by
        change M_innerᴴ = M_inner
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [M_inner, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, star_trivial, P_ε, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hP1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M a₁ a₂) hP_sym
        simp only [Matrix.transpose_apply] at hP1
        rw [hP1]
        simp only [eq_comm (a := a₂), eq_comm (a := b₂)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hΦ1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M a₁ a₂) (hΦ_sym j)
        have hX1 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M b₁ b₂) (hK.1 m X hX j)
        simp only [Matrix.transpose_apply] at hΦ1 hX1
        rw [hΦ1, hX1]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hM_sym, fun v => ?_⟩
      let V : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun b a => v (a, b)
      have hV_mem : (((Vᵀ * V : Matrix (Fin d) (Fin d) ℝ) : Fin d → Fin d → ℝ),
          fun j => (Vᵀ * X j * V : Matrix (Fin d) (Fin d) ℝ)) ∈ effrosWinklerCone K d :=
        ⟨m, X, hX, V, rfl, rfl⟩
      have hcone := hcone_nonneg _ hV_mem
      have hcone' : 0 ≤ matPairInner P Φ (Vᵀ * V) (fun j => Vᵀ * X j * V) :=
        (hf_sym_eq (Vᵀ * V) (fun j => Vᵀ * X j * V) (by simp [Matrix.transpose_mul])
          (isSymTuple_tupleCompress V (hK.1 m X hX))) ▸ hcone
      have hquad_eq : star v ⬝ᵥ (M_inner *ᵥ v) =
          matPairInner P Φ (Vᵀ * V) (fun j => Vᵀ * X j * V) +
            ε * ∑ i : Fin d, ∑ b : Fin m, V b i * V b i := by
        have hm_split : star v ⬝ᵥ (M_inner *ᵥ v) =
            star v ⬝ᵥ ((P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) +
            star v ⬝ᵥ (((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) ⊗ₖ
              (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) +
            star v ⬝ᵥ ((∑ j : Fin g, Φ j ⊗ₖ X j) *ᵥ v) := by
          simp only [M_inner, P_ε, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add]
        have hp_tr : star v ⬝ᵥ ((P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) =
            ∑ i : Fin d, ∑ k : Fin d, P i k * (Vᵀ * V) i k := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply,
            V, Matrix.of_apply]
          have hinner : ∀ a : Fin d, ∀ b : Fin m,
              (∑ a' : Fin d, ∑ b' : Fin m,
                (P a a' * if b = b' then (1 : ℝ) else 0) * v (a', b')) =
              ∑ a' : Fin d, P a a' * v (a', b) := fun a b => by
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp [mul_ite]
          simp_rw [hinner]
          calc
            ∑ a : Fin d, ∑ b : Fin m, v (a, b) * ∑ a' : Fin d, P a a' * v (a', b)
                = ∑ a : Fin d, ∑ a' : Fin d, ∑ b : Fin m, P a a' * (v (a, b) * v (a', b)) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring
            _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
                  rw [Finset.mul_sum]
        have heps_tr : star v ⬝ᵥ (((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) ⊗ₖ
              (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) =
            ε * ∑ i : Fin d, ∑ b : Fin m, V b i * V b i := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type, V,
            Matrix.of_apply]
          have hinner : ∀ a : Fin d, ∀ b : Fin m,
              (∑ a' : Fin d, ∑ b' : Fin m,
                ((ε * if a = a' then (1 : ℝ) else 0) * if b = b' then (1 : ℝ) else 0) *
                  v (a', b')) =
              ε * v (a, b) := fun a b => by
            simp [mul_ite, ite_mul]
          simp_rw [hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
        have hV_entry : ∀ j : Fin g, ∀ i k : Fin d,
            (Vᵀ * X j * V) i k = ∑ s : Fin m, ∑ r : Fin m, v (i, r) * X j r s * v (k, s) :=
          fun j i k => by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Finset.sum_mul]
        have hj_term : ∀ j : Fin g,
            star v ⬝ᵥ ((Φ j ⊗ₖ X j) *ᵥ v) = ∑ i : Fin d, ∑ k : Fin d, Φ j i k * (Vᵀ * X j * V) i k :=
          fun j => by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply,
              Fintype.sum_prod_type, hV_entry]
            calc
              ∑ a : Fin d, ∑ b : Fin m, v (a, b) * ∑ a' : Fin d, ∑ b' : Fin m,
                  Φ j a a' * X j b b' * v (a', b')
                  = ∑ a : Fin d, ∑ a' : Fin d, ∑ b' : Fin m, ∑ b : Fin m,
                      Φ j a a' * (v (a, b) * X j b b' * v (a', b')) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a' _ => ?_; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by ring
              _ = ∑ i : Fin d, ∑ k : Fin d, Φ j i k * ∑ s : Fin m, ∑ r : Fin m,
                    v (i, r) * X j r s * v (k, s) := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
        have hj_tr : star v ⬝ᵥ ((∑ j : Fin g, Φ j ⊗ₖ X j) *ᵥ v) =
            ∑ j : Fin g, ∑ i : Fin d, ∑ k : Fin d, Φ j i k * (Vᵀ * X j * V) i k := by
          simp only [Matrix.sum_mulVec, dotProduct_sum, Finset.sum_congr rfl fun j _ => hj_term j]
        rw [hm_split, hp_tr, heps_tr, hj_tr]
        unfold matPairInner; ring
      rw [hquad_eq]
      exact add_nonneg hcone' (mul_nonneg hε_pos.le (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun b _ => mul_self_nonneg _))
    let W : Matrix (Fin d × Fin m) (Fin d × Fin m) ℝ := Rinv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
    have hWt : Wᵀ = Rinvᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [W, Matrix.one_apply, eq_comm]
    have hid_mon : evalMonicPencil L X = Wᵀ * M_inner * W := by
      have h1 : Wᵀ * (P_ε ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) * W =
          (1 : Matrix (Fin d × Fin m) (Fin d × Fin m) ℝ) := by
        have hRinP : Rinvᵀ * P_ε * Rinv = 1 := by
          calc
            Rinvᵀ * P_ε * Rinv = Rinvᵀ * (R_matᵀ * R_mat) * Rinv := by rw [hRtR]
            _ = (R_mat * Rinv)ᵀ * (R_mat * Rinv) := by
                simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hRRinv, Matrix.transpose_one, Matrix.one_mul]
        rw [hWt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, hRinP, Matrix.one_kronecker_one]
      have h2 : Wᵀ * (∑ j : Fin g, Φ j ⊗ₖ X j) * W = ∑ j : Fin g, L j ⊗ₖ X j := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hWt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one]
      calc
        evalMonicPencil L X = 1 + ∑ j : Fin g, L j ⊗ₖ X j := rfl
        _ = Wᵀ * (P_ε ⊗ₖ 1) * W + Wᵀ * (∑ j : Fin g, Φ j ⊗ₖ X j) * W := by rw [h1, h2]
        _ = Wᵀ * M_inner * W := by simp only [M_inner, Matrix.mul_add, Matrix.add_mul]
    rw [hid_mon]
    exact posSemidef_transpose_cong hM_psd W
  · intro hZ_in
    have hZ_psd : (evalMonicPencil L Z).PosSemidef := hZ_in.2
    let W' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ := R_mat ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    have hWt' : W'ᵀ = R_matᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [W', Matrix.one_apply, eq_comm]
    let M_Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
      P_ε ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ j : Fin g, Φ j ⊗ₖ Z j
    have hMZ_eq : W'ᵀ * evalMonicPencil L Z * W' = M_Z := by
      have h1 : W'ᵀ * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ) * W' =
          P_ε ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [Matrix.mul_one, hWt', ← Matrix.mul_kronecker_mul, Matrix.one_mul, hRtR]
      have h2 : W'ᵀ * (∑ j : Fin g, L j ⊗ₖ Z j) * W' = ∑ j : Fin g, Φ j ⊗ₖ Z j := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hWt', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one]
        congr 1
        calc
          R_matᵀ * L j * R_mat = (Rinv * R_mat)ᵀ * Φ j * (Rinv * R_mat) := by
            simp [L, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Φ j := by rw [hRinvR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      calc
        W'ᵀ * evalMonicPencil L Z * W' =
            W'ᵀ * 1 * W' + W'ᵀ * (∑ j : Fin g, L j ⊗ₖ Z j) * W' := by
          simp [evalMonicPencil, Matrix.mul_add, Matrix.add_mul]
        _ = M_Z := by rw [h1, h2]
    have hMZ_psd : M_Z.PosSemidef := hMZ_eq ▸ posSemidef_transpose_cong hZ_psd W'
    let v₀ : Fin d × Fin d → ℝ := fun (a, b) => if a = b then 1 else 0
    have hv₀_nn := hMZ_psd.dotProduct_mulVec_nonneg v₀
    have hv₀_val : star v₀ ⬝ᵥ (M_Z *ᵥ v₀) = f pt1Z + ε * (d : ℝ) := by
      have hf1 : f pt1Z = matPairInner P Φ (1 : Matrix (Fin d) (Fin d) ℝ) Z :=
        hf_sym_eq 1 Z Matrix.transpose_one hZ_sym
      rw [hf1]
      have hdiag_P : (∑ p : Fin d × Fin d, v₀ p * ∑ p' : Fin d × Fin d,
            (P_ε p.1 p'.1 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 p'.2) * v₀ p') =
          (∑ i : Fin d, P i i) + ε * (d : ℝ) := by
        simp only [Fintype.sum_prod_type, v₀, P_ε, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        have h1 : ∀ a b : Fin d, ((if a = b then (1 : ℝ) else 0) *
            ∑ a' : Fin d, ∑ b' : Fin d,
              ((P a a' + ε * if a = a' then 1 else 0) * if b = b' then 1 else 0) *
                (if a' = b' then (1 : ℝ) else 0)) =
            if a = b then P a a + ε else 0 := fun a b => by
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        simp only [h1]
        have h2 : ∑ a : Fin d, ∑ b : Fin d, (if a = b then P a a + ε else 0) =
            ∑ a : Fin d, (P a a + ε) :=
          Finset.sum_congr rfl fun a _ => by simp
        rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm]
      have hZ_sum : (∑ p : Fin d × Fin d, v₀ p * ∑ p' : Fin d × Fin d,
            (∑ j : Fin g, Φ j p.1 p'.1 * Z j p.2 p'.2) * v₀ p') =
          ∑ j : Fin g, ∑ i : Fin d, ∑ k : Fin d, Φ j i k * Z j i k := by
        simp only [Fintype.sum_prod_type, v₀]
        have h1 : ∀ a b : Fin d, ((if a = b then (1 : ℝ) else 0) *
            ∑ a' : Fin d, ∑ b' : Fin d,
              (∑ j : Fin g, Φ j a a' * Z j b b') * (if a' = b' then (1 : ℝ) else 0)) =
            if a = b then ∑ a' : Fin d, ∑ j : Fin g, Φ j a a' * Z j a a' else 0 := fun a b => by
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        simp only [h1]
        have h2 : ∑ a : Fin d, ∑ b : Fin d,
            (if a = b then ∑ a' : Fin d, ∑ j : Fin g, Φ j a a' * Z j a a' else 0) =
            ∑ a : Fin d, ∑ a' : Fin d, ∑ j : Fin g, Φ j a a' * Z j a a' :=
          Finset.sum_congr rfl fun a _ => by simp
        rw [h2]
        calc
          ∑ a : Fin d, ∑ a' : Fin d, ∑ j : Fin g, Φ j a a' * Z j a a'
              = ∑ a : Fin d, ∑ j : Fin g, ∑ a' : Fin d, Φ j a a' * Z j a a' :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ j : Fin g, ∑ a : Fin d, ∑ a' : Fin d, Φ j a a' * Z j a a' := Finset.sum_comm
      have hP_diag : (∑ i : Fin d, ∑ k : Fin d, P i k * (1 : Matrix (Fin d) (Fin d) ℝ) i k) =
          ∑ i : Fin d, P i i :=
        Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply]
      have hsplit : star v₀ ⬝ᵥ (M_Z *ᵥ v₀) =
          (∑ p : Fin d × Fin d, v₀ p * ∑ p' : Fin d × Fin d,
            (P_ε p.1 p'.1 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 p'.2) * v₀ p') +
          (∑ p : Fin d × Fin d, v₀ p * ∑ p' : Fin d × Fin d,
            (∑ j : Fin g, Φ j p.1 p'.1 * Z j p.2 p'.2) * v₀ p') := by
        simp only [M_Z, star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply,
          Matrix.sum_apply, Matrix.kroneckerMap_apply, add_mul, mul_add, Finset.mul_sum,
          Finset.sum_add_distrib]
      rw [hsplit, hdiag_P, hZ_sum]; unfold matPairInner; rw [hP_diag]
      ring
    have hlt : f pt1Z + ε * (d : ℝ) < 0 := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      dsimp [ε]
      rw [show (-f pt1Z) / (2 * (d : ℝ)) * (d : ℝ) = (-f pt1Z) / 2 by field_simp [hd_ne]]
      linarith
    linarith

/-- **Effros–Winkler / Helton–McCullough ('12) Exact LMI Intersection Representation
(`bounded_matrixConvex_eq_iInter_freeSpectrahedron`):**
every closed bounded matrix-convex set `K` containing `0` equals at every level `d` the exact
intersection of all `d × d` monic free spectrahedra containing `K` across all matrix levels. -/
theorem bounded_matrixConvex_eq_iInter_freeSpectrahedron {g : Nat}
    {K : ∀ d : Nat, Set (Fin g → Matrix (Fin d) (Fin d) ℝ)}
    (hK : IsMatrixConvex K) (hK0 : ∀ d, (0 : Fin g → Matrix (Fin d) (Fin d) ℝ) ∈ K d)
    (hK_closed : ∀ d, IsClosed (K d))
    (hK_bdd : ∀ d, ∃ R : ℝ, ∀ X ∈ K d, ∀ j a b, |X j a b| ≤ R)
    (d : Nat) :
    K d = ⋂ L : { L : Fin g → Matrix (Fin d) (Fin d) ℝ //
      IsSymTuple L ∧ ∀ m, K m ⊆ FreeSpectrahedron L m }, FreeSpectrahedron L.1 d := by
  ext Z
  simp only [Set.mem_iInter, Subtype.forall]
  constructor
  · intro hZ L hL; exact hL.2 d hZ
  · intro hZ_all
    by_contra hZ_not
    by_cases hZ_sym : IsSymTuple Z
    · obtain ⟨L, hL_sym, hL_sub, hZ_out⟩ :=
        effros_winkler_lmi_separation hK hK0 hK_closed hK_bdd hZ_sym hZ_not
      exact hZ_out (hZ_all L ⟨hL_sym, hL_sub⟩)
    · have h0_sym : IsSymTuple (0 : Fin g → Matrix (Fin d) (Fin d) ℝ) := isSymTuple_zero g d
      exact hZ_sym (hZ_all 0 ⟨h0_sym, fun m X hX => ⟨hK.1 m X hX, by
        simp [evalMonicPencil, Matrix.PosSemidef.one]⟩⟩).1

end EffrosWinkler

/-! ## Section 3: HKM '12 Convex Positivstellensatz & Spectrahedral Inclusion -/

section HeltonKlepMcCullough2012

/-- General symmetric linear pencil evaluation `L(X) = B₀ ⊗ₖ 1_d + ∑ j, B_j ⊗ₖ X_j`. -/
noncomputable def evalLinearPencil {m g d : Nat} (B₀ : Matrix (Fin m) (Fin m) ℝ)
    (B : Fin g → Matrix (Fin m) (Fin m) ℝ) (X : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  B₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ j : Fin g, B j ⊗ₖ X j

/-- Choi partial trace `tr₁ G` (`(m₂ × m₂)` matrix) of `G : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ`. -/
private def choiPartialTrace {m₁ m₂ : Nat}
    (G : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) : Matrix (Fin m₂) (Fin m₂) ℝ :=
  Matrix.of fun b₁ b₂ => ∑ a : Fin m₁, G (a, b₁) (a, b₂)

/-- Choi channel contraction `choiApply A_j G` (`(m₂ × m₂)` matrix). -/
private def choiApply {m₁ m₂ : Nat} (M : Matrix (Fin m₁) (Fin m₁) ℝ)
    (G : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) : Matrix (Fin m₂) (Fin m₂) ℝ :=
  Matrix.of fun b₁ b₂ => ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, M a₁ a₂ * G (a₁, b₁) (a₂, b₂)

/-- Unified Choi/slack cone parameterized by `allowSlack : Bool` (`true` for general linear
pencils with `C ≽ 0`, `false` for exact UCP maps with `C = 0`). -/
private def hkmGenCone {m₁ m₂ g : Nat} (allowSlack : Bool)
    (A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ) :
    Set ((Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ)) :=
  { p | ∃ (G : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) (C : Matrix (Fin m₂) (Fin m₂) ℝ),
    G.PosSemidef ∧ C.PosSemidef ∧ (allowSlack = false → C = 0) ∧
      p.1 = choiPartialTrace G + C ∧ p.2 = fun j => choiApply (A j) G }

/-- Unit-trace slice of `hkmGenCone allowSlack A`. -/
private def hkmGenSlice {m₁ m₂ g : Nat} (allowSlack : Bool)
    (A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ) :
    Set ((Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ)) :=
  { p | ∃ (G : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) (C : Matrix (Fin m₂) (Fin m₂) ℝ),
    G.PosSemidef ∧ C.PosSemidef ∧ (allowSlack = false → C = 0) ∧ G.trace + C.trace = 1 ∧
      p.1 = choiPartialTrace G + C ∧ p.2 = fun j => choiApply (A j) G }

/-- `hkmGenSlice allowSlack A` is compact. -/
private lemma isCompact_hkmGenSlice {m₁ m₂ g : Nat} (allowSlack : Bool)
    (A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ) :
    IsCompact (hkmGenSlice (m₂ := m₂) allowSlack A) := by
  classical
  let K_GC : Set (Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ) :=
    { q | q.1.PosSemidef ∧ q.2.PosSemidef ∧ (allowSlack = false → q.2 = 0) ∧
      q.1.trace + q.2.trace = 1 }
  have hclosed_GC : IsClosed K_GC := by
    have h1 : IsClosed { q : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ |
        q.1.PosSemidef } := isClosed_posSemidef_set.preimage continuous_fst
    have h2 : IsClosed { q : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ |
        q.2.PosSemidef } := isClosed_posSemidef_set.preimage continuous_snd
    have h3 : IsClosed { q : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ |
        allowSlack = false → q.2 = 0 } := by
      cases allowSlack
      · simpa using isClosed_eq continuous_snd continuous_const
      · simp
    have h4 : IsClosed { q : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ |
        q.1.trace + q.2.trace = 1 } :=
      isClosed_eq ((Continuous.matrix_trace continuous_fst).add (Continuous.matrix_trace continuous_snd))
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub_GC : K_GC ⊆
      (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨G, C⟩ ⟨hG, hC, _, htr⟩
    dsimp only at hG hC htr
    have hG_tr_nn : 0 ≤ G.trace := Finset.sum_nonneg fun i _ => by
      have := hG.dotProduct_mulVec_nonneg (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
    have hC_tr_nn : 0 ≤ C.trace := Finset.sum_nonneg fun i _ => by
      have := hC.dotProduct_mulVec_nonneg (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
    exact ⟨fun u _ v _ => posSemidef_entry_mem_Icc_of_trace_le_one hG (by linarith) u v,
      fun u _ v _ => posSemidef_entry_mem_Icc_of_trace_le_one hC (by linarith) u v⟩
  have hcomp_GC : IsCompact K_GC :=
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset
      hclosed_GC hsub_GC
  let Ψ : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ →
      (Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ) :=
    fun q => (choiPartialTrace q.1 + q.2, fun j => choiApply (A j) q.1)
  have hG_entry : ∀ p₁ p₂ : Fin m₁ × Fin m₂,
      Continuous fun q : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ =>
        q.1 p₁ p₂ := fun p₁ p₂ =>
    (continuous_apply p₂ : Continuous fun r : Fin m₁ × Fin m₂ → ℝ => r p₂).comp
      ((continuous_apply p₁ :
        Continuous fun G : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ => G p₁).comp
        continuous_fst)
  have hPsi_cont : Continuous Ψ := by
    refine Continuous.prodMk ?_ (continuous_pi fun j => ?_)
    · refine continuous_pi fun b₁ => continuous_pi fun b₂ => ?_
      change Continuous fun q :
          Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ =>
        (∑ a : Fin m₁, q.1 (a, b₁) (a, b₂)) + q.2 b₁ b₂
      exact (continuous_finsetSum _ fun a _ => hG_entry (a, b₁) (a, b₂)).add
        ((continuous_apply b₂ : Continuous fun r : Fin m₂ → ℝ => r b₂).comp
          ((continuous_apply b₁ :
            Continuous fun C : Matrix (Fin m₂) (Fin m₂) ℝ => C b₁).comp continuous_snd))
    · refine continuous_pi fun b₁ => continuous_pi fun b₂ => ?_
      change Continuous fun q :
          Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ × Matrix (Fin m₂) (Fin m₂) ℝ =>
        ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, A j a₁ a₂ * q.1 (a₁, b₁) (a₂, b₂)
      exact continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ =>
        continuous_const.mul (hG_entry (a₁, b₁) (a₂, b₂))
  have himg : hkmGenSlice allowSlack A = Ψ '' K_GC := by
    ext ⟨P, Y⟩
    simp only [hkmGenSlice, Set.mem_ofPred_eq, Set.mem_image, K_GC, Prod.exists]
    constructor
    · rintro ⟨G, C, hG, hC, hS, htr, rfl, rfl⟩; exact ⟨G, C, ⟨hG, hC, hS, htr⟩, rfl⟩
    · rintro ⟨G, C, ⟨hG, hC, hS, htr⟩, heq⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact ⟨G, C, hG, hC, hS, htr, h1.symm, h2.symm⟩
  rw [himg]
  exact hcomp_GC.image hPsi_cont

/-- `hkmGenCone allowSlack A` is convex. -/
private lemma convex_hkmGenCone {m₁ m₂ g : Nat} (allowSlack : Bool)
    (A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ) :
    Convex ℝ (hkmGenCone (m₂ := m₂) allowSlack A) := by
  rintro p₁ ⟨G₁, C₁, hG₁, hC₁, hS₁, hp11, hp12⟩ p₂ ⟨G₂, C₂, hG₂, hC₂, hS₂, hp21, hp22⟩ a b ha hb _
  refine ⟨a • G₁ + b • G₂, a • C₁ + b • C₂,
    (hG₁.smul ha).add (hG₂.smul hb), (hC₁.smul ha).add (hC₂.smul hb),
    fun hf => by rw [hS₁ hf, hS₂ hf]; simp, ?_, ?_⟩
  · ext b₁ b₂
    have h1 := congrFun (congrFun hp11 b₁) b₂
    have h2 := congrFun (congrFun hp21 b₁) b₂
    change a * p₁.1 b₁ b₂ + b * p₂.1 b₁ b₂ =
      choiPartialTrace (a • G₁ + b • G₂) b₁ b₂ + (a • C₁ + b • C₂) b₁ b₂
    rw [h1, h2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, choiPartialTrace, Matrix.of_apply,
      mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  · ext j b₁ b₂
    have h1 := congrFun (congrFun (congrFun hp12 j) b₁) b₂
    have h2 := congrFun (congrFun (congrFun hp22 j) b₁) b₂
    change a * p₁.2 j b₁ b₂ + b * p₂.2 j b₁ b₂ = choiApply (A j) (a • G₁ + b • G₂) b₁ b₂
    rw [h1, h2]
    simp only [choiApply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `hkmGenCone allowSlack A` is closed. -/
private lemma isClosed_hkmGenCone {m₁ m₂ g : Nat} (allowSlack : Bool)
    (A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ) :
    IsClosed (hkmGenCone (m₂ := m₂) allowSlack A) := by
  refine IsSeqClosed.isClosed fun seq w hseq hlim => ?_
  choose G C hG_psd hC_psd hS hp1 hp2 using hseq
  let tr : ℕ → ℝ := fun n => (G n).trace + (C n).trace
  have htr_nn : ∀ n, 0 ≤ tr n := fun n => add_nonneg
    (Finset.sum_nonneg fun i _ => by
      have := (hG_psd n).dotProduct_mulVec_nonneg (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this)
    (Finset.sum_nonneg fun i _ => by
      have := (hC_psd n).dotProduct_mulVec_nonneg (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this)
  let seqTr : ℕ → ℝ := fun n => Matrix.trace ((seq n).1 : Matrix (Fin m₂) (Fin m₂) ℝ)
  let wTr : ℝ := Matrix.trace (w.1 : Matrix (Fin m₂) (Fin m₂) ℝ)
  have htr_eq : ∀ n, seqTr n = tr n := fun n => by
    have h1 : ((seq n).1 : Matrix (Fin m₂) (Fin m₂) ℝ) = choiPartialTrace (G n) + C n := hp1 n
    dsimp only [seqTr, tr]
    rw [h1, Matrix.trace_add]
    simp only [choiPartialTrace, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hseqTr_lim : Filter.Tendsto seqTr Filter.atTop (nhds wTr) :=
    (Continuous.matrix_trace (continuous_fst : Continuous fun
      p : (Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ) =>
        (p.1 : Matrix (Fin m₂) (Fin m₂) ℝ))).continuousAt.tendsto.comp hlim
  have htr_lim : Filter.Tendsto tr Filter.atTop (nhds wTr) := hseqTr_lim.congr htr_eq
  have hw_nn : 0 ≤ wTr := ge_of_tendsto htr_lim (Filter.Eventually.of_forall htr_nn)
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · by_cases hsub : ∃ N, ∀ n ≥ N, tr n = 0
    · obtain ⟨N, hN⟩ := hsub
      have hw_zero : w = 0 := tendsto_nhds_unique (hlim.comp (Filter.tendsto_add_atTop_nat N))
        (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => by
          have htr0 := hN (k + N) (Nat.le_add_left _ _)
          have hGnn : 0 ≤ (G (k + N)).trace := Finset.sum_nonneg fun i _ => by
            have := (hG_psd (k + N)).dotProduct_mulVec_nonneg (Pi.single i 1)
            simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
          have hCnn : 0 ≤ (C (k + N)).trace := Finset.sum_nonneg fun i _ => by
            have := (hC_psd (k + N)).dotProduct_mulVec_nonneg (Pi.single i 1)
            simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
          have hG0 : G (k + N) = 0 :=
            posSemidef_eq_zero_of_trace_eq_zero (hG_psd (k + N)) (by dsimp [tr] at htr0; linarith)
          have hC0 : C (k + N) = 0 :=
            posSemidef_eq_zero_of_trace_eq_zero (hC_psd (k + N)) (by dsimp [tr] at htr0; linarith)
          exact (by apply Prod.ext <;> ext <;>
            simp [hp1 _, hp2 _, hG0, hC0, choiPartialTrace, choiApply] :
              (0 : _) = seq (k + N))))
      rw [hw_zero]; exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, fun _ => rfl,
        by ext b₁ b₂; simp [choiPartialTrace], by ext j b₁ b₂; simp [choiApply]⟩
    · push Not at hsub
      have hstep : ∀ M, ∃ n ≥ M, 0 < tr n := fun M => by
        obtain ⟨n, hn, hne⟩ := hsub M; exact ⟨n, hn, lt_of_le_of_ne (htr_nn n) (Ne.symm hne)⟩
      choose f hf_ge hf_pos using hstep
      let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f (prev + 1))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf_ge (φ k + 1))
      have htr_φ_pos : ∀ k, 0 < tr (φ k) := fun k => by
        cases k with | zero => exact hf_pos 0 | succ m => exact hf_pos (φ m + 1)
      let u : ℕ → (Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ) := fun k => (tr (φ k))⁻¹ • seq (φ k)
      have hu_mem : ∀ k, u k ∈ hkmGenSlice allowSlack A := fun k => by
        refine ⟨(tr (φ k))⁻¹ • G (φ k), (tr (φ k))⁻¹ • C (φ k),
          (hG_psd (φ k)).smul (inv_nonneg.mpr (htr_φ_pos k).le),
          (hC_psd (φ k)).smul (inv_nonneg.mpr (htr_φ_pos k).le),
          fun hf => by rw [hS (φ k) hf, smul_zero], ?_, ?_, ?_⟩
        · rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
          exact inv_mul_cancel₀ (htr_φ_pos k).ne'
        · ext b₁ b₂
          have h1 := congrFun (congrFun (hp1 (φ k)) b₁) b₂
          change (tr (φ k))⁻¹ * (seq (φ k)).1 b₁ b₂ =
            choiPartialTrace ((tr (φ k))⁻¹ • G (φ k)) b₁ b₂ + ((tr (φ k))⁻¹ • C (φ k)) b₁ b₂
          rw [h1]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, choiPartialTrace,
            Matrix.of_apply, mul_add, Finset.mul_sum]
        · ext j b₁ b₂
          have h2 := congrFun (congrFun (congrFun (hp2 (φ k)) j) b₁) b₂
          change (tr (φ k))⁻¹ * (seq (φ k)).2 j b₁ b₂ =
            choiApply (A j) ((tr (φ k))⁻¹ • G (φ k)) b₁ b₂
          rw [h2]
          simp only [choiApply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_; ring
      obtain ⟨u₀, _, ψ, hψ_mono, hu_lim⟩ := (isCompact_hkmGenSlice allowSlack A).tendsto_subseq hu_mem
      have htr_sub : Filter.Tendsto (fun k => tr (φ (ψ k))) Filter.atTop (nhds 0) :=
        hw0 ▸ htr_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have hseq_sub : Filter.Tendsto (fun k => seq (φ (ψ k))) Filter.atTop (nhds ((0 : ℝ) • u₀)) := by
        have hid : ∀ k, seq (φ (ψ k)) = tr (φ (ψ k)) • u (ψ k) := fun k => by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (htr_φ_pos (ψ k)).ne', one_smul]
        simp_rw [hid]; exact htr_sub.smul hu_lim
      have hw_zero : w = 0 := by
        simpa [zero_smul] using tendsto_nhds_unique
          (hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hseq_sub
      rw [hw_zero]; exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, fun _ => rfl,
        by ext b₁ b₂; simp [choiPartialTrace], by ext j b₁ b₂; simp [choiApply]⟩
  · have hev : ∀ᶠ n in Filter.atTop, tr n ≠ 0 := htr_lim.eventually_ne hw_pos.ne'
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    let u : ℕ → (Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ) := fun k => (tr (N + k))⁻¹ • seq (N + k)
    have htr_N_pos : ∀ k, 0 < tr (N + k) := fun k =>
      lt_of_le_of_ne (htr_nn (N + k)) (Ne.symm (hN (N + k) (Nat.le_add_right _ _)))
    have hu_mem : ∀ k, u k ∈ hkmGenSlice allowSlack A := fun k => by
      refine ⟨(tr (N + k))⁻¹ • G (N + k), (tr (N + k))⁻¹ • C (N + k),
        (hG_psd _).smul (inv_nonneg.mpr (htr_N_pos k).le),
        (hC_psd _).smul (inv_nonneg.mpr (htr_N_pos k).le),
        fun hf => by rw [hS (N + k) hf, smul_zero], ?_, ?_, ?_⟩
      · rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
        exact inv_mul_cancel₀ (htr_N_pos k).ne'
      · ext b₁ b₂
        have h1 := congrFun (congrFun (hp1 (N + k)) b₁) b₂
        change (tr (N + k))⁻¹ * (seq (N + k)).1 b₁ b₂ =
          choiPartialTrace ((tr (N + k))⁻¹ • G (N + k)) b₁ b₂ +
            ((tr (N + k))⁻¹ • C (N + k)) b₁ b₂
        rw [h1]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, choiPartialTrace,
          Matrix.of_apply, mul_add, Finset.mul_sum]
      · ext j b₁ b₂
        have h2 := congrFun (congrFun (congrFun (hp2 (N + k)) j) b₁) b₂
        change (tr (N + k))⁻¹ * (seq (N + k)).2 j b₁ b₂ =
          choiApply (A j) ((tr (N + k))⁻¹ • G (N + k)) b₁ b₂
        rw [h2]
        simp only [choiApply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_; ring
    obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hu_lim⟩ :=
      (isCompact_hkmGenSlice allowSlack A).tendsto_subseq hu_mem
    have htr_sub : Filter.Tendsto (fun k => tr (N + φ k)) Filter.atTop (nhds wTr) :=
      htr_lim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
        |>.congr fun k => add_comm (φ k) N)
    have hseq_sub : Filter.Tendsto (fun k => seq (N + φ k)) Filter.atTop (nhds w) :=
      hlim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
        |>.congr fun k => add_comm (φ k) N)
    have hw_eq : w = wTr • u₀ := by
      refine tendsto_nhds_unique hseq_sub ?_
      have hid : ∀ k, seq (N + φ k) = tr (N + φ k) • u (φ k) := fun k => by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (htr_N_pos (φ k)).ne', one_smul]
      simp_rw [hid]; exact htr_sub.smul hu_lim
    rcases hu₀_mem with ⟨G₀, C₀, hG₀, hC₀, hS₀, _, h1, h2⟩
    refine ⟨wTr • G₀, wTr • C₀, hG₀.smul hw_pos.le, hC₀.smul hw_pos.le,
      fun hf => by rw [hS₀ hf, smul_zero], ?_, ?_⟩
    · ext b₁ b₂
      have hw1 := congrFun (congrFun (congrArg Prod.fst hw_eq) b₁) b₂
      have h1' := congrFun (congrFun h1 b₁) b₂
      change w.1 b₁ b₂ = choiPartialTrace (wTr • G₀) b₁ b₂ + (wTr • C₀) b₁ b₂
      rw [hw1]; change wTr * u₀.1 b₁ b₂ = _; rw [h1']
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, choiPartialTrace,
        Matrix.of_apply, mul_add, Finset.mul_sum]
    · ext j b₁ b₂
      have hw2 := congrFun (congrFun (congrFun (congrArg Prod.snd hw_eq) j) b₁) b₂
      have h2' := congrFun (congrFun (congrFun h2 j) b₁) b₂
      change w.2 j b₁ b₂ = choiApply (A j) (wTr • G₀) b₁ b₂
      rw [hw2]; change wTr * u₀.2 j b₁ b₂ = _; rw [h2']
      simp only [choiApply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_; ring

/-- Unified separation step for both slack HKM '12 (`allowSlack = true`) and exact UCP inclusion
(`allowSlack = false`, `[NeZero m₁]`, bounded `FreeSpectrahedron A 1`). -/
private lemma hkm_cone_separation {m₁ m₂ g : Nat} (allowSlack : Bool)
    {A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ} (hA : IsSymTuple A)
    {B₀ : Matrix (Fin m₂) (Fin m₂) ℝ} (hB₀ : B₀ᵀ = B₀) (hB₀_tr : 0 ≤ B₀.trace)
    {B : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ} (hB : IsSymTuple B)
    (hside : allowSlack = true ∨
      (0 < m₁ ∧ ∃ R_bdd : ℝ, ∀ X ∈ FreeSpectrahedron A 1, ∀ j : Fin g, |X j 0 0| ≤ R_bdd))
    (hnot : ((B₀ : Fin m₂ → Fin m₂ → ℝ), fun j => (B j : Fin m₂ → Fin m₂ → ℝ)) ∉
      hkmGenCone allowSlack A)
    (_hm₂_pos : 0 < m₂) :
    ∃ X ∈ FreeSpectrahedron A m₂, ¬ (evalLinearPencil B₀ B X).PosSemidef := by
  classical
  obtain ⟨f, α, hf_neg, hf_cone⟩ :=
    geometric_hahn_banach_point_closed (convex_hkmGenCone allowSlack A)
      (isClosed_hkmGenCone allowSlack A) hnot
  have hcone_nn : ∀ p ∈ hkmGenCone allowSlack A, 0 ≤ f p := fun p hp => by
    by_contra! hfp
    let t : ℝ := (|α| + 1) / (-f p)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hfp)
    rcases hp with ⟨G, C, hG, hC, hS, hp1, hp2⟩
    have htp : t • p ∈ hkmGenCone allowSlack A := by
      refine ⟨t • G, t • C, hG.smul ht_pos.le, hC.smul ht_pos.le, fun hf => by rw [hS hf, smul_zero],
        ?_, ?_⟩
      · ext b₁ b₂
        have h1 := congrFun (congrFun hp1 b₁) b₂
        change t * p.1 b₁ b₂ = choiPartialTrace (t • G) b₁ b₂ + (t • C) b₁ b₂
        rw [h1]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, choiPartialTrace,
          Matrix.of_apply, mul_add, Finset.mul_sum]
      · ext j b₁ b₂
        have h2 := congrFun (congrFun (congrFun hp2 j) b₁) b₂
        change t * p.2 j b₁ b₂ = choiApply (A j) (t • G) b₁ b₂
        rw [h2]
        simp only [choiApply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hlt := hf_cone _ htp
    rw [map_smul, smul_eq_mul, show t * f p = -(|α| + 1) by dsimp [t]; field_simp [hfp.ne]] at hlt
    linarith [neg_abs_le α]
  let ptB : (Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ) := (B₀, B)
  have hf_B_neg : f ptB < 0 := by
    have h0mem : (0 : (Fin m₂ → Fin m₂ → ℝ) × (Fin g → Fin m₂ → Fin m₂ → ℝ)) ∈
        hkmGenCone allowSlack A :=
      ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, fun _ => rfl,
        by ext b₁ b₂; simp [choiPartialTrace], by ext j b₁ b₂; simp [choiApply]⟩
    have hα : α < 0 := by simpa using hf_cone 0 h0mem
    exact hf_neg.trans hα
  obtain ⟨P, Φ, hP_sym, hΦ_sym, hf_eq⟩ := extract_sym_functional_pairing f
  have hrank1_nn : ∀ (u : Fin m₂ → ℝ) (w : Fin m₁ → ℝ),
      0 ≤ (star u ⬝ᵥ (P *ᵥ u)) * (w ⬝ᵥ w) +
        ∑ j : Fin g, (star u ⬝ᵥ (Φ j *ᵥ u)) * (w ⬝ᵥ (A j *ᵥ w)) := by
    intro u w
    let gvec : Fin m₁ × Fin m₂ → ℝ := fun (a, b) => w a * u b
    let G₀ : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ := Matrix.of fun p₁ p₂ => gvec p₁ * gvec p₂
    have hG₀_psd : G₀.PosSemidef := by
      let R₀ : Matrix (Fin 1) (Fin m₁ × Fin m₂) ℝ := Matrix.of fun _ p => gvec p
      have hR₀ : G₀ = R₀ᵀ * R₀ := by
        ext p₁ p₂; simp [G₀, R₀, Matrix.mul_apply]
      rw [hR₀]; exact Matrix.posSemidef_conjTranspose_mul_self R₀
    have hmem : (((choiPartialTrace G₀ : Matrix (Fin m₂) (Fin m₂) ℝ) : Fin m₂ → Fin m₂ → ℝ),
        fun j => (choiApply (A j) G₀ : Matrix (Fin m₂) (Fin m₂) ℝ)) ∈
        hkmGenCone allowSlack A :=
      ⟨G₀, 0, hG₀_psd, Matrix.PosSemidef.zero, fun _ => rfl, by ext b₁ b₂; simp, rfl⟩
    have hnn := hcone_nn _ hmem
    have hC_sym : (choiPartialTrace G₀)ᵀ = choiPartialTrace G₀ := by
      ext b₁ b₂; simp [choiPartialTrace, G₀, mul_comm]
    have hY_sym : IsSymTuple (fun j => choiApply (A j) G₀) := fun j => by
      ext b₁ b₂; simp only [Matrix.transpose_apply, choiApply, Matrix.of_apply, G₀]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      have hA1 := congrArg (fun M : Matrix (Fin m₁) (Fin m₁) ℝ => M a₂ a₁) (hA j)
      simp only [Matrix.transpose_apply] at hA1; rw [hA1]; ring
    have hnn' : 0 ≤ matPairInner P Φ (choiPartialTrace G₀) (fun j => choiApply (A j) G₀) :=
      (hf_eq _ _ hC_sym hY_sym) ▸ hnn
    have heq_q : matPairInner P Φ (choiPartialTrace G₀) (fun j => choiApply (A j) G₀) =
        (star u ⬝ᵥ (P *ᵥ u)) * (w ⬝ᵥ w) +
          ∑ j : Fin g, (star u ⬝ᵥ (Φ j *ᵥ u)) * (w ⬝ᵥ (A j *ᵥ w)) := by
      simp only [matPairInner, choiPartialTrace, choiApply, G₀, gvec, Matrix.of_apply,
        star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · calc
          ∑ x : Fin m₂, ∑ k : Fin m₂, ∑ i : Fin m₁, P x k * (w i * u x * (w i * u k))
              = ∑ x : Fin m₂, ∑ i : Fin m₁, ∑ k : Fin m₂, P x k * (w i * u x * (w i * u k)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin m₁, ∑ x : Fin m₂, ∑ k : Fin m₂, P x k * (w i * u x * (w i * u k)) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        calc
          ∑ x : Fin m₂, ∑ k : Fin m₂, ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁,
              Φ j x k * (A j a₁ a₂ * (w a₁ * u x * (w a₂ * u k)))
              = ∑ x : Fin m₂, ∑ a₁ : Fin m₁, ∑ k : Fin m₂, ∑ a₂ : Fin m₁,
                  Φ j x k * (A j a₁ a₂ * (w a₁ * u x * (w a₂ * u k))) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁ : Fin m₁, ∑ x : Fin m₂, ∑ k : Fin m₂, ∑ a₂ : Fin m₁,
                  Φ j x k * (A j a₁ a₂ * (w a₁ * u x * (w a₂ * u k))) := Finset.sum_comm
          _ = ∑ a₁ : Fin m₁, ∑ x : Fin m₂, ∑ a₂ : Fin m₁, ∑ k : Fin m₂,
                  Φ j x k * (A j a₁ a₂ * (w a₁ * u x * (w a₂ * u k))) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, ∑ x : Fin m₂, ∑ k : Fin m₂,
                  Φ j x k * (A j a₁ a₂ * (w a₁ * u x * (w a₂ * u k))) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [heq_q] at hnn'; exact hnn'
  have hP_psd : P.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hP_sym, fun u => ?_⟩
    rcases hside with rfl | ⟨hm₁_pos, R_bdd, hR_bdd⟩
    · let C_u : Matrix (Fin m₂) (Fin m₂) ℝ := Matrix.of fun i k => u i * u k
      have hC_psd : C_u.PosSemidef := by
        let R_u : Matrix (Fin 1) (Fin m₂) ℝ := Matrix.of fun _ i => u i
        have hR : C_u = R_uᵀ * R_u := by
          ext i k; simp [C_u, R_u, Matrix.mul_apply]
        rw [hR]; exact Matrix.posSemidef_conjTranspose_mul_self R_u
      have hmem : ((C_u : Fin m₂ → Fin m₂ → ℝ),
          ((0 : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ) : Fin g → Fin m₂ → Fin m₂ → ℝ)) ∈
          hkmGenCone true A :=
        ⟨0, C_u, Matrix.PosSemidef.zero, hC_psd, (fun h => Bool.noConfusion h),
          by ext b₁ b₂; simp [choiPartialTrace], by ext j b₁ b₂; simp [choiApply]⟩
      have hnn := hcone_nn _ hmem
      have hnn' : 0 ≤ matPairInner P Φ C_u 0 :=
        (hf_eq C_u 0 (by ext i k; simp [C_u, mul_comm]) (isSymTuple_zero g m₂)) ▸ hnn
      have hq : star u ⬝ᵥ (P *ᵥ u) = matPairInner P Φ C_u 0 := by
        unfold matPairInner
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          star_trivial, dotProduct, Matrix.mulVec, C_u, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hq]; exact hnn'
    · by_contra! hneg
      let c : ℝ := -(star u ⬝ᵥ (P *ᵥ u))
      have hc_pos : 0 < c := neg_pos.mpr hneg
      let y : Fin g → ℝ := fun j => (star u ⬝ᵥ (Φ j *ᵥ u)) / c
      have hdom : ∀ w : Fin m₁ → ℝ, w ⬝ᵥ w ≤ ∑ j : Fin g, y j * (w ⬝ᵥ (A j *ᵥ w)) := fun w => by
        have hq := hrank1_nn u w
        have hid : (star u ⬝ᵥ (P *ᵥ u)) * (w ⬝ᵥ w) +
            ∑ j : Fin g, (star u ⬝ᵥ (Φ j *ᵥ u)) * (w ⬝ᵥ (A j *ᵥ w)) =
            c * ((∑ j : Fin g, y j * (w ⬝ᵥ (A j *ᵥ w))) - w ⬝ᵥ w) := by
          simp only [c, y, mul_sub, Finset.mul_sum]
          have hsums : ∑ j : Fin g, c * ((star u ⬝ᵥ (Φ j *ᵥ u)) / c * (w ⬝ᵥ (A j *ᵥ w))) =
              ∑ j : Fin g, (star u ⬝ᵥ (Φ j *ᵥ u)) * (w ⬝ᵥ (A j *ᵥ w)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne']
          rw [hsums]; ring
        rw [hid] at hq
        have hsub : 0 ≤ (∑ j : Fin g, y j * (w ⬝ᵥ (A j *ᵥ w))) - w ⬝ᵥ w :=
          nonneg_of_mul_nonneg_right hq hc_pos
        linarith
      let w₀ : Fin m₁ → ℝ := Pi.single ⟨0, hm₁_pos⟩ 1
      have hw0_norm : w₀ ⬝ᵥ w₀ = 1 := by
        simp [w₀, dotProduct, Pi.single_apply]
      have hsum_ge1 := hw0_norm ▸ hdom w₀
      obtain ⟨j₀, _, hj₀_pos⟩ : ∃ j ∈ Finset.univ, 0 < y j * (w₀ ⬝ᵥ (A j *ᵥ w₀)) := by
        by_contra! hle
        have hsum0 := Finset.sum_nonpos (fun j hj => hle j hj)
        linarith
      have hy0_ne : y j₀ ≠ 0 := fun hz => by rw [hz, zero_mul] at hj₀_pos; linarith
      let t : ℝ := (|R_bdd| + 1) / |y j₀|
      have ht_nn : 0 ≤ t := div_nonneg (by positivity) (abs_nonneg _)
      let X_t : Fin g → Matrix (Fin 1) (Fin 1) ℝ := fun j => Matrix.of ![![t * y j]]
      have hX_t_in : X_t ∈ FreeSpectrahedron A 1 := by
        refine ⟨fun j => by ext a b; fin_cases a; fin_cases b; rfl, ?_⟩
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
        · change (evalMonicPencil A X_t)ᴴ = evalMonicPencil A X_t
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          fin_cases b₁; fin_cases b₂
          simp only [evalMonicPencil, Matrix.conjTranspose_apply, Matrix.add_apply,
            Matrix.one_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, star_trivial,
            X_t, Matrix.of_apply, Prod.ext_iff, eq_comm (a := a₂)]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hA1 := congrArg (fun M : Matrix (Fin m₁) (Fin m₁) ℝ => M a₁ a₂) (hA j)
          simp only [Matrix.transpose_apply] at hA1; rw [hA1]
        · let w : Fin m₁ → ℝ := fun a => v (a, 0)
          have hq_eq : star v ⬝ᵥ ((evalMonicPencil A X_t) *ᵥ v) =
              w ⬝ᵥ w + t * ∑ j : Fin g, y j * (w ⬝ᵥ (A j *ᵥ w)) := by
            have h1 : ∀ a₁ a₂ : Fin m₁,
                (evalMonicPencil A X_t) (a₁, 0) (a₂, 0) =
                  (if a₁ = a₂ then (1 : ℝ) else 0) + ∑ j : Fin g, (t * y j) * A j a₁ a₂ :=
              fun a₁ a₂ => by
                simp [evalMonicPencil, Matrix.one_apply, Matrix.sum_apply, X_t, mul_comm]
            calc
              star v ⬝ᵥ ((evalMonicPencil A X_t) *ᵥ v)
                  = ∑ a₁ : Fin m₁, w a₁ * ∑ a₂ : Fin m₁,
                      ((if a₁ = a₂ then (1 : ℝ) else 0) + ∑ j : Fin g, (t * y j) * A j a₁ a₂) *
                        w a₂ := by
                    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
                      Fintype.sum_unique, Fin.default_eq_zero]
                    refine Finset.sum_congr rfl fun a₁ _ => congrArg (w a₁ * ·) ?_
                    exact Finset.sum_congr rfl fun a₂ _ => by rw [h1 a₁ a₂]
              _ = (∑ a₁ : Fin m₁, w a₁ * w a₁) +
                    ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, ∑ j : Fin g,
                      w a₁ * ((t * y j) * A j a₁ a₂) * w a₂ := by
                    simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
                      Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
                      Finset.mem_univ, ↓reduceIte]
                    congr 1
                    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => by ring
              _ = w ⬝ᵥ w + t * ∑ j : Fin g, y j * (w ⬝ᵥ (A j *ᵥ w)) := by
                    congr 1
                    rw [show (∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, ∑ j : Fin g,
                          w a₁ * ((t * y j) * A j a₁ a₂) * w a₂) =
                        ∑ j : Fin g, ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁,
                          w a₁ * ((t * y j) * A j a₁ a₂) * w a₂ by
                      calc
                        ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, ∑ j : Fin g,
                            w a₁ * ((t * y j) * A j a₁ a₂) * w a₂
                            = ∑ a₁ : Fin m₁, ∑ j : Fin g, ∑ a₂ : Fin m₁,
                                w a₁ * ((t * y j) * A j a₁ a₂) * w a₂ :=
                              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                        _ = _ := Finset.sum_comm]
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
          rw [hq_eq]
          have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun a _ => mul_self_nonneg _
          nlinarith [hdom w]
      have hbdd := hR_bdd X_t hX_t_in j₀
      have hval : |X_t j₀ 0 0| = |R_bdd| + 1 := by
        simp only [X_t, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue, abs_mul,
          abs_of_nonneg ht_nn, t]
        exact div_mul_cancel₀ _ (abs_ne_zero.mpr hy0_ne)
      rw [hval] at hbdd
      linarith [le_abs_self R_bdd]
  let ε : ℝ := (-f ptB) / (2 * (B₀.trace + 1))
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hf_B_neg) (by positivity)
  let P_ε : Matrix (Fin m₂) (Fin m₂) ℝ := P + ε • 1
  have hPε_pos : P_ε.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun u hu => ?_⟩
    · change P_εᴴ = P_ε
      ext i k
      have hP1 := congrArg (fun M : Matrix (Fin m₂) (Fin m₂) ℝ => M i k) hP_sym
      simp only [Matrix.transpose_apply] at hP1
      by_cases hik : i = k <;> simp [P_ε, hP1, hik, eq_comm]
    · have h1 := hP_psd.dotProduct_mulVec_nonneg u
      have h2 : 0 < star u ⬝ᵥ ((ε • (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ u) := by
        have heq : star u ⬝ᵥ ((ε • (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ u) =
            ε * ∑ i : Fin m₂, u i * u i := by
          simp only [star_trivial, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq]
        refine mul_pos hε_pos ?_
        by_contra! hle
        have hsum0 := le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
        apply hu; ext i
        exact mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => mul_self_nonneg (u k)) |>.mp hsum0 i (Finset.mem_univ _))
      have hadd : star u ⬝ᵥ (P_ε *ᵥ u) = star u ⬝ᵥ (P *ᵥ u) +
          star u ⬝ᵥ ((ε • (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ u) := by
        simp [P_ε, Matrix.add_mulVec, dotProduct_add]
      linarith
  obtain ⟨R_mat, Rinv, hRRinv, hRinvR, hRtR⟩ := posDef_factor_transpose_mul_self hPε_pos
  let X : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ := fun j => Rinvᵀ * Φ j * Rinv
  have hX_sym : IsSymTuple X := fun j => by
    simp [X, Matrix.transpose_mul, Matrix.transpose_transpose, hΦ_sym j, Matrix.mul_assoc]
  let M_big : Matrix (Fin m₂ × Fin m₁) (Fin m₂ × Fin m₁) ℝ :=
    P_ε ⊗ₖ (1 : Matrix (Fin m₁) (Fin m₁) ℝ) + ∑ j : Fin g, Φ j ⊗ₖ A j
  have hM_big_psd : M_big.PosSemidef := by
    have hsym : M_big.IsHermitian := by
      change M_bigᴴ = M_big
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp only [M_big, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, star_trivial, P_ε, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hP1 := congrArg (fun M : Matrix (Fin m₂) (Fin m₂) ℝ => M b₁ b₂) hP_sym
      simp only [Matrix.transpose_apply] at hP1
      rw [hP1]
      simp only [eq_comm (a := a₂), eq_comm (a := b₂)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hΦ1 := congrArg (fun M : Matrix (Fin m₂) (Fin m₂) ℝ => M b₁ b₂) (hΦ_sym j)
      have hA1 := congrArg (fun M : Matrix (Fin m₁) (Fin m₁) ℝ => M a₁ a₂) (hA j)
      simp only [Matrix.transpose_apply] at hΦ1 hA1; rw [hΦ1, hA1]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v => ?_⟩
    let gvec : Fin m₁ × Fin m₂ → ℝ := fun (a, b) => v (b, a)
    let G₀ : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ := Matrix.of fun p₁ p₂ => gvec p₁ * gvec p₂
    have hG₀_psd : G₀.PosSemidef := by
      let R₀ : Matrix (Fin 1) (Fin m₁ × Fin m₂) ℝ := Matrix.of fun _ p => gvec p
      have hR₀ : G₀ = R₀ᵀ * R₀ := by ext p₁ p₂; simp [G₀, R₀, Matrix.mul_apply]
      rw [hR₀]; exact Matrix.posSemidef_conjTranspose_mul_self R₀
    have hmem : (((choiPartialTrace G₀ : Matrix (Fin m₂) (Fin m₂) ℝ) : Fin m₂ → Fin m₂ → ℝ),
        fun j => (choiApply (A j) G₀ : Matrix (Fin m₂) (Fin m₂) ℝ)) ∈
        hkmGenCone allowSlack A :=
      ⟨G₀, 0, hG₀_psd, Matrix.PosSemidef.zero, fun _ => rfl, by ext b₁ b₂; simp, rfl⟩
    have hnn := hcone_nn _ hmem
    have hC_sym : (choiPartialTrace G₀)ᵀ = choiPartialTrace G₀ := by
      ext b₁ b₂; simp [choiPartialTrace, G₀, mul_comm]
    have hY_sym : IsSymTuple (fun j => choiApply (A j) G₀) := fun j => by
      ext b₁ b₂; simp only [Matrix.transpose_apply, choiApply, Matrix.of_apply, G₀]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      have hA1 := congrArg (fun M : Matrix (Fin m₁) (Fin m₁) ℝ => M a₂ a₁) (hA j)
      simp only [Matrix.transpose_apply] at hA1; rw [hA1]; ring
    have hnn' : 0 ≤ matPairInner P Φ (choiPartialTrace G₀) (fun j => choiApply (A j) G₀) :=
      (hf_eq _ _ hC_sym hY_sym) ▸ hnn
    have hP_part : (∑ b : Fin m₂, ∑ a : Fin m₁, v (b, a) * ∑ b' : Fin m₂, ∑ a' : Fin m₁,
        (P_ε b b' * (if a = a' then (1 : ℝ) else 0)) * v (b', a')) =
        (∑ b : Fin m₂, ∑ b' : Fin m₂, ∑ a : Fin m₁, P b b' * (v (b, a) * v (b', a))) +
          ∑ b : Fin m₂, ∑ a : Fin m₁, ε * (v (b, a) * v (b, a)) := by
      simp only [P_ε, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ => by ring
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_; ring
    have hj_big : ∀ j : Fin g,
        (∑ b : Fin m₂, ∑ a : Fin m₁, ∑ b' : Fin m₂, ∑ a' : Fin m₁,
          v (b, a) * (Φ j b b' * A j a a') * v (b', a')) =
        ∑ b : Fin m₂, ∑ b' : Fin m₂, ∑ a : Fin m₁, ∑ a' : Fin m₁,
          Φ j b b' * (A j a a' * (v (b, a) * v (b', a'))) := fun j => by
      calc
        (∑ b : Fin m₂, ∑ a : Fin m₁, ∑ b' : Fin m₂, ∑ a' : Fin m₁,
            v (b, a) * (Φ j b b' * A j a a') * v (b', a'))
            = ∑ b : Fin m₂, ∑ b' : Fin m₂, ∑ a : Fin m₁, ∑ a' : Fin m₁,
                v (b, a) * (Φ j b b' * A j a a') * v (b', a') :=
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
    have hquad : star v ⬝ᵥ (M_big *ᵥ v) =
        matPairInner P Φ (choiPartialTrace G₀) (fun j => choiApply (A j) G₀) +
          ε * ∑ b : Fin m₂, ∑ a : Fin m₁, gvec (a, b) * gvec (a, b) := by
      have hsplit : star v ⬝ᵥ (M_big *ᵥ v) =
          (∑ b : Fin m₂, ∑ a : Fin m₁, v (b, a) * ∑ b' : Fin m₂, ∑ a' : Fin m₁,
            (P_ε b b' * (if a = a' then (1 : ℝ) else 0)) * v (b', a')) +
          ∑ j : Fin g, ∑ b : Fin m₂, ∑ b' : Fin m₂, ∑ a : Fin m₁, ∑ a' : Fin m₁,
            Φ j b b' * (A j a a' * (v (b, a) * v (b', a'))) := by
        calc
          star v ⬝ᵥ (M_big *ᵥ v)
              = (∑ b : Fin m₂, ∑ a : Fin m₁, v (b, a) * ∑ b' : Fin m₂, ∑ a' : Fin m₁,
                  (P_ε b b' * (if a = a' then (1 : ℝ) else 0)) * v (b', a')) +
                ∑ b : Fin m₂, ∑ a : Fin m₁, ∑ b' : Fin m₂, ∑ a' : Fin m₁, ∑ j : Fin g,
                  v (b, a) * (Φ j b b' * A j a a') * v (b', a') := by
                simp only [M_big, star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply,
                  Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
                  Fintype.sum_prod_type, add_mul, mul_add, Finset.sum_add_distrib]
                congr 1
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
                simp only [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ b : Fin m₂, ∑ a : Fin m₁, v (b, a) * ∑ b' : Fin m₂, ∑ a' : Fin m₁,
                  (P_ε b b' * (if a = a' then (1 : ℝ) else 0)) * v (b', a')) +
                ∑ j : Fin g, ∑ b : Fin m₂, ∑ a : Fin m₁, ∑ b' : Fin m₂, ∑ a' : Fin m₁,
                  v (b, a) * (Φ j b b' * A j a a') * v (b', a') := by
                congr 1
                calc
                  ∑ b : Fin m₂, ∑ a : Fin m₁, ∑ b' : Fin m₂, ∑ a' : Fin m₁, ∑ j : Fin g,
                      v (b, a) * (Φ j b b' * A j a a') * v (b', a')
                      = ∑ b : Fin m₂, ∑ a : Fin m₁, ∑ b' : Fin m₂, ∑ j : Fin g, ∑ a' : Fin m₁,
                          v (b, a) * (Φ j b b' * A j a a') * v (b', a') :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ b : Fin m₂, ∑ a : Fin m₁, ∑ j : Fin g, ∑ b' : Fin m₂, ∑ a' : Fin m₁,
                          v (b, a) * (Φ j b b' * A j a a') * v (b', a') :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_comm
                  _ = ∑ b : Fin m₂, ∑ j : Fin g, ∑ a : Fin m₁, ∑ b' : Fin m₂, ∑ a' : Fin m₁,
                          v (b, a) * (Φ j b b' * A j a a') * v (b', a') :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
          _ = _ := by
                congr 1
                exact Finset.sum_congr rfl fun j _ => hj_big j
      rw [hsplit, hP_part]
      unfold matPairInner
      simp only [choiPartialTrace, choiApply, G₀, gvec, Matrix.of_apply, Finset.mul_sum]
      ring
    rw [hquad]
    exact add_nonneg hnn' (mul_nonneg hε_pos.le (Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun a _ => mul_self_nonneg _))
  have hX_in : X ∈ FreeSpectrahedron A m₂ := by
    refine ⟨hX_sym, ?_⟩
    rw [← posSemidef_reindex_iff (Equiv.prodComm (Fin m₁) (Fin m₂))]
    let W : Matrix (Fin m₂ × Fin m₁) (Fin m₂ × Fin m₁) ℝ :=
      Rinv ⊗ₖ (1 : Matrix (Fin m₁) (Fin m₁) ℝ)
    have hWt : Wᵀ = Rinvᵀ ⊗ₖ (1 : Matrix (Fin m₁) (Fin m₁) ℝ) := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩; simp [W, Matrix.one_apply, eq_comm]
    have hRinP : Rinvᵀ * P_ε * Rinv = 1 := by
      calc
        Rinvᵀ * P_ε * Rinv = Rinvᵀ * (R_matᵀ * R_mat) * Rinv := by rw [hRtR]
        _ = (R_mat * Rinv)ᵀ * (R_mat * Rinv) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hRRinv, Matrix.transpose_one, Matrix.one_mul]
    have hid_X : Matrix.reindex (Equiv.prodComm (Fin m₁) (Fin m₂))
        (Equiv.prodComm (Fin m₁) (Fin m₂)) (evalMonicPencil A X) = Wᵀ * M_big * W := by
      have h1 : Wᵀ * (P_ε ⊗ₖ (1 : Matrix (Fin m₁) (Fin m₁) ℝ)) * W = 1 := by
        rw [hWt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, hRinP, Matrix.one_kronecker_one]
      have h2 : Wᵀ * (∑ j : Fin g, Φ j ⊗ₖ A j) * W = ∑ j : Fin g, X j ⊗ₖ A j := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hWt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one]
      have hre : Matrix.reindex (Equiv.prodComm (Fin m₁) (Fin m₂))
          (Equiv.prodComm (Fin m₁) (Fin m₂)) (evalMonicPencil A X) =
          1 + ∑ j : Fin g, X j ⊗ₖ A j := by
        ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
        simp [evalMonicPencil, Matrix.one_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Prod.ext_iff, and_comm, mul_comm]
      rw [hre, ← h1, ← h2]
      simp only [M_big, Matrix.mul_add, Matrix.add_mul]
    rw [hid_X]
    exact posSemidef_transpose_cong hM_big_psd W
  refine ⟨X, hX_in, fun hL_psd => ?_⟩
  let W' : Matrix (Fin m₂ × Fin m₂) (Fin m₂ × Fin m₂) ℝ :=
    (1 : Matrix (Fin m₂) (Fin m₂) ℝ) ⊗ₖ R_mat
  have hWt' : W'ᵀ = (1 : Matrix (Fin m₂) (Fin m₂) ℝ) ⊗ₖ R_matᵀ := transpose_one_kronecker R_mat
  let M_B : Matrix (Fin m₂ × Fin m₂) (Fin m₂ × Fin m₂) ℝ :=
    B₀ ⊗ₖ P_ε + ∑ j : Fin g, B j ⊗ₖ Φ j
  have hMB_eq : W'ᵀ * evalLinearPencil B₀ B X * W' = M_B := by
    have h1 : W'ᵀ * (B₀ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) * W' = B₀ ⊗ₖ P_ε := by
      rw [hWt', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_one, hRtR]
    have h2 : W'ᵀ * (∑ j : Fin g, B j ⊗ₖ X j) * W' = ∑ j : Fin g, B j ⊗ₖ Φ j := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hWt', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
      congr 1
      calc
        R_matᵀ * X j * R_mat = (Rinv * R_mat)ᵀ * Φ j * (Rinv * R_mat) := by
          simp [X, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Φ j := by rw [hRinvR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [evalLinearPencil, Matrix.mul_add, Matrix.add_mul, h1, h2, M_B]
  have hMB_psd : M_B.PosSemidef := hMB_eq ▸ posSemidef_transpose_cong hL_psd W'
  let v₀ : Fin m₂ × Fin m₂ → ℝ := fun (a, b) => if a = b then 1 else 0
  have hv₀_nn := hMB_psd.dotProduct_mulVec_nonneg v₀
  have hv₀_val : star v₀ ⬝ᵥ (M_B *ᵥ v₀) = f ptB + ε * B₀.trace := by
    have hfb : f ptB = matPairInner P Φ B₀ B := hf_eq B₀ B hB₀ hB
    rw [hfb]
    have hdiag_P : (∑ p : Fin m₂ × Fin m₂, v₀ p * ∑ p' : Fin m₂ × Fin m₂,
          (B₀ p.1 p'.1 * P_ε p.2 p'.2) * v₀ p') =
        (∑ i : Fin m₂, ∑ k : Fin m₂, P i k * B₀ i k) + ε * B₀.trace := by
      simp only [Fintype.sum_prod_type, v₀, P_ε, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
      have h1 : ∀ a b : Fin m₂, ((if a = b then (1 : ℝ) else 0) *
          ∑ a' : Fin m₂, ∑ b' : Fin m₂,
            (B₀ a a' * (P b b' + ε * if b = b' then 1 else 0)) *
              (if a' = b' then (1 : ℝ) else 0)) =
          if a = b then ∑ a' : Fin m₂, B₀ a a' * (P a a' + if a = a' then ε else 0) else 0 :=
        fun a b => by
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
      simp only [h1]
      have h2 : ∑ a : Fin m₂, ∑ b : Fin m₂,
          (if a = b then ∑ a' : Fin m₂, B₀ a a' * (P a a' + if a = a' then ε else 0) else 0) =
          ∑ a : Fin m₂, ∑ a' : Fin m₂, B₀ a a' * (P a a' + if a = a' then ε else 0) :=
        Finset.sum_congr rfl fun a _ => by simp
      rw [h2]
      simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    have hB_sum : (∑ p : Fin m₂ × Fin m₂, v₀ p * ∑ p' : Fin m₂ × Fin m₂,
          (∑ j : Fin g, B j p.1 p'.1 * Φ j p.2 p'.2) * v₀ p') =
        ∑ j : Fin g, ∑ i : Fin m₂, ∑ k : Fin m₂, Φ j i k * B j i k := by
      simp only [Fintype.sum_prod_type, v₀]
      have h1 : ∀ a b : Fin m₂, ((if a = b then (1 : ℝ) else 0) *
          ∑ a' : Fin m₂, ∑ b' : Fin m₂,
            (∑ j : Fin g, B j a a' * Φ j b b') * (if a' = b' then (1 : ℝ) else 0)) =
          if a = b then ∑ a' : Fin m₂, ∑ j : Fin g, B j a a' * Φ j a a' else 0 := fun a b => by
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      simp only [h1]
      have h2 : ∑ a : Fin m₂, ∑ b : Fin m₂,
          (if a = b then ∑ a' : Fin m₂, ∑ j : Fin g, B j a a' * Φ j a a' else 0) =
          ∑ a : Fin m₂, ∑ a' : Fin m₂, ∑ j : Fin g, B j a a' * Φ j a a' :=
        Finset.sum_congr rfl fun a _ => by simp
      rw [h2]
      calc
        ∑ a : Fin m₂, ∑ a' : Fin m₂, ∑ j : Fin g, B j a a' * Φ j a a'
            = ∑ a : Fin m₂, ∑ j : Fin g, ∑ a' : Fin m₂, Φ j a a' * B j a a' :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a' _ => mul_comm _ _
        _ = ∑ j : Fin g, ∑ a : Fin m₂, ∑ a' : Fin m₂, Φ j a a' * B j a a' := Finset.sum_comm
    have hsplit : star v₀ ⬝ᵥ (M_B *ᵥ v₀) =
        (∑ p : Fin m₂ × Fin m₂, v₀ p * ∑ p' : Fin m₂ × Fin m₂,
          (B₀ p.1 p'.1 * P_ε p.2 p'.2) * v₀ p') +
        (∑ p : Fin m₂ × Fin m₂, v₀ p * ∑ p' : Fin m₂ × Fin m₂,
          (∑ j : Fin g, B j p.1 p'.1 * Φ j p.2 p'.2) * v₀ p') := by
      simp only [M_B, star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply,
        Matrix.sum_apply, Matrix.kroneckerMap_apply, add_mul, mul_add, Finset.mul_sum,
        Finset.sum_add_distrib]
    rw [hsplit, hdiag_P, hB_sum]; unfold matPairInner; ring
  have hlt : f ptB + ε * B₀.trace < 0 := by
    have hle : ε * B₀.trace ≤ (-f ptB) / 2 := by
      dsimp [ε]
      have hd_pos : 0 < B₀.trace + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [neg_pos.mpr hf_B_neg]
    linarith
  linarith

/-- **Helton–Klep–McCullough ('12, *Adv. Math. '12*) Convex Positivstellensatz
(`hkm12_convex_positivstellensatz`):**
for ANY monic symmetric pencil `A` and ANY symmetric linear pencil `L_B(X) = B₀ ⊗ 1 + ∑ B_j ⊗ X_j`,
global nonnegativity on `FreeSpectrahedron A` across all matrix dimensions, level-`m₂`
nonnegativity, and existence of a finite Choi–Kraus / linear Putinar certificate
`B₀ = Sᵀ * S + ∑ V_tᵀ * V_t`, `B_j = ∑ V_tᵀ * A_j * V_t` are mutually equivalent. -/
theorem hkm12_convex_positivstellensatz {m₁ m₂ g : Nat}
    {A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ} (hA : IsSymTuple A)
    {B₀ : Matrix (Fin m₂) (Fin m₂) ℝ} (hB₀ : B₀ᵀ = B₀)
    {B : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ} (hB : IsSymTuple B) :
    ((∀ (d : Nat) (X : Fin g → Matrix (Fin d) (Fin d) ℝ),
        X ∈ FreeSpectrahedron A d → (evalLinearPencil B₀ B X).PosSemidef) ↔
      (∀ X ∈ FreeSpectrahedron A m₂, (evalLinearPencil B₀ B X).PosSemidef)) ∧
    ((∀ X ∈ FreeSpectrahedron A m₂, (evalLinearPencil B₀ B X).PosSemidef) ↔
      ∃ (r : Nat) (S : Matrix (Fin m₂) (Fin m₂) ℝ) (V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ),
        B₀ = Sᵀ * S + ∑ t : Fin r, (V t)ᵀ * V t ∧
        ∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t) := by
  classical
  have hrep_to_all : ∀ {r : Nat} {S : Matrix (Fin m₂) (Fin m₂) ℝ}
      {V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ},
      B₀ = Sᵀ * S + ∑ t : Fin r, (V t)ᵀ * V t →
      (∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t) →
      ∀ (d : Nat) (X : Fin g → Matrix (Fin d) (Fin d) ℝ),
        X ∈ FreeSpectrahedron A d → (evalLinearPencil B₀ B X).PosSemidef := by
    intro r S V hB0_eq hB_eq d X hX
    have hid : evalLinearPencil B₀ B X =
        (S ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * (S ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ∑ t : Fin r, ((V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *
            evalMonicPencil A X * ((V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have hS_t : (S ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ =
          Sᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.one_apply, eq_comm]
      have hV_t : ∀ t : Fin r, ((V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ =
          (V t)ᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := fun t => by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.one_apply, eq_comm]
      have hterm1 : (S ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *
          (S ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
          (Sᵀ * S) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [hS_t, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hterm2 : ∀ t : Fin r,
          ((V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * evalMonicPencil A X *
            ((V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
          ((V t)ᵀ * V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) +
            ∑ j : Fin g, ((V t)ᵀ * A j * V t) ⊗ₖ X j := fun t => by
        simp only [evalMonicPencil, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
        rw [Matrix.mul_one, hV_t t, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hterm1, Finset.sum_congr rfl fun t _ => hterm2 t, Finset.sum_add_distrib]
      have hsum1 : (∑ t : Fin r, ((V t)ᵀ * V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
          (∑ t : Fin r, (V t)ᵀ * V t) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]
      have hsum2 : (∑ t : Fin r, ∑ j : Fin g, ((V t)ᵀ * A j * V t) ⊗ₖ X j) =
          ∑ j : Fin g, (∑ t : Fin r, (V t)ᵀ * A j * V t) ⊗ₖ X j := by
        rw [Finset.sum_comm]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]
      rw [hsum1, hsum2, evalLinearPencil, hB0_eq, Matrix.add_kronecker, add_assoc]
      congr 2; exact Finset.sum_congr rfl fun j _ => by rw [hB_eq j]
    rw [hid]
    refine (Matrix.posSemidef_conjTranspose_mul_self _).add ?_
    exact posSemidef_finset_sum _ _ fun t _ => posSemidef_transpose_cong hX.2 _
  have hm2_to_rep : (∀ X ∈ FreeSpectrahedron A m₂, (evalLinearPencil B₀ B X).PosSemidef) →
      ∃ (r : Nat) (S : Matrix (Fin m₂) (Fin m₂) ℝ) (V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ),
        B₀ = Sᵀ * S + ∑ t : Fin r, (V t)ᵀ * V t ∧
        ∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t := by
    intro hpos
    by_cases hm₂_zero : m₂ = 0
    · subst hm₂_zero
      exact ⟨0, 0, Fin.elim0, by ext i; exact Fin.elim0 i, fun j => by ext i; exact Fin.elim0 i⟩
    have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero hm₂_zero
    have hB0_tr : 0 ≤ B₀.trace := by
      have h0_psd := hpos 0 (zero_mem_freeSpectrahedron A)
      have h0_eq : evalLinearPencil B₀ B (0 : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ) =
          B₀ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [evalLinearPencil]
      rw [h0_eq] at h0_psd
      refine Finset.sum_nonneg fun i _ => ?_
      have hq := h0_psd.dotProduct_mulVec_nonneg (Pi.single (i, (⟨0, hm₂_pos⟩ : Fin m₂)) (1 : ℝ))
      have hq_val : star (Pi.single (i, (⟨0, hm₂_pos⟩ : Fin m₂)) (1 : ℝ)) ⬝ᵥ
          ((B₀ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ
            Pi.single (i, (⟨0, hm₂_pos⟩ : Fin m₂)) (1 : ℝ)) = B₀ i i := by
        rw [star_trivial, dotProduct, Finset.sum_eq_single (i, (⟨0, hm₂_pos⟩ : Fin m₂))]
        · rw [Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct,
            Finset.sum_eq_single (i, (⟨0, hm₂_pos⟩ : Fin m₂))]
          · simp [Matrix.kroneckerMap_apply]
          · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rwa [hq_val] at hq
    by_cases hin : ((B₀ : Fin m₂ → Fin m₂ → ℝ), fun j => (B j : Fin m₂ → Fin m₂ → ℝ)) ∈
        hkmGenCone true A
    · obtain ⟨G, C, hG, hC, _, h1, h2⟩ := hin
      obtain ⟨R_G, hRG⟩ := posSemidef_eq_transpose_mul_self hG
      obtain ⟨S, hS⟩ := posSemidef_eq_transpose_mul_self hC
      let e := Fintype.equivFin (Fin m₁ × Fin m₂)
      let V : Fin (Fintype.card (Fin m₁ × Fin m₂)) → Matrix (Fin m₁) (Fin m₂) ℝ :=
        fun t => Matrix.of fun a b => R_G (e.symm t) (a, b)
      refine ⟨Fintype.card (Fin m₁ × Fin m₂), S, V, ?_, ?_⟩
      · ext b₁ b₂
        have hb := congrArg (fun M : Matrix (Fin m₂) (Fin m₂) ℝ => M b₁ b₂) h1
        simp only [Matrix.add_apply, choiPartialTrace, Matrix.of_apply, Matrix.sum_apply,
          Matrix.mul_apply, Matrix.transpose_apply, hRG, hS] at hb ⊢
        rw [hb, add_comm]
        congr 1
        rw [Finset.sum_comm]
        rw [← Fintype.sum_equiv e.symm
          (fun t => ∑ a : Fin m₁, R_G (e.symm t) (a, b₁) * R_G (e.symm t) (a, b₂))
          _ (fun _ => rfl)]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by simp [V]
      · intro j; ext b₁ b₂
        have hb := congrFun (congrFun (congrFun h2 j) b₁) b₂
        simp only [choiApply, Matrix.of_apply, hRG, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.sum_apply] at hb ⊢
        rw [hb]
        have hstep : ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁,
              A j a₁ a₂ * ∑ t, R_G t (a₁, b₁) * R_G t (a₂, b₂) =
            ∑ t : Fin m₁ × Fin m₂, ∑ a₂ : Fin m₁,
              (∑ a₁ : Fin m₁, R_G t (a₁, b₁) * A j a₁ a₂) * R_G t (a₂, b₂) := by
          calc
            ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, A j a₁ a₂ * ∑ t, R_G t (a₁, b₁) * R_G t (a₂, b₂)
                = ∑ a₁ : Fin m₁, ∑ t : Fin m₁ × Fin m₂, ∑ a₂ : Fin m₁,
                    R_G t (a₁, b₁) * A j a₁ a₂ * R_G t (a₂, b₂) := by
                  refine Finset.sum_congr rfl fun a₁ _ => ?_
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a₂ _ => by ring
            _ = ∑ t : Fin m₁ × Fin m₂, ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁,
                  R_G t (a₁, b₁) * A j a₁ a₂ * R_G t (a₂, b₂) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun t _ => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
        rw [hstep, ← Fintype.sum_equiv e.symm
          (fun t => ∑ a₂ : Fin m₁, (∑ a₁ : Fin m₁, R_G (e.symm t) (a₁, b₁) * A j a₁ a₂) *
            R_G (e.symm t) (a₂, b₂))
          _ (fun _ => rfl)]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a₂ _ =>
          congrArg (· * _) (Finset.sum_congr rfl fun a₁ _ => by simp [V])
    · obtain ⟨X, hX, hX_fail⟩ :=
        hkm_cone_separation true hA hB₀ hB0_tr hB (Or.inl rfl) hin hm₂_pos
      exact False.elim (hX_fail (hpos X hX))
  exact ⟨⟨fun hall X hX => hall m₂ X hX, fun hm2 =>
      let ⟨r, S, V, h0, h1⟩ := hm2_to_rep hm2; hrep_to_all h0 h1⟩,
    ⟨hm2_to_rep, fun ⟨r, S, V, h0, h1⟩ => hrep_to_all h0 h1 m₂⟩⟩

/-- **Helton–Klep–McCullough ('12, *Adv. Math. '12*) Monic UCP Spectrahedral Inclusion
(`hkm12_monic_ucp_inclusion`):**
when `0 < m₁` and `FreeSpectrahedron A 1` is bounded, two monic free spectrahedra satisfy
`∀ d, FreeSpectrahedron A d ⊆ FreeSpectrahedron B d` iff `FreeSpectrahedron A m₂ ⊆ FreeSpectrahedron B m₂`
iff there exist exact UCP Kraus matrices `V_t : Matrix (Fin m₁) (Fin m₂) ℝ` with
`∑ V_tᵀ * V_t = 1` and `B_j = ∑ V_tᵀ * A_j * V_t`. -/
theorem hkm12_monic_ucp_inclusion {m₁ m₂ g : Nat} (hm₁_pos : 0 < m₁)
    {A : Fin g → Matrix (Fin m₁) (Fin m₁) ℝ} (hA : IsSymTuple A)
    {R_bdd : ℝ} (hA_bdd : ∀ X ∈ FreeSpectrahedron A 1, ∀ j : Fin g, |X j 0 0| ≤ R_bdd)
    {B : Fin g → Matrix (Fin m₂) (Fin m₂) ℝ} (hB : IsSymTuple B) :
    ((∀ d : Nat, FreeSpectrahedron A d ⊆ FreeSpectrahedron B d) ↔
      FreeSpectrahedron A m₂ ⊆ FreeSpectrahedron B m₂) ∧
    (FreeSpectrahedron A m₂ ⊆ FreeSpectrahedron B m₂ ↔
      ∃ (r : Nat) (V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ),
        (∑ t : Fin r, (V t)ᵀ * V t = 1) ∧
        ∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t) := by
  classical
  have heval_eq : ∀ {d : Nat} (X : Fin g → Matrix (Fin d) (Fin d) ℝ),
      evalMonicPencil B X = evalLinearPencil (1 : Matrix (Fin m₂) (Fin m₂) ℝ) B X := by
    intro d X; simp [evalMonicPencil, evalLinearPencil]
  have hrep_to_all : ∀ {r : Nat} {V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ},
      (∑ t : Fin r, (V t)ᵀ * V t = 1) → (∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t) →
      ∀ d : Nat, FreeSpectrahedron A d ⊆ FreeSpectrahedron B d := by
    intro r V hV1 hVB d X hX
    refine ⟨hX.1, ?_⟩
    rw [heval_eq]
    exact ((hkm12_convex_positivstellensatz hA Matrix.transpose_one hB).1.mpr
      ((hkm12_convex_positivstellensatz hA Matrix.transpose_one hB).2.mpr
        ⟨r, 0, V, by simp [hV1], hVB⟩)) d X hX
  have hm2_to_rep : FreeSpectrahedron A m₂ ⊆ FreeSpectrahedron B m₂ →
      ∃ (r : Nat) (V : Fin r → Matrix (Fin m₁) (Fin m₂) ℝ),
        (∑ t : Fin r, (V t)ᵀ * V t = 1) ∧
        ∀ j : Fin g, B j = ∑ t : Fin r, (V t)ᵀ * A j * V t := by
    intro hsub
    by_cases hm₂_zero : m₂ = 0
    · subst hm₂_zero
      exact ⟨0, Fin.elim0, by ext i; exact Fin.elim0 i, fun j => by ext i; exact Fin.elim0 i⟩
    have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero hm₂_zero
    by_cases hin : (((1 : Matrix (Fin m₂) (Fin m₂) ℝ) : Fin m₂ → Fin m₂ → ℝ),
        fun j => (B j : Fin m₂ → Fin m₂ → ℝ)) ∈ hkmGenCone false A
    · obtain ⟨G, C, hG, _, hC0, h1, h2⟩ := hin
      have hC_eq : C = 0 := hC0 rfl
      subst hC_eq
      obtain ⟨R_G, hRG⟩ := posSemidef_eq_transpose_mul_self hG
      let e := Fintype.equivFin (Fin m₁ × Fin m₂)
      let V : Fin (Fintype.card (Fin m₁ × Fin m₂)) → Matrix (Fin m₁) (Fin m₂) ℝ :=
        fun t => Matrix.of fun a b => R_G (e.symm t) (a, b)
      refine ⟨Fintype.card (Fin m₁ × Fin m₂), V, ?_, ?_⟩
      · ext b₁ b₂
        have hb := congrArg (fun M : Matrix (Fin m₂) (Fin m₂) ℝ => M b₁ b₂) h1
        simp only [add_zero, choiPartialTrace, Matrix.of_apply, Matrix.sum_apply,
          Matrix.mul_apply, Matrix.transpose_apply, hRG] at hb ⊢
        rw [hb, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Fintype.sum_equiv e.symm
          (fun t => V t a b₁ * V t a b₂)
          (fun j => R_G j (a, b₁) * R_G j (a, b₂))
          (fun t => by simp [V])
      · intro j; ext b₁ b₂
        have hb := congrFun (congrFun (congrFun h2 j) b₁) b₂
        simp only [choiApply, Matrix.of_apply, hRG, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.sum_apply] at hb ⊢
        rw [hb]
        have hstep : ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁,
              A j a₁ a₂ * ∑ t, R_G t (a₁, b₁) * R_G t (a₂, b₂) =
            ∑ t : Fin m₁ × Fin m₂, ∑ a₂ : Fin m₁,
              (∑ a₁ : Fin m₁, R_G t (a₁, b₁) * A j a₁ a₂) * R_G t (a₂, b₂) := by
          calc
            ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁, A j a₁ a₂ * ∑ t, R_G t (a₁, b₁) * R_G t (a₂, b₂)
                = ∑ a₁ : Fin m₁, ∑ t : Fin m₁ × Fin m₂, ∑ a₂ : Fin m₁,
                    R_G t (a₁, b₁) * A j a₁ a₂ * R_G t (a₂, b₂) := by
                  refine Finset.sum_congr rfl fun a₁ _ => ?_
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a₂ _ => by ring
            _ = ∑ t : Fin m₁ × Fin m₂, ∑ a₁ : Fin m₁, ∑ a₂ : Fin m₁,
                  R_G t (a₁, b₁) * A j a₁ a₂ * R_G t (a₂, b₂) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun t _ => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
        rw [hstep, ← Fintype.sum_equiv e.symm
          (fun t => ∑ a₂ : Fin m₁, (∑ a₁ : Fin m₁, R_G (e.symm t) (a₁, b₁) * A j a₁ a₂) *
            R_G (e.symm t) (a₂, b₂))
          _ (fun _ => rfl)]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a₂ _ =>
          congrArg (· * _) (Finset.sum_congr rfl fun a₁ _ => by simp [V])
    · obtain ⟨X, hX, hX_fail⟩ := hkm_cone_separation false hA Matrix.transpose_one
        (by rw [Matrix.trace_one]; positivity) hB (Or.inr ⟨hm₁_pos, R_bdd, hA_bdd⟩) hin hm₂_pos
      exact False.elim (hX_fail (by rw [← heval_eq]; exact (hsub hX).2))
  exact ⟨⟨fun hall => hall m₂, fun hm2 =>
      let ⟨r, V, h1, h2⟩ := hm2_to_rep hm2; hrep_to_all h1 h2⟩,
    ⟨hm2_to_rep, fun ⟨r, V, h1, h2⟩ => (hrep_to_all h1 h2) m₂⟩⟩

end HeltonKlepMcCullough2012

/-! ## Section 4: Commutative Helton–Vinnikov TV-Screen Rigidity Contrast -/

section HeltonVinnikovRigidity

/-- The convex planar TV screen polynomial `1 - x⁴ - y⁴`. -/
noncomputable def tvScreenPoly : MvPolynomial (Fin 2) ℝ :=
  1 - MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4

/-- Non-commutative symmetric polynomial lift `1 - X₀⁴ - X₁⁴`. -/
noncomputable def tvScreenNCPoly : SymNCPoly ℝ 2 :=
  freeC 1 - freeX 0 ^ 4 - freeX 1 ^ 4

/-- Helper: any symmetric `2 × 2` real matrix with nonnegative diagonal and `0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2`
is positive semidefinite. -/
private lemma posSemidef_fin2_of_det {M : Matrix (Fin 2) (Fin 2) ℝ} (hM_sym : Mᵀ = M)
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hdet : M 0 1 ^ 2 ≤ M 0 0 * M 1 1) :
    M.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by change Mᴴ = M; ext i j
        have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N i j) hM_sym
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h,
    fun x => ?_⟩
  have h10 : M 1 0 = M 0 1 := by simpa using congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 0 1) hM_sym
  have hexp : star x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]; ring
  rw [hexp]
  rcases eq_or_lt_of_le h00 with h0 | h0_pos
  · have h01 : M 0 1 = 0 := by nlinarith
    rw [← h0, h01]; nlinarith [sq_nonneg (x 1)]
  · have hid : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
    have hnonneg : 0 ≤ M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
      rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hnonneg h0_pos

/-- Evaluation formula `evalMat (fun j => if j = 0 then X else Y) tvScreenNCPoly = 1 - X^4 - Y^4`. -/
private lemma evalMat_tvScreenNCPoly {d : Nat} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    evalMat (fun j : Fin 2 => if j = 0 then X else Y) tvScreenNCPoly = 1 - X ^ 4 - Y ^ 4 := by
  simp [tvScreenNCPoly, evalMat, map_sub, map_pow, evalAlg_freeC, evalAlg_freeX]

/-- **Explicit `2 × 2` Non-Matrix-Convexity Witness (`tvScreen_not_matrixConvex_2x2`):**
the free domain `{ (X, Y) | I - X⁴ - Y⁴ ≽ 0 }` fails even level-2 convexity: explicit rational
`2 × 2` symmetric matrices `(X₁, Y₁)` and `(X₂, Y₂)` satisfy `I - X_i⁴ - Y_i⁴ ≽ 0`, yet their
midpoint `(Xm, Ym)` has `[1, 1]ᵀ (I - Xm⁴ - Ym⁴) [1, 1] = -98958025 / 2123366400 < 0`. -/
theorem tvScreen_not_matrixConvex_2x2 :
    ∃ (X₁ Y₁ X₂ Y₂ : Matrix (Fin 2) (Fin 2) ℝ),
      (fun j : Fin 2 => if j = 0 then X₁ else Y₁) ∈ FreeSemialgDomain [tvScreenNCPoly] 2 ∧
      (fun j : Fin 2 => if j = 0 then X₂ else Y₂) ∈ FreeSemialgDomain [tvScreenNCPoly] 2 ∧
      ((1 / 2 : ℝ) • (fun j : Fin 2 => if j = 0 then X₁ else Y₁) +
        (1 / 2 : ℝ) • (fun j : Fin 2 => if j = 0 then X₂ else Y₂)) ∉
          FreeSemialgDomain [tvScreenNCPoly] 2 := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := !![47 / 48, -1 / 48; -1 / 48, 25 / 48]
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-25 / 48, -1 / 48; -1 / 48, -47 / 48]
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := !![19 / 24, 1 / 3; 1 / 3, -7 / 24]
  let Y₂ : Matrix (Fin 2) (Fin 2) ℝ := !![11 / 48, -19 / 48; -19 / 48, -3 / 4]
  refine ⟨X₁, Y₁, X₂, Y₂, ?_, ?_, ?_⟩
  · refine ⟨fun j => by fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [X₁, Y₁],
      fun q hq => ?_⟩
    rw [List.mem_singleton.mp hq, evalMat_tvScreenNCPoly]
    exact posSemidef_fin2_of_det
      (by ext a b; fin_cases a <;> fin_cases b <;> norm_num [X₁, Y₁, pow_succ, Matrix.mul_apply])
      (by norm_num [X₁, Y₁, pow_succ, Matrix.mul_apply])
      (by norm_num [X₁, Y₁, pow_succ, Matrix.mul_apply])
      (by norm_num [X₁, Y₁, pow_succ, Matrix.mul_apply])
  · refine ⟨fun j => by fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [X₂, Y₂],
      fun q hq => ?_⟩
    rw [List.mem_singleton.mp hq, evalMat_tvScreenNCPoly]
    exact posSemidef_fin2_of_det
      (by ext a b; fin_cases a <;> fin_cases b <;> norm_num [X₂, Y₂, pow_succ, Matrix.mul_apply])
      (by norm_num [X₂, Y₂, pow_succ, Matrix.mul_apply])
      (by norm_num [X₂, Y₂, pow_succ, Matrix.mul_apply])
      (by norm_num [X₂, Y₂, pow_succ, Matrix.mul_apply])
  · intro hmem
    have hm := hmem.2 tvScreenNCPoly (List.mem_singleton.mpr rfl)
    have heq : ((1 / 2 : ℝ) • (fun j : Fin 2 => if j = 0 then X₁ else Y₁) +
          (1 / 2 : ℝ) • (fun j : Fin 2 => if j = 0 then X₂ else Y₂)) =
        fun j : Fin 2 => if j = 0 then (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂ else
          (1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂ := by
      ext j a b; fin_cases j <;> simp
    rw [heq, evalMat_tvScreenNCPoly] at hm
    have hneg := hm.dotProduct_mulVec_nonneg ![1, 1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, pow_succ,
      Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, X₁, Y₁, X₂, Y₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
    norm_num at hneg

/-- **Helton–Vinnikov Rigidity Contrast (`tvScreen_no_comm_lmi_rep`):**
NO finite-size monic symmetric LMI `1 + x A₁ + y A₂ ≽ 0` can represent the convex planar
TV screen `{(x, y) : ℝ × ℝ | 0 ≤ 1 - x⁴ - y⁴}`. -/
theorem tvScreen_no_comm_lmi_rep :
    ∀ (m : Nat) (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ), A₁ᵀ = A₁ → A₂ᵀ = A₂ →
      { p : ℝ × ℝ | (1 + p.1 • A₁ + p.2 • A₂).PosSemidef } ≠
        { p : ℝ × ℝ | 0 ≤ 1 - p.1 ^ 4 - p.2 ^ 4 } := by
  intro m A₁ A₂ hA₁ hA₂ heq
  have hmem_iff : ∀ x y : ℝ, (1 + x • A₁ + y • A₂).PosSemidef ↔ 0 ≤ 1 - x ^ 4 - y ^ 4 :=
    fun x y => Set.ext_iff.mp heq (x, y)
  by_cases hm0 : m = 0
  · subst hm0
    have h11 : ((1 : Matrix (Fin 0) (Fin 0) ℝ) + (1 : ℝ) • A₁ + (1 : ℝ) • A₂).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by ext i; exact Fin.elim0 i, fun v => by simp [dotProduct]⟩
    have := (hmem_iff 1 1).mp h11
    norm_num at this
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let B : Matrix (Fin m) (Fin m) ℝ := 1 + A₁
  have hB_sym : Bᵀ = B := by simp [B, hA₁]
  have hB_psd : B.PosSemidef := by
    have h := (hmem_iff 1 0).mpr (by norm_num)
    simpa [B] using h
  let U : Matrix (Fin m) (Fin m) ℝ := hB_psd.isHermitian.eigenvectorUnitary
  let ev : Fin m → ℝ := hB_psd.isHermitian.eigenvalues
  have hU_tU : Uᵀ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hB_psd.isHermitian.eigenvectorUnitary.prop
  have hB_spec : U * Matrix.diagonal ev * Uᵀ = B := by
    have hspec := hB_psd.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hstarU : (star hB_psd.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = Uᵀ := rfl
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ ev) : Matrix (Fin m) (Fin m) ℝ) =
        Matrix.diagonal ev := by ext i j; simp [Matrix.diagonal]
    rw [hstarU, hdiag] at hspec
    exact hspec.symm
  have hdiag_v : ∀ v : Fin m → ℝ, Matrix.diagonal ev *ᵥ v = fun i => ev i * v i := fun v => by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  have hev_nn : ∀ i : Fin m, 0 ≤ ev i := fun i => by
    have hq := hB_psd.dotProduct_mulVec_nonneg (U.col i)
    have hval : star (U.col i) ⬝ᵥ (B *ᵥ U.col i) = ev i := by
      have hU_col : Uᵀ *ᵥ U.col i = Pi.single i 1 := by
        ext j; have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hU_tU
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply,
          Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
      rw [← hB_spec, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_col,
        hdiag_v, dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_col, dotProduct_comm,
        dotProduct_single, mul_one, Pi.single_eq_same, mul_one]
    rwa [hval] at hq
  have hB_quad : ∀ z : Fin m → ℝ, z ⬝ᵥ (B *ᵥ z) = ∑ i : Fin m, ev i * ((Uᵀ *ᵥ z) i) ^ 2 := by
    intro z
    rw [← hB_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hdiag_v]
    simp only [dotProduct, sq]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hB_mulVec_zero_iff : ∀ z : Fin m → ℝ, B *ᵥ z = 0 ↔ ∀ i : Fin m, ev i * (Uᵀ *ᵥ z) i = 0 := by
    intro z
    rw [← hB_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    constructor
    · intro hz i
      have h1 := congrArg (fun v => (Uᵀ *ᵥ v) i) hz
      rw [Matrix.mulVec_mulVec, hU_tU, Matrix.one_mulVec, Matrix.mulVec_zero, hdiag_v] at h1
      simpa using h1
    · intro hall
      have hdiag0 : Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ z) = 0 := by
        rw [hdiag_v]; ext i; exact hall i
      rw [hdiag0, Matrix.mulVec_zero]
  by_cases hpos_all : ∀ i : Fin m, 0 < ev i
  · let c_min : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ ev
    have hc_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun i _ => hpos_all i
    let δ : ℝ := min (c_min / 2) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
    have hpsd_δ : (1 + (1 + δ) • A₁ + (0 : ℝ) • A₂).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z => ?_⟩
      · change (1 + (1 + δ) • A₁ + (0 : ℝ) • A₂)ᴴ = _
        ext i j
        have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hA₁
        simp only [Matrix.transpose_apply] at h1
        simp [Matrix.one_apply, h1, eq_comm]
      · have hA1_eq : A₁ = B - 1 := by simp [B]
        have hz_eq : star z ⬝ᵥ ((1 + (1 + δ) • A₁ + (0 : ℝ) • A₂) *ᵥ z) =
            (1 + δ) * (z ⬝ᵥ (B *ᵥ z)) - δ * (z ⬝ᵥ z) := by
          simp only [star_trivial, zero_smul, add_zero, hA1_eq, smul_sub, Matrix.add_mulVec,
            Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
          ring
        have hzz : z ⬝ᵥ z = ∑ i : Fin m, ((Uᵀ *ᵥ z) i) ^ 2 := by
          calc
            z ⬝ᵥ z = z ⬝ᵥ ((U * Uᵀ) *ᵥ z) := by
              have hUUt : U * Uᵀ = 1 :=
                (Matrix.mem_unitaryGroup_iff).mp hB_psd.isHermitian.eigenvectorUnitary.prop
              rw [hUUt, Matrix.one_mulVec]
            _ = (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) := by
              rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = _ := by simp [dotProduct, sq]
        rw [hz_eq, hB_quad, hzz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun i _ => ?_
        have hci : c_min ≤ ev i := Finset.inf'_le ev (Finset.mem_univ i)
        have hδ_le : δ ≤ c_min / 2 := min_le_left _ _
        have hcoeff : 0 ≤ (1 + δ) * ev i - δ := by nlinarith
        nlinarith [sq_nonneg ((Uᵀ *ᵥ z) i)]
    have := (hmem_iff (1 + δ) 0).mp hpsd_δ
    nlinarith [sq_nonneg δ]
  · -- `∃ i₀, ev i₀ = 0`
    by_cases hcase1 : ∃ v : Fin m → ℝ, B *ᵥ v = 0 ∧ v ⬝ᵥ (A₂ *ᵥ v) ≠ 0
    · obtain ⟨v, hvB, hvA⟩ := hcase1
      have hv_ne : v ≠ 0 := fun h0 => by rw [h0, zero_dotProduct] at hvA; exact hvA rfl
      let α := v ⬝ᵥ (A₂ *ᵥ v)
      let β := v ⬝ᵥ v
      have hβ_pos : 0 < β := by
        by_contra! hle
        have hsum0 := le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
        apply hv_ne; ext i
        exact mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => mul_self_nonneg (v k)) |>.mp hsum0 i (Finset.mem_univ _))
      let mag : ℝ := min (1 / 2) (|α| / (2 * β))
      have hmag_pos : 0 < mag := lt_min (by norm_num) (div_pos (abs_pos.mpr hvA) (by positivity))
      let y : ℝ := if 0 < α then -mag else mag
      have hy_sq : y ^ 2 = mag ^ 2 := by by_cases h : 0 < α <;> simp [y, h]
      have htv : 0 ≤ 1 - (1 - y ^ 2) ^ 4 - y ^ 4 := by
        have hmag_le : mag ≤ 1 / 2 := min_le_left _ _
        have hy2_le : y ^ 2 ≤ 1 / 4 := by rw [hy_sq]; nlinarith [hmag_pos]
        have h01 : 0 ≤ 1 - y ^ 2 := by linarith
        have hle1 : 1 - y ^ 2 ≤ 1 := by linarith [sq_nonneg y]
        have hp4 : (1 - y ^ 2) ^ 4 ≤ 1 - y ^ 2 := calc
          (1 - y ^ 2) ^ 4 = (1 - y ^ 2) ^ 3 * (1 - y ^ 2) := by ring
          _ ≤ 1 * (1 - y ^ 2) := mul_le_mul_of_nonneg_right (pow_le_one₀ h01 hle1) h01
          _ = 1 - y ^ 2 := one_mul _
        nlinarith [sq_nonneg y]
      have hpsd := (hmem_iff (1 - y ^ 2) y).mpr htv
      have hq := hpsd.dotProduct_mulVec_nonneg v
      have hA1_eq : A₁ = B - 1 := by simp [B]
      have hval : star v ⬝ᵥ ((1 + (1 - y ^ 2) • A₁ + y • A₂) *ᵥ v) = y ^ 2 * β + y * α := by
        have hAv : (1 + (1 - y ^ 2) • A₁ + y • A₂) *ᵥ v = y ^ 2 • v + y • (A₂ *ᵥ v) := by
          rw [hA1_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, Matrix.sub_mulVec, hvB, Matrix.one_mulVec,
            zero_sub, smul_neg, Matrix.smul_mulVec]
          ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hAv, star_trivial, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]
      rw [hval] at hq
      have hmag_le2 : mag ≤ |α| / (2 * β) := min_le_right _ _
      have hyα : y * α = -mag * |α| := by
        by_cases h : 0 < α
        · simp [y, h, abs_of_pos h]
        · have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp h) hvA
          simp [y, h, abs_of_neg hα_neg]
      have hneg : y ^ 2 * β + y * α < 0 := by
        rw [hy_sq, hyα]
        have h2 : mag * (2 * β) ≤ |α| := (le_div_iff₀ (by positivity)).mp hmag_le2
        have h3 : mag * (mag * (2 * β)) ≤ mag * |α| := mul_le_mul_of_nonneg_left h2 hmag_pos.le
        have hmb : 0 < mag ^ 2 * β := mul_pos (pow_pos hmag_pos 2) hβ_pos
        linarith only [h3, hmb]
      linarith
    · push Not at hcase1
      by_cases hcase2 : ∃ v : Fin m → ℝ, B *ᵥ v = 0 ∧ A₂ *ᵥ v ≠ 0
      · obtain ⟨v, hvB, hvA⟩ := hcase2
        let w : Fin m → ℝ := A₂ *ᵥ v
        have hw_ne : w ≠ 0 := hvA
        have hww_pos : 0 < w ⬝ᵥ w := by
          by_contra! hle
          have hsum0 := le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
          apply hw_ne; ext i
          exact mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ => mul_self_nonneg (w k)) |>.mp hsum0 i (Finset.mem_univ _))
        have horth : ∀ u : Fin m → ℝ, B *ᵥ u = 0 → u ⬝ᵥ w = 0 := fun u huB => by
          have hsumB : B *ᵥ (u + v) = 0 := by rw [Matrix.mulVec_add, huB, hvB, add_zero]
          have h0_sum := hcase1 (u + v) hsumB
          have h0_u := hcase1 u huB
          have h0_v := hcase1 v hvB
          have hsym2 : v ⬝ᵥ (A₂ *ᵥ u) = u ⬝ᵥ w := by
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA₂, dotProduct_comm]
          rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h0_u, h0_v, hsym2] at h0_sum
          linarith
        have hvw : v ⬝ᵥ w = 0 := horth v hvB
        have hBw_ne : B *ᵥ w ≠ 0 := fun h0 => by linarith [horth w h0]
        let c : ℝ := w ⬝ᵥ (B *ᵥ w)
        have hc_pos : 0 < c := by
          have hnn := hB_psd.dotProduct_mulVec_nonneg w
          rw [star_trivial] at hnn
          refine lt_of_le_of_ne hnn ?_
          intro h0
          dsimp [c] at h0; rw [hB_quad] at h0
          have hall0 : ∀ i : Fin m, ev i * (Uᵀ *ᵥ w) i = 0 := fun i => by
            have hi := Finset.sum_eq_zero_iff_of_nonneg
              (fun k _ => mul_nonneg (hev_nn k) (sq_nonneg _)) |>.mp h0.symm i (Finset.mem_univ _)
            rcases mul_eq_zero.mp hi with h1 | h2
            · simp [h1]
            · simp [sq_eq_zero_iff.mp h2]
          exact hBw_ne ((hB_mulVec_zero_iff w).mpr hall0)
        let K0 : ℝ := (w ⬝ᵥ w) ^ 2 / c
        have hK0_pos : 0 < K0 := div_pos (pow_pos hww_pos 2) hc_pos
        let C1 : ℝ := ((w ⬝ᵥ w) / c) ^ 2 * |w ⬝ᵥ (A₂ *ᵥ w)|
        let C2 : ℝ := (v ⬝ᵥ v + ((w ⬝ᵥ w) / c) ^ 2 * (w ⬝ᵥ w)) / 2
        have hC1_nn : 0 ≤ C1 := by positivity
        have hC2_nn : 0 ≤ C2 := by
          have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
          dsimp [C2]; positivity
        let y : ℝ := min (1 / 2) (min (K0 / (4 * (C1 + 1))) (Real.sqrt (K0 / (4 * (C2 + 1)))))
        have hy_pos : 0 < y := lt_min (by norm_num) (lt_min (div_pos hK0_pos (by positivity))
          (Real.sqrt_pos.mpr (div_pos hK0_pos (by positivity))))
        have hy_half : y ≤ 1 / 2 := min_le_left _ _
        have hy_c1 : y ≤ K0 / (4 * (C1 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        have hy_c2 : y ≤ Real.sqrt (K0 / (4 * (C2 + 1))) := (min_le_right _ _).trans (min_le_right _ _)
        have htv : 0 ≤ 1 - (1 - y ^ 4 / 2) ^ 4 - y ^ 4 := by
          have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy_pos]
          have hy4 : y ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg y]
          have hy8_nn : 0 ≤ y ^ 8 := by positivity
          have hy12 : y ^ 12 ≤ 1 := pow_le_one₀ hy_pos.le (by linarith)
          have hfac : 1 - (1 - y ^ 4 / 2) ^ 4 - y ^ 4 =
              y ^ 4 * (1 - (3 / 2) * y ^ 4 + (1 / 2) * y ^ 8 - (1 / 16) * y ^ 12) := by ring
          have hmid : 0 ≤ 1 - (3 / 2) * y ^ 4 + (1 / 2) * y ^ 8 - (1 / 16) * y ^ 12 := by
            nlinarith
          rw [hfac]; exact mul_nonneg (by positivity) hmid
        have hpsd := (hmem_iff (1 - y ^ 4 / 2) y).mpr htv
        let t : ℝ := y * (w ⬝ᵥ w) / c
        let u_y : Fin m → ℝ := v - t • w
        have hq := hpsd.dotProduct_mulVec_nonneg u_y
        have hA1_eq : A₁ = B - 1 := by simp [B]
        have hBu : B *ᵥ u_y = (-t) • (B *ᵥ w) := by
          simp [u_y, Matrix.mulVec_sub, Matrix.mulVec_smul, hvB]
        have hv_Bw : v ⬝ᵥ (B *ᵥ w) = 0 := by
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_sym, hvB, zero_dotProduct]
        have hA2_vv : v ⬝ᵥ (A₂ *ᵥ v) = 0 := hcase1 v hvB
        have hA2_vw : v ⬝ᵥ (A₂ *ᵥ w) = w ⬝ᵥ w := by
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA₂, dotProduct_comm]
        have hA2_wv : w ⬝ᵥ (A₂ *ᵥ v) = w ⬝ᵥ w := rfl
        have hquad_B : u_y ⬝ᵥ (B *ᵥ u_y) = t ^ 2 * c := by
          simp only [u_y, hBu, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            hv_Bw, zero_sub]
          dsimp [c]; ring
        have hquad_1 : u_y ⬝ᵥ u_y = v ⬝ᵥ v + t ^ 2 * (w ⬝ᵥ w) := by
          simp only [u_y, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, hvw, show w ⬝ᵥ v = 0 by rw [dotProduct_comm]; exact hvw]
          ring
        have hquad_A2 : u_y ⬝ᵥ (A₂ *ᵥ u_y) = -2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (A₂ *ᵥ w)) := by
          simp only [u_y, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
            dotProduct_smul, smul_dotProduct, smul_eq_mul, hA2_vv, hA2_vw, hA2_wv]
          ring
        have hM_eq : star u_y ⬝ᵥ ((1 + (1 - y ^ 4 / 2) • A₁ + y • A₂) *ᵥ u_y) =
            (1 - y ^ 4 / 2) * (t ^ 2 * c) + (y ^ 4 / 2) * (v ⬝ᵥ v + t ^ 2 * (w ⬝ᵥ w)) +
              y * (-2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (A₂ *ᵥ w))) := by
          simp only [star_trivial, hA1_eq, smul_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
            Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
            smul_eq_mul]
          rw [← hquad_B, ← hquad_1, ← hquad_A2]; ring
        rw [hM_eq] at hq
        have ht_sq_c : t ^ 2 * c = y ^ 2 * K0 := by
          dsimp [t, K0]; field_simp [hc_pos.ne']
        have hyt_w : y * t * (w ⬝ᵥ w) = y ^ 2 * K0 := by
          dsimp [t, K0]; field_simp [hc_pos.ne']
        have hc1_bound : y * t ^ 2 * |w ⬝ᵥ (A₂ *ᵥ w)| = y ^ 3 * C1 := by
          dsimp [t, C1]; ring
        have hcomb : (1 - y ^ 4 / 2) * (t ^ 2 * c) + (y ^ 4 / 2) * (v ⬝ᵥ v + t ^ 2 * (w ⬝ᵥ w)) +
            y * (-2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (A₂ *ᵥ w))) ≤
            -y ^ 2 * K0 + y ^ 3 * C1 + y ^ 4 * C2 := by
          have ht_le : t ^ 2 ≤ ((w ⬝ᵥ w) / c) ^ 2 := by
            have hy_sq_le1 : y ^ 2 ≤ 1 := by
              calc
                y ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hy_pos.le hy_half 2
                _ ≤ 1 := by norm_num
            calc
              t ^ 2 = y ^ 2 * ((w ⬝ᵥ w) / c) ^ 2 := by dsimp [t]; ring
              _ ≤ 1 * ((w ⬝ᵥ w) / c) ^ 2 := mul_le_mul_of_nonneg_right hy_sq_le1 (sq_nonneg _)
              _ = ((w ⬝ᵥ w) / c) ^ 2 := one_mul _
          have h1 : y * t ^ 2 * (w ⬝ᵥ (A₂ *ᵥ w)) ≤ y ^ 3 * C1 := by
            rw [← hc1_bound]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hy_pos.le (sq_nonneg _))
          have h2 : (y ^ 4 / 2) * (v ⬝ᵥ v + t ^ 2 * (w ⬝ᵥ w)) ≤ y ^ 4 * C2 := by
            have ht_w : t ^ 2 * (w ⬝ᵥ w) ≤ ((w ⬝ᵥ w) / c) ^ 2 * (w ⬝ᵥ w) :=
              mul_le_mul_of_nonneg_right ht_le hww_pos.le
            have hadd : v ⬝ᵥ v + t ^ 2 * (w ⬝ᵥ w) ≤ 2 * C2 := by
              dsimp [C2]; linarith only [ht_w]
            calc
              (y ^ 4 / 2) * (v ⬝ᵥ v + t ^ 2 * (w ⬝ᵥ w))
                  ≤ (y ^ 4 / 2) * (2 * C2) := mul_le_mul_of_nonneg_left hadd (by positivity)
              _ = y ^ 4 * C2 := by ring
          have h3 : (1 - y ^ 4 / 2) * (t ^ 2 * c) - 2 * (y * t * (w ⬝ᵥ w)) ≤ -y ^ 2 * K0 := by
            rw [ht_sq_c, hyt_w]
            have h6 : 0 ≤ (y ^ 4 / 2) * (y ^ 2 * K0) := by positivity
            linarith only [h6]
          linarith only [h1, h2, h3]
        have hy_sq_c2 : y ^ 2 ≤ K0 / (4 * (C2 + 1)) := by
          calc
            y ^ 2 ≤ (Real.sqrt (K0 / (4 * (C2 + 1)))) ^ 2 := pow_le_pow_left₀ hy_pos.le hy_c2 2
            _ = K0 / (4 * (C2 + 1)) := Real.sq_sqrt (div_nonneg hK0_pos.le (by positivity))
        have hterm1 : y ^ 3 * C1 ≤ y ^ 2 * (K0 / 4) := by
          have h1 : y * C1 ≤ K0 / 4 := by
            have hm := mul_le_mul_of_nonneg_right hy_c1 hC1_nn
            have hc : K0 / (4 * (C1 + 1)) * C1 ≤ K0 / 4 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have h4k : 0 ≤ 4 * K0 := by positivity
              linarith only [h4k, show K0 * C1 * 4 + 4 * K0 = K0 * (4 * (C1 + 1)) by ring]
            exact hm.trans hc
          calc
            y ^ 3 * C1 = y ^ 2 * (y * C1) := by ring
            _ ≤ y ^ 2 * (K0 / 4) := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
        have hterm2 : y ^ 4 * C2 ≤ y ^ 2 * (K0 / 4) := by
          have h2 : y ^ 2 * C2 ≤ K0 / 4 := by
            have hm := mul_le_mul_of_nonneg_right hy_sq_c2 hC2_nn
            have hc : K0 / (4 * (C2 + 1)) * C2 ≤ K0 / 4 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have h4k : 0 ≤ 4 * K0 := by positivity
              linarith only [h4k, show K0 * C2 * 4 + 4 * K0 = K0 * (4 * (C2 + 1)) by ring]
            exact hm.trans hc
          calc
            y ^ 4 * C2 = y ^ 2 * (y ^ 2 * C2) := by ring
            _ ≤ y ^ 2 * (K0 / 4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg y)
        have hfinal : -y ^ 2 * K0 + y ^ 3 * C1 + y ^ 4 * C2 < 0 := by
          have hk0_y2 : 0 < y ^ 2 * K0 := mul_pos (pow_pos hy_pos 2) hK0_pos
          linarith only [hterm1, hterm2, hk0_y2]
        linarith only [hq, hcomb, hfinal]
      · -- Case 3: `∀ v, B *ᵥ v = 0 → A₂ *ᵥ v = 0` (`ker B ⊆ ker A₂`)
        push Not at hcase2
        by_cases hzero_all : ∀ i : Fin m, ev i = 0
        · have hB0 : B = 0 := by
            rw [← hB_spec, show Matrix.diagonal ev = 0 by ext i j; simp [Matrix.diagonal, hzero_all]]
            simp
          have hA2_0 : A₂ = 0 := by
            ext i j
            have hcol : A₂ *ᵥ Pi.single j 1 = 0 := hcase2 _ (by rw [hB0, Matrix.zero_mulVec])
            simpa [Matrix.mulVec, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ] using
              congrFun hcol i
          have h11 : (1 + (1 : ℝ) • A₁ + (1 : ℝ) • A₂).PosSemidef := by
            have hsum0 : 1 + (1 : ℝ) • A₁ + (1 : ℝ) • A₂ = 0 := by
              have hA1 : A₁ = -1 := by
                have := hB0; dsimp [B] at this; exact eq_neg_of_add_eq_zero_right this
              rw [one_smul, one_smul, hA1, hA2_0]; simp
            rw [hsum0]; exact Matrix.PosSemidef.zero
          have := (hmem_iff 1 1).mp h11
          norm_num at this
        · push Not at hzero_all
          let S_pos : Finset (Fin m) := Finset.univ.filter fun i => 0 < ev i
          have hS_ne : S_pos.Nonempty := by
            obtain ⟨i₁, hi₁⟩ := hzero_all
            exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hev_nn i₁) (Ne.symm hi₁)⟩⟩
          let c_min : ℝ := S_pos.inf' hS_ne ev
          have hc_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun i hi => (Finset.mem_filter.mp hi).2
          let C_mat : ℝ := (∑ i : Fin m, ∑ j : Fin m, |A₂ i j|) + 1
          have hC_pos : 0 < C_mat := by positivity
          let y : ℝ := c_min / (2 * C_mat)
          have hy_pos : 0 < y := div_pos hc_pos (by positivity)
          have h1y_psd : (1 + (1 : ℝ) • A₁ + y • A₂).PosSemidef := by
            refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
              ⟨by change (1 + (1 : ℝ) • A₁ + y • A₂)ᴴ = _
                  ext i j
                  have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hA₁
                  have h2 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hA₂
                  simp only [Matrix.transpose_apply] at h1 h2
                  simp [Matrix.one_apply, h1, h2, eq_comm],
               fun z => ?_⟩
            let w := Uᵀ *ᵥ z
            let w₀ : Fin m → ℝ := fun i => if ev i = 0 then w i else 0
            let w_pos : Fin m → ℝ := fun i => if ev i = 0 then 0 else w i
            let z₀ := U *ᵥ w₀
            let z_pos := U *ᵥ w_pos
            have hz_eq : z = z₀ + z_pos := by
              have hUUt : U * Uᵀ = 1 :=
                (Matrix.mem_unitaryGroup_iff).mp hB_psd.isHermitian.eigenvectorUnitary.prop
              have hw_eq : w = w₀ + w_pos := by
                ext i; by_cases h : ev i = 0 <;> simp [w₀, w_pos, h]
              calc
                z = (U * Uᵀ) *ᵥ z := by rw [hUUt, Matrix.one_mulVec]
                _ = U *ᵥ (w₀ + w_pos) := by rw [← Matrix.mulVec_mulVec, ← hw_eq]
                _ = z₀ + z_pos := Matrix.mulVec_add U w₀ w_pos
            have hz0_B : B *ᵥ z₀ = 0 := (hB_mulVec_zero_iff z₀).mpr fun i => by
              have hU_z0 : Uᵀ *ᵥ z₀ = w₀ := by
                dsimp [z₀]; rw [Matrix.mulVec_mulVec, hU_tU, Matrix.one_mulVec]
              rw [hU_z0]; by_cases h : ev i = 0 <;> simp [w₀, h]
            have hz0_A2 : A₂ *ᵥ z₀ = 0 := hcase2 z₀ hz0_B
            have hz0_dot_A2 : ∀ u : Fin m → ℝ, z₀ ⬝ᵥ (A₂ *ᵥ u) = 0 := fun u => by
              rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA₂, hz0_A2, zero_dotProduct]
            have hA2_split : z ⬝ᵥ (A₂ *ᵥ z) = z_pos ⬝ᵥ (A₂ *ᵥ z_pos) := by
              rw [hz_eq, Matrix.mulVec_add, hz0_A2, zero_add, add_dotProduct, hz0_dot_A2, zero_add]
            have hA2_bound : |z_pos ⬝ᵥ (A₂ *ᵥ z_pos)| ≤ C_mat * (z_pos ⬝ᵥ z_pos) := by
              have hquad_le : ∀ i j : Fin m, |z_pos i| * |z_pos j| ≤ z_pos ⬝ᵥ z_pos := fun i j => by
                have h2ab : 2 * (|z_pos i| * |z_pos j|) ≤ (z_pos i) ^ 2 + (z_pos j) ^ 2 := by
                  nlinarith [sq_nonneg (|z_pos i| - |z_pos j|), sq_abs (z_pos i), sq_abs (z_pos j)]
                have hi2 : (z_pos i) ^ 2 ≤ z_pos ⬝ᵥ z_pos := by
                  simpa [dotProduct, sq] using
                    Finset.single_le_sum (fun k _ => mul_self_nonneg (z_pos k)) (Finset.mem_univ i)
                have hj2 : (z_pos j) ^ 2 ≤ z_pos ⬝ᵥ z_pos := by
                  simpa [dotProduct, sq] using
                    Finset.single_le_sum (fun k _ => mul_self_nonneg (z_pos k)) (Finset.mem_univ j)
                linarith
              calc
                |z_pos ⬝ᵥ (A₂ *ᵥ z_pos)|
                    = |∑ i : Fin m, ∑ j : Fin m, A₂ i j * (z_pos i * z_pos j)| := by
                        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
                _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A₂ i j| * (|z_pos i| * |z_pos j|) := by
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                        rw [abs_mul, abs_mul]
                _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A₂ i j| * (z_pos ⬝ᵥ z_pos) :=
                        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                          mul_le_mul_of_nonneg_left (hquad_le i j) (abs_nonneg _)
                _ = (∑ i : Fin m, ∑ j : Fin m, |A₂ i j|) * (z_pos ⬝ᵥ z_pos) := by
                        simp_rw [← Finset.sum_mul]
                _ ≤ C_mat * (z_pos ⬝ᵥ z_pos) := by
                        have hz_nn : 0 ≤ z_pos ⬝ᵥ z_pos :=
                          Finset.sum_nonneg fun k _ => mul_self_nonneg (z_pos k)
                        exact mul_le_mul_of_nonneg_right (by dsimp [C_mat]; linarith) hz_nn
            have hB_ge : c_min * (z_pos ⬝ᵥ z_pos) ≤ z ⬝ᵥ (B *ᵥ z) := by
              have hzp_eq : z_pos ⬝ᵥ z_pos = ∑ i : Fin m, (w_pos i) ^ 2 := by
                calc
                  z_pos ⬝ᵥ z_pos = (U *ᵥ w_pos) ⬝ᵥ (U *ᵥ w_pos) := rfl
                  _ = w_pos ⬝ᵥ ((Uᵀ * U) *ᵥ w_pos) := by
                      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                        dotProduct_comm]
                  _ = w_pos ⬝ᵥ w_pos := by rw [hU_tU, Matrix.one_mulVec]
                  _ = _ := by simp [dotProduct, sq]
              rw [hB_quad, hzp_eq, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi0 : ev i = 0
              · simp [w_pos, hi0]
              · have hi_pos : 0 < ev i := lt_of_le_of_ne (hev_nn i) (Ne.symm hi0)
                have hci : c_min ≤ ev i := Finset.inf'_le ev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩)
                simp only [w_pos, hi0, ↓reduceIte, w]
                exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)
            have hM_eq : star z ⬝ᵥ ((1 + (1 : ℝ) • A₁ + y • A₂) *ᵥ z) =
                z ⬝ᵥ (B *ᵥ z) + y * (z_pos ⬝ᵥ (A₂ *ᵥ z_pos)) := by
              have h1A1 : 1 + (1 : ℝ) • A₁ = B := by simp [B]
              rw [star_trivial, h1A1, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
                dotProduct_smul, smul_eq_mul, hA2_split]
            rw [hM_eq]
            have hneg_A2 : -(C_mat * (z_pos ⬝ᵥ z_pos)) ≤ z_pos ⬝ᵥ (A₂ *ᵥ z_pos) :=
              (abs_le.mp hA2_bound).1
            have hyC : y * C_mat = c_min / 2 := by dsimp [y]; field_simp [hC_pos.ne']
            have hz_nn : 0 ≤ z_pos ⬝ᵥ z_pos :=
              Finset.sum_nonneg fun k _ => mul_self_nonneg (z_pos k)
            nlinarith [hy_pos, hz_nn]
          have htv_fail := (hmem_iff 1 y).mp h1y_psd
          have hy4 : 0 < y ^ 4 := pow_pos hy_pos 4
          linarith

end HeltonVinnikovRigidity

/-! ## Section 5: CHMN '13 Free Real Left-Ideal Nullstellensatz -/

section FreeLeftIdealNullstellensatz

/-- Finitely generated left-ideal membership `p ∈ ⟨Q⟩` in `FreeStarPoly R α`:
`p = ∑ g_i * q_i` with `q_i ∈ Q`. -/
def InLeftIdeal {R α : Type*} [CommRing R] (Q : List (FreeStarPoly R α))
    (p : FreeStarPoly R α) : Prop :=
  ∃ l : List (FreeStarPoly R α × FreeStarPoly R α),
    (∀ pair ∈ l, pair.2 ∈ Q) ∧ p = (l.map fun pair => pair.1 * pair.2).sum

/-- Left multiplication `f * ·` preserves `InLeftIdeal Q`. -/
lemma inLeftIdeal_mul_left {R α : Type*} [CommRing R] {Q : List (FreeStarPoly R α)}
    (f : FreeStarPoly R α) {p : FreeStarPoly R α} (hp : InLeftIdeal Q p) :
    InLeftIdeal Q (f * p) := by
  rcases hp with ⟨l, hl, rfl⟩
  refine ⟨l.map fun pair => (f * pair.1, pair.2), fun p' hp' => ?_, ?_⟩
  · obtain ⟨pair, hmem, rfl⟩ := List.mem_map.mp hp'; exact hl pair hmem
  · clear hl
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc, ih]

/-- Left ideals form an `ℝ`-submodule of `FreeStarPoly ℝ α`. -/
private def leftIdealSubmodule {α : Type} (Q : List (FreeStarPoly ℝ α)) :
    Submodule ℝ (FreeStarPoly ℝ α) where
  carrier := { p | InLeftIdeal Q p }
  zero_mem' := ⟨[], fun _ h => False.elim (List.not_mem_nil h), by simp⟩
  add_mem' := fun ⟨l₁, h1, hp1⟩ ⟨l₂, h2, hp2⟩ =>
    ⟨l₁ ++ l₂, fun x hx => (List.mem_append.mp hx).elim (h1 x) (h2 x), by simp [hp1, hp2]⟩
  smul_mem' := fun c _ ⟨l, hl, hp⟩ =>
    ⟨l.map fun pair => (c • pair.1, pair.2),
      fun p' hp' => let ⟨pair, hm, heq⟩ := List.mem_map.mp hp'; heq ▸ hl pair hm,
      by rw [hp]; clear hl hp; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, smul_add, smul_mul_assoc, ih]⟩

/-- Common real-matrix left-kernel zero set `V_L(Q)` at dimension `d`:
matrix tuples `X : α → M_d(ℝ)` and vectors `v : ℝ^d` satisfying `(evalMat X q) *ᵥ v = 0`
for all `q ∈ Q` (**no symmetry restriction on `X`**). -/
def MatrixLeftZeroSet {α : Type} (Q : List (FreeStarPoly ℝ α)) (d : Nat) :
    Set ((α → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ)) :=
  { p | ∀ q ∈ Q, evalMat p.1 q *ᵥ p.2 = 0 }

/-- Evaluation of a `Fin d →₀ ℝ` finite sum coerced to `Fin d → ℝ` distributes pointwise. -/
private lemma coe_finsupp_sum {ι : Type*} {d : Nat} (s : Finset ι) (f : ι → (Fin d →₀ ℝ)) :
    ((∑ i ∈ s, f i : Fin d →₀ ℝ) : Fin d → ℝ) = ∑ i ∈ s, (f i : Fin d → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, ih]

/-- **Cimprič–Helton–McCullough–Nelson ('13, *PLMS '13*, `doi:10.1112/plms/pds060`)
Free Real Left-Ideal Nullstellensatz (`chmn13_leftIdeal_nullstellensatz`):**
for EVERY finitely generated left ideal `Q` in `FreeStarPoly ℝ α` and EVERY `p : FreeStarPoly ℝ α`,
`p` vanishes on all common real-matrix left zeros `(X, v) ∈ MatrixLeftZeroSet Q d` across all
`d : Nat` IF AND ONLY IF `p ∈ InLeftIdeal Q` directly (with **zero real-radical or power
exponent needed**, and NO finite-codimension assumption on `Q`). -/
theorem chmn13_leftIdeal_nullstellensatz {α : Type} [Fintype α] [DecidableEq α]
    (Q : List (FreeStarPoly ℝ α)) (p : FreeStarPoly ℝ α) :
    InLeftIdeal Q p ↔
      ∀ (d : Nat) (X : α → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
        (X, v) ∈ MatrixLeftZeroSet Q d → evalMat X p *ᵥ v = 0 := by
  classical
  constructor
  · rintro ⟨l, hl, rfl⟩ d X v hv
    induction l with
    | nil => simp [evalMat]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, evalMat, map_add, map_mul, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec]
      have hx := hv x.2 (hl x List.mem_cons_self)
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      simp only [evalMat] at hx hxs
      rw [hx, Matrix.mulVec_zero, hxs, add_zero]
  · intro hvanish
    by_contra hp_not
    let I := leftIdealSubmodule Q
    let Qmod := FreeStarPoly ℝ α ⧸ I
    let mkQ : FreeStarPoly ℝ α →ₗ[ℝ] Qmod := I.mkQ
    let D : Nat := max (wordDeg p) (Q.foldr (fun q acc => max (wordDeg q) acc) 0)
    let V₀ : Submodule ℝ Qmod :=
      Submodule.span ℝ (Set.image (fun w : BoundedWord α D => mkQ (freeMon w.1)) Set.univ)
    have hV0_fin : Module.Finite ℝ V₀ :=
      Module.Finite.span_of_finite ℝ (Set.Finite.image _ Set.finite_univ)
    obtain ⟨proj, hproj⟩ := LinearMap.exists_extend (LinearMap.id : V₀ →ₗ[ℝ] V₀)
    have hproj_mem : ∀ v : V₀, proj (v : Qmod) = v := fun v =>
      LinearMap.congr_fun hproj v
    let qmul : α → Qmod →ₗ[ℝ] Qmod := fun a =>
      Submodule.mapQ I I (LinearMap.mulLeft ℝ (freeX a)) fun u hu =>
        inLeftIdeal_mul_left (freeX a) hu
    let T : α → V₀ →ₗ[ℝ] V₀ := fun a => proj.comp ((qmul a).comp V₀.subtype)
    let d := Module.finrank ℝ V₀
    let b := Module.finBasis ℝ V₀
    let X : α → Matrix (Fin d) (Fin d) ℝ := fun a => LinearMap.toMatrix b b (T a)
    have hmem_V0 : ∀ {w : FreeMonoid α}, w.toList.length ≤ D → mkQ (freeMon w) ∈ V₀ := fun {w} hw =>
      Submodule.subset_span ⟨⟨w, hw⟩, Set.mem_univ _, rfl⟩
    let oneV : V₀ := ⟨mkQ (1 : FreeStarPoly ℝ α), hmem_V0 (by simp)⟩
    have heval_word : ∀ {w : FreeMonoid α} (hw : w.toList.length ≤ D),
        evalMat X (freeMon w) *ᵥ b.repr oneV = b.repr ⟨mkQ (freeMon w), hmem_V0 hw⟩ := by
      intro w
      induction w using FreeMonoid.recOn with
      | one => intro _; simp [evalMat, freeMon_one, oneV]
      | of_mul a ws ih =>
        intro hw
        have hws : ws.toList.length ≤ D := by
          have : (FreeMonoid.of a * ws).toList.length = ws.toList.length + 1 := by
            simp [FreeMonoid.toList_mul]
          omega
        conv_lhs => rw [freeMon_mul, freeMon_of]
        simp only [evalMat, map_mul, evalAlg_freeX]
        rw [← Matrix.mulVec_mulVec]
        change X a *ᵥ (evalMat X (freeMon ws) *ᵥ b.repr oneV) = _
        rw [ih hws]
        change (LinearMap.toMatrix b b (T a)) *ᵥ (b.repr ⟨mkQ (freeMon ws), hmem_V0 hws⟩) = _
        rw [LinearMap.toMatrix_mulVec_repr]
        apply congrArg (fun x : V₀ => (b.repr x : Fin d → ℝ))
        apply Subtype.ext
        dsimp [T]
        have hqmul : qmul a (mkQ (freeMon ws)) = mkQ (freeX a * freeMon ws) :=
          Submodule.mapQ_apply I I (LinearMap.mulLeft ℝ (freeX a)) (freeMon ws)
        conv_rhs => rw [freeMon_mul, freeMon_of]
        change (proj (qmul a (mkQ (freeMon ws))) : Qmod) = mkQ (freeX a * freeMon ws)
        rw [hqmul]
        exact congrArg Subtype.val (hproj_mem ⟨mkQ (freeX a * freeMon ws),
          by rw [← freeMon_of, ← freeMon_mul]; exact hmem_V0 hw⟩)
    have hsum_supp : ∀ r : FreeStarPoly ℝ α,
        r = ∑ w ∈ r.coeff.support, r.coeff w • (freeMon w : FreeStarPoly ℝ α) := fun r => by
      ext w; rw [coeff_finset_sum]
      by_cases hw : w ∈ r.coeff.support
      · have hsingle : ∀ m ∈ r.coeff.support, (r.coeff m • (freeMon m : FreeStarPoly ℝ α)).coeff w =
            if m = w then r.coeff w else 0 := fun m _ => by
          by_cases hmw : m = w <;> simp [freeMon, hmw]
        rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']; simp [hw]
      · rw [Finsupp.notMem_support_iff.mp hw]
        exact (Finset.sum_eq_zero fun m hm => by
          have hne : m ≠ w := fun heq => hw (heq ▸ hm); simp [freeMon, hne]).symm
    have hr_in_V0 : ∀ (r : FreeStarPoly ℝ α), wordDeg r ≤ D → mkQ r ∈ V₀ := fun r hr => by
      rw [hsum_supp r, map_sum]
      exact Submodule.sum_mem V₀ fun w hw => by
        rw [map_smul]
        exact V₀.smul_mem _ (hmem_V0 ((Finset.le_sup
          (f := fun u : FreeMonoid α => u.toList.length) hw).trans hr))
    have heval_poly : ∀ (r : FreeStarPoly ℝ α) (hr : wordDeg r ≤ D),
        evalMat X r *ᵥ b.repr oneV = b.repr ⟨mkQ r, hr_in_V0 r hr⟩ := by
      intro r hr
      conv_lhs => rw [hsum_supp r]
      simp only [evalMat, map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]
      rw [← Finset.sum_attach (r.coeff.support)
        (fun w => r.coeff w • ((evalAlg X) (freeMon w : FreeStarPoly ℝ α) *ᵥ ⇑(b.repr oneV)))]
      have hterm : (∑ w ∈ r.coeff.support.attach,
            r.coeff w.1 • (evalMat X (freeMon w.1 : FreeStarPoly ℝ α) *ᵥ ⇑(b.repr oneV))) =
          ∑ w ∈ r.coeff.support.attach, r.coeff w.1 •
            (b.repr ⟨mkQ (freeMon w.1), hmem_V0 ((Finset.le_sup
              (f := fun u : FreeMonoid α => u.toList.length) w.2).trans hr)⟩ : Fin d → ℝ) := by
        refine Finset.sum_congr rfl fun w _ => congrArg (r.coeff w.1 • ·) ?_
        exact heval_word ((Finset.le_sup
          (f := fun u : FreeMonoid α => u.toList.length) w.2).trans hr)
      change (∑ w ∈ r.coeff.support.attach,
            r.coeff w.1 • (evalMat X (freeMon w.1 : FreeStarPoly ℝ α) *ᵥ ⇑(b.repr oneV))) = _
      rw [hterm]
      have hV0_sum : (⟨mkQ r, hr_in_V0 r hr⟩ : V₀) = ∑ w ∈ r.coeff.support.attach,
          r.coeff w.1 • ⟨mkQ (freeMon w.1), hmem_V0 ((Finset.le_sup
            (f := fun u : FreeMonoid α => u.toList.length) w.2).trans hr)⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← map_smul, ← map_sum]
        rw [Finset.sum_attach (r.coeff.support) (fun w => r.coeff w • (freeMon w : FreeStarPoly ℝ α)),
          ← hsum_supp r]
      rw [hV0_sum, map_sum, coe_finsupp_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul]; rfl
    have hfold_le : ∀ (L : List (FreeStarPoly ℝ α)) (q : FreeStarPoly ℝ α),
        q ∈ L → wordDeg q ≤ L.foldr (fun r acc => max (wordDeg r) acc) 0 := fun L => by
      induction L with
      | nil => intro q hq; cases hq
      | cons g gs ih =>
        intro q hq
        simp only [List.foldr_cons]; rcases List.mem_cons.mp hq with rfl | hgs
        · exact le_max_left _ _
        · exact (ih q hgs).trans (le_max_right _ _)
    let v₀ : Fin d → ℝ := b.repr oneV
    have hzero_Q : (X, v₀) ∈ MatrixLeftZeroSet Q d := fun q hq => by
      have hDq : wordDeg q ≤ D := (hfold_le Q q hq).trans (le_max_right (wordDeg p) _)
      change evalMat X q *ᵥ b.repr oneV = 0
      rw [heval_poly q hDq]
      have hqI : q ∈ I := ⟨[(1, q)], fun pair hp => by
        rw [List.mem_singleton.mp hp]; exact hq, by simp⟩
      have hq0 : mkQ q = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hqI
      rw [show (⟨mkQ q, hr_in_V0 q hDq⟩ : V₀) = 0 from Subtype.ext hq0, map_zero]; rfl
    have hp0 : evalMat X p *ᵥ v₀ = 0 := hvanish d X v₀ hzero_Q
    change evalMat X p *ᵥ b.repr oneV = 0 at hp0
    rw [heval_poly p (le_max_left _ _)] at hp0
    have hp_finsupp : b.repr ⟨mkQ p, hr_in_V0 p (le_max_left _ _)⟩ = 0 :=
      DFunLike.coe_injective hp0
    have hp_sub0 : (⟨mkQ p, hr_in_V0 p (le_max_left _ _)⟩ : V₀) = 0 :=
      b.repr.map_eq_zero_iff.mp hp_finsupp
    have hp_q0 : mkQ p = 0 := congrArg Subtype.val hp_sub0
    exact hp_not ((Submodule.Quotient.mk_eq_zero I).mp hp_q0)

/-- **Symmetric-Matrix Left-Ideal Obstruction (`symMatrix_leftZero_x_sq_add_one`):**
contrast to CHMN '13: when `X` is restricted to SYMMETRIC matrices `Xᵀ = X`, `1` vanishes on all
symmetric left zeros of `x² + 1` (since `(X² + I)v = 0 → ‖Xv‖² + ‖v‖² = 0 → v = 0`), even
though `1 ∉ InLeftIdeal [x² + 1]` (non-symmetric skew matrix `[[0, -1], [1, 0]]` kills `[1, 0]`). -/
theorem symMatrix_leftZero_x_sq_add_one :
    let q : SymNCPoly ℝ 1 := freeX 0 ^ 2 + 1
    (∀ (d : Nat) (X : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
      IsSymTuple X → evalMat X q *ᵥ v = 0 → evalMat X (1 : SymNCPoly ℝ 1) *ᵥ v = 0) ∧
    ¬ InLeftIdeal [q] (1 : SymNCPoly ℝ 1) := by
  intro q
  refine ⟨fun d X v hX hqv => ?_, fun h1 => ?_⟩
  · have hzero : v = 0 := by
      have hdot : v ⬝ᵥ (evalMat X q *ᵥ v) = 0 := by rw [hqv, dotProduct_zero]
      have hsplit : v ⬝ᵥ (evalMat X q *ᵥ v) = (X 0 *ᵥ v) ⬝ᵥ (X 0 *ᵥ v) + v ⬝ᵥ v := by
        simp only [q, evalMat, map_add, map_mul, map_one, evalAlg_freeX, sq,
          Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
        congr 1
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hX 0]
      rw [hsplit] at hdot
      have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      have hXv_nn : 0 ≤ (X 0 *ᵥ v) ⬝ᵥ (X 0 *ᵥ v) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg ((X 0 *ᵥ v) i)
      have hvv0 : v ⬝ᵥ v = 0 := by linarith
      ext i
      exact mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_self_nonneg (v k)) |>.mp hvv0 i (Finset.mem_univ _))
    simp [evalMat, hzero]
  · have hvan := (chmn13_leftIdeal_nullstellensatz [q] (1 : SymNCPoly ℝ 1)).mp h1 2
      (fun _ => !![0, -1; 1, 0]) ![1, 0]
      (fun r hr => by
        rw [List.mem_singleton.mp hr]
        have hX0 : evalMat (fun _ : Fin 1 => !![(0 : ℝ), -1; 1, 0]) q *ᵥ ![1, 0] =
            (!![(0 : ℝ), -1; 1, 0] *ᵥ (!![(0 : ℝ), -1; 1, 0] *ᵥ ![1, 0])) + ![1, 0] := by
          simp only [q, evalMat, map_add, map_mul, map_one, evalAlg_freeX, sq,
            Matrix.add_mulVec, Matrix.one_mulVec]
          rw [← Matrix.mulVec_mulVec]
        rw [hX0]
        ext i; fin_cases i <;>
          simp [dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one])
    have h10 : (evalMat (fun _ : Fin 1 => !![(0 : ℝ), -1; 1, 0]) (1 : SymNCPoly ℝ 1) *ᵥ
        ![1, 0]) 0 = 1 := by simp [evalMat]
    simp only [hvan, Pi.zero_apply] at h10
    norm_num at h10

/-- Multiplying any multivariate polynomial by `X j ^ 2` gives zero coefficient at
`Finsupp.single 0 1` since every product monomial has `j`-th coordinate at least `2`. -/
private lemma mv_coeff_mul_X_sq_single01 {n : Nat} [NeZero n]
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    (g * MvPolynomial.X j ^ 2).coeff (Finsupp.single 0 1) = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv => ?_
  rw [Finset.mem_antidiagonal] at huv
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h
  · have hval := congrArg (fun f : Fin n →₀ ℕ => f j) huv
    rw [← h, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply] at hval
    by_cases hj : (0 : Fin n) = j
    · simp only [hj, ↓reduceIte] at hval; omega
    · simp only [hj, ↓reduceIte] at hval; omega
  · rw [mul_zero]

/-- **Commutative Radical Gap (`comm_nilpotent_not_radical`):**
over `ℝ[x]`, `x` vanishes on all real (even complex) zeros of `x² = 0`, yet `x ∉ ⟨x²⟩`. -/
theorem comm_nilpotent_not_radical :
    (∀ x : ℝ, (MvPolynomial.eval (fun _ : Fin 1 => x) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) = 0) →
      MvPolynomial.eval (fun _ : Fin 1 => x) (MvPolynomial.X 0) = 0) ∧
    ¬ ∃ g : MvPolynomial (Fin 1) ℝ, MvPolynomial.X 0 = g * (MvPolynomial.X 0 ^ 2) := by
  refine ⟨fun x hx => by simpa using hx, fun ⟨g, hg⟩ => ?_⟩
  have h1 := congrArg (fun p : MvPolynomial (Fin 1) ℝ => p.coeff (Finsupp.single 0 1)) hg
  have hl : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).coeff (Finsupp.single 0 1) = 1 := by
    simp [MvPolynomial.coeff_X]
  rw [hl, mv_coeff_mul_X_sq_single01 g 0] at h1
  norm_num at h1

/-- **Commutative Real-Radical Sum-of-Squares Gap (`comm_sum_sq_not_radical`):**
over `ℝ[x, y]`, `x` vanishes on all real points where `x² + y² = 0` (`x = y = 0`), yet
`x ∉ ⟨x² + y²⟩`, whereas in free `ℝ⟨x, y⟩` every polynomial vanishing on `M_d(ℝ)` zeros lies
directly in the left ideal (`chmn13_leftIdeal_nullstellensatz`). -/
theorem comm_sum_sq_not_radical :
    (∀ v : Fin 2 → ℝ,
      MvPolynomial.eval v (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 →
      MvPolynomial.eval v (MvPolynomial.X 0) = 0) ∧
    ¬ ∃ g : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.X 0 = g * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by
  refine ⟨fun v hv => by
      simp only [map_add, map_pow, MvPolynomial.eval_X] at hv ⊢
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
    fun ⟨g, hg⟩ => ?_⟩
  have h1 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) = 1 := by
    simp [MvPolynomial.coeff_X]
  have h2 : (g * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)).coeff
      (Finsupp.single 0 1) = 0 := by
    rw [mul_add]
    change (g * MvPolynomial.X 0 ^ 2).coeff (Finsupp.single 0 1) +
        (g * MvPolynomial.X 1 ^ 2).coeff (Finsupp.single 0 1) = 0
    rw [mv_coeff_mul_X_sq_single01 g 0, mv_coeff_mul_X_sq_single01 g 1, add_zero]
  have hcm := congrArg (fun p : MvPolynomial (Fin 2) ℝ => p.coeff (Finsupp.single 0 1)) hg
  rw [h1, h2] at hcm; norm_num at hcm

end FreeLeftIdealNullstellensatz

end PNP.FreeConvexLMIRepresentability
