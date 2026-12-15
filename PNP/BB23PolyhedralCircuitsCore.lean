/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore

/-!
# Polyhedral Circuits, Basic Solutions, Homogenization, and Disjunctive Extensions

This module develops the exact rational (`ℚ`) polyhedral foundation of Steffen Borgwardt and
Max Brugger, *Circuits in extended formulations*, *Discrete Optimization* **54** (2024),
100825 (`doi:10.1016/j.disopt.2024.100825`, `arXiv:2208.05467v2`), built purely over `ℚ` and `ℤ`
on top of `PNP.RationalPolyhedronBitSizeCore`:

1. **Linear Systems, Faces, Facets, Circuits, and Basic Solutions (`Section 1`):**
   - `LinSys p q n` represents `P = {x ∈ ℚ^n | A *ᵥ x = b ∧ B *ᵥ x ≤ d}` with explicit
     support-minimal circuit set `IsCircuit S` (`C(A, B)`), basic solutions `IsBasicSol S` (`B(P)`),
     pointedness `IsPointed S`, faces `IsFace`, facets `IsFacet`, vertices `IsVertex`, extreme rays
     `IsExtremeRay`, edge directions `IsEdgeDir`, and constructive Minkowski–Weyl vertex/ray
     representation.
2. **Irredundant Descriptions and Intrinsic Circuits (`Section 2`):**
   - Existence (`exists_minimalDesc`) and facet uniqueness (`every_facet_of_minimalDesc`) for
     minimal descriptions `IsMinimalDesc P S`, representation-independence of circuits
     (`isCircuit_iff_of_isMinimalDesc`), intrinsic `IsPolyCircuit P`, and facet-inclusion
     monotonicity (`isPolyCircuit_mono_facets`).
3. **Structural Inheritance Tools (`Section 3`):**
   - Product decomposition (`prop1_circuits_prod`, `prop1_polyCircuits_prod`, Proposition 1),
     edge-direction inheritance (`lemma1_edgeDir_inherited`, Lemma 1), and affine-isomorphism
     invariance (`lemma2_affIso_circuits`, Lemma 2).

All statements and proofs are exact over `ℚ` and `ℤ` with no real-analysis or measure-theory
dependencies.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.BB23PolyhedralCircuitsCore

open PNP.RationalPolyhedronBitSizeCore

/-! ## Section 1: Linear Systems, Faces, Facets, Circuits, and Basic Solutions -/

section LinearSystems

/-- Helper: row dot product of `Matrix.of f` equals `f r ⬝ᵥ x`. -/
private theorem of_row_dot {m n : ℕ} (f : Fin m → Fin n → ℚ) (r : Fin m) (x : Fin n → ℚ) :
    (Matrix.of f) r ⬝ᵥ x = f r ⬝ᵥ x := by
  simp [dotProduct]

/-- Helper: transpose dot-product identity `(Mᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (M *ᵥ x)`. -/
theorem transpose_mulVec_dotProduct {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (u : Fin m → ℚ) (x : Fin n → ℚ) : (Mᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- A rational linear system `A *ᵥ x = b, B *ᵥ x ≤ d` in `ℚ^n` with `p` equality constraints
and `q` inequality constraints. -/
structure LinSys (p q n : ℕ) where
  -- Equality constraint matrix `A ∈ ℚ^{p × n}`.
  A : Matrix (Fin p) (Fin n) ℚ
  -- Equality right-hand side `b ∈ ℚ^p`.
  b : Fin p → ℚ
  -- Inequality constraint matrix `B ∈ ℚ^{q × n}`.
  B : Matrix (Fin q) (Fin n) ℚ
  -- Inequality right-hand side `d ∈ ℚ^q`.
  d : Fin q → ℚ

/-- The feasible polyhedron `{x ∈ ℚ^n | A *ᵥ x = b ∧ B *ᵥ x ≤ d}` defined by a linear system. -/
def LinSys.poly {p q n : ℕ} (S : LinSys p q n) : Set (Fin n → ℚ) :=
  {x | S.A *ᵥ x = S.b ∧ ∀ i : Fin q, (S.B *ᵥ x) i ≤ S.d i}

/-- The recession cone `{y ∈ ℚ^n | A *ᵥ y = 0 ∧ B *ᵥ y ≤ 0}` of a linear system. -/
def LinSys.recCone {p q n : ℕ} (S : LinSys p q n) : Set (Fin n → ℚ) :=
  {y | S.A *ᵥ y = 0 ∧ ∀ i : Fin q, (S.B *ᵥ y) i ≤ 0}

/-- Stacked inequality rows `A, -A, B` representing `S.poly` in pure inequality form. -/
def LinSys.stackedRow {p q n : ℕ} (S : LinSys p q n) (r : Fin (p + p + q)) : Fin n → ℚ :=
  if h1 : r.val < p then S.A ⟨r.val, h1⟩
  else if h2 : r.val < p + p then -S.A ⟨r.val - p, by omega⟩
  else S.B ⟨r.val - (p + p), by omega⟩

/-- Stacked inequality matrix `A, -A, B` representing `S.poly` in pure inequality form. -/
def LinSys.stackedMatrix {p q n : ℕ} (S : LinSys p q n) : Matrix (Fin (p + p + q)) (Fin n) ℚ :=
  Matrix.of S.stackedRow

/-- Stacked inequality right-hand side `b, -b, d` representing `S.poly` in pure inequality form. -/
def LinSys.stackedRhs {p q n : ℕ} (S : LinSys p q n) : Fin (p + p + q) → ℚ :=
  fun r =>
    if h1 : r.val < p then S.b ⟨r.val, h1⟩ else if h2 : r.val < p + p then -S.b ⟨r.val - p, by omega⟩
    else S.d ⟨r.val - (p + p), by omega⟩

/-- The polyhedron `S.poly` equals `{x | S.stackedMatrix *ᵥ x ≤ S.stackedRhs}`. -/
theorem LinSys.poly_eq_stacked {p q n : ℕ} (S : LinSys p q n) :
    S.poly = {x | S.stackedMatrix *ᵥ x ≤ S.stackedRhs} := by
  ext x
  simp only [LinSys.poly, Set.mem_ofPred_eq, Pi.le_def]
  constructor
  · rintro ⟨hA, hB⟩ r
    change S.stackedMatrix r ⬝ᵥ x ≤ S.stackedRhs r
    rw [LinSys.stackedMatrix, of_row_dot]
    simp only [LinSys.stackedRow, LinSys.stackedRhs]
    split_ifs with h1 h2
    · exact le_of_eq (congrFun hA ⟨r.val, h1⟩)
    · rw [neg_dotProduct]; exact le_of_eq (congrArg Neg.neg (congrFun hA ⟨r.val - p, by omega⟩))
    · exact hB ⟨r.val - (p + p), by omega⟩
  · intro h
    refine ⟨funext fun i => ?_, fun j => ?_⟩
    · have h1 := h ⟨i.val, by omega⟩
      have h2 := h ⟨p + i.val, by omega⟩
      change S.stackedMatrix ⟨i.val, by omega⟩ ⬝ᵥ x ≤ S.stackedRhs ⟨i.val, by omega⟩ at h1
      change S.stackedMatrix ⟨p + i.val, by omega⟩ ⬝ᵥ x ≤ S.stackedRhs ⟨p + i.val, by omega⟩ at h2
      rw [LinSys.stackedMatrix, of_row_dot] at h1 h2
      simp only [LinSys.stackedRow, LinSys.stackedRhs, i.isLt, ↓reduceDIte] at h1
      have hnot : ¬ (p + i.val < p) := by omega
      have hlt2 : p + i.val < p + p := by omega
      simp only [LinSys.stackedRow, LinSys.stackedRhs, hnot, ↓reduceDIte, hlt2] at h2
      have hsub : (⟨p + i.val - p, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      rw [hsub, neg_dotProduct] at h2
      change (S.A *ᵥ x) i = S.b i
      change (S.A *ᵥ x) i ≤ S.b i at h1
      change -(S.A *ᵥ x) i ≤ -S.b i at h2
      linarith
    · have hj := h ⟨p + p + j.val, by omega⟩
      change S.stackedMatrix ⟨p + p + j.val, by omega⟩ ⬝ᵥ x ≤ S.stackedRhs ⟨p + p + j.val, by omega⟩ at hj
      rw [LinSys.stackedMatrix, of_row_dot] at hj
      have hnot1 : ¬ (p + p + j.val < p) := by omega
      have hnot2 : ¬ (p + p + j.val < p + p) := by omega
      simp only [LinSys.stackedRow, LinSys.stackedRhs, hnot1, hnot2, ↓reduceDIte] at hj
      have hsub : (⟨p + p + j.val - (p + p), by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
      rw [hsub] at hj
      exact hj

/-- Every `S.poly` is a rational polyhedron in the sense of `PNP.RationalPolyhedronBitSizeCore`. -/
theorem LinSys.isRationalPolyhedron {p q n : ℕ} (S : LinSys p q n) :
    IsRationalPolyhedron S.poly :=
  ⟨p + p + q, S.stackedMatrix, S.stackedRhs, S.poly_eq_stacked⟩

/-- Every rational polyhedron is represented by a `LinSys 0 m n`. -/
theorem exists_linSys_of_isRationalPolyhedron {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) : ∃ (p q : ℕ) (S : LinSys p q n), S.poly = P := by
  rcases hP with ⟨m, A, b, rfl⟩
  refine ⟨0, m, ⟨0, 0, A, b⟩, ?_⟩
  ext x
  simp [LinSys.poly, Pi.le_def]

/-- `S.poly` is convex over `ℚ`. -/
theorem LinSys.poly_convex {p q n : ℕ} (S : LinSys p q n) : Convex ℚ S.poly := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun i => ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx.1, hy.1]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * S.b j + b * S.b j = (a + b) * S.b j := by ring
      _ = S.b j := by rw [hab, one_mul]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 i) hb
    calc a * (S.B *ᵥ x) i + b * (S.B *ᵥ y) i ≤ a * S.d i + b * S.d i := add_le_add h1 h2
      _ = (a + b) * S.d i := by ring
      _ = S.d i := by rw [hab, one_mul]

/-- Affine Farkas' Lemma specialized to `LinSys p q n`. -/
theorem linSys_farkas_affine_iff {p q n : ℕ} (S : LinSys p q n) (hne : S.poly.Nonempty)
    (c : Fin n → ℚ) (δ : ℚ) : (∀ x ∈ S.poly, c ⬝ᵥ x ≤ δ) ↔
      ∃ (u : Fin p → ℚ) (y : Fin q → ℚ),
        (∀ i, 0 ≤ y i) ∧ S.Aᵀ *ᵥ u + S.Bᵀ *ᵥ y = c ∧ u ⬝ᵥ S.b + y ⬝ᵥ S.d ≤ δ := by
  have hne_st : ∃ x0 : Fin n → ℚ, S.stackedMatrix *ᵥ x0 ≤ S.stackedRhs := by
    rcases hne with ⟨x0, hx0⟩
    rw [S.poly_eq_stacked] at hx0
    exact ⟨x0, hx0⟩
  have hiff := farkas_affine_iff S.stackedMatrix S.stackedRhs c δ hne_st
  have hmem : ∀ x, x ∈ S.poly ↔ S.stackedMatrix *ᵥ x ≤ S.stackedRhs := fun x => by rw [S.poly_eq_stacked]; rfl
  simp only [← hmem] at hiff
  constructor
  · intro himp
    obtain ⟨w, hw_nn, hMw, hwb⟩ := hiff.mp himp
    let u : Fin p → ℚ := fun i => w ⟨i.val, by omega⟩ - w ⟨p + i.val, by omega⟩
    let y : Fin q → ℚ := fun j => w ⟨p + p + j.val, by omega⟩
    refine ⟨u, y, fun j => hw_nn _, ?_, ?_⟩
    · ext k
      have hk := congrFun hMw k
      rw [← hk]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hsplit : (∑ r : Fin (p + p + q), S.stackedMatrix r k * w r) =
          (∑ i : Fin p, S.A i k * w ⟨i.val, by omega⟩) +
          (∑ i : Fin p, (-S.A i k) * w ⟨p + i.val, by omega⟩) +
          (∑ j : Fin q, S.B j k * w ⟨p + p + j.val, by omega⟩) := by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hfin : (Fin.castAdd q (Fin.castAdd p i) : Fin (p + p + q)) = ⟨i.val, by omega⟩ := Fin.ext rfl
            rw [hfin]
            change S.stackedMatrix ⟨i.val, by omega⟩ k * w ⟨i.val, by omega⟩ = S.A i k * w ⟨i.val, by omega⟩
            simp only [LinSys.stackedMatrix, LinSys.stackedRow, Matrix.of_apply, i.isLt, ↓reduceDIte]
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hfin : (Fin.castAdd q (Fin.natAdd p i) : Fin (p + p + q)) = ⟨p + i.val, by omega⟩ := Fin.ext rfl
            rw [hfin]
            change S.stackedMatrix ⟨p + i.val, by omega⟩ k * w ⟨p + i.val, by omega⟩ =
              (-S.A i k) * w ⟨p + i.val, by omega⟩
            have hnot : ¬ (p + i.val < p) := by omega
            have hlt2 : p + i.val < p + p := by omega
            simp only [LinSys.stackedMatrix, LinSys.stackedRow, Matrix.of_apply, hnot, ↓reduceDIte, hlt2]
            have hsub : (⟨p + i.val - p, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
            rw [hsub]
            exact congrArg (· * w ⟨p + i.val, by omega⟩) (Pi.neg_apply (S.A i) k)
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hfin : (Fin.natAdd (p + p) j : Fin (p + p + q)) = ⟨p + p + j.val, by omega⟩ := Fin.ext rfl
          rw [hfin]
          change S.stackedMatrix ⟨p + p + j.val, by omega⟩ k * w ⟨p + p + j.val, by omega⟩ =
            S.B j k * w ⟨p + p + j.val, by omega⟩
          have hnot1 : ¬ (p + p + j.val < p) := by omega
          have hnot2 : ¬ (p + p + j.val < p + p) := by omega
          simp only [LinSys.stackedMatrix, LinSys.stackedRow, Matrix.of_apply, hnot1, hnot2, ↓reduceDIte]
          have hsub : (⟨p + p + j.val - (p + p), by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
          rw [hsub]
      rw [hsplit]
      have hu_eq : ∑ i : Fin p, S.A i k * u i =
          (∑ i : Fin p, S.A i k * w ⟨i.val, by omega⟩) +
          (∑ i : Fin p, (-S.A i k) * w ⟨p + i.val, by omega⟩) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [u]; ring
      rw [hu_eq]
    · have hdot_eq : w ⬝ᵥ S.stackedRhs = u ⬝ᵥ S.b + y ⬝ᵥ S.d := by
        simp only [dotProduct]
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        have h1 : ∑ i : Fin p, w (Fin.castAdd q (Fin.castAdd p i)) *
            S.stackedRhs (Fin.castAdd q (Fin.castAdd p i)) =
            ∑ i : Fin p, w ⟨i.val, by omega⟩ * S.b i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [LinSys.stackedRhs, Fin.val_castAdd, i.isLt, ↓reduceDIte]; rfl
        have h2 : ∑ i : Fin p, w (Fin.castAdd q (Fin.natAdd p i)) *
            S.stackedRhs (Fin.castAdd q (Fin.natAdd p i)) =
            ∑ i : Fin p, w ⟨p + i.val, by omega⟩ * (-S.b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnot : ¬ (p + i.val < p) := by omega
          have hlt2 : p + i.val < p + p := by omega
          simp only [LinSys.stackedRhs, Fin.val_castAdd, Fin.val_natAdd, hnot, ↓reduceDIte, hlt2]
          have hsub : (⟨p + i.val - p, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
          rw [hsub]; rfl
        have h3 : ∑ j : Fin q, w (Fin.natAdd (p + p) j) *
            S.stackedRhs (Fin.natAdd (p + p) j) =
            ∑ j : Fin q, y j * S.d j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hnot1 : ¬ (p + p + j.val < p) := by omega
          have hnot2 : ¬ (p + p + j.val < p + p) := by omega
          simp only [LinSys.stackedRhs, Fin.val_natAdd, hnot1, hnot2, ↓reduceDIte]
          have hsub : (⟨p + p + j.val - (p + p), by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
          rw [hsub]; rfl
        rw [h1, h2, h3]
        have hu_dot : ∑ i : Fin p, u i * S.b i =
            (∑ i : Fin p, w ⟨i.val, by omega⟩ * S.b i) +
            (∑ i : Fin p, w ⟨p + i.val, by omega⟩ * (-S.b i)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp [u]; ring
        rw [hu_dot]
      linarith
  · rintro ⟨u, y, hy, rfl, hud⟩ x hx
    rw [add_dotProduct, transpose_mulVec_dotProduct, transpose_mulVec_dotProduct, hx.1]
    have hyB : y ⬝ᵥ (S.B *ᵥ x) ≤ y ⬝ᵥ S.d := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx.2 j) (hy j)
    linarith

/-- Support `{i ∈ Fin q | z i ≠ 0}` of a rational vector `z : Fin q → ℚ`. -/
def supp {q : ℕ} (z : Fin q → ℚ) : Finset (Fin q) := Finset.univ.filter fun i => z i ≠ 0

/-- Membership in `supp z`. -/
@[simp]
theorem mem_supp_iff {q : ℕ} {z : Fin q → ℚ} {i : Fin q} : i ∈ supp z ↔ z i ≠ 0 := by simp [supp]

/-- Scaling by a nonzero rational preserves `supp`. -/
theorem supp_smul {q : ℕ} {c : ℚ} (hc : c ≠ 0) (z : Fin q → ℚ) : supp (c • z) = supp z := by
  ext i
  simp [supp, hc]

/-- A linear system `S` is pointed if its lineality space `ker(A) ∩ ker(B)` is trivial. -/
def IsPointed {p q n : ℕ} (S : LinSys p q n) : Prop := ∀ y : Fin n → ℚ, S.A *ᵥ y = 0 → S.B *ᵥ y = 0 → y = 0

/-- Intrinsic recession cone of a set `P ⊆ ℚ^n`. -/
def recSet {n : ℕ} (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) := {y | ∀ x ∈ P, ∀ t : ℚ, 0 ≤ t → x + t • y ∈ P}

/-- For nonempty `S.poly`, the intrinsic recession cone `recSet S.poly` equals `S.recCone`. -/
theorem LinSys.recSet_eq_recCone {p q n : ℕ} (S : LinSys p q n) (hne : S.poly.Nonempty) :
    recSet S.poly = S.recCone := by
  ext y
  constructor
  · intro hy
    rcases hne with ⟨x0, hx0⟩
    refine ⟨?_, fun j => ?_⟩
    · have h1 := hy x0 hx0 1 (by norm_num)
      have heq : S.A *ᵥ y = S.A *ᵥ (x0 + (1 : ℚ) • y) - S.A *ᵥ x0 := by rw [Matrix.mulVec_add, one_smul]; ring
      rw [heq, h1.1, hx0.1, sub_self]
    · by_contra hpos
      push Not at hpos
      let t : ℚ := (S.d j - (S.B *ᵥ x0) j + 1) / (S.B *ᵥ y) j
      have ht_nn : 0 ≤ t := div_nonneg (by linarith [hx0.2 j]) (le_of_lt hpos)
      have hmem := (hy x0 hx0 t ht_nn).2 j
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmem
      have hmul : t * (S.B *ᵥ y) j = S.d j - (S.B *ᵥ x0) j + 1 := div_mul_cancel₀ _ (ne_of_gt hpos)
      linarith
  · intro hy x hx t ht
    refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.1, hy.1, smul_zero, add_zero], fun j => ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx.2 j
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht (hy.2 j)
    linarith

/-- A set `P ⊆ ℚ^n` is bounded if all coordinates are uniformly bounded in absolute value. -/
def IsBounded {n : ℕ} (P : Set (Fin n → ℚ)) : Prop := ∃ M : ℚ, ∀ x ∈ P, ∀ i : Fin n, |x i| ≤ M

/-- A nonempty polyhedron `S.poly` is bounded if and only if its recession cone is `{0}`. -/
theorem LinSys.isBounded_iff_recCone_eq_zero {p q n : ℕ} (S : LinSys p q n)
    (hne : S.poly.Nonempty) : IsBounded S.poly ↔ S.recCone = {0} := by
  constructor
  · rintro ⟨M, hM⟩
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hy0
      have hex_i : ∃ i : Fin n, y i ≠ 0 := by by_contra hall; push Not at hall; exact hy0 (funext hall)
      rcases hex_i with ⟨i, hi⟩
      rcases hne with ⟨x0, hx0⟩
      have hrec : y ∈ recSet S.poly := by
        rw [S.recSet_eq_recCone ⟨x0, hx0⟩]
        exact hy
      let t : ℚ := (M + |x0 i| + 1) / |y i|
      have hM0 : 0 ≤ M := le_trans (abs_nonneg (x0 i)) (hM x0 hx0 i)
      have ht_nn : 0 ≤ t := div_nonneg (by positivity) (abs_nonneg _)
      have hmem := hM (x0 + t • y) (hrec x0 hx0 t ht_nn) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmem
      have habs : t * |y i| = |t * y i| := by rw [abs_mul, abs_of_nonneg ht_nn]
      have htri : t * |y i| - |x0 i| ≤ |x0 i + t * y i| := by
        have := abs_add_le (x0 i + t * y i) (-x0 i)
        simp only [add_neg_cancel_comm, abs_neg] at this
        linarith
      have hval : t * |y i| = M + |x0 i| + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hi)
      linarith
    · rintro rfl; exact ⟨by simp, fun _ => by simp⟩
  · intro hrec0
    rcases Nat.eq_zero_or_pos (p + p + q) with hm0 | hmpos
    · have hn0 : n = 0 := by
        by_contra hn_pos
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn_pos
        let e0 : Fin n → ℚ := Pi.single ⟨0, hnpos⟩ 1
        have he0_mem : e0 ∈ S.recCone := by
          refine ⟨funext fun i => ?_, fun j => ?_⟩
          · exact absurd (Nat.lt_of_lt_of_le i.isLt (by omega)) (Nat.not_lt_zero _)
          · exact absurd (Nat.lt_of_lt_of_le j.isLt (by omega)) (Nat.not_lt_zero _)
        rw [hrec0] at he0_mem
        have h1 : e0 ⟨0, hnpos⟩ = 0 := congrFun he0_mem ⟨0, hnpos⟩
        simp [e0] at h1
      subst hn0
      exact ⟨0, fun _ _ i => i.elim0⟩
    · let φ : ℕ := max n (Finset.univ.sup fun r : Fin (p + p + q) =>
        ineqBitSize (S.stackedMatrix r) (S.stackedRhs r))
      have hφ : ∀ r, ineqBitSize (S.stackedMatrix r) (S.stackedRhs r) ≤ φ := fun r =>
        le_trans (Finset.le_sup (f := fun j => ineqBitSize (S.stackedMatrix j) (S.stackedRhs j))
          (Finset.mem_univ r)) (le_max_right _ _)
      obtain ⟨k, l, x, y, hEq, hx_bnd, _, _⟩ :=
        polyhedron_hrep_to_vrep_bounded hmpos S.stackedMatrix S.stackedRhs φ hφ
      rw [← S.poly_eq_stacked] at hEq
      have hy_zero : ∀ j : Fin l, intVecToRat (y j) = 0 := by
        intro j
        have hrec_mem : intVecToRat (y j) ∈ S.recCone := by
          rw [← S.recSet_eq_recCone hne]
          intro z hz t ht
          rw [hEq] at hz ⊢
          rcases hz with ⟨xv, hxv, yv, hyv, rfl⟩
          refine ⟨xv, hxv, yv + t • intVecToRat (y j), Submodule.add_mem _ hyv ?_, ?_⟩
          · exact PointedCone.smul_mem _ ht (PointedCone.subset_hull ⟨j, rfl⟩)
          · module
        rw [hrec0] at hrec_mem
        exact hrec_mem
      have hP_conv : S.poly = convexHull ℚ (Set.range x) := by
        rw [hEq]
        ext z
        constructor
        · rintro ⟨xv, hxv, yv, hyv, rfl⟩
          have hyv0 : yv = 0 := by
            change yv ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) at hyv
            rw [PointedCone.mem_hull_set] at hyv
            rcases hyv with ⟨fc, hsupp, _, rfl⟩
            rw [Finsupp.sum]
            refine Finset.sum_eq_zero fun u hu => ?_
            rcases hsupp hu with ⟨j, rfl⟩
            change fc (intVecToRat (y j)) • intVecToRat (y j) = 0
            rw [hy_zero j, smul_zero]
          simpa [hyv0] using hxv
        · intro hz; exact ⟨z, hz, 0, Submodule.zero_mem _, add_zero z⟩
      let B : ℕ := 2 ^ (n * (φ - 2 * n - 2))
      refine ⟨(B : ℚ), fun z hz c => ?_⟩
      rw [hP_conv, convexHull_range_eq_exists_affineCombination] at hz
      rcases hz with ⟨s, μ, hμ_nn, hμ_sum, rfl⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hx_le : ∀ i : Fin k, |x i c| ≤ (B : ℚ) := by
        intro i
        rcases hx_bnd i c with ⟨num, den, hden, _, hnum, hxeq⟩
        rw [hxeq, abs_div]
        have h1 : |(num : ℚ)| ≤ (B : ℚ) := by
          have hnum_q : ((num.natAbs : ℕ) : ℚ) ≤ (B : ℚ) := by exact_mod_cast hnum
          have habs_num : |(num : ℚ)| = ((num.natAbs : ℕ) : ℚ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [habs_num]
          exact hnum_q
        have h2 : (1 : ℚ) ≤ |(den : ℚ)| := by
          have : (1 : ℕ) ≤ den := hden
          rw [abs_of_nonneg (Nat.cast_nonneg den)]
          exact_mod_cast this
        calc |(num : ℚ)| / |(den : ℚ)| ≤ (B : ℚ) / 1 :=
              div_le_div₀ (Nat.cast_nonneg B) h1 (by positivity) h2
          _ = (B : ℚ) := div_one _
      calc |∑ i ∈ s, μ i * x i c|
          ≤ ∑ i ∈ s, |μ i * x i c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s, μ i * |x i c| := Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hμ_nn i hi)]
        _ ≤ ∑ i ∈ s, μ i * (B : ℚ) := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx_le i) (hμ_nn i hi)
        _ = (∑ i ∈ s, μ i) * (B : ℚ) := (Finset.sum_mul _ _ _).symm
        _ = (B : ℚ) := by rw [hμ_sum, one_mul]

/-- If `S.poly` is bounded and nonempty, then `S` is pointed. -/
theorem LinSys.isPointed_of_isBounded {p q n : ℕ} (S : LinSys p q n) (hne : S.poly.Nonempty)
    (hbnd : IsBounded S.poly) : IsPointed S := by
  intro y hyA hyB
  have hrec0 := (S.isBounded_iff_recCone_eq_zero hne).mp hbnd
  have hmem : y ∈ S.recCone := ⟨hyA, fun i => le_of_eq (congrFun hyB i)⟩
  rw [hrec0] at hmem
  exact hmem

/-- Direction space `span {x - y | x ∈ P, y ∈ P}` of the affine hull of `P ⊆ ℚ^n`. -/
def affDir {n : ℕ} (P : Set (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ {v | ∃ x ∈ P, ∃ y ∈ P, v = x - y}

/-- Affine dimension `finrank (affDir P)` of a nonempty set `P ⊆ ℚ^n`. -/
noncomputable def affDim {n : ℕ} (P : Set (Fin n → ℚ)) : ℕ := Module.finrank ℚ (affDir P)

/-- Monotonicity of `affDir` under subset inclusion. -/
theorem affDir_mono {n : ℕ} {P Q : Set (Fin n → ℚ)} (h : P ⊆ Q) : affDir P ≤ affDir Q :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, eq⟩ => ⟨x, h hx, y, h hy, eq⟩

/-- Monotonicity of `affDim` under subset inclusion. -/
theorem affDim_mono {n : ℕ} {P Q : Set (Fin n → ℚ)} (h : P ⊆ Q) : affDim P ≤ affDim Q :=
  Submodule.finrank_mono (affDir_mono h)

/-- `affDim P ≤ n` for any `P ⊆ ℚ^n`. -/
theorem affDim_le {n : ℕ} (P : Set (Fin n → ℚ)) : affDim P ≤ n := by
  simpa [affDim] using Submodule.finrank_le (affDir P)

/-- `affDir` is preserved by translation. -/
theorem affDir_image_add {n : ℕ} (P : Set (Fin n → ℚ)) (t₀ : Fin n → ℚ) :
    affDir ((fun x => x + t₀) '' P) = affDir P := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨x, hx, y, hy, by module⟩
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, y, hy, rfl⟩; exact Submodule.subset_span ⟨x + t₀, ⟨x, hx, rfl⟩, y + t₀, ⟨y, hy, rfl⟩, by module⟩

/-- `affDir` of an affine image equals the linear map image of `affDir`. -/
theorem affDir_image_affine {m n : ℕ} (Q : Set (Fin m → ℚ))
    (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (t₀ : Fin n → ℚ) :
    affDir ((fun x => π x + t₀) '' Q) = Submodule.map π (affDir Q) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; refine ⟨x - y, Submodule.subset_span ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_sub]; module
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, y, hy, rfl⟩; change π (x - y) ∈ affDir _
    rw [map_sub]
    exact Submodule.subset_span ⟨π x + t₀, ⟨x, hx, rfl⟩, π y + t₀, ⟨y, hy, rfl⟩, by module⟩

/-- `affDim` does not increase under affine maps. -/
theorem affDim_image_affine_le {m n : ℕ} (Q : Set (Fin m → ℚ))
    (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (t₀ : Fin n → ℚ) : affDim ((fun x => π x + t₀) '' Q) ≤ affDim Q := by
  unfold affDim
  rw [affDir_image_affine]
  exact Submodule.finrank_map_le π (affDir Q)

/-- `affDim` is preserved when `π` is injective on `affDir Q`. -/
theorem affDim_image_affine_eq_of_inj {m n : ℕ} (Q : Set (Fin m → ℚ))
    (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (t₀ : Fin n → ℚ) (hinj : ∀ v ∈ affDir Q, π v = 0 → v = 0) :
    affDim ((fun x => π x + t₀) '' Q) = affDim Q := by
  unfold affDim
  rw [affDir_image_affine]
  let f : affDir Q →ₗ[ℚ] (Fin n → ℚ) := π.comp (affDir Q).subtype
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hinj (a.1 - b.1) ((affDir Q).sub_mem a.2 b.2)
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  have hrange : LinearMap.range f = Submodule.map π (affDir Q) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hfinj]

/-- For any `S : LinSys p q n`, `affDir S.poly ≤ ker S.A.mulVecLin`. -/
theorem LinSys.affDir_le_ker {p q n : ℕ} (S : LinSys p q n) :
    affDir S.poly ≤ LinearMap.ker S.A.mulVecLin := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨x, hx, y, hy, rfl⟩
  change S.A *ᵥ (x - y) = 0
  rw [Matrix.mulVec_sub, hx.1, hy.1, sub_self]

/-- Helper: small bidirectional perturbation `x ± ε • y ∈ S.poly` when `y ∈ ker A` vanishes on
all tight inequalities at `x ∈ S.poly`. -/
private theorem exists_eps_pm_mem {p q n : ℕ} (S : LinSys p q n) {x : Fin n → ℚ} (hx : x ∈ S.poly)
    {y : Fin n → ℚ} (hyA : S.A *ᵥ y = 0)
    (hyB : ∀ i : Fin q, (S.B *ᵥ x) i = S.d i → (S.B *ᵥ y) i = 0) :
    ∃ ε : ℚ, 0 < ε ∧ x + ε • y ∈ S.poly ∧ x - ε • y ∈ S.poly := by
  let strictRows := Finset.univ.filter fun i : Fin q => (S.B *ᵥ x) i < S.d i
  let ε : ℚ :=
    if h : strictRows.Nonempty then strictRows.inf' h fun i => (S.d i - (S.B *ᵥ x) i) / (|(S.B *ᵥ y) i| + 1)
    else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro i hi
      have hlt : (S.B *ᵥ x) i < S.d i := (Finset.mem_filter.mp hi).2
      have hden : 0 < |(S.B *ᵥ y) i| + 1 := by positivity
      exact div_pos (sub_pos.mpr hlt) hden
    · norm_num
  have hmem_pm : ∀ s : ℚ, s = 1 ∨ s = -1 → x + (s * ε) • y ∈ S.poly := by
    intro s hs
    refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.1, hyA, smul_zero, add_zero], fun i => ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le (hx.2 i) with hlt | heq
    · have hi_mem : i ∈ strictRows := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hne_s : strictRows.Nonempty := ⟨i, hi_mem⟩
      have hε_eq : ε = strictRows.inf' hne_s fun j =>
          (S.d j - (S.B *ᵥ x) j) / (|(S.B *ᵥ y) j| + 1) := by simp [ε, hne_s]
      have hε_le := hε_eq ▸ Finset.inf'_le (fun j => (S.d j - (S.B *ᵥ x) j) / (|(S.B *ᵥ y) j| + 1)) hi_mem
      have hden : 0 < |(S.B *ᵥ y) i| + 1 := by positivity
      have hmul : ε * (|(S.B *ᵥ y) i| + 1) ≤ S.d i - (S.B *ᵥ x) i := by
        have := mul_le_mul_of_nonneg_right hε_le (le_of_lt hden)
        rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
      have hs_abs : s * (S.B *ᵥ y) i ≤ |(S.B *ᵥ y) i| + 1 := by
        rcases hs with rfl | rfl
        · linarith [le_abs_self ((S.B *ᵥ y) i)]
        · linarith [neg_le_abs ((S.B *ᵥ y) i)]
      have hbound : s * ε * (S.B *ᵥ y) i ≤ ε * (|(S.B *ᵥ y) i| + 1) := by
        calc s * ε * (S.B *ᵥ y) i = ε * (s * (S.B *ᵥ y) i) := by ring
          _ ≤ ε * (|(S.B *ᵥ y) i| + 1) := mul_le_mul_of_nonneg_left hs_abs (le_of_lt hε_pos)
      linarith
    · rw [hyB i heq, mul_zero, add_zero, heq]
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · simpa using hmem_pm 1 (Or.inl rfl)
  · have hm := hmem_pm (-1) (Or.inr rfl)
    have heq : x + (-1 * ε) • y = x - ε • y := by module
    rwa [heq] at hm

/-- Helper: small bidirectional perturbation `r ± ε • y ∈ S.recCone` when `y ∈ ker A` vanishes on
all tight cone inequalities at `r ∈ S.recCone`. -/
private theorem exists_eps_cone_pm_mem {p q n : ℕ} (S : LinSys p q n) {r : Fin n → ℚ}
    (hr : r ∈ S.recCone) {y : Fin n → ℚ} (hyA : S.A *ᵥ y = 0)
    (hyB : ∀ i : Fin q, (S.B *ᵥ r) i = 0 → (S.B *ᵥ y) i = 0) :
    ∃ ε : ℚ, 0 < ε ∧ r + ε • y ∈ S.recCone ∧ r - ε • y ∈ S.recCone := by
  let S0 : LinSys p q n := ⟨S.A, 0, S.B, 0⟩
  have hr0 : r ∈ S0.poly := hr
  have hyB0 : ∀ i : Fin q, (S0.B *ᵥ r) i = S0.d i → (S0.B *ᵥ y) i = 0 := fun i hi => hyB i hi
  exact exists_eps_pm_mem S0 hr0 hyA hyB0

/-- Helper: if `y ∈ ker A` and `S.B *ᵥ y ≠ 0`, then either `y` or `-y` has a strictly positive
entry in `S.B *ᵥ ·`. -/
private theorem exists_pos_sign_B {p q n : ℕ} (S : LinSys p q n) {y0 : Fin n → ℚ}
    (hBne : S.B *ᵥ y0 ≠ 0) : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∃ j : Fin q, 0 < (S.B *ᵥ (s • y0)) j := by
  by_cases hp : ∃ j : Fin q, 0 < (S.B *ᵥ y0) j
  · exact ⟨1, Or.inl rfl, by simpa using hp⟩
  · push Not at hp
    have hneg : ∃ j : Fin q, 0 < (S.B *ᵥ ((-1 : ℚ) • y0)) j := by
      by_contra hno
      push Not at hno
      apply hBne
      ext j
      change (S.B *ᵥ y0) j = 0
      have h1 := hp j
      have h2 := hno j
      change (S.B *ᵥ ((-1 : ℚ) • y0)) j ≤ 0 at h2
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
      change (S.B *ᵥ y0) j ≤ 0 at h1
      linarith
    exact ⟨-1, Or.inr rfl, hneg⟩

/-- Helper: shooting along `y` from `x ∈ S.poly` when `y ∈ ker A` vanishes on tight rows of `x`
and `(S.B *ᵥ y) j0 > 0` strictly increases the tight inequality set. -/
private theorem step_to_tighter_point {p q n : ℕ} (S : LinSys p q n) {x : Fin n → ℚ}
    (hx : x ∈ S.poly) {y : Fin n → ℚ} (hyA : S.A *ᵥ y = 0)
    (hyB : ∀ i : Fin q, (S.B *ᵥ x) i = S.d i → (S.B *ᵥ y) i = 0)
    {j0 : Fin q} (hj0 : 0 < (S.B *ᵥ y) j0) : ∃ t : ℚ, 0 ≤ t ∧ x + t • y ∈ S.poly ∧
      (Finset.univ.filter fun i : Fin q => (S.B *ᵥ x) i = S.d i) ⊂
      (Finset.univ.filter fun i : Fin q => (S.B *ᵥ (x + t • y)) i = S.d i) := by
  let posSet := Finset.univ.filter fun j : Fin q => 0 < (S.B *ᵥ y) j
  have hpos_ne : posSet.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩⟩
  let ratio (j : Fin q) : ℚ := (S.d j - (S.B *ᵥ x) j) / (S.B *ᵥ y) j
  obtain ⟨j1, hj1_mem, hj1_min⟩ := Finset.exists_min_image posSet ratio hpos_ne
  have hj1_pos : 0 < (S.B *ᵥ y) j1 := (Finset.mem_filter.mp hj1_mem).2
  let t : ℚ := ratio j1
  have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx.2 j1)) (le_of_lt hj1_pos)
  refine ⟨t, ht_nn, ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.1, hyA, smul_zero, add_zero],
    fun j => ?_⟩, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hdy : 0 < (S.B *ᵥ y) j
    · have hle : t ≤ ratio j := hj1_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdy⟩)
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hdy)
      rw [div_mul_cancel₀ _ (ne_of_gt hdy)] at hmul
      linarith
    · push Not at hdy
      have h1 := hx.2 j
      have h2 := mul_nonpos_of_nonneg_of_nonpos ht_nn hdy
      linarith
  · have hj1_not : (S.B *ᵥ x) j1 ≠ S.d j1 := fun heq => by have := hyB j1 heq; linarith
    have hj1_tight : (S.B *ᵥ (x + t • y)) j1 = S.d j1 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : t * (S.B *ᵥ y) j1 = S.d j1 - (S.B *ᵥ x) j1 := div_mul_cancel₀ _ (ne_of_gt hj1_pos)
      linarith
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hj1_tight⟩, by simp [hj1_not]⟩
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hyB i hi.2, mul_zero, add_zero, hi.2]

/-- If every inequality row of `S.B` is strict at some point of `S.poly`, then
`affDir S.poly = ker S.A.mulVecLin` and there exists a relative interior point `x*` with
`S.B *ᵥ x* < S.d`. -/
theorem LinSys.exists_relInt_and_affDir_eq_ker {p q n : ℕ} (S : LinSys p q n)
    (hne : S.poly.Nonempty) (hstrict : ∀ i : Fin q, ∃ x ∈ S.poly, (S.B *ᵥ x) i < S.d i) :
    (∃ x : Fin n → ℚ, x ∈ S.poly ∧ ∀ i : Fin q, (S.B *ᵥ x) i < S.d i) ∧
    affDir S.poly = LinearMap.ker S.A.mulVecLin := by
  have hrel : ∃ x : Fin n → ℚ, x ∈ S.poly ∧ ∀ i : Fin q, (S.B *ᵥ x) i < S.d i := by
    by_cases hq : q = 0
    · rcases hne with ⟨x0, hx0⟩
      refine ⟨x0, hx0, fun i => ?_⟩
      exfalso; exact absurd i.isLt (by omega)
    · choose xs hxs hxs_lt using hstrict
      let xstar : Fin n → ℚ := (1 / (q : ℚ)) • ∑ i : Fin q, xs i
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      have h1q_pos : (0 : ℚ) < 1 / (q : ℚ) := by positivity
      have hstar_mem : xstar ∈ S.poly := by
        refine ⟨?_, fun j => ?_⟩
        · change S.A *ᵥ ((1 / (q : ℚ)) • ∑ i : Fin q, xs i) = S.b
          rw [Matrix.mulVec_smul]
          change (1 / (q : ℚ)) • S.A.mulVecLin (∑ i : Fin q, xs i) = S.b
          rw [map_sum]
          ext r
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.mulVecLin_apply]
          have hsum_b : ∑ i : Fin q, (S.A *ᵥ xs i) r = (q : ℚ) * S.b r := by
            calc ∑ i : Fin q, (S.A *ᵥ xs i) r = ∑ _i : Fin q, S.b r :=
                  Finset.sum_congr rfl fun i _ => congrFun (hxs i).1 r
              _ = (q : ℚ) * S.b r := by simp [nsmul_eq_mul]
          rw [hsum_b]; field_simp [hq0]
        · change (S.B *ᵥ ((1 / (q : ℚ)) • ∑ i : Fin q, xs i)) j ≤ S.d j
          rw [Matrix.mulVec_smul]
          change ((1 / (q : ℚ)) • S.B.mulVecLin (∑ i : Fin q, xs i)) j ≤ S.d j
          rw [map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          simp_rw [Matrix.mulVecLin_apply]
          have hsum_d : ∑ i : Fin q, (S.B *ᵥ xs i) j ≤ (q : ℚ) * S.d j := by
            calc ∑ i : Fin q, (S.B *ᵥ xs i) j ≤ ∑ _i : Fin q, S.d j :=
                  Finset.sum_le_sum fun i _ => (hxs i).2 j
              _ = (q : ℚ) * S.d j := by simp [nsmul_eq_mul]
          have hmul := mul_le_mul_of_nonneg_left hsum_d (le_of_lt h1q_pos)
          have hcancel : (1 / (q : ℚ)) * ((q : ℚ) * S.d j) = S.d j := by field_simp [hq0]
          linarith
      refine ⟨xstar, hstar_mem, fun j => ?_⟩
      change (S.B *ᵥ ((1 / (q : ℚ)) • ∑ i : Fin q, xs i)) j < S.d j
      rw [Matrix.mulVec_smul]
      change ((1 / (q : ℚ)) • S.B.mulVecLin (∑ i : Fin q, xs i)) j < S.d j
      rw [map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      simp_rw [Matrix.mulVecLin_apply]
      have hsum_lt : ∑ i : Fin q, (S.B *ᵥ xs i) j < (q : ℚ) * S.d j := by
        calc ∑ i : Fin q, (S.B *ᵥ xs i) j
            < ∑ _i : Fin q, S.d j := Finset.sum_lt_sum (fun i _ => (hxs i).2 j) ⟨j, Finset.mem_univ j, hxs_lt j⟩
          _ = (q : ℚ) * S.d j := by simp [nsmul_eq_mul]
      have hmul := mul_lt_mul_of_pos_left hsum_lt h1q_pos
      have hcancel : (1 / (q : ℚ)) * ((q : ℚ) * S.d j) = S.d j := by field_simp [hq0]
      linarith
  refine ⟨hrel, le_antisymm S.affDir_le_ker ?_⟩
  rcases hrel with ⟨xstar, hxstar, hxstar_lt⟩
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  obtain ⟨ε, hε_pos, hx_eps, _⟩ := exists_eps_pm_mem S hxstar hv fun i hi => absurd hi (ne_of_lt (hxstar_lt i))
  have hv_eq : v = ε⁻¹ • ((xstar + ε • v) - xstar) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul]
  rw [hv_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨xstar + ε • v, hx_eps, xstar, hxstar, rfl⟩)

/-- A subset `F ⊆ P` is a face of `P` when it is empty or exposed by a valid inequality
`c ⬝ᵥ x ≤ δ`. -/
def IsFace {n : ℕ} (P F : Set (Fin n → ℚ)) : Prop :=
  F ⊆ P ∧ (F = ∅ ∨ ∃ (c : Fin n → ℚ) (δ : ℚ), (∀ x ∈ P, c ⬝ᵥ x ≤ δ) ∧ F = {x ∈ P | c ⬝ᵥ x = δ})

/-- `P` is a face of itself (via `0 ⬝ᵥ x ≤ 0`). -/
theorem isFace_self {n : ℕ} (P : Set (Fin n → ℚ)) : IsFace P P :=
  ⟨le_rfl, Or.inr ⟨0, 0, fun _ _ => by simp, by ext x; simp⟩⟩

/-- Every face of a face of a rational polyhedron `S.poly` is a face of `S.poly`. -/
theorem isFace_trans {p q n : ℕ} (S : LinSys p q n) {F E : Set (Fin n → ℚ)}
    (hPF : IsFace S.poly F) (hFE : IsFace F E) : IsFace S.poly E := by
  refine ⟨hFE.1.trans hPF.1, ?_⟩
  rcases hFE.2 with rfl | ⟨c2, δ2, hval2, hE⟩
  · exact Or.inl rfl
  rcases hPF.2 with rfl | ⟨c1, δ1, hval1, hF⟩
  · exact Or.inl (Set.subset_empty_iff.mp (hFE.1.trans (by simp)))
  by_cases hE_emp : E = ∅
  · exact Or.inl hE_emp
  have hF_ne : F.Nonempty := by
    rcases Set.nonempty_iff_ne_empty.mpr hE_emp with ⟨x, hx⟩
    exact ⟨x, hFE.1 hx⟩
  let B_F : Matrix (Fin (q + 1)) (Fin n) ℚ := Matrix.of fun r => if h : r.val < q then S.B ⟨r.val, h⟩ else -c1
  let d_F : Fin (q + 1) → ℚ := fun r => if h : r.val < q then S.d ⟨r.val, h⟩ else -δ1
  let S_F : LinSys p (q + 1) n := ⟨S.A, S.b, B_F, d_F⟩
  have hSF_eq : S_F.poly = F := by
    rw [hF]
    ext x
    simp only [LinSys.poly, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hB⟩
      have hxP : x ∈ S.poly := ⟨hA, fun i => by
        have hi := hB ⟨i.val, by omega⟩
        change S_F.B ⟨i.val, by omega⟩ ⬝ᵥ x ≤ S_F.d ⟨i.val, by omega⟩ at hi
        rw [show S_F.B = Matrix.of _ from rfl, of_row_dot] at hi
        dsimp only [S_F, d_F] at hi
        simp only [i.isLt, ↓reduceDIte, Fin.eta] at hi
        exact hi⟩
      have hneg := hB ⟨q, by omega⟩
      change S_F.B ⟨q, by omega⟩ ⬝ᵥ x ≤ S_F.d ⟨q, by omega⟩ at hneg
      rw [show S_F.B = Matrix.of _ from rfl, of_row_dot] at hneg
      have hnot : ¬ (q < q) := by omega
      simp only [hnot, ↓reduceDIte, neg_dotProduct, S_F, d_F] at hneg
      exact ⟨hxP, le_antisymm (hval1 x hxP) (by linarith)⟩
    · rintro ⟨hxP, hcx⟩
      refine ⟨hxP.1, fun r => ?_⟩
      change S_F.B r ⬝ᵥ x ≤ S_F.d r
      rw [show S_F.B = Matrix.of _ from rfl, of_row_dot]
      simp only [S_F, d_F]
      split_ifs with hr
      · exact hxP.2 ⟨r.val, hr⟩
      · rw [neg_dotProduct]; linarith
  have hval2_SF : ∀ x ∈ S_F.poly, c2 ⬝ᵥ x ≤ δ2 := by rwa [hSF_eq]
  obtain ⟨u, y, hy, hABc2, hud⟩ := (linSys_farkas_affine_iff S_F (hSF_eq ▸ hF_ne) c2 δ2).mp hval2_SF
  let μ : ℚ := y ⟨q, by omega⟩
  have hμ_nn : 0 ≤ μ := hy _
  have hdual_ineq : ∀ x ∈ S.poly, c2 ⬝ᵥ x + μ * (c1 ⬝ᵥ x) ≤ δ2 + μ * δ1 := by
    intro x hxP
    have htransA : (S.Aᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ S.b := by rw [transpose_mulVec_dotProduct, hxP.1]
    have hc2_eq : c2 ⬝ᵥ x = (S.Aᵀ *ᵥ u) ⬝ᵥ x + (S_F.Bᵀ *ᵥ y) ⬝ᵥ x := by rw [← hABc2, add_dotProduct]
    have hB_split : (S_F.Bᵀ *ᵥ y) ⬝ᵥ x =
        (∑ i : Fin q, y ⟨i.val, by omega⟩ * (S.B *ᵥ x) i) + μ * (-c1 ⬝ᵥ x) := by
      rw [transpose_mulVec_dotProduct, dotProduct, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        change y i.castSucc * (S_F.B i.castSucc ⬝ᵥ x) = y ⟨i.val, by omega⟩ * (S.B *ᵥ x) i
        rw [show S_F.B = Matrix.of _ from rfl, of_row_dot]
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]; rfl
      · have hnot : ¬ (q < q) := by omega
        change y ⟨q, by omega⟩ * (S_F.B ⟨q, by omega⟩ ⬝ᵥ x) = μ * (-c1 ⬝ᵥ x)
        rw [show S_F.B = Matrix.of _ from rfl, of_row_dot]
        simp only [hnot, ↓reduceDIte, neg_dotProduct, μ]
    have hd_split : y ⬝ᵥ S_F.d = (∑ i : Fin q, y ⟨i.val, by omega⟩ * S.d i) + μ * (-δ1) := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_; simp only [S_F, d_F, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rfl
      · have hnot : ¬ ((Fin.last q).val < q) := by simp
        change y (Fin.last q) * d_F (Fin.last q) = μ * (-δ1)
        simp only [d_F, hnot, ↓reduceDIte]
        rfl
    have hy_sum_le : ∑ i : Fin q, y ⟨i.val, by omega⟩ * (S.B *ᵥ x) i ≤ ∑ i : Fin q, y ⟨i.val, by omega⟩ * S.d i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxP.2 i) (hy _)
    rw [hc2_eq, htransA, hB_split]
    dsimp only [S_F] at hud
    rw [hd_split] at hud
    have hnegc : (-c1) ⬝ᵥ x = -(c1 ⬝ᵥ x) := neg_dotProduct c1 x
    rw [hnegc]
    linarith
  let c : Fin n → ℚ := c2 + (μ + 1) • c1
  let δ : ℚ := δ2 + (μ + 1) * δ1
  refine Or.inr ⟨c, δ, fun x hx => ?_, ?_⟩
  · have h1 := hval1 x hx
    have h2 := hdual_ineq x hx
    simp only [c, δ, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  · ext x
    rw [hE, hF]
    simp only [Set.mem_ofPred_eq, c, δ, add_dotProduct, smul_dotProduct, smul_eq_mul]
    constructor
    · rintro ⟨⟨hxP, rfl⟩, rfl⟩; exact ⟨hxP, by ring⟩
    · rintro ⟨hxP, hsum⟩
      have h1 := hval1 x hxP
      have h2 := hdual_ineq x hxP
      have hcx1 : c1 ⬝ᵥ x = δ1 := by linarith
      refine ⟨⟨hxP, hcx1⟩, ?_⟩
      rw [hcx1] at hsum; linarith

/-- A proper nonempty face `F` of `P` is a facet when `affDim F + 1 = affDim P`. -/
def IsFacet {n : ℕ} (P F : Set (Fin n → ℚ)) : Prop := F.Nonempty ∧ F ⊂ P ∧ IsFace P F ∧ affDim F + 1 = affDim P

/-- Any proper nonempty face `F` of `P` has `affDim F < affDim P`. -/
theorem affDim_lt_of_proper_face {n : ℕ} {P F : Set (Fin n → ℚ)}
    (hF_ne : F.Nonempty) (hF_prop : F ⊂ P) (hF : IsFace P F) : affDim F < affDim P := by
  rcases hF with ⟨_, rfl | ⟨c, δ, hval, hEq⟩⟩
  · exact absurd hF_ne Set.not_nonempty_empty
  have hle : affDir F ≤ affDir P := affDir_mono hF_prop.subset
  have hex : ∃ x1 ∈ P, x1 ∉ F := by
    by_contra hno; push Not at hno; exact hF_prop.ne (Set.Subset.antisymm hF_prop.subset hno)
  rcases hex with ⟨x1, hx1P, hx1F⟩
  rcases hF_ne with ⟨x0, hx0F⟩
  have hx0P : x0 ∈ P := hF_prop.subset hx0F
  have hcx0 : c ⬝ᵥ x0 = δ := (hEq ▸ hx0F).2
  have hcx1 : c ⬝ᵥ x1 < δ := lt_of_le_of_ne (hval x1 hx1P) fun h => hx1F (hEq ▸ ⟨hx1P, h⟩)
  have hnot : x1 - x0 ∉ affDir F := by
    intro hmem
    have hzero : ∀ v ∈ affDir F, c ⬝ᵥ v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, ha, b, hb, rfl⟩
        rw [hEq] at ha hb
        rw [dotProduct_sub, ha.2, hb.2, sub_self]
      | zero => simp
      | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
      | smul _ _ _ ha => rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]
    have := hzero (x1 - x0) hmem
    rw [dotProduct_sub] at this
    linarith
  have hlt : affDir F < affDir P :=
    lt_of_le_of_ne hle fun h => hnot (h ▸ Submodule.subset_span ⟨x1, hx1P, x0, hx0P, rfl⟩)
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- Any nonempty face `{x ∈ P | c ⬝ᵥ x = δ}` whose orthogonal direction subspace in `affDir P`
lies in `affDir F` satisfies `affDim P ≤ affDim F + 1`. -/
theorem affDim_le_face_add_one {n : ℕ} {P : Set (Fin n → ℚ)} (c : Fin n → ℚ) (δ : ℚ)
    (hker : ∀ v ∈ affDir P, c ⬝ᵥ v = 0 → v ∈ affDir {x ∈ P | c ⬝ᵥ x = δ}) :
    affDim P ≤ affDim {x ∈ P | c ⬝ᵥ x = δ} + 1 := by
  let φ : affDir P →ₗ[ℚ] ℚ :=
    { toFun := fun v => c ⬝ᵥ v.1
      map_add' := fun u v => dotProduct_add c u.1 v.1
      map_smul' := fun r u => by simp [dotProduct_smul] }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank ℚ (LinearMap.range φ) ≤ 1 := by
    have h := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_self] at h
  have hker_le : Module.finrank ℚ (LinearMap.ker φ) ≤ affDim {x ∈ P | c ⬝ᵥ x = δ} := by
    have hmap : Submodule.map (affDir P).subtype (LinearMap.ker φ) ≤
        affDir {x ∈ P | c ⬝ᵥ x = δ} := by
      rintro v ⟨⟨v', hv'⟩, hkerv, rfl⟩
      exact hker v' hv' hkerv
    have h1 := Submodule.finrank_map_subtype_eq (affDir P) (LinearMap.ker φ)
    have h2 := Submodule.finrank_mono hmap
    rw [h1] at h2
    exact h2
  unfold affDim at hker_le ⊢
  omega

/-- A point `v ∈ P` is a vertex when `{v}` is a face of `P`. -/
def IsVertex {n : ℕ} (P : Set (Fin n → ℚ)) (v : Fin n → ℚ) : Prop := v ∈ P ∧ IsFace P {v}

/-- A vector `r ≠ 0` is an extreme ray of `P` when it generates an extreme ray of `recSet P`. -/
def IsExtremeRay {n : ℕ} (P : Set (Fin n → ℚ)) (r : Fin n → ℚ) : Prop :=
  r ≠ 0 ∧ r ∈ recSet P ∧
    ∀ y1 ∈ recSet P, ∀ y2 ∈ recSet P, y1 + y2 = r → ∃ a1 a2 : ℚ, 0 ≤ a1 ∧ 0 ≤ a2 ∧ y1 = a1 • r ∧ y2 = a2 • r

/-- Two distinct vertices `u ≠ v` of `P` are adjacent when `convexHull ℚ {u, v}` is a face of `P`. -/
def IsAdjacent {n : ℕ} (P : Set (Fin n → ℚ)) (u v : Fin n → ℚ) : Prop :=
  u ≠ v ∧ IsVertex P u ∧ IsVertex P v ∧ IsFace P (convexHull ℚ {u, v})

/-- A nonzero vector `g` is an edge direction of `P` when it is a nonzero multiple of an
extreme ray of `P` or of the difference `u - v` of adjacent vertices `u, v` of `P`. -/
def IsEdgeDir {n : ℕ} (P : Set (Fin n → ℚ)) (g : Fin n → ℚ) : Prop :=
  g ≠ 0 ∧
    ((∃ r, IsExtremeRay P r ∧ ∃ c : ℚ, c ≠ 0 ∧ g = c • r) ∨
     (∃ u v, IsAdjacent P u v ∧ ∃ c : ℚ, c ≠ 0 ∧ g = c • (u - v)))

/-- Scaling by a nonzero rational preserves `IsEdgeDir P`. -/
theorem isEdgeDir_smul {n : ℕ} {P : Set (Fin n → ℚ)} {g : Fin n → ℚ} {c : ℚ} (hc : c ≠ 0)
    (hg : IsEdgeDir P g) : IsEdgeDir P (c • g) := by
  refine ⟨smul_ne_zero hc hg.1, ?_⟩
  rcases hg.2 with ⟨r, hr, a, ha, rfl⟩ | ⟨u, v, hadj, a, ha, rfl⟩
  · exact Or.inl ⟨r, hr, c * a, mul_ne_zero hc ha, smul_smul c a r⟩
  · exact Or.inr ⟨u, v, hadj, c * a, mul_ne_zero hc ha, smul_smul c a (u - v)⟩

/-- A basic solution of `S` is a point `x ∈ ℚ^n` with `A *ᵥ x = b` such that the active row
submatrix `(A ; B_=)` at `x` has trivial kernel. -/
def IsBasicSol {p q n : ℕ} (S : LinSys p q n) (x : Fin n → ℚ) : Prop :=
  S.A *ᵥ x = S.b ∧
  ∀ y : Fin n → ℚ, S.A *ᵥ y = 0 → (∀ i : Fin q, (S.B *ᵥ x) i = S.d i → (S.B *ᵥ y) i = 0) → y = 0

/-- A circuit of `S` is a nonzero vector `g ∈ ker(A)` such that `supp (B *ᵥ g)` is
inclusion-minimal among `{supp (B *ᵥ y) | y ∈ ker(A) \ {0}}`. -/
def IsCircuit {p q n : ℕ} (S : LinSys p q n) (g : Fin n → ℚ) : Prop :=
  S.A *ᵥ g = 0 ∧ g ≠ 0 ∧
    ∀ y : Fin n → ℚ, S.A *ᵥ y = 0 → y ≠ 0 → supp (S.B *ᵥ y) ⊆ supp (S.B *ᵥ g) → supp (S.B *ᵥ y) = supp (S.B *ᵥ g)

/-- Scaling by a nonzero rational preserves `IsCircuit S`. -/
theorem isCircuit_smul {p q n : ℕ} {S : LinSys p q n} {g : Fin n → ℚ} {c : ℚ} (hc : c ≠ 0)
    (hg : IsCircuit S g) : IsCircuit S (c • g) := by
  refine ⟨by rw [Matrix.mulVec_smul, hg.1, smul_zero], smul_ne_zero hc hg.2.1, ?_⟩
  intro y hyA hy0 hsub
  rw [Matrix.mulVec_smul, supp_smul hc] at hsub ⊢
  exact hg.2.2 y hyA hy0 hsub

/-- When `S` is not pointed, `C(S) = (ker A ∩ ker B) \ {0}`. -/
theorem isCircuit_nonpointed_iff {p q n : ℕ} (S : LinSys p q n) (hnp : ¬ IsPointed S)
    (g : Fin n → ℚ) : IsCircuit S g ↔ S.A *ᵥ g = 0 ∧ S.B *ᵥ g = 0 ∧ g ≠ 0 := by
  have hex : ∃ y0 : Fin n → ℚ, S.A *ᵥ y0 = 0 ∧ S.B *ᵥ y0 = 0 ∧ y0 ≠ 0 := by
    by_contra hno; push Not at hno; exact hnp hno
  rcases hex with ⟨y0, hy0A, hy0B, hy0ne⟩
  constructor
  · intro hg
    refine ⟨hg.1, ?_, hg.2.1⟩
    have hsub : supp (S.B *ᵥ y0) ⊆ supp (S.B *ᵥ g) := by simp [supp, hy0B]
    have heq := hg.2.2 y0 hy0A hy0ne hsub
    have hemp : supp (S.B *ᵥ g) = ∅ := by rw [← heq]; simp [supp, hy0B]
    ext i; by_contra hi
    have hmem : i ∈ supp (S.B *ᵥ g) := mem_supp_iff.mpr hi
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  · rintro ⟨hgA, hgB, hgne⟩
    refine ⟨hgA, hgne, fun y _ _ hsub => ?_⟩
    have hemp : supp (S.B *ᵥ g) = ∅ := by simp [supp, hgB]
    rw [hemp] at hsub ⊢
    exact Finset.subset_empty.mp hsub

/-- For a pointed system `S`, any `y ∈ ker A` whose support `supp (B *ᵥ y)` is contained in that
of a circuit `g` is a scalar multiple of `g`. -/
theorem circuit_support_sub_eq_smul {p q n : ℕ} {S : LinSys p q n} (hpt : IsPointed S)
    {g : Fin n → ℚ} (hg : IsCircuit S g) {y : Fin n → ℚ} (hyA : S.A *ᵥ y = 0)
    (hsub : supp (S.B *ᵥ y) ⊆ supp (S.B *ᵥ g)) : ∃ c : ℚ, y = c • g := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  have heq_supp := hg.2.2 y hyA hy0 hsub
  have hg_Bne : S.B *ᵥ g ≠ 0 := fun hB => hg.2.1 (hpt g hg.1 hB)
  have hex_i : ∃ i0 : Fin q, (S.B *ᵥ g) i0 ≠ 0 := by by_contra hno; push Not at hno; exact hg_Bne (funext hno)
  rcases hex_i with ⟨i0, hi0_g⟩
  have hi0_y : (S.B *ᵥ y) i0 ≠ 0 := by
    have : i0 ∈ supp (S.B *ᵥ g) := mem_supp_iff.mpr hi0_g
    rw [← heq_supp] at this
    exact mem_supp_iff.mp this
  let c : ℚ := (S.B *ᵥ y) i0 / (S.B *ᵥ g) i0
  let w : Fin n → ℚ := y - c • g
  have hwA : S.A *ᵥ w = 0 := by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hyA, hg.1, smul_zero, sub_zero]
  have hw_supp : supp (S.B *ᵥ w) ⊆ supp (S.B *ᵥ g) \ {i0} := by
    intro i hi
    rw [mem_supp_iff] at hi
    rw [Finset.mem_sdiff, Finset.mem_singleton, mem_supp_iff]
    refine ⟨?_, ?_⟩
    · by_contra hgi0
      have hyi0 : (S.B *ᵥ y) i = 0 := by
        by_contra hne
        exact (mem_supp_iff.mp (hsub (mem_supp_iff.mpr hne))) hgi0
      exact hi (by simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hyi0, hgi0])
    · rintro hEq_i
      have hwi0 : (S.B *ᵥ w) i0 = 0 := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
        rw [div_mul_cancel₀ _ hi0_g, sub_self]
      rw [← hEq_i] at hwi0
      exact hi hwi0
  have hw0 : w = 0 := by
    by_contra hwne
    have heq' := hg.2.2 w hwA hwne (hw_supp.trans Finset.sdiff_subset)
    have hmem : i0 ∈ supp (S.B *ᵥ w) := by rw [heq']; exact mem_supp_iff.mpr hi0_g
    exact (Finset.mem_sdiff.mp (hw_supp hmem)).2 (Finset.mem_singleton_self i0)
  exact ⟨c, sub_eq_zero.mp hw0⟩

/-- Every basic solution `x` of `S` is uniquely determined by its tight inequality set. -/
theorem isBasicSol_unique_of_eqSet {p q n : ℕ} {S : LinSys p q n} {x1 x2 : Fin n → ℚ}
    (hx1 : IsBasicSol S x1) (hx2A : S.A *ᵥ x2 = S.b)
    (hsub : ∀ i : Fin q, (S.B *ᵥ x1) i = S.d i → (S.B *ᵥ x2) i = S.d i) : x2 = x1 := by
  have hyA : S.A *ᵥ (x2 - x1) = 0 := by rw [Matrix.mulVec_sub, hx2A, hx1.1, sub_self]
  have hyB : ∀ i : Fin q, (S.B *ᵥ x1) i = S.d i → (S.B *ᵥ (x2 - x1)) i = 0 := by
    intro i hi; rw [Matrix.mulVec_sub, Pi.sub_apply, hsub i hi, hi, sub_self]
  exact sub_eq_zero.mp (hx1.2 (x2 - x1) hyA hyB)

/-- Every vertex of `S.poly` is a feasible basic solution, and conversely. -/
theorem isVertex_iff_feasible_basicSol {p q n : ℕ} (S : LinSys p q n) (v : Fin n → ℚ) :
    IsVertex S.poly v ↔ v ∈ S.poly ∧ IsBasicSol S v := by
  constructor
  · rintro ⟨hvP, _, hvFace⟩
    refine ⟨hvP, hvP.1, fun y hyA hyB => ?_⟩
    by_contra hy0; obtain ⟨ε, hε_pos, hvp, hvm⟩ := exists_eps_pm_mem S hvP hyA hyB
    rcases hvFace with h_emp | ⟨c, δ, hval, hEq⟩
    · have : v ∈ ({v} : Set (Fin n → ℚ)) := rfl; rw [h_emp] at this; exact this
    · have hcv : c ⬝ᵥ v = δ := (hEq ▸ rfl : v ∈ {x ∈ S.poly | c ⬝ᵥ x = δ}).2
      have hcp := hval _ hvp
      have hcm := hval _ hvm
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcv] at hcp
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hcv] at hcm
      have hcy : c ⬝ᵥ y = 0 := by
        have h1 : ε * (c ⬝ᵥ y) ≤ 0 := by linarith
        have h2 : 0 ≤ ε * (c ⬝ᵥ y) := by linarith
        have hmul0 : ε * (c ⬝ᵥ y) = 0 := le_antisymm h1 h2
        exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hε_pos)
      have hvp_in : v + ε • y ∈ ({v} : Set _) := by
        rw [hEq]
        exact ⟨hvp, by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcv, hcy, mul_zero, add_zero]⟩
      have heq_v : v + ε • y = v := hvp_in
      have hsmul0 : ε • y = 0 := by
        have := congrArg (fun z => z - v) heq_v
        simpa using this
      rcases smul_eq_zero.mp hsmul0 with hε0 | hy0'
      · linarith
      · exact hy0 hy0'
  · rintro ⟨hvP, hvA, hvKer⟩
    refine ⟨hvP, Set.singleton_subset_iff.mpr hvP, Or.inr ?_⟩
    let eqSet := Finset.univ.filter fun i : Fin q => (S.B *ᵥ v) i = S.d i
    let c : Fin n → ℚ := fun k => ∑ i ∈ eqSet, S.B i k
    let δ : ℚ := ∑ i ∈ eqSet, S.d i
    have hc_dot : ∀ x : Fin n → ℚ, c ⬝ᵥ x = ∑ i ∈ eqSet, (S.B *ᵥ x) i := fun x => by
      simp only [c, dotProduct]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rfl
    refine ⟨c, δ, fun x hx => ?_, ?_⟩
    · rw [hc_dot x]; exact Finset.sum_le_sum fun i _ => hx.2 i
    · ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, hc_dot x, δ]
      constructor
      · rintro rfl; exact ⟨hvP, Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2⟩
      · rintro ⟨hxP, hsum⟩
        have heq_i : ∀ i ∈ eqSet, (S.B *ᵥ x) i = S.d i := fun i hi => by
          by_contra hne_i
          have hlt := Finset.sum_lt_sum (fun j _ => hxP.2 j) ⟨i, hi, lt_of_le_of_ne (hxP.2 i) hne_i⟩
          exact ne_of_lt hlt hsum
        exact isBasicSol_unique_of_eqSet ⟨hvA, hvKer⟩ hxP.1 fun i hi =>
          heq_i i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Having a vertex implies `S` is pointed. -/
theorem hasVertex_implies_isPointed {p q n : ℕ} {S : LinSys p q n} {v : Fin n → ℚ}
    (hv : IsVertex S.poly v) : IsPointed S := by
  have hbas := ((isVertex_iff_feasible_basicSol S v).mp hv).2
  intro y hyA hyB
  exact hbas.2 y hyA fun i _ => congrFun hyB i

/-- Every edge direction of `S.poly` is a circuit of `S`. -/
theorem isEdgeDir_isCircuit {p q n : ℕ} {S : LinSys p q n}
    {g : Fin n → ℚ} (hg : IsEdgeDir S.poly g) : IsCircuit S g := by
  rcases hg with ⟨_, ⟨r, hr, c, hc, rfl⟩ | ⟨u, v, ⟨huv_ne, huV, hvV, hFace⟩, c, hc, rfl⟩⟩
  · refine isCircuit_smul hc ?_
    have hne : S.poly.Nonempty := by
      by_contra hemp
      have hP_emp : S.poly = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
      have hrec_univ : ∀ z : Fin n → ℚ, z ∈ recSet S.poly := fun z x hx => by
        rw [hP_emp] at hx; exact absurd hx (Set.notMem_empty x)
      obtain ⟨a1, _, ha1, _, hneg, _⟩ := hr.2.2 (-r) (hrec_univ _) ((2 : ℚ) • r) (hrec_univ _) (by module)
      have hsum : (a1 + 1) • r = 0 := by calc (a1 + 1) • r = a1 • r + r := by module
          _ = -r + r := by rw [← hneg]
          _ = 0 := neg_add_cancel r
      rcases smul_eq_zero.mp hsum with ha | hr0
      · linarith
      · exact hr.1 hr0
    have hrec_eq := S.recSet_eq_recCone hne
    have hr_rec : r ∈ S.recCone := hrec_eq ▸ hr.2.1
    refine ⟨hr_rec.1, hr.1, fun y hyA hy0 hsub => ?_⟩
    have hyB : ∀ i : Fin q, (S.B *ᵥ r) i = 0 → (S.B *ᵥ y) i = 0 := fun i heq => by
      by_contra hyi_ne
      exact mem_supp_iff.mp (hsub (mem_supp_iff.mpr hyi_ne)) heq
    obtain ⟨ε, hε_pos, hp, hm⟩ := exists_eps_cone_pm_mem S hr_rec hyA hyB
    have hsum : (1 / 2 : ℚ) • (r + ε • y) + (1 / 2 : ℚ) • (r - ε • y) = r := by module
    have hp_rec : (1 / 2 : ℚ) • (r + ε • y) ∈ recSet S.poly := by
      rw [hrec_eq]
      exact ⟨by rw [Matrix.mulVec_smul, hp.1, smul_zero], fun i => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hp.2 i)⟩
    have hm_rec : (1 / 2 : ℚ) • (r - ε • y) ∈ recSet S.poly := by
      rw [hrec_eq]
      exact ⟨by rw [Matrix.mulVec_smul, hm.1, smul_zero], fun i => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hm.2 i)⟩
    obtain ⟨a1, _, _, _, h1, _⟩ := hr.2.2 _ hp_rec _ hm_rec hsum
    have hy_smul : y = ((2 * a1 - 1) / ε) • r := by
      have h2 := congrArg (fun z => (2 : ℚ) • z) h1
      have h2' : r + ε • y = (2 * a1) • r := by simpa [smul_smul] using h2
      have hεy : ε • y = (2 * a1 - 1) • r := by
        have := congrArg (fun z => z - r) h2'
        simpa [sub_smul] using this
      calc y = ε⁻¹ • (ε • y) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul]
        _ = ε⁻¹ • ((2 * a1 - 1) • r) := by rw [hεy]
        _ = ((2 * a1 - 1) / ε) • r := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    have hc_ne : (2 * a1 - 1) / ε ≠ 0 := fun h0 => hy0 (by rw [hy_smul, h0, zero_smul])
    rw [hy_smul, Matrix.mulVec_smul, supp_smul hc_ne]
  · refine isCircuit_smul hc ?_
    have hg_ne : u - v ≠ 0 := sub_ne_zero.mpr huv_ne
    have hgA : S.A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huV.1.1, hvV.1.1, sub_self]
    refine ⟨hgA, hg_ne, fun y hyA hy0 hsub => ?_⟩
    let m : Fin n → ℚ := (1 / 2 : ℚ) • u + (1 / 2 : ℚ) • v
    have hm_mem : m ∈ convexHull ℚ ({u, v} : Set (Fin n → ℚ)) :=
      (convex_convexHull ℚ _) (subset_convexHull ℚ _ (by simp)) (subset_convexHull ℚ _ (by simp))
        (by norm_num) (by norm_num) (by norm_num)
    have hmP : m ∈ S.poly := hFace.1 hm_mem
    have hyB : ∀ i : Fin q, (S.B *ᵥ m) i = S.d i → (S.B *ᵥ y) i = 0 := fun i hi => by
      by_contra hyi_ne
      have hgi : (S.B *ᵥ (u - v)) i ≠ 0 := mem_supp_iff.mp (hsub (mem_supp_iff.mpr hyi_ne))
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
      have h1 := huV.1.2 i
      have h2 := hvV.1.2 i
      rw [Matrix.mulVec_sub, Pi.sub_apply] at hgi
      have hu_eq : (S.B *ᵥ u) i = S.d i := by linarith
      have hv_eq : (S.B *ᵥ v) i = S.d i := by linarith
      exact hgi (by linarith)
    obtain ⟨ε, hε_pos, hmp, hmm⟩ := exists_eps_pm_mem S hmP hyA hyB
    rcases hFace.2 with h_emp | ⟨cf, δf, hvalf, hEqf⟩
    · rw [h_emp] at hm_mem; exact absurd hm_mem (Set.notMem_empty _)
    have hcm : cf ⬝ᵥ m = δf := (hEqf ▸ hm_mem).2
    have hcp := hvalf _ hmp
    have hcm_le := hvalf _ hmm
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcm] at hcp
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hcm] at hcm_le
    have hcy : cf ⬝ᵥ y = 0 := by
      have h1 : ε * (cf ⬝ᵥ y) ≤ 0 := by linarith
      have h2 : 0 ≤ ε * (cf ⬝ᵥ y) := by linarith
      exact (mul_eq_zero.mp (le_antisymm h1 h2)).resolve_left (ne_of_gt hε_pos)
    have hm_eps_in : m + ε • y ∈ convexHull ℚ ({u, v} : Set _) := by
      rw [hEqf]
      exact ⟨hmp, by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcm, hcy, mul_zero, add_zero]⟩
    have hline : convexHull ℚ ({u, v} : Set (Fin n → ℚ)) ⊆ {x | ∃ t : ℚ, x = m + t • (u - v)} := by
      refine convexHull_min ?_ ?_
      · rintro x (rfl | rfl)
        · exact ⟨1 / 2, by simp only [m]; module⟩
        · exact ⟨-1 / 2, by simp only [m]; module⟩
      · rintro x ⟨tx, rfl⟩ y0 ⟨ty, rfl⟩ a b _ _ hab
        refine ⟨a * tx + b * ty, ?_⟩
        calc a • (m + tx • (u - v)) + b • (m + ty • (u - v))
            = (a + b) • m + (a * tx + b * ty) • (u - v) := by module
          _ = m + (a * tx + b * ty) • (u - v) := by rw [hab, one_smul]
    rcases hline hm_eps_in with ⟨t, ht_eq⟩
    have hy_eq : y = (t / ε) • (u - v) := by
      have hεy : ε • y = t • (u - v) := by
        have := congrArg (fun z => z - m) ht_eq
        simpa using this
      calc y = ε⁻¹ • (ε • y) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul]
        _ = ε⁻¹ • (t • (u - v)) := by rw [hεy]
        _ = (t / ε) • (u - v) := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    have ht_ne : t / ε ≠ 0 := fun h0 => hy0 (by rw [hy_eq, h0, zero_smul])
    rw [hy_eq, Matrix.mulVec_smul, supp_smul ht_ne]

/-- For a pointed system `S`, `IsCircuit S` has only finitely many 1D directions. -/
theorem finite_circuit_directions {p q n : ℕ} (S : LinSys p q n) (hpt : IsPointed S) :
    ∃ F : Finset (Fin n → ℚ),
      (∀ g ∈ F, IsCircuit S g) ∧
      (∀ g : Fin n → ℚ, IsCircuit S g → ∃ c : ℚ, c ≠ 0 ∧ ∃ f ∈ F, g = c • f) := by
  classical
  let sSet : Finset (Finset (Fin q)) :=
    Finset.univ.filter fun T => ∃ g : Fin n → ℚ, IsCircuit S g ∧ supp (S.B *ᵥ g) = T
  have hpick : ∀ T : sSet, ∃ g : Fin n → ℚ, IsCircuit S g ∧ supp (S.B *ᵥ g) = T.1 :=
    fun T => (Finset.mem_filter.mp T.2).2
  choose rep hrep_circ hrep_supp using hpick
  let F : Finset (Fin n → ℚ) := Finset.univ.image rep
  refine ⟨F, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨T, _, rfl⟩
    exact hrep_circ T
  · intro g hg
    have hT : supp (S.B *ᵥ g) ∈ sSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, rfl⟩
    let T' : sSet := ⟨supp (S.B *ᵥ g), hT⟩
    have hsub : supp (S.B *ᵥ g) ⊆ supp (S.B *ᵥ rep T') := by rw [hrep_supp T']
    obtain ⟨c, hc_eq⟩ := circuit_support_sub_eq_smul hpt (hrep_circ T') hg.1 hsub
    have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc_eq; exact hg.2.1 hc_eq
    exact ⟨c, hc_ne, rep T', Finset.mem_image.mpr ⟨T', Finset.mem_univ T', rfl⟩, hc_eq⟩

/-- Every polyhedron `S.poly` has only finitely many vertices. -/
theorem finite_vertices {p q n : ℕ} (S : LinSys p q n) :
    ∃ V : Finset (Fin n → ℚ), ∀ v : Fin n → ℚ, v ∈ V ↔ IsVertex S.poly v := by
  classical
  let tSet : Finset (Finset (Fin q)) :=
    Finset.univ.filter fun T => ∃ v : Fin n → ℚ,
      IsVertex S.poly v ∧ (Finset.univ.filter fun i : Fin q => (S.B *ᵥ v) i = S.d i) = T
  have hpick : ∀ T : tSet, ∃ v : Fin n → ℚ,
      IsVertex S.poly v ∧ (Finset.univ.filter fun i : Fin q => (S.B *ᵥ v) i = S.d i) = T.1 :=
    fun T => (Finset.mem_filter.mp T.2).2
  choose rep hrep_v hrep_eq using hpick
  refine ⟨Finset.univ.image rep, fun v => ?_⟩
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨T, _, rfl⟩
    exact hrep_v T
  · intro hv
    let T0 := Finset.univ.filter fun i : Fin q => (S.B *ᵥ v) i = S.d i
    have hT0 : T0 ∈ tSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩
    let T' : tSet := ⟨T0, hT0⟩
    have hbas_rep := ((isVertex_iff_feasible_basicSol S (rep T')).mp (hrep_v T')).2
    have hbas_v := ((isVertex_iff_feasible_basicSol S v).mp hv).2
    have hsub : ∀ i : Fin q, (S.B *ᵥ rep T') i = S.d i → (S.B *ᵥ v) i = S.d i := by
      intro i hi
      have him : i ∈ (Finset.univ.filter fun j => (S.B *ᵥ rep T') j = S.d j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hrep_eq T'] at him
      exact (Finset.mem_filter.mp him).2
    rw [isBasicSol_unique_of_eqSet hbas_rep hbas_v.1 hsub]
    exact Finset.mem_image.mpr ⟨T', Finset.mem_univ T', rfl⟩

/-- Every pointed polyhedron `S.poly` has finitely many extreme-ray directions. -/
theorem finite_extremeRay_directions {p q n : ℕ} (S : LinSys p q n) (hpt : IsPointed S)
    (hne : S.poly.Nonempty) : ∃ R : Finset (Fin n → ℚ),
      (∀ r ∈ R, IsExtremeRay S.poly r) ∧
      (∀ r : Fin n → ℚ, IsExtremeRay S.poly r → ∃ c : ℚ, 0 < c ∧ ∃ r0 ∈ R, r = c • r0) := by
  classical
  have hrec_eq := S.recSet_eq_recCone hne
  let rSet : Finset (Finset (Fin q)) :=
    Finset.univ.filter fun T => ∃ r : Fin n → ℚ,
      IsExtremeRay S.poly r ∧ (Finset.univ.filter fun i : Fin q => (S.B *ᵥ r) i = 0) = T
  have hpick : ∀ T : rSet, ∃ r : Fin n → ℚ,
      IsExtremeRay S.poly r ∧ (Finset.univ.filter fun i : Fin q => (S.B *ᵥ r) i = 0) = T.1 :=
    fun T => (Finset.mem_filter.mp T.2).2
  choose rep hrep_r hrep_supp using hpick
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨T, _, rfl⟩
    exact hrep_r T
  · intro r hr
    let T0 := Finset.univ.filter fun i : Fin q => (S.B *ᵥ r) i = 0
    have hT0 : T0 ∈ rSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, rfl⟩
    let T' : rSet := ⟨T0, hT0⟩
    have hr'_rec : rep T' ∈ S.recCone := hrec_eq ▸ (hrep_r T').2.1
    have hr_rec : r ∈ S.recCone := hrec_eq ▸ hr.2.1
    have hcirc_r : IsCircuit S r := isEdgeDir_isCircuit ⟨hr.1, Or.inl ⟨r, hr, 1, one_ne_zero, (one_smul _ _).symm⟩⟩
    have hsub_supp : supp (S.B *ᵥ rep T') ⊆ supp (S.B *ᵥ r) := by
      intro i hi
      rw [mem_supp_iff] at hi ⊢
      intro hri
      have him : i ∈ T'.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩
      rw [← hrep_supp T'] at him
      exact hi (Finset.mem_filter.mp him).2
    obtain ⟨c, hc_eq⟩ := circuit_support_sub_eq_smul hpt hcirc_r hr'_rec.1 hsub_supp
    have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc_eq; exact (hrep_r T').1 hc_eq
    have hc_pos : 0 < c := by
      by_contra hc_neg
      push Not at hc_neg
      have hc_lt : c < 0 := lt_of_le_of_ne hc_neg hc_ne
      have hBr_zero : S.B *ᵥ r = 0 := by
        ext i
        change (S.B *ᵥ r) i = 0
        have h1 := hr_rec.2 i
        have h2 := hr'_rec.2 i
        rw [hc_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
        have : 0 ≤ (S.B *ᵥ r) i := by nlinarith
        linarith
      exact hr.1 (hpt r hr_rec.1 hBr_zero)
    refine ⟨c⁻¹, inv_pos.mpr hc_pos, rep T', Finset.mem_image.mpr ⟨T', Finset.mem_univ T', rfl⟩, ?_⟩
    rw [hc_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- Constructive Minkowski–Weyl vertex-and-recession decomposition for every nonempty pointed
polyhedron `S.poly`: `S.poly = convexHull ℚ {v | IsVertex S.poly v} + recSet S.poly`. -/
theorem pointed_polyhedron_eq_conv_vertices_add_rec {p q n : ℕ} (S : LinSys p q n)
    (hpt : IsPointed S) (hne : S.poly.Nonempty) :
    S.poly = convexHull ℚ {v | IsVertex S.poly v} + recSet S.poly := by
  have hrec_eq := S.recSet_eq_recCone hne
  apply Set.Subset.antisymm
  · have hstep : ∀ (k : ℕ) (x : Fin n → ℚ), x ∈ S.poly →
        q - (Finset.univ.filter fun i : Fin q => (S.B *ᵥ x) i = S.d i).card ≤ k →
        x ∈ convexHull ℚ {v | IsVertex S.poly v} + recSet S.poly := by
      intro k
      induction k with
      | zero =>
        intro x hx _
        by_cases hbas : IsBasicSol S x
        · refine ⟨x, subset_convexHull ℚ _ ((isVertex_iff_feasible_basicSol S x).mpr ⟨hx, hbas⟩),
            0, fun z hz t _ => by simpa using hz, add_zero x⟩
        · exfalso
          have hex_y : ∃ y : Fin n → ℚ, S.A *ᵥ y = 0 ∧
              (∀ i : Fin q, (S.B *ᵥ x) i = S.d i → (S.B *ᵥ y) i = 0) ∧ y ≠ 0 := by
            by_contra hno; push Not at hno
            exact hbas ⟨hx.1, hno⟩
          rcases hex_y with ⟨y, hyA, hyB, hy0⟩
          have hyB_ne : S.B *ᵥ y ≠ 0 := fun h => hy0 (hpt y hyA h)
          have hex_j : ∃ j : Fin q, (S.B *ᵥ y) j ≠ 0 := by by_contra hno; push Not at hno; exact hyB_ne (funext hno)
          rcases hex_j with ⟨j, hj⟩
          have hj_not : (S.B *ᵥ x) j ≠ S.d j := fun heq => hj (hyB j heq)
          let eqSet := Finset.univ.filter fun i : Fin q => (S.B *ᵥ x) i = S.d i
          have hlt : (Finset.univ.filter fun i : Fin q => (S.B *ᵥ x) i = S.d i).card < q := by
            have : eqSet ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun heq =>
                hj_not (Finset.mem_filter.mp (show j ∈ eqSet by rw [heq]; exact Finset.mem_univ j)).2⟩
            simpa [eqSet] using Finset.card_lt_card this
          omega
      | succ k ih =>
        intro x hx hk
        by_cases hbas : IsBasicSol S x
        · refine ⟨x, subset_convexHull ℚ _ ((isVertex_iff_feasible_basicSol S x).mpr ⟨hx, hbas⟩),
            0, fun z hz t _ => by simpa using hz, add_zero x⟩
        · have hex_y : ∃ y : Fin n → ℚ, S.A *ᵥ y = 0 ∧
              (∀ i : Fin q, (S.B *ᵥ x) i = S.d i → (S.B *ᵥ y) i = 0) ∧ y ≠ 0 := by
            by_contra hno; push Not at hno
            exact hbas ⟨hx.1, hno⟩
          rcases hex_y with ⟨y0, hy0A, hy0B, hy0ne⟩
          obtain ⟨s, _, j0, hj0⟩ := exists_pos_sign_B S fun h => hy0ne (hpt y0 hy0A h)
          let y := s • y0
          have hyA : S.A *ᵥ y = 0 := by rw [Matrix.mulVec_smul, hy0A, smul_zero]
          have hyB : ∀ i : Fin q, (S.B *ᵥ x) i = S.d i → (S.B *ᵥ y) i = 0 := fun i hi => by
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hy0B i hi, mul_zero]
          obtain ⟨t1, ht1_nn, hx1_mem, hsub1⟩ := step_to_tighter_point S hx hyA hyB hj0
          have hx1_ih := ih (x + t1 • y) hx1_mem (by
            have hlt := Finset.card_lt_card hsub1
            have hle_q : (Finset.univ.filter fun i : Fin q =>
                (S.B *ᵥ (x + t1 • y)) i = S.d i).card ≤ q := by
              simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin q => (S.B *ᵥ (x + t1 • y)) i = S.d i)
            omega)
          by_cases hneg : ∃ j : Fin q, (S.B *ᵥ y) j < 0
          · rcases hneg with ⟨j2_0, hj2_0⟩
            have hnyA : S.A *ᵥ (-y) = 0 := by rw [Matrix.mulVec_neg, hyA, neg_zero]
            have hnyB : ∀ i : Fin q, (S.B *ᵥ x) i = S.d i → (S.B *ᵥ (-y)) i = 0 := fun i hi => by
              rw [Matrix.mulVec_neg, Pi.neg_apply, hyB i hi, neg_zero]
            have hj2_pos : 0 < (S.B *ᵥ (-y)) j2_0 := by
              rw [Matrix.mulVec_neg, Pi.neg_apply]; exact neg_pos.mpr hj2_0
            obtain ⟨t2, ht2_nn, hx2_mem, hsub2⟩ := step_to_tighter_point S hx hnyA hnyB hj2_pos
            have hx2_ih := ih (x + t2 • (-y)) hx2_mem (by
              have hlt := Finset.card_lt_card hsub2
              have hle_q : (Finset.univ.filter fun i : Fin q =>
                  (S.B *ᵥ (x + t2 • (-y))) i = S.d i).card ≤ q := by
                simpa using Finset.card_le_univ
                  (Finset.univ.filter fun i : Fin q => (S.B *ᵥ (x + t2 • (-y))) i = S.d i)
              omega)
            rcases hx1_ih with ⟨v1, hv1, r1, hr1, hx1_eq⟩
            rcases hx2_ih with ⟨v2, hv2, r2, hr2, hx2_eq⟩
            by_cases hsum_t : t1 + t2 = 0
            · have ht10 : t1 = 0 := by linarith
              rw [ht10, zero_smul, add_zero] at hx1_eq
              exact ⟨v1, hv1, r1, hr1, hx1_eq⟩
            · have hpos_t : 0 < t1 + t2 := lt_of_le_of_ne (add_nonneg ht1_nn ht2_nn) (Ne.symm hsum_t)
              let a1 := t2 / (t1 + t2)
              let a2 := t1 / (t1 + t2)
              have ha1 : 0 ≤ a1 := div_nonneg ht2_nn (le_of_lt hpos_t)
              have ha2 : 0 ≤ a2 := div_nonneg ht1_nn (le_of_lt hpos_t)
              have ha_sum : a1 + a2 = 1 := by simp only [a1, a2]; field_simp [ne_of_gt hpos_t]; ring
              refine ⟨a1 • v1 + a2 • v2, (convex_convexHull ℚ _) hv1 hv2 ha1 ha2 ha_sum, a1 • r1 + a2 • r2, ?_, ?_⟩
              · rw [hrec_eq] at hr1 hr2 ⊢
                refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hr1.1,
                    hr2.1, smul_zero, smul_zero, add_zero], fun i => ?_⟩
                rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
                  Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
                exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha1 (hr1.2 i))
                  (mul_nonpos_of_nonneg_of_nonpos ha2 (hr2.2 i))
              · have hlin : a1 • (x + t1 • y) + a2 • (x + t2 • (-y)) = x := by
                  simp only [a1, a2]
                  ext c
                  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
                  field_simp [ne_of_gt hpos_t]
                  ring
                rw [← hlin, ← hx1_eq, ← hx2_eq]; module
          · push Not at hneg
            have hny_rec : -y ∈ recSet S.poly := by
              rw [hrec_eq]
              exact ⟨by rw [Matrix.mulVec_neg, hyA, neg_zero],
                fun i => by rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith [hneg i]⟩
            rcases hx1_ih with ⟨v1, hv1, r1, hr1, hx1_eq⟩
            refine ⟨v1, hv1, r1 + t1 • (-y), ?_, ?_⟩
            · rw [hrec_eq] at hr1 hny_rec ⊢
              exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hr1.1, hny_rec.1, smul_zero, add_zero],
                fun i => by
                  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  exact add_nonpos (hr1.2 i) (mul_nonpos_of_nonneg_of_nonpos ht1_nn (hny_rec.2 i))⟩
            · change v1 + r1 = x + t1 • y at hx1_eq
              calc v1 + (r1 + t1 • (-y)) = (v1 + r1) - t1 • y := by module
                _ = (x + t1 • y) - t1 • y := by rw [hx1_eq]
                _ = x := by module
    intro x hx
    exact hstep q x hx (Nat.sub_le q _)
  · rintro _ ⟨v, hv, r, hr, rfl⟩
    have hvP : v ∈ S.poly := convexHull_min (fun _ h => h.1) S.poly_convex hv
    exact hr v hvP 1 zero_le_one |> fun h => by simpa using h

/-- For a bounded nonempty polyhedron `S.poly`, `S.poly = convexHull ℚ {v | IsVertex S.poly v}`. -/
theorem bounded_polyhedron_eq_conv_vertices {p q n : ℕ} (S : LinSys p q n)
    (hne : S.poly.Nonempty) (hbnd : IsBounded S.poly) : S.poly = convexHull ℚ {v | IsVertex S.poly v} := by
  have hpt := S.isPointed_of_isBounded hne hbnd
  have hrec0 := (S.isBounded_iff_recCone_eq_zero hne).mp hbnd
  have hrec_eq : recSet S.poly = {0} := (S.recSet_eq_recCone hne).trans hrec0
  calc S.poly = convexHull ℚ {v | IsVertex S.poly v} + recSet S.poly :=
        pointed_polyhedron_eq_conv_vertices_add_rec S hpt hne
    _ = convexHull ℚ {v | IsVertex S.poly v} + {0} := by rw [hrec_eq]
    _ = convexHull ℚ {v | IsVertex S.poly v} := by ext x; simp

/-- Every nonempty pointed polyhedron `S.poly` has at least one vertex. -/
theorem exists_vertex_of_pointed_nonempty {p q n : ℕ} (S : LinSys p q n) (hpt : IsPointed S)
    (hne : S.poly.Nonempty) : ∃ v, IsVertex S.poly v := by
  rcases hne with ⟨x0, hx0⟩
  rw [pointed_polyhedron_eq_conv_vertices_add_rec S hpt ⟨x0, hx0⟩] at hx0
  rcases hx0 with ⟨v, hv, _, _, _⟩
  by_contra hno
  push Not at hno
  have hemp : {v : Fin n → ℚ | IsVertex S.poly v} = ∅ := Set.eq_empty_of_forall_notMem hno
  rw [hemp, convexHull_empty] at hv
  exact Set.notMem_empty v hv

/-- Every element of a pointed H-cone `{y | A *ᵥ y = 0 ∧ B *ᵥ y ≤ 0}` lies in the conic hull of
its extreme rays (`IsExtremeRay`). -/
theorem pointed_hcone_eq_hull_extremeRays {p q n : ℕ} (S : LinSys p q n) (hpt : IsPointed S)
    (hne : S.poly.Nonempty) : S.recCone = (PointedCone.hull ℚ {r | IsExtremeRay S.poly r} : Set (Fin n → ℚ)) := by
  have hrec_eq := S.recSet_eq_recCone hne
  apply Set.Subset.antisymm
  · let activeKer (z : Fin n → ℚ) : Submodule ℚ (Fin n → ℚ) :=
      { carrier := {w | S.A *ᵥ w = 0 ∧ ∀ i : Fin q, (S.B *ᵥ z) i = 0 → (S.B *ᵥ w) i = 0}
        add_mem' := fun ha hb => ⟨by rw [Matrix.mulVec_add, ha.1, hb.1, add_zero],
          fun i hi => by rw [Matrix.mulVec_add, Pi.add_apply, ha.2 i hi, hb.2 i hi, add_zero]⟩
        zero_mem' := ⟨by simp, fun _ _ => by simp⟩
        smul_mem' := fun c _ ha => ⟨by rw [Matrix.mulVec_smul, ha.1, smul_zero],
          fun i hi => by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha.2 i hi, mul_zero]⟩ }
    have hmain : ∀ (k : ℕ) (z : Fin n → ℚ), z ∈ S.recCone →
        Module.finrank ℚ (activeKer z) ≤ k →
        z ∈ (PointedCone.hull ℚ {r | IsExtremeRay S.poly r} : Set (Fin n → ℚ)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro z hz hdim
        by_cases hz0 : z = 0
        · rw [hz0]; exact Submodule.zero_mem _
        have hz_mem_Kz : z ∈ activeKer z := ⟨hz.1, fun _ hi => hi⟩
        have hdim_pos : 1 ≤ Module.finrank ℚ (activeKer z) := by
          have hbot : ⊥ < activeKer z := lt_of_le_of_ne bot_le fun h => by
            have hz_bot : z ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := h.symm ▸ hz_mem_Kz
            simp at hz_bot
            exact hz0 hz_bot
          have hlt := Submodule.finrank_lt_finrank_of_lt hbot
          rwa [finrank_bot] at hlt
        by_cases hdim1 : Module.finrank ℚ (activeKer z) = 1
        · have hz_ext : IsExtremeRay S.poly z := by
            refine ⟨hz0, hrec_eq ▸ hz, fun y1 hy1 y2 hy2 hsum => ?_⟩
            rw [hrec_eq] at hy1 hy2
            have hy1_K : y1 ∈ activeKer z := ⟨hy1.1, fun i hi => by
              have h1 := hy1.2 i; have h2 := hy2.2 i
              have hs := congrFun (congrArg (fun u => S.B *ᵥ u) hsum) i
              rw [Matrix.mulVec_add, Pi.add_apply, hi] at hs; linarith⟩
            have hy2_K : y2 ∈ activeKer z := ⟨hy2.1, fun i hi => by
              have h1 := hy1.2 i; have h2 := hy2.2 i
              have hs := congrFun (congrArg (fun u => S.B *ᵥ u) hsum) i
              rw [Matrix.mulVec_add, Pi.add_apply, hi] at hs; linarith⟩
            have hspan : Submodule.span ℚ ({z} : Set (Fin n → ℚ)) = activeKer z := by
              have hle := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem_Kz)
              have hdim_s : Module.finrank ℚ (Submodule.span ℚ ({z} : Set (Fin n → ℚ))) = 1 :=
                finrank_span_singleton hz0
              exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
            rw [← hspan, Submodule.mem_span_singleton] at hy1_K hy2_K
            rcases hy1_K with ⟨a1, rfl⟩
            rcases hy2_K with ⟨a2, rfl⟩
            have ha1 : 0 ≤ a1 := by
              by_contra ha_neg; push Not at ha_neg
              have hBz0 : S.B *ᵥ z = 0 := by
                ext i; change (S.B *ᵥ z) i = 0; have h1 := hy1.2 i
                rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
                have : 0 ≤ (S.B *ᵥ z) i := by nlinarith
                linarith [hz.2 i]
              exact hz0 (hpt z hz.1 hBz0)
            have ha2 : 0 ≤ a2 := by
              by_contra ha_neg; push Not at ha_neg
              have hBz0 : S.B *ᵥ z = 0 := by
                ext i; change (S.B *ᵥ z) i = 0; have h2 := hy2.2 i
                rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
                have : 0 ≤ (S.B *ᵥ z) i := by nlinarith
                linarith [hz.2 i]
              exact hz0 (hpt z hz.1 hBz0)
            exact ⟨a1, a2, ha1, ha2, rfl, rfl⟩
          exact PointedCone.subset_hull hz_ext
        · have hdim2 : 2 ≤ Module.finrank ℚ (activeKer z) := by omega
          let Sz := Submodule.span ℚ ({z} : Set (Fin n → ℚ))
          have hSz_le : Sz ≤ activeKer z := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem_Kz)
          have hSz_dim : Module.finrank ℚ Sz = 1 := finrank_span_singleton hz0
          have hSz_lt : Sz < activeKer z := lt_of_le_of_ne hSz_le fun heq => by rw [← heq, hSz_dim] at hdim2; omega
          obtain ⟨d0, hd0_K, hd0_not⟩ := SetLike.exists_of_lt hSz_lt
          have hd0_ne : d0 ≠ 0 := fun h => hd0_not (h ▸ Submodule.zero_mem _)
          obtain ⟨s, hs_sign, i0, hi0⟩ := exists_pos_sign_B S fun h => hd0_ne (hpt d0 hd0_K.1 h)
          let dir := s • d0
          have hdir_K : dir ∈ activeKer z := (activeKer z).smul_mem s hd0_K
          have hdir_not : dir ∉ Sz := fun h => hd0_not (by
            rcases hs_sign with rfl | rfl
            · simpa [dir] using h
            · simpa [dir] using Sz.neg_mem h)
          have h_strict : ∀ u : Fin n → ℚ, u ∈ S.recCone →
              (∀ i : Fin q, (S.B *ᵥ z) i = 0 → (S.B *ᵥ u) i = 0) →
              (∃ i1 : Fin q, (S.B *ᵥ z) i1 < 0 ∧ (S.B *ᵥ u) i1 = 0) →
              u ∈ (PointedCone.hull ℚ {r | IsExtremeRay S.poly r} : Set (Fin n → ℚ)) := by
            intro u hu hact ⟨i1, hi1_neg, hi1_zero⟩
            have hKu_le : activeKer u ≤ activeKer z := fun w hw => ⟨hw.1, fun i hi => hw.2 i (hact i hi)⟩
            have hKu_lt : activeKer u < activeKer z := lt_of_le_of_ne hKu_le fun heq => by
              have := (heq ▸ hz_mem_Kz).2 i1 hi1_zero; linarith
            have hlt_dim := Submodule.finrank_lt_finrank_of_lt hKu_lt
            exact ih (k - 1) (by omega) u hu (by omega)
          let posRows := Finset.univ.filter fun i : Fin q => 0 < (S.B *ᵥ dir) i
          have hpos_ne : posRows.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
          let ratioP (i : Fin q) : ℚ := -(S.B *ᵥ z) i / (S.B *ᵥ dir) i
          obtain ⟨i1, hi1_mem, hi1_min⟩ := Finset.exists_min_image posRows ratioP hpos_ne
          have hi1_dpos : 0 < (S.B *ᵥ dir) i1 := (Finset.mem_filter.mp hi1_mem).2
          have hi1_zneg : (S.B *ᵥ z) i1 < 0 := by
            rcases lt_or_eq_of_le (hz.2 i1) with hlt | heq
            · exact hlt
            · exfalso; have := hdir_K.2 i1 heq; linarith
          let tP : ℚ := ratioP i1
          have htP_pos : 0 < tP := div_pos (neg_pos.mpr hi1_zneg) hi1_dpos
          let u1 : Fin n → ℚ := z + tP • dir
          have hu1_cone : u1 ∈ S.recCone := by
            refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz.1, hdir_K.1, smul_zero, add_zero], fun i => ?_⟩
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hdi : 0 < (S.B *ᵥ dir) i
            · have hle : tP ≤ ratioP i := hi1_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hdi)
              rw [div_mul_cancel₀ _ (ne_of_gt hdi)] at hmul; linarith
            · push Not at hdi
              have h1 := hz.2 i; have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htP_pos) hdi; linarith
          have hu1_act : ∀ i : Fin q, (S.B *ᵥ z) i = 0 → (S.B *ᵥ u1) i = 0 := fun i hi => by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hi, hdir_K.2 i hi, mul_zero, add_zero]
          have hu1_i1 : (S.B *ᵥ u1) i1 = 0 := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hmul : tP * (S.B *ᵥ dir) i1 = -(S.B *ᵥ z) i1 := div_mul_cancel₀ _ (ne_of_gt hi1_dpos)
            linarith
          have hu1_C := h_strict u1 hu1_cone hu1_act ⟨i1, hi1_zneg, hu1_i1⟩
          by_cases hneg_ex : ∃ i : Fin q, (S.B *ᵥ dir) i < 0
          · rcases hneg_ex with ⟨i_neg0, hi_neg0⟩
            let negRows := Finset.univ.filter fun i : Fin q => (S.B *ᵥ dir) i < 0
            have hneg_ne : negRows.Nonempty := ⟨i_neg0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_neg0⟩⟩
            let ratioN (i : Fin q) : ℚ := -(S.B *ᵥ z) i / (-(S.B *ᵥ dir) i)
            obtain ⟨i2, hi2_mem, hi2_min⟩ := Finset.exists_min_image negRows ratioN hneg_ne
            have hi2_dneg : (S.B *ᵥ dir) i2 < 0 := (Finset.mem_filter.mp hi2_mem).2
            have hi2_zneg : (S.B *ᵥ z) i2 < 0 := by
              rcases lt_or_eq_of_le (hz.2 i2) with hlt | heq
              · exact hlt
              · exfalso; have := hdir_K.2 i2 heq; linarith
            let sP : ℚ := ratioN i2
            have hsP_pos : 0 < sP := div_pos (neg_pos.mpr hi2_zneg) (neg_pos.mpr hi2_dneg)
            let u2 : Fin n → ℚ := z - sP • dir
            have hu2_cone : u2 ∈ S.recCone := by
              refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hz.1, hdir_K.1, smul_zero, sub_zero],
                fun i => ?_⟩
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hdi : (S.B *ᵥ dir) i < 0
              · have hle : sP ≤ ratioN i := hi2_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
                have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (neg_pos.mpr hdi))
                rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hdi))] at hmul; linarith
              · push Not at hdi; have h1 := hz.2 i; have h2 := mul_nonneg (le_of_lt hsP_pos) hdi; linarith
            have hu2_act : ∀ i : Fin q, (S.B *ᵥ z) i = 0 → (S.B *ᵥ u2) i = 0 := fun i hi => by
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                hi, hdir_K.2 i hi, mul_zero, sub_zero]
            have hu2_i2 : (S.B *ᵥ u2) i2 = 0 := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have hmul : sP * (-(S.B *ᵥ dir) i2) = -(S.B *ᵥ z) i2 :=
                div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hi2_dneg))
              linarith
            have hu2_C := h_strict u2 hu2_cone hu2_act ⟨i2, hi2_zneg, hu2_i2⟩
            have hdenom : 0 < tP + sP := by linarith
            have hz_comb : z = (sP / (tP + sP)) • u1 + (tP / (tP + sP)) • u2 := by
              ext c
              simp only [u1, u2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [ne_of_gt hdenom]; ring
            rw [hz_comb]
            exact Submodule.add_mem _
              (PointedCone.smul_mem _ (div_nonneg (le_of_lt hsP_pos) (le_of_lt hdenom)) hu1_C)
              (PointedCone.smul_mem _ (div_nonneg (le_of_lt htP_pos) (le_of_lt hdenom)) hu2_C)
          · push Not at hneg_ex
            let zNegRows := Finset.univ.filter fun i : Fin q => (S.B *ᵥ z) i < 0
            have hzNeg_ne : zNegRows.Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1_zneg⟩⟩
            let ratioB (i : Fin q) : ℚ := (S.B *ᵥ dir) i / (-(S.B *ᵥ z) i)
            obtain ⟨i2, hi2_mem, hi2_min⟩ := Finset.exists_min_image zNegRows ratioB hzNeg_ne
            have hi2_zneg : (S.B *ᵥ z) i2 < 0 := (Finset.mem_filter.mp hi2_mem).2
            let sP : ℚ := ratioB i2
            let u2 : Fin n → ℚ := -dir - sP • z
            have hu2_cone : u2 ∈ S.recCone := by
              refine ⟨by
                rw [Matrix.mulVec_sub, Matrix.mulVec_neg, hdir_K.1, neg_zero, Matrix.mulVec_smul,
                  hz.1, smul_zero, sub_self],
                fun i => ?_⟩
              change (S.B *ᵥ (-dir - sP • z)) i ≤ 0
              rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Pi.sub_apply, Pi.neg_apply,
                show (S.B *ᵥ (sP • z)) i = sP * (S.B *ᵥ z) i by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]]
              rcases lt_or_eq_of_le (hz.2 i) with hlt | heq
              · have hle : sP ≤ ratioB i := hi2_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (neg_pos.mpr hlt))
                rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hlt))] at hmul; linarith
              · rw [heq, hdir_K.2 i heq]; norm_num
            have hu2_act : ∀ i : Fin q, (S.B *ᵥ z) i = 0 → (S.B *ᵥ u2) i = 0 := fun i hi => by
              change (S.B *ᵥ (-dir - sP • z)) i = 0
              rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Pi.sub_apply, Pi.neg_apply,
                show (S.B *ᵥ (sP • z)) i = sP * (S.B *ᵥ z) i by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul],
                hi, hdir_K.2 i hi]
              norm_num
            have hu2_i2 : (S.B *ᵥ u2) i2 = 0 := by
              change (S.B *ᵥ (-dir - sP • z)) i2 = 0
              rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Pi.sub_apply, Pi.neg_apply,
                show (S.B *ᵥ (sP • z)) i2 = sP * (S.B *ᵥ z) i2 by
                  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]]
              have hmul : sP * (-(S.B *ᵥ z) i2) = (S.B *ᵥ dir) i2 :=
                div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hi2_zneg))
              linarith
            have hu2_C := h_strict u2 hu2_cone hu2_act ⟨i2, hi2_zneg, hu2_i2⟩
            have hst_le : sP * tP ≤ 1 := by
              have hle1 : sP ≤ ratioB i1 := hi2_min i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1_zneg⟩)
              have hprod1 : ratioB i1 * tP = 1 := by
                change ((S.B *ᵥ dir) i1 / -(S.B *ᵥ z) i1) * (-(S.B *ᵥ z) i1 / (S.B *ᵥ dir) i1) = 1
                field_simp [ne_of_lt hi1_zneg, ne_of_gt hi1_dpos]
              calc sP * tP ≤ ratioB i1 * tP := mul_le_mul_of_nonneg_right hle1 (le_of_lt htP_pos)
                _ = 1 := hprod1
            have hst_lt : sP * tP < 1 := by
              rcases lt_or_eq_of_le hst_le with hlt | heq
              · exact hlt
              · exfalso
                have hu_sum0 : u1 + tP • u2 = 0 := by
                  ext c
                  simp only [u1, u2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
                    Pi.zero_apply, smul_eq_mul]
                  have h0 : 1 - tP * sP = 0 := by linarith
                  calc z c + tP * dir c + tP * (-dir c - sP * z c) = (1 - tP * sP) * z c := by ring
                    _ = 0 := by rw [h0, zero_mul]
                have hBu1 : S.B *ᵥ u1 = 0 := by
                  ext i; have h1 := hu1_cone.2 i; have h2 := hu2_cone.2 i
                  have hs := congrFun (congrArg (fun v => S.B *ᵥ v) hu_sum0) i
                  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Pi.add_apply,
                    Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hs
                  change (S.B *ᵥ u1) i ≤ 0 at h1
                  change (S.B *ᵥ u2) i ≤ 0 at h2
                  change (S.B *ᵥ u1) i + tP * (S.B *ᵥ u2) i = 0 at hs
                  have hle1 : 0 ≤ (S.B *ᵥ u1) i := by
                    have hmul_nn : tP * (S.B *ᵥ u2) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htP_pos) h2
                    linarith
                  exact le_antisymm h1 hle1
                have hu1_0 : u1 = 0 := hpt u1 hu1_cone.1 hBu1
                have hdir_in : dir ∈ Sz := by
                  have h1 : tP • dir = -z := by
                    have := congrArg (fun v => v - z) hu1_0
                    simpa [u1] using this
                  have h2 : dir = (-tP⁻¹) • z := by
                    calc dir = tP⁻¹ • (tP • dir) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt htP_pos), one_smul]
                      _ = tP⁻¹ • (-z) := by rw [h1]
                      _ = (-tP⁻¹) • z := by module
                  rw [h2]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton z))
                exact hdir_not hdir_in
            have h1st : 0 < 1 - sP * tP := by linarith
            have hz_comb : z = (1 - sP * tP)⁻¹ • u1 + (tP * (1 - sP * tP)⁻¹) • u2 := by
              ext c
              simp only [u1, u2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [ne_of_gt h1st]; ring
            rw [hz_comb]
            exact Submodule.add_mem _
              (PointedCone.smul_mem _ (inv_nonneg.mpr (le_of_lt h1st)) hu1_C)
              (PointedCone.smul_mem _ (mul_nonneg (le_of_lt htP_pos) (inv_nonneg.mpr (le_of_lt h1st))) hu2_C)
    intro z hz
    exact hmain n z hz (by simpa using Submodule.finrank_le (activeKer z))
  · intro z hz
    change z ∈ PointedCone.hull ℚ {r | IsExtremeRay S.poly r} at hz
    rw [PointedCone.mem_hull_set] at hz
    rcases hz with ⟨fc, hsupp, hnn, rfl⟩
    rw [Finsupp.sum]
    refine ⟨?_, fun i => ?_⟩
    · change S.A.mulVecLin (∑ u ∈ fc.support, fc u • u) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [LinearMap.map_smul, Matrix.mulVecLin_apply]
      have hu_rec : u ∈ S.recCone := hrec_eq ▸ (hsupp hu).2.1
      rw [hu_rec.1, smul_zero]
    · change (S.B.mulVecLin (∑ u ∈ fc.support, fc u • u)) i ≤ 0
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_nonpos fun u hu => ?_
      rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply]
      have hu_rec : u ∈ S.recCone := hrec_eq ▸ (hsupp hu).2.1
      exact mul_nonpos_of_nonneg_of_nonpos (hnn u) (hu_rec.2 i)

end LinearSystems

/-! ## Section 2: Minimal Descriptions and Intrinsic Polyhedral Circuits -/

section MinimalDescriptions

/-- A linear system `S` is a minimal (irredundant) description of a nonempty polyhedron `P` when
`S.poly = P`, `ker(S.A) = affDir P` (no implicit equalities), every row of `S.B` defines a facet
of `P`, and distinct rows define distinct facets. -/
structure IsMinimalDesc {p q n : ℕ} (P : Set (Fin n → ℚ)) (S : LinSys p q n) : Prop where
  -- The system defines `P`.
  poly_eq : S.poly = P
  -- The equality matrix cuts out the exact direction space of `aff(P)`.
  ker_eq_affDir : LinearMap.ker S.A.mulVecLin = affDir P
  -- Every inequality row defines a facet of `P`.
  row_facet : ∀ i : Fin q, IsFacet P {x ∈ P | (S.B *ᵥ x) i = S.d i}
  -- Distinct inequality rows define distinct facets of `P`.
  rows_distinct : ∀ i j : Fin q, i ≠ j → {x ∈ P | (S.B *ᵥ x) i = S.d i} ≠ {x ∈ P | (S.B *ᵥ x) j = S.d j}

/-- Helper: strict witness point `w` on row `j` of an irredundant subsystem `s` that stays
strictly feasible on all other rows `k ≠ j`. -/
private theorem exists_strict_facet_witness {p m n : ℕ} (A : Matrix (Fin p) (Fin n) ℚ)
    (b : Fin p → ℚ) (M : Matrix (Fin m) (Fin n) ℚ) (r : Fin m → ℚ) (s : Finset (Fin m)) {xstar : Fin n → ℚ}
    (hxA : A *ᵥ xstar = b) (hx_lt : ∀ k ∈ s, (M *ᵥ xstar) k < r k)
    {j : Fin m} (hj : j ∈ s) {z : Fin n → ℚ}
    (hzA : A *ᵥ z = b) (hz_er : ∀ k ∈ s.erase j, (M *ᵥ z) k ≤ r k) (hz_gt : r j < (M *ᵥ z) j) :
    ∃ w : Fin n → ℚ, A *ᵥ w = b ∧ (M *ᵥ w) j = r j ∧
      ∀ k ∈ s.erase j, (M *ᵥ w) k < r k := by
  have hxs_lt := hx_lt j hj
  have hdenom_pos : 0 < (M *ᵥ z) j - (M *ᵥ xstar) j := by linarith
  let t : ℚ := (r j - (M *ᵥ xstar) j) / ((M *ᵥ z) j - (M *ᵥ xstar) j)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hxs_lt) hdenom_pos
  have ht_lt : t < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
  let w : Fin n → ℚ := (1 - t) • xstar + t • z
  refine ⟨w, ?_, ?_, fun k hk => ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hxA, hzA]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hmul : t * ((M *ᵥ z) j - (M *ᵥ xstar) j) = r j - (M *ᵥ xstar) j := div_mul_cancel₀ _ (ne_of_gt hdenom_pos)
    linarith
  · have hk_x := hx_lt k (Finset.erase_subset j s hk)
    have hk_z := hz_er k hk
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (1 - t) * (M *ᵥ xstar) k < (1 - t) * r k := mul_lt_mul_of_pos_left hk_x (by linarith)
    have h2 : t * (M *ᵥ z) k ≤ t * r k := mul_le_mul_of_nonneg_left hk_z (le_of_lt ht_pos)
    linarith

/-- Every nonempty rational polyhedron `P` admits a minimal description `IsMinimalDesc P S`. -/
theorem exists_minimalDesc {n : ℕ} {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P)
    (hne : P.Nonempty) : ∃ (p q : ℕ) (S : LinSys p q n), IsMinimalDesc P S := by
  classical
  rcases hP with ⟨m, M, r, hP_eq⟩
  let eqSet : Finset (Fin m) := Finset.univ.filter fun i => ∀ x ∈ P, (M *ᵥ x) i = r i
  let ineqSet : Finset (Fin m) := Finset.univ.filter fun i => ∃ x ∈ P, (M *ᵥ x) i < r i
  let eEq : Fin eqSet.card ≃ eqSet := (Fintype.equivFinOfCardEq (Fintype.card_coe eqSet)).symm
  let A : Matrix (Fin eqSet.card) (Fin n) ℚ := Matrix.of fun k => M (eEq k).1
  let b : Fin eqSet.card → ℚ := fun k => r (eEq k).1
  have hP_split : P = {x | A *ᵥ x = b ∧ ∀ i ∈ ineqSet, (M *ᵥ x) i ≤ r i} := by
    rw [hP_eq]
    ext x
    simp only [Set.mem_ofPred_eq, Pi.le_def]
    constructor
    · intro hx
      refine ⟨funext fun k => ?_, fun i _ => hx i⟩
      exact (Finset.mem_filter.mp (eEq k).2).2 x (hP_eq ▸ hx)
    · rintro ⟨hA, hI⟩ i
      by_cases hi : ∀ y ∈ P, (M *ᵥ y) i = r i
      · have hi_mem : i ∈ eqSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have h0 := congrFun hA (eEq.symm ⟨i, hi_mem⟩)
        change A (eEq.symm ⟨i, hi_mem⟩) ⬝ᵥ x = b (eEq.symm ⟨i, hi_mem⟩) at h0
        rw [show A = Matrix.of _ from rfl, of_row_dot] at h0
        simp only [b, Equiv.apply_symm_apply] at h0
        exact le_of_eq h0
      · push Not at hi
        rcases hi with ⟨y, hyP, hy_ne⟩
        exact hI i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, y, hyP, lt_of_le_of_ne ((hP_eq ▸ hyP) i) hy_ne⟩)
  have hind : ∀ (k : ℕ) (s : Finset (Fin m)), s.card ≤ k → s ⊆ ineqSet →
      P = {x | A *ᵥ x = b ∧ ∀ i ∈ s, (M *ᵥ x) i ≤ r i} →
      ∃ (s' : Finset (Fin m)), s' ⊆ ineqSet ∧
        P = {x | A *ᵥ x = b ∧ ∀ i ∈ s', (M *ᵥ x) i ≤ r i} ∧
        ∀ i ∈ s', ∃ z : Fin n → ℚ, A *ᵥ z = b ∧
          (∀ j ∈ s'.erase i, (M *ᵥ z) j ≤ r j) ∧ r i < (M *ᵥ z) i := by
    intro k
    induction k with
    | zero =>
      intro s hs _ hEq
      have hs_empty : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hs_empty
      exact ⟨∅, Finset.empty_subset _, hEq, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | succ k ih =>
      intro s _ hsub hEq
      by_cases hred : ∃ i ∈ s, P = {x | A *ᵥ x = b ∧ ∀ j ∈ s.erase i, (M *ᵥ x) j ≤ r j}
      · rcases hred with ⟨i, hi_s, hEq'⟩
        have hcard' : (s.erase i).card ≤ k := by have := Finset.card_erase_lt_of_mem hi_s; omega
        exact ih (s.erase i) hcard' ((Finset.erase_subset i s).trans hsub) hEq'
      · push Not at hred
        refine ⟨s, hsub, hEq, fun i hi => ?_⟩
        have hne_set := hred i hi
        have hsub_P : P ⊆ {x | A *ᵥ x = b ∧ ∀ j ∈ s.erase i, (M *ᵥ x) j ≤ r j} := by
          intro x hx; rw [hEq] at hx
          exact ⟨hx.1, fun j hj => hx.2 j (Finset.erase_subset i s hj)⟩
        have hex : ∃ z : Fin n → ℚ,
            (A *ᵥ z = b ∧ ∀ j ∈ s.erase i, (M *ᵥ z) j ≤ r j) ∧ z ∉ P := by
          by_contra hno; push Not at hno; exact hne_set (Set.Subset.antisymm hsub_P hno)
        rcases hex with ⟨z, ⟨hzA, hz_er⟩, hz_notP⟩
        have hz_gt : r i < (M *ᵥ z) i := by
          by_contra hle; push Not at hle; apply hz_notP; rw [hEq]
          refine ⟨hzA, fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji; exact hle
          · exact hz_er j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        exact ⟨z, hzA, hz_er, hz_gt⟩
  obtain ⟨s, hs_sub, hs_eq, hs_irred⟩ := hind ineqSet.card ineqSet le_rfl Finset.Subset.rfl hP_split
  let eI : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let B : Matrix (Fin s.card) (Fin n) ℚ := Matrix.of fun j => M (eI j).1
  let d : Fin s.card → ℚ := fun j => r (eI j).1
  let S : LinSys eqSet.card s.card n := ⟨A, b, B, d⟩
  have hS_poly : S.poly = P := by
    rw [hs_eq]
    ext x
    simp only [LinSys.poly, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨hA, fun i hi => ?_⟩
      have h0 := hB (eI.symm ⟨i, hi⟩)
      change B (eI.symm ⟨i, hi⟩) ⬝ᵥ x ≤ d (eI.symm ⟨i, hi⟩) at h0
      rw [show B = Matrix.of _ from rfl, of_row_dot] at h0
      change M (eI (eI.symm ⟨i, hi⟩)).1 ⬝ᵥ x ≤ r (eI (eI.symm ⟨i, hi⟩)).1 at h0
      rw [Equiv.apply_symm_apply] at h0
      exact h0
    · rintro ⟨hA, hI⟩
      refine ⟨hA, fun j => ?_⟩
      change B j ⬝ᵥ x ≤ d j
      rw [show B = Matrix.of _ from rfl, of_row_dot]
      exact hI (eI j).1 (eI j).2
  have hstrict : ∀ j : Fin s.card, ∃ x ∈ S.poly, (S.B *ᵥ x) j < S.d j := fun j => by
    rcases (Finset.mem_filter.mp (hs_sub (eI j).2)).2 with ⟨x, hxP, hx_lt⟩
    refine ⟨x, hS_poly ▸ hxP, ?_⟩
    change B j ⬝ᵥ x < d j
    rw [show B = Matrix.of _ from rfl, of_row_dot]
    exact hx_lt
  obtain ⟨⟨xstar, hxstar_S, hxstar_lt⟩, hker_eq⟩ := S.exists_relInt_and_affDir_eq_ker (hS_poly ▸ hne) hstrict
  have hxstar_P : xstar ∈ P := hS_poly ▸ hxstar_S
  have hxstar_lt_s : ∀ k ∈ s, (M *ᵥ xstar) k < r k := fun k hk => by
    have h0 := hxstar_lt (eI.symm ⟨k, hk⟩)
    change B (eI.symm ⟨k, hk⟩) ⬝ᵥ xstar < d (eI.symm ⟨k, hk⟩) at h0
    rw [show B = Matrix.of _ from rfl, of_row_dot] at h0
    change M (eI (eI.symm ⟨k, hk⟩)).1 ⬝ᵥ xstar < r (eI (eI.symm ⟨k, hk⟩)).1 at h0
    rw [Equiv.apply_symm_apply] at h0
    exact h0
  have hwitness : ∀ j : Fin s.card, ∃ w : Fin n → ℚ,
      w ∈ P ∧ (S.B *ᵥ w) j = S.d j ∧ ∀ k : Fin s.card, k ≠ j → (S.B *ᵥ w) k < S.d k := by
    intro j
    obtain ⟨z, hzA, hz_er, hz_gt⟩ := hs_irred (eI j).1 (eI j).2
    obtain ⟨w, hwA, hw_eq, hw_er⟩ := exists_strict_facet_witness A b M r s hxstar_S.1 hxstar_lt_s
      (eI j).2 hzA hz_er hz_gt
    have hw_j : (S.B *ᵥ w) j = S.d j := by
      change B j ⬝ᵥ w = d j; rw [show B = Matrix.of _ from rfl, of_row_dot]; exact hw_eq
    have hw_other : ∀ k : Fin s.card, k ≠ j → (S.B *ᵥ w) k < S.d k := fun k hk => by
      have hne_el : (eI k).1 ≠ (eI j).1 := fun heq => hk (eI.injective (Subtype.ext heq))
      have h0 := hw_er (eI k).1 (Finset.mem_erase.mpr ⟨hne_el, (eI k).2⟩)
      change B k ⬝ᵥ w < d k; rw [show B = Matrix.of _ from rfl, of_row_dot]; exact h0
    have hw_P : w ∈ P := by
      rw [← hS_poly]
      refine ⟨hwA, fun k => ?_⟩
      by_cases hkj : k = j
      · subst hkj; exact le_of_eq hw_j
      · exact le_of_lt (hw_other k hkj)
    exact ⟨w, hw_P, hw_j, hw_other⟩
  refine ⟨eqSet.card, s.card, S, hS_poly, hS_poly ▸ hker_eq.symm, fun j => ?_, fun j1 j2 hjne => ?_⟩
  · let F := {x ∈ P | (S.B *ᵥ x) j = S.d j}
    obtain ⟨w, hw_P, hw_j, hw_other⟩ := hwitness j
    have hw_F : w ∈ F := ⟨hw_P, hw_j⟩
    have hF_ne : F.Nonempty := ⟨w, hw_F⟩
    have hF_prop : F ⊂ P := by
      rw [Set.ssubset_iff_of_subset (fun _ hx => hx.1)]
      exact ⟨xstar, hxstar_P, fun h => by linarith [h.2, hxstar_lt j]⟩
    have hF_face : IsFace P F := ⟨fun _ hx => hx.1, Or.inr ⟨S.B j, S.d j, fun x hx => (hS_poly ▸ hx).2 j, rfl⟩⟩
    have haff_lt := affDim_lt_of_proper_face hF_ne hF_prop hF_face
    have hker_le_F : ∀ v ∈ affDir P, S.B j ⬝ᵥ v = 0 → v ∈ affDir F := by
      intro v hv_P hv_ker
      have hvA : S.A *ᵥ v = 0 := by rw [← hS_poly, hker_eq] at hv_P; exact hv_P
      have hB_tight : ∀ k : Fin s.card, (S.B *ᵥ w) k = S.d k → (S.B *ᵥ v) k = 0 := fun k hk => by
        by_cases hkj : k = j
        · subst hkj; exact hv_ker
        · exfalso; exact ne_of_lt (hw_other k hkj) hk
      obtain ⟨ε, hε_pos, hw_eps_S, _⟩ := exists_eps_pm_mem S (hS_poly ▸ hw_P) hvA hB_tight
      have hw_eps_F : w + ε • v ∈ F := by
        refine ⟨hS_poly ▸ hw_eps_S, ?_⟩
        change S.B j ⬝ᵥ (w + ε • v) = S.d j
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hv_ker, mul_zero, add_zero]
        exact hw_j
      have hv_eq : v = ε⁻¹ • ((w + ε • v) - w) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w + ε • v, hw_eps_F, w, hw_F, rfl⟩)
    have haff_le := affDim_le_face_add_one (S.B j) (S.d j) hker_le_F
    have hF_eq : F = {x ∈ P | S.B j ⬝ᵥ x = S.d j} := rfl
    rw [← hF_eq] at haff_le
    have haff_eq : affDim F + 1 = affDim P := by omega
    exact ⟨hF_ne, hF_prop, hF_face, haff_eq⟩
  · obtain ⟨w, hw_P, hw_j1, hw_other⟩ := hwitness j1
    intro heq
    have hw_in : w ∈ {x ∈ P | (S.B *ᵥ x) j1 = S.d j1} := ⟨hw_P, hw_j1⟩
    rw [heq] at hw_in
    linarith [hw_in.2, hw_other j2 hjne.symm]

/-- In a minimal description `IsMinimalDesc P S`, every facet `F` of `P` is uniquely cut out by
one row of `S.B`. -/
theorem every_facet_of_minimalDesc {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) {F : Set (Fin n → ℚ)} (hF : IsFacet P F) :
    ∃! i : Fin q, F = {x ∈ P | (S.B *ᵥ x) i = S.d i} := by
  rcases hF with ⟨hF_ne, hF_prop, hF_face, _⟩
  rcases hF_face with ⟨_, rfl | ⟨c, δ, hval, hEq⟩⟩
  · exact absurd hF_ne Set.not_nonempty_empty
  have hP_ne : P.Nonempty := ⟨hF_ne.some, hF_prop.subset hF_ne.some_mem⟩
  have hS_ne : S.poly.Nonempty := hmin.poly_eq ▸ hP_ne
  obtain ⟨u, y, hy_nn, hABc, hud⟩ :=
    (linSys_farkas_affine_iff S hS_ne c δ).mp fun x hx => hval x (hmin.poly_eq ▸ hx)
  rcases hF_ne with ⟨x0, hx0F⟩
  have hx0P : x0 ∈ P := hF_prop.subset hx0F
  have hx0S : x0 ∈ S.poly := hmin.poly_eq ▸ hx0P
  have hcx0 : c ⬝ᵥ x0 = δ := (hEq ▸ hx0F).2
  have hex_x1 : ∃ x1 ∈ P, x1 ∉ F := by
    by_contra hno; push Not at hno; exact hF_prop.ne (Set.Subset.antisymm hF_prop.subset hno)
  rcases hex_x1 with ⟨x1, hx1P, hx1F⟩
  have hx1S : x1 ∈ S.poly := hmin.poly_eq ▸ hx1P
  have hcx1 : c ⬝ᵥ x1 < δ := lt_of_le_of_ne (hval x1 hx1P) fun h => hx1F (hEq ▸ ⟨hx1P, h⟩)
  have hy_ne : ∃ i : Fin q, 0 < y i := by
    by_contra hno; push Not at hno
    have hy0 : y = 0 := funext fun i => le_antisymm (hno i) (hy_nn i)
    have hc_eq : c = S.Aᵀ *ᵥ u := by rw [← hABc, hy0, Matrix.mulVec_zero, add_zero]
    have hdiff : c ⬝ᵥ (x1 - x0) = 0 := by
      rw [hc_eq, transpose_mulVec_dotProduct, Matrix.mulVec_sub, hx1S.1, hx0S.1, sub_self, dotProduct_zero]
    rw [dotProduct_sub] at hdiff
    linarith
  rcases hy_ne with ⟨i0, hi0_pos⟩
  let Fi := {x ∈ P | (S.B *ᵥ x) i0 = S.d i0}
  have hsub_Fi : F ⊆ Fi := by
    intro x hxF
    have hxP : x ∈ P := hF_prop.subset hxF
    have hxS : x ∈ S.poly := hmin.poly_eq ▸ hxP
    have hcx : c ⬝ᵥ x = δ := (hEq ▸ hxF).2
    have hdot_c : δ = u ⬝ᵥ S.b + y ⬝ᵥ (S.B *ᵥ x) := by calc δ = c ⬝ᵥ x := hcx.symm
        _ = (S.Aᵀ *ᵥ u + S.Bᵀ *ᵥ y) ⬝ᵥ x := by rw [hABc]
        _ = u ⬝ᵥ S.b + y ⬝ᵥ (S.B *ᵥ x) := by
            rw [add_dotProduct, transpose_mulVec_dotProduct, transpose_mulVec_dotProduct, hxS.1]
    have hsum_eq : y ⬝ᵥ (S.B *ᵥ x) = y ⬝ᵥ S.d := by
      have hle : y ⬝ᵥ (S.B *ᵥ x) ≤ y ⬝ᵥ S.d :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxS.2 j) (hy_nn j)
      linarith
    have h_i0_eq : (S.B *ᵥ x) i0 = S.d i0 := by
      by_contra hne_i0
      have hlt_sum : y ⬝ᵥ (S.B *ᵥ x) < y ⬝ᵥ S.d :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hxS.2 j) (hy_nn j))
          ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hxS.2 i0) hne_i0) hi0_pos⟩
      exact ne_of_lt hlt_sum hsum_eq
    exact ⟨hxP, h_i0_eq⟩
  have hFi_dim : affDim Fi + 1 = affDim P := (hmin.row_facet i0).2.2.2
  have hEq_Fi : F = Fi := by
    by_contra hne_F
    have hex_w : ∃ w ∈ Fi, w ∉ F := by by_contra hno; push Not at hno; exact hne_F (Set.Subset.antisymm hsub_Fi hno)
    rcases hex_w with ⟨w, hwFi, hwF⟩
    have hcw : c ⬝ᵥ w < δ := lt_of_le_of_ne (hval w hwFi.1) fun h => hwF (hEq ▸ ⟨hwFi.1, h⟩)
    have hnot_w : w - x0 ∉ affDir F := fun hmem => by
      have hzero : ∀ v ∈ affDir F, c ⬝ᵥ v = 0 := fun v hv =>
        Submodule.span_induction (p := fun u _ => c ⬝ᵥ u = 0)
          (fun _ hu => by
            rcases hu with ⟨a, ha, b, hb, rfl⟩; rw [hEq] at ha hb; rw [dotProduct_sub, ha.2, hb.2, sub_self])
          (by simp) (fun a b _ _ ha hb => by rw [dotProduct_add, ha, hb, add_zero])
          (fun r a _ ha => by rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]) hv
      have := hzero (w - x0) hmem; rw [dotProduct_sub] at this; linarith
    have hlt_dir : affDir F < affDir Fi :=
      lt_of_le_of_ne (affDir_mono hsub_Fi)
        fun h => hnot_w (h ▸ Submodule.subset_span ⟨w, hwFi, x0, hsub_Fi hx0F, rfl⟩)
    have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_dir
    change affDim F < affDim Fi at hlt_dim
    omega
  refine ⟨i0, hEq_Fi, fun j hj => ?_⟩
  by_contra hne_j
  exact hmin.rows_distinct j i0 hne_j (hj.symm.trans hEq_Fi)

/-- Helper: if `W` is a codimension-1 subspace of `V` inside `ker l` and `l v0 ≠ 0`, then `ker l = W`. -/
private theorem ker_eq_of_codim_one {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (W : Submodule ℚ V) (l : V →ₗ[ℚ] ℚ) (hW : W ≤ LinearMap.ker l) (v0 : V) (hv0 : l v0 ≠ 0)
    (hdim : Module.finrank ℚ W + 1 = Module.finrank ℚ V) : LinearMap.ker l = W := by
  have hlt : LinearMap.ker l < ⊤ := lt_of_le_of_ne le_top fun h => by
    have hv_mem : v0 ∈ LinearMap.ker l := h ▸ Submodule.mem_top
    exact hv0 hv_mem
  have hdim_k : Module.finrank ℚ (LinearMap.ker l) < Module.finrank ℚ V := by
    simpa using Submodule.finrank_lt_finrank_of_lt hlt
  exact (Submodule.eq_of_le_of_finrank_eq hW (by have := Submodule.finrank_mono hW; omega)).symm

/-- Helper: for a facet `F = {x ∈ P | B i ⬝ᵥ x = d i}`, the functional `w ↦ B i ⬝ᵥ w` on `affDir P`
has kernel equal to `comap (affDir P).subtype (affDir F)`. -/
private theorem facet_functional_ker_eq {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (i : Fin q) (hFac : IsFacet P {x ∈ P | (S.B *ᵥ x) i = S.d i}) :
    LinearMap.ker
      ({ toFun := fun w : affDir P => S.B i ⬝ᵥ w.1
         map_add' := fun a b => dotProduct_add _ a.1 b.1
         map_smul' := fun r a => by simp [dotProduct_smul] } : affDir P →ₗ[ℚ] ℚ) =
    Submodule.comap (affDir P).subtype (affDir {x ∈ P | (S.B *ᵥ x) i = S.d i}) := by
  let F := {x ∈ P | (S.B *ᵥ x) i = S.d i}
  rcases hFac with ⟨⟨x0, hx0⟩, hF_prop, _, hF_dim⟩
  have hex_x1 : ∃ x1 ∈ P, x1 ∉ F := by
    by_contra hno; push Not at hno; exact hF_prop.ne (Set.Subset.antisymm hF_prop.subset hno)
  rcases hex_x1 with ⟨x1, hx1P, hx1F⟩
  let l : affDir P →ₗ[ℚ] ℚ :=
    { toFun := fun w => S.B i ⬝ᵥ w.1
      map_add' := fun a b => dotProduct_add _ a.1 b.1
      map_smul' := fun r a => by simp [dotProduct_smul] }
  let W : Submodule ℚ (affDir P) := Submodule.comap (affDir P).subtype (affDir F)
  have hW_dim : Module.finrank ℚ W + 1 = Module.finrank ℚ (affDir P) := by
    have hle_r : affDir F ≤ (affDir P).subtype.range := by
      rw [Submodule.range_subtype]
      exact affDir_mono hF_prop.subset
    have hmap := Submodule.map_comap_eq_of_le hle_r
    have h1d := Submodule.finrank_map_subtype_eq (affDir P) W
    rw [hmap] at h1d
    change Module.finrank ℚ (affDir F) + 1 = Module.finrank ℚ (affDir P) at hF_dim
    rw [h1d] at hF_dim
    exact hF_dim
  have hW : W ≤ LinearMap.ker l := by
    intro ⟨w, _⟩ hw
    change S.B i ⬝ᵥ w = 0
    have hwF : w ∈ affDir F := hw
    refine Submodule.span_induction (p := fun u _ => S.B i ⬝ᵥ u = 0) ?_ ?_ ?_ ?_ hwF
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : (S.B *ᵥ a) i = S.d i := ha.2
      have hb' : (S.B *ᵥ b) i = S.d i := hb.2
      rw [dotProduct_sub]; exact sub_eq_zero.mpr (ha'.trans hb'.symm)
    · simp
    · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
    · intro r a _ ha; rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]
  let v0 : affDir P := ⟨x1 - x0, Submodule.subset_span ⟨x1, hx1P, x0, hF_prop.subset hx0, rfl⟩⟩
  have hv0 : l v0 ≠ 0 := by
    change S.B i ⬝ᵥ (x1 - x0) ≠ 0
    rw [dotProduct_sub]
    have hx0_eq : S.B i ⬝ᵥ x0 = S.d i := hx0.2
    have hx1_ne : S.B i ⬝ᵥ x1 ≠ S.d i := fun h => hx1F ⟨hx1P, h⟩
    intro h; exact hx1_ne (by linarith)
  exact ker_eq_of_codim_one W l hW v0 hv0 hW_dim

/-- Any two minimal descriptions `S1, S2` of `P` have the exact same circuit set
`IsCircuit S1 g ↔ IsCircuit S2 g`. -/
theorem isCircuit_iff_of_isMinimalDesc {p1 q1 p2 q2 n : ℕ} {P : Set (Fin n → ℚ)}
    {S1 : LinSys p1 q1 n} {S2 : LinSys p2 q2 n}
    (h1 : IsMinimalDesc P S1) (h2 : IsMinimalDesc P S2) (g : Fin n → ℚ) : IsCircuit S1 g ↔ IsCircuit S2 g := by
  have hker12 : ∀ v : Fin n → ℚ, S1.A *ᵥ v = 0 ↔ S2.A *ᵥ v = 0 := fun v => by
    have h1m : S1.A *ᵥ v = 0 ↔ v ∈ affDir P := by rw [← h1.ker_eq_affDir]; rfl
    have h2m : S2.A *ᵥ v = 0 ↔ v ∈ affDir P := by rw [← h2.ker_eq_affDir]; rfl
    exact h1m.trans h2m.symm
  have hmap12 : ∀ i : Fin q1, ∃! j : Fin q2, {x ∈ P | (S1.B *ᵥ x) i = S1.d i} = {x ∈ P | (S2.B *ᵥ x) j = S2.d j} :=
    fun i => every_facet_of_minimalDesc h2 (h1.row_facet i)
  let σ : Fin q1 → Fin q2 := fun i => Classical.choose (hmap12 i)
  have hσ_spec : ∀ i : Fin q1, {x ∈ P | (S1.B *ᵥ x) i = S1.d i} = {x ∈ P | (S2.B *ᵥ x) (σ i) = S2.d (σ i)} :=
    fun i => (Classical.choose_spec (hmap12 i)).1
  have hmap21 : ∀ j : Fin q2, ∃! i : Fin q1, {x ∈ P | (S2.B *ᵥ x) j = S2.d j} = {x ∈ P | (S1.B *ᵥ x) i = S1.d i} :=
    fun j => every_facet_of_minimalDesc h1 (h2.row_facet j)
  let τ : Fin q2 → Fin q1 := fun j => Classical.choose (hmap21 j)
  have hτ_spec : ∀ j : Fin q2, {x ∈ P | (S2.B *ᵥ x) j = S2.d j} = {x ∈ P | (S1.B *ᵥ x) (τ j) = S1.d (τ j)} :=
    fun j => (Classical.choose_spec (hmap21 j)).1
  have hrow_equiv : ∀ i : Fin q1, ∀ v ∈ affDir P, (S1.B *ᵥ v) i = 0 ↔ (S2.B *ᵥ v) (σ i) = 0 := by
    intro i v hv
    have hk1 := facet_functional_ker_eq (S := S1) i (h1.row_facet i)
    have hfac2 : IsFacet P {x ∈ P | (S2.B *ᵥ x) (σ i) = S2.d (σ i)} := hσ_spec i ▸ h1.row_facet i
    have hk2 := facet_functional_ker_eq (S := S2) (σ i) hfac2
    have heq_sub :
        LinearMap.ker ({ toFun := fun w : affDir P => S1.B i ⬝ᵥ w.1
                         map_add' := fun a b => dotProduct_add _ a.1 b.1
                         map_smul' := fun r a => by simp [dotProduct_smul] } : affDir P →ₗ[ℚ] ℚ) =
        LinearMap.ker ({ toFun := fun w : affDir P => S2.B (σ i) ⬝ᵥ w.1
                         map_add' := fun a b => dotProduct_add _ a.1 b.1
                         map_smul' := fun r a => by simp [dotProduct_smul] } : affDir P →ₗ[ℚ] ℚ) := by
      rw [hk1, hk2, hσ_spec i]
    have hmem := SetLike.ext_iff.mp heq_sub ⟨v, hv⟩
    exact hmem
  have hσ_inj : Function.Injective σ := fun a b hab => by
    by_contra hne; exact h1.rows_distinct a b hne (by rw [hσ_spec a, hσ_spec b, hab])
  have hτ_inv : ∀ j : Fin q2, σ (τ j) = j := fun j => by
    by_contra hne; exact h2.rows_distinct (σ (τ j)) j hne (by rw [← hσ_spec (τ j), ← hτ_spec j])
  have hsupp_map : ∀ v : Fin n → ℚ, v ∈ affDir P →
      supp (S2.B *ᵥ v) = (supp (S1.B *ᵥ v)).image σ := by
    intro v hv
    ext j
    simp only [Finset.mem_image, mem_supp_iff]
    constructor
    · intro hj
      refine ⟨τ j, ?_, hτ_inv j⟩
      intro h0
      have := (hrow_equiv (τ j) v hv).mp h0
      rw [hτ_inv j] at this
      exact hj this
    · rintro ⟨i, hi, rfl⟩ h0; exact hi ((hrow_equiv i v hv).mpr h0)
  have hsupp_sub_iff : ∀ u v : Fin n → ℚ, u ∈ affDir P → v ∈ affDir P →
      (supp (S2.B *ᵥ u) ⊆ supp (S2.B *ᵥ v) ↔ supp (S1.B *ᵥ u) ⊆ supp (S1.B *ᵥ v)) := by
    intro u v hu hv
    rw [hsupp_map u hu, hsupp_map v hv]
    exact Finset.image_subset_image_iff hσ_inj
  have hsupp_eq_iff : ∀ u v : Fin n → ℚ, u ∈ affDir P → v ∈ affDir P →
      (supp (S2.B *ᵥ u) = supp (S2.B *ᵥ v) ↔ supp (S1.B *ᵥ u) = supp (S1.B *ᵥ v)) := by
    intro u v hu hv
    rw [hsupp_map u hu, hsupp_map v hv]
    exact (Finset.image_injective hσ_inj).eq_iff
  constructor
  · rintro ⟨hgA, hg0, hgmin⟩
    have hg_aff : g ∈ affDir P := by rw [← h1.ker_eq_affDir]; exact hgA
    refine ⟨(hker12 g).mp hgA, hg0, fun y hyA hy0 hsub => ?_⟩
    have hy_aff : y ∈ affDir P := by rw [← h2.ker_eq_affDir]; exact hyA
    rw [hsupp_sub_iff y g hy_aff hg_aff] at hsub
    rw [hsupp_eq_iff y g hy_aff hg_aff]
    exact hgmin y ((hker12 y).mpr hyA) hy0 hsub
  · rintro ⟨hgA, hg0, hgmin⟩
    have hg_aff : g ∈ affDir P := by rw [← h2.ker_eq_affDir]; exact hgA
    refine ⟨(hker12 g).mpr hgA, hg0, fun y hyA hy0 hsub => ?_⟩
    have hy_aff : y ∈ affDir P := by rw [← h1.ker_eq_affDir]; exact hyA
    rw [← hsupp_sub_iff y g hy_aff hg_aff] at hsub
    rw [← hsupp_eq_iff y g hy_aff hg_aff]
    exact hgmin y ((hker12 y).mp hyA) hy0 hsub

/-- Intrinsic set of circuits `C(P)` of a polyhedron `P ⊆ ℚ^n` (relative to any minimal
description `S` of `P`). -/
def IsPolyCircuit {n : ℕ} (P : Set (Fin n → ℚ)) (g : Fin n → ℚ) : Prop :=
  ∃ (p q : ℕ) (S : LinSys p q n), IsMinimalDesc P S ∧ IsCircuit S g

/-- For any minimal description `S` of `P`, `IsPolyCircuit P g ↔ IsCircuit S g`. -/
theorem isPolyCircuit_iff_isCircuit {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) (g : Fin n → ℚ) : IsPolyCircuit P g ↔ IsCircuit S g := by
  constructor
  · rintro ⟨p', q', S', hmin', hg⟩; exact (isCircuit_iff_of_isMinimalDesc hmin' hmin g).mp hg
  · intro hg; exact ⟨p, q, S, hmin, hg⟩

/-- Scaling by a nonzero rational preserves `IsPolyCircuit P`. -/
theorem isPolyCircuit_smul {n : ℕ} {P : Set (Fin n → ℚ)} {g : Fin n → ℚ} {c : ℚ} (hc : c ≠ 0)
    (hg : IsPolyCircuit P g) : IsPolyCircuit P (c • g) := by
  rcases hg with ⟨p, q, S, hmin, hcirc⟩
  exact ⟨p, q, S, hmin, isCircuit_smul hc hcirc⟩

/-- For any nonempty rational polyhedron `P` with a vertex (hence pointed), `IsPolyCircuit P` has
only finitely many 1D directions. -/
theorem finite_polyCircuit_directions {n : ℕ} {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P)
    (hne : P.Nonempty) (hv : ∃ v, IsVertex P v) : ∃ F : Finset (Fin n → ℚ),
      (∀ g ∈ F, IsPolyCircuit P g) ∧
      (∀ g : Fin n → ℚ, IsPolyCircuit P g → ∃ c : ℚ, c ≠ 0 ∧ ∃ f ∈ F, g = c • f) := by
  obtain ⟨p, q, S, hmin⟩ := exists_minimalDesc hP hne
  rcases hv with ⟨v, hv⟩
  have hpt : IsPointed S := hasVertex_implies_isPointed (hmin.poly_eq.symm ▸ hv)
  obtain ⟨F, hF_mem, hF_cov⟩ := finite_circuit_directions S hpt
  refine ⟨F, fun g hg => (isPolyCircuit_iff_isCircuit hmin g).mpr (hF_mem g hg), fun g hg => ?_⟩
  exact hF_cov g ((isPolyCircuit_iff_isCircuit hmin g).mp hg)

/-- Adding rows to a pointed `LinSys` preserves existing circuits (`C(A, B₁) ⊆ C(A, B₁; B₂)`). -/
theorem isCircuit_of_subRows {p q1 q2 n : ℕ} (S1 : LinSys p q1 n) (S2 : LinSys p q2 n)
    (hA : S1.A = S2.A) (hpt1 : IsPointed S1)
    (hrows : ∃ ι : Fin q1 → Fin q2, ∀ i : Fin q1, ∃ c : ℚ, c ≠ 0 ∧
      ∀ v : Fin n → ℚ, S1.A *ᵥ v = 0 → (S2.B *ᵥ v) (ι i) = c * (S1.B *ᵥ v) i)
    {g : Fin n → ℚ} (hg : IsCircuit S1 g) : IsCircuit S2 g := by
  rcases hrows with ⟨ι, hι⟩
  refine ⟨hA ▸ hg.1, hg.2.1, fun y hyA hy0 hsub => ?_⟩
  have hyA1 : S1.A *ᵥ y = 0 := hA ▸ hyA
  have hsub1 : supp (S1.B *ᵥ y) ⊆ supp (S1.B *ᵥ g) := by
    intro i hi
    rw [mem_supp_iff] at hi ⊢
    obtain ⟨c, hc0, hc_eq⟩ := hι i
    have h2y : (S2.B *ᵥ y) (ι i) ≠ 0 := by rw [hc_eq y hyA1]; exact mul_ne_zero hc0 hi
    have h2g : (S2.B *ᵥ g) (ι i) ≠ 0 := mem_supp_iff.mp (hsub (mem_supp_iff.mpr h2y))
    rw [hc_eq g hg.1] at h2g
    intro h0; rw [h0, mul_zero] at h2g; exact h2g rfl
  obtain ⟨r, rfl⟩ := circuit_support_sub_eq_smul hpt1 hg hyA1 hsub1
  have hr0 : r ≠ 0 := fun h0 => hy0 (by simp [h0])
  rw [Matrix.mulVec_smul, supp_smul hr0]

/-- Facet-inclusion monotonicity: if `P1` and `P2` are nonempty rational polyhedra with the same
affine hull direction (`affDir P1 = affDir P2`), `P1` has a vertex (pointed), and every facet of `P1`
has the same direction space as some facet of `P2`, then `IsPolyCircuit P1 g → IsPolyCircuit P2 g`. -/
theorem isPolyCircuit_mono_facets {n : ℕ} {P1 P2 : Set (Fin n → ℚ)}
    (hP1 : IsRationalPolyhedron P1) (hne1 : P1.Nonempty) (hv1 : ∃ v, IsVertex P1 v)
    (hP2 : IsRationalPolyhedron P2) (hne2 : P2.Nonempty) (haff : affDir P1 = affDir P2)
    (hfac : ∀ F1, IsFacet P1 F1 → ∃ F2, IsFacet P2 F2 ∧ affDir F1 = affDir F2)
    {g : Fin n → ℚ} (hg : IsPolyCircuit P1 g) : IsPolyCircuit P2 g := by
  obtain ⟨p1, q1, S1, hmin1⟩ := exists_minimalDesc hP1 hne1
  obtain ⟨p2, q2, S2, hmin2⟩ := exists_minimalDesc hP2 hne2
  rcases hv1 with ⟨v, hv⟩
  have hpt1 : IsPointed S1 := hasVertex_implies_isPointed (hmin1.poly_eq.symm ▸ hv)
  have hg1 : IsCircuit S1 g := (isPolyCircuit_iff_isCircuit hmin1 g).mp hg
  have hker_eq : ∀ v : Fin n → ℚ, S1.A *ᵥ v = 0 ↔ S2.A *ᵥ v = 0 := fun v => by
    have h1m : S1.A *ᵥ v = 0 ↔ v ∈ affDir P1 := by rw [← hmin1.ker_eq_affDir]; rfl
    have h2m : S2.A *ᵥ v = 0 ↔ v ∈ affDir P2 := by rw [← hmin2.ker_eq_affDir]; rfl
    rw [h1m, haff, ← h2m]
  have hrow_map : ∀ i : Fin q1, ∃ j : Fin q2, ∀ v ∈ affDir P1,
      (S1.B *ᵥ v) i = 0 ↔ (S2.B *ᵥ v) j = 0 := by
    intro i
    let F1 := {x ∈ P1 | (S1.B *ᵥ x) i = S1.d i}
    have hF1 := hmin1.row_facet i
    obtain ⟨F2, hF2, haffF⟩ := hfac F1 hF1
    obtain ⟨j, hj_eq, _⟩ := every_facet_of_minimalDesc hmin2 hF2
    refine ⟨j, fun v hv => ?_⟩
    have hk1 := facet_functional_ker_eq (S := S1) i hF1
    have hfac2 : IsFacet P2 {x ∈ P2 | (S2.B *ᵥ x) j = S2.d j} := hj_eq ▸ hF2
    have hk2 := facet_functional_ker_eq (S := S2) j hfac2
    let e : affDir P1 ≃ₗ[ℚ] affDir P2 := LinearEquiv.ofEq (affDir P1) (affDir P2) haff
    have hmem1 : (S1.B *ᵥ v) i = 0 ↔
        (⟨v, hv⟩ : affDir P1) ∈ Submodule.comap (affDir P1).subtype (affDir F1) := by
      rw [← hk1]; rfl
    have hmem2 : (S2.B *ᵥ v) j = 0 ↔
        (⟨v, haff ▸ hv⟩ : affDir P2) ∈
          Submodule.comap (affDir P2).subtype (affDir {x ∈ P2 | (S2.B *ᵥ x) j = S2.d j}) := by
      rw [← hk2]; rfl
    rw [hmem1, hmem2]
    change v ∈ affDir F1 ↔ v ∈ affDir {x ∈ P2 | (S2.B *ᵥ x) j = S2.d j}
    rw [← hj_eq, haffF]
  choose ι hι using hrow_map
  rw [isPolyCircuit_iff_isCircuit hmin2]
  refine ⟨(hker_eq g).mp hg1.1, hg1.2.1, fun y hyA hy0 hsub => ?_⟩
  have hyA1 : S1.A *ᵥ y = 0 := (hker_eq y).mpr hyA
  have hsub1 : supp (S1.B *ᵥ y) ⊆ supp (S1.B *ᵥ g) := by
    intro i hi
    rw [mem_supp_iff] at hi ⊢
    have hy_aff : y ∈ affDir P1 := by rw [← hmin1.ker_eq_affDir]; exact hyA1
    have hg_aff : g ∈ affDir P1 := by rw [← hmin1.ker_eq_affDir]; exact hg1.1
    have h2y : (S2.B *ᵥ y) (ι i) ≠ 0 := fun h => hi ((hι i y hy_aff).mpr h)
    have h2g : (S2.B *ᵥ g) (ι i) ≠ 0 := mem_supp_iff.mp (hsub (mem_supp_iff.mpr h2y))
    intro h0
    exact h2g ((hι i g hg_aff).mp h0)
  obtain ⟨r, rfl⟩ := circuit_support_sub_eq_smul hpt1 hg1 hyA1 hsub1
  have hr0 : r ≠ 0 := fun h0 => hy0 (by simp [h0])
  rw [Matrix.mulVec_smul, supp_smul hr0]

end MinimalDescriptions

/-! ## Section 3: Structural Inheritance Tools (Proposition 1, Lemma 1, Lemma 2) -/

section StructuralInheritance

/-- Left projection of `Fin (n1 + n2) → ℚ` onto `Fin n1 → ℚ`. -/
def splitLeft {n1 n2 : ℕ} (z : Fin (n1 + n2) → ℚ) : Fin n1 → ℚ := fun i => z (Fin.castAdd n2 i)

/-- Right projection of `Fin (n1 + n2) → ℚ` onto `Fin n2 → ℚ`. -/
def splitRight {n1 n2 : ℕ} (z : Fin (n1 + n2) → ℚ) : Fin n2 → ℚ := fun j => z (Fin.natAdd n1 j)

/-- Concatenation of `x : Fin n1 → ℚ` and `y : Fin n2 → ℚ` into `Fin (n1 + n2) → ℚ`. -/
def joinVec {n1 n2 : ℕ} (x : Fin n1 → ℚ) (y : Fin n2 → ℚ) : Fin (n1 + n2) → ℚ := Fin.addCases x y

/-- Left projection of a concatenated vector recovers `x`. -/
@[simp] theorem splitLeft_joinVec {n1 n2 : ℕ} (x : Fin n1 → ℚ) (y : Fin n2 → ℚ) :
    splitLeft (joinVec x y) = x := by ext i; simp [splitLeft, joinVec]
/-- Right projection of a concatenated vector recovers `y`. -/
@[simp] theorem splitRight_joinVec {n1 n2 : ℕ} (x : Fin n1 → ℚ) (y : Fin n2 → ℚ) :
    splitRight (joinVec x y) = y := by ext j; simp [splitRight, joinVec]
/-- Re-concatenating `splitLeft z` and `splitRight z` recovers `z`. -/
@[simp] theorem joinVec_split {n1 n2 : ℕ} (z : Fin (n1 + n2) → ℚ) :
    joinVec (splitLeft z) (splitRight z) = z := by
  ext k; induction k using Fin.addCases <;> simp [joinVec, splitLeft, splitRight]
/-- Linear map extracting the left block `Fin n1 → ℚ` of `Fin (n1 + n2) → ℚ`. -/
def splitLeftLM (n1 n2 : ℕ) : (Fin (n1 + n2) → ℚ) →ₗ[ℚ] (Fin n1 → ℚ) :=
  { toFun := splitLeft, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- Linear map extracting the right block `Fin n2 → ℚ` of `Fin (n1 + n2) → ℚ`. -/
def splitRightLM (n1 n2 : ℕ) : (Fin (n1 + n2) → ℚ) →ₗ[ℚ] (Fin n2 → ℚ) :=
  { toFun := splitRight, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- Left projection of `0` is `0`. -/
@[simp] theorem splitLeft_zero {n1 n2 : ℕ} : splitLeft (0 : Fin (n1 + n2) → ℚ) = 0 := rfl
/-- Right projection of `0` is `0`. -/
@[simp] theorem splitRight_zero {n1 n2 : ℕ} : splitRight (0 : Fin (n1 + n2) → ℚ) = 0 := rfl
/-- `splitLeft` distributes over `+`. -/
@[simp] theorem splitLeft_add {n1 n2 : ℕ} (u v : Fin (n1 + n2) → ℚ) :
    splitLeft (u + v) = splitLeft u + splitLeft v := rfl
/-- `splitRight` distributes over `+`. -/
@[simp] theorem splitRight_add {n1 n2 : ℕ} (u v : Fin (n1 + n2) → ℚ) :
    splitRight (u + v) = splitRight u + splitRight v := rfl
/-- `splitLeft` distributes over `•`. -/
@[simp] theorem splitLeft_smul {n1 n2 : ℕ} (c : ℚ) (u : Fin (n1 + n2) → ℚ) :
    splitLeft (c • u) = c • splitLeft u := rfl
/-- `splitRight` distributes over `•`. -/
@[simp] theorem splitRight_smul {n1 n2 : ℕ} (c : ℚ) (u : Fin (n1 + n2) → ℚ) :
    splitRight (c • u) = c • splitRight u := rfl
/-- Concatenating two zero vectors gives zero. -/
@[simp] theorem joinVec_zero {n1 n2 : ℕ} : joinVec (0 : Fin n1 → ℚ) (0 : Fin n2 → ℚ) = 0 := by
  ext k; rw [← joinVec_split (0 : Fin (n1 + n2) → ℚ)]; rfl

/-- Cartesian product `{z | splitLeft z ∈ P1 ∧ splitRight z ∈ P2}` in `ℚ^{n1 + n2}`. -/
def prodPoly {n1 n2 : ℕ} (P1 : Set (Fin n1 → ℚ)) (P2 : Set (Fin n2 → ℚ)) :
    Set (Fin (n1 + n2) → ℚ) :=
  {z | splitLeft z ∈ P1 ∧ splitRight z ∈ P2}

/-- Block-diagonal product of two linear systems `S1` and `S2`. -/
def prodSys {p1 q1 n1 p2 q2 n2 : ℕ} (S1 : LinSys p1 q1 n1) (S2 : LinSys p2 q2 n2) :
    LinSys (p1 + p2) (q1 + q2) (n1 + n2) where
  A := Matrix.of fun r c =>
    Fin.addCases (fun r1 => Fin.addCases (fun c1 => S1.A r1 c1) (fun _ => 0) c)
      (fun r2 => Fin.addCases (fun _ => 0) (fun c2 => S2.A r2 c2) c) r
  b := Fin.addCases S1.b S2.b
  B := Matrix.of fun r c =>
    Fin.addCases (fun r1 => Fin.addCases (fun c1 => S1.B r1 c1) (fun _ => 0) c)
      (fun r2 => Fin.addCases (fun _ => 0) (fun c2 => S2.B r2 c2) c) r
  d := Fin.addCases S1.d S2.d

private theorem prodBlock_mulVec {m1 m2 n1 n2 : ℕ} (M1 : Matrix (Fin m1) (Fin n1) ℚ)
    (M2 : Matrix (Fin m2) (Fin n2) ℚ) (z : Fin (n1 + n2) → ℚ) : (Matrix.of fun r c =>
      Fin.addCases (fun r1 => Fin.addCases (fun c1 => M1 r1 c1) (fun _ => 0) c)
        (fun r2 => Fin.addCases (fun _ => 0) (fun c2 => M2 r2 c2) c) r) *ᵥ z =
    Fin.addCases (M1 *ᵥ splitLeft z) (M2 *ᵥ splitRight z) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add]
  induction r using Fin.addCases with
  | left r1 =>
    simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.mulVec, dotProduct, splitLeft]
  | right r2 =>
    simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.mulVec, dotProduct, splitRight]

/-- `A` matrix-vector product for `prodSys S1 S2`. -/
theorem prodSys_mulVec_A {p1 q1 n1 p2 q2 n2 : ℕ} (S1 : LinSys p1 q1 n1) (S2 : LinSys p2 q2 n2)
    (z : Fin (n1 + n2) → ℚ) : (prodSys S1 S2).A *ᵥ z = Fin.addCases (S1.A *ᵥ splitLeft z) (S2.A *ᵥ splitRight z) :=
  prodBlock_mulVec S1.A S2.A z

/-- `B` matrix-vector product for `prodSys S1 S2`. -/
theorem prodSys_mulVec_B {p1 q1 n1 p2 q2 n2 : ℕ} (S1 : LinSys p1 q1 n1) (S2 : LinSys p2 q2 n2)
    (z : Fin (n1 + n2) → ℚ) : (prodSys S1 S2).B *ᵥ z = Fin.addCases (S1.B *ᵥ splitLeft z) (S2.B *ᵥ splitRight z) :=
  prodBlock_mulVec S1.B S2.B z

/-- The feasible set of `prodSys S1 S2` is `prodPoly S1.poly S2.poly`. -/
theorem prodSys_poly {p1 q1 n1 p2 q2 n2 : ℕ} (S1 : LinSys p1 q1 n1) (S2 : LinSys p2 q2 n2) :
    (prodSys S1 S2).poly = prodPoly S1.poly S2.poly := by
  ext z
  simp only [LinSys.poly, prodPoly, Set.mem_ofPred_eq]
  rw [prodSys_mulVec_A, prodSys_mulVec_B]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨?_, fun i1 => ?_⟩, ⟨?_, fun i2 => ?_⟩⟩
    · ext r1; dsimp only [prodSys] at hA; simpa [Fin.addCases_left] using congrFun hA (Fin.castAdd p2 r1)
    · simpa [prodSys, Fin.addCases_left] using hB (Fin.castAdd q2 i1)
    · ext r2; dsimp only [prodSys] at hA; simpa [Fin.addCases_right] using congrFun hA (Fin.natAdd p1 r2)
    · simpa [prodSys, Fin.addCases_right] using hB (Fin.natAdd q1 i2)
  · rintro ⟨⟨hA1, hB1⟩, ⟨hA2, hB2⟩⟩
    refine ⟨?_, fun i => ?_⟩
    · ext r
      induction r using Fin.addCases with
      | left r1 => simp [prodSys, Fin.addCases_left, congrFun hA1 r1]
      | right r2 => simp [prodSys, Fin.addCases_right, congrFun hA2 r2]
    · dsimp only [prodSys]
      induction i using Fin.addCases with
      | left i1 => simp only [Fin.addCases_left]; exact hB1 i1
      | right i2 => simp only [Fin.addCases_right]; exact hB2 i2

/-- Product of two pointed linear systems is pointed. -/
theorem prodSys_isPointed {p1 q1 n1 p2 q2 n2 : ℕ} {S1 : LinSys p1 q1 n1} {S2 : LinSys p2 q2 n2}
    (hpt1 : IsPointed S1) (hpt2 : IsPointed S2) : IsPointed (prodSys S1 S2) := by
  intro y hyA hyB
  rw [prodSys_mulVec_A] at hyA
  rw [prodSys_mulVec_B] at hyB
  have h1 : splitLeft y = 0 := hpt1 _
    (funext fun r1 => by
      change (S1.A *ᵥ splitLeft y) r1 = 0
      simpa [Fin.addCases_left] using congrFun hyA (Fin.castAdd p2 r1))
    (funext fun i1 => by
      change (S1.B *ᵥ splitLeft y) i1 = 0
      simpa [Fin.addCases_left] using congrFun hyB (Fin.castAdd q2 i1))
  have h2 : splitRight y = 0 := hpt2 _
    (funext fun r2 => by
      change (S2.A *ᵥ splitRight y) r2 = 0
      simpa [Fin.addCases_right] using congrFun hyA (Fin.natAdd p1 r2))
    (funext fun i2 => by
      change (S2.B *ᵥ splitRight y) i2 = 0
      simpa [Fin.addCases_right] using congrFun hyB (Fin.natAdd q1 i2))
  rw [← joinVec_split y, h1, h2, joinVec_zero]

private theorem supp_addCases_sub_iff {q1 q2 : ℕ} (u1 v1 : Fin q1 → ℚ) (u2 v2 : Fin q2 → ℚ) :
    supp (Fin.addCases u1 u2) ⊆ supp (Fin.addCases v1 v2) ↔ supp u1 ⊆ supp v1 ∧ supp u2 ⊆ supp v2 := by
  constructor
  · intro h
    refine ⟨fun i1 hi1 => ?_, fun i2 hi2 => ?_⟩
    · have h1 : u1 i1 ≠ 0 := mem_supp_iff.mp hi1
      have h2 := mem_supp_iff.mp (h (mem_supp_iff.mpr (by rw [Fin.addCases_left]; exact h1)))
      rw [Fin.addCases_left] at h2
      exact mem_supp_iff.mpr h2
    · have h1 : u2 i2 ≠ 0 := mem_supp_iff.mp hi2
      have h2 := mem_supp_iff.mp (h (mem_supp_iff.mpr (by rw [Fin.addCases_right]; exact h1)))
      rw [Fin.addCases_right] at h2
      exact mem_supp_iff.mpr h2
  · rintro ⟨h1, h2⟩ i hi
    rw [mem_supp_iff] at hi ⊢
    induction i using Fin.addCases with
    | left i1 =>
      simp only [Fin.addCases_left] at hi ⊢
      exact mem_supp_iff.mp (h1 (mem_supp_iff.mpr hi))
    | right i2 =>
      simp only [Fin.addCases_right] at hi ⊢
      exact mem_supp_iff.mp (h2 (mem_supp_iff.mpr hi))

private theorem supp_addCases_eq_iff {q1 q2 : ℕ} (u1 v1 : Fin q1 → ℚ) (u2 v2 : Fin q2 → ℚ) :
    supp (Fin.addCases u1 u2) = supp (Fin.addCases v1 v2) ↔ supp u1 = supp v1 ∧ supp u2 = supp v2 := by
  simp only [Finset.Subset.antisymm_iff, supp_addCases_sub_iff]; tauto

/-- **Proposition 1 (Borgwardt–Brugger, Product Circuits):** For pointed systems `S1, S2`, the
circuits of `prodSys S1 S2` are exactly `(C(S1) × {0}) ∪ ({0} × C(S2))`. -/
theorem prop1_circuits_prod {p1 q1 n1 p2 q2 n2 : ℕ} {S1 : LinSys p1 q1 n1} {S2 : LinSys p2 q2 n2}
    (hpt1 : IsPointed S1) (hpt2 : IsPointed S2) (g : Fin (n1 + n2) → ℚ) : IsCircuit (prodSys S1 S2) g ↔
      (IsCircuit S1 (splitLeft g) ∧ splitRight g = 0) ∨
      (splitLeft g = 0 ∧ IsCircuit S2 (splitRight g)) := by
  constructor
  · rintro ⟨hgA, hg0, hgMin⟩
    rw [prodSys_mulVec_A] at hgA
    have hgA1 : S1.A *ᵥ splitLeft g = 0 :=
      funext fun r1 => by simpa [Fin.addCases_left] using congrFun hgA (Fin.castAdd p2 r1)
    have hgA2 : S2.A *ᵥ splitRight g = 0 :=
      funext fun r2 => by simpa [Fin.addCases_right] using congrFun hgA (Fin.natAdd p1 r2)
    have hsplit_zero : splitLeft g = 0 ∨ splitRight g = 0 := by
      by_contra hboth
      push Not at hboth
      let y := joinVec (splitLeft g) (0 : Fin n2 → ℚ)
      have hyA : (prodSys S1 S2).A *ᵥ y = 0 := by
        rw [prodSys_mulVec_A]; ext r
        induction r using Fin.addCases <;> simp [y, hgA1]
      have hy0 : y ≠ 0 := fun h => hboth.1 (by simpa [y] using congrArg splitLeft h)
      have hsub : supp ((prodSys S1 S2).B *ᵥ y) ⊆ supp ((prodSys S1 S2).B *ᵥ g) := by
        rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_sub_iff]
        refine ⟨by simp [y], fun i2 hi2 => ?_⟩
        exfalso; simpa [y] using mem_supp_iff.mp hi2
      have heq := hgMin y hyA hy0 hsub
      rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_eq_iff] at heq
      have hB2_zero : S2.B *ᵥ splitRight g = 0 := by
        ext i2; by_contra hi2
        have hmem : i2 ∈ supp (S2.B *ᵥ splitRight g) := mem_supp_iff.mpr hi2
        rw [← heq.2] at hmem
        simpa [y] using mem_supp_iff.mp hmem
      exact hboth.2 (hpt2 _ hgA2 hB2_zero)
    rcases hsplit_zero with hg1 | hg2
    · refine Or.inr ⟨hg1, hgA2, fun h => hg0 (by rw [← joinVec_split g, hg1, h, joinVec_zero]), ?_⟩
      intro y2 hy2A hy20 hsub2
      let y := joinVec (0 : Fin n1 → ℚ) y2
      have hyA : (prodSys S1 S2).A *ᵥ y = 0 := by
        rw [prodSys_mulVec_A]; ext r
        induction r using Fin.addCases <;> simp [y, hy2A]
      have hy0 : y ≠ 0 := fun h => hy20 (by simpa [y] using congrArg splitRight h)
      have hsub : supp ((prodSys S1 S2).B *ᵥ y) ⊆ supp ((prodSys S1 S2).B *ᵥ g) := by
        rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_sub_iff]
        exact ⟨by simp [y, hg1], by simpa [y] using hsub2⟩
      have heq := hgMin y hyA hy0 hsub
      rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_eq_iff] at heq
      simpa [y] using heq.2
    · refine Or.inl ⟨⟨hgA1, fun h => hg0 (by rw [← joinVec_split g, h, hg2, joinVec_zero]), ?_⟩, hg2⟩
      intro y1 hy1A hy10 hsub1
      let y := joinVec y1 (0 : Fin n2 → ℚ)
      have hyA : (prodSys S1 S2).A *ᵥ y = 0 := by
        rw [prodSys_mulVec_A]; ext r
        induction r using Fin.addCases <;> simp [y, hy1A]
      have hy0 : y ≠ 0 := fun h => hy10 (by simpa [y] using congrArg splitLeft h)
      have hsub : supp ((prodSys S1 S2).B *ᵥ y) ⊆ supp ((prodSys S1 S2).B *ᵥ g) := by
        rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_sub_iff]
        exact ⟨by simpa [y] using hsub1, by simp [y, hg2]⟩
      have heq := hgMin y hyA hy0 hsub
      rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_eq_iff] at heq
      simpa [y] using heq.1
  · rintro (⟨⟨hg1A, hg10, hg1Min⟩, hg2⟩ | ⟨hg1, ⟨hg2A, hg20, hg2Min⟩⟩)
    · refine ⟨by
          rw [prodSys_mulVec_A, hg1A, hg2, Matrix.mulVec_zero]
          ext r; induction r using Fin.addCases with
          | left r1 => simp [Fin.addCases_left]
          | right r2 => simp [Fin.addCases_right],
        fun h => hg10 (by simp [h]), fun y hyA hy0 hsub => ?_⟩
      rw [prodSys_mulVec_A] at hyA
      have hy1A : S1.A *ᵥ splitLeft y = 0 :=
        funext fun r1 => by simpa [Fin.addCases_left] using congrFun hyA (Fin.castAdd p2 r1)
      have hy2A : S2.A *ᵥ splitRight y = 0 :=
        funext fun r2 => by simpa [Fin.addCases_right] using congrFun hyA (Fin.natAdd p1 r2)
      rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_sub_iff] at hsub
      have hy2_zero : splitRight y = 0 := by
        apply hpt2 _ hy2A
        ext i2; by_contra hi2
        have hmem := hsub.2 (mem_supp_iff.mpr hi2)
        simp [hg2] at hmem
      have hy10 : splitLeft y ≠ 0 := fun h => hy0 (by rw [← joinVec_split y, h, hy2_zero, joinVec_zero])
      rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_eq_iff]
      refine ⟨hg1Min _ hy1A hy10 hsub.1, by simp [hg2, hy2_zero]⟩
    · refine ⟨by
          rw [prodSys_mulVec_A, hg1, hg2A, Matrix.mulVec_zero]
          ext r; induction r using Fin.addCases with
          | left r1 => simp [Fin.addCases_left]
          | right r2 => simp [Fin.addCases_right],
        fun h => hg20 (by simp [h]), fun y hyA hy0 hsub => ?_⟩
      rw [prodSys_mulVec_A] at hyA
      have hy1A : S1.A *ᵥ splitLeft y = 0 :=
        funext fun r1 => by simpa [Fin.addCases_left] using congrFun hyA (Fin.castAdd p2 r1)
      have hy2A : S2.A *ᵥ splitRight y = 0 :=
        funext fun r2 => by simpa [Fin.addCases_right] using congrFun hyA (Fin.natAdd p1 r2)
      rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_sub_iff] at hsub
      have hy1_zero : splitLeft y = 0 := by
        apply hpt1 _ hy1A
        ext i1; by_contra hi1
        have hmem := hsub.1 (mem_supp_iff.mpr hi1)
        simp [hg1] at hmem
      have hy20 : splitRight y ≠ 0 := fun h => hy0 (by rw [← joinVec_split y, hy1_zero, h, joinVec_zero])
      rw [prodSys_mulVec_B, prodSys_mulVec_B, supp_addCases_eq_iff]
      refine ⟨by simp [hg1, hy1_zero], hg2Min _ hy2A hy20 hsub.2⟩

private theorem affDir_prodPoly_eq {n1 n2 : ℕ} {P1 : Set (Fin n1 → ℚ)} {P2 : Set (Fin n2 → ℚ)}
    (hne1 : P1.Nonempty) (hne2 : P2.Nonempty) : affDir (prodPoly P1 P2) =
      { carrier := {v | splitLeft v ∈ affDir P1 ∧ splitRight v ∈ affDir P2}
        add_mem' := fun ha hb => ⟨(affDir P1).add_mem ha.1 hb.1, (affDir P2).add_mem ha.2 hb.2⟩
        zero_mem' := ⟨(affDir P1).zero_mem, (affDir P2).zero_mem⟩
        smul_mem' := fun c _ ha => ⟨(affDir P1).smul_mem c ha.1, (affDir P2).smul_mem c ha.2⟩ } := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact ⟨Submodule.subset_span ⟨_, hx.1, _, hy.1, rfl⟩, Submodule.subset_span ⟨_, hx.2, _, hy.2, rfl⟩⟩
  · intro v ⟨hv1, hv2⟩
    rcases hne1 with ⟨x0, hx0⟩
    rcases hne2 with ⟨y0, hy0⟩
    have h1 : joinVec (splitLeft v) (0 : Fin n2 → ℚ) ∈ affDir (prodPoly P1 P2) := by
      have hgen : ∀ w ∈ affDir P1, joinVec w (0 : Fin n2 → ℚ) ∈ affDir (prodPoly P1 P2) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨a, ha, b, hb, rfl⟩
          have hsub : joinVec (a - b) (0 : Fin n2 → ℚ) = joinVec a y0 - joinVec b y0 := by
            ext k; induction k using Fin.addCases <;> simp [joinVec]
          rw [hsub]
          exact Submodule.subset_span ⟨joinVec a y0, ⟨by simpa, by simpa⟩, joinVec b y0, ⟨by simpa, by simpa⟩, rfl⟩
        | zero => rw [joinVec_zero]; exact (affDir (prodPoly P1 P2)).zero_mem
        | add u w _ _ hu hw =>
          have hadd : joinVec (u + w) (0 : Fin n2 → ℚ) = joinVec u 0 + joinVec w 0 := by
            ext k; induction k using Fin.addCases <;> simp [joinVec]
          rw [hadd]; exact (affDir (prodPoly P1 P2)).add_mem hu hw
        | smul c u _ hu =>
          have hsm : joinVec (c • u) (0 : Fin n2 → ℚ) = c • joinVec u 0 := by
            ext k; induction k using Fin.addCases <;> simp [joinVec]
          rw [hsm]; exact (affDir (prodPoly P1 P2)).smul_mem c hu
      exact hgen _ hv1
    have h2 : joinVec (0 : Fin n1 → ℚ) (splitRight v) ∈ affDir (prodPoly P1 P2) := by
      have hgen : ∀ w ∈ affDir P2, joinVec (0 : Fin n1 → ℚ) w ∈ affDir (prodPoly P1 P2) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨a, ha, b, hb, rfl⟩
          have hsub : joinVec (0 : Fin n1 → ℚ) (a - b) = joinVec x0 a - joinVec x0 b := by
            ext k; induction k using Fin.addCases <;> simp [joinVec]
          rw [hsub]
          exact Submodule.subset_span ⟨joinVec x0 a, ⟨by simpa, by simpa⟩, joinVec x0 b, ⟨by simpa, by simpa⟩, rfl⟩
        | zero => rw [joinVec_zero]; exact (affDir (prodPoly P1 P2)).zero_mem
        | add u w _ _ hu hw =>
          have hadd : joinVec (0 : Fin n1 → ℚ) (u + w) = joinVec 0 u + joinVec 0 w := by
            ext k; induction k using Fin.addCases <;> simp [joinVec]
          rw [hadd]; exact (affDir (prodPoly P1 P2)).add_mem hu hw
        | smul c u _ hu =>
          have hsm : joinVec (0 : Fin n1 → ℚ) (c • u) = c • joinVec 0 u := by
            ext k; induction k using Fin.addCases <;> simp [joinVec]
          rw [hsm]; exact (affDir (prodPoly P1 P2)).smul_mem c hu
      exact hgen _ hv2
    have hsum : joinVec (splitLeft v) (0 : Fin n2 → ℚ) + joinVec (0 : Fin n1 → ℚ) (splitRight v) = v := by
      ext k; induction k using Fin.addCases <;> simp [joinVec, splitLeft, splitRight]
    rw [← hsum]
    exact (affDir (prodPoly P1 P2)).add_mem h1 h2

private theorem affDim_prodPoly_eq {n1 n2 : ℕ} {P1 : Set (Fin n1 → ℚ)} {P2 : Set (Fin n2 → ℚ)}
    (hne1 : P1.Nonempty) (hne2 : P2.Nonempty) : affDim (prodPoly P1 P2) = affDim P1 + affDim P2 := by
  let W : Submodule ℚ (Fin (n1 + n2) → ℚ) :=
    { carrier := {v | splitLeft v ∈ affDir P1 ∧ splitRight v ∈ affDir P2}
      add_mem' := fun ha hb => ⟨(affDir P1).add_mem ha.1 hb.1, (affDir P2).add_mem ha.2 hb.2⟩
      zero_mem' := ⟨(affDir P1).zero_mem, (affDir P2).zero_mem⟩
      smul_mem' := fun c _ ha => ⟨(affDir P1).smul_mem c ha.1, (affDir P2).smul_mem c ha.2⟩ }
  let e : (affDir P1 × affDir P2) ≃ₗ[ℚ] W :=
    { toFun := fun ⟨u, v⟩ => ⟨joinVec u.1 v.1, by simp [W, u.2, v.2]⟩
      invFun := fun z => (⟨splitLeft z.1, z.2.1⟩, ⟨splitRight z.1, z.2.2⟩)
      left_inv := fun ⟨u, v⟩ => by ext <;> simp
      right_inv := fun z => Subtype.ext (joinVec_split z.1)
      map_add' := fun a b => by ext k; induction k using Fin.addCases <;> simp [joinVec]
      map_smul' := fun c a => by ext k; induction k using Fin.addCases <;> simp [joinVec] }
  have h1 : affDir (prodPoly P1 P2) = W := affDir_prodPoly_eq hne1 hne2
  unfold affDim
  rw [h1, ← e.finrank_eq, Module.finrank_prod]

private theorem isFacet_prod_left {n1 n2 : ℕ} {P1 F1 : Set (Fin n1 → ℚ)} {P2 : Set (Fin n2 → ℚ)}
    (hne1 : P1.Nonempty) (hne2 : P2.Nonempty) (hF1 : IsFacet P1 F1) :
    IsFacet (prodPoly P1 P2) (prodPoly F1 P2) := by
  rcases hF1 with ⟨hF1_ne, hF1_ss, ⟨_, hF1_eq⟩, hF1_dim⟩
  rcases hF1_eq with rfl | ⟨c, δ, hval, hEq⟩
  · exact absurd hF1_ne Set.not_nonempty_empty
  refine ⟨?_, ?_, ⟨fun z hz => ⟨hF1_ss.subset hz.1, hz.2⟩,
      Or.inr ⟨joinVec c (0 : Fin n2 → ℚ), δ, fun z hz => ?_, ?_⟩⟩,
    by rw [affDim_prodPoly_eq hF1_ne hne2, affDim_prodPoly_eq hne1 hne2]; omega⟩
  · rcases hF1_ne with ⟨x, hx⟩; rcases hne2 with ⟨y, hy⟩; exact ⟨joinVec x y, by simp [prodPoly, hx, hy]⟩
  · have hss : prodPoly F1 P2 ⊆ prodPoly P1 P2 := fun z hz => ⟨hF1_ss.subset hz.1, hz.2⟩
    rw [Set.ssubset_iff_of_subset hss]
    obtain ⟨x, hxP, hxF⟩ := Set.exists_of_ssubset hF1_ss
    rcases hne2 with ⟨y, hy⟩
    exact ⟨joinVec x y, by simp [prodPoly, hxP, hy], fun h => hxF (by simpa [prodPoly] using h.1)⟩
  · have hdot : joinVec c (0 : Fin n2 → ℚ) ⬝ᵥ z = c ⬝ᵥ splitLeft z := by
      simp [dotProduct, Fin.sum_univ_add, joinVec, splitLeft]
    rw [hdot]; exact hval _ hz.1
  · ext z
    have hdot : joinVec c (0 : Fin n2 → ℚ) ⬝ᵥ z = c ⬝ᵥ splitLeft z := by
      simp [dotProduct, Fin.sum_univ_add, joinVec, splitLeft]
    simp only [prodPoly, Set.mem_ofPred_eq, hdot]
    rw [hEq]; simp only [Set.mem_ofPred_eq]; tauto

private theorem isFacet_prod_right {n1 n2 : ℕ} {P1 : Set (Fin n1 → ℚ)} {P2 F2 : Set (Fin n2 → ℚ)}
    (hne1 : P1.Nonempty) (hne2 : P2.Nonempty) (hF2 : IsFacet P2 F2) :
    IsFacet (prodPoly P1 P2) (prodPoly P1 F2) := by
  rcases hF2 with ⟨hF2_ne, hF2_ss, ⟨_, hF2_eq⟩, hF2_dim⟩
  rcases hF2_eq with rfl | ⟨c, δ, hval, hEq⟩
  · exact absurd hF2_ne Set.not_nonempty_empty
  refine ⟨?_, ?_, ⟨fun z hz => ⟨hz.1, hF2_ss.subset hz.2⟩,
      Or.inr ⟨joinVec (0 : Fin n1 → ℚ) c, δ, fun z hz => ?_, ?_⟩⟩,
    by rw [affDim_prodPoly_eq hne1 hF2_ne, affDim_prodPoly_eq hne1 hne2]; omega⟩
  · rcases hne1 with ⟨x, hx⟩; rcases hF2_ne with ⟨y, hy⟩; exact ⟨joinVec x y, by simp [prodPoly, hx, hy]⟩
  · have hss : prodPoly P1 F2 ⊆ prodPoly P1 P2 := fun z hz => ⟨hz.1, hF2_ss.subset hz.2⟩
    rw [Set.ssubset_iff_of_subset hss]
    obtain ⟨y, hyP, hyF⟩ := Set.exists_of_ssubset hF2_ss
    rcases hne1 with ⟨x, hx⟩
    exact ⟨joinVec x y, by simp [prodPoly, hx, hyP], fun h => hyF (by simpa [prodPoly] using h.2)⟩
  · have hdot : joinVec (0 : Fin n1 → ℚ) c ⬝ᵥ z = c ⬝ᵥ splitRight z := by
      simp [dotProduct, Fin.sum_univ_add, joinVec, splitRight]
    rw [hdot]; exact hval _ hz.2
  · ext z
    have hdot : joinVec (0 : Fin n1 → ℚ) c ⬝ᵥ z = c ⬝ᵥ splitRight z := by
      simp [dotProduct, Fin.sum_univ_add, joinVec, splitRight]
    simp only [prodPoly, Set.mem_ofPred_eq, hdot]
    rw [hEq]; simp only [Set.mem_ofPred_eq]; tauto

/-- **Proposition 1 (Intrinsic `IsPolyCircuit` Form):** For minimal pointed systems `S1, S2`, the
intrinsic circuits of `prodPoly P1 P2` are `(C(P1) × {0}) ∪ ({0} × C(P2))`. -/
theorem prop1_polyCircuits_prod {p1 q1 n1 p2 q2 n2 : ℕ} {P1 : Set (Fin n1 → ℚ)}
    {P2 : Set (Fin n2 → ℚ)} {S1 : LinSys p1 q1 n1} {S2 : LinSys p2 q2 n2}
    (hmin1 : IsMinimalDesc P1 S1) (hmin2 : IsMinimalDesc P2 S2) (hpt1 : IsPointed S1) (hpt2 : IsPointed S2)
    (hne1 : P1.Nonempty) (hne2 : P2.Nonempty) (g : Fin (n1 + n2) → ℚ) : IsPolyCircuit (prodPoly P1 P2) g ↔
      (IsPolyCircuit P1 (splitLeft g) ∧ splitRight g = 0) ∨
      (splitLeft g = 0 ∧ IsPolyCircuit P2 (splitRight g)) := by
  have hminP : IsMinimalDesc (prodPoly P1 P2) (prodSys S1 S2) := by
    refine ⟨(prodSys_poly S1 S2).trans (by rw [hmin1.poly_eq, hmin2.poly_eq]), ?_, ?_, ?_⟩
    · rw [affDir_prodPoly_eq hne1 hne2]
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, prodSys_mulVec_A, Submodule.mem_mk,
        AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rw [← hmin1.ker_eq_affDir, LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext r1
          change (S1.A *ᵥ splitLeft v) r1 = 0
          simpa [Fin.addCases_left] using congrFun h (Fin.castAdd p2 r1)
        · rw [← hmin2.ker_eq_affDir, LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext r2
          change (S2.A *ᵥ splitRight v) r2 = 0
          simpa [Fin.addCases_right] using congrFun h (Fin.natAdd p1 r2)
      · rintro ⟨h1, h2⟩
        rw [← hmin1.ker_eq_affDir, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1
        rw [← hmin2.ker_eq_affDir, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
        ext r; induction r using Fin.addCases with
        | left r1 => simp [Fin.addCases_left, congrFun h1 r1]
        | right r2 => simp [Fin.addCases_right, congrFun h2 r2]
    · intro i
      induction i using Fin.addCases with
      | left i1 =>
        let F1 := {x ∈ P1 | (S1.B *ᵥ x) i1 = S1.d i1}
        have hEqF : {z ∈ prodPoly P1 P2 | ((prodSys S1 S2).B *ᵥ z) (Fin.castAdd q2 i1) =
            (prodSys S1 S2).d (Fin.castAdd q2 i1)} = prodPoly F1 P2 := by
          ext z
          simp only [Set.mem_ofPred_eq]
          rw [prodSys_mulVec_B]
          simp only [prodPoly, F1, prodSys, Set.mem_ofPred_eq, Fin.addCases_left]
          tauto
        rw [hEqF]; exact isFacet_prod_left hne1 hne2 (hmin1.row_facet i1)
      | right i2 =>
        let F2 := {y ∈ P2 | (S2.B *ᵥ y) i2 = S2.d i2}
        have hEqF : {z ∈ prodPoly P1 P2 | ((prodSys S1 S2).B *ᵥ z) (Fin.natAdd q1 i2) =
            (prodSys S1 S2).d (Fin.natAdd q1 i2)} = prodPoly P1 F2 := by
          ext z
          simp only [Set.mem_ofPred_eq]
          rw [prodSys_mulVec_B]
          simp only [prodPoly, F2, prodSys, Set.mem_ofPred_eq, Fin.addCases_right]
          tauto
        rw [hEqF]; exact isFacet_prod_right hne1 hne2 (hmin2.row_facet i2)
    · intro j1 j2 hjne heq
      obtain ⟨⟨xstar, hxstar_P, hxstar_lt⟩, _⟩ := S1.exists_relInt_and_affDir_eq_ker
        (hmin1.poly_eq.symm ▸ hne1) fun i => by
        obtain ⟨w, hwP, hwF⟩ := Set.exists_of_ssubset (hmin1.row_facet i).2.1
        refine ⟨w, hmin1.poly_eq ▸ hwP, lt_of_le_of_ne ((hmin1.poly_eq ▸ hwP).2 i) fun h => hwF ⟨hwP, h⟩⟩
      induction j1 using Fin.addCases with
      | left a1 =>
        induction j2 using Fin.addCases with
        | left a2 =>
          apply hmin1.rows_distinct a1 a2 (fun h => hjne (congrArg _ h))
          ext x; rcases hne2 with ⟨y0, hy0⟩
          have hz := congrArg (fun S => joinVec x y0 ∈ S) heq
          simp only [Set.mem_ofPred_eq] at hz
          rw [prodSys_mulVec_B] at hz
          simpa [prodSys, prodPoly, Fin.addCases_left, hy0] using hz
        | right b2 =>
          rcases (hmin2.row_facet b2).1 with ⟨y2, hy2_P, hy2_b2⟩
          have hz := congrArg (fun S => joinVec xstar y2 ∈ S) heq
          simp only [Set.mem_ofPred_eq] at hz
          rw [prodSys_mulVec_B] at hz
          simp only [prodPoly, Set.mem_ofPred_eq, splitLeft_joinVec, splitRight_joinVec,
            prodSys, Fin.addCases_left, Fin.addCases_right] at hz
          have hright : (xstar ∈ P1 ∧ y2 ∈ P2) ∧ (S2.B *ᵥ y2) b2 = S2.d b2 :=
            ⟨⟨hmin1.poly_eq ▸ hxstar_P, hy2_P⟩, hy2_b2⟩
          rw [← hz] at hright; exact ne_of_lt (hxstar_lt a1) hright.2
      | right b1 =>
        induction j2 using Fin.addCases with
        | left a2 =>
          rcases (hmin2.row_facet b1).1 with ⟨y1, hy1_P, hy1_b1⟩
          have hz := congrArg (fun S => joinVec xstar y1 ∈ S) heq
          simp only [Set.mem_ofPred_eq] at hz
          rw [prodSys_mulVec_B] at hz
          simp only [prodPoly, Set.mem_ofPred_eq, splitLeft_joinVec, splitRight_joinVec,
            prodSys, Fin.addCases_left, Fin.addCases_right] at hz
          have hleft : (xstar ∈ P1 ∧ y1 ∈ P2) ∧ (S2.B *ᵥ y1) b1 = S2.d b1 :=
            ⟨⟨hmin1.poly_eq ▸ hxstar_P, hy1_P⟩, hy1_b1⟩
          rw [hz] at hleft; exact ne_of_lt (hxstar_lt a2) hleft.2
        | right b2 =>
          apply hmin2.rows_distinct b1 b2 (fun h => hjne (congrArg _ h))
          ext y; rcases hne1 with ⟨x0, hx0⟩
          have hz := congrArg (fun S => joinVec x0 y ∈ S) heq
          simp only [Set.mem_ofPred_eq] at hz
          rw [prodSys_mulVec_B] at hz
          simpa [prodSys, prodPoly, Fin.addCases_right, hx0] using hz
  rw [isPolyCircuit_iff_isCircuit hminP, prop1_circuits_prod hpt1 hpt2,
    isPolyCircuit_iff_isCircuit hmin1, isPolyCircuit_iff_isCircuit hmin2]

private theorem mem_convexHull_pair {n : ℕ} {u v z : Fin n → ℚ} :
    z ∈ convexHull ℚ ({u, v} : Set (Fin n → ℚ)) ↔
      ∃ a b : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ z = a • u + b • v := by
  constructor
  · intro hz
    let S : Set (Fin n → ℚ) := {w | ∃ a b : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ w = a • u + b • v}
    have hcv : Convex ℚ S := by
      rintro x ⟨a1, b1, ha1, hb1, hab1, rfl⟩ y ⟨a2, b2, ha2, hb2, hab2, rfl⟩ s t hs ht hst
      refine ⟨s * a1 + t * a2, s * b1 + t * b2, by positivity, by positivity, ?_, by module⟩
      calc s * a1 + t * a2 + (s * b1 + t * b2) = s * (a1 + b1) + t * (a2 + b2) := by ring
        _ = s * 1 + t * 1 := by rw [hab1, hab2]
        _ = 1 := by linarith
    exact convexHull_min (fun w hw => by
      rcases hw with rfl | rfl
      · exact ⟨1, 0, zero_le_one, le_rfl, by ring, by module⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, by ring, by module⟩) hcv hz
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact (convex_convexHull ℚ _) (subset_convexHull ℚ _ (by simp)) (subset_convexHull ℚ _ (by simp)) ha hb hab

/-- Adjoint functional `πᵀ *ᵥ c` satisfying `dualVec π c ⬝ᵥ x = c ⬝ᵥ π x`. -/
def dualVec {m n : ℕ} (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (c : Fin n → ℚ) : Fin m → ℚ :=
  fun k => c ⬝ᵥ π (Pi.single k 1)

/-- `dualVec π c ⬝ᵥ x = c ⬝ᵥ π x`. -/
theorem dualVec_dot {m n : ℕ} (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (c : Fin n → ℚ)
    (x : Fin m → ℚ) : dualVec π c ⬝ᵥ x = c ⬝ᵥ π x := by
  have hx : x = ∑ k : Fin m, x k • Pi.single k (1 : ℚ) := by
    ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc dualVec π c ⬝ᵥ x = ∑ k : Fin m, x k * (c ⬝ᵥ π (Pi.single k 1)) := by
        simp only [dualVec, dotProduct]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = c ⬝ᵥ ∑ k : Fin m, π (x k • Pi.single k 1) := by
        rw [dotProduct_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, dotProduct_smul, smul_eq_mul]
    _ = c ⬝ᵥ π x := by rw [← map_sum, ← hx]

private def snocRow {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℚ) (a : Fin m → ℚ) :
    Matrix (Fin (p + 1)) (Fin m) ℚ :=
  Matrix.of fun r => if h : r.val < p then M ⟨r.val, h⟩ else a

private def snocVec {p : ℕ} (b : Fin p → ℚ) (β : ℚ) : Fin (p + 1) → ℚ :=
  fun r => if h : r.val < p then b ⟨r.val, h⟩ else β

private theorem snocRow_mulVec_cast {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℚ) (a : Fin m → ℚ)
    (x : Fin m → ℚ) (i : Fin p) : (snocRow M a *ᵥ x) ⟨i.val, by omega⟩ = (M *ᵥ x) i := by
  change (snocRow M a ⟨i.val, by omega⟩) ⬝ᵥ x = M i ⬝ᵥ x
  rw [snocRow, of_row_dot]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

private theorem snocRow_mulVec_last {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℚ) (a : Fin m → ℚ)
    (x : Fin m → ℚ) : (snocRow M a *ᵥ x) ⟨p, by omega⟩ = a ⬝ᵥ x := by
  change (snocRow M a ⟨p, by omega⟩) ⬝ᵥ x = a ⬝ᵥ x
  have hnot : ¬ (p < p) := by omega
  rw [snocRow, of_row_dot]
  simp only [hnot, ↓reduceDIte]

private theorem addEqSys_poly {p q m : ℕ} (S : LinSys p q m) (a : Fin m → ℚ) (β : ℚ) :
    (⟨snocRow S.A a, snocVec S.b β, S.B, S.d⟩ : LinSys (p + 1) q m).poly =
      {x ∈ S.poly | a ⬝ᵥ x = β} := by
  ext x
  simp only [LinSys.poly, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨funext fun i => ?_, hB⟩, ?_⟩
    · have hi := congrFun hA ⟨i.val, by omega⟩
      rw [snocRow_mulVec_cast] at hi
      simpa [snocVec, i.isLt] using hi
    · have hl := congrFun hA ⟨p, by omega⟩
      have hnot : ¬ (p < p) := by omega
      rw [snocRow_mulVec_last] at hl
      simpa [snocVec, hnot] using hl
  · rintro ⟨⟨hA, hB⟩, hax⟩
    refine ⟨funext fun r => ?_, hB⟩
    by_cases hr : r.val < p
    · have hreq : r = ⟨(⟨r.val, hr⟩ : Fin p).val, by omega⟩ := Fin.ext rfl
      rw [hreq, snocRow_mulVec_cast]
      simpa [snocVec, hr] using congrFun hA ⟨r.val, hr⟩
    · have hreq : r = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hreq, snocRow_mulVec_last]
      simpa [snocVec, hr] using hax

/-- Every edge direction of a linear projection `π '' S.poly` of a pointed nonempty polyhedron
is the image under `π` of an edge direction of `S.poly` (hence of a circuit of `S`). -/
theorem lemma1_edgeDir_inherited {p q m n : ℕ} (S : LinSys p q m) (hpt : IsPointed S)
    (hne : S.poly.Nonempty) (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) {g : Fin n → ℚ} (hg : IsEdgeDir (π '' S.poly) g) :
    ∃ g' : Fin m → ℚ, IsEdgeDir S.poly g' ∧ IsCircuit S g' ∧ π g' = g := by
  rcases hg with ⟨_, ⟨r, hr, c, hc, rfl⟩ | ⟨u, v, ⟨huv_ne, huV, hvV, hFace⟩, c, hc, rfl⟩⟩
  · obtain ⟨R, hR_ext, hR_cov⟩ := finite_extremeRay_directions S hpt hne
    obtain ⟨V, hV_cov⟩ := finite_vertices S
    have hV_ne : V.Nonempty := by
      obtain ⟨v0, hv0⟩ := exists_vertex_of_pointed_nonempty S hpt hne
      exact ⟨v0, (hV_cov v0).mpr hv0⟩
    let eR : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let S_W : LinSys 0 R.card n := ⟨0, 0, Matrix.of fun j => π (eR j).1, 0⟩
    have hW0 : (0 : Fin n → ℚ) ∈ S_W.poly :=
      ⟨funext fun i => Fin.elim0 i, fun j => by change (S_W.B *ᵥ 0) j ≤ 0; simp⟩
    have hr_cone : ∃ a : Fin R.card → ℚ, (∀ j, 0 ≤ a j) ∧
        ∑ j : Fin R.card, a j • π (eR j).1 = r := by
      by_cases hfor : ∀ w ∈ S_W.poly, r ⬝ᵥ w ≤ 0
      · obtain ⟨_, a, ha_nn, hMa, _⟩ := (linSys_farkas_affine_iff S_W ⟨0, hW0⟩ r 0).mp hfor
        refine ⟨a, ha_nn, ?_⟩
        rw [← hMa]; ext k
        simp only [S_W, Matrix.transpose_zero, Matrix.zero_mulVec, zero_add,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm (a j) (π (eR j).1 k)
      · push Not at hfor
        rcases hfor with ⟨w, hwW, hwr_pos⟩
        rw [dotProduct_comm] at hwr_pos
        let vals := V.image fun x => w ⬝ᵥ π x
        obtain ⟨M_w, _, hM_max⟩ := vals.exists_max_image id (hV_ne.image _)
        rcases hne with ⟨x0, hx0⟩
        let t : ℚ := max 0 ((M_w - w ⬝ᵥ π x0 + 1) / (w ⬝ᵥ r))
        have hmem_P : π x0 + t • r ∈ π '' S.poly := hr.2.1 (π x0) ⟨x0, hx0, rfl⟩ t (le_max_left 0 _)
        rcases hmem_P with ⟨z, hzP, hz_eq⟩
        rw [pointed_polyhedron_eq_conv_vertices_add_rec S hpt ⟨x0, hx0⟩] at hzP
        rcases hzP with ⟨zV, hzV, zR, hzR, rfl⟩
        have hV_le : w ⬝ᵥ π zV ≤ M_w := by
          let ψ : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
            { toFun := fun x => w ⬝ᵥ π x
              map_add' := fun a b => by rw [map_add, dotProduct_add]
              map_smul' := fun s a => by dsimp; rw [map_smul, dotProduct_smul, smul_eq_mul] }
          change zV ∈ ψ ⁻¹' Set.Iic M_w
          exact convexHull_min (fun x hx => hM_max (w ⬝ᵥ π x)
            (Finset.mem_image.mpr ⟨x, (hV_cov x).mpr hx, rfl⟩))
            ((convex_Iic M_w).linear_preimage ψ) hzV
        have hR_le : w ⬝ᵥ π zR ≤ 0 := by
          rw [S.recSet_eq_recCone ⟨x0, hx0⟩, pointed_hcone_eq_hull_extremeRays S hpt ⟨x0, hx0⟩] at hzR
          change zR ∈ PointedCone.hull ℚ {x | IsExtremeRay S.poly x} at hzR
          rw [PointedCone.mem_hull_set] at hzR
          rcases hzR with ⟨fc, hsupp, hnn, rfl⟩
          rw [Finsupp.sum, map_sum, dotProduct_sum]
          refine Finset.sum_nonpos fun u hu => ?_
          rw [map_smul, dotProduct_smul, smul_eq_mul]
          obtain ⟨d, hd_pos, r0, hr0, hu_eq⟩ := hR_cov u (hsupp hu)
          obtain ⟨j, hj⟩ := eR.surjective ⟨r0, hr0⟩
          have hjw : (S_W.B *ᵥ w) j ≤ 0 := hwW.2 j
          change S_W.B j ⬝ᵥ w ≤ 0 at hjw
          rw [show S_W.B = Matrix.of _ from rfl, of_row_dot, hj, dotProduct_comm] at hjw
          have hmul_u : w ⬝ᵥ π u = d * (w ⬝ᵥ π r0) := by rw [hu_eq, map_smul, dotProduct_smul, smul_eq_mul]
          rw [hmul_u]
          exact mul_nonpos_of_nonneg_of_nonpos (hnn u) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd_pos) hjw)
        have hw_sum : w ⬝ᵥ (π zV + π zR) ≤ M_w := by rw [dotProduct_add]; linarith
        have hw_lhs : w ⬝ᵥ (π x0 + t • r) ≤ M_w := by
          change π (zV + zR) = π x0 + t • r at hz_eq
          rw [← map_add, hz_eq] at hw_sum; exact hw_sum
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hw_lhs
        have hge := le_max_right (0 : ℚ) ((M_w - w ⬝ᵥ π x0 + 1) / (w ⬝ᵥ r))
        have hmul := mul_le_mul_of_nonneg_right hge (le_of_lt hwr_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hwr_pos)] at hmul
        linarith
    rcases hr_cone with ⟨a, ha_nn, ha_sum⟩
    have hex_j : ∃ j : Fin R.card, a j • π (eR j).1 ≠ 0 := by
      by_contra hno; push Not at hno
      exact hr.1 (by rw [← ha_sum]; exact Finset.sum_eq_zero fun j _ => hno j)
    rcases hex_j with ⟨j0, hj0_ne⟩
    have hr_rec : ∀ T : Finset (Fin R.card), (∑ j ∈ T, a j • π (eR j).1) ∈ recSet (π '' S.poly) := by
      intro T x ⟨z, hz, hzx⟩ t ht
      refine ⟨z + t • ∑ j ∈ T, a j • (eR j).1, ?_, by
        simp only [map_add, map_sum, map_smul, Finset.smul_sum, smul_smul, hzx]⟩
      have hT_rec : (∑ j ∈ T, a j • (eR j).1) ∈ recSet S.poly := by
        rw [S.recSet_eq_recCone hne]
        refine ⟨?_, fun i => ?_⟩
        · simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
          exact Finset.sum_eq_zero fun j _ => by
            have hjr := (S.recSet_eq_recCone hne) ▸ (hR_ext _ (eR j).2).2.1
            rw [hjr.1, smul_zero]
        · simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha_nn j)
            (((S.recSet_eq_recCone hne) ▸ (hR_ext _ (eR j).2).2.1).2 i)
      exact hT_rec z hz t ht
    have hsplit : a j0 • π (eR j0).1 + ∑ j ∈ Finset.univ.erase j0, a j • π (eR j).1 = r := by
      rw [← ha_sum]; exact Finset.add_sum_erase _ (fun j => a j • π (eR j).1) (Finset.mem_univ j0)
    have hj0_rec : a j0 • π (eR j0).1 ∈ recSet (π '' S.poly) := by simpa using hr_rec {j0}
    obtain ⟨b1, _, hb1_nn, _, hb1_eq, _⟩ := hr.2.2 _ hj0_rec _ (hr_rec (Finset.univ.erase j0)) hsplit
    have ha0_pos : 0 < a j0 := lt_of_le_of_ne (ha_nn j0) fun h => hj0_ne (by simp [← h])
    have hb1_pos : 0 < b1 := lt_of_le_of_ne hb1_nn fun h => hj0_ne (by rw [hb1_eq, ← h, zero_smul])
    let r0 := (eR j0).1
    have hr0_ext : IsExtremeRay S.poly r0 := hR_ext _ (eR j0).2
    let k : ℚ := c * (a j0 / b1)
    have hk_ne : k ≠ 0 := mul_ne_zero hc (ne_of_gt (div_pos ha0_pos hb1_pos))
    refine ⟨k • r0, ⟨smul_ne_zero hk_ne hr0_ext.1, Or.inl ⟨r0, hr0_ext, k, hk_ne, rfl⟩⟩,
      isEdgeDir_isCircuit ⟨smul_ne_zero hk_ne hr0_ext.1, Or.inl ⟨r0, hr0_ext, k, hk_ne, rfl⟩⟩, ?_⟩
    rw [map_smul]
    have hinv : (a j0)⁻¹ • (a j0 • π r0) = π r0 := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ha0_pos), one_smul]
    calc k • π r0 = k • ((a j0)⁻¹ • (a j0 • π r0)) := by rw [hinv]
      _ = k • ((a j0)⁻¹ • (b1 • r)) := by dsimp only [r0]; rw [hb1_eq]
      _ = (k * (a j0)⁻¹ * b1) • r := by rw [smul_smul, smul_smul, mul_assoc]
      _ = c • r := by congr 1; simp only [k]; field_simp [ne_of_gt ha0_pos, ne_of_gt hb1_pos]
  · rcases huV with ⟨huP, _, huFace⟩
    rcases huFace with h_emp | ⟨cu, δu, hvalu, hEqu⟩
    · exfalso
      have hmem : u ∈ ({u} : Set (Fin n → ℚ)) := rfl
      rw [h_emp] at hmem; exact Set.notMem_empty u hmem
    let S_u : LinSys (p + 1) q m := ⟨snocRow S.A (dualVec π cu), snocVec S.b δu, S.B, S.d⟩
    have hSu_poly : S_u.poly = {x ∈ S.poly | cu ⬝ᵥ π x = δu} := by rw [addEqSys_poly]; ext x; simp [dualVec_dot]
    have hSu_face : IsFace S.poly S_u.poly := by
      rw [hSu_poly]
      refine ⟨fun _ hx => hx.1, Or.inr ⟨dualVec π cu, δu, fun x hx => ?_, ?_⟩⟩
      · rw [dualVec_dot]; exact hvalu (π x) ⟨x, hx, rfl⟩
      · ext x; simp [dualVec_dot]
    have hSu_pt : IsPointed S_u := fun y hyA hyB => hpt y
      (funext fun i => by
        have hi := congrFun hyA ⟨i.val, by omega⟩
        change (snocRow S.A (dualVec π cu) *ᵥ y) ⟨i.val, by omega⟩ = 0 at hi
        rwa [snocRow_mulVec_cast] at hi) hyB
    have hSu_ne : S_u.poly.Nonempty := by
      rcases huP with ⟨u0, hu0, hu0_eq⟩
      rw [hSu_poly]; refine ⟨u0, hu0, ?_⟩
      have hmem : π u0 ∈ ({u} : Set (Fin n → ℚ)) := hu0_eq
      rw [hEqu] at hmem; exact hmem.2
    obtain ⟨u', hu'V⟩ := exists_vertex_of_pointed_nonempty S_u hSu_pt hSu_ne
    have hu'V_S : IsVertex S.poly u' := ⟨hSu_face.1 hu'V.1, isFace_trans S hSu_face hu'V.2⟩
    have hπu' : π u' = u := by
      have hu'_su := hSu_poly ▸ hu'V.1
      have hmem : π u' ∈ {y ∈ π '' S.poly | cu ⬝ᵥ y = δu} := ⟨⟨u', hu'_su.1, rfl⟩, hu'_su.2⟩
      rw [← hEqu] at hmem; exact hmem
    rcases hvV.1 with ⟨v0, hv0_S, hπv0⟩
    rcases hFace with ⟨hF_sub, hF_eq⟩
    rcases hF_eq with h_emp | ⟨cf, δf, hvalf, hEqf⟩
    · have : u ∈ convexHull ℚ ({u, v} : Set (Fin n → ℚ)) := subset_convexHull ℚ _ (by simp)
      rw [h_emp] at this; exact absurd this (Set.notMem_empty _)
    have hcfu : cf ⬝ᵥ u = δf := (hEqf ▸ subset_convexHull ℚ _ (by simp : u ∈ ({u, v} : Set _))).2
    have hcfv : cf ⬝ᵥ v = δf := (hEqf ▸ subset_convexHull ℚ _ (by simp : v ∈ ({u, v} : Set _))).2
    let eqSet := Finset.univ.filter fun i : Fin q => (S.B *ᵥ u') i = S.d i
    let eEq : Fin eqSet.card ≃ eqSet := (Fintype.equivFinOfCardEq (Fintype.card_coe eqSet)).symm
    let S_T : LinSys (p + 1) eqSet.card m := ⟨snocRow S.A (dualVec π cf), 0, Matrix.of fun j => S.B (eEq j).1, 0⟩
    have hST_mem_iff : ∀ z : Fin m → ℚ, z ∈ S_T.poly ↔
        S.A *ᵥ z = 0 ∧ cf ⬝ᵥ π z = 0 ∧ ∀ i ∈ eqSet, (S.B *ᵥ z) i ≤ 0 := fun z => by
      simp only [LinSys.poly, Set.mem_ofPred_eq, S_T]
      constructor
      · rintro ⟨hA, hB⟩
        refine ⟨funext fun i => ?_, ?_, fun i hi => ?_⟩
        · have hi := congrFun hA ⟨i.val, by omega⟩
          change (snocRow S.A (dualVec π cf) *ᵥ z) ⟨i.val, by omega⟩ = 0 at hi
          rwa [snocRow_mulVec_cast] at hi
        · have hl := congrFun hA ⟨p, by omega⟩
          change (snocRow S.A (dualVec π cf) *ᵥ z) ⟨p, by omega⟩ = 0 at hl
          rw [snocRow_mulVec_last, dualVec_dot] at hl; exact hl
        · obtain ⟨j, hj⟩ := eEq.surjective ⟨i, hi⟩
          have hjB := hB j
          change (Matrix.of fun k => S.B (eEq k).1) j ⬝ᵥ z ≤ 0 at hjB
          rw [of_row_dot, hj] at hjB; exact hjB
      · rintro ⟨hA, hcfz, hB⟩
        refine ⟨funext fun r => ?_, fun j => ?_⟩
        · change (snocRow S.A (dualVec π cf) *ᵥ z) r = 0
          by_cases hr : r.val < p
          · have hreq : r = ⟨(⟨r.val, hr⟩ : Fin p).val, by omega⟩ := Fin.ext rfl
            rw [hreq, snocRow_mulVec_cast]
            exact congrFun hA ⟨r.val, hr⟩
          · have hreq : r = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hreq, snocRow_mulVec_last, dualVec_dot]; exact hcfz
        · change (Matrix.of fun k => S.B (eEq k).1) j ⬝ᵥ z ≤ 0; rw [of_row_dot]; exact hB _ (eEq j).2
    have hST_rec_eq : S_T.recCone = S_T.poly := by ext z; simp [LinSys.recCone, LinSys.poly, S_T]
    have hST_0 : (0 : Fin m → ℚ) ∈ S_T.poly := (hST_mem_iff 0).mpr ⟨by simp, by simp, fun _ _ => by simp⟩
    have hST_pt : IsPointed S_T := by
      intro z hzA hzB
      have hzT : z ∈ S_T.poly := ⟨hzA, fun j => le_of_eq (congrFun hzB j)⟩
      have hnegT : -z ∈ S_T.poly := ⟨by rw [Matrix.mulVec_neg, hzA, neg_zero],
        fun j => by
          change (S_T.B *ᵥ (-z)) j ≤ 0
          rw [Matrix.mulVec_neg, Pi.neg_apply, congrFun hzB j]
          simp⟩
      have hz_mem := (hST_mem_iff z).mp hzT
      have hn_mem := (hST_mem_iff (-z)).mp hnegT
      have hu'_bas := ((isVertex_iff_feasible_basicSol S u').mp hu'V_S).2
      refine hu'_bas.2 z hz_mem.1 fun i hi => le_antisymm (hz_mem.2.2 i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) ?_
      have := hn_mem.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      rw [Matrix.mulVec_neg, Pi.neg_apply] at this; linarith
    have hv0_u'_T : v0 - u' ∈ S_T.poly := by
      refine (hST_mem_iff (v0 - u')).mpr ⟨by rw [Matrix.mulVec_sub, hv0_S.1, hu'V_S.1.1, sub_self],
        by rw [map_sub, dotProduct_sub, hπv0, hπu', hcfv, hcfu, sub_self], fun i hi => ?_⟩
      rw [Matrix.mulVec_sub, Pi.sub_apply, (Finset.mem_filter.mp hi).2]
      linarith [hv0_S.2 i]
    have hex_r : ∃ r : Fin m → ℚ, IsExtremeRay S_T.poly r ∧ π r ≠ 0 := by
      have hv0_hull : v0 - u' ∈ (PointedCone.hull ℚ {r | IsExtremeRay S_T.poly r} :
          Set (Fin m → ℚ)) := by
        rw [← pointed_hcone_eq_hull_extremeRays S_T hST_pt ⟨0, hST_0⟩, hST_rec_eq]
        exact hv0_u'_T
      by_contra hno; push Not at hno
      change v0 - u' ∈ PointedCone.hull ℚ {r | IsExtremeRay S_T.poly r} at hv0_hull
      rw [PointedCone.mem_hull_set] at hv0_hull
      rcases hv0_hull with ⟨fc, hsupp, _, hsum⟩
      have hzero : π (v0 - u') = 0 := by
        rw [← hsum, Finsupp.sum, map_sum]
        exact Finset.sum_eq_zero fun r hr => by rw [map_smul, hno r (hsupp hr), smul_zero]
      rw [map_sub, hπv0, hπu'] at hzero
      exact huv_ne.symm (sub_eq_zero.mp hzero)
    rcases hex_r with ⟨r, hr_ext, hπr_ne⟩
    have hr_T : r ∈ S_T.poly := by
      rw [← hST_rec_eq, ← S_T.recSet_eq_recCone ⟨0, hST_0⟩]
      exact hr_ext.2.1
    have hr_m := (hST_mem_iff r).mp hr_T
    let posRows := Finset.univ.filter fun i : Fin q => (S.B *ᵥ u') i < S.d i ∧ 0 < (S.B *ᵥ r) i
    have hpos_ne : posRows.Nonempty := by
      by_contra hno
      have hall : ∀ i : Fin q, (S.B *ᵥ r) i ≤ 0 := fun i => by
        by_cases hi : (S.B *ᵥ u') i = S.d i
        · exact hr_m.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        · by_contra hgt; push Not at hgt
          exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hu'V_S.1.2 i) hi, hgt⟩⟩
      have hr_rec : r ∈ recSet S.poly := (S.recSet_eq_recCone hne).symm ▸ ⟨hr_m.1, hall⟩
      obtain ⟨k0, hk0⟩ : ∃ k0 : Fin n, π r k0 ≠ 0 := by by_contra hk; push Not at hk; exact hπr_ne (funext hk)
      let B : ℚ := max |u k0| |v k0|
      let t : ℚ := (B + |u k0| + 1) / |π r k0|
      have ht_pos : 0 < t := div_pos (by linarith [le_max_left |u k0| |v k0|, abs_nonneg (u k0)]) (abs_pos.mpr hk0)
      have hmem_F : π (u' + t • r) ∈ convexHull ℚ ({u, v} : Set (Fin n → ℚ)) := by
        rw [hEqf]
        refine ⟨⟨u' + t • r, hr_rec u' hu'V_S.1 t (le_of_lt ht_pos), rfl⟩, ?_⟩
        rw [map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hπu',
          hcfu, hr_m.2.1, mul_zero, add_zero]
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := mem_convexHull_pair.mp hmem_F
      have hbd : |π (u' + t • r) k0| ≤ B := by
        rw [hcomb, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        calc |a * u k0 + b * v k0| ≤ |a * u k0| + |b * v k0| := abs_add_le _ _
          _ = a * |u k0| + b * |v k0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * B + b * B := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = B := by rw [← add_mul, hab, one_mul]
      have hlow : B + 1 ≤ |π (u' + t • r) k0| := by
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπu']
        have h1 : t * |π r k0| - |u k0| ≤ |u k0 + t * π r k0| := by
          have this := abs_add_le (u k0 + t * π r k0) (-(u k0))
          rw [add_neg_cancel_comm, abs_neg, abs_mul, abs_of_pos ht_pos] at this
          linarith
        have hmul : t * |π r k0| = B + |u k0| + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hk0)
        linarith
      linarith
    let ratio (i : Fin q) : ℚ := (S.d i - (S.B *ᵥ u') i) / (S.B *ᵥ r) i
    obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image posRows ratio hpos_ne
    have hi0_lt : (S.B *ᵥ u') i0 < S.d i0 := (Finset.mem_filter.mp hi0_mem).2.1
    have hi0_rpos : 0 < (S.B *ᵥ r) i0 := (Finset.mem_filter.mp hi0_mem).2.2
    let tStar : ℚ := ratio i0
    have htStar_pos : 0 < tStar := div_pos (by linarith) hi0_rpos
    let w : Fin m → ℚ := u' + tStar • r
    have hw_S : w ∈ S.poly := by
      refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu'V_S.1.1, hr_m.1, smul_zero, add_zero], fun i => ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hdi : 0 < (S.B *ᵥ r) i
      · by_cases heq : (S.B *ᵥ u') i = S.d i
        · exfalso; have := hr_m.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩); linarith
        · have hlt_i : (S.B *ᵥ u') i < S.d i := lt_of_le_of_ne (hu'V_S.1.2 i) heq
          have hle := hi0_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt_i, hdi⟩)
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hdi)
          rw [div_mul_cancel₀ _ (ne_of_gt hdi)] at hmul; linarith
      · push Not at hdi; linarith [hu'V_S.1.2 i, mul_nonpos_of_nonneg_of_nonpos (le_of_lt htStar_pos) hdi]
    have hwi0 : (S.B *ᵥ w) i0 = S.d i0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : tStar * (S.B *ᵥ r) i0 = S.d i0 - (S.B *ᵥ u') i0 := div_mul_cancel₀ _ (ne_of_gt hi0_rpos)
      linarith
    have hcfw : cf ⬝ᵥ π w = δf := by
      rw [map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hπu', hcfu, hr_m.2.1, mul_zero, add_zero]
    let I_r := eqSet.filter fun i : Fin q => (S.B *ᵥ r) i = 0
    let c_E : Fin m → ℚ := fun k => dualVec π cf k + ∑ i ∈ I_r, S.B i k
    let δ_E : ℚ := δf + ∑ i ∈ I_r, S.d i
    let E : Set (Fin m → ℚ) := {x ∈ S.poly | c_E ⬝ᵥ x = δ_E}
    have hcE_dot : ∀ x : Fin m → ℚ, c_E ⬝ᵥ x = cf ⬝ᵥ π x + ∑ i ∈ I_r, (S.B *ᵥ x) i := fun x => by
      have h1 : c_E ⬝ᵥ x = dualVec π cf ⬝ᵥ x + ∑ k : Fin m, (∑ i ∈ I_r, S.B i k) * x k := by
        simp only [c_E, dotProduct, add_mul, Finset.sum_add_distrib]
      rw [h1, dualVec_dot]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rfl
    have hE_face : IsFace S.poly E := by
      refine ⟨fun _ hx => hx.1, Or.inr ⟨c_E, δ_E, fun x hx => ?_, rfl⟩⟩
      rw [hcE_dot x]
      exact add_le_add (hvalf (π x) ⟨x, hx, rfl⟩) (Finset.sum_le_sum fun i _ => hx.2 i)
    have hE_mem_iff : ∀ x : Fin m → ℚ, x ∈ E ↔
        x ∈ S.poly ∧ cf ⬝ᵥ π x = δf ∧ ∀ i ∈ I_r, (S.B *ᵥ x) i = S.d i := fun x => by
      simp only [E, Set.mem_ofPred_eq, hcE_dot x, δ_E]
      refine ⟨fun ⟨hxP, heq⟩ => ⟨hxP, ?_, ?_⟩, fun ⟨hxP, hcfx, hIr⟩ =>
        ⟨hxP, by rw [hcfx, Finset.sum_congr rfl hIr]⟩⟩
      · have h1 := hvalf (π x) ⟨x, hxP, rfl⟩
        have h2 : ∑ i ∈ I_r, (S.B *ᵥ x) i ≤ ∑ i ∈ I_r, S.d i := Finset.sum_le_sum fun i _ => hxP.2 i
        linarith
      · intro i hi; by_contra hne_i
        have hlt := Finset.sum_lt_sum (fun j _ => hxP.2 j) ⟨i, hi, lt_of_le_of_ne (hxP.2 i) hne_i⟩
        linarith [hvalf (π x) ⟨x, hxP, rfl⟩]
    have hu'_E : u' ∈ E := (hE_mem_iff u').mpr ⟨hu'V_S.1, hπu' ▸ hcfu, fun i hi =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩
    have hw_E : w ∈ E := (hE_mem_iff w).mpr ⟨hw_S, hcfw, fun i hi => by
      have hi1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hi2 := (Finset.mem_filter.mp hi).2
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hi1, hi2, mul_zero, add_zero]⟩
    have hE_line : ∀ x ∈ E, ∃ s : ℚ, 0 ≤ s ∧ s ≤ tStar ∧ x = u' + s • r := by
      intro x hxE
      obtain ⟨hxP, hcfx, hIr⟩ := (hE_mem_iff x).mp hxE
      have hxu_T : x - u' ∈ S_T.poly := (hST_mem_iff (x - u')).mpr
        ⟨by rw [Matrix.mulVec_sub, hxP.1, hu'V_S.1.1, sub_self],
         by rw [map_sub, dotProduct_sub, hcfx, hπu', hcfu, sub_self],
         fun i hi => by
           rw [Matrix.mulVec_sub, Pi.sub_apply, (Finset.mem_filter.mp hi).2]
           linarith [hxP.2 i]⟩
      have hxu_act : ∀ j : Fin eqSet.card, (S_T.B *ᵥ r) j = 0 → (S_T.B *ᵥ (x - u')) j = 0 := by
        intro j hj
        change (Matrix.of fun k => S.B (eEq k).1) j ⬝ᵥ r = 0 at hj
        rw [of_row_dot] at hj
        have hj_Ir : (eEq j).1 ∈ I_r := Finset.mem_filter.mpr ⟨(eEq j).2, hj⟩
        change (Matrix.of fun k => S.B (eEq k).1) j ⬝ᵥ (x - u') = 0
        rw [of_row_dot]
        change (S.B *ᵥ (x - u')) (eEq j).1 = 0
        rw [Matrix.mulVec_sub, Pi.sub_apply, hIr _ hj_Ir, (Finset.mem_filter.mp (eEq j).2).2, sub_self]
      obtain ⟨ε, hε_pos, hrp, hrm⟩ := exists_eps_cone_pm_mem S_T (hST_rec_eq.symm ▸ hr_T) hxu_T.1 hxu_act
      have hsum : (1 / 2 : ℚ) • (r + ε • (x - u')) + (1 / 2 : ℚ) • (r - ε • (x - u')) = r := by module
      have hrp_rec : (1 / 2 : ℚ) • (r + ε • (x - u')) ∈ recSet S_T.poly := by
        rw [S_T.recSet_eq_recCone ⟨0, hST_0⟩, hST_rec_eq]
        exact ⟨by rw [Matrix.mulVec_smul, hrp.1, smul_zero], fun j => by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hrp.2 j)⟩
      have hrm_rec : (1 / 2 : ℚ) • (r - ε • (x - u')) ∈ recSet S_T.poly := by
        rw [S_T.recSet_eq_recCone ⟨0, hST_0⟩, hST_rec_eq]
        exact ⟨by rw [Matrix.mulVec_smul, hrm.1, smul_zero], fun j => by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hrm.2 j)⟩
      obtain ⟨a1, _, _, _, h1, _⟩ := hr_ext.2.2 _ hrp_rec _ hrm_rec hsum
      let s : ℚ := (2 * a1 - 1) / ε
      have hxu_eq : x - u' = s • r := by
        have h2 := congrArg (fun z => (2 : ℚ) • z) h1
        have h2' : r + ε • (x - u') = (2 * a1) • r := by simpa [smul_smul] using h2
        have hεx : ε • (x - u') = (2 * a1 - 1) • r := by
          have := congrArg (fun z => z - r) h2'
          simpa [sub_smul] using this
        calc x - u' = ε⁻¹ • (ε • (x - u')) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul]
          _ = s • r := by rw [hεx, smul_smul]; congr 1; simp only [s]; ring
      have hs_nn : 0 ≤ s := by
        by_contra hs_neg; push Not at hs_neg
        have hB0 : S_T.B *ᵥ r = 0 := by
          ext j; change (S_T.B *ᵥ r) j = 0
          have h1 : (S_T.B *ᵥ r) j ≤ 0 := hr_T.2 j
          have h2 : (S_T.B *ᵥ (x - u')) j ≤ 0 := hxu_T.2 j
          rw [hxu_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
          have : 0 ≤ (S_T.B *ᵥ r) j := by nlinarith
          linarith
        exact hr_ext.1 (hST_pt r hr_T.1 hB0)
      have hs_le : s ≤ tStar := by
        have hx_i0 := hxP.2 i0
        have hx_eq : x = u' + s • r := by rw [← hxu_eq]; module
        rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx_i0
        have hmul : tStar * (S.B *ᵥ r) i0 = S.d i0 - (S.B *ᵥ u') i0 := div_mul_cancel₀ _ (ne_of_gt hi0_rpos)
        nlinarith
      exact ⟨s, hs_nn, hs_le, by rw [← hxu_eq]; module⟩
    have hE_convex : Convex ℚ E := by
      intro x hx y hy a b ha hb hab
      obtain ⟨hxP, hcfx, hIrx⟩ := (hE_mem_iff x).mp hx
      obtain ⟨hyP, hcfy, hIry⟩ := (hE_mem_iff y).mp hy
      refine (hE_mem_iff _).mpr ⟨S.poly_convex hxP hyP ha hb hab, ?_, fun i hi => ?_⟩
      · rw [map_add, map_smul, map_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hcfx, hcfy]
        calc a * δf + b * δf = (a + b) * δf := by ring
          _ = δf := by rw [hab, one_mul]
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hIrx i hi, hIry i hi]
        calc a * S.d i + b * S.d i = (a + b) * S.d i := by ring
          _ = S.d i := by rw [hab, one_mul]
    have hE_eq_conv : E = convexHull ℚ ({u', w} : Set (Fin m → ℚ)) := by
      refine Set.Subset.antisymm (fun x hx => ?_) (convexHull_min (fun x hx => by
        rcases hx with rfl | rfl <;> assumption) hE_convex)
      obtain ⟨s, hs_nn, hs_le, rfl⟩ := hE_line x hx
      refine mem_convexHull_pair.mpr ⟨1 - s / tStar, s / tStar, ?_,
        div_nonneg hs_nn (le_of_lt htStar_pos), by ring, ?_⟩
      · rw [sub_nonneg]; exact (div_le_one htStar_pos).mpr hs_le
      · simp only [w]; ext c; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ne_of_gt htStar_pos]; ring
    have hw_V_E : IsFace E {w} := by
      refine ⟨Set.singleton_subset_iff.mpr hw_E, Or.inr ⟨S.B i0, S.d i0,
        fun x hx => ((hE_mem_iff x).mp hx).1.2 i0, ?_⟩⟩
      ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact ⟨hw_E, hwi0⟩
      · rintro ⟨hxE, hxi0⟩
        obtain ⟨s, _, _, rfl⟩ := hE_line x hxE
        change (S.B *ᵥ (u' + s • r)) i0 = S.d i0 at hxi0
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi0
        have hmul : tStar * (S.B *ᵥ r) i0 = S.d i0 - (S.B *ᵥ u') i0 := div_mul_cancel₀ _ (ne_of_gt hi0_rpos)
        have hs_eq : s = tStar := by
          have : (s - tStar) * (S.B *ᵥ r) i0 = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (ne_of_gt hi0_rpos))
        rw [hs_eq]
    have hw_V : IsVertex S.poly w := ⟨hw_S, isFace_trans S hE_face hw_V_E⟩
    have hwu'_ne : w ≠ u' := fun heq => by
      have hsub : w - u' = tStar • r := by simp [w]
      rw [heq, sub_self] at hsub
      rcases smul_eq_zero.mp hsub.symm with ht0 | hr0
      · linarith
      · exact hr_ext.1 hr0
    have hadj : IsAdjacent S.poly w u' := by
      refine ⟨hwu'_ne, hw_V, hu'V_S, ?_⟩
      have hpair : ({w, u'} : Set (Fin m → ℚ)) = {u', w} := Set.pair_comm w u'
      rw [hpair, ← hE_eq_conv]; exact hE_face
    have hπw_F : π w ∈ convexHull ℚ ({u, v} : Set (Fin n → ℚ)) := by rw [hEqf]; exact ⟨⟨w, hw_S, rfl⟩, hcfw⟩
    obtain ⟨a, b, ha, hb, hab, hπw_comb⟩ := mem_convexHull_pair.mp hπw_F
    have hdiff : π (w - u') = b • (v - u) := by
      rw [map_sub, hπw_comb, hπu']
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; module
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_smul, show w - u' = tStar • r by simp [w], map_smul] at hdiff
      rcases smul_eq_zero.mp hdiff with ht0 | hr0
      · linarith
      · exact hπr_ne hr0
    let k : ℚ := -(c / b)
    have hk_ne : k ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc hb_ne)
    have hg'_edge : IsEdgeDir S.poly (k • (w - u')) :=
      ⟨smul_ne_zero hk_ne (sub_ne_zero.mpr hwu'_ne), Or.inr ⟨w, u', hadj, k, hk_ne, rfl⟩⟩
    refine ⟨k • (w - u'), hg'_edge, isEdgeDir_isCircuit hg'_edge, ?_⟩
    rw [map_smul, hdiff, smul_smul]
    calc (k * b) • (v - u) = (-c) • (v - u) := by congr 1; simp only [k]; field_simp [hb_ne]
      _ = c • (u - v) := by module

private theorem aff_injOn_poly_ker_triv {p q n m : ℕ} {P : Set (Fin n → ℚ)}
    {S : LinSys p q n} (hmin : IsMinimalDesc P S) (hne : P.Nonempty)
    {T : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ)} {t0 : Fin m → ℚ}
    (hinj : Set.InjOn (fun x => T x + t0) P) : ∀ v ∈ affDir P, T v = 0 → v = 0 := by
  obtain ⟨⟨xs, hxs_S, hxs_lt⟩, _⟩ := S.exists_relInt_and_affDir_eq_ker (hmin.poly_eq.symm ▸ hne)
    fun i => by
      obtain ⟨w, hwP, hwF⟩ := Set.exists_of_ssubset (hmin.row_facet i).2.1
      exact ⟨w, hmin.poly_eq ▸ hwP, lt_of_le_of_ne ((hmin.poly_eq ▸ hwP).2 i) fun h => hwF ⟨hwP, h⟩⟩
  intro v hv hTv
  have hvA : S.A *ᵥ v = 0 := by rw [← hmin.ker_eq_affDir] at hv; exact hv
  obtain ⟨ε, hε_pos, hxp, _⟩ := exists_eps_pm_mem S hxs_S hvA fun i hi => absurd hi (ne_of_lt (hxs_lt i))
  have heq : xs + ε • v = xs := hinj (hmin.poly_eq ▸ hxp) (hmin.poly_eq ▸ hxs_S)
    (by dsimp only; rw [map_add, map_smul, hTv, smul_zero, add_zero])
  have hsm : ε • v = 0 := by have := congrArg (· - xs) heq; simpa using this
  exact (smul_eq_zero.mp hsm).resolve_left (ne_of_gt hε_pos)

/-- **Lemma 2 (Affine-Isomorphism Invariance):** An injective affine map `x ↦ T x + t0`
mapping a nonempty rational polyhedron `P` onto `Q` preserves affine dimension and induces a
bijection `C(P) ↔ C(Q)` on intrinsic circuits via `T`. -/
theorem lemma2_affIso_circuits {n m : ℕ} {P : Set (Fin n → ℚ)} {Q : Set (Fin m → ℚ)}
    (hP : IsRationalPolyhedron P) (hneP : P.Nonempty) (hQ : IsRationalPolyhedron Q) (hneQ : Q.Nonempty)
    (T : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ)) (t0 : Fin m → ℚ)
    (hImg : (fun x => T x + t0) '' P = Q) (hinj : Set.InjOn (fun x => T x + t0) P) :
    affDim P = affDim Q ∧
      (∀ g ∈ affDir P, IsPolyCircuit P g ↔ IsPolyCircuit Q (T g)) ∧
      (∀ g : Fin n → ℚ, IsPolyCircuit P g → IsPolyCircuit Q (T g)) ∧
      (∀ g' : Fin m → ℚ, IsPolyCircuit Q g' → ∃ g : Fin n → ℚ, IsPolyCircuit P g ∧ T g = g') := by
  obtain ⟨pP, qP, S_P, hminP⟩ := exists_minimalDesc hP hneP
  obtain ⟨pQ, _, S_Q0, hminQ0⟩ := exists_minimalDesc hQ hneQ
  have hker_triv := aff_injOn_poly_ker_triv hminP hneP hinj
  have hdim : affDim P = affDim Q := by rw [← hImg]; exact (affDim_image_affine_eq_of_inj P T t0 hker_triv).symm
  let f : affDir P →ₗ[ℚ] (Fin m → ℚ) := T.comp (affDir P).subtype
  have hfinj : Function.Injective f := fun a b hab => by
    apply Subtype.ext; apply sub_eq_zero.mp
    apply hker_triv (a.1 - b.1) ((affDir P).sub_mem a.2 b.2)
    rw [map_sub]; exact sub_eq_zero.mpr hab
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hfinj)
  let πL : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) := (affDir P).subtype.comp L
  have hπL_inv : ∀ v ∈ affDir P, πL (T v) = v := fun v hv => congrArg Subtype.val (LinearMap.congr_fun hL ⟨v, hv⟩)
  rcases hneP with ⟨x0, hx0⟩
  let y0 : Fin m → ℚ := T x0 + t0
  have hy0 : y0 ∈ Q := hImg ▸ ⟨x0, hx0, rfl⟩
  let S_Q : LinSys pQ qP m :=
    ⟨S_Q0.A, S_Q0.b, Matrix.of fun i => dualVec πL (S_P.B i), fun i => S_P.d i - (S_P.B *ᵥ x0) i + S_P.B i ⬝ᵥ πL y0⟩
  have hB_dot : ∀ (i : Fin qP) (y : Fin m → ℚ), (S_Q.B *ᵥ y) i = S_P.B i ⬝ᵥ πL y := fun i y => by
    change S_Q.B i ⬝ᵥ y = _; dsimp only [S_Q]; rw [of_row_dot, dualVec_dot]
  have hB_img : ∀ (i : Fin qP) (x : Fin n → ℚ), x ∈ P →
      (S_Q.B *ᵥ (T x + t0)) i - S_Q.d i = (S_P.B *ᵥ x) i - S_P.d i := fun i x hxP => by
    rw [hB_dot]
    have hx_aff : x - x0 ∈ affDir P := Submodule.subset_span ⟨x, hxP, x0, hx0, rfl⟩
    have hdiff : T x + t0 - y0 = T (x - x0) := by simp [y0, map_sub]
    have hπy : πL (T x + t0) = (x - x0) + πL y0 := by
      calc πL (T x + t0) = πL (T x + t0 - y0) + πL y0 := by rw [← map_add, sub_add_cancel]
        _ = πL (T (x - x0)) + πL y0 := by rw [hdiff]
        _ = (x - x0) + πL y0 := by rw [hπL_inv _ hx_aff]
    rw [hπy, dotProduct_add, dotProduct_sub]
    dsimp only [S_Q]; change (S_P.B *ᵥ x) i - (S_P.B *ᵥ x0) i + S_P.B i ⬝ᵥ πL y0 -
      (S_P.d i - (S_P.B *ᵥ x0) i + S_P.B i ⬝ᵥ πL y0) = (S_P.B *ᵥ x) i - S_P.d i
    ring
  have haffQ : affDir Q = Submodule.map T (affDir P) := by rw [← hImg, affDir_image_affine]
  have hx0_S : x0 ∈ S_P.poly := by rwa [hminP.poly_eq]
  have hSQ_poly : S_Q.poly = Q := by
    apply Set.Subset.antisymm
    · intro y ⟨hyA, hyB⟩
      have hy0_A : S_Q0.A *ᵥ y0 = S_Q0.b := by
        have hy0_S : y0 ∈ S_Q0.poly := by rwa [hminQ0.poly_eq]
        exact hy0_S.1
      have hdiff_ker : y - y0 ∈ LinearMap.ker S_Q0.A.mulVecLin := by
        change S_Q0.A *ᵥ (y - y0) = 0; rw [Matrix.mulVec_sub, hyA, hy0_A, sub_self]
      rw [hminQ0.ker_eq_affDir, haffQ, Submodule.mem_map] at hdiff_ker
      rcases hdiff_ker with ⟨v, hv_aff, hv_eq⟩
      have hπ_diff : πL (y - y0) = v := by rw [← hv_eq, hπL_inv v hv_aff]
      have hx_S : x0 + v ∈ S_P.poly := by
        have hvA : S_P.A *ᵥ v = 0 := by rw [← hminP.ker_eq_affDir] at hv_aff; exact hv_aff
        refine ⟨by rw [Matrix.mulVec_add, hx0_S.1, hvA, add_zero], fun i => ?_⟩
        have hyBi := hyB i; rw [hB_dot] at hyBi
        have hsum : πL y = v + πL y0 := by calc πL y = πL (y - y0) + πL y0 := by rw [← map_add, sub_add_cancel]
            _ = v + πL y0 := by rw [hπ_diff]
        change S_P.B i ⬝ᵥ (x0 + v) ≤ S_P.d i
        rw [dotProduct_add]; rw [hsum, dotProduct_add] at hyBi
        change (S_P.B *ᵥ x0) i + S_P.B i ⬝ᵥ v ≤ S_P.d i; linarith
      rw [← hImg]; refine ⟨x0 + v, hminP.poly_eq ▸ hx_S, ?_⟩
      change T (x0 + v) + t0 = y; rw [map_add, hv_eq]; simp [y0]; abel
    · intro y hyQ; rw [← hImg] at hyQ; rcases hyQ with ⟨x, hxP, rfl⟩
      have hxQ_S : T x + t0 ∈ S_Q0.poly := by rw [hminQ0.poly_eq, ← hImg]; exact ⟨x, hxP, rfl⟩
      refine ⟨hxQ_S.1, fun i => ?_⟩
      have hx_S : x ∈ S_P.poly := by rwa [hminP.poly_eq]
      have := hB_img i x hxP; linarith [hx_S.2 i]
  have hminQ : IsMinimalDesc Q S_Q := by
    refine ⟨hSQ_poly, hminQ0.ker_eq_affDir, fun i => ?_, fun i1 i2 hne heq => ?_⟩
    · let FP := {x ∈ P | (S_P.B *ᵥ x) i = S_P.d i}
      let FQ := {y ∈ Q | (S_Q.B *ᵥ y) i = S_Q.d i}
      have hFQ_img : (fun x => T x + t0) '' FP = FQ := by
        ext y; constructor
        · rintro ⟨x, ⟨hxP, hxEq⟩, rfl⟩
          have := hB_img i x hxP
          exact ⟨hImg ▸ ⟨x, hxP, rfl⟩, by linarith⟩
        · rintro ⟨hyQ, hyEq⟩
          have hyQ' := hyQ; rw [← hImg] at hyQ'; rcases hyQ' with ⟨x, hxP, rfl⟩
          have := hB_img i x hxP
          exact ⟨x, ⟨hxP, by linarith⟩, rfl⟩
      rcases hminP.row_facet i with ⟨⟨xw, hxw⟩, hFP_ss, _, hFP_dim⟩
      have hFQ_ne : FQ.Nonempty := ⟨T xw + t0, hFQ_img ▸ ⟨xw, hxw, rfl⟩⟩
      have hFQ_ss : FQ ⊂ Q := by
        rw [Set.ssubset_iff_of_subset fun _ hy => hy.1]
        obtain ⟨xp, hxpP, hxpF⟩ := Set.exists_of_ssubset hFP_ss
        refine ⟨T xp + t0, hImg ▸ ⟨xp, hxpP, rfl⟩, fun hy => hxpF ?_⟩
        rw [← hFQ_img] at hy; rcases hy with ⟨x', hx', hTx'⟩
        rwa [hinj hx'.1 hxpP hTx'] at hx'
      have hFQ_face : IsFace Q FQ := ⟨fun _ hy => hy.1, Or.inr ⟨S_Q.B i, S_Q.d i,
        fun y hy => (hSQ_poly.symm ▸ hy).2 i, rfl⟩⟩
      have hFQ_dim : affDim FQ = affDim FP := by
        rw [← hFQ_img]
        exact affDim_image_affine_eq_of_inj FP T t0 fun v hv hTv => hker_triv v (affDir_mono hFP_ss.subset hv) hTv
      change affDim FP + 1 = affDim P at hFP_dim
      have hdim_goal : affDim FQ + 1 = affDim Q := by omega
      exact ⟨hFQ_ne, hFQ_ss, hFQ_face, hdim_goal⟩
    · apply hminP.rows_distinct i1 i2 hne
      ext x; constructor <;> intro ⟨hxP, hxEq⟩
      · have hy1 : T x + t0 ∈ {y ∈ Q | (S_Q.B *ᵥ y) i1 = S_Q.d i1} :=
          ⟨hImg ▸ ⟨x, hxP, rfl⟩, by have := hB_img i1 x hxP; linarith⟩
        rw [heq] at hy1
        have := hB_img i2 x hxP; exact ⟨hxP, by linarith [hy1.2]⟩
      · have hy2 : T x + t0 ∈ {y ∈ Q | (S_Q.B *ᵥ y) i2 = S_Q.d i2} :=
          ⟨hImg ▸ ⟨x, hxP, rfl⟩, by have := hB_img i2 x hxP; linarith⟩
        rw [← heq] at hy2
        have := hB_img i1 x hxP; exact ⟨hxP, by linarith [hy2.2]⟩
  have hsupp_eq : ∀ v ∈ affDir P, supp (S_Q.B *ᵥ T v) = supp (S_P.B *ᵥ v) := fun v hv => by
    ext i; simp only [mem_supp_iff]; rw [hB_dot, hπL_inv v hv]; rfl
  have hker_Q : ∀ w : Fin m → ℚ, S_Q.A *ᵥ w = 0 → ∃ v ∈ affDir P, T v = w := fun w hw => by
    have hm : w ∈ affDir Q := by rw [← hminQ.ker_eq_affDir]; exact hw
    rw [haffQ, Submodule.mem_map] at hm; exact hm
  have hcirc_iff : ∀ g ∈ affDir P, IsCircuit S_P g ↔ IsCircuit S_Q (T g) := fun g hg_aff => by
    constructor
    · rintro ⟨hgA, hg0, hgMin⟩
      refine ⟨by
          change T g ∈ LinearMap.ker S_Q.A.mulVecLin
          rw [hminQ.ker_eq_affDir, haffQ]; exact ⟨g, hg_aff, rfl⟩,
        fun h => hg0 (hker_triv g hg_aff h), fun y hyA hy0 hsub => ?_⟩
      obtain ⟨v, hv_aff, rfl⟩ := hker_Q y hyA
      have hvA : S_P.A *ᵥ v = 0 := by rw [← hminP.ker_eq_affDir] at hv_aff; exact hv_aff
      have hv0 : v ≠ 0 := fun h => hy0 (by rw [h, map_zero])
      rw [hsupp_eq v hv_aff, hsupp_eq g hg_aff] at hsub ⊢
      exact hgMin v hvA hv0 hsub
    · rintro ⟨_, hg0, hgMin⟩
      have hgA : S_P.A *ᵥ g = 0 := by rw [← hminP.ker_eq_affDir] at hg_aff; exact hg_aff
      refine ⟨hgA, fun h => hg0 (by rw [h, map_zero]), fun y hyA hy0 hsub => ?_⟩
      have hy_aff : y ∈ affDir P := by rw [← hminP.ker_eq_affDir]; exact hyA
      have hTyA : S_Q.A *ᵥ T y = 0 := by
        change T y ∈ LinearMap.ker S_Q.A.mulVecLin
        rw [hminQ.ker_eq_affDir, haffQ]; exact ⟨y, hy_aff, rfl⟩
      have hTy0 : T y ≠ 0 := fun h => hy0 (hker_triv y hy_aff h)
      have hsubQ : supp (S_Q.B *ᵥ T y) ⊆ supp (S_Q.B *ᵥ T g) := by rwa [hsupp_eq y hy_aff, hsupp_eq g hg_aff]
      have heqQ := hgMin (T y) hTyA hTy0 hsubQ
      rwa [hsupp_eq y hy_aff, hsupp_eq g hg_aff] at heqQ
  refine ⟨hdim, fun g hg => by
      rw [isPolyCircuit_iff_isCircuit hminP, isPolyCircuit_iff_isCircuit hminQ]; exact hcirc_iff g hg,
    fun g hg => ?_, fun g' hg' => ?_⟩
  · have hgP := (isPolyCircuit_iff_isCircuit hminP g).mp hg
    have hg_aff : g ∈ affDir P := by rw [← hminP.ker_eq_affDir]; exact hgP.1
    exact (isPolyCircuit_iff_isCircuit hminQ (T g)).mpr ((hcirc_iff g hg_aff).mp hgP)
  · rw [isPolyCircuit_iff_isCircuit hminQ] at hg'
    obtain ⟨g, hg_aff, rfl⟩ := hker_Q g' hg'.1
    exact ⟨g, (isPolyCircuit_iff_isCircuit hminP g).mpr ((hcirc_iff g hg_aff).mpr hg'), rfl⟩

end StructuralInheritance

end PNP.BB23PolyhedralCircuitsCore
