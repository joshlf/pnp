/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AKS83LogDepthSortingTheorem
import PNP.KS86Chan96OutputSensitiveHullCore

/-!
# Extended Formulations for Polygons — Yannakakis Duality, Regular `n`-gons, and Permutahedra (FRT12)

This module formalizes Sections 1–3 of Samuel Fiorini, Thomas Rothvoß, and Hans Raj Tiwary,
*Extended Formulations for Polygons*, *Discrete & Computational Geometry* 48(3):658–668 (2012),
`https://doi.org/10.1007/s00454-012-9421-9` (`https://arxiv.org/abs/1107.0371`):

1. **Polytopes, Slack Matrices, Nonnegative Rank, and Extensions (`Section 1`):**
   - Defines `PolytopeRep`, `slackMatrix`, `NonnegFactorization`, `nonnegRank`, bounded linear
     `Extension`, and extension complexity `xc`, and bridges
     `PNP.KS86Chan96OutputSensitiveHullCore.CyclicConvex` to `PolytopeRep`.
2. **Zero-`MeasureTheory` Affine Farkas Lemma & Yannakakis's Theorem 1 (`Section 2`):**
   - Proves closedness of finitely generated cones via conic Carathéodory and
     `LinearMap.isClosedEmbedding_of_injective`, then proves the full Affine Farkas Lemma via
     `geometric_hahn_banach_closed_point` (`0` `MeasureTheory`).
   - Proves **Theorem 1 (`frt12_thm1_yannakakis`)**: `xc(P) = rank_+(S(P))`, repairing the
     unbounded zero-column subtlety by pruning identically zero columns of `T` so the lifted
     polyhedron `Q = {(x, y) : C x = g, A x + T' y = b, y ≥ 0}` is unconditionally bounded.
3. **General Conditional-Reflection Nonnegative Factorization (`Section 3`):**
   - Proves the `ℝ^d` conditional-reflection telescoping identity yielding an explicit rank-`2q`
     nonnegative factorization from any `q`-step reflection sequence collapsing every vertex and
     facet normal to a zero-slack terminal pair.
4. **Theorem 2 — Regular `n`-gons (`O(log n)` & `2q - 1` Sharpening) (`Section 4`):**
   - Anchors the regular `n`-gon `regPolytopeRep n` directly to
     `PNP.KS86Chan96OutputSensitiveHullCore.CyclicConvex` and
     `mem_carrier_iff_forall_direction_nonneg`.
   - Implements the exact floor folding schedule `k ↦ ⌊(k + 1) / 2⌋` (`q = Nat.clog 2 n`),
     proving `xc(P_n) ≤ 2 * Nat.clog 2 n`, the sharpened `xc(P_n) ≤ 2 * Nat.clog 2 n - 1` bound
     whenever `2^(q - 1) < n ≤ 3 * 2^(q - 2)`, the Figure 1 octagon bound `xc(P_8) ≤ 6`, and the
     explicit `n = 3` unbounded-ray counterexample for the unpruned lifted polyhedron.
5. **Section 3 Permutahedron `Π_n` (`O(n log n)` via `AKS83LogDepthSortingTheorem`) (`Section 5`):**
   - Proves Rado's H-description of the `n`-permutahedron `Π_n` via Abel summation and hyperplane
     separation.
   - Compiles any sorting network `N : CompNet n` (`IsSortingNet N`) into a `2 * N.size`-rank
     nonnegative factorization of `S(Π_n)`, proving `xc(Π_n) ≤ 2 * N.size`.
   - Instantiates with `PNP.AKS83LogDepthSortingTheorem.aksNet n`, proving the paper's true
     `O(n log n)` bound `xc(Π_n) ≤ aksDepthConst * n * (Nat.log 2 n + 1)` together with concrete
     `n = 4` (`xc(Π_4) ≤ 10`) and `n = 8` (`xc(Π_8) ≤ 38`) witnesses.
-/

set_option autoImplicit false

namespace PNP.FRT12YannakakisAndRegularFoldCore

open scoped BigOperators Matrix
open Finset PNP.KS86Chan96OutputSensitiveHullCore
open PNP.AKS83ComparatorAndHalverCore PNP.AKS83LogDepthSortingTheorem

/-! ## Section 1: Polytope Representations, Slack Matrices, Nonnegative Rank, and Extensions -/

/-- A concrete bounded polytope representation in `ℝ^d` with `m` tight linear inequalities
`A_i · x ≤ b_i`, `p` affine equalities `C_r · x = g_r`, and `n ≥ 1` generating vertices
`v_0, ..., v_{n-1}` whose convex hull equals the H-description. -/
structure PolytopeRep (d m p n : ℕ) where
  -- Inequality matrix `A ∈ ℝ^{m × d}`.
  A : Matrix (Fin m) (Fin d) ℝ
  -- Inequality right-hand side `b ∈ ℝ^m`.
  b : Fin m → ℝ
  -- Affine equality matrix `C ∈ ℝ^{p × d}`.
  C : Matrix (Fin p) (Fin d) ℝ
  -- Affine equality right-hand side `g ∈ ℝ^p`.
  g : Fin p → ℝ
  -- Generating vertices `v_0, ..., v_{n-1} ∈ ℝ^d`.
  verts : Fin n → (Fin d → ℝ)
  -- The polytope is nonempty (`n ≥ 1`).
  nonempty : 0 < n
  -- Exact H/V polytope equivalence: `conv(verts) = {x : C x = g ∧ A x ≤ b}`.
  hrep_eq_vrep :
    convexHull ℝ (Set.range verts) =
      {x : Fin d → ℝ | (∀ r : Fin p, C r ⬝ᵥ x = g r) ∧ (∀ i : Fin m, A i ⬝ᵥ x ≤ b i)}
  -- Every inequality `A_i · x ≤ b_i` is tight on at least one vertex `v_j`.
  tight : ∀ i : Fin m, ∃ j : Fin n, A i ⬝ᵥ verts j = b i

namespace PolytopeRep

/-- The underlying point set `P ⊆ ℝ^d` of a polytope representation. -/
def set {d m p n : ℕ} (P : PolytopeRep d m p n) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range P.verts)

/-- Every generating vertex belongs to `P.set`. -/
theorem verts_mem {d m p n : ℕ} (P : PolytopeRep d m p n) (j : Fin n) :
    P.verts j ∈ P.set :=
  subset_convexHull ℝ (Set.range P.verts) ⟨j, rfl⟩

/-- `P.set` is nonempty. -/
theorem set_nonempty {d m p n : ℕ} (P : PolytopeRep d m p n) : P.set.Nonempty :=
  ⟨P.verts ⟨0, P.nonempty⟩, P.verts_mem ⟨0, P.nonempty⟩⟩

/-- Every point `x ∈ P.set` satisfies all affine equalities `C_r · x = g_r`. -/
theorem eq_of_mem {d m p n : ℕ} (P : PolytopeRep d m p n) {x : Fin d → ℝ}
    (hx : x ∈ P.set) (r : Fin p) : P.C r ⬝ᵥ x = P.g r := by
  have h := hx
  rw [set, P.hrep_eq_vrep] at h
  exact h.1 r

/-- Every point `x ∈ P.set` satisfies all linear inequalities `A_i · x ≤ b_i`. -/
theorem le_of_mem {d m p n : ℕ} (P : PolytopeRep d m p n) {x : Fin d → ℝ}
    (hx : x ∈ P.set) (i : Fin m) : P.A i ⬝ᵥ x ≤ P.b i := by
  have h := hx
  rw [set, P.hrep_eq_vrep] at h
  exact h.2 i

/-- Every point of `P.set` has coordinates uniformly bounded by the vertex coordinate max. -/
theorem bounded {d m p n : ℕ} (P : PolytopeRep d m p n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ P.set, ∀ c : Fin d, |x c| ≤ B := by
  let B : ℝ := ∑ j : Fin n, ∑ c : Fin d, |P.verts j c|
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  refine ⟨B, hB, fun x hx c => ?_⟩
  let S : Set (Fin d → ℝ) := {y | |y c| ≤ B}
  have hconv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    change |y c| ≤ B at hy
    change |z c| ≤ B at hz
    change |a * y c + b * z c| ≤ B
    calc |a * y c + b * z c|
        ≤ |a * y c| + |b * z c| := abs_add_le _ _
      _ = a * |y c| + b * |z c| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * B + b * B := by gcongr
      _ = B := by rw [← add_mul, hab, one_mul]
  have hsub : Set.range P.verts ⊆ S := by
    rintro _ ⟨j, rfl⟩
    change |P.verts j c| ≤ B
    have h1 : |P.verts j c| ≤ ∑ c' : Fin d, |P.verts j c'| :=
      Finset.single_le_sum (f := fun c' : Fin d => |P.verts j c'|)
        (fun c' _ => abs_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ c' : Fin d, |P.verts j c'|) ≤ B :=
      Finset.single_le_sum (f := fun j' : Fin n => ∑ c' : Fin d, |P.verts j' c'|)
        (fun j' _ => Finset.sum_nonneg fun c' _ => abs_nonneg _) (Finset.mem_univ j)
    exact h1.trans h2
  exact convexHull_min hsub hconv hx

/-- Every point `x ∈ P.set` is an explicit convex combination of the `n` vertices `P.verts`. -/
theorem exists_convex_comb {d m p n : ℕ} (P : PolytopeRep d m p n) {x : Fin d → ℝ}
    (hx : x ∈ P.set) :
    ∃ lam : Fin n → ℝ, (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
      (∀ c : Fin d, x c = ∑ j, lam j * P.verts j c) := by
  rw [set, _root_.convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
  classical
  choose idx hidx using fun i (hi : i ∈ t) => hz i hi
  let lam : Fin n → ℝ := fun j => ∑ i ∈ t, if hi : i ∈ t then (if idx i hi = j then w i else 0) else 0
  refine ⟨lam, ?_, ?_, ?_⟩
  · intro j
    refine Finset.sum_nonneg fun i hi => ?_
    simp only [hi, ↓reduceDIte]
    split_ifs
    · exact hw0 i hi
    · exact le_rfl
  · calc ∑ j : Fin n, lam j
        = ∑ i ∈ t, ∑ j : Fin n,
            (if hi : i ∈ t then (if idx i hi = j then w i else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ i ∈ t, w i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [hi]
      _ = 1 := hw1
  · intro c
    rw [Finset.centerMass_eq_of_sum_1 t z hw1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i ∈ t, w i * z i c
        = ∑ i ∈ t, ∑ j : Fin n,
            (if hi : i ∈ t then (if idx i hi = j then w i else 0) else 0) * P.verts j c := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [hi, ↓reduceDIte, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
          rw [hidx i hi]
      _ = ∑ j : Fin n, lam j * P.verts j c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]

end PolytopeRep

/-- The `m × n` nonnegative slack matrix `S(P)` with entries `S_{i, j} = b_i - A_i · v_j`. -/
def slackMatrix {d m p n : ℕ} (P : PolytopeRep d m p n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => P.b i - P.A i ⬝ᵥ P.verts j

/-- Every entry of `slackMatrix P` is nonnegative. -/
theorem slackMatrix_nonneg {d m p n : ℕ} (P : PolytopeRep d m p n) (i : Fin m) (j : Fin n) :
    0 ≤ slackMatrix P i j := by
  exact sub_nonneg.mpr (P.le_of_mem (P.verts_mem j) i)

/-- A rank-`r` nonnegative factorization `S = T * U` of an `m × n` real matrix `S`. -/
structure NonnegFactorization {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) where
  -- Left nonnegative factor `T ∈ ℝ^{m × r}_+`.
  T : Matrix (Fin m) (Fin r) ℝ
  -- Right nonnegative factor `U ∈ ℝ^{r × n}_+`.
  U : Matrix (Fin r) (Fin n) ℝ
  -- Entrywise nonnegativity of `T`.
  T_nonneg : ∀ i l, 0 ≤ T i l
  -- Entrywise nonnegativity of `U`.
  U_nonneg : ∀ l j, 0 ≤ U l j
  -- Exact matrix product identity `T * U = S`.
  mul_eq : T * U = S

/-- Predicate asserting that `S` admits a nonnegative factorization of rank at most `r`. -/
def HasNonnegRankLe {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : Prop :=
  Nonempty (NonnegFactorization S r)

/-- Every entrywise nonnegative `m × n` matrix has nonnegative rank at most `n` via `S = S * 1`. -/
theorem hasNonnegRankLe_cols {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) : HasNonnegRankLe S n := by
  refine ⟨⟨S, (1 : Matrix (Fin n) (Fin n) ℝ), hS, ?_, Matrix.mul_one S⟩⟩
  intro l j
  by_cases h : l = j <;> simp [Matrix.one_apply, h]

/-- Every entrywise nonnegative `m × n` matrix has nonnegative rank at most `m` via `S = 1 * S`. -/
theorem hasNonnegRankLe_rows {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) : HasNonnegRankLe S m := by
  refine ⟨⟨(1 : Matrix (Fin m) (Fin m) ℝ), S, ?_, hS, Matrix.one_mul S⟩⟩
  intro i l
  by_cases h : i = l <;> simp [Matrix.one_apply, h]

/-- Nonnegative rank `rank_+(S)`: the smallest `r : ℕ` admitting a rank-`r` nonnegative
factorization `S = T * U` (for entrywise nonnegative `S`). -/
noncomputable def nonnegRank {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (hS : ∀ i j, 0 ≤ S i j) : ℕ :=
  by
    classical
    exact Nat.find (⟨n, hasNonnegRankLe_cols hS⟩ : ∃ r, HasNonnegRankLe S r)

/-- `nonnegRank S hS` is achieved by a rank-`nonnegRank S hS` nonnegative factorization. -/
theorem nonnegRank_spec {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (hS : ∀ i j, 0 ≤ S i j) :
    HasNonnegRankLe S (nonnegRank S hS) := by
  classical
  exact Nat.find_spec (⟨n, hasNonnegRankLe_cols hS⟩ : ∃ r, HasNonnegRankLe S r)

/-- Any rank-`r` nonnegative factorization of `S` bounds `nonnegRank S hS ≤ r`. -/
theorem nonnegRank_le {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : ∀ i j, 0 ≤ S i j)
    {r : ℕ} (h : HasNonnegRankLe S r) : nonnegRank S hS ≤ r := by
  classical
  exact Nat.find_min' (⟨n, hasNonnegRankLe_cols hS⟩ : ∃ r, HasNonnegRankLe S r) h

/-- A size-`k` bounded linear extended formulation (extension) of a set `P ⊆ ℝ^d`: a bounded
polyhedron `Q = {w ∈ ℝ^e : C w = g ∧ E w ≤ f}` with `k` inequalities and a linear projection
`π : ℝ^e → ℝ^d` satisfying `π(Q) = P`. -/
structure Extension {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) where
  -- Ambient dimension `e` of `Q ⊆ ℝ^e`.
  dim : ℕ
  -- Number of affine equalities `C w = g`.
  eqCount : ℕ
  -- Inequality matrix `E ∈ ℝ^{k × e}`.
  E : Matrix (Fin k) (Fin dim) ℝ
  -- Inequality right-hand side `f ∈ ℝ^k`.
  f : Fin k → ℝ
  -- Equality matrix `C ∈ ℝ^{p' × e}`.
  C : Matrix (Fin eqCount) (Fin dim) ℝ
  -- Equality right-hand side `g ∈ ℝ^{p'}`.
  g : Fin eqCount → ℝ
  -- Linear projection matrix `π ∈ ℝ^{d × e}`.
  proj : Matrix (Fin d) (Fin dim) ℝ
  -- Coordinatewise boundedness of `Q` (ensuring `Q` is a bounded polytope).
  bounded : ∃ B : ℝ, ∀ w : Fin dim → ℝ,
    (∀ r, C r ⬝ᵥ w = g r) → (∀ l, E l ⬝ᵥ w ≤ f l) → ∀ j, |w j| ≤ B
  -- Exact linear projection image `π(Q) = P`.
  proj_eq :
    (fun w => proj *ᵥ w) ''
      {w : Fin dim → ℝ | (∀ r, C r ⬝ᵥ w = g r) ∧ (∀ l, E l ⬝ᵥ w ≤ f l)} = P

/-- The lifted feasible polytope `Q ⊆ ℝ^e` of an extension `ext`. -/
def Extension.polytope {d k : ℕ} {P : Set (Fin d → ℝ)} (ext : Extension P k) :
    Set (Fin ext.dim → ℝ) :=
  {w | (∀ r, ext.C r ⬝ᵥ w = ext.g r) ∧ (∀ l, ext.E l ⬝ᵥ w ≤ ext.f l)}

/-- Predicate asserting that `P ⊆ ℝ^d` admits a bounded extension with `k` inequalities. -/
def HasXcLe {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : Prop :=
  Nonempty (Extension P k)

/-- Every `PolytopeRep d m p n` trivially admits an extension of size `m` (`Q = P`, `π = id`). -/
theorem hasXcLe_facets {d m p n : ℕ} (P : PolytopeRep d m p n) : HasXcLe P.set m := by
  obtain ⟨B, _, hB⟩ := P.bounded
  refine ⟨{
    dim := d
    eqCount := p
    E := P.A
    f := P.b
    C := P.C
    g := P.g
    proj := 1
    bounded := ⟨B, fun w hC hA c => by
      have hw : w ∈ P.set := by
        rw [PolytopeRep.set, P.hrep_eq_vrep]
        exact ⟨hC, hA⟩
      exact hB w hw c⟩
    proj_eq := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Matrix.one_mulVec, exists_eq_right]
      rw [PolytopeRep.set, P.hrep_eq_vrep]
      rfl
  }⟩

/-- Extension complexity `xc(P)` of a polytope representation `P`: the minimum number of
inequalities `k` in a bounded linear extension of `P`. -/
noncomputable def xc {d m p n : ℕ} (P : PolytopeRep d m p n) : ℕ :=
  by
    classical
    exact Nat.find (⟨m, hasXcLe_facets P⟩ : ∃ k, HasXcLe P.set k)

/-- `xc P` is realized by a size-`xc P` extension of `P.set`. -/
theorem xc_spec {d m p n : ℕ} (P : PolytopeRep d m p n) : HasXcLe P.set (xc P) := by
  classical
  exact Nat.find_spec (⟨m, hasXcLe_facets P⟩ : ∃ k, HasXcLe P.set k)

/-- Any size-`k` extension of `P.set` gives `xc P ≤ k`. -/
theorem xc_le {d m p n : ℕ} (P : PolytopeRep d m p n) {k : ℕ} (h : HasXcLe P.set k) :
    xc P ≤ k := by
  classical
  exact Nat.find_min' (⟨m, hasXcLe_facets P⟩ : ∃ k, HasXcLe P.set k) h

/-- Every polytope satisfies `xc P ≤ m` (the number of defining inequalities). -/
theorem xc_le_facets {d m p n : ℕ} (P : PolytopeRep d m p n) : xc P ≤ m :=
  xc_le P (hasXcLe_facets P)

/-! ### Bridging `KS86Chan96OutputSensitiveHullCore.CyclicConvex` to `PolytopeRep` -/

/-- Coordinate equivalence between `ℝ × ℝ` and `Fin 2 → ℝ`. -/
def pairToVec2 (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]

/-- Inverse coordinate equivalence from `Fin 2 → ℝ` to `ℝ × ℝ`. -/
def vec2ToPair (x : Fin 2 → ℝ) : ℝ × ℝ := (x 0, x 1)

/-- `vec2ToPair ∘ pairToVec2 = id`. -/
@[simp] theorem vec2ToPair_pairToVec2 (p : ℝ × ℝ) : vec2ToPair (pairToVec2 p) = p := by
  cases p; rfl

/-- `pairToVec2 ∘ vec2ToPair = id`. -/
@[simp] theorem pairToVec2_vec2ToPair (x : Fin 2 → ℝ) : pairToVec2 (vec2ToPair x) = x := by
  ext i; fin_cases i <;> rfl

/-- Linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)`. -/
def pairEquivVec2 : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := pairToVec2
  invFun := vec2ToPair
  left_inv := vec2ToPair_pairToVec2
  right_inv := pairToVec2_vec2ToPair
  map_add' p q := by ext i; fin_cases i <;> simp [pairToVec2]
  map_smul' c p := by ext i; fin_cases i <;> simp [pairToVec2]

/-- Exact linear-inequality identity for `KS86Chan96.direction`:
`-s * direction a b p = A_row · vec(p) - b_val`. -/
theorem scaled_direction_eq_sub_dotProduct (s : ℝ) (a b p : ℝ × ℝ) :
    s * direction a b p =
      s * (a.2 * b.1 - a.1 * b.2) -
        (![s * (a.2 - b.2), s * (b.1 - a.1)] ⬝ᵥ pairToVec2 p) := by
  simp only [direction_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, pairToVec2]
  ring

/-- Constructs a `PolytopeRep 2 v.size 0 v.size` directly from any `KS86Chan96.CyclicConvex`
planar polygon `v` (`v.size ≥ 3`) with orientation sign `s ∈ {1, -1}`. -/
def cyclicConvexToPolytopeRep (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]) :
    PolytopeRep 2 v.size 0 v.size where
  A i := ![s * (v[i].2 - v[cyclicNext i].2), s * (v[cyclicNext i].1 - v[i].1)]
  b i := s * (v[i].2 * v[cyclicNext i].1 - v[i].1 * v[cyclicNext i].2)
  C := Matrix.of fun r _ => Fin.elim0 r
  g := fun r => Fin.elim0 r
  verts j := pairToVec2 v[j]
  nonempty := by omega
  hrep_eq_vrep := by
    ext x
    have hmap : Set.range (fun j : Fin v.size => pairToVec2 v[j]) =
        (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) '' Set.range (fun j : Fin v.size => v[j]) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, pairEquivVec2, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨v[j], ⟨j, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
    rw [hmap, ← LinearMap.image_convexHull (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))]
    have hmem_iff : x ∈ (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) '' carrier v ↔
        vec2ToPair x ∈ carrier v := by
      constructor
      · rintro ⟨p, hp, rfl⟩; simpa [pairEquivVec2] using hp
      · intro hx; exact ⟨vec2ToPair x, hx, pairToVec2_vec2ToPair x⟩
    change x ∈ (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) '' carrier v ↔ _
    rw [hmem_iff, mem_carrier_iff_forall_direction_nonneg hm hcv hs hdir (vec2ToPair x)]
    simp only [Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and]
    refine forall_congr' fun i => ?_
    have hsd := scaled_direction_eq_sub_dotProduct s v[i] v[cyclicNext i] (vec2ToPair x)
    rw [pairToVec2_vec2ToPair] at hsd
    rw [hsd, sub_nonneg]
  tight i := by
    refine ⟨i, ?_⟩
    have hsd := scaled_direction_eq_sub_dotProduct s v[i] v[cyclicNext i] v[i]
    have hd0 : direction v[i] v[cyclicNext i] v[i] = 0 := by
      simp [direction_apply]
    rw [hd0, mul_zero] at hsd
    linarith

/-! ## Section 2: Zero-`MeasureTheory` Affine Farkas Lemma via Hahn–Banach Separation -/

/-- The finitely generated convex cone `{∑ i, t i • gen i | ∀ i, 0 ≤ t i}` in `ℝ^N`. -/
def finCone {N M : ℕ} (gen : Fin M → (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {x | ∃ t : Fin M → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i : Fin M, t i • gen i}

/-- `finCone gen` is convex. -/
theorem convex_finCone {N M : ℕ} (gen : Fin M → (Fin N → ℝ)) : Convex ℝ (finCone gen) := by
  rintro x ⟨tx, htx, rfl⟩ y ⟨ty, hty, rfl⟩ a b ha hb _
  refine ⟨fun i => a * tx i + b * ty i, fun i => add_nonneg (mul_nonneg ha (htx i))
    (mul_nonneg hb (hty i)), ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]

/-- Conic Carathéodory theorem: every point in `finCone gen` is a nonnegative linear combination of
a linearly independent subset of generators `S ⊆ Fin M`. -/
theorem mem_finCone_iff_exists_linearIndependent {N M : ℕ} (gen : Fin M → (Fin N → ℝ))
    (x : Fin N → ℝ) :
    x ∈ finCone gen ↔
      ∃ (S : Finset (Fin M)), LinearIndependent ℝ (fun i : S => gen i) ∧
        ∃ t : S → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i : S, t i • gen i := by
  classical
  constructor
  · rintro ⟨t, ht, rfl⟩
    -- Induction on the cardinality of the support `supp(t) = {i | t i ≠ 0}`.
    suffices haux : ∀ k : ℕ, ∀ (S : Finset (Fin M)), S.card ≤ k →
        ∀ t : Fin M → ℝ, (∀ i ∈ S, 0 ≤ t i) →
        ∃ (S' : Finset (Fin M)), LinearIndependent ℝ (fun i : S' => gen i) ∧
          ∃ t' : S' → ℝ, (∀ i, 0 ≤ t' i) ∧
            (∑ i ∈ S, t i • gen i) = ∑ i : S', t' i • gen i by
      obtain ⟨S', hli, t', ht', heq⟩ := haux M Finset.univ (by simp) t (fun i _ => ht i)
      exact ⟨S', hli, t', ht', heq⟩
    intro k
    induction k with
    | zero =>
        intro S hS t _
        have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
        subst hSe
        refine ⟨∅, linearIndependent_empty_type,
          fun i => (Finset.notMem_empty i.1 i.2).elim,
          fun i => (Finset.notMem_empty i.1 i.2).elim, by simp⟩
    | succ k ih =>
        intro S hS t ht
        -- First drop any `i ∈ S` with `t i = 0`.
        by_cases hzero : ∃ i ∈ S, t i = 0
        · rcases hzero with ⟨i₀, hi₀S, hti₀⟩
          have hcard : (S.erase i₀).card ≤ k := by
            have := Finset.card_erase_of_mem hi₀S; omega
          obtain ⟨S', hli, t', ht', heq⟩ := ih (S.erase i₀) hcard t
            (fun i hi => ht i (Finset.mem_of_mem_erase hi))
          refine ⟨S', hli, t', ht', ?_⟩
          rw [← Finset.add_sum_erase S _ hi₀S, hti₀, zero_smul, zero_add]
          exact heq
        · push Not at hzero
          have htpos : ∀ i ∈ S, 0 < t i := fun i hi => lt_of_le_of_ne (ht i hi) (Ne.symm (hzero i hi))
          by_cases hli : LinearIndependent ℝ (fun i : S => gen i)
          · refine ⟨S, hli, fun i => t i.1, fun i => ht i.1 i.2, ?_⟩
            exact (Finset.sum_coe_sort S (fun i => t i • gen i)).symm
          · -- Linearly dependent: extract a nontrivial relation `∑ i ∈ S, c i • gen i = 0`.
            rw [Fintype.linearIndependent_iff] at hli
            push Not at hli
            rcases hli with ⟨c0, hc0_sum, ⟨i_nz, hi_nz⟩⟩
            -- Flip sign if needed so at least one coefficient is strictly positive.
            let c : S → ℝ := if 0 < c0 i_nz then c0 else fun i => -c0 i
            have hc_sum : (∑ i : S, c i • gen i) = 0 := by
              by_cases hpos : 0 < c0 i_nz
              · have hc_eq : c = c0 := ite_eq_left_iff.mpr fun h => (h hpos).elim
                rw [hc_eq]; exact hc0_sum
              · simp only [c, hpos, ↓reduceIte, neg_smul, Finset.sum_neg_distrib, hc0_sum, neg_zero]
            have hc_pos_ex : ∃ i : S, 0 < c i := by
              by_cases hpos : 0 < c0 i_nz
              · exact ⟨i_nz, by simp [c, hpos]⟩
              · refine ⟨i_nz, ?_⟩
                simp only [c, hpos, ↓reduceIte, Left.neg_pos_iff]
                exact lt_of_le_of_ne (not_lt.mp hpos) hi_nz
            let Pset : Finset S := Finset.univ.filter (fun i : S => 0 < c i)
            have hPne : Pset.Nonempty := by
              rcases hc_pos_ex with ⟨i, hi⟩
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
            obtain ⟨i_min, hi_min_P, hi_min_le⟩ :=
              Pset.exists_min_image (fun i : S => t i.1 / c i) hPne
            have hci_pos : 0 < c i_min := (Finset.mem_filter.mp hi_min_P).2
            let α : ℝ := t i_min.1 / c i_min
            have hα_pos : 0 < α := div_pos (htpos i_min.1 i_min.2) hci_pos
            let t_new : Fin M → ℝ := fun i =>
              if hi : i ∈ S then t i - α * c ⟨i, hi⟩ else 0
            have ht_new_nonneg : ∀ i ∈ S.erase i_min.1, 0 ≤ t_new i := by
              intro i hi
              have hiS : i ∈ S := Finset.mem_of_mem_erase hi
              simp only [t_new, hiS, ↓reduceDIte, sub_nonneg]
              by_cases hci : 0 < c ⟨i, hiS⟩
              · have hmemP : (⟨i, hiS⟩ : S) ∈ Pset :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
                have hle := hi_min_le ⟨i, hiS⟩ hmemP
                exact (le_div_iff₀ hci).mp hle
              · have hcle : c ⟨i, hiS⟩ ≤ 0 := not_lt.mp hci
                have hmul : α * c ⟨i, hiS⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hcle
                exact hmul.trans (ht i hiS)
            have hsum_eq : (∑ i ∈ S, t i • gen i) = ∑ i ∈ S.erase i_min.1, t_new i • gen i := by
              have hzero_min : t_new i_min.1 = 0 := by
                simp only [t_new, i_min.2, ↓reduceDIte, α]
                rw [div_mul_cancel₀ _ hci_pos.ne', sub_self]
              have hfull : (∑ i ∈ S, t_new i • gen i) = ∑ i ∈ S, t i • gen i := by
                have hsplit : (∑ i ∈ S, t_new i • gen i) =
                    (∑ i ∈ S, t i • gen i) - α • (∑ i : S, c i • gen i) := by
                  rw [Finset.smul_sum, ← Finset.sum_coe_sort S (fun i => t_new i • gen i),
                    ← Finset.sum_coe_sort S (fun i => t i • gen i), ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [t_new, i.2, ↓reduceDIte, sub_smul, mul_smul]
                rw [hsplit, hc_sum, smul_zero, sub_zero]
              rw [← hfull, ← Finset.add_sum_erase S _ i_min.2, hzero_min, zero_smul, zero_add]
            have hcard : (S.erase i_min.1).card ≤ k := by
              have := Finset.card_erase_of_mem i_min.2; omega
            obtain ⟨S', hli', t', ht', heq⟩ := ih (S.erase i_min.1) hcard t_new ht_new_nonneg
            exact ⟨S', hli', t', ht', hsum_eq.trans heq⟩
  · rintro ⟨S, _, t, ht, rfl⟩
    refine ⟨fun i => if hi : i ∈ S then t ⟨i, hi⟩ else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact ht ⟨i, hi⟩
      · exact le_rfl
    · have h1 : (∑ i : S, t i • gen i) =
          ∑ i : S, (if hi : i.1 ∈ S then t ⟨i.1, hi⟩ else 0) • gen i.1 := by
        refine Finset.sum_congr rfl fun i _ => by simp [i.2]
      rw [h1, Finset.sum_coe_sort S (fun i => (if hi : i ∈ S then t ⟨i, hi⟩ else 0) • gen i)]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      simp [hi]

/-- Every finitely generated cone `finCone gen ⊆ ℝ^N` is closed (`0` `MeasureTheory`). -/
theorem isClosed_finCone {N M : ℕ} (gen : Fin M → (Fin N → ℝ)) : IsClosed (finCone gen) := by
  classical
  have hunion : finCone gen =
      ⋃ (S : Finset (Fin M)) (_hS : LinearIndependent ℝ (fun i : S => gen i)),
        (fun t : S → ℝ => ∑ i : S, t i • gen i) '' {t : S → ℝ | ∀ i, 0 ≤ t i} := by
    ext x
    rw [mem_finCone_iff_exists_linearIndependent]
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hli, t, ht, rfl⟩; exact ⟨S, hli, t, ht, rfl⟩
    · rintro ⟨S, hli, t, ht, rfl⟩; exact ⟨S, hli, t, ht, rfl⟩
  rw [hunion]
  refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun S hli => ?_
  let L : (S → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun t => ∑ i : S, t i • gen i
      map_add' := fun t₁ t₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c t => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    exact funext (Fintype.linearIndependent_iff.mp hli t ht)
  have hce : Topology.IsClosedEmbedding L := LinearMap.isClosedEmbedding_of_injective hker
  have hpos_closed : IsClosed {t : S → ℝ | ∀ i : S, 0 ≤ t i} := by
    have heq : {t : S → ℝ | ∀ i : S, 0 ≤ t i} = ⋂ i : S, {t : S → ℝ | 0 ≤ t i} := by
      ext t; simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact hce.isClosedMap _ hpos_closed

/-- **Affine Farkas Lemma (`0` `MeasureTheory`, via `geometric_hahn_banach_closed_point`):**
Let `Q = {w ∈ ℝ^e : C w = g ∧ E w ≤ f}` be nonempty. If every `w ∈ Q` satisfies `c · w ≤ δ`, then
there exist nonnegative multipliers `t : Fin k → ℝ` and free multipliers `μ : Fin p → ℝ` such that
`c = E^T t + C^T μ` and `t · f + μ · g ≤ δ`. -/
theorem affine_farkas_lemma {e k p : ℕ}
    (E : Matrix (Fin k) (Fin e) ℝ) (f : Fin k → ℝ)
    (C : Matrix (Fin p) (Fin e) ℝ) (g : Fin p → ℝ)
    (c : Fin e → ℝ) (δ : ℝ)
    (hne : ∃ w₀ : Fin e → ℝ, (∀ r, C r ⬝ᵥ w₀ = g r) ∧ (∀ l, E l ⬝ᵥ w₀ ≤ f l))
    (hvalid : ∀ w : Fin e → ℝ, (∀ r, C r ⬝ᵥ w = g r) → (∀ l, E l ⬝ᵥ w ≤ f l) → c ⬝ᵥ w ≤ δ) :
    ∃ (t : Fin k → ℝ) (μ : Fin p → ℝ),
      (∀ l, 0 ≤ t l) ∧
      (∀ j : Fin e, c j = (∑ l, t l * E l j) + ∑ r, μ r * C r j) ∧
      (∑ l, t l * f l) + (∑ r, μ r * g r) ≤ δ := by
  -- Embed `(a, α) ∈ ℝ^e × ℝ` into `Fin (e + 1) → ℝ` via `Fin.snoc a α`.
  let M : ℕ := k + p + p + 1
  let gen : Fin M → (Fin (e + 1) → ℝ) := fun idx =>
    if h1 : idx.val < k then
      Fin.snoc (E ⟨idx.val, h1⟩) (f ⟨idx.val, h1⟩)
    else if h2 : idx.val < k + p then
      Fin.snoc (C ⟨idx.val - k, by omega⟩) (g ⟨idx.val - k, by omega⟩)
    else if h3 : idx.val < k + p + p then
      Fin.snoc (-C ⟨idx.val - k - p, by omega⟩) (-g ⟨idx.val - k - p, by omega⟩)
    else
      Fin.snoc (0 : Fin e → ℝ) (1 : ℝ)
  let target : Fin (e + 1) → ℝ := Fin.snoc c δ
  have hmem : target ∈ finCone gen := by
    by_contra hnot
    obtain ⟨φ, u, hφ_cone, hφ_target⟩ :=
      geometric_hahn_banach_closed_point (convex_finCone gen) (isClosed_finCone gen) hnot
    -- Because `finCone gen` is a cone (`0 ∈ K` and `λ • z ∈ K` for `λ ≥ 0`), `φ ≤ 0` on `K`.
    have hzero_mem : (0 : Fin (e + 1) → ℝ) ∈ finCone gen :=
      ⟨0, fun _ => le_rfl, by simp⟩
    have hu_pos : 0 < u := by
      have := hφ_cone 0 hzero_mem
      simpa using this
    have hφ_nonpos : ∀ z ∈ finCone gen, φ z ≤ 0 := by
      intro z hz
      by_contra hpos
      push Not at hpos
      rcases hz with ⟨tz, htz, rfl⟩
      let lam : ℝ := u / φ (∑ i, tz i • gen i)
      have hlam : 0 ≤ lam := div_nonneg hu_pos.le hpos.le
      have hscaled : lam • (∑ i, tz i • gen i) ∈ finCone gen := by
        refine ⟨fun i => lam * tz i, fun i => mul_nonneg hlam (htz i), ?_⟩
        simp only [Finset.smul_sum, mul_smul]
      have hlt := hφ_cone _ hscaled
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
      exact lt_irrefl u hlt
    have hφ_target_pos : 0 < φ target := hu_pos.trans hφ_target
    -- Decompose `φ(Fin.snoc a α) = a ⬝ᵥ y + α * τ`.
    let basisVec : Fin (e + 1) → (Fin (e + 1) → ℝ) := fun i j => if i = j then 1 else 0
    let y : Fin e → ℝ := fun j => φ (basisVec j.castSucc)
    let τ : ℝ := φ (basisVec (Fin.last e))
    have hφ_eval : ∀ (a : Fin e → ℝ) (α : ℝ), φ (Fin.snoc a α) = a ⬝ᵥ y + α * τ := by
      intro a α
      have hdecomp : Fin.snoc a α =
          (∑ j : Fin e, a j • basisVec j.castSucc) + α • basisVec (Fin.last e) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            basisVec, ite_true, mul_one]
          have h0 : (∑ j : Fin e, a j * if j.castSucc = Fin.last e then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [Fin.castSucc_ne_last]
          rw [h0, zero_add]
        · intro j
          simp only [Fin.snoc_castSucc, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            basisVec, (Fin.castSucc_ne_last j).symm, ite_false, mul_zero, add_zero]
          have heq : ∀ j' : Fin e,
              (if j'.castSucc = j.castSucc then (1 : ℝ) else 0) = if j' = j then 1 else 0 := by
            intro j'
            simp [Fin.castSucc_inj]
          simp only [heq]
          simp
      rw [hdecomp, map_add, map_sum, map_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, map_smul, smul_eq_mul, y]
    have hgen_mem : ∀ idx : Fin M, gen idx ∈ finCone gen := fun idx =>
      ⟨fun i => if i = idx then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩
    have hτ_le : τ ≤ 0 := by
      let idx_last : Fin M := ⟨k + p + p, by omega⟩
      have hle := hφ_nonpos _ (hgen_mem idx_last)
      have hgen_last : gen idx_last = Fin.snoc (0 : Fin e → ℝ) 1 := by
        have h1 : ¬ (k + p + p < k) := by omega
        have h2 : ¬ (k + p + p < k + p) := by omega
        simp [gen, idx_last, h1, h2]
      rw [hgen_last, hφ_eval] at hle
      simpa using hle
    have hE_le : ∀ l : Fin k, E l ⬝ᵥ y + f l * τ ≤ 0 := by
      intro l
      let idx : Fin M := ⟨l.val, by omega⟩
      have hle := hφ_nonpos _ (hgen_mem idx)
      have hg : gen idx = Fin.snoc (E l) (f l) := by simp [gen, idx, l.isLt]
      rw [hg, hφ_eval] at hle
      exact hle
    have hC_eq : ∀ r : Fin p, C r ⬝ᵥ y + g r * τ = 0 := by
      intro r
      let idx1 : Fin M := ⟨k + r.val, by omega⟩
      let idx2 : Fin M := ⟨k + p + r.val, by omega⟩
      have h1 := hφ_nonpos _ (hgen_mem idx1)
      have h2 := hφ_nonpos _ (hgen_mem idx2)
      have hg1 : gen idx1 = Fin.snoc (C r) (g r) := by
        have hlt1 : ¬ (k + r.val < k) := by omega
        have hlt2 : k + r.val < k + p := by omega
        have hsub : k + r.val - k = r.val := by omega
        simp only [gen, idx1, hlt1, ↓reduceDIte, hlt2]
        congr 2 <;> exact Fin.ext hsub
      have hg2 : gen idx2 = Fin.snoc (-C r) (-g r) := by
        have hlt1 : ¬ (k + p + r.val < k) := by omega
        have hlt2 : ¬ (k + p + r.val < k + p) := by omega
        have hlt3 : k + p + r.val < k + p + p := by omega
        have hsub : k + p + r.val - k - p = r.val := by omega
        simp only [gen, idx2, hlt1, ↓reduceDIte, hlt2, hlt3]
        congr 2 <;> congr 1 <;> exact Fin.ext hsub
      rw [hg1, hφ_eval] at h1
      rw [hg2, hφ_eval, neg_dotProduct] at h2
      linarith
    have hc_gt : 0 < c ⬝ᵥ y + δ * τ := by
      simpa [target, hφ_eval] using hφ_target_pos
    -- Split on `τ < 0` vs `τ = 0`.
    rcases lt_or_eq_of_le hτ_le with hτ_neg | hτ_zero
    · let s : ℝ := (-τ)⁻¹
      have hs_pos : 0 < s := inv_pos.mpr (neg_pos.mpr hτ_neg)
      let w : Fin e → ℝ := s • y
      have hCw : ∀ r, C r ⬝ᵥ w = g r := by
        intro r
        rw [dotProduct_smul, smul_eq_mul]
        have hr := hC_eq r
        have hcy : C r ⬝ᵥ y = (-τ) * g r := by linarith
        rw [hcy, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hτ_neg.ne), one_mul]
      have hEw : ∀ l, E l ⬝ᵥ w ≤ f l := by
        intro l
        rw [dotProduct_smul, smul_eq_mul]
        have hl := hE_le l
        have hey : E l ⬝ᵥ y ≤ (-τ) * f l := by linarith
        calc s * (E l ⬝ᵥ y) ≤ s * ((-τ) * f l) := mul_le_mul_of_nonneg_left hey hs_pos.le
          _ = f l := by rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hτ_neg.ne), one_mul]
      have hcw_le : c ⬝ᵥ w ≤ δ := hvalid w hCw hEw
      have hcw_gt : δ < c ⬝ᵥ w := by
        rw [dotProduct_smul, smul_eq_mul]
        have hcy : (-τ) * δ < c ⬝ᵥ y := by linarith
        calc δ = s * ((-τ) * δ) := by
              rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hτ_neg.ne), one_mul]
          _ < s * (c ⬝ᵥ y) := mul_lt_mul_of_pos_left hcy hs_pos
      linarith
    · rcases hne with ⟨w₀, hCw₀, hEw₀⟩
      rw [hτ_zero] at hE_le hC_eq hc_gt
      simp only [mul_zero, add_zero] at hE_le hC_eq hc_gt
      let lam : ℝ := max 1 ((δ - c ⬝ᵥ w₀ + 1) / (c ⬝ᵥ y))
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let w : Fin e → ℝ := w₀ + lam • y
      have hCw : ∀ r, C r ⬝ᵥ w = g r := by
        intro r
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hCw₀ r, hC_eq r, mul_zero, add_zero]
      have hEw : ∀ l, E l ⬝ᵥ w ≤ f l := by
        intro l
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        nlinarith [hEw₀ l, hE_le l]
      have hcw_le : c ⬝ᵥ w ≤ δ := hvalid w hCw hEw
      have hcw_gt : δ < c ⬝ᵥ w := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hlam_ge : (δ - c ⬝ᵥ w₀ + 1) / (c ⬝ᵥ y) ≤ lam := le_max_right _ _
        have hmul : δ - c ⬝ᵥ w₀ + 1 ≤ lam * (c ⬝ᵥ y) := (div_le_iff₀ hc_gt).mp hlam_ge
        linarith
      linarith
  -- Unpack `target ∈ finCone gen` into `t`, `μ = μ⁺ - μ⁻`, and slack `s ≥ 0`.
  rcases hmem with ⟨coeff, hcoeff, hsum⟩
  let t : Fin k → ℝ := fun l => coeff ⟨l.val, by omega⟩
  let μ : Fin p → ℝ := fun r => coeff ⟨k + r.val, by omega⟩ - coeff ⟨k + p + r.val, by omega⟩
  let s : ℝ := coeff ⟨k + p + p, by omega⟩
  have ht_nn : ∀ l, 0 ≤ t l := fun l => hcoeff ⟨l.val, by omega⟩
  have hs_nn : 0 ≤ s := hcoeff ⟨k + p + p, by omega⟩
  -- Split the `Fin M` sum into its four contiguous blocks `k`, `p`, `p`, `1`.
  have hsplit_sum : ∀ F : Fin M → ℝ,
      (∑ idx : Fin M, F idx) =
        (∑ l : Fin k, F ⟨l.val, by omega⟩) +
        (∑ r : Fin p, F ⟨k + r.val, by omega⟩) +
        (∑ r : Fin p, F ⟨k + p + r.val, by omega⟩) +
        F ⟨k + p + p, by omega⟩ := by
    intro F
    have hM1 : (∑ idx : Fin M, F idx) =
        (∑ idx : Fin (k + p + p), F ⟨idx.val, by omega⟩) + F ⟨k + p + p, by omega⟩ := by
      exact Fin.sum_univ_castSucc (fun idx : Fin (k + p + p + 1) => F idx)
    rw [hM1]
    congr 1
    have hM2 : (∑ idx : Fin (k + p + p), F ⟨idx.val, by omega⟩) =
        (∑ idx : Fin (k + p), F ⟨idx.val, by omega⟩) +
        (∑ r : Fin p, F ⟨k + p + r.val, by omega⟩) := by
      exact Fin.sum_univ_add (a := k + p) (b := p)
        (fun idx : Fin (k + p + p) => F ⟨idx.val, by omega⟩)
    rw [hM2]
    congr 1
    exact Fin.sum_univ_add (a := k) (b := p)
      (fun idx : Fin (k + p) => F ⟨idx.val, by omega⟩)
  refine ⟨t, μ, ht_nn, ?_, ?_⟩
  · intro j
    have hcoord := congrArg (fun v : Fin (e + 1) → ℝ => v j.castSucc) hsum
    simp only [target, Fin.snoc_castSucc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [hsplit_sum] at hcoord
    have hb1 : (∑ l : Fin k, coeff ⟨l.val, by omega⟩ * gen ⟨l.val, by omega⟩ j.castSucc) =
        ∑ l : Fin k, t l * E l j := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [t, gen, l.isLt]
    have hb2 : (∑ r : Fin p, coeff ⟨k + r.val, by omega⟩ * gen ⟨k + r.val, by omega⟩ j.castSucc) =
        ∑ r : Fin p, coeff ⟨k + r.val, by omega⟩ * C r j := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.val < p := r.isLt
      have h1 : ¬ (k + r.val < k) := by omega
      have h2 : k + r.val < k + p := by omega
      have hsub : (⟨k + r.val - k, by omega⟩ : Fin p) = r := Fin.ext (by dsimp only; omega)
      simp only [gen, h1, ↓reduceDIte, h2, Fin.snoc_castSucc, hsub]
    have hb3 : (∑ r : Fin p,
        coeff ⟨k + p + r.val, by omega⟩ * gen ⟨k + p + r.val, by omega⟩ j.castSucc) =
        -(∑ r : Fin p, coeff ⟨k + p + r.val, by omega⟩ * C r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.val < p := r.isLt
      have h1 : ¬ (k + p + r.val < k) := by omega
      have h2 : ¬ (k + p + r.val < k + p) := by omega
      have h3 : k + p + r.val < k + p + p := by omega
      have hsub : (⟨k + p + r.val - k - p, by omega⟩ : Fin p) = r := Fin.ext (by dsimp only; omega)
      simp only [gen, h1, ↓reduceDIte, h2, h3, Fin.snoc_castSucc, Pi.neg_apply, hsub, mul_neg]
    have hb4 : coeff ⟨k + p + p, by omega⟩ * gen ⟨k + p + p, by omega⟩ j.castSucc = 0 := by
      have h1 : ¬ (k + p + p < k) := by omega
      have h2 : ¬ (k + p + p < k + p) := by omega
      simp [gen, h1, h2]
    rw [hb1, hb2, hb3, hb4, add_zero] at hcoord
    rw [hcoord, add_assoc]
    congr 1
    simp only [μ, sub_mul, Finset.sum_sub_distrib]
    ring
  · have hcoord := congrArg (fun v : Fin (e + 1) → ℝ => v (Fin.last e)) hsum
    simp only [target, Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [hsplit_sum] at hcoord
    have hb1 : (∑ l : Fin k, coeff ⟨l.val, by omega⟩ * gen ⟨l.val, by omega⟩ (Fin.last e)) =
        ∑ l : Fin k, t l * f l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [t, gen, l.isLt]
    have hb2 : (∑ r : Fin p,
        coeff ⟨k + r.val, by omega⟩ * gen ⟨k + r.val, by omega⟩ (Fin.last e)) =
        ∑ r : Fin p, coeff ⟨k + r.val, by omega⟩ * g r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.val < p := r.isLt
      have h1 : ¬ (k + r.val < k) := by omega
      have h2 : k + r.val < k + p := by omega
      have hsub : (⟨k + r.val - k, by omega⟩ : Fin p) = r := Fin.ext (by dsimp only; omega)
      simp only [gen, h1, ↓reduceDIte, h2, Fin.snoc_last, hsub]
    have hb3 : (∑ r : Fin p,
        coeff ⟨k + p + r.val, by omega⟩ * gen ⟨k + p + r.val, by omega⟩ (Fin.last e)) =
        -(∑ r : Fin p, coeff ⟨k + p + r.val, by omega⟩ * g r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.val < p := r.isLt
      have h1 : ¬ (k + p + r.val < k) := by omega
      have h2 : ¬ (k + p + r.val < k + p) := by omega
      have h3 : k + p + r.val < k + p + p := by omega
      have hsub : (⟨k + p + r.val - k - p, by omega⟩ : Fin p) = r := Fin.ext (by dsimp only; omega)
      simp only [gen, h1, ↓reduceDIte, h2, h3, Fin.snoc_last, hsub, mul_neg]
    have hb4 : coeff ⟨k + p + p, by omega⟩ * gen ⟨k + p + p, by omega⟩ (Fin.last e) = s := by
      have h1 : ¬ (k + p + p < k) := by omega
      have h2 : ¬ (k + p + p < k + p) := by omega
      simp [s, gen, h1, h2]
    rw [hb1, hb2, hb3, hb4] at hcoord
    have hμ : (∑ r : Fin p, μ r * g r) =
        (∑ r : Fin p, coeff ⟨k + r.val, by omega⟩ * g r) -
        (∑ r : Fin p, coeff ⟨k + p + r.val, by omega⟩ * g r) := by
      simp only [μ, sub_mul, Finset.sum_sub_distrib]
    linarith

/-! ## Section 3: Zero-Column Pruning and Yannakakis's Theorem 1 -/

/-- Zero-column pruning: given any rank-`r` nonnegative factorization `S = T * U`, dropping all
identically zero columns of `T` (and corresponding rows of `U`) produces a rank `r' ≤ r`
nonnegative factorization `S = T' * U'` in which every column of `T'` has a strictly positive
entry. This unconditionally guarantees boundedness of the Yannakakis lifted polyhedron. -/
theorem prune_zero_cols_nonnegFactorization {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (F : NonnegFactorization S r) :
    ∃ (r' : ℕ) (F' : NonnegFactorization S r'),
      r' ≤ r ∧ ∀ l : Fin r', ∃ i : Fin m, 0 < F'.T i l := by
  classical
  let active : Finset (Fin r) := Finset.univ.filter (fun l => ∃ i : Fin m, 0 < F.T i l)
  let r' : ℕ := active.card
  have hr' : r' ≤ r := by
    simpa [r'] using (Finset.card_le_univ active)
  let e : Fin r' ≃ active := (Fintype.equivFinOfCardEq (by simp [r'])).symm
  let T' : Matrix (Fin m) (Fin r') ℝ := fun i l => F.T i (e l).1
  let U' : Matrix (Fin r') (Fin n) ℝ := fun l j => F.U (e l).1 j
  refine ⟨r', ⟨T', U', fun i l => F.T_nonneg i (e l).1, fun l j => F.U_nonneg (e l).1 j, ?_⟩,
    hr', fun l => (Finset.mem_filter.mp (e l).2).2⟩
  ext i j
  rw [← F.mul_eq]
  simp only [Matrix.mul_apply, T', U']
  calc ∑ l : Fin r', F.T i (e l).1 * F.U (e l).1 j
      = ∑ x : active, F.T i x.1 * F.U x.1 j :=
        Equiv.sum_comp e (fun x : active => F.T i x.1 * F.U x.1 j)
    _ = ∑ l ∈ active, F.T i l * F.U l j :=
        Finset.sum_coe_sort active (fun l => F.T i l * F.U l j)
    _ = ∑ l : Fin r, F.T i l * F.U l j := by
        refine Finset.sum_subset (Finset.subset_univ active) fun l _ hl => ?_
        have hnot : ¬ ∃ i' : Fin m, 0 < F.T i' l := by
          simpa [active] using hl
        push Not at hnot
        have hzero : F.T i l = 0 := le_antisymm (hnot i) (F.T_nonneg i l)
        rw [hzero, zero_mul]

/-- Forward direction of Yannakakis's theorem: any rank-`r` nonnegative factorization of `S(P)`
yields a bounded linear extension of `P` of size `r' ≤ r`, hence `xc(P) ≤ r`. -/
theorem hasXcLe_of_nonnegFactorization {d m p n r : ℕ} (P : PolytopeRep d m p n)
    (F : NonnegFactorization (slackMatrix P) r) :
    ∃ r' ≤ r, HasXcLe P.set r' := by
  obtain ⟨r', F', hr', hcol_pos⟩ := prune_zero_cols_nonnegFactorization F
  obtain ⟨Bx, hBx0, hBx⟩ := P.bounded
  -- Bound the maximum slack `M_slack` over `P` using `Bx`.
  let M_slack : ℝ := 1 + ∑ i : Fin m, (|P.b i| + ∑ c : Fin d, |P.A i c| * Bx)
  have hM_nonneg : 0 ≤ M_slack := by
    have h1 : 0 ≤ ∑ i : Fin m, (|P.b i| + ∑ c : Fin d, |P.A i c| * Bx) :=
      Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) hBx0)
    linarith
  have hslack_le : ∀ x ∈ P.set, ∀ i : Fin m, P.b i - P.A i ⬝ᵥ x ≤ M_slack := by
    intro x hx i
    have hdot : |P.A i ⬝ᵥ x| ≤ ∑ c : Fin d, |P.A i c| * Bx := by
      calc |∑ c : Fin d, P.A i c * x c|
          ≤ ∑ c : Fin d, |P.A i c * x c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c : Fin d, |P.A i c| * |x c| := by
            refine Finset.sum_congr rfl fun c _ => abs_mul _ _
        _ ≤ ∑ c : Fin d, |P.A i c| * Bx :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hBx x hx c) (abs_nonneg _)
    have hterm : |P.b i| + ∑ c : Fin d, |P.A i c| * Bx ≤
        ∑ i' : Fin m, (|P.b i'| + ∑ c : Fin d, |P.A i' c| * Bx) :=
      Finset.single_le_sum (fun i' _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) hBx0)) (Finset.mem_univ i)
    have hb_le : P.b i ≤ |P.b i| := le_abs_self _
    have ha_le : -(P.A i ⬝ᵥ x) ≤ |P.A i ⬝ᵥ x| := neg_le_abs _
    linarith
  choose posRow hposRow using hcol_pos
  let By : ℝ := ∑ l : Fin r', M_slack / F'.T (posRow l) l
  have hBy0 : 0 ≤ By := Finset.sum_nonneg fun l _ => div_nonneg hM_nonneg (hposRow l).le
  -- Encode `(x, y) ∈ ℝ^d × ℝ^{r'}` in `Fin (d + r') → ℝ`, with `p + m` equations and `r'` inequalities.
  let splitX : (Fin (d + r') → ℝ) → (Fin d → ℝ) := fun w c => w ⟨c.val, by omega⟩
  let splitY : (Fin (d + r') → ℝ) → (Fin r' → ℝ) := fun w l => w ⟨d + l.val, by omega⟩
  let E_ext : Matrix (Fin r') (Fin (d + r')) ℝ :=
    fun l j => if j.val = d + l.val then -1 else 0
  let f_ext : Fin r' → ℝ := fun _ => 0
  let C_ext : Matrix (Fin (p + m)) (Fin (d + r')) ℝ := fun idx j =>
    if hidx : idx.val < p then
      if hj : j.val < d then P.C ⟨idx.val, hidx⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < d then P.A ⟨idx.val - p, by omega⟩ ⟨j.val, hj⟩
      else F'.T ⟨idx.val - p, by omega⟩ ⟨j.val - d, by omega⟩
  let g_ext : Fin (p + m) → ℝ := fun idx =>
    if hidx : idx.val < p then P.g ⟨idx.val, hidx⟩ else P.b ⟨idx.val - p, by omega⟩
  let proj_ext : Matrix (Fin d) (Fin (d + r')) ℝ :=
    fun c j => if j.val = c.val then 1 else 0
  have hdot_E : ∀ (l : Fin r') (w : Fin (d + r') → ℝ), E_ext l ⬝ᵥ w = -splitY w l := by
    intro l w
    simp only [dotProduct, E_ext, splitY]
    have hidx : (⟨d + l.val, by omega⟩ : Fin (d + r')) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨d + l.val, by omega⟩ : Fin (d + r'))]
    · simp
    · intro j _ hne
      have hnv : j.val ≠ d + l.val := fun h => hne (Fin.ext h)
      simp [hnv]
    · intro h; exact (h hidx).elim
  have hdot_proj : ∀ (w : Fin (d + r') → ℝ), proj_ext *ᵥ w = splitX w := by
    intro w
    ext c
    simp only [Matrix.mulVec, dotProduct, proj_ext, splitX]
    rw [Finset.sum_eq_single (⟨c.val, by omega⟩ : Fin (d + r'))]
    · simp
    · intro j _ hne
      have hnv : j.val ≠ c.val := fun h => hne (Fin.ext h)
      simp [hnv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_C1 : ∀ (r0 : Fin p) (w : Fin (d + r') → ℝ),
      C_ext ⟨r0.val, by omega⟩ ⬝ᵥ w = P.C r0 ⬝ᵥ splitX w := by
    intro r0 w
    simp only [dotProduct]
    rw [Fin.sum_univ_add]
    have h1 : (∑ c : Fin d, C_ext ⟨r0.val, by omega⟩ (Fin.castAdd r' c) *
        w (Fin.castAdd r' c)) = ∑ c : Fin d, P.C r0 c * splitX w c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [C_ext, Fin.val_castAdd, r0.isLt, ↓reduceDIte, c.isLt, splitX]
      rfl
    have h2 : (∑ l : Fin r', C_ext ⟨r0.val, by omega⟩ (Fin.natAdd d l) *
        w (Fin.natAdd d l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnot : ¬ (d + l.val < d) := by omega
      simp [C_ext, r0.isLt, hnot]
    rw [h1, h2, add_zero]
  have hdot_C2 : ∀ (i : Fin m) (w : Fin (d + r') → ℝ),
      C_ext ⟨p + i.val, by omega⟩ ⬝ᵥ w = P.A i ⬝ᵥ splitX w + F'.T i ⬝ᵥ splitY w := by
    intro i w
    have hi : i.val < m := i.isLt
    simp only [dotProduct]
    rw [Fin.sum_univ_add]
    have hnotp : ¬ (p + i.val < p) := by omega
    have hsubp : (⟨p + i.val - p, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      have hc : c.val < d := c.isLt
      simp only [C_ext, Fin.val_castAdd, hnotp, ↓reduceDIte, hc, hsubp, splitX]
      rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hl : l.val < r' := l.isLt
      have hnotd : ¬ (d + l.val < d) := by omega
      have hsubd : (⟨d + l.val - d, by omega⟩ : Fin r') = l := Fin.ext (by dsimp only; omega)
      simp only [C_ext, Fin.val_natAdd, hnotp, ↓reduceDIte, hnotd, hsubp, hsubd, splitY]
      rfl
  have hg1 : ∀ r0 : Fin p, g_ext ⟨r0.val, by omega⟩ = P.g r0 := fun r0 => by
    simp [g_ext, r0.isLt]
  have hg2 : ∀ i : Fin m, g_ext ⟨p + i.val, by omega⟩ = P.b i := fun i => by
    have hi : i.val < m := i.isLt
    have hnotp : ¬ (p + i.val < p) := by omega
    simp [g_ext, hnotp]
  have hQ_iff : ∀ w : Fin (d + r') → ℝ,
      ((∀ idx, C_ext idx ⬝ᵥ w = g_ext idx) ∧ (∀ l, E_ext l ⬝ᵥ w ≤ f_ext l)) ↔
        (∀ r0 : Fin p, P.C r0 ⬝ᵥ splitX w = P.g r0) ∧
        (∀ i : Fin m, P.A i ⬝ᵥ splitX w + F'.T i ⬝ᵥ splitY w = P.b i) ∧
        (∀ l : Fin r', 0 ≤ splitY w l) := by
    intro w
    constructor
    · rintro ⟨hC, hE⟩
      refine ⟨fun r0 => ?_, fun i => ?_, fun l => ?_⟩
      · have h := hC ⟨r0.val, by omega⟩
        rwa [hdot_C1, hg1] at h
      · have h := hC ⟨p + i.val, by omega⟩
        rwa [hdot_C2, hg2] at h
      · have h := hE l
        rw [hdot_E] at h
        linarith
    · rintro ⟨hC1, hC2, hy⟩
      refine ⟨fun idx => ?_, fun l => ?_⟩
      · have hidx_lt : idx.val < p + m := idx.isLt
        by_cases hidx : idx.val < p
        · have heq : idx = ⟨(⟨idx.val, hidx⟩ : Fin p).val, by omega⟩ := Fin.ext rfl
          rw [heq, hdot_C1, hg1]
          exact hC1 ⟨idx.val, hidx⟩
        · have heq : idx = ⟨p + (⟨idx.val - p, by omega⟩ : Fin m).val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq, hdot_C2, hg2]
          exact hC2 ⟨idx.val - p, by omega⟩
      · rw [hdot_E]
        change -splitY w l ≤ 0
        linarith [hy l]
  refine ⟨r', hr', ⟨{
    dim := d + r'
    eqCount := p + m
    E := E_ext
    f := f_ext
    C := C_ext
    g := g_ext
    proj := proj_ext
    bounded := ⟨Bx + By, fun w hC hE j => by
      obtain ⟨hC1, hC2, hy⟩ := (hQ_iff w).mp ⟨hC, hE⟩
      have hxP : splitX w ∈ P.set := by
        rw [PolytopeRep.set, P.hrep_eq_vrep]
        refine ⟨hC1, fun i => ?_⟩
        have hTy : 0 ≤ F'.T i ⬝ᵥ splitY w :=
          Finset.sum_nonneg fun l _ => mul_nonneg (F'.T_nonneg i l) (hy l)
        linarith [hC2 i]
      have hj_lt : j.val < d + r' := j.isLt
      by_cases hj : j.val < d
      · have hxj : w j = splitX w ⟨j.val, hj⟩ := rfl
        rw [hxj]
        exact (hBx (splitX w) hxP ⟨j.val, hj⟩).trans (by linarith)
      · let l : Fin r' := ⟨j.val - d, by omega⟩
        have hyj : w j = splitY w l := by
          simp only [splitY, l]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hyj, abs_of_nonneg (hy l)]
        let i₀ : Fin m := posRow l
        have hterm_le : F'.T i₀ l * splitY w l ≤ F'.T i₀ ⬝ᵥ splitY w :=
          Finset.single_le_sum (f := fun l' : Fin r' => F'.T i₀ l' * splitY w l')
            (fun l' _ => mul_nonneg (F'.T_nonneg i₀ l') (hy l')) (Finset.mem_univ l)
        have hTy_le : F'.T i₀ ⬝ᵥ splitY w ≤ M_slack := by
          have := hslack_le (splitX w) hxP i₀
          linarith [hC2 i₀]
        have hyl_le : splitY w l ≤ M_slack / F'.T i₀ l := by
          rw [le_div_iff₀ (hposRow l), mul_comm]
          exact hterm_le.trans hTy_le
        have hdiv_le : M_slack / F'.T i₀ l ≤ By :=
          Finset.single_le_sum (f := fun l' : Fin r' => M_slack / F'.T (posRow l') l')
            (fun l' _ => div_nonneg hM_nonneg (hposRow l').le) (Finset.mem_univ l)
        linarith⟩
    proj_eq := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hdot_proj]
        obtain ⟨hC1, hC2, hy⟩ := (hQ_iff w).mp hw
        rw [PolytopeRep.set, P.hrep_eq_vrep]
        refine ⟨hC1, fun i => ?_⟩
        have hTy : 0 ≤ F'.T i ⬝ᵥ splitY w :=
          Finset.sum_nonneg fun l _ => mul_nonneg (F'.T_nonneg i l) (hy l)
        linarith [hC2 i]
      · intro hx
        obtain ⟨lam, hlam0, hlam1, hxcomb⟩ := P.exists_convex_comb hx
        let y : Fin r' → ℝ := F'.U *ᵥ lam
        let w : Fin (d + r') → ℝ := fun j =>
          if hj : j.val < d then x ⟨j.val, hj⟩ else y ⟨j.val - d, by omega⟩
        have hwx : splitX w = x := by
          ext c; simp [splitX, w, c.isLt]
        have hwy : splitY w = y := by
          ext l
          have hl : l.val < r' := l.isLt
          have hnotd : ¬ (d + l.val < d) := by omega
          simp [splitY, w, hnotd]
        refine ⟨w, (hQ_iff w).mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · intro r0; rw [hwx]; exact P.eq_of_mem hx r0
        · intro i
          rw [hwx, hwy]
          have hTy : F'.T i ⬝ᵥ y = (slackMatrix P *ᵥ lam) i := by
            change (F'.T *ᵥ (F'.U *ᵥ lam)) i = _
            rw [Matrix.mulVec_mulVec, F'.mul_eq]
          rw [hTy]
          change P.A i ⬝ᵥ x + ∑ j : Fin n, (P.b i - P.A i ⬝ᵥ P.verts j) * lam j = P.b i
          have hAx : P.A i ⬝ᵥ x = ∑ j : Fin n, lam j * (P.A i ⬝ᵥ P.verts j) := by
            simp only [dotProduct]
            calc ∑ c : Fin d, P.A i c * x c
                = ∑ c : Fin d, P.A i c * ∑ j : Fin n, lam j * P.verts j c := by
                  refine Finset.sum_congr rfl fun c _ => by rw [hxcomb c]
              _ = ∑ c : Fin d, ∑ j : Fin n, lam j * (P.A i c * P.verts j c) := by
                  refine Finset.sum_congr rfl fun c _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ j : Fin n, ∑ c : Fin d, lam j * (P.A i c * P.verts j c) := Finset.sum_comm
              _ = ∑ j : Fin n, lam j * ∑ c : Fin d, P.A i c * P.verts j c := by
                  refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          have hS : (∑ j : Fin n, (P.b i - P.A i ⬝ᵥ P.verts j) * lam j) =
              P.b i - ∑ j : Fin n, lam j * (P.A i ⬝ᵥ P.verts j) := by
            simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hlam1, mul_one]
            congr 1
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hS, hAx]
          ring
        · intro l
          rw [hwy]
          change 0 ≤ ∑ j : Fin n, F'.U l j * lam j
          exact Finset.sum_nonneg fun j _ => mul_nonneg (F'.U_nonneg l j) (hlam0 j)
        · rw [hdot_proj, hwx]
  }⟩⟩

/-- Converse direction of Yannakakis's theorem: any size-`k` bounded linear extension of `P`
induces a rank-`k` nonnegative factorization of `slackMatrix P` via the Affine Farkas Lemma. -/
theorem hasNonnegRankLe_of_extension {d m p n k : ℕ} (P : PolytopeRep d m p n)
    (ext : Extension P.set k) :
    HasNonnegRankLe (slackMatrix P) k := by
  classical
  -- Choose a lifted preimage `w_j ∈ Q` for every vertex `v_j ∈ P`.
  have hpre : ∀ j : Fin n, ∃ w ∈ ext.polytope, ext.proj *ᵥ w = P.verts j := by
    intro j
    have hmem : P.verts j ∈ (fun w => ext.proj *ᵥ w) '' ext.polytope := by
      rw [Extension.polytope, ext.proj_eq]; exact P.verts_mem j
    exact hmem
  choose wVert hwVertQ hwVertProj using hpre
  have hQne : ∃ w₀ : Fin ext.dim → ℝ,
      (∀ r, ext.C r ⬝ᵥ w₀ = ext.g r) ∧ (∀ l, ext.E l ⬝ᵥ w₀ ≤ ext.f l) :=
    ⟨wVert ⟨0, P.nonempty⟩, hwVertQ ⟨0, P.nonempty⟩⟩
  -- Apply Affine Farkas to each lifted facet inequality `(A_i ∘ π) · w ≤ b_i`.
  have hfarkas : ∀ i : Fin m,
      ∃ (t : Fin k → ℝ) (μ : Fin ext.eqCount → ℝ),
        (∀ l, 0 ≤ t l) ∧
        (∀ c : Fin ext.dim, (ext.projᵀ *ᵥ P.A i) c =
          (∑ l, t l * ext.E l c) + ∑ r, μ r * ext.C r c) ∧
        (∑ l, t l * ext.f l) + (∑ r, μ r * ext.g r) = P.b i := by
    intro i
    have hvalid : ∀ w : Fin ext.dim → ℝ,
        (∀ r, ext.C r ⬝ᵥ w = ext.g r) → (∀ l, ext.E l ⬝ᵥ w ≤ ext.f l) →
        (ext.projᵀ *ᵥ P.A i) ⬝ᵥ w ≤ P.b i := by
      intro w hC hE
      have hx : ext.proj *ᵥ w ∈ P.set := by
        have hmem : ext.proj *ᵥ w ∈ (fun u => ext.proj *ᵥ u) '' ext.polytope := ⟨w, ⟨hC, hE⟩, rfl⟩
        rwa [Extension.polytope, ext.proj_eq] at hmem
      have hdot : (ext.projᵀ *ᵥ P.A i) ⬝ᵥ w = P.A i ⬝ᵥ (ext.proj *ᵥ w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]
      exact P.le_of_mem hx i
    obtain ⟨t, μ, ht0, hlin, hle⟩ :=
      affine_farkas_lemma ext.E ext.f ext.C ext.g (ext.projᵀ *ᵥ P.A i) (P.b i) hQne hvalid
    -- Tightness of `A_i · x ≤ b_i` on some vertex `v_{j_0}` forces equality `t · f + μ · g = b_i`.
    obtain ⟨j₀, hj₀⟩ := P.tight i
    have hge : P.b i ≤ (∑ l, t l * ext.f l) + (∑ r, μ r * ext.g r) := by
      have heval : P.A i ⬝ᵥ P.verts j₀ =
          (∑ l, t l * (ext.E l ⬝ᵥ wVert j₀)) + (∑ r, μ r * (ext.C r ⬝ᵥ wVert j₀)) := by
        rw [← hwVertProj j₀]
        have hdot : P.A i ⬝ᵥ (ext.proj *ᵥ wVert j₀) =
            (ext.projᵀ *ᵥ P.A i) ⬝ᵥ wVert j₀ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hdot]
        simp only [dotProduct]
        calc ∑ c : Fin ext.dim, (ext.projᵀ *ᵥ P.A i) c * wVert j₀ c
            = ∑ c : Fin ext.dim,
                ((∑ l, t l * ext.E l c) + ∑ r, μ r * ext.C r c) * wVert j₀ c :=
              Finset.sum_congr rfl fun c _ => by rw [hlin c]
          _ = (∑ c : Fin ext.dim, (∑ l, t l * ext.E l c) * wVert j₀ c) +
              (∑ c : Fin ext.dim, (∑ r, μ r * ext.C r c) * wVert j₀ c) := by
              simp only [add_mul, Finset.sum_add_distrib]
          _ = (∑ l : Fin k, t l * ∑ c : Fin ext.dim, ext.E l c * wVert j₀ c) +
              (∑ r : Fin ext.eqCount, μ r * ∑ c : Fin ext.dim, ext.C r c * wVert j₀ c) := by
              congr 1
              · simp only [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
              · simp only [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      have hterm1 : (∑ l, t l * (ext.E l ⬝ᵥ wVert j₀)) ≤ ∑ l, t l * ext.f l :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((hwVertQ j₀).2 l) (ht0 l)
      have hterm2 : (∑ r, μ r * (ext.C r ⬝ᵥ wVert j₀)) = ∑ r, μ r * ext.g r :=
        Finset.sum_congr rfl fun r _ => by rw [(hwVertQ j₀).1 r]
      linarith
    exact ⟨t, μ, ht0, hlin, le_antisymm hle hge⟩
  choose T μ hT0 hTlin hTeq using hfarkas
  let U : Matrix (Fin k) (Fin n) ℝ := fun l j => ext.f l - ext.E l ⬝ᵥ wVert j
  refine ⟨⟨T, U, hT0, fun l j => sub_nonneg.mpr ((hwVertQ j).2 l), ?_⟩⟩
  ext i j
  change (∑ l : Fin k, T i l * (ext.f l - ext.E l ⬝ᵥ wVert j)) = P.b i - P.A i ⬝ᵥ P.verts j
  have h1 : (∑ l : Fin k, T i l * (ext.f l - ext.E l ⬝ᵥ wVert j)) =
      (∑ l : Fin k, T i l * ext.f l) - (∑ l : Fin k, T i l * (ext.E l ⬝ᵥ wVert j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  have heval : P.A i ⬝ᵥ P.verts j =
      (∑ l, T i l * (ext.E l ⬝ᵥ wVert j)) + (∑ r, μ i r * ext.g r) := by
    rw [← hwVertProj j]
    have hdot : P.A i ⬝ᵥ (ext.proj *ᵥ wVert j) = (ext.projᵀ *ᵥ P.A i) ⬝ᵥ wVert j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hdot]
    simp only [dotProduct]
    calc ∑ c : Fin ext.dim, (ext.projᵀ *ᵥ P.A i) c * wVert j c
        = ∑ c : Fin ext.dim,
            ((∑ l, T i l * ext.E l c) + ∑ r, μ i r * ext.C r c) * wVert j c :=
          Finset.sum_congr rfl fun c _ => by rw [hTlin i c]
      _ = (∑ c : Fin ext.dim, (∑ l, T i l * ext.E l c) * wVert j c) +
          (∑ c : Fin ext.dim, (∑ r, μ i r * ext.C r c) * wVert j c) := by
          simp only [add_mul, Finset.sum_add_distrib]
      _ = (∑ l : Fin k, T i l * (ext.E l ⬝ᵥ wVert j)) +
          (∑ r : Fin ext.eqCount, μ i r * (ext.C r ⬝ᵥ wVert j)) := by
          congr 1
          · simp only [Finset.sum_mul, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          · simp only [Finset.sum_mul, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = (∑ l : Fin k, T i l * (ext.E l ⬝ᵥ wVert j)) + (∑ r, μ i r * ext.g r) := by
          congr 1
          exact Finset.sum_congr rfl fun r _ => by rw [(hwVertQ j).1 r]
  linarith [hTeq i]

/-- **Theorem 1 (Yannakakis, 1991; FRT12 Theorem 1, `0`-BB & `0`-MT):**
For every polytope `P`, the extension complexity `xc(P)` equals the nonnegative rank
`rank_+(S(P))` of its slack matrix. -/
theorem frt12_thm1_yannakakis {d m p n : ℕ} (P : PolytopeRep d m p n) :
    xc P = nonnegRank (slackMatrix P) (slackMatrix_nonneg P) := by
  apply le_antisymm
  · obtain ⟨F⟩ := nonnegRank_spec (slackMatrix P) (slackMatrix_nonneg P)
    obtain ⟨r', hr', hxc⟩ := hasXcLe_of_nonnegFactorization P F
    exact (xc_le P hxc).trans hr'
  · obtain ⟨ext⟩ := xc_spec P
    exact nonnegRank_le (slackMatrix_nonneg P) (hasNonnegRankLe_of_extension P ext)

/-! ## Section 4: General Conditional-Reflection Nonnegative Factorization Engine -/

/-- Conditional reflection of `x ∈ ℝ^d` into the closed half-space `{z : u · z ≥ 0}` across the
hyperplane `{z : u · z = 0}`. -/
noncomputable def condRefl {d : ℕ} (u x : Fin d → ℝ) : Fin d → ℝ :=
  if 0 ≤ u ⬝ᵥ x then x else x - ((2 * (u ⬝ᵥ x)) / (u ⬝ᵥ u)) • u

/-- Iterated conditional reflection along a list of `q` hyperplane normals `us : Fin q → (Fin d → ℝ)`. -/
noncomputable def foldSeq {d q : ℕ} (us : Fin q → (Fin d → ℝ)) (x : Fin d → ℝ) :
    (t : ℕ) → t ≤ q → (Fin d → ℝ)
  | 0, _ => x
  | t + 1, ht => condRefl (us ⟨t, by omega⟩) (foldSeq us x t (by omega))

/-- `foldSeq` depends only on the step index `t` (independent of the proof `t ≤ q`). -/
theorem foldSeq_congr {d q : ℕ} (us : Fin q → (Fin d → ℝ)) (x : Fin d → ℝ)
    {t₁ t₂ : ℕ} (ht : t₁ = t₂) (h₁ : t₁ ≤ q) (h₂ : t₂ ≤ q) :
    foldSeq us x t₁ h₁ = foldSeq us x t₂ h₂ := by
  subst ht; rfl

/-- Single-step conditional-reflection slack identity (FRT12 Section 3, p. 4):
`(a' · v') - (a · v) = t₀ * u₀ + t₁ * u₁`, where `t₀, t₁, u₀, u₁ ≥ 0` are nonnegative
distance-weighted factors and vanish whenever `a` and `v` lie on the same side of `u · x = 0`. -/
theorem condRefl_dot_sub_eq {d : ℕ} {u : Fin d → ℝ} (hu : 0 < u ⬝ᵥ u) (a v : Fin d → ℝ) :
    let t0 : ℝ := if u ⬝ᵥ a < 0 then 2 * (-(u ⬝ᵥ a)) / (u ⬝ᵥ u) else 0
    let t1 : ℝ := if 0 ≤ u ⬝ᵥ a then 2 * (u ⬝ᵥ a) / (u ⬝ᵥ u) else 0
    let u0 : ℝ := if 0 ≤ u ⬝ᵥ v then u ⬝ᵥ v else 0
    let u1 : ℝ := if u ⬝ᵥ v < 0 then -(u ⬝ᵥ v) else 0
    0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ u0 ∧ 0 ≤ u1 ∧
      condRefl u a ⬝ᵥ condRefl u v - a ⬝ᵥ v = t0 * u0 + t1 * u1 := by
  dsimp only
  have ht0 : 0 ≤ (if u ⬝ᵥ a < 0 then 2 * -(u ⬝ᵥ a) / (u ⬝ᵥ u) else 0) := by
    split_ifs with h
    · exact div_nonneg (by linarith) hu.le
    · exact le_rfl
  have ht1 : 0 ≤ (if 0 ≤ u ⬝ᵥ a then 2 * (u ⬝ᵥ a) / (u ⬝ᵥ u) else 0) := by
    split_ifs with h
    · exact div_nonneg (by linarith) hu.le
    · exact le_rfl
  have hu0 : 0 ≤ (if 0 ≤ u ⬝ᵥ v then u ⬝ᵥ v else 0) := by
    split_ifs with h <;> linarith
  have hu1 : 0 ≤ (if u ⬝ᵥ v < 0 then -(u ⬝ᵥ v) else 0) := by
    split_ifs with h <;> linarith
  refine ⟨ht0, ht1, hu0, hu1, ?_⟩
  have hdot_symm : ∀ x y : Fin d → ℝ, x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm
  by_cases ha : 0 ≤ u ⬝ᵥ a <;> by_cases hv : 0 ≤ u ⬝ᵥ v
  · have hna : ¬ u ⬝ᵥ a < 0 := not_lt.mpr ha
    have hnv : ¬ u ⬝ᵥ v < 0 := not_lt.mpr hv
    simp [condRefl, ha, hv, hna, hnv]
  · have hna : ¬ u ⬝ᵥ a < 0 := not_lt.mpr ha
    have hltv : u ⬝ᵥ v < 0 := not_le.mp hv
    simp only [condRefl, ha, hv, hna, hltv, ↓reduceIte, zero_mul, zero_add]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_symm a u]
    field_simp [hu.ne']
    ring
  · have hlta : u ⬝ᵥ a < 0 := not_le.mp ha
    have hnv : ¬ u ⬝ᵥ v < 0 := not_lt.mpr hv
    simp only [condRefl, ha, hv, hlta, hnv, ↓reduceIte, mul_zero, add_zero]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp [hu.ne']
    ring
  · have hlta : u ⬝ᵥ a < 0 := not_le.mp ha
    have hltv : u ⬝ᵥ v < 0 := not_le.mp hv
    simp only [condRefl, ha, hv, hlta, hltv, ↓reduceIte, mul_zero, zero_mul, add_zero]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hdot_symm a u]
    field_simp [hu.ne']
    ring

/-- Explicit rank-`2q` nonnegative factorization of `S(P)` generated by any `q`-step sequence of
conditional reflections `us` whose terminal folded facets and vertices have zero slack. -/
noncomputable def reflectionNonnegFactorization {d m p n q : ℕ} (P : PolytopeRep d m p n)
    (us : Fin q → (Fin d → ℝ)) (hus : ∀ t : Fin q, 0 < us t ⬝ᵥ us t)
    (hterm : ∀ (i : Fin m) (j : Fin n),
      foldSeq us (P.A i) q le_rfl ⬝ᵥ foldSeq us (P.verts j) q le_rfl = P.b i) :
    NonnegFactorization (slackMatrix P) (2 * q) where
  T i l :=
    let t : Fin q := ⟨l.val / 2, by omega⟩
    let a_t := foldSeq us (P.A i) t.val (le_of_lt t.isLt)
    if l.val % 2 = 0 then
      if us t ⬝ᵥ a_t < 0 then 2 * (-(us t ⬝ᵥ a_t)) / (us t ⬝ᵥ us t) else 0
    else
      if 0 ≤ us t ⬝ᵥ a_t then 2 * (us t ⬝ᵥ a_t) / (us t ⬝ᵥ us t) else 0
  U l j :=
    let t : Fin q := ⟨l.val / 2, by omega⟩
    let v_t := foldSeq us (P.verts j) t.val (le_of_lt t.isLt)
    if l.val % 2 = 0 then
      if 0 ≤ us t ⬝ᵥ v_t then us t ⬝ᵥ v_t else 0
    else
      if us t ⬝ᵥ v_t < 0 then -(us t ⬝ᵥ v_t) else 0
  T_nonneg i l := by
    dsimp only
    let t : Fin q := ⟨l.val / 2, by omega⟩
    have hstep := condRefl_dot_sub_eq (hus t)
      (foldSeq us (P.A i) t.val (le_of_lt t.isLt))
      (foldSeq us (P.verts ⟨0, P.nonempty⟩) t.val (le_of_lt t.isLt))
    by_cases hpar : l.val % 2 = 0
    · simp only [hpar, ↓reduceIte]; exact hstep.1
    · simp only [hpar, ↓reduceIte]; exact hstep.2.1
  U_nonneg l j := by
    dsimp only
    let t : Fin q := ⟨l.val / 2, by omega⟩
    have hstep := condRefl_dot_sub_eq (hus t)
      (foldSeq us (P.verts j) t.val (le_of_lt t.isLt))
      (foldSeq us (P.verts j) t.val (le_of_lt t.isLt))
    by_cases hpar : l.val % 2 = 0
    · simp only [hpar, ↓reduceIte]; exact hstep.2.2.1
    · simp only [hpar, ↓reduceIte]; exact hstep.2.2.2.1
  mul_eq := by
    ext i j
    simp only [slackMatrix]
    -- Group the `2q` terms into `q` pairs `(2t, 2t + 1)`.
    have hpair : ∀ F : Fin (2 * q) → ℝ,
        (∑ l : Fin (2 * q), F l) =
          ∑ t : Fin q, (F ⟨2 * t.val, by omega⟩ + F ⟨2 * t.val + 1, by omega⟩) := by
      intro F
      let e : Fin q × Fin 2 ≃ Fin (2 * q) :=
        { toFun := fun ⟨t, b⟩ => ⟨2 * t.val + b.val, by omega⟩
          invFun := fun l => (⟨l.val / 2, by omega⟩, ⟨l.val % 2, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun ⟨t, b⟩ => by
            ext
            · simp only; omega
            · simp only; omega
          right_inv := fun l => by
            ext; simp only; omega }
      rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Fin.sum_univ_two, e]
    change (∑ l : Fin (2 * q), _) = P.b i - P.A i ⬝ᵥ P.verts j
    rw [hpair]
    have hterm_eq : ∀ t : Fin q,
        (let a_t := foldSeq us (P.A i) t.val (le_of_lt t.isLt)
         let v_t := foldSeq us (P.verts j) t.val (le_of_lt t.isLt)
         (if (2 * t.val) % 2 = 0 then
            if us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val) / 2) (by omega) < 0 then
              2 * -(us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val) / 2) (by omega)) /
                (us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ us ⟨(2 * t.val) / 2, by omega⟩)
            else 0
          else
            if 0 ≤ us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val) / 2) (by omega) then
              2 * (us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val) / 2) (by omega)) /
                (us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ us ⟨(2 * t.val) / 2, by omega⟩)
            else 0) *
         (if (2 * t.val) % 2 = 0 then
            if 0 ≤ us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val) / 2) (by omega) then
              us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val) / 2) (by omega)
            else 0
          else
            if us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val) / 2) (by omega) < 0 then
              -(us ⟨(2 * t.val) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val) / 2) (by omega))
            else 0) +
         (if (2 * t.val + 1) % 2 = 0 then
            if us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val + 1) / 2) (by omega) < 0 then
              2 * -(us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val + 1) / 2) (by omega)) /
                (us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ us ⟨(2 * t.val + 1) / 2, by omega⟩)
            else 0
          else
            if 0 ≤ us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val + 1) / 2) (by omega) then
              2 * (us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.A i) ((2 * t.val + 1) / 2) (by omega)) /
                (us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ us ⟨(2 * t.val + 1) / 2, by omega⟩)
            else 0) *
         (if (2 * t.val + 1) % 2 = 0 then
            if 0 ≤ us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val + 1) / 2) (by omega) then
              us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val + 1) / 2) (by omega)
            else 0
          else
            if us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val + 1) / 2) (by omega) < 0 then
              -(us ⟨(2 * t.val + 1) / 2, by omega⟩ ⬝ᵥ
                foldSeq us (P.verts j) ((2 * t.val + 1) / 2) (by omega))
            else 0)) =
        foldSeq us (P.A i) (t.val + 1) t.isLt ⬝ᵥ foldSeq us (P.verts j) (t.val + 1) t.isLt -
          foldSeq us (P.A i) t.val (le_of_lt t.isLt) ⬝ᵥ
            foldSeq us (P.verts j) t.val (le_of_lt t.isLt) := by
      intro t
      have hdiv0 : (2 * t.val) / 2 = t.val := by omega
      have hdiv1 : (2 * t.val + 1) / 2 = t.val := by omega
      have hmod0 : (2 * t.val) % 2 = 0 := by omega
      have hmod1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
      have hf0 : (⟨(2 * t.val) / 2, by omega⟩ : Fin q) = t := Fin.ext hdiv0
      have hf1 : (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin q) = t := Fin.ext hdiv1
      simp only [hmod0, hmod1, ↓reduceIte, hf0, hf1]
      have hfsA0 : foldSeq us (P.A i) ((2 * t.val) / 2) (by omega) =
          foldSeq us (P.A i) t.val (le_of_lt t.isLt) := foldSeq_congr us (P.A i) hdiv0 _ _
      have hfsV0 : foldSeq us (P.verts j) ((2 * t.val) / 2) (by omega) =
          foldSeq us (P.verts j) t.val (le_of_lt t.isLt) := foldSeq_congr us (P.verts j) hdiv0 _ _
      have hfsA1 : foldSeq us (P.A i) ((2 * t.val + 1) / 2) (by omega) =
          foldSeq us (P.A i) t.val (le_of_lt t.isLt) := foldSeq_congr us (P.A i) hdiv1 _ _
      have hfsV1 : foldSeq us (P.verts j) ((2 * t.val + 1) / 2) (by omega) =
          foldSeq us (P.verts j) t.val (le_of_lt t.isLt) := foldSeq_congr us (P.verts j) hdiv1 _ _
      rw [hfsA0, hfsV0, hfsA1, hfsV1]
      exact (condRefl_dot_sub_eq (hus t)
        (foldSeq us (P.A i) t.val (le_of_lt t.isLt))
        (foldSeq us (P.verts j) t.val (le_of_lt t.isLt))).2.2.2.2.symm
    have hsum_eq :
        (∑ t : Fin q,
          (foldSeq us (P.A i) (t.val + 1) t.isLt ⬝ᵥ foldSeq us (P.verts j) (t.val + 1) t.isLt -
           foldSeq us (P.A i) t.val (le_of_lt t.isLt) ⬝ᵥ
             foldSeq us (P.verts j) t.val (le_of_lt t.isLt))) =
        foldSeq us (P.A i) q le_rfl ⬝ᵥ foldSeq us (P.verts j) q le_rfl -
          P.A i ⬝ᵥ P.verts j := by
      -- Telescope by induction on `k ≤ q`.
      suffices htel : ∀ (k : ℕ) (hk : k ≤ q),
          (∑ t : Fin k,
            (foldSeq us (P.A i) (t.val + 1) (by omega) ⬝ᵥ
                foldSeq us (P.verts j) (t.val + 1) (by omega) -
             foldSeq us (P.A i) t.val (by omega) ⬝ᵥ
                foldSeq us (P.verts j) t.val (by omega))) =
          foldSeq us (P.A i) k hk ⬝ᵥ foldSeq us (P.verts j) k hk -
            P.A i ⬝ᵥ P.verts j by
        exact htel q le_rfl
      intro k
      induction k with
      | zero => intro _; simp [foldSeq]
      | succ k ih =>
          intro hk
          rw [Fin.sum_univ_castSucc]
          have hprev := ih (by omega)
          have hcongr : (∑ t : Fin k,
              (foldSeq us (P.A i) (t.castSucc.val + 1) (by omega) ⬝ᵥ
                  foldSeq us (P.verts j) (t.castSucc.val + 1) (by omega) -
               foldSeq us (P.A i) t.castSucc.val (by omega) ⬝ᵥ
                  foldSeq us (P.verts j) t.castSucc.val (by omega))) =
              foldSeq us (P.A i) k (by omega) ⬝ᵥ foldSeq us (P.verts j) k (by omega) -
                P.A i ⬝ᵥ P.verts j := by
            simpa [Fin.val_castSucc] using hprev
          rw [hcongr]
          simp only [Fin.val_last]
          ring
    calc (∑ t : Fin q, _)
        = ∑ t : Fin q,
            (foldSeq us (P.A i) (t.val + 1) t.isLt ⬝ᵥ foldSeq us (P.verts j) (t.val + 1) t.isLt -
             foldSeq us (P.A i) t.val (le_of_lt t.isLt) ⬝ᵥ
               foldSeq us (P.verts j) t.val (le_of_lt t.isLt)) :=
          Finset.sum_congr rfl fun t _ => hterm_eq t
      _ = foldSeq us (P.A i) q le_rfl ⬝ᵥ foldSeq us (P.verts j) q le_rfl -
            P.A i ⬝ᵥ P.verts j := hsum_eq
      _ = P.b i - P.A i ⬝ᵥ P.verts j := by rw [hterm i j]

/-! ## Section 5: Theorem 2 — Regular `n`-gons (`O(log n)`, `2q - 1` Sharpening, & Zero-Column Repair) -/

/-- Unit-circle point at angle `m * π / n` in `ℝ × ℝ` (`m : ℤ`). -/
noncomputable def unitAnglePair (n : ℕ) (m : ℤ) : ℝ × ℝ :=
  (Real.cos ((m : ℝ) * Real.pi / (n : ℝ)), Real.sin ((m : ℝ) * Real.pi / (n : ℝ)))

/-- Unit-circle point at angle `m * π / n` in `Fin 2 → ℝ`. -/
noncomputable def unitAngleVec (n : ℕ) (m : ℤ) : Fin 2 → ℝ :=
  pairToVec2 (unitAnglePair n m)

/-- Vertex array of the regular `n`-gon (`v_j = (cos(2π j / n), sin(2π j / n))`). -/
noncomputable def regPolyArray (n : ℕ) : Array (ℝ × ℝ) :=
  Array.ofFn fun j : Fin n => unitAnglePair n (2 * (j.val : ℤ))

/-- Size of `regPolyArray n` is `n`. -/
@[simp] theorem regPolyArray_size (n : ℕ) : (regPolyArray n).size = n := by
  simp [regPolyArray]

/-- Entry `j` of `regPolyArray n`. -/
theorem regPolyArray_get (n : ℕ) (j : Fin (regPolyArray n).size) :
    (regPolyArray n)[j] = unitAnglePair n (2 * (j.val : ℤ)) := by
  have hj' : j.val < n := lt_of_lt_of_eq j.isLt (regPolyArray_size n)
  change (Array.ofFn fun k : Fin n => unitAnglePair n (2 * (k.val : ℤ)))[j.val]'(by simpa using hj') = _
  rw [Array.getElem_ofFn]

/-- Dot product of two unit-circle vectors at angles `m₁ π / n` and `m₂ π / n`. -/
theorem unitAngleVec_dot (n : ℕ) (m₁ m₂ : ℤ) :
    unitAngleVec n m₁ ⬝ᵥ unitAngleVec n m₂ =
      Real.cos (((m₁ - m₂ : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
  simp only [unitAngleVec, pairToVec2, unitAnglePair, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub]
  rw [← Real.cos_sub]
  congr 1; ring

/-- Periodicity of `unitAngleVec n m` modulo `2n`. -/
theorem unitAngleVec_add_two_mul {n : ℕ} (hn : 0 < n) (m : ℤ) :
    unitAngleVec n (m + 2 * (n : ℤ)) = unitAngleVec n m := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : (((m + 2 * (n : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) =
      (m : ℝ) * Real.pi / (n : ℝ) + 2 * Real.pi := by
    push_cast; field_simp [hn0]
  ext c
  fin_cases c
  · change Real.cos (((m + 2 * (n : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) =
      Real.cos ((m : ℝ) * Real.pi / (n : ℝ))
    rw [harg, Real.cos_add_two_pi]
  · change Real.sin (((m + 2 * (n : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) =
      Real.sin ((m : ℝ) * Real.pi / (n : ℝ))
    rw [harg, Real.sin_add_two_pi]

/-- Exact orientation formula relating `KS86Chan96.direction` on edge `i` of `regPolyArray n` to
the inward facet normal `unitAngleVec n (2i + 1)` and RHS `cos(π / n)`. -/
theorem regPoly_neg_direction_eq {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (p : ℝ × ℝ) :
    (-1 : ℝ) * direction (unitAnglePair n (2 * (i.val : ℤ)))
        (unitAnglePair n (2 * ((cyclicNext i).val : ℤ))) p =
      (2 * Real.sin (Real.pi / (n : ℝ))) *
        (Real.cos (Real.pi / (n : ℝ)) -
          unitAngleVec n (2 * (i.val : ℤ) + 1) ⬝ᵥ pairToVec2 p) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ψ : ℝ := ((2 * (i.val : ℤ) + 1 : ℤ) : ℝ) * Real.pi / (n : ℝ)
  let δ : ℝ := Real.pi / (n : ℝ)
  have h0 : ((2 * (i.val : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ) = ψ - δ := by
    simp only [ψ, δ, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
    field_simp [hn0]; ring
  have h1_pair : unitAnglePair n (2 * ((cyclicNext i).val : ℤ)) =
      (Real.cos (ψ + δ), Real.sin (ψ + δ)) := by
    have hnext : ∃ q : ℤ, (2 * ((cyclicNext i).val : ℤ)) = (2 * (i.val : ℤ) + 2) - q * (2 * n) := by
      by_cases hi : i.val + 1 < n
      · refine ⟨0, ?_⟩
        have hv : (cyclicNext i).val = i.val + 1 := by simp [cyclicNext, Nat.mod_eq_of_lt hi]
        rw [hv]; omega
      · refine ⟨1, ?_⟩
        have hi_eq : i.val + 1 = n := by omega
        have hv : (cyclicNext i).val = 0 := by simp [cyclicNext, hi_eq]
        rw [hv]; omega
    rcases hnext with ⟨q, hq⟩
    have harg : ((2 * ((cyclicNext i).val : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ) =
        (ψ + δ) + (-q : ℤ) * (2 * Real.pi) := by
      rw [hq]
      simp only [ψ, δ, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_one, Int.cast_neg]
      field_simp [hn0]; ring
    simp only [unitAnglePair, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [h1_pair]
  simp only [unitAngleVec, pairToVec2, unitAnglePair, h0, direction_apply, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (-1 : ℝ) *
      ((p.1 - Real.cos (ψ - δ)) * (Real.sin (ψ + δ) - Real.sin (ψ - δ)) -
       (Real.cos (ψ + δ) - Real.cos (ψ - δ)) * (p.2 - Real.sin (ψ - δ))) =
    (2 * Real.sin δ) * (Real.cos δ - (Real.cos ψ * p.1 + Real.sin ψ * p.2))
  rw [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  have hsc : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  linear_combination (2 * Real.sin δ * Real.cos δ) * hsc

/-- For any odd integer `k` (`k % 2 ≠ 0`) and `n ≥ 3`, `cos(k π / n) ≤ cos(π / n)`. -/
theorem cos_odd_pi_div_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    Real.cos (((2 * (i.val : ℤ) + 1 - 2 * (j.val : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) ≤
      Real.cos (Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let diff : ℤ := 2 * (i.val : ℤ) + 1 - 2 * (j.val : ℤ)
  -- Shift `diff` into `[-n, n]` by adding a multiple of `2n`.
  have hshift : ∃ q : ℤ, -(n : ℤ) ≤ diff + 2 * (n : ℤ) * q ∧ diff + 2 * (n : ℤ) * q ≤ (n : ℤ) ∧
      diff + 2 * (n : ℤ) * q ≠ 0 := by
    by_cases h1 : diff > (n : ℤ)
    · refine ⟨-1, by omega, by omega, by omega⟩
    · by_cases h2 : diff < -(n : ℤ)
      · refine ⟨1, by omega, by omega, by omega⟩
      · refine ⟨0, by omega, by omega, by omega⟩
  rcases hshift with ⟨q, hlo, hhi, hne0⟩
  let r : ℤ := diff + 2 * (n : ℤ) * q
  have hcos_eq : Real.cos ((diff : ℝ) * Real.pi / (n : ℝ)) =
      Real.cos ((r : ℝ) * Real.pi / (n : ℝ)) := by
    have harg : (r : ℝ) * Real.pi / (n : ℝ) =
        (diff : ℝ) * Real.pi / (n : ℝ) + (q : ℤ) * (2 * Real.pi) := by
      simp only [r, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      field_simp [hn_pos.ne']
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  have habs_ge : (1 : ℝ) ≤ |(r : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |r| := Int.one_le_abs hne0
    exact_mod_cast h1
  have habs_le : |(r : ℝ)| ≤ (n : ℝ) := by
    have h2 : |r| ≤ (n : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
    exact_mod_cast h2
  rw [← Real.cos_abs ((r : ℝ) * Real.pi / (n : ℝ))]
  have habs_arg : |(r : ℝ) * Real.pi / (n : ℝ)| = |(r : ℝ)| * Real.pi / (n : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
  rw [habs_arg]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact div_nonneg Real.pi_pos.le hn_pos.le
  · rw [div_le_iff₀ hn_pos]
    calc |(r : ℝ)| * Real.pi ≤ (n : ℝ) * Real.pi :=
          mul_le_mul_of_nonneg_right habs_le Real.pi_pos.le
      _ = Real.pi * (n : ℝ) := mul_comm _ _
  · rw [div_le_div_iff_of_pos_right hn_pos]
    calc Real.pi = 1 * Real.pi := (one_mul _).symm
      _ ≤ |(r : ℝ)| * Real.pi := mul_le_mul_of_nonneg_right habs_ge Real.pi_pos.le

/-- For distinct `i, j : Fin n` (`n ≥ 3`), `cos(2π (i - j) / n) < 1`. -/
private theorem cos_two_pi_sub_lt_one {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    Real.cos (((2 * (i.val : ℤ) - 2 * (j.val : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let diff : ℤ := 2 * (i.val : ℤ) - 2 * (j.val : ℤ)
  have hdiff_ne : diff ≠ 0 := by
    intro h
    have hv : i.val = j.val := by omega
    exact hij (Fin.ext hv)
  have hshift : ∃ q : ℤ, -(n : ℤ) ≤ diff + 2 * (n : ℤ) * q ∧
      diff + 2 * (n : ℤ) * q ≤ (n : ℤ) ∧ diff + 2 * (n : ℤ) * q ≠ 0 := by
    by_cases h1 : diff > (n : ℤ)
    · exact ⟨-1, by omega, by omega, by omega⟩
    · by_cases h2 : diff < -(n : ℤ)
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨0, by omega, by omega, by omega⟩
  rcases hshift with ⟨q, hlo, hhi, hne0⟩
  let r : ℤ := diff + 2 * (n : ℤ) * q
  have hcos_eq : Real.cos ((diff : ℝ) * Real.pi / (n : ℝ)) =
      Real.cos ((r : ℝ) * Real.pi / (n : ℝ)) := by
    have harg : (r : ℝ) * Real.pi / (n : ℝ) =
        (diff : ℝ) * Real.pi / (n : ℝ) + (q : ℤ) * (2 * Real.pi) := by
      simp only [r, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      field_simp [hn_pos.ne']
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq, ← Real.cos_abs ((r : ℝ) * Real.pi / (n : ℝ)), ← Real.cos_zero]
  have habs_pos : (0 : ℝ) < |(r : ℝ)| * Real.pi / (n : ℝ) := by
    have hr_pos : (0 : ℝ) < |(r : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hne0)
    positivity
  have habs_le_pi : |(r : ℝ)| * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have habs_le : |(r : ℝ)| ≤ (n : ℝ) := by
      have : |r| ≤ (n : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
      exact_mod_cast this
    calc |(r : ℝ)| * Real.pi ≤ (n : ℝ) * Real.pi :=
          mul_le_mul_of_nonneg_right habs_le Real.pi_pos.le
      _ = Real.pi * (n : ℝ) := mul_comm _ _
  have habs_arg : |(r : ℝ) * Real.pi / (n : ℝ)| = |(r : ℝ)| * Real.pi / (n : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
  rw [habs_arg]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl habs_le_pi habs_pos

/-- `regPolyArray n` (`n ≥ 3`) is `KS86Chan96.CyclicConvex`. -/
theorem regPolyArray_cyclicConvex {n : ℕ} (hn : 3 ≤ n) :
    CyclicConvex (regPolyArray n) := by
  have hcv : ConvexIndependent ℝ (fun j : Fin (regPolyArray n).size => (regPolyArray n)[j]) := by
    intro s i hi
    by_contra hni
    let vi : ℝ × ℝ := (regPolyArray n)[i]
    let H : Set (ℝ × ℝ) := {p | vi.1 * p.1 + vi.2 * p.2 < 1}
    have hconv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change vi.1 * x.1 + vi.2 * x.2 < 1 at hx
      change vi.1 * y.1 + vi.2 * y.2 < 1 at hy
      change vi.1 * (a * x.1 + b * y.1) + vi.2 * (a * x.2 + b * y.2) < 1
      have h1 : vi.1 * (a * x.1 + b * y.1) + vi.2 * (a * x.2 + b * y.2) =
          a * (vi.1 * x.1 + vi.2 * x.2) + b * (vi.1 * y.1 + vi.2 * y.2) := by ring
      rw [h1]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · nlinarith [hx, hy]
    have hsub : (fun j : Fin (regPolyArray n).size => (regPolyArray n)[j]) '' s ⊆ H := by
      rintro _ ⟨j, hjs, rfl⟩
      have hij : i ≠ j := fun h => hni (h ▸ hjs)
      let i' : Fin n := ⟨i.val, lt_of_lt_of_eq i.isLt (regPolyArray_size n)⟩
      let j' : Fin n := ⟨j.val, lt_of_lt_of_eq j.isLt (regPolyArray_size n)⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      change vi.1 * (regPolyArray n)[j].1 + vi.2 * (regPolyArray n)[j].2 < 1
      have hvi : vi = unitAnglePair n (2 * (i'.val : ℤ)) := regPolyArray_get n i
      have hvj : (regPolyArray n)[j] = unitAnglePair n (2 * (j'.val : ℤ)) := regPolyArray_get n j
      rw [hvi, hvj]
      have hdot := unitAngleVec_dot n (2 * (i'.val : ℤ)) (2 * (j'.val : ℤ))
      simp only [unitAngleVec, pairToVec2, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hdot
      rw [hdot]
      exact cos_two_pi_sub_lt_one hn hij'
    have hmemH : vi ∈ H := convexHull_min hsub hconv hi
    change vi.1 * vi.1 + vi.2 * vi.2 < 1 at hmemH
    have hnorm : vi.1 * vi.1 + vi.2 * vi.2 = 1 := by
      have hvi : vi = unitAnglePair n (2 * (i.val : ℤ)) := regPolyArray_get n i
      rw [hvi]
      simp only [unitAnglePair]
      nlinarith [Real.cos_sq_add_sin_sq (((2 * (i.val : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ))]
    linarith
  refine ⟨hcv, -1, Or.inr rfl, fun i j => ?_⟩
  have hsz : (regPolyArray n).size = n := regPolyArray_size n
  let i' : Fin n := ⟨i.val, lt_of_lt_of_eq i.isLt hsz⟩
  let j' : Fin n := ⟨j.val, lt_of_lt_of_eq j.isLt hsz⟩
  have hnext : (cyclicNext i).val = (cyclicNext i').val := by
    simp [cyclicNext, i', hsz]
  rw [regPolyArray_get, regPolyArray_get, regPolyArray_get, hnext]
  rw [regPoly_neg_direction_eq hn i' (unitAnglePair n (2 * (j'.val : ℤ)))]
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact div_lt_self Real.pi_pos hn1
  have hdot := unitAngleVec_dot n (2 * (i'.val : ℤ) + 1) (2 * (j'.val : ℤ))
  change 0 ≤ 2 * Real.sin (Real.pi / (n : ℝ)) *
    (Real.cos (Real.pi / (n : ℝ)) -
      unitAngleVec n (2 * (i'.val : ℤ) + 1) ⬝ᵥ unitAngleVec n (2 * (j'.val : ℤ)))
  rw [hdot]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (cos_odd_pi_div_le hn i' j'))

/-- Exact `PolytopeRep 2 n 0 n` for the regular `n`-gon (`n ≥ 3`), with unit facet normals
`a_i = (cos((2i + 1)π/n), sin((2i + 1)π/n))` and RHS `β = cos(π/n)`, anchored directly to
`KS86Chan96OutputSensitiveHullCore.mem_carrier_iff_forall_direction_nonneg`. -/
noncomputable def regPolytopeRep (n : ℕ) (hn : 3 ≤ n) : PolytopeRep 2 n 0 n where
  A i := unitAngleVec n (2 * (i.val : ℤ) + 1)
  b _ := Real.cos (Real.pi / (n : ℝ))
  C := Matrix.of fun r _ => Fin.elim0 r
  g := fun r => Fin.elim0 r
  verts j := unitAngleVec n (2 * (j.val : ℤ))
  nonempty := by omega
  hrep_eq_vrep := by
    have hcv := (regPolyArray_cyclicConvex hn).1
    have hdir_neg : ∀ i j : Fin (regPolyArray n).size,
        0 ≤ (-1 : ℝ) * direction (regPolyArray n)[i] (regPolyArray n)[cyclicNext i]
          (regPolyArray n)[j] := by
      intro i j
      have hsz : (regPolyArray n).size = n := regPolyArray_size n
      let i' : Fin n := ⟨i.val, lt_of_lt_of_eq i.isLt hsz⟩
      let j' : Fin n := ⟨j.val, lt_of_lt_of_eq j.isLt hsz⟩
      have hnext : (cyclicNext i).val = (cyclicNext i').val := by simp [cyclicNext, i', hsz]
      rw [regPolyArray_get, regPolyArray_get, regPolyArray_get, hnext,
        regPoly_neg_direction_eq hn i']
      have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
        · exact div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
      change 0 ≤ 2 * Real.sin (Real.pi / (n : ℝ)) *
        (Real.cos (Real.pi / (n : ℝ)) -
          unitAngleVec n (2 * (i'.val : ℤ) + 1) ⬝ᵥ unitAngleVec n (2 * (j'.val : ℤ)))
      rw [unitAngleVec_dot]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (cos_odd_pi_div_le hn i' j'))
    have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      · exact div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
    ext x
    have hmap : Set.range (fun j : Fin n => unitAngleVec n (2 * (j.val : ℤ))) =
        (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ''
          Set.range (fun j : Fin (regPolyArray n).size => (regPolyArray n)[j]) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, pairEquivVec2, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨j, rfl⟩
        let jf : Fin (regPolyArray n).size := ⟨j.val, by simp [j.isLt]⟩
        refine ⟨(regPolyArray n)[jf], ⟨jf, rfl⟩, ?_⟩
        rw [regPolyArray_get]; rfl
      · rintro ⟨p, ⟨j, rfl⟩, rfl⟩
        refine ⟨⟨j.val, lt_of_lt_of_eq j.isLt (regPolyArray_size n)⟩, ?_⟩
        rw [regPolyArray_get]; rfl
    rw [hmap, ← LinearMap.image_convexHull (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))]
    have hmem_iff : x ∈ (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) '' carrier (regPolyArray n) ↔
        vec2ToPair x ∈ carrier (regPolyArray n) := by
      constructor
      · rintro ⟨p, hp, rfl⟩; simpa [pairEquivVec2] using hp
      · intro hx; exact ⟨vec2ToPair x, hx, pairToVec2_vec2ToPair x⟩
    change x ∈ (pairEquivVec2 : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) '' carrier (regPolyArray n) ↔ _
    rw [hmem_iff, mem_carrier_iff_forall_direction_nonneg (by simp [hn]) hcv (Or.inr rfl)
      hdir_neg (vec2ToPair x)]
    simp only [Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and]
    constructor
    · intro h i
      let ifin : Fin (regPolyArray n).size := ⟨i.val, by simp [i.isLt]⟩
      have hi := h ifin
      have hsz : (regPolyArray n).size = n := regPolyArray_size n
      have hnext : (cyclicNext ifin).val = (cyclicNext i).val := by simp [cyclicNext, ifin, hsz]
      rw [regPolyArray_get, regPolyArray_get, hnext, regPoly_neg_direction_eq hn i,
        pairToVec2_vec2ToPair] at hi
      have hnonneg : 0 ≤ Real.cos (Real.pi / (n : ℝ)) -
          unitAngleVec n (2 * (i.val : ℤ) + 1) ⬝ᵥ x :=
        nonneg_of_mul_nonneg_right hi (by positivity)
      linarith
    · intro h i
      have hsz : (regPolyArray n).size = n := regPolyArray_size n
      let i' : Fin n := ⟨i.val, lt_of_lt_of_eq i.isLt hsz⟩
      have hnext : (cyclicNext i).val = (cyclicNext i').val := by simp [cyclicNext, i', hsz]
      rw [regPolyArray_get, regPolyArray_get, hnext, regPoly_neg_direction_eq hn i',
        pairToVec2_vec2ToPair]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (h i'))
  tight i := by
    refine ⟨i, ?_⟩
    rw [unitAngleVec_dot]
    have h1 : ((2 * (i.val : ℤ) + 1 - 2 * (i.val : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ) =
        Real.pi / (n : ℝ) := by
      push_cast; ring
    rw [h1]

/-- Exact floor folding schedule `k ↦ ⌊(k + 1) / 2⌋` from FRT12 Theorem 2 (p. 3). -/
def foldSchedule : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, t + 1 => (foldSchedule n t + 1) / 2

/-- Core exact recurrence for the floor folding schedule: `foldSchedule n t ≤ k ↔ n ≤ 2 ^ t * k`. -/
theorem foldSchedule_le_iff (n t k : ℕ) :
    foldSchedule n t ≤ k ↔ n ≤ 2 ^ t * k := by
  induction t generalizing k with
  | zero => simp [foldSchedule]
  | succ t ih =>
      simp only [foldSchedule]
      have hstep : (foldSchedule n t + 1) / 2 ≤ k ↔ foldSchedule n t ≤ 2 * k := by omega
      rw [hstep, ih (2 * k)]
      have hpow : 2 ^ (t + 1) * k = 2 ^ t * (2 * k) := by ring
      rw [hpow]

/-- `foldSchedule n t ≥ 1` whenever `n ≥ 1`. -/
theorem foldSchedule_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 1 ≤ foldSchedule n t := by
  induction t with
  | zero => simpa [foldSchedule] using hn
  | succ t ih => simp only [foldSchedule]; omega

/-- At `q = Nat.clog 2 n`, the floor folding schedule terminates at `1`. -/
theorem foldSchedule_clog_eq_one {n : ℕ} (hn : 1 ≤ n) :
    foldSchedule n (Nat.clog 2 n) = 1 := by
  apply le_antisymm
  · rw [foldSchedule_le_iff, mul_one]
    exact Nat.le_pow_clog (by omega) n
  · exact foldSchedule_pos hn _

/-- Before termination (`t < Nat.clog 2 n`), `foldSchedule n t ≥ 2`. -/
theorem two_le_foldSchedule_of_lt_clog {n t : ℕ} (ht : t < Nat.clog 2 n) :
    2 ≤ foldSchedule n t := by
  by_contra hlt
  have hle1 : foldSchedule n t ≤ 1 := by omega
  rw [foldSchedule_le_iff, mul_one] at hle1
  have hclog : Nat.clog 2 n ≤ t := (Nat.clog_le_iff_le_pow (by omega)).mpr hle1
  omega

/-- For `n ≥ 3` and `t ≥ 1`, `foldSchedule n t < n`. -/
theorem foldSchedule_lt_of_pos {n t : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t) :
    foldSchedule n t < n := by
  have hanti : ∀ a b, a ≤ b → foldSchedule n b ≤ foldSchedule n a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
        simp only [foldSchedule]
        omega
  have h1 : foldSchedule n 1 < n := by simp [foldSchedule]; omega
  exact lt_of_le_of_lt (hanti 1 t ht) h1

/-- Exact characterization of the zero-column regime: for `n ≥ 3` and `q = Nat.clog 2 n` (`q ≥ 2`),
`foldSchedule n (q - 2) = 3 ↔ n ≤ 3 * 2 ^ (q - 2)`. -/
theorem foldSchedule_pred_pred_eq_three_iff {n : ℕ} (hn : 3 ≤ n) :
    let q := Nat.clog 2 n
    foldSchedule n (q - 2) = 3 ↔ n ≤ 3 * 2 ^ (q - 2) := by
  intro q
  have hq2 : 2 ≤ q := by
    have : 2 < n := by omega
    have h1 : 1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
    omega
  have hgt2 : 2 < foldSchedule n (q - 2) := by
    by_contra hle
    have hle2 : foldSchedule n (q - 2) ≤ 2 := by omega
    rw [foldSchedule_le_iff] at hle2
    have hpow : 2 ^ (q - 2) * 2 = 2 ^ (q - 1) := by
      have : q - 2 + 1 = q - 1 := by omega
      rw [← this, pow_succ]
    rw [hpow] at hle2
    have hclog : q ≤ q - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr hle2
    omega
  constructor
  · intro heq
    have hle : foldSchedule n (q - 2) ≤ 3 := le_of_eq heq
    rw [foldSchedule_le_iff, mul_comm] at hle
    exact hle
  · intro hle
    have hle3 : foldSchedule n (q - 2) ≤ 3 := by
      rw [foldSchedule_le_iff, mul_comm]; exact hle
    omega

/-- Notice why the ceiling update `k ↦ ⌈(k + 1) / 2⌉` would loop forever at `k = 2`, whereas the
floor update `k ↦ ⌊(k + 1) / 2⌋` reaches `1` cleanly. -/
theorem frt12_e4_floor_vs_ceil_control :
    foldSchedule 2 1 = 1 ∧ (2 + 1 + 1) / 2 = 2 := by
  simp [foldSchedule]

/-- Unit normal vector `u_t` to symmetry axis `ℓ_t` at angle `(foldSchedule n t - 1) * π / n`,
oriented so `v_0 = (1, 0)` lies in the closed half-plane `{x : u_t · x ≥ 0}`. -/
noncomputable def regAxisNormal (n : ℕ) (t : ℕ) : Fin 2 → ℝ :=
  let α : ℤ := (foldSchedule n t : ℤ) - 1
  ![Real.sin ((α : ℝ) * Real.pi / (n : ℝ)), -Real.cos ((α : ℝ) * Real.pi / (n : ℝ))]

/-- Every symmetry axis normal has unit squared norm `u_t · u_t = 1`. -/
theorem regAxisNormal_norm_sq (n t : ℕ) :
    regAxisNormal n t ⬝ᵥ regAxisNormal n t = 1 := by
  simp only [regAxisNormal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, neg_mul, neg_neg]
  nlinarith [Real.sin_sq_add_cos_sq (((foldSchedule n t : ℤ) - 1 : ℤ) * Real.pi / (n : ℝ))]

/-- Signed distance identity `regAxisNormal n t · unitAngleVec n m = sin((α_t - m) π / n)`. -/
theorem regAxisNormal_dot_unitAngleVec (n t : ℕ) (m : ℤ) :
    regAxisNormal n t ⬝ᵥ unitAngleVec n m =
      Real.sin (((((foldSchedule n t : ℤ) - 1) - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
  simp only [regAxisNormal, unitAngleVec, pairToVec2, unitAnglePair, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [show (((foldSchedule n t : ℝ) - 1 - (m : ℝ)) * Real.pi / (n : ℝ)) =
      (((foldSchedule n t : ℝ) - 1) * Real.pi / (n : ℝ)) - ((m : ℝ) * Real.pi / (n : ℝ)) by ring]
  rw [Real.sin_sub]
  ring

/-- Exact trigonometric reflection identity: reflecting `unitAngleVec n m` across axis `α π / n`
yields `unitAngleVec n (2 α - m)`. -/
theorem regAxisNormal_refl_unitAngleVec (n t : ℕ) (m : ℤ) :
    let u := regAxisNormal n t
    let α : ℤ := (foldSchedule n t : ℤ) - 1
    unitAngleVec n m - ((2 * (u ⬝ᵥ unitAngleVec n m)) / (u ⬝ᵥ u)) • u =
      unitAngleVec n (2 * α - m) := by
  intro u α
  rw [regAxisNormal_norm_sq, div_one, regAxisNormal_dot_unitAngleVec]
  let θ : ℝ := (α : ℝ) * Real.pi / (n : ℝ)
  let φ : ℝ := (m : ℝ) * Real.pi / (n : ℝ)
  have hsub : (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) = θ - φ := by
    simp only [θ, φ, Int.cast_sub]; ring
  have h2sub : (((2 * α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) = 2 * θ - φ := by
    simp only [θ, φ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; ring
  have hθ : (((foldSchedule n t : ℤ) - 1 : ℤ) : ℝ) * Real.pi / (n : ℝ) = θ := rfl
  ext c
  fin_cases c
  · change Real.cos φ - 2 * Real.sin ((((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ))) * Real.sin θ =
        Real.cos (((2 * α - m : ℤ) : ℝ) * Real.pi / (n : ℝ))
    rw [hsub, h2sub, show 2 * θ - φ = θ + (θ - φ) by ring, Real.cos_add,
      show φ = θ - (θ - φ) by ring, Real.cos_sub]
    ring
  · change Real.sin φ - 2 * Real.sin ((((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ))) * (-Real.cos θ) =
        Real.sin (((2 * α - m : ℤ) : ℝ) * Real.pi / (n : ℝ))
    rw [hsub, h2sub, show 2 * θ - φ = θ + (θ - φ) by ring, Real.sin_add,
      show φ = θ - (θ - φ) by ring, Real.sin_sub]
    ring

/-- Integer doubled-angle trajectory of a vertex or facet under conditional reflections along
`regAxisNormal n`. -/
def foldAngleStep (n t : ℕ) (m : ℤ) : ℤ :=
  let α : ℤ := (foldSchedule n t : ℤ) - 1
  if m ≤ α then m else 2 * α - m

/-- Iterated integer doubled-angle folding trajectory. -/
def foldAngleSeq (n : ℕ) (m : ℤ) : ℕ → ℤ
  | 0 => m
  | t + 1 => foldAngleStep n t (foldAngleSeq n m t)

/-- Vertex invariant: after `t ≤ Nat.clog 2 n` steps, every vertex `v_j` has folded to
`unitAngleVec n m` with `m` even and `0 ≤ m ≤ 2 * (foldSchedule n t - 1)`. -/
theorem regPoly_vert_fold_invariant {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (t : ℕ)
    (ht : t ≤ Nat.clog 2 n) :
    let us : Fin (Nat.clog 2 n) → (Fin 2 → ℝ) := fun s => regAxisNormal n s.val
    let m := foldAngleSeq n (2 * (j.val : ℤ)) t
    foldSeq us (unitAngleVec n (2 * (j.val : ℤ))) t ht = unitAngleVec n m ∧
    m % 2 = 0 ∧ 0 ≤ m ∧ m ≤ 2 * ((foldSchedule n t : ℤ) - 1) := by
  intro us
  induction t with
  | zero =>
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [foldAngleSeq, foldSchedule] <;> omega
  | succ t ih =>
      obtain ⟨hvec, heven, hlo, hhi⟩ := ih (by omega)
      let m := foldAngleSeq n (2 * (j.val : ℤ)) t
      let k := foldSchedule n t
      let α : ℤ := (k : ℤ) - 1
      have hk2 : 2 ≤ k := two_le_foldSchedule_of_lt_clog (by omega)
      have hkn : k ≤ n := by
        have hle : foldSchedule n t ≤ n := by
          rw [foldSchedule_le_iff]
          exact Nat.le_mul_of_pos_left n (Nat.pow_pos (by omega))
        exact hle
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep_vec : condRefl (regAxisNormal n t) (unitAngleVec n m) =
          unitAngleVec n (foldAngleStep n t m) := by
        simp only [condRefl, regAxisNormal_dot_unitAngleVec, foldAngleStep]
        change (if 0 ≤ Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) then unitAngleVec n m
          else _) = unitAngleVec n (if m ≤ α then m else 2 * α - m)
        by_cases hle : m ≤ α
        · have hsin_nn : 0 ≤ Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
            apply Real.sin_nonneg_of_nonneg_of_le_pi
            · have : (0 : ℝ) ≤ ((α - m : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ α - m)
              positivity
            · rw [div_le_iff₀ hn_pos]
              have : ((α - m : ℤ) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (by omega : α - m ≤ (n : ℤ))
              calc ((α - m : ℤ) : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi :=
                    mul_le_mul_of_nonneg_right this Real.pi_pos.le
                _ = Real.pi * (n : ℝ) := mul_comm _ _
          simp only [hsin_nn, ↓reduceIte, hle]
        · have hsin_neg : Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) < 0 := by
            have hpos_arg : 0 < ((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ) := by
              have : (0 : ℝ) < ((m - α : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m - α)
              positivity
            have hlt_pi : ((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
              rw [div_lt_iff₀ hn_pos]
              have : ((m - α : ℤ) : ℝ) < (n : ℝ) := by
                exact_mod_cast (by omega : m - α < (n : ℤ))
              calc ((m - α : ℤ) : ℝ) * Real.pi < (n : ℝ) * Real.pi :=
                    mul_lt_mul_of_pos_right this Real.pi_pos
                _ = Real.pi * (n : ℝ) := mul_comm _ _
            have hsin_pos : 0 < Real.sin (((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ)) :=
              Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi
            have hneg_eq : ((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ) =
                -(((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
              push_cast; ring
            rw [hneg_eq, Real.sin_neg]
            linarith
          have hnot_nn : ¬ 0 ≤ Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) := not_le.mpr hsin_neg
          simp only [hnot_nn, ↓reduceIte, hle]
          have href := regAxisNormal_refl_unitAngleVec n t m
          dsimp only at href
          rw [regAxisNormal_dot_unitAngleVec] at href
          exact href
      refine ⟨?_, ?_, ?_, ?_⟩
      · change condRefl (regAxisNormal n t) (foldSeq us (unitAngleVec n (2 * (j.val : ℤ))) t _) = _
        rw [hvec, hstep_vec]
        rfl
      · simp only [foldAngleSeq, foldAngleStep]; split_ifs <;> omega
      · simp only [foldAngleSeq, foldAngleStep]; split_ifs <;> omega
      · simp only [foldAngleSeq, foldAngleStep, foldSchedule]; split_ifs <;> omega

/-- Facet invariant: after `t ≤ Nat.clog 2 n` steps, every facet normal `a_i` has folded to
`unitAngleVec n m` with `m` odd, `-1 ≤ m ≤ 2 * foldSchedule n t - 1` (and `m ≤ 2 * n - 3` at `t = 0`,
and `m ∈ {-1, 1}` whenever `foldSchedule n (t - 1) = 3`). -/
theorem regPoly_facet_fold_invariant {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (t : ℕ)
    (ht : t ≤ Nat.clog 2 n) :
    let us : Fin (Nat.clog 2 n) → (Fin 2 → ℝ) := fun s => regAxisNormal n s.val
    let m0 : ℤ := if i.val = n - 1 then -1 else 2 * (i.val : ℤ) + 1
    let m := foldAngleSeq n m0 t
    foldSeq us (unitAngleVec n (2 * (i.val : ℤ) + 1)) t ht = unitAngleVec n m ∧
    m % 2 = 1 ∧ -1 ≤ m ∧
    (if t = 0 then m ≤ 2 * (n : ℤ) - 3 else m ≤ 2 * (foldSchedule n t : ℤ) - 1) := by
  intro us m0
  have hm0_vec : unitAngleVec n (2 * (i.val : ℤ) + 1) = unitAngleVec n m0 := by
    simp only [m0]
    split_ifs with hi
    · have heq : 2 * (i.val : ℤ) + 1 = (-1 : ℤ) + 2 * (n : ℤ) := by omega
      rw [heq, unitAngleVec_add_two_mul (by omega)]
    · rfl
  induction t with
  | zero =>
      refine ⟨hm0_vec, ?_, ?_, ?_⟩
      · simp only [foldAngleSeq, m0]; split_ifs <;> omega
      · simp only [foldAngleSeq, m0]; split_ifs <;> omega
      · simp only [↓reduceIte, foldAngleSeq, m0]; split_ifs <;> omega
  | succ t ih =>
      obtain ⟨hvec, hodd, hlo, hhi⟩ := ih (by omega)
      let m := foldAngleSeq n m0 t
      let k := foldSchedule n t
      let α : ℤ := (k : ℤ) - 1
      have hk2 : 2 ≤ k := two_le_foldSchedule_of_lt_clog (by omega)
      have hkn : k ≤ n := by
        rw [foldSchedule_le_iff]
        exact Nat.le_mul_of_pos_left n (Nat.pow_pos (by omega))
      have hdiff_lt_n : m - α < (n : ℤ) := by
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte] at hhi
          change m ≤ 2 * (n : ℤ) - 3 at hhi
          have hk_eq : k = n := rfl
          omega
        · simp only [ht0, ↓reduceIte] at hhi
          have hk_lt : k < n := foldSchedule_lt_of_pos hn (by omega)
          omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep_vec : condRefl (regAxisNormal n t) (unitAngleVec n m) =
          unitAngleVec n (foldAngleStep n t m) := by
        simp only [condRefl, regAxisNormal_dot_unitAngleVec, foldAngleStep]
        change (if 0 ≤ Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) then unitAngleVec n m
          else _) = unitAngleVec n (if m ≤ α then m else 2 * α - m)
        by_cases hle : m ≤ α
        · have hsin_nn : 0 ≤ Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
            apply Real.sin_nonneg_of_nonneg_of_le_pi
            · have : (0 : ℝ) ≤ ((α - m : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ α - m)
              positivity
            · rw [div_le_iff₀ hn_pos]
              have : ((α - m : ℤ) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (by omega : α - m ≤ (n : ℤ))
              calc ((α - m : ℤ) : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi :=
                    mul_le_mul_of_nonneg_right this Real.pi_pos.le
                _ = Real.pi * (n : ℝ) := mul_comm _ _
          simp only [hsin_nn, ↓reduceIte, hle]
        · have hsin_neg : Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) < 0 := by
            have hpos_arg : 0 < ((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ) := by
              have : (0 : ℝ) < ((m - α : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m - α)
              positivity
            have hlt_pi : ((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
              rw [div_lt_iff₀ hn_pos]
              have : ((m - α : ℤ) : ℝ) < (n : ℝ) := by exact_mod_cast hdiff_lt_n
              calc ((m - α : ℤ) : ℝ) * Real.pi < (n : ℝ) * Real.pi :=
                    mul_lt_mul_of_pos_right this Real.pi_pos
                _ = Real.pi * (n : ℝ) := mul_comm _ _
            have hsin_pos : 0 < Real.sin (((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ)) :=
              Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi
            have hneg_eq : ((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ) =
                -(((m - α : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
              push_cast; ring
            rw [hneg_eq, Real.sin_neg]
            linarith
          have hnot_nn : ¬ 0 ≤ Real.sin (((α - m : ℤ) : ℝ) * Real.pi / (n : ℝ)) := not_le.mpr hsin_neg
          simp only [hnot_nn, ↓reduceIte, hle]
          have href := regAxisNormal_refl_unitAngleVec n t m
          dsimp only at href
          rw [regAxisNormal_dot_unitAngleVec] at href
          exact href
      have hhi_all : m ≤ 2 * (k : ℤ) - 1 := by
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte] at hhi
          have hk_eq : k = n := rfl
          omega
        · simp only [ht0, ↓reduceIte] at hhi
          exact hhi
      refine ⟨?_, ?_, ?_, ?_⟩
      · change condRefl (regAxisNormal n t) (foldSeq us (unitAngleVec n (2 * (i.val : ℤ) + 1)) t _) = _
        rw [hvec, hstep_vec]
        rfl
      · simp only [foldAngleSeq, foldAngleStep]; split_ifs <;> omega
      · simp only [foldAngleSeq, foldAngleStep]; split_ifs <;> omega
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, foldAngleSeq,
          foldAngleStep, foldSchedule]
        split_ifs <;> omega

/-- Explicit rank-`2 * Nat.clog 2 n` reflection nonnegative factorization of the regular `n`-gon
slack matrix (`n ≥ 3`). -/
noncomputable def regPolyNonnegFactorization (n : ℕ) (hn : 3 ≤ n) :
    NonnegFactorization (slackMatrix (regPolytopeRep n hn)) (2 * Nat.clog 2 n) :=
  reflectionNonnegFactorization (regPolytopeRep n hn)
    (fun s : Fin (Nat.clog 2 n) => regAxisNormal n s.val)
    (fun s => by rw [regAxisNormal_norm_sq]; exact zero_lt_one)
    (fun i j => by
      have hv := regPoly_vert_fold_invariant hn j (Nat.clog 2 n) le_rfl
      have hf := regPoly_facet_fold_invariant hn i (Nat.clog 2 n) le_rfl
      have hq_pos : 1 ≤ Nat.clog 2 n := by
        have h0 : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
        omega
      have hk1 : foldSchedule n (Nat.clog 2 n) = 1 := foldSchedule_clog_eq_one (by omega)
      have hm_v : foldAngleSeq n (2 * (j.val : ℤ)) (Nat.clog 2 n) = 0 := by
        have h1 := hv.2.2.1; have h2 := hv.2.2.2; rw [hk1] at h2; omega
      have hm_f : foldAngleSeq n (if i.val = n - 1 then -1 else 2 * (i.val : ℤ) + 1)
          (Nat.clog 2 n) = -1 ∨
          foldAngleSeq n (if i.val = n - 1 then -1 else 2 * (i.val : ℤ) + 1)
          (Nat.clog 2 n) = 1 := by
        have hodd := hf.2.1; have hlo := hf.2.2.1; have hhi := hf.2.2.2
        have hne0 : Nat.clog 2 n ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, hk1] at hhi
        omega
      change foldSeq _ (unitAngleVec n (2 * (i.val : ℤ) + 1)) _ _ ⬝ᵥ
          foldSeq _ (unitAngleVec n (2 * (j.val : ℤ))) _ _ = Real.cos (Real.pi / (n : ℝ))
      rw [hf.1, hv.1, hm_v, unitAngleVec_dot]
      rcases hm_f with hm | hm <;> rw [hm]
      · simp [sub_zero, neg_div, Real.cos_neg]
      · simp [sub_zero])

/-- Dropping any identically zero column `col0` of `T` reduces the rank of a nonnegative
factorization from `r` to `r - 1`. -/
theorem hasNonnegRankLe_drop_zero_col {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (F : NonnegFactorization S r) (col0 : Fin r) (hzero : ∀ i : Fin m, F.T i col0 = 0) :
    HasNonnegRankLe S (r - 1) := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 col0)
  let e : Fin (r - 1) → Fin r := fun l =>
    if h : l.val < col0.val then ⟨l.val, by omega⟩ else ⟨l.val + 1, by omega⟩
  have he_inj : Function.Injective e := by
    intro l₁ l₂ h
    have hv := congrArg Fin.val h
    by_cases h1 : l₁.val < col0.val <;> by_cases h2 : l₂.val < col0.val
    · simp only [e, h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [e, h1, h2, ↓reduceDIte] at hv; omega
    · simp only [e, h1, h2, ↓reduceDIte] at hv; omega
    · simp only [e, h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
  refine ⟨⟨fun i l => F.T i (e l), fun l j => F.U (e l) j,
    fun i l => F.T_nonneg i (e l), fun l j => F.U_nonneg (e l) j, ?_⟩⟩
  ext i j
  rw [← congrFun (congrFun F.mul_eq i) j]
  change (∑ a : Fin (r - 1), F.T i (e a) * F.U (e a) j) = ∑ l : Fin r, F.T i l * F.U l j
  have himg : Finset.univ.image e = Finset.univ.erase col0 := by
    ext l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨a, rfl⟩ heq
      have hv := congrArg Fin.val heq
      by_cases ha : a.val < col0.val
      · simp only [e, ha, ↓reduceDIte] at hv; omega
      · simp only [e, ha, ↓reduceDIte] at hv; omega
    · intro hne
      have hnv : l.val ≠ col0.val := fun h => hne (Fin.ext h)
      by_cases hlt : l.val < col0.val
      · refine ⟨⟨l.val, by omega⟩, Fin.ext ?_⟩
        simp only [e, hlt, ↓reduceDIte]
      · refine ⟨⟨l.val - 1, by omega⟩, Fin.ext ?_⟩
        have hnot : ¬ (l.val - 1 < col0.val) := by omega
        simp only [e, hnot, ↓reduceDIte]
        omega
  calc ∑ a : Fin (r - 1), F.T i (e a) * F.U (e a) j
      = ∑ l ∈ Finset.univ.image e, F.T i l * F.U l j :=
        (Finset.sum_image (f := fun l => F.T i l * F.U l j) fun a _ b _ h => he_inj h).symm
    _ = ∑ l ∈ Finset.univ.erase col0, F.T i l * F.U l j := by rw [himg]
    _ = ∑ l : Fin r, F.T i l * F.U l j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ col0), hzero i, zero_mul,
          zero_add]

/-- **Theorem 2 (Regular `n`-gon Upper Bound & `2q - 1` Zero-Column Sharpening):**
For every `n ≥ 3`:
1. `xc(P_n) ≤ 2 * Nat.clog 2 n` (matching FRT12 Theorem 2, `O(log n)`).
2. Whenever `n ≤ 3 * 2 ^ (Nat.clog 2 n - 2)`, column `2 * (Nat.clog 2 n - 1)` of the reflection
   factor `T` is identically zero, sharpening the bound to `xc(P_n) ≤ 2 * Nat.clog 2 n - 1`. -/
theorem frt12_thm2_regular_polygon_xc (n : ℕ) (hn : 3 ≤ n) :
    xc (regPolytopeRep n hn) ≤ 2 * Nat.clog 2 n ∧
    (n ≤ 3 * 2 ^ (Nat.clog 2 n - 2) → xc (regPolytopeRep n hn) ≤ 2 * Nat.clog 2 n - 1) := by
  have hub : xc (regPolytopeRep n hn) ≤ 2 * Nat.clog 2 n := by
    rw [frt12_thm1_yannakakis]
    exact nonnegRank_le (slackMatrix_nonneg _) ⟨regPolyNonnegFactorization n hn⟩
  refine ⟨hub, fun hregime => ?_⟩
  let q := Nat.clog 2 n
  have hq2 : 2 ≤ q := by
    have : 1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
    omega
  have hk_q2 : foldSchedule n (q - 2) = 3 :=
    (foldSchedule_pred_pred_eq_three_iff hn).mpr hregime
  have hk_q1 : foldSchedule n (q - 1) = 2 := by
    have heq : q - 1 = (q - 2) + 1 := by omega
    rw [heq, foldSchedule, hk_q2]
  -- After step `q - 2` (since `foldSchedule n (q - 2) = 3`), every facet angle is in `{-1, 1}`.
  have hcol_zero : ∀ i : Fin n,
      (regPolyNonnegFactorization n hn).T i ⟨2 * (q - 1), by omega⟩ = 0 := by
    intro i
    let m0 : ℤ := if i.val = n - 1 then -1 else 2 * (i.val : ℤ) + 1
    have hf_q2 := regPoly_facet_fold_invariant hn i (q - 2) (by omega)
    have hf_q1 := regPoly_facet_fold_invariant hn i (q - 1) (by omega)
    have hhi_q2 : foldAngleSeq n m0 (q - 2) ≤ 5 := by
      have hhi := hf_q2.2.2.2
      by_cases h0 : q - 2 = 0
      · simp only [h0, ↓reduceIte] at hhi
        have hn3 : n = 3 := by
          have : foldSchedule n 0 = 3 := h0 ▸ hk_q2
          simpa [foldSchedule] using this
        rw [h0]
        change foldAngleSeq n m0 0 ≤ 2 * (n : ℤ) - 3 at hhi
        omega
      · simp only [h0, ↓reduceIte, hk_q2] at hhi
        exact le_trans hhi (by norm_num)
    have hm_q1 : foldAngleSeq n m0 (q - 1) = -1 ∨ foldAngleSeq n m0 (q - 1) = 1 := by
      have heq : q - 1 = (q - 2) + 1 := by omega
      have hodd_q2 : foldAngleSeq n m0 (q - 2) % 2 = 1 := hf_q2.2.1
      have hlo_q2 : -1 ≤ foldAngleSeq n m0 (q - 2) := hf_q2.2.2.1
      rw [heq, foldAngleSeq, foldAngleStep, hk_q2]
      split_ifs <;> omega
    have hdot_nn : 0 ≤ regAxisNormal n (q - 1) ⬝ᵥ
        foldSeq (fun s : Fin q => regAxisNormal n s.val)
          ((regPolytopeRep n hn).A i) (q - 1) (by omega) := by
      change 0 ≤ regAxisNormal n (q - 1) ⬝ᵥ
        foldSeq (fun s : Fin q => regAxisNormal n s.val)
          (unitAngleVec n (2 * (i.val : ℤ) + 1)) (q - 1) (by omega)
      rw [hf_q1.1, regAxisNormal_dot_unitAngleVec, hk_q1]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rcases hm_q1 with hm | hm <;> rw [hm]
      · have harg : (((((2 : ℕ) : ℤ) - 1 - (-1 : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) =
            2 * Real.pi / (n : ℝ) := by push_cast; ring
        rw [harg]
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · positivity
        · rw [div_le_iff₀ hn_pos]
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          calc 2 * Real.pi ≤ (n : ℝ) * Real.pi := mul_le_mul_of_nonneg_right this Real.pi_pos.le
            _ = Real.pi * (n : ℝ) := mul_comm _ _
      · have h0 : (((((2 : ℕ) : ℤ) - 1 - 1 : ℤ) : ℝ) * Real.pi / (n : ℝ)) = 0 := by
          push_cast; ring
        rw [h0, Real.sin_zero]
    -- Evaluate `T i ⟨2 * (q - 1), _⟩` and observe the negative branch is unreachable.
    simp only [regPolyNonnegFactorization, reflectionNonnegFactorization]
    have hmod : (2 * (q - 1)) % 2 = 0 := by omega
    have hdiv : (2 * (q - 1)) / 2 = q - 1 := by omega
    simp only [hmod, ↓reduceIte]
    have hnot_lt : ¬ (regAxisNormal n ((2 * (q - 1)) / 2) ⬝ᵥ
        foldSeq (fun s : Fin q => regAxisNormal n s.val)
          ((regPolytopeRep n hn).A i) ((2 * (q - 1)) / 2) (by omega) < 0) := by
      apply not_lt.mpr
      have hu : regAxisNormal n ((2 * (q - 1)) / 2) = regAxisNormal n (q - 1) :=
        congrArg (regAxisNormal n) hdiv
      have hf_eq := foldSeq_congr (fun s : Fin q => regAxisNormal n s.val)
        ((regPolytopeRep n hn).A i) hdiv (by omega) (by omega)
      rw [hu, hf_eq]
      exact hdot_nn
    exact ite_eq_right_iff.mpr fun h => (hnot_lt h).elim
  rw [frt12_thm1_yannakakis]
  exact nonnegRank_le (slackMatrix_nonneg _)
    (hasNonnegRankLe_drop_zero_col (regPolyNonnegFactorization n hn) ⟨2 * (q - 1), by omega⟩ hcol_zero)

/-- **Figure 1 Witness (`n = 8`):** A regular octagon has extension complexity at most `6`. -/
theorem frt12_fig1_octagon_xc_le_6 : xc (regPolytopeRep 8 (by omega)) ≤ 6 := by
  have h := (frt12_thm2_regular_polygon_xc 8 (by omega)).1
  have hclog : Nat.clog 2 8 = 3 := by decide
  omega

/-- **Zero-Column Unboundedness Counterexample (`n = 3`):**
For the regular triangle `P_3` (`q = 2`), column `2` of the unpruned Theorem 2 factor `T` is
identically zero, so the unpruned Yannakakis polyhedron `{(x, y) : A x + T y = b, y ≥ 0}` contains
an unbounded ray `(v_0, y_0 + t • e_2)` for all `t ≥ 0`, while pruning yields `xc(P_3) ≤ 3`. -/
theorem frt12_e1_triangle_unpruned_unbounded_and_sharp :
    let P := regPolytopeRep 3 (by omega)
    let F := regPolyNonnegFactorization 3 (by omega)
    let col2 : Fin (2 * Nat.clog 2 3) := ⟨2, by decide⟩
    (∀ i : Fin 3, F.T i col2 = 0) ∧
    (∃ y₀ : Fin (2 * Nat.clog 2 3) → ℝ, ∀ t : ℝ, 0 ≤ t →
      let y := fun l => y₀ l + if l = col2 then t else 0
      (∀ l, 0 ≤ y l) ∧ (∀ i : Fin 3, P.A i ⬝ᵥ P.verts 0 + F.T i ⬝ᵥ y = P.b i)) ∧
    xc P ≤ 3 := by
  intro P F col2
  have hclog3 : Nat.clog 2 3 = 2 := by decide
  have hcol2_zero : ∀ i : Fin 3, F.T i col2 = 0 := by
    intro i
    have hdot_nn : 0 ≤ regAxisNormal 3 1 ⬝ᵥ
        foldSeq (fun s : Fin (Nat.clog 2 3) => regAxisNormal 3 s.val)
          (P.A i) 1 (by omega) := by
      have hf := regPoly_facet_fold_invariant (n := 3) (by omega) i 1 (by omega)
      change 0 ≤ regAxisNormal 3 1 ⬝ᵥ
        foldSeq (fun s : Fin (Nat.clog 2 3) => regAxisNormal 3 s.val)
          (unitAngleVec 3 (2 * (i.val : ℤ) + 1)) 1 (by omega)
      rw [hf.1, regAxisNormal_dot_unitAngleVec]
      have hk1 : foldSchedule 3 1 = 2 := by decide
      rw [hk1]
      have hm_cases : foldAngleSeq 3 (if i.val = 3 - 1 then -1 else 2 * (i.val : ℤ) + 1) 1 = -1 ∨
          foldAngleSeq 3 (if i.val = 3 - 1 then -1 else 2 * (i.val : ℤ) + 1) 1 = 1 := by
        fin_cases i <;> decide
      rcases hm_cases with hm | hm <;> rw [hm]
      · have harg : (((((2 : ℕ) : ℤ) - 1 - (-1 : ℤ) : ℤ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ)) =
            (2 / 3 : ℝ) * Real.pi := by push_cast; ring
        rw [harg]
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · positivity
        · linarith [Real.pi_pos]
      · have h0 : (((((2 : ℕ) : ℤ) - 1 - 1 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ)) = 0 := by
          push_cast; ring
        rw [h0, Real.sin_zero]
    simp only [F, regPolyNonnegFactorization, reflectionNonnegFactorization, col2, ↓reduceIte]
    have hnot : ¬ (regAxisNormal 3 ((2 : ℕ) / 2) ⬝ᵥ
        foldSeq (fun s : Fin (Nat.clog 2 3) => regAxisNormal 3 s.val)
          (P.A i) ((2 : ℕ) / 2) (by omega) < 0) :=
      not_lt.mpr hdot_nn
    exact ite_eq_right_iff.mpr fun h => (hnot h).elim
  refine ⟨hcol2_zero, ⟨fun l => F.U l 0, fun t ht => ?_⟩, ?_⟩
  · refine ⟨fun l => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs
      · exact add_nonneg (F.U_nonneg l 0) ht
      · exact add_nonneg (F.U_nonneg l 0) le_rfl
    · have hTy : F.T i ⬝ᵥ (fun l => F.U l 0 + if l = col2 then t else 0) =
          F.T i ⬝ᵥ (fun l => F.U l 0) := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs with hl
        · subst hl; rw [hcol2_zero i]; ring
        · ring
      rw [hTy]
      have hprod := congrFun (congrFun F.mul_eq i) 0
      simp only [Matrix.mul_apply, slackMatrix] at hprod
      change P.A i ⬝ᵥ P.verts 0 + (∑ l, F.T i l * F.U l 0) = P.b i
      linarith
  · have h := (frt12_thm2_regular_polygon_xc 3 (by omega)).2 (by rw [hclog3]; norm_num)
    rw [hclog3] at h
    exact h

/-! ## Section 6: Permutahedron `Π_n` (`O(n log n)` via Clean `AKS83LogDepthSortingTheorem`) -/

/-- The `n`-permutahedron vertex corresponding to a permutation `σ : Equiv.Perm (Fin n)`:
`(σ(0) + 1, ..., σ(n - 1) + 1) ∈ ℝ^n`. -/
def permVert (n : ℕ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  fun j => ((σ j).val : ℝ) + 1

/-- Indicator vector `a_S ∈ {0, 1}^n` of a subset `S ⊆ Fin n`. -/
def subsetIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun j => if j ∈ S then 1 else 0

/-- Facet right-hand side `g(k) = ∑_{t = n - k}^{n - 1} (t + 1)` for subsets of cardinality `k`. -/
def permFacetRHS (n k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico (n - k) n, ((t : ℝ) + 1)

/-- Total coordinate sum `∑_{t = 0}^{n - 1} (t + 1) = n(n + 1)/2`. -/
def permTotalSum (n : ℕ) : ℝ :=
  ∑ t : Fin n, ((t.val : ℝ) + 1)

/-- Every `k`-element subset of `Fin n` has sum at most `permFacetRHS n k`. -/
theorem sum_fin_le_permFacetRHS {n : ℕ} (T : Finset (Fin n)) :
    (∑ t ∈ T, ((t.val : ℝ) + 1)) ≤ permFacetRHS n T.card := by
  classical
  let top : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => n - T.card ≤ t.val)
  have htop_sum : (∑ t ∈ top, ((t.val : ℝ) + 1)) = permFacetRHS n T.card := by
    simp only [permFacetRHS, top]
    refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
    · intro t ht
      have h := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ico.mpr ⟨h, t.isLt⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      exact ⟨⟨b, hb'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
    · intro _ _; rfl
  have htop_card : top.card = T.card := by
    have hbij : top.card = (Finset.Ico (n - T.card) n).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro b hb
        have hb' := Finset.mem_Ico.mp hb
        exact ⟨⟨b, hb'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
    have hle : T.card ≤ n := by simpa using Finset.card_le_univ T
    omega
  rw [← htop_sum]
  have hsplit1 : (∑ t ∈ T, ((t.val : ℝ) + 1)) =
      (∑ t ∈ T ∩ top, ((t.val : ℝ) + 1)) + ∑ t ∈ T \ top, ((t.val : ℝ) + 1) := by
    have h := Finset.sum_sdiff (f := fun t : Fin n => ((t.val : ℝ) + 1))
      (Finset.inter_subset_left (s₁ := T) (s₂ := top))
    rw [Finset.sdiff_inter_self_left] at h
    linarith
  have hsplit2 : (∑ t ∈ top, ((t.val : ℝ) + 1)) =
      (∑ t ∈ top ∩ T, ((t.val : ℝ) + 1)) + ∑ t ∈ top \ T, ((t.val : ℝ) + 1) := by
    have h := Finset.sum_sdiff (f := fun t : Fin n => ((t.val : ℝ) + 1))
      (Finset.inter_subset_left (s₁ := top) (s₂ := T))
    rw [Finset.sdiff_inter_self_left] at h
    linarith
  have hsdiff_card : (T \ top).card = (top \ T).card := by
    have h1 := Finset.card_inter_add_card_sdiff T top
    have h2 := Finset.card_inter_add_card_sdiff top T
    rw [Finset.inter_comm] at h2
    omega
  have hle_diff : (∑ t ∈ T \ top, ((t.val : ℝ) + 1)) ≤ ∑ t ∈ top \ T, ((t.val : ℝ) + 1) := by
    let cutoff : ℝ := ((n - T.card : ℕ) : ℝ) + 1
    calc ∑ t ∈ T \ top, ((t.val : ℝ) + 1)
        ≤ ∑ _t ∈ T \ top, cutoff := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hnot : ¬ (n - T.card ≤ t.val) := by
            intro hge
            exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          have hlt : (t.val : ℝ) ≤ ((n - T.card : ℕ) : ℝ) := by exact_mod_cast (by omega : t.val ≤ n - T.card)
          linarith
      _ = ((T \ top).card : ℝ) * cutoff := by simp
      _ = ((top \ T).card : ℝ) * cutoff := by rw [hsdiff_card]
      _ = ∑ _t ∈ top \ T, cutoff := by simp
      _ ≤ ∑ t ∈ top \ T, ((t.val : ℝ) + 1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hge : n - T.card ≤ t.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
          have hge' : ((n - T.card : ℕ) : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast hge
          linarith
  rw [hsplit1, hsplit2, Finset.inter_comm top T]
  linarith

/-- Existence of a sorting permutation `τ : Equiv.Perm (Fin n)` for any vector `c : Fin n → ℝ`. -/
private theorem exists_sort_perm {n : ℕ} (c : Fin n → ℝ) :
    ∃ τ : Equiv.Perm (Fin n), Monotone (c ∘ τ) := by
  let N := aksNet n
  have hsort : Monotone (N.eval c) := aksNet_isSortingNet n c
  obtain ⟨τ, hτ⟩ := CompNet.eval_eq_comp_perm N c
  exact ⟨τ, by rw [← hτ]; exact hsort⟩

/-- Rado's H-description of the `n`-permutahedron `Π_n` (`n ≥ 2`), proved `0`-BB via Abel summation
and `geometric_hahn_banach_closed_point` (`0` `MeasureTheory`). -/
theorem permutahedron_hrep_eq_vrep (n : ℕ) (hn : 2 ≤ n) :
    convexHull ℝ (Set.range (permVert n)) =
      {x : Fin n → ℝ |
        (∑ j : Fin n, x j) = permTotalSum n ∧
        ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
          subsetIndicator S ⬝ᵥ x ≤ permFacetRHS n S.card} := by
  ext x
  constructor
  · intro hx
    let H : Set (Fin n → ℝ) :=
      {y | (∑ j : Fin n, y j) = permTotalSum n ∧
        ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
          subsetIndicator S ⬝ᵥ y ≤ permFacetRHS n S.card}
    have hconv : Convex ℝ H := by
      rintro y ⟨hy_sum, hy_le⟩ z ⟨hz_sum, hz_le⟩ a b ha hb hab
      refine ⟨?_, fun S hSne hSuniv => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy_sum, hz_sum, ← add_mul, hab, one_mul]
      · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc a * (subsetIndicator S ⬝ᵥ y) + b * (subsetIndicator S ⬝ᵥ z)
            ≤ a * permFacetRHS n S.card + b * permFacetRHS n S.card :=
              add_le_add (mul_le_mul_of_nonneg_left (hy_le S hSne hSuniv) ha)
                (mul_le_mul_of_nonneg_left (hz_le S hSne hSuniv) hb)
          _ = permFacetRHS n S.card := by rw [← add_mul, hab, one_mul]
    have hsub : Set.range (permVert n) ⊆ H := by
      rintro _ ⟨σ, rfl⟩
      refine ⟨?_, fun S _ _ => ?_⟩
      · simpa [permVert, permTotalSum] using Equiv.sum_comp σ (fun t : Fin n => ((t.val : ℝ) + 1))
      · have hdot : subsetIndicator S ⬝ᵥ permVert n σ = ∑ j ∈ S, (((σ j).val : ℝ) + 1) := by
          simp only [dotProduct, subsetIndicator, permVert, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_mem, Finset.univ_inter]
        rw [hdot]
        have himg : (∑ j ∈ S, (((σ j).val : ℝ) + 1)) = ∑ t ∈ S.image σ, ((t.val : ℝ) + 1) :=
          (Finset.sum_image (f := fun t : Fin n => ((t.val : ℝ) + 1))
            fun a _ b _ h => σ.injective h).symm
        rw [himg, ← Finset.card_image_of_injective S σ.injective]
        exact sum_fin_le_permFacetRHS (S.image σ)
    exact convexHull_min hsub hconv hx
  · rintro ⟨hx_sum, hx_le⟩
    by_contra hnot
    have hclosed : IsClosed (convexHull ℝ (Set.range (permVert n))) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range (permVert n))).isClosed
    obtain ⟨φ, u, hφ_hull, hφ_x⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hnot
    -- Extract linear coefficients `c j = φ (e_j)`.
    let eVec : Fin n → (Fin n → ℝ) := fun j k => if j = k then 1 else 0
    let c : Fin n → ℝ := fun j => φ (eVec j)
    have hφ_dot : ∀ y : Fin n → ℝ, φ y = c ⬝ᵥ y := by
      intro y
      have hy : y = ∑ j : Fin n, y j • eVec j := by
        ext k; simp [eVec]
      conv_lhs => rw [hy]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, c]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    -- Sort `c` via `τ : Perm (Fin n)` (`c (τ 0) ≤ c (τ 1) ≤ ... ≤ c (τ (n - 1))`).
    obtain ⟨τ, hτ_mono⟩ := exists_sort_perm c
    let v_opt : Fin n → ℝ := permVert n τ.symm
    have hlt : c ⬝ᵥ v_opt < c ⬝ᵥ x := by
      have h1 := hφ_hull v_opt (subset_convexHull ℝ _ ⟨τ.symm, rfl⟩)
      rw [hφ_dot] at h1 hφ_x
      exact h1.trans hφ_x
    -- Abel summation (summation by parts) shows `c ⬝ᵥ x ≤ c ⬝ᵥ v_opt`.
    let d : Fin n → ℝ := fun k => x (τ k) - v_opt (τ k)
    have hd_sum : (∑ k : Fin n, d k) = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      have h1 : (∑ k : Fin n, x (τ k)) = ∑ j : Fin n, x j := Equiv.sum_comp τ x
      have h2 : (∑ k : Fin n, v_opt (τ k)) = permTotalSum n := by
        simp [v_opt, permVert, permTotalSum]
      rw [h1, h2, hx_sum, sub_self]
    have htail_le : ∀ r : ℕ, 1 ≤ r → r < n →
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => r ≤ k.val), d k) ≤ 0 := by
      intro r hr1 hrn
      let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => r ≤ k.val)
      let S : Finset (Fin n) := T.image τ
      have hTcard : T.card = n - r := by
        have hbij : T.card = (Finset.Ico r n).card := by
          refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb
            have hb' := Finset.mem_Ico.mp hb
            exact ⟨⟨b, hb'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have hScard : S.card = n - r := by
        rw [Finset.card_image_of_injective T τ.injective, hTcard]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hSuniv : S ≠ Finset.univ := by
        intro h
        have := congrArg Finset.card h
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      have hxS : (∑ k ∈ T, x (τ k)) ≤ permFacetRHS n (n - r) := by
        have hsum_img : (∑ k ∈ T, x (τ k)) = subsetIndicator S ⬝ᵥ x := by
          simp only [dotProduct, subsetIndicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
            Finset.univ_inter, S]
          exact (Finset.sum_image fun a _ b _ h => τ.injective h).symm
        rw [hsum_img, ← hScard]
        exact hx_le S hSne hSuniv
      have hvS : (∑ k ∈ T, v_opt (τ k)) = permFacetRHS n (n - r) := by
        have hsub : n - (n - r) = r := by omega
        simp only [v_opt, permVert, Equiv.symm_apply_apply, permFacetRHS, hsub]
        refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro b hb
          have hb' := Finset.mem_Ico.mp hb
          exact ⟨⟨b, hb'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
        · intro _ _; rfl
      change (∑ k ∈ T, (x (τ k) - v_opt (τ k))) ≤ 0
      rw [Finset.sum_sub_distrib, hvS]
      linarith
    -- Express `c ⬝ᵥ x - c ⬝ᵥ v_opt = c(τ 0) * ∑ d + ∑_{r=1}^{n-1} (c(τ r) - c(τ(r-1))) * tail(r)`.
    have habel : c ⬝ᵥ x - c ⬝ᵥ v_opt =
        c (τ ⟨0, by omega⟩) * (∑ k : Fin n, d k) +
        ∑ r ∈ Finset.Ico 1 n,
          (if hr : r < n then
            (c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩)) *
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => r ≤ k.val), d k)
          else 0) := by
      have hdiff : c ⬝ᵥ x - c ⬝ᵥ v_opt = ∑ k : Fin n, c (τ k) * d k := by
        rw [← dotProduct_sub]
        calc ∑ j : Fin n, c j * (x j - v_opt j)
            = ∑ k : Fin n, c (τ k) * (x (τ k) - v_opt (τ k)) :=
              (Equiv.sum_comp τ (fun j => c j * (x j - v_opt j))).symm
          _ = ∑ k : Fin n, c (τ k) * d k := rfl
      rw [hdiff]
      have htelescope : ∀ k : Fin n,
          c (τ k) = c (τ ⟨0, by omega⟩) +
            ∑ r ∈ Finset.Ico 1 n,
              if hr : r < n then
                if r ≤ k.val then c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩) else 0
              else 0 := by
        intro k
        have hsub_sum : (∑ r ∈ Finset.Ico 1 n,
            if hr : r < n then
              if r ≤ k.val then c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩) else 0
            else 0) =
            ∑ r ∈ Finset.Ico 1 (k.val + 1),
              if hr : r < n then c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩) else 0 := by
          have heq1 : (∑ r ∈ Finset.Ico 1 (k.val + 1),
              if hr : r < n then c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩) else 0) =
              ∑ r ∈ Finset.Ico 1 (k.val + 1),
                if hr : r < n then
                  if r ≤ k.val then c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩) else 0
                else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrk : r ≤ k.val := by have := (Finset.mem_Ico.mp hr).2; omega
            simp [hrk]
          rw [heq1]
          symm
          refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun r hr hnot => ?_
          have hrn : r < n := (Finset.mem_Ico.mp hr).2
          have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
          have hgt : ¬ (r ≤ k.val) := fun hle => hnot (Finset.mem_Ico.mpr ⟨hr1, by omega⟩)
          simp [hrn, hgt]
        rw [hsub_sum]
        suffices htel : ∀ (m : ℕ) (hm : m < n),
            c (τ ⟨0, by omega⟩) +
              ∑ r ∈ Finset.Ico 1 (m + 1),
                (if hr : r < n then c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩) else 0) =
              c (τ ⟨m, hm⟩) by
          exact (htel k.val k.isLt).symm
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
            have h1 := ih (by omega)
            simp only [hm, ↓reduceDIte, Nat.add_sub_cancel]
            linarith
      calc ∑ k : Fin n, c (τ k) * d k
          = ∑ k : Fin n, (c (τ ⟨0, by omega⟩) * d k +
              ∑ r ∈ Finset.Ico 1 n,
                (if hr : r < n then
                  if r ≤ k.val then (c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩)) * d k else 0
                else 0)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            conv_lhs => rw [htelescope k]
            rw [add_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
        _ = c (τ ⟨0, by omega⟩) * (∑ k : Fin n, d k) +
            ∑ r ∈ Finset.Ico 1 n, ∑ k : Fin n,
              (if hr : r < n then
                if r ≤ k.val then (c (τ ⟨r, hr⟩) - c (τ ⟨r - 1, by omega⟩)) * d k else 0
              else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrn : r < n := (Finset.mem_Ico.mp hr).2
            simp only [hrn, ↓reduceDIte, ← Finset.sum_filter, ← Finset.mul_sum]
    have hnonpos : c ⬝ᵥ x - c ⬝ᵥ v_opt ≤ 0 := by
      rw [habel, hd_sum, mul_zero, zero_add]
      refine Finset.sum_nonpos fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrn : r < n := (Finset.mem_Ico.mp hr).2
      simp only [hrn, ↓reduceDIte]
      have hdiff_nn : 0 ≤ c (τ ⟨r, hrn⟩) - c (τ ⟨r - 1, by omega⟩) := by
        have hle : (⟨r - 1, by omega⟩ : Fin n) ≤ ⟨r, hrn⟩ := by
          change r - 1 ≤ r; omega
        exact sub_nonneg.mpr (hτ_mono hle)
      exact mul_nonpos_of_nonneg_of_nonpos hdiff_nn (htail_le r hr1 hrn)
    linarith

/-- Proper nonempty subsets of `Fin n`, indexing the `2^n - 2` facets of `Π_n`. -/
abbrev ProperNonemptySubset (n : ℕ) := {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ}

/-- Complete `PolytopeRep` for the `n`-permutahedron `Π_n` (`n ≥ 2`). -/
noncomputable def permutahedronRep (n : ℕ) (hn : 2 ≤ n) :
    PolytopeRep n (Fintype.card (ProperNonemptySubset n)) 1
      (Fintype.card (Equiv.Perm (Fin n))) where
  A i := subsetIndicator ((Fintype.equivFin (ProperNonemptySubset n)).symm i).1
  b i := permFacetRHS n ((Fintype.equivFin (ProperNonemptySubset n)).symm i).1.card
  C _ _ := 1
  g _ := permTotalSum n
  verts j := permVert n ((Fintype.equivFin (Equiv.Perm (Fin n))).symm j)
  nonempty := Fintype.card_pos
  hrep_eq_vrep := by
    have hrange : Set.range (fun j : Fin (Fintype.card (Equiv.Perm (Fin n))) =>
        permVert n ((Fintype.equivFin (Equiv.Perm (Fin n))).symm j)) =
        Set.range (permVert n) := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨σ, rfl⟩
        exact ⟨Fintype.equivFin _ σ, by simp⟩
    rw [hrange, permutahedron_hrep_eq_vrep n hn]
    ext x
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, dotProduct, one_mul]
    constructor
    · rintro ⟨hsum, hle⟩
      refine ⟨hsum, fun i => ?_⟩
      let S := (Fintype.equivFin (ProperNonemptySubset n)).symm i
      exact hle S.1 S.2.1 S.2.2
    · rintro ⟨hsum, hle⟩
      refine ⟨hsum, fun S hSne hSuniv => ?_⟩
      let i := Fintype.equivFin (ProperNonemptySubset n) ⟨S, hSne, hSuniv⟩
      simpa [i] using hle i
  tight i := by
    classical
    let S : Finset (Fin n) := ((Fintype.equivFin (ProperNonemptySubset n)).symm i).1
    let top : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => n - S.card ≤ t.val)
    have htop_card : top.card = S.card := by
      have hbij : top.card = (Finset.Ico (n - S.card) n).card := by
        refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro b hb
          have hb' := Finset.mem_Ico.mp hb
          exact ⟨⟨b, hb'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
      have : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    have hcomp_card : (Sᶜ : Finset (Fin n)).card = (topᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Finset.card_compl, htop_card]
    let eS : {x // x ∈ S} ≃ {y // y ∈ top} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact htop_card.symm)
    let eC : {x // x ∈ Sᶜ} ≃ {y // y ∈ topᶜ} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp_card)
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun x => if hx : x ∈ S then (eS ⟨x, hx⟩).1 else (eC ⟨x, Finset.mem_compl.mpr hx⟩).1
        invFun := fun y => if hy : y ∈ top then (eS.symm ⟨y, hy⟩).1 else (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · simp only [hx, ↓reduceDIte, (eS ⟨x, hx⟩).2]
            exact congrArg Subtype.val (eS.symm_apply_apply ⟨x, hx⟩)
          · have hnot : (eC ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ top :=
              Finset.mem_compl.mp (eC ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp only [hx, ↓reduceDIte, hnot]
            exact congrArg Subtype.val (eC.symm_apply_apply ⟨x, Finset.mem_compl.mpr hx⟩)
        right_inv := fun y => by
          by_cases hy : y ∈ top
          · simp only [hy, ↓reduceDIte, (eS.symm ⟨y, hy⟩).2]
            exact congrArg Subtype.val (eS.apply_symm_apply ⟨y, hy⟩)
          · have hnot : (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ S :=
              Finset.mem_compl.mp (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
            simp only [hy, ↓reduceDIte, hnot]
            exact congrArg Subtype.val (eC.apply_symm_apply ⟨y, Finset.mem_compl.mpr hy⟩) }
    refine ⟨Fintype.equivFin (Equiv.Perm (Fin n)) σ, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have hdot : subsetIndicator S ⬝ᵥ permVert n σ = ∑ j ∈ S, (((σ j).val : ℝ) + 1) := by
      simp only [dotProduct, subsetIndicator, permVert, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    change subsetIndicator S ⬝ᵥ permVert n σ = permFacetRHS n S.card
    rw [hdot, permFacetRHS]
    refine Finset.sum_bij (fun x hx => (σ x).val) ?_ ?_ ?_ ?_
    · intro x hx
      have hmem : σ x ∈ top := by simp only [σ, Equiv.coe_fn_mk, hx, ↓reduceDIte]; exact (eS ⟨x, hx⟩).2
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hmem).2, (σ x).isLt⟩
    · intro a _ b _ h; exact σ.injective (Fin.ext h)
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      let y : Fin n := ⟨b, hb'.2⟩
      have hy : y ∈ top := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩
      refine ⟨σ.symm y, ?_, by simp [y]⟩
      simp only [σ, Equiv.coe_fn_symm_mk, hy, ↓reduceDIte]
      exact (eS.symm ⟨y, hy⟩).2
    · intro _ _; rfl

/-- Hyperplane normal `e_k - e_j` for comparator `(j, k)` (`j < k`), defining the half-space
`{x : x_j ≤ x_k}`. -/
def swapNormal {n : ℕ} (j k : Fin n) : Fin n → ℝ :=
  fun r => (if r = k then 1 else 0) - (if r = j then 1 else 0)

/-- Squared norm `swapNormal j k · swapNormal j k = 2` for `j ≠ k`. -/
theorem swapNormal_norm_sq {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    swapNormal j k ⬝ᵥ swapNormal j k = 2 := by
  simp only [dotProduct, swapNormal]
  have hterm : ∀ r : Fin n,
      ((if r = k then (1 : ℝ) else 0) - if r = j then 1 else 0) *
      ((if r = k then 1 else 0) - if r = j then 1 else 0) =
      (if r = k then 1 else 0) + (if r = j then 1 else 0) := by
    intro r
    by_cases hrk : r = k
    · subst hrk; simp [hjk.symm]
    · by_cases hrj : r = j
      · subst hrj; simp [hrk]
      · simp [hrk, hrj]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Dot product `swapNormal j k · x = x k - x j`. -/
theorem swapNormal_dot {n : ℕ} (j k : Fin n) (x : Fin n → ℝ) :
    swapNormal j k ⬝ᵥ x = x k - x j := by
  simp only [dotProduct, swapNormal, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Conditional reflection across `swapNormal j k` (`j ≠ k`) sorts coordinates `j` and `k`
(`min` at `j`, `max` at `k`) and leaves every other coordinate unchanged. -/
theorem condRefl_swapNormal {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (x : Fin n → ℝ) :
    condRefl (swapNormal j k) x = fun r =>
      if r = j then min (x j) (x k)
      else if r = k then max (x j) (x k)
      else x r := by
  ext r
  simp only [condRefl, swapNormal_dot, swapNormal_norm_sq hjk]
  by_cases hle : x j ≤ x k
  · have hnn : 0 ≤ x k - x j := sub_nonneg.mpr hle
    simp only [hnn, ↓reduceIte]
    split_ifs with hrj hrk
    · subst hrj; exact (min_eq_left hle).symm
    · subst hrk; exact (max_eq_right hle).symm
    · rfl
  · have hlt : x k < x j := not_le.mp hle
    have hneg : ¬ 0 ≤ x k - x j := by linarith
    simp only [hneg, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, swapNormal]
    have h2 : 2 * (x k - x j) / 2 = x k - x j := by ring
    rw [h2]
    by_cases hrj : r = j
    · subst hrj; simp only [hjk, ↓reduceIte, min_eq_right hlt.le]; ring
    · by_cases hrk : r = k
      · subst hrk; simp only [hrj, ↓reduceIte, max_eq_left hlt.le]; ring
      · simp only [hrj, hrk, ↓reduceIte]; ring

/-- Ordered list of active comparator pairs `(i, L.partner i)` (`i < L.partner i`) in a parallel
comparator layer `L : CompLayer n`. -/
def compLayerPairs {n : ℕ} (L : CompLayer n) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun i =>
    if i < L.partner i then some (i, L.partner i) else none

/-- `compLayerPairs L` has length exactly `L.size`. -/
theorem compLayerPairs_length {n : ℕ} (L : CompLayer n) :
    (compLayerPairs L).length = L.size := by
  simp only [compLayerPairs, CompLayer.size]
  have hcard : ((List.finRange n).filter (fun i : Fin n => decide (i < L.partner i))).length =
      (Finset.univ.filter (fun i : Fin n => i < L.partner i)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext i
    simp
  rw [← hcard]
  have hlen : ∀ l : List (Fin n),
      (l.filterMap fun i => if i < L.partner i then some (i, L.partner i) else none).length =
      (l.filter fun i => decide (i < L.partner i)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        by_cases h : a < L.partner a <;> simp [h, ih]
  exact hlen (List.finRange n)

/-- Every pair `(a, b) ∈ compLayerPairs L` satisfies `a < b` and `L.partner a = b`. -/
theorem compLayerPairs_spec {n : ℕ} (L : CompLayer n) {p : Fin n × Fin n}
    (hp : p ∈ compLayerPairs L) : p.1 < p.2 ∧ L.partner p.1 = p.2 := by
  simp only [compLayerPairs, List.mem_filterMap, List.mem_finRange, true_and] at hp
  rcases hp with ⟨i, hi⟩
  split_ifs at hi with hlt
  · cases hi; exact ⟨hlt, rfl⟩

/-- Sequential conditional reflections over any list of comparator pairs `(j, k)`. -/
noncomputable def foldPairs {n : ℕ} (ps : List (Fin n × Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  ps.foldl (fun w p => condRefl (swapNormal p.1 p.2) w) x

/-- Sequential conditional reflections over `compLayerPairs L` compute `L.eval x` identically. -/
theorem foldPairs_compLayerPairs {n : ℕ} (L : CompLayer n) (x : Fin n → ℝ) :
    foldPairs (compLayerPairs L) x = L.eval x := by
  suffices hgen : ∀ (l : List (Fin n)), l.Nodup → ∀ (y : Fin n → ℝ) (r : Fin n),
      let ps := l.filterMap fun i => if i < L.partner i then some (i, L.partner i) else none
      foldPairs ps y r =
        if r ∈ l ∧ r < L.partner r then min (y r) (y (L.partner r))
        else if L.partner r ∈ l ∧ L.partner r < r then max (y (L.partner r)) (y r)
        else y r by
    ext r
    simpa [compLayerPairs, CompLayer.eval, List.mem_finRange] using
      hgen (List.finRange n) (List.nodup_finRange n) x r
  intro l
  induction l with
  | nil => intro _ y r; simp [foldPairs]
  | cons a t ih =>
      intro hnd y r
      have hnd' := List.nodup_cons.mp hnd
      have ha_not : a ∉ t := hnd'.1
      have hnd_t : t.Nodup := hnd'.2
      by_cases ha : a < L.partner a
      · have hps : ((a :: t).filterMap fun i =>
            if i < L.partner i then some (i, L.partner i) else none) =
            (a, L.partner a) :: (t.filterMap fun i =>
              if i < L.partner i then some (i, L.partner i) else none) := by
          simp [ha]
        dsimp only
        rw [hps]
        simp only [foldPairs, List.foldl_cons]
        let y' := condRefl (swapNormal a (L.partner a)) y
        have hy' : ∀ u : Fin n, y' u =
            if u = a then min (y a) (y (L.partner a))
            else if u = L.partner a then max (y a) (y (L.partner a))
            else y u := fun u => congrFun (condRefl_swapNormal (ne_of_lt ha) y) u
        have hrec := ih hnd_t y' r
        change foldPairs _ y' r = _
        rw [hrec]
        by_cases hra : r = a
        · subst hra
          have hnot_p : ¬ (L.partner r < r) := not_lt.mpr (le_of_lt ha)
          simp only [ha_not, false_and, ↓reduceIte, hnot_p, and_false, List.mem_cons, true_or,
            ha, and_self]
          simp [hy']
        · by_cases hrpa : r = L.partner a
          · subst hrpa
            have hinv : L.partner (L.partner a) = a := L.involutive a
            have hnot_lt : ¬ (L.partner a < a) := not_lt.mpr (le_of_lt ha)
            simp only [hinv, hnot_lt, and_false, ↓reduceIte, ha_not, false_and, List.mem_cons,
              true_or, ha, and_self]
            simp [hy', hra]
          · have hpr_ne_a : L.partner r ≠ a := fun h => hrpa (by rw [← h, L.involutive])
            have hpr_ne_pa : L.partner r ≠ L.partner a := fun h => hra (L.involutive.injective h)
            have h1 : (r ∈ a :: t) ↔ r ∈ t := by simp [hra]
            have h2 : (L.partner r ∈ a :: t) ↔ L.partner r ∈ t := by simp [hpr_ne_a]
            simp only [h1, h2, hy' r, hy' (L.partner r), hra, hrpa, hpr_ne_a, hpr_ne_pa,
              ↓reduceIte]
      · have hps : ((a :: t).filterMap fun i =>
            if i < L.partner i then some (i, L.partner i) else none) =
            (t.filterMap fun i =>
              if i < L.partner i then some (i, L.partner i) else none) := by
          simp [ha]
        dsimp only
        rw [hps]
        have hrec := ih hnd_t y r
        change foldPairs _ y r = _
        rw [hrec]
        by_cases hra : r = a
        · subst hra
          have hpr_ne_a : L.partner r ≠ r → (L.partner r ∈ r :: t ↔ L.partner r ∈ t) := fun h => by
            simp [h]
          by_cases hpr : L.partner r < r
          · simp only [ha, and_false, ↓reduceIte, hpr_ne_a (ne_of_lt hpr)]
          · simp [ha, hpr]
        · have h1 : (r ∈ a :: t) ↔ r ∈ t := by simp [hra]
          by_cases hpr : L.partner r = a
          · have hnot : ¬ (L.partner r < r) := by
              rw [hpr]
              have hinv : r = L.partner a := by rw [← hpr, L.involutive]
              rw [hinv]; exact ha
            simp [h1, hnot]
          · have h2 : (L.partner r ∈ a :: t) ↔ L.partner r ∈ t := by simp [hpr]
            simp [h1, h2]

/-- Flattened list of all comparator pairs `(j, k)` (`j < k`) across a comparator network `N`. -/
def compNetPairs {n : ℕ} (N : CompNet n) : List (Fin n × Fin n) :=
  N.flatMap compLayerPairs

/-- `compNetPairs N` has length exactly `N.size`. -/
theorem compNetPairs_length {n : ℕ} (N : CompNet n) :
    (compNetPairs N).length = N.size := by
  induction N with
  | nil => rfl
  | cons L rest ih =>
      simp only [compNetPairs, List.flatMap_cons, List.length_append, compLayerPairs_length,
        CompNet.size, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Every pair `(j, k) ∈ compNetPairs N` satisfies `j < k`. -/
theorem compNetPairs_lt {n : ℕ} (N : CompNet n) {p : Fin n × Fin n}
    (hp : p ∈ compNetPairs N) : p.1 < p.2 := by
  simp only [compNetPairs, List.mem_flatMap] at hp
  rcases hp with ⟨L, _, hL⟩
  exact (compLayerPairs_spec L hL).1

/-- `foldPairs (compNetPairs N) x = N.eval x` for every comparator network `N`. -/
theorem foldPairs_compNetPairs {n : ℕ} (N : CompNet n) (x : Fin n → ℝ) :
    foldPairs (compNetPairs N) x = N.eval x := by
  induction N generalizing x with
  | nil => rfl
  | cons L rest ih =>
      simp only [compNetPairs, List.flatMap_cons, foldPairs, List.foldl_append, CompNet.eval,
        List.foldl_cons]
      have hL : foldPairs (compLayerPairs L) x = L.eval x := foldPairs_compLayerPairs L x
      change foldPairs (compNetPairs rest) (foldPairs (compLayerPairs L) x) = _
      rw [hL, ih (L.eval x)]
      rfl

/-- Relating indexed `foldSeq` to `foldPairs` over a list `ps` of length `q`. -/
private theorem foldSeq_eq_foldPairs {n : ℕ} (ps : List (Fin n × Fin n)) (x : Fin n → ℝ) :
    let us : Fin ps.length → (Fin n → ℝ) := fun t => swapNormal (ps[t]).1 (ps[t]).2
    foldSeq us x ps.length le_rfl = foldPairs ps x := by
  suffices htake : ∀ (k : ℕ) (hk : k ≤ ps.length),
      foldSeq (fun t : Fin ps.length => swapNormal (ps[t]).1 (ps[t]).2) x k hk =
        foldPairs (ps.take k) x by
    simpa [List.take_length] using htake ps.length le_rfl
  intro k
  induction k with
  | zero => intro _; simp [foldSeq, foldPairs]
  | succ k ih =>
      intro hk
      rw [foldSeq, ih (by omega)]
      have htake_succ : ps.take (k + 1) = ps.take k ++ [ps[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      dsimp only [foldPairs]
      rw [htake_succ, List.foldl_append]
      rfl

/-- Any monotone permutation of `permVert n σ` equals the identity vector `(1, 2, ..., n)`. -/
private theorem monotone_perm_permVert_eq {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (hmono : Monotone (permVert n σ ∘ τ)) :
    permVert n σ ∘ τ = fun j : Fin n => (j.val : ℝ) + 1 := by
  let ρ : Equiv.Perm (Fin n) := τ.trans σ
  have hρ_mono : Monotone ρ := by
    intro a b hab
    have hle := hmono hab
    simp only [Function.comp_apply, permVert] at hle
    have hval : (σ (τ a)).val ≤ (σ (τ b)).val := by
      have : ((σ (τ a)).val : ℝ) ≤ ((σ (τ b)).val : ℝ) := by linarith
      exact_mod_cast this
    exact hval
  have hρ_id : ∀ j : Fin n, ρ j = j := by
    -- A monotone bijection on `Fin n` is the identity.
    have hge : ∀ k : ℕ, (hk : k < n) → k ≤ (ρ ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
          intro hk
          have hlt : ρ ⟨k, by omega⟩ < ρ ⟨k + 1, hk⟩ :=
            lt_of_le_of_ne (hρ_mono (by change k ≤ k + 1; omega))
              (fun heq => by
                have := ρ.injective heq
                have := congrArg Fin.val this
                simp at this)
          have hprev := ih (by omega)
          change (ρ ⟨k, by omega⟩).val < (ρ ⟨k + 1, hk⟩).val at hlt
          omega
    have hsum_eq : (∑ j : Fin n, (ρ j).val) = ∑ j : Fin n, j.val :=
      Equiv.sum_comp ρ (fun j : Fin n => j.val)
    intro j
    have hle : ∀ i : Fin n, i.val ≤ (ρ i).val := fun i => hge i.val i.isLt
    by_contra hne
    have hstrict : j.val < (ρ j).val :=
      lt_of_le_of_ne (hle j) (fun heq => hne (Fin.ext heq.symm))
    have hsum_lt : (∑ i : Fin n, i.val) < ∑ i : Fin n, (ρ i).val :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hstrict⟩
    omega
  funext j
  simp only [Function.comp_apply, permVert]
  have heq : σ (τ j) = j := hρ_id j
  rw [heq]

/-- Any monotone permutation of `subsetIndicator S` puts all `|S|` ones in the top `|S|`
coordinates `{n - |S|, ..., n - 1}`. -/
private theorem monotone_perm_subsetIndicator_eq {n : ℕ} (S : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (hmono : Monotone (subsetIndicator S ∘ τ)) :
    subsetIndicator S ∘ τ = fun j : Fin n => if n - S.card ≤ j.val then 1 else 0 := by
  let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => τ j ∈ S)
  have hTcard : T.card = S.card := by
    have hbij : T.card = S.card := by
      refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact τ.injective h
      · intro s hs; exact ⟨τ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs]⟩, by simp⟩
    exact hbij
  have hup : ∀ a b : Fin n, a ≤ b → a ∈ T → b ∈ T := by
    intro a b hab ha
    have hta : τ a ∈ S := (Finset.mem_filter.mp ha).2
    have hle := hmono hab
    simp only [Function.comp_apply, subsetIndicator, hta, ↓reduceIte] at hle
    by_cases htb : τ b ∈ S
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩
    · simp only [htb, ↓reduceIte] at hle
      linarith
  have hT_eq : T = Finset.univ.filter (fun j : Fin n => n - S.card ≤ j.val) := by
    by_cases hSne : T.Nonempty
    · obtain ⟨j₀, hj₀T, hj₀min⟩ := T.exists_min_image Fin.val hSne
      have hge_iff : ∀ j : Fin n, j ∈ T ↔ j₀.val ≤ j.val := by
        intro j
        constructor
        · exact fun hj => hj₀min j hj
        · exact fun hle => hup j₀ j hle hj₀T
      have hT_filt : T = Finset.univ.filter (fun j : Fin n => j₀.val ≤ j.val) := by
        ext j; simp [hge_iff]
      have hcard_j0 : (Finset.univ.filter (fun j : Fin n => j₀.val ≤ j.val)).card = n - j₀.val := by
        have hbij : (Finset.univ.filter (fun j : Fin n => j₀.val ≤ j.val)).card =
            (Finset.Ico j₀.val n).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb
            have hb' := Finset.mem_Ico.mp hb
            exact ⟨⟨b, hb'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have hj0_eq : j₀.val = n - S.card := by
        have hc : n - j₀.val = S.card := by rw [← hcard_j0, ← hT_filt, hTcard]
        have hj0_lt : j₀.val < n := j₀.isLt
        omega
      rw [hT_filt, hj0_eq]
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      have hSc : S.card = 0 := by rw [← hTcard, hTe]; simp
      rw [hTe, hSc, Nat.sub_zero]
      ext j
      simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and, false_iff,
        not_le]
      exact j.isLt
  funext j
  simp only [Function.comp_apply, subsetIndicator]
  have hmem_iff : τ j ∈ S ↔ n - S.card ≤ j.val := by
    have h1 : τ j ∈ S ↔ j ∈ T := by simp [T]
    rw [h1, hT_eq]
    simp
  simp [hmem_iff]

/-- **Section 3 Parametric Permutahedron Theorem (`frt12_sec3_permutahedron_sorting_net_xc`):**
Every sorting network `N : CompNet n` (`IsSortingNet N`) yields an explicit rank-`2 * N.size`
nonnegative factorization of `S(Π_n)` via conditional comparator reflections, proving
`xc(Π_n) ≤ 2 * N.size`. -/
theorem frt12_sec3_permutahedron_sorting_net_xc (n : ℕ) (hn : 2 ≤ n)
    (N : CompNet n) (hsort : IsSortingNet N) :
    HasNonnegRankLe (slackMatrix (permutahedronRep n hn)) (2 * N.size) ∧
    xc (permutahedronRep n hn) ≤ 2 * N.size := by
  let ps := compNetPairs N
  have hlen : ps.length = N.size := compNetPairs_length N
  let us : Fin ps.length → (Fin n → ℝ) := fun t => swapNormal (ps[t]).1 (ps[t]).2
  have hus : ∀ t : Fin ps.length, 0 < us t ⬝ᵥ us t := by
    intro t
    have hlt : (ps[t]).1 < (ps[t]).2 := compNetPairs_lt N (List.getElem_mem t.isLt)
    rw [swapNormal_norm_sq (ne_of_lt hlt)]
    norm_num
  have hterm : ∀ (i : Fin (Fintype.card (ProperNonemptySubset n)))
      (j : Fin (Fintype.card (Equiv.Perm (Fin n)))),
      foldSeq us ((permutahedronRep n hn).A i) ps.length le_rfl ⬝ᵥ
        foldSeq us ((permutahedronRep n hn).verts j) ps.length le_rfl =
      (permutahedronRep n hn).b i := by
    intro i j
    let S := ((Fintype.equivFin (ProperNonemptySubset n)).symm i).1
    let σ := (Fintype.equivFin (Equiv.Perm (Fin n))).symm j
    change foldSeq us (subsetIndicator S) ps.length le_rfl ⬝ᵥ
        foldSeq us (permVert n σ) ps.length le_rfl = permFacetRHS n S.card
    rw [foldSeq_eq_foldPairs ps (subsetIndicator S), foldSeq_eq_foldPairs ps (permVert n σ),
      foldPairs_compNetPairs N (subsetIndicator S), foldPairs_compNetPairs N (permVert n σ)]
    obtain ⟨τ_v, hτ_v⟩ := CompNet.eval_eq_comp_perm N (permVert n σ)
    obtain ⟨τ_a, hτ_a⟩ := CompNet.eval_eq_comp_perm N (subsetIndicator S)
    have hv_eq : N.eval (permVert n σ) = fun r : Fin n => (r.val : ℝ) + 1 := by
      rw [hτ_v]
      exact monotone_perm_permVert_eq σ τ_v (hτ_v ▸ hsort (permVert n σ))
    have ha_eq : N.eval (subsetIndicator S) = fun r : Fin n => if n - S.card ≤ r.val then 1 else 0 := by
      rw [hτ_a]
      exact monotone_perm_subsetIndicator_eq S τ_a (hτ_a ▸ hsort (subsetIndicator S))
    rw [ha_eq, hv_eq]
    simp only [dotProduct, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, permFacetRHS]
    refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      exact ⟨⟨b, hb'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.1⟩, rfl⟩
    · intro _ _; rfl
  let F_raw := reflectionNonnegFactorization (permutahedronRep n hn) us hus hterm
  have hrank : HasNonnegRankLe (slackMatrix (permutahedronRep n hn)) (2 * N.size) := by
    rw [← hlen]
    exact ⟨F_raw⟩
  refine ⟨hrank, ?_⟩
  rw [frt12_thm1_yannakakis]
  exact nonnegRank_le (slackMatrix_nonneg _) hrank

/-- **Section 3 `O(n log n)` Permutahedron Theorem (`frt12_sec3_permutahedron_aks_xc`):**
Instantiating `frt12_sec3_permutahedron_sorting_net_xc` with the clean `cone = 3`
`PNP.AKS83LogDepthSortingTheorem.aksNet n` proves the paper's true `O(n log n)` bound
`xc(Π_n) ≤ aksDepthConst * n * (Nat.log 2 n + 1)` for all `n ≥ 2`. -/
theorem frt12_sec3_permutahedron_aks_xc (n : ℕ) (hn : 2 ≤ n) :
    xc (permutahedronRep n hn) ≤ aksDepthConst * n * (Nat.log 2 n + 1) := by
  have h1 := (frt12_sec3_permutahedron_sorting_net_xc n hn (aksNet n) (aksNet_isSortingNet n)).2
  have h2 := aksNet_two_mul_size_le (n := n) (by omega)
  exact h1.trans h2

/-- Concrete small-`n` permutahedron upper bounds via `AKS83LogDepthSortingTheorem.sortNet4`
(`5` comparators) and `sortNet8` (`19` comparators): `xc(Π_4) ≤ 10` and `xc(Π_8) ≤ 38`. -/
theorem frt12_sec3_permutahedron_n4_n8_witnesses :
    xc (permutahedronRep 4 (by omega)) ≤ 10 ∧
    xc (permutahedronRep 8 (by omega)) ≤ 38 := by
  constructor
  · have h := (frt12_sec3_permutahedron_sorting_net_xc 4 (by omega) sortNet4 sortNet4_isSortingNet).2
    rw [sortNet4_depth_size.2] at h
    exact h
  · have h := (frt12_sec3_permutahedron_sorting_net_xc 8 (by omega) sortNet8 sortNet8_isSortingNet).2
    rw [sortNet8_depth_size.2] at h
    exact h

end PNP.FRT12YannakakisAndRegularFoldCore
