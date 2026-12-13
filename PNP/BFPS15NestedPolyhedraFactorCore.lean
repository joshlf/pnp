/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.LRSSDPExtendedFormulationLB
import PNP.RothvossMatchingPolytopeEFLBCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested Polyhedra, Approximate Extended Formulations, & Cut-Cone Reduction (`BFPS15`, §2)

This module formalizes Section 2 of Gábor Braun, Samuel Fiorini, Sebastian Pokutta, and David
Steurer, *"Approximation Limits of Linear Programs (Beyond Hierarchies)"*, *FOCS '12*, pp. 480–489
(`https://doi.org/10.1109/focs.2012.10`), *Mathematics of Operations Research* 40(3):756–772, 2015
(`https://doi.org/10.1287/moor.2014.0694`), `arXiv:1204.0957v3`
(`https://doi.org/10.48550/arXiv.1204.0957`):

1. **Nested Polyhedra, Slack Matrices, & Extended Formulations (`Section 1`):**
   - Formalizes V-representation inner polyhedra `InnerPolyhedron d n k` (`conv(V) + cone(R)`),
     H-representation outer polyhedra `OuterPolyhedron d m` (`Ax ≤ b`), recession cones
     `InRecCone`, boundedness `IsBoundedOuter`, affine hulls `InAffineHull`, nested pairs
     `NestedPolyhedra P Q`, block slack matrices `slackMat P Q = [S_vertex | S_ray]`, and
     equality-form extended formulations `ExtendedFormulation d r` (`Ex + Fy = g, y ≥ 0`) with
     nested extension complexity `nestedXC P Q`.
   - Connects directly to `PNP.ConicalJuntaAndNonnegRankCore.{HasNonnegRank, nonnegRank}`,
     `PNP.LRSSDPExtendedFormulationLB.NonnegFactorization`, and
     `PNP.RothvossMatchingPolytopeEFLBCore.{PolyhedralEF, polytopeSlackMat}`.
2. **`Theorem 1` (Nested Polyhedra Factorization) & `[BFPS15-E1]` Refutation + Repair (`Section 2`):**
   - Discharges both ray lifting (`ef_ray_lifting`) and Farkas derivation (`ef_farkas_derive`)
     strictly via `PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy` (zero black boxes).
   - Proves the unconditional sandwich `nonnegRank (slackMat P Q) - 1 ≤ nestedXC P Q` and
     `nestedXC P Q ≤ nonnegRank (slackMat P Q)` (`bfps15_theorem1_sandwich`), plus the exact
     affine-hull degeneracy characterization (`bfps15_theorem1_zero_iff_aff_subset`).
   - Refutes the paper's second clause (`[BFPS15-E1]`, `bfps15_e1_unbounded_counterexample`):
     explicit 2D pair `P = conv({(0,0), (1,0)})`, `Q = {x₂ ≤ 0, -x₂ ≤ 0, -x₁ ≤ 0, 0·x ≤ 1}`
     where `aff(P) ⊄ Q` and `rec(Q) = ℝ_{≥ 0} × {0}` is not full-dimensional, yet
     `nestedXC P Q = 1 < 2 = nonnegRank (slackMat P Q)`.
   - Proves the repaired sharp equality `nestedXC P Q = nonnegRank (slackMat P Q)` whenever `Q` is
     bounded and `P` has two distinct vertices (`bfps15_theorem1_bounded_eq`).
3. **`Theorem 2` (Linear Encodings & `ρ`-Approximate Extended Formulations, `Section 3`):**
   - Formalizes maximization and minimization linear encodings, outer polyhedron dilation `ρ Q`,
     exact slack-matrix shift formulas `S^{P, ρQ}_vertex = S^{P,Q}_vertex + (ρ - 1) b`, and
     `bfps15_theorem2_approx_ef_max` / `bfps15_theorem2_approx_ef_min`.
4. **`Proposition 3` Structural Reduction (`CUT(n) → CUT-CONE(n) ↔ COR-CONE(n - 1) → UDISJ`, `Section 4`):**
   - Formalizes `CUT(n)`, `CUT-CONE(n)`, `COR(n)`, and `COR-CONE(n)` via the exact covariance
     bijection in `PNP.LRSSDPExtendedFormulationLB.{cut_eq_corr_covariance, corr_eq_cut_anchored}`.
   - Proves that homogenizing any size-`r` `ρ`-approximate EF of `CUT(m + 2)` yields a size-`(r+1)`
     exact EF of `CUT-CONE(m + 2)`, transfers it linearly to `COR-CONE(m + 1)`, and embeds the
     squared unique-disjointness slack matrix `udisjSqMat m a b = (1 - aᵀ b)²` into a nonnegative
     rank-`(r + 1)` factorization (`bfps15_prop3_cut_approx_ef_yields_udisjSq_nonnegRank`).
-/

set_option autoImplicit false

namespace PNP.BFPS15NestedPolyhedraFactorCore

open scoped BigOperators
open PNP.ConicalJuntaAndNonnegRankCore (vecDot InCone inCone_iff_exists_fin_weights
  farkas_cone_dichotomy HasNonnegRank nonnegRank nonnegRank_spec nonnegRank_le_of_hasNonnegRank
  hasNonnegRank_submatrix hasNonnegRank_mono hasNonnegRank_add listSum listAt)
open PNP.LRSSDPExtendedFormulationLB (corrPolytopeVertex cutPolytopeVertex cut_eq_corr_covariance
  anchorAssignment corr_eq_cut_anchored NonnegFactorization)

/-! ## Section 1: Nested Polyhedra, Slack Matrices, & Extended Formulations -/

section PolyhedraDefs

-- Helper linearity lemmas for `vecDot` over `ℝ`.
private theorem vecDot_add_right {d : Nat} (a x y : Fin d → ℝ) :
    vecDot a (fun p => x p + y p) = vecDot a x + vecDot a y := by
  unfold vecDot
  simp_rw [mul_add, Finset.sum_add_distrib]

private theorem vecDot_smul_right {d : Nat} (a x : Fin d → ℝ) (c : ℝ) :
    vecDot a (fun p => c * x p) = c * vecDot a x := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private theorem vecDot_sum_right {d : Nat} {ι : Type*} [Fintype ι]
    (a : Fin d → ℝ) (w : ι → ℝ) (v : ι → Fin d → ℝ) :
    vecDot a (fun p => ∑ i : ι, w i * v i p) = ∑ i : ι, w i * vecDot a (v i) := by
  unfold vecDot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

private theorem sum_add_scale_mul {m : Nat} (u v f : Fin m → ℝ) (mu : ℝ) :
    (∑ s : Fin m, (u s + mu * v s) * f s) =
      (∑ s : Fin m, u s * f s) + mu * (∑ s : Fin m, v s * f s) := by
  have hp : ∀ s, (u s + mu * v s) * f s = u s * f s + mu * (v s * f s) := fun s => by ring
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem vecDot_neg_left {d : Nat} (a x : Fin d → ℝ) :
    vecDot (fun p => -a p) x = -vecDot a x := by
  unfold vecDot
  simp

private theorem sum_vecDot_left {d m : Nat} (w : Fin m → ℝ) (M : Fin m → Fin d → ℝ)
    (x : Fin d → ℝ) :
    (∑ s : Fin m, w s * vecDot (M s) x) = ∑ p : Fin d, (∑ s : Fin m, w s * M s p) * x p := by
  unfold vecDot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Inner V-representation of a polyhedron `P = conv({v_j}) + cone({r_l}) ⊆ ℝ^d`. -/
structure InnerPolyhedron (d n k : Nat) where
  -- Finite family of generating vertices `v_0, ..., v_{n-1} ∈ ℝ^d`.
  verts : Fin n → Fin d → ℝ
  -- Finite family of generating rays `r_0, ..., r_{k-1} ∈ ℝ^d`.
  rays : Fin k → Fin d → ℝ

/-- Outer H-representation of a polyhedron `Q = {x ∈ ℝ^d | ∀ i, ⟨A i, x⟩ ≤ b i}`. -/
structure OuterPolyhedron (d m : Nat) where
  -- Row vectors `A_0, ..., A_{m-1} ∈ ℝ^d` of the linear inequalities.
  A : Fin m → Fin d → ℝ
  -- Right-hand-side vector `b ∈ ℝ^m`.
  b : Fin m → ℝ

/-- Membership in the inner polyhedron `P = conv(V) + cone(R)`: `x = ∑ α_j v_j + ∑ β_l r_l`
with `α_j ≥ 0`, `∑ α_j = 1`, and `β_l ≥ 0`. -/
def InInnerPolyhedron {d n k : Nat} (P : InnerPolyhedron d n k) (x : Fin d → ℝ) : Prop :=
  ∃ (α : Fin n → ℝ) (β : Fin k → ℝ),
    (∀ j, 0 ≤ α j) ∧ (∑ j : Fin n, α j = 1) ∧ (∀ l, 0 ≤ β l) ∧
    ∀ p : Fin d, x p = (∑ j : Fin n, α j * P.verts j p) + (∑ l : Fin k, β l * P.rays l p)

/-- Membership in the affine hull `aff(P)` of `P = conv(V) + cone(R)`: affine combinations of
vertices plus arbitrary linear combinations of rays. -/
def InAffineHull {d n k : Nat} (P : InnerPolyhedron d n k) (x : Fin d → ℝ) : Prop :=
  ∃ (α : Fin n → ℝ) (β : Fin k → ℝ),
    (∑ j : Fin n, α j = 1) ∧
    ∀ p : Fin d, x p = (∑ j : Fin n, α j * P.verts j p) + (∑ l : Fin k, β l * P.rays l p)

/-- Membership in the outer polyhedron `Q = {x | ∀ i, ⟨A i, x⟩ ≤ b i}`. -/
def InOuterPolyhedron {d m : Nat} (Q : OuterPolyhedron d m) (x : Fin d → ℝ) : Prop :=
  ∀ i : Fin m, vecDot (Q.A i) x ≤ Q.b i

/-- Membership in the recession cone `rec(Q) = {v | ∀ i, ⟨A i, v⟩ ≤ 0}` of `Q`. -/
def InRecCone {d m : Nat} (Q : OuterPolyhedron d m) (v : Fin d → ℝ) : Prop :=
  ∀ i : Fin m, vecDot (Q.A i) v ≤ 0

/-- Boundedness of an outer polyhedron `Q`: every `x ∈ Q` lies in `[-B, B]^d`. -/
def IsBoundedOuter {d m : Nat} (Q : OuterPolyhedron d m) : Prop :=
  ∃ B : ℝ, ∀ x : Fin d → ℝ, InOuterPolyhedron Q x → ∀ p : Fin d, |x p| ≤ B

/-- Every vertex of `P` belongs to `InInnerPolyhedron P`. -/
theorem vert_mem_inInner {d n k : Nat} (P : InnerPolyhedron d n k)
    (j : Fin n) : InInnerPolyhedron P (P.verts j) := by
  refine ⟨fun j' => if j' = j then 1 else 0, fun _ => 0, ?_, ?_, fun _ => le_rfl, fun p => ?_⟩
  · intro j'; dsimp only; split_ifs <;> norm_num
  · simp
  · simp

/-- Every vertex plus any nonnegative multiple of a ray belongs to `InInnerPolyhedron P`. -/
theorem vert_add_ray_mem_inInner {d n k : Nat}
    (P : InnerPolyhedron d n k) (j : Fin n) (l : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    InInnerPolyhedron P (fun p => P.verts j p + t * P.rays l p) := by
  refine ⟨fun j' => if j' = j then 1 else 0, fun l' => if l' = l then t else 0, ?_, ?_, ?_, ?_⟩
  · intro j'; dsimp only; split_ifs <;> norm_num
  · simp
  · intro l'; dsimp only; split_ifs <;> [exact ht; exact le_rfl]
  · intro p
    have h1 : (∑ j' : Fin n, (if j' = j then (1 : ℝ) else 0) * P.verts j' p) = P.verts j p := by
      simp
    have h2 : (∑ l' : Fin k, (if l' = l then t else 0) * P.rays l' p) = t * P.rays l p := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro l' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [h1, h2]

/-- Every point of `InInnerPolyhedron P` belongs to `InAffineHull P`. -/
theorem inInner_subset_inAffineHull {d n k : Nat} {P : InnerPolyhedron d n k} {x : Fin d → ℝ}
    (hx : InInnerPolyhedron P x) : InAffineHull P x := by
  rcases hx with ⟨α, β, _, hsum, _, hx_eq⟩
  exact ⟨α, β, hsum, hx_eq⟩

/-- Nested polyhedron predicate `P ⊆ Q` recorded directly on the inner generators `(V, R)`. -/
structure NestedPolyhedra {d n k m : Nat}
    (P : InnerPolyhedron d n k) (Q : OuterPolyhedron d m) : Prop where
  -- Every vertex of `P` satisfies every inequality of `Q`.
  vert_mem : ∀ j : Fin n, InOuterPolyhedron Q (P.verts j)
  -- Every ray of `P` belongs to the recession cone of `Q`.
  ray_mem : ∀ l : Fin k, InRecCone Q (P.rays l)

/-- Generator inclusion `NestedPolyhedra P Q` implies full point inclusion `P ⊆ Q`. -/
theorem NestedPolyhedra.subset {d n k m : Nat} {P : InnerPolyhedron d n k}
    {Q : OuterPolyhedron d m} (hPQ : NestedPolyhedra P Q) {x : Fin d → ℝ}
    (hx : InInnerPolyhedron P x) : InOuterPolyhedron Q x := by
  rcases hx with ⟨α, β, hα, hsum, hβ, hx_eq⟩
  intro i
  have hxeq : x = fun p => (∑ j : Fin n, α j * P.verts j p) + (∑ l : Fin k, β l * P.rays l p) :=
    funext hx_eq
  rw [hxeq, vecDot_add_right, vecDot_sum_right, vecDot_sum_right]
  have hv : ∑ j : Fin n, α j * vecDot (Q.A i) (P.verts j) ≤ Q.b i := by
    calc ∑ j : Fin n, α j * vecDot (Q.A i) (P.verts j)
        ≤ ∑ j : Fin n, α j * Q.b i :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hPQ.vert_mem j i) (hα j)
      _ = (∑ j : Fin n, α j) * Q.b i := (Finset.sum_mul _ _ _).symm
      _ = Q.b i := by rw [hsum, one_mul]
  have hr : ∑ l : Fin k, β l * vecDot (Q.A i) (P.rays l) ≤ 0 :=
    Finset.sum_nonpos fun l _ => mul_nonpos_of_nonneg_of_nonpos (hβ l) (hPQ.ray_mem l i)
  linarith

/-- Block slack matrix `S^{P, Q} = [S_vertex | S_ray]` of a nested pair `(P, Q)` over `ℝ`,
with `S(i, inl j) = b_i - ⟨A_i, v_j⟩` and `S(i, inr l) = -⟨A_i, r_l⟩`. -/
def slackMat {d n k m : Nat} (P : InnerPolyhedron d n k) (Q : OuterPolyhedron d m) :
    Matrix (Fin m) (Fin n ⊕ Fin k) ℝ :=
  Matrix.of fun i col =>
    match col with
    | Sum.inl j => Q.b i - vecDot (Q.A i) (P.verts j)
    | Sum.inr l => -vecDot (Q.A i) (P.rays l)

/-- Every entry of `slackMat P Q` is nonnegative when `NestedPolyhedra P Q`. -/
theorem slackMat_nonneg {d n k m : Nat} {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (hPQ : NestedPolyhedra P Q) (i : Fin m) (col : Fin n ⊕ Fin k) :
    0 ≤ slackMat P Q i col := by
  cases col with
  | inl j => simp only [slackMat, Matrix.of_apply, sub_nonneg]; exact hPQ.vert_mem j i
  | inr l => simp only [slackMat, Matrix.of_apply, neg_nonneg]; exact hPQ.ray_mem l i

/-- Size-`r` equality-form extended formulation `E x + F y = g, y ≥ 0` in `ℝ^d` with `r`
nonnegative auxiliary variables and `q` linear equality constraints. -/
structure ExtendedFormulation (d r : Nat) where
  -- Number of linear equality constraints `q`.
  q : Nat
  -- Coefficient matrix `E` on original variables `x ∈ ℝ^d`.
  E : Fin q → Fin d → ℝ
  -- Coefficient matrix `F` on nonnegative auxiliary variables `y ∈ ℝ^r`.
  F : Fin q → Fin r → ℝ
  -- Right-hand-side vector `g ∈ ℝ^q`.
  g : Fin q → ℝ

/-- Orthogonal projection `K = {x ∈ ℝ^d | ∃ y ≥ 0, E x + F y = g}` of an extended formulation. -/
def EFProj {d r : Nat} (K : ExtendedFormulation d r) (x : Fin d → ℝ) : Prop :=
  ∃ y : Fin r → ℝ, (∀ t : Fin r, 0 ≤ y t) ∧
    ∀ s : Fin K.q, vecDot (K.E s) x + vecDot (K.F s) y = K.g s

/-- Existence of a size-`r` extended formulation `K` sandwiched between `P` and `Q`
(`P ⊆ K ⊆ Q`). -/
def HasNestedEF {d n k m : Nat} (P : InnerPolyhedron d n k) (Q : OuterPolyhedron d m)
    (r : Nat) : Prop :=
  ∃ K : ExtendedFormulation d r,
    (∀ x, InInnerPolyhedron P x → EFProj K x) ∧
    (∀ x, EFProj K x → InOuterPolyhedron Q x)

/-- Nested extension complexity `xc(P, Q) := inf {r | HasNestedEF P Q r}`. -/
noncomputable def nestedXC {d n k m : Nat} (P : InnerPolyhedron d n k)
    (Q : OuterPolyhedron d m) : Nat :=
  sInf { r : Nat | HasNestedEF P Q r }

/-- Monotonicity of `HasNestedEF`: padding an extended formulation with unused nonnegative
variables preserves `P ⊆ K ⊆ Q`. -/
theorem hasNestedEF_mono {d n k m r₁ r₂ : Nat} {P : InnerPolyhedron d n k}
    {Q : OuterPolyhedron d m} (hle : r₁ ≤ r₂) (h : HasNestedEF P Q r₁) :
    HasNestedEF P Q r₂ := by
  rcases h with ⟨K, hPK, hKQ⟩
  let K' : ExtendedFormulation d r₂ :=
    ⟨K.q, K.E, fun s t => if ht : t.val < r₁ then K.F s ⟨t.val, ht⟩ else 0, K.g⟩
  have hpad : ∀ (s : Fin K.q) (y : Fin r₂ → ℝ),
      vecDot (K'.F s) y = vecDot (K.F s) (fun t => y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩) := by
    intro s y; unfold vecDot
    let term : Nat → ℝ := fun idx =>
      if hidx : idx < r₁ then K.F s ⟨idx, hidx⟩ * y ⟨idx, Nat.lt_of_lt_of_le hidx hle⟩ else 0
    have hL : (∑ t : Fin r₂, K'.F s t * y t) = ∑ idx ∈ Finset.range r₂, term idx := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ => by dsimp only [K', term]; split_ifs <;> [rfl; ring]
    have hR : (∑ t : Fin r₁, K.F s t * y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩) =
        ∑ idx ∈ Finset.range r₁, term idx := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ => by simp [term, t.isLt]
    rw [hL, hR]
    exact (Finset.sum_subset (Finset.range_mono hle) fun idx _ hnot => by
      simp [term, Finset.mem_range.not.mp hnot]).symm
  refine ⟨K', fun x hx => ?_, fun x ⟨y, hy, heq⟩ => hKQ x ⟨fun t => y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩,
    fun t => hy _, fun s => by rw [← heq s, hpad s y]⟩⟩
  rcases hPK x hx with ⟨y, hy, heq⟩
  refine ⟨fun t => if ht : t.val < r₁ then y ⟨t.val, ht⟩ else 0,
    fun t => by dsimp only; split_ifs with ht; exact hy ⟨t.val, ht⟩; exact le_rfl, fun s => ?_⟩
  rw [hpad s]
  simpa [K'] using heq s

/-- Bridge from `RothvossMatchingPolytopeEFLBCore.PolyhedralEF` to `HasNonnegRank` on vertex
slack matrices: every rank-`r` `PolyhedralEF` yields `HasNonnegRank` of `slackMat`. -/
theorem rothvoss_polyhedralEF_to_hasNonnegRank {d R C r : Nat}
    {a : Fin R → Fin d → ℝ} {b : Fin R → ℝ} {verts : Fin C → Fin d → ℝ}
    (E : PNP.RothvossMatchingPolytopeEFLBCore.PolyhedralEF a b verts r) :
    HasNonnegRank (slackMat ⟨verts, Fin.elim0⟩ ⟨a, b⟩) r := by
  let nf := PNP.RothvossMatchingPolytopeEFLBCore.polyhedralEF_yields_nonnegMatFactor E
  refine ⟨fun t i => nf.u i t,
    fun t col => match col with | Sum.inl j => nf.v j t | Sum.inr l => Fin.elim0 l,
    fun t i => nf.u_nonneg i t,
    fun t col => match col with | Sum.inl j => nf.v_nonneg j t | Sum.inr l => Fin.elim0 l, ?_⟩
  ext i col
  cases col with
  | inl j =>
      simp only [slackMat, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
      simpa [PNP.RothvossMatchingPolytopeEFLBCore.polytopeSlackMat, vecDot] using nf.factor i j
  | inr l => exact Fin.elim0 l

/-- Equivalence between `LRSSDPExtendedFormulationLB.NonnegFactorization` and
`ConicalJuntaAndNonnegRankCore.HasNonnegRank` on finite `Fin r × Fin c` matrices. -/
theorem nonnegFactorization_iff_hasNonnegRank {r c k : Nat} (M : Fin r → Fin c → ℝ) :
    Nonempty (NonnegFactorization M k) ↔ HasNonnegRank (Matrix.of M) k := by
  constructor
  · rintro ⟨F⟩
    refine ⟨fun t i => F.u i t, fun t j => F.v j t, fun t i => F.u_nonneg i t,
      fun t j => F.v_nonneg j t, ?_⟩
    ext i j
    simpa [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] using F.factor i j
  · rintro ⟨u, v, hu, hv, hM⟩
    refine ⟨⟨fun i t => u t i, fun j t => v t j, fun i t => hu t i, fun j t => hv t j,
      fun i j => ?_⟩⟩
    simpa [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] using
      congrFun (congrFun hM i) j

end PolyhedraDefs

/-! ## Section 2: `Theorem 1` (Nested Polyhedra Factorization) & `[BFPS15-E1]` Refutation + Repair -/

section Theorem1AndE1

-- Helper: rewrite `listSum (List.finRange m)` as a `Finset.univ.sum` over `Fin m`.
private theorem listSum_finRange_eq_sum {α : Type} [AddCommMonoid α] (m : Nat) (f : Fin m → α) :
    listSum (List.finRange m) f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [listSum]
  | succ m ih =>
      rw [List.finRange_succ, Fin.sum_univ_succ]
      simp only [listSum, List.foldr_cons, List.foldr_map]
      congr 1
      exact ih (fun i => f i.succ)

-- Helper: unpack `InCone ℝ L b` into explicit nonnegative coefficients over `Fin L.length`.
private theorem inCone_exists_fin_sum {N : Nat} (L : List (Fin N → ℝ)) (b : Fin N → ℝ)
    (h : InCone ℝ L b) :
    ∃ cs : Fin L.length → ℝ, (∀ i, 0 ≤ cs i) ∧
      ∀ k : Fin N, ∑ i : Fin L.length, cs i * (listAt L i) k = b k := by
  rw [inCone_iff_exists_fin_weights] at h
  obtain ⟨cs, hcs, hsum⟩ := h
  refine ⟨cs, hcs, fun k => ?_⟩
  have h1 := congrFun hsum k
  rw [listSum_finRange_eq_sum] at h1
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1

/-- **Ray Lifting via Farkas Dichotomy (`ef_ray_lifting`):**
If `v₀ + t • r_vec ∈ K` for all `t ≥ 0` in an equality-form EF `E x + F y = g, y ≥ 0`, then
`r_vec` lifts to a ray `(r_vec, z)` of the lifted polyhedron (`E r_vec + F z = 0, z ≥ 0`). -/
theorem ef_ray_lifting {d r : Nat} (K : ExtendedFormulation d r)
    (v₀ r_vec : Fin d → ℝ)
    (hray : ∀ t : ℝ, 0 ≤ t → EFProj K (fun p => v₀ p + t * r_vec p)) :
    ∃ z : Fin r → ℝ, (∀ t : Fin r, 0 ≤ z t) ∧
      ∀ s : Fin K.q, vecDot (K.E s) r_vec + vecDot (K.F s) z = 0 := by
  let W : List (Fin K.q → ℝ) := (List.finRange r).map fun t s => -K.F s t
  let b : Fin K.q → ℝ := fun s => vecDot (K.E s) r_vec
  have hcone : InCone ℝ W b := by
    rw [farkas_cone_dichotomy]
    rintro ⟨ψ, hW, hpos⟩
    have hF : ∀ t : Fin r, 0 ≤ ∑ s : Fin K.q, K.F s t * ψ s := by
      intro t
      have hmem : (fun s => -K.F s t) ∈ W := List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
      have hle := hW _ hmem
      rw [vecDot_neg_left] at hle
      unfold vecDot at hle
      linarith
    have hEr_pos : 0 < ∑ s : Fin K.q, vecDot (K.E s) r_vec * ψ s := hpos
    let C : ℝ := (∑ s : Fin K.q, K.g s * ψ s) - (∑ s : Fin K.q, vecDot (K.E s) v₀ * ψ s)
    let lam : ℝ := max 0 (C / (∑ s : Fin K.q, vecDot (K.E s) r_vec * ψ s)) + 1
    have hlam_nn : 0 ≤ lam := by positivity
    obtain ⟨y, hy, heq⟩ := hray lam hlam_nn
    have hcomb : (∑ s : Fin K.q, vecDot (K.E s) v₀ * ψ s) +
        lam * (∑ s : Fin K.q, vecDot (K.E s) r_vec * ψ s) +
        (∑ t : Fin r, y t * (∑ s : Fin K.q, K.F s t * ψ s)) =
        ∑ s : Fin K.q, K.g s * ψ s := by
      have h1 : ∑ s : Fin K.q, (vecDot (K.E s) (fun p => v₀ p + lam * r_vec p) +
          vecDot (K.F s) y) * ψ s = ∑ s : Fin K.q, K.g s * ψ s :=
        Finset.sum_congr rfl fun s _ => by rw [heq s]
      rw [← h1]
      simp_rw [vecDot_add_right, vecDot_smul_right, add_mul, Finset.sum_add_distrib]
      congr 1
      · congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      · unfold vecDot; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    have hFy_nn : 0 ≤ ∑ t : Fin r, y t * (∑ s : Fin K.q, K.F s t * ψ s) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hy t) (hF t)
    have hgt : C < lam * (∑ s : Fin K.q, vecDot (K.E s) r_vec * ψ s) := by
      have h1 : C / (∑ s : Fin K.q, vecDot (K.E s) r_vec * ψ s) < lam := by
        dsimp only [lam]
        linarith [le_max_right (0 : ℝ) (C / (∑ s : Fin K.q, vecDot (K.E s) r_vec * ψ s))]
      have h2 := mul_lt_mul_of_pos_right h1 hEr_pos
      rwa [div_mul_cancel₀ _ hEr_pos.ne'] at h2
    dsimp only [C] at hgt
    linarith
  obtain ⟨cs, hcs, hsum⟩ := inCone_exists_fin_sum W b hcone
  have hlen : W.length = r := by simp [W]
  let z : Fin r → ℝ := fun t => cs ⟨t.val, hlen.symm ▸ t.isLt⟩
  refine ⟨z, fun t => hcs _, fun s => ?_⟩
  have hs := hsum s
  have hrew : (∑ i : Fin W.length, cs i * (listAt W i) s) = -vecDot (K.F s) z := by
    let e : Fin r ≃ Fin W.length := finCongr hlen.symm
    rw [← Equiv.sum_comp e]
    unfold vecDot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hget : (listAt W (e t)) s = -K.F s t := by
      dsimp only [listAt, W, e, finCongr]; simp
    have hcs_eq : cs (e t) = z t := rfl
    rw [hget, hcs_eq]; ring
  rw [hrew] at hs
  dsimp only [b] at hs
  linarith

/-- **Farkas Derivation of a Valid Inequality from an Extended Formulation (`ef_farkas_derive`):**
If `K` (`E x + F y = g, y ≥ 0`) is nonempty and every `x ∈ K` satisfies `⟨a, x⟩ ≤ rhs`, then
there exist multipliers `u : Fin K.q → ℝ` and slack shift `c ≥ 0` such that `uᵀ E = a`,
`uᵀ F ≥ 0`, and `uᵀ g + c = rhs`. -/
theorem ef_farkas_derive {d r : Nat} (K : ExtendedFormulation d r)
    (x₀ : Fin d → ℝ) (hx₀ : EFProj K x₀)
    (a : Fin d → ℝ) (rhs : ℝ)
    (hvalid : ∀ x : Fin d → ℝ, EFProj K x → vecDot a x ≤ rhs) :
    ∃ (u : Fin K.q → ℝ) (c : ℝ), 0 ≤ c ∧
      (∀ p : Fin d, ∑ s : Fin K.q, u s * K.E s p = a p) ∧
      (∀ t : Fin r, 0 ≤ ∑ s : Fin K.q, u s * K.F s t) ∧
      (∑ s : Fin K.q, u s * K.g s) + c = rhs := by
  let N : Nat := d + r + 1
  let rowPos : Fin K.q → Fin N → ℝ := fun s idx =>
    if h1 : idx.val < d then K.E s ⟨idx.val, h1⟩
    else if h2 : idx.val < d + r then K.F s ⟨idx.val - d, by omega⟩
    else -K.g s
  let rowNeg : Fin K.q → Fin N → ℝ := fun s idx => -rowPos s idx
  let negY : Fin r → Fin N → ℝ := fun t idx => if idx.val = d + t.val then -1 else 0
  let negTau : Fin N → ℝ := fun idx => if idx.val = d + r then -1 else 0
  let target : Fin N → ℝ := fun idx =>
    if h1 : idx.val < d then a ⟨idx.val, h1⟩
    else if idx.val < d + r then 0
    else -rhs
  let W : List (Fin N → ℝ) :=
    (List.finRange K.q).map rowPos ++
    (List.finRange K.q).map rowNeg ++
    (List.finRange r).map negY ++ [negTau]
  have hcone : InCone ℝ W target := by
    rw [farkas_cone_dichotomy]
    rintro ⟨ψ, hW, hpos⟩
    let x : Fin d → ℝ := fun p => ψ ⟨p.val, by omega⟩
    let y : Fin r → ℝ := fun t => ψ ⟨d + t.val, by omega⟩
    let tau : ℝ := ψ ⟨d + r, by omega⟩
    have hsplit : ∀ v : Fin N → ℝ, vecDot v ψ =
        (∑ p : Fin d, v ⟨p.val, by omega⟩ * x p) +
        (∑ t : Fin r, v ⟨d + t.val, by omega⟩ * y t) +
        v ⟨d + r, by omega⟩ * tau := fun v => by
      unfold vecDot; rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]; rfl
    have heq_row : ∀ s : Fin K.q, vecDot (K.E s) x + vecDot (K.F s) y = tau * K.g s := by
      intro s
      have h1 : rowPos s ∈ W := List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)))
      have h2 : rowNeg s ∈ W := List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)))
      have hle1 := hW _ h1
      have hle2 := hW _ h2
      have hneg_dot : vecDot (rowNeg s) ψ = -vecDot (rowPos s) ψ := vecDot_neg_left _ _
      have hdot0 : vecDot (rowPos s) ψ = 0 := by linarith
      rw [hsplit (rowPos s)] at hdot0
      have hA : (∑ p : Fin d, rowPos s ⟨p.val, by omega⟩ * x p) = vecDot (K.E s) x := by
        unfold vecDot; refine Finset.sum_congr rfl fun p _ => by simp [rowPos, p.isLt]
      have hB : (∑ t : Fin r, rowPos s ⟨d + t.val, by omega⟩ * y t) = vecDot (K.F s) y := by
        unfold vecDot
        refine Finset.sum_congr rfl fun t _ => by
          have h1' : ¬ (d + t.val < d) := by omega
          have h2' : d + t.val < d + r := by omega
          simp [rowPos, h1', h2']
      have hC : rowPos s ⟨d + r, by omega⟩ * tau = -(tau * K.g s) := by
        have h1' : ¬ (d + r < d) := by omega
        simp [rowPos, h1']; ring
      rw [hA, hB, hC] at hdot0
      linarith
    have hy_nn : ∀ t : Fin r, 0 ≤ y t := by
      intro t
      have hmem : negY t ∈ W := List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩))
      have hle := hW _ hmem
      unfold vecDot at hle
      rw [Finset.sum_eq_single ⟨d + t.val, by omega⟩] at hle
      · simp only [negY, ↓reduceIte, neg_mul, one_mul, neg_nonpos] at hle; exact hle
      · intro idx _ hne
        have hval : idx.val ≠ d + t.val := fun h => hne (Fin.ext h)
        simp [negY, hval]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htau_nn : 0 ≤ tau := by
      have hmem : negTau ∈ W := List.mem_append_right _ List.mem_cons_self
      have hle := hW _ hmem
      unfold vecDot at hle
      rw [Finset.sum_eq_single ⟨d + r, by omega⟩] at hle
      · simp only [negTau, ↓reduceIte, neg_mul, one_mul, neg_nonpos] at hle; exact hle
      · intro idx _ hne
        have hval : idx.val ≠ d + r := fun h => hne (Fin.ext h)
        simp [negTau, hval]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hgt : tau * rhs < vecDot a x := by
      rw [hsplit target] at hpos
      have hA : (∑ p : Fin d, target ⟨p.val, by omega⟩ * x p) = vecDot a x := by
        unfold vecDot; refine Finset.sum_congr rfl fun p _ => by simp [target, p.isLt]
      have hB : (∑ t : Fin r, target ⟨d + t.val, by omega⟩ * y t) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have h1' : ¬ (d + t.val < d) := by omega
          have h2' : d + t.val < d + r := by omega
          simp [target, h1', h2']
      have hC : target ⟨d + r, by omega⟩ * tau = -(tau * rhs) := by
        have h1' : ¬ (d + r < d) := by omega
        simp [target, h1']; ring
      rw [hA, hB, hC] at hpos
      linarith
    rcases htau_nn.eq_or_lt with htau0 | htau_pos
    · have hax_pos : 0 < vecDot a x := by rw [← htau0, zero_mul] at hgt; exact hgt
      obtain ⟨y₀, hy₀, heq₀⟩ := hx₀
      let lam : ℝ := max 0 ((rhs - vecDot a x₀) / vecDot a x) + 1
      have hlam_nn : 0 ≤ lam := by positivity
      have hmemK : EFProj K (fun p => x₀ p + lam * x p) := by
        refine ⟨fun t => y₀ t + lam * y t,
          fun t => add_nonneg (hy₀ t) (mul_nonneg hlam_nn (hy_nn t)), fun s => ?_⟩
        rw [vecDot_add_right, vecDot_smul_right, vecDot_add_right, vecDot_smul_right]
        have hs0 := heq_row s
        rw [← htau0, zero_mul] at hs0
        nlinarith [heq₀ s]
      have hle := hvalid _ hmemK
      rw [vecDot_add_right, vecDot_smul_right] at hle
      have hgt' : rhs - vecDot a x₀ < lam * vecDot a x := by
        have h1 : (rhs - vecDot a x₀) / vecDot a x < lam := by
          dsimp only [lam]
          linarith [le_max_right (0 : ℝ) ((rhs - vecDot a x₀) / vecDot a x)]
        have h2 := mul_lt_mul_of_pos_right h1 hax_pos
        rwa [div_mul_cancel₀ _ hax_pos.ne'] at h2
      linarith
    · have hmemK : EFProj K (fun p => tau⁻¹ * x p) := by
        refine ⟨fun t => tau⁻¹ * y t, fun t => mul_nonneg (inv_nonneg.mpr htau_pos.le) (hy_nn t),
          fun s => ?_⟩
        rw [vecDot_smul_right, vecDot_smul_right, ← mul_add, heq_row s]
        field_simp [htau_pos.ne']
      have hle := hvalid _ hmemK
      rw [vecDot_smul_right] at hle
      have h2 := mul_le_mul_of_nonneg_left hle htau_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ htau_pos.ne', one_mul] at h2
      linarith
  have hsplit_cone : ∀ {v : Fin N → ℝ}, InCone ℝ W v →
      ∃ (u : Fin K.q → ℝ) (γ : Fin r → ℝ) (c : ℝ),
        (∀ t, 0 ≤ γ t) ∧ 0 ≤ c ∧
        ∀ idx : Fin N,
          v idx = (∑ s : Fin K.q, u s * rowPos s idx) +
            (∑ t : Fin r, γ t * negY t idx) + c * negTau idx := by
    intro v hv
    induction hv with
    | zero => refine ⟨0, 0, 0, fun _ => le_rfl, le_rfl, fun _ => by simp⟩
    | add _ _ ihx ihy =>
        obtain ⟨ux, γx, cx, hγx, hcx, hx⟩ := ihx
        obtain ⟨uy, γy, cy, hγy, hcy, hy⟩ := ihy
        refine ⟨ux + uy, γx + γy, cx + cy, fun t => add_nonneg (hγx t) (hγy t),
          add_nonneg hcx hcy, fun idx => ?_⟩
        simp only [Pi.add_apply, hx idx, hy idx, add_mul, Finset.sum_add_distrib]; ring
    | @smul_mem α w hα hw =>
        rcases List.mem_append.mp hw with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨s₀, _, rfl⟩ := List.mem_map.mp h1
              refine ⟨fun s => if s = s₀ then α else 0, 0, 0, fun _ => le_rfl, le_rfl,
                fun idx => by simp [Pi.smul_apply, smul_eq_mul]⟩
            · obtain ⟨s₀, _, rfl⟩ := List.mem_map.mp h2
              refine ⟨fun s => if s = s₀ then -α else 0, 0, 0, fun _ => le_rfl, le_rfl,
                fun idx => by simp [Pi.smul_apply, smul_eq_mul, rowNeg]⟩
          · obtain ⟨t₀, _, rfl⟩ := List.mem_map.mp h3
            refine ⟨0, fun t => if t = t₀ then α else 0, 0,
              fun t => by dsimp only; split_ifs <;> [exact hα; exact le_rfl], le_rfl,
              fun idx => by simp [Pi.smul_apply, smul_eq_mul]⟩
        · rcases List.mem_singleton.mp h4 with rfl
          refine ⟨0, 0, α, fun _ => le_rfl, hα, fun idx => by simp [Pi.smul_apply, smul_eq_mul]⟩
  obtain ⟨u, γ, c, hγ, hc, hrepr⟩ := hsplit_cone hcone
  refine ⟨u, c, hc, ?_, ?_, ?_⟩
  · intro p
    have h := hrepr ⟨p.val, by omega⟩
    have hL : target ⟨p.val, by omega⟩ = a p := by simp [target, p.isLt]
    have h1 : (∑ s : Fin K.q, u s * rowPos s ⟨p.val, by omega⟩) = ∑ s : Fin K.q, u s * K.E s p :=
      Finset.sum_congr rfl fun s _ => by simp [rowPos, p.isLt]
    have h2 : (∑ t : Fin r, γ t * negY t ⟨p.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hne : p.val ≠ d + t.val := by omega
        simp [negY, hne]
    have h3 : c * negTau ⟨p.val, by omega⟩ = 0 := by
      have hne : p.val ≠ d + r := by omega
      simp [negTau, hne]
    rw [hL, h1, h2, h3] at h; linarith
  · intro t
    have h := hrepr ⟨d + t.val, by omega⟩
    have h1' : ¬ (d + t.val < d) := by omega
    have h2' : d + t.val < d + r := by omega
    have hL : target ⟨d + t.val, by omega⟩ = 0 := by simp [target, h1', h2']
    have h1 : (∑ s : Fin K.q, u s * rowPos s ⟨d + t.val, by omega⟩) =
        ∑ s : Fin K.q, u s * K.F s t :=
      Finset.sum_congr rfl fun s _ => by simp [rowPos, h1', h2']
    have h2 : (∑ t' : Fin r, γ t' * negY t' ⟨d + t.val, by omega⟩) = -γ t := by
      rw [Finset.sum_eq_single t]
      · simp [negY]
      · intro t' _ hne; have hval : t.val ≠ t'.val := fun heq => hne (Fin.ext heq.symm); simp [negY, hval]
      · intro hnot; exact absurd (Finset.mem_univ t) hnot
    have h3 : c * negTau ⟨d + t.val, by omega⟩ = 0 := by simp [negTau, ne_of_lt t.isLt]
    rw [hL, h1, h2, h3] at h; linarith [hγ t]
  · have h := hrepr ⟨d + r, by omega⟩
    have h1' : ¬ (d + r < d) := by omega
    have hL : target ⟨d + r, by omega⟩ = -rhs := by simp [target, h1']
    have h1 : (∑ s : Fin K.q, u s * rowPos s ⟨d + r, by omega⟩) = -(∑ s : Fin K.q, u s * K.g s) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by simp [rowPos, h1']
    have h2 : (∑ t : Fin r, γ t * negY t ⟨d + r, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun t _ => by simp [negY, ne_of_gt t.isLt]
    have h3 : c * negTau ⟨d + r, by omega⟩ = -c := by simp [negTau]
    rw [hL, h1, h2, h3] at h; linarith

/-- **Forward Direction of `Theorem 1` (`hasNestedEF_of_hasNonnegRank`):**
Every rank-`r` nonnegative factorization of `slackMat P Q` yields the explicit size-`r` extended
formulation `A x + T y = b, y ≥ 0` (`BFPS15` Eq. (1)) with `P ⊆ K ⊆ Q`. -/
theorem hasNestedEF_of_hasNonnegRank {d n k m r : Nat}
    {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (hfact : HasNonnegRank (slackMat P Q) r) : HasNestedEF P Q r := by
  obtain ⟨u, v, hu, hv, hM⟩ := hfact
  let K : ExtendedFormulation d r := ⟨m, Q.A, fun i t => u t i, Q.b⟩
  refine ⟨K, fun x hx => ?_, fun x ⟨y, hy, heq⟩ i => ?_⟩
  · rcases hx with ⟨α, β, hα, hsum, hβ, hx_eq⟩
    let y : Fin r → ℝ := fun t =>
      (∑ j : Fin n, α j * v t (Sum.inl j)) + (∑ l : Fin k, β l * v t (Sum.inr l))
    refine ⟨y, fun t => add_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (hα j) (hv t (Sum.inl j)))
      (Finset.sum_nonneg fun l _ => mul_nonneg (hβ l) (hv t (Sum.inr l))), fun i => ?_⟩
    have hxeq : x = fun p => (∑ j : Fin n, α j * P.verts j p) + (∑ l : Fin k, β l * P.rays l p) :=
      funext hx_eq
    have hdotE : vecDot (K.E i) x =
        (∑ j : Fin n, α j * vecDot (Q.A i) (P.verts j)) +
        (∑ l : Fin k, β l * vecDot (Q.A i) (P.rays l)) := by
      rw [show K.E i = Q.A i from rfl, hxeq, vecDot_add_right, vecDot_sum_right, vecDot_sum_right]
    have hdotF : vecDot (K.F i) y =
        (∑ j : Fin n, α j * slackMat P Q i (Sum.inl j)) +
        (∑ l : Fin k, β l * slackMat P Q i (Sum.inr l)) := by
      change vecDot (fun t => u t i) (fun t => (∑ j : Fin n, α j * v t (Sum.inl j)) +
        (∑ l : Fin k, β l * v t (Sum.inr l))) = _
      rw [vecDot_add_right, vecDot_sum_right, vecDot_sum_right]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have heq := congrFun (congrFun hM i) (Sum.inl j)
        simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at heq
        rw [heq]; rfl
      · refine Finset.sum_congr rfl fun l _ => ?_
        have heq := congrFun (congrFun hM i) (Sum.inr l)
        simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at heq
        rw [heq]; rfl
    rw [hdotE, hdotF]
    have hV : (∑ j : Fin n, α j * vecDot (Q.A i) (P.verts j)) +
        (∑ j : Fin n, α j * slackMat P Q i (Sum.inl j)) = Q.b i := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin n, α j * vecDot (Q.A i) (P.verts j) +
          α j * slackMat P Q i (Sum.inl j) = α j * Q.b i := fun j => by
        simp only [slackMat, Matrix.of_apply]; ring
      simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul]
    have hR : (∑ l : Fin k, β l * vecDot (Q.A i) (P.rays l)) +
        (∑ l : Fin k, β l * slackMat P Q i (Sum.inr l)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => by simp only [slackMat, Matrix.of_apply]; ring
    change _ = Q.b i
    linarith
  · have hFy_nn : 0 ≤ vecDot (K.F i) y :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hu t i) (hy t)
    linarith [heq i]

-- Helper: assemble a rank-`r` nonnegative factorization from zero-shift Farkas multipliers.
private theorem hasNonnegRank_of_zero_shift_farkas {d n k m r : Nat}
    {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (K : ExtendedFormulation d r)
    (W : Fin n → Fin r → ℝ) (hW_nn : ∀ j t, 0 ≤ W j t)
    (hW_eq : ∀ j s, vecDot (K.E s) (P.verts j) + vecDot (K.F s) (W j) = K.g s)
    (Z : Fin k → Fin r → ℝ) (hZ_nn : ∀ l t, 0 ≤ Z l t)
    (hZ_eq : ∀ l s, vecDot (K.E s) (P.rays l) + vecDot (K.F s) (Z l) = 0)
    (T : Fin m → Fin K.q → ℝ)
    (hTE : ∀ i p, ∑ s : Fin K.q, T i s * K.E s p = Q.A i p)
    (hTF : ∀ i t, 0 ≤ ∑ s : Fin K.q, T i s * K.F s t)
    (hTg : ∀ i, ∑ s : Fin K.q, T i s * K.g s = Q.b i) :
    HasNonnegRank (slackMat P Q) r := by
  refine ⟨fun t i => ∑ s : Fin K.q, T i s * K.F s t,
    fun t col => match col with | Sum.inl j => W j t | Sum.inr l => Z l t,
    fun t i => hTF i t,
    fun t col => match col with | Sum.inl j => hW_nn j t | Sum.inr l => hZ_nn l t, ?_⟩
  ext i col
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  cases col with
  | inl j =>
      rw [← sum_vecDot_left (T i) K.F (W j)]
      simp only [slackMat, Matrix.of_apply]
      have hEv : ∑ s : Fin K.q, T i s * vecDot (K.E s) (P.verts j) = vecDot (Q.A i) (P.verts j) := by
        rw [sum_vecDot_left]; unfold vecDot
        exact Finset.sum_congr rfl fun p _ => by rw [hTE i p]
      have hsum : (∑ s : Fin K.q, T i s * vecDot (K.E s) (P.verts j)) +
          (∑ s : Fin K.q, T i s * vecDot (K.F s) (W j)) = ∑ s : Fin K.q, T i s * K.g s := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [← mul_add, hW_eq j s]
      linarith [hTg i]
  | inr l =>
      rw [← sum_vecDot_left (T i) K.F (Z l)]
      simp only [slackMat, Matrix.of_apply]
      have hEr : ∑ s : Fin K.q, T i s * vecDot (K.E s) (P.rays l) = vecDot (Q.A i) (P.rays l) := by
        rw [sum_vecDot_left]; unfold vecDot
        exact Finset.sum_congr rfl fun p _ => by rw [hTE i p]
      have hsum : (∑ s : Fin K.q, T i s * vecDot (K.E s) (P.rays l)) +
          (∑ s : Fin K.q, T i s * vecDot (K.F s) (Z l)) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun s _ => by rw [← mul_add, hZ_eq l s, mul_zero]
      linarith

/-- **Reverse Direction of `Theorem 1` (`hasNonnegRank_succ_of_hasNestedEF`):**
For any nonempty inner polyhedron (`0 < n`), every size-`r` extended formulation `P ⊆ K ⊆ Q`
yields a rank-`(r + 1)` nonnegative factorization of `slackMat P Q`. -/
theorem hasNonnegRank_succ_of_hasNestedEF {d n k m r : Nat} (hn : 0 < n)
    {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (hEF : HasNestedEF P Q r) : HasNonnegRank (slackMat P Q) (r + 1) := by
  rcases hEF with ⟨K, hPK, hKQ⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have hv_mem : ∀ j : Fin n, EFProj K (P.verts j) := fun j => hPK _ (vert_mem_inInner P j)
  choose W hW_nn hW_eq using hv_mem
  have hr_lift : ∀ l : Fin k, ∃ z : Fin r → ℝ, (∀ t, 0 ≤ z t) ∧
      ∀ s : Fin K.q, vecDot (K.E s) (P.rays l) + vecDot (K.F s) z = 0 := fun l =>
    ef_ray_lifting K (P.verts j₀) (P.rays l) fun t ht =>
      hPK _ (vert_add_ray_mem_inInner P j₀ l ht)
  choose Z hZ_nn hZ_eq using hr_lift
  have hfark : ∀ i : Fin m, ∃ (u : Fin K.q → ℝ) (c : ℝ), 0 ≤ c ∧
      (∀ p : Fin d, ∑ s : Fin K.q, u s * K.E s p = Q.A i p) ∧
      (∀ t : Fin r, 0 ≤ ∑ s : Fin K.q, u s * K.F s t) ∧
      (∑ s : Fin K.q, u s * K.g s) + c = Q.b i := fun i =>
    ef_farkas_derive K (P.verts j₀) ⟨W j₀, hW_nn j₀, hW_eq j₀⟩ (Q.A i) (Q.b i)
      fun x hx => hKQ x hx i
  choose T c hc hTE hTF hTg using hfark
  let Q' : OuterPolyhedron d m := ⟨Q.A, fun i => Q.b i - c i⟩
  have hrk_r : HasNonnegRank (slackMat P Q') r :=
    hasNonnegRank_of_zero_shift_farkas K W hW_nn hW_eq Z hZ_nn hZ_eq T hTE hTF
      fun i => by dsimp only [Q']; linarith [hTg i]
  let M1 : Matrix (Fin m) (Fin n ⊕ Fin k) ℝ :=
    Matrix.of fun i col => match col with | Sum.inl _ => c i | Sum.inr _ => 0
  have hrk_1 : HasNonnegRank M1 1 :=
    ⟨fun _ => c, fun _ col => match col with | Sum.inl _ => 1 | Sum.inr _ => 0,
      fun _ => hc, fun _ col => by cases col <;> norm_num, by
        ext i col; simp only [M1, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Fin.sum_univ_one]; cases col <;> ring⟩
  have hsum_eq : slackMat P Q = slackMat P Q' + M1 := by
    ext i col; cases col <;> simp [slackMat, Q', M1]
    ring
  rw [hsum_eq]
  exact hasNonnegRank_add hrk_r hrk_1

/-- **Homogeneous Sharp Factorization (`hasNonnegRank_of_homog_EF`):**
When an EF `E x + F y = 0, y ≥ 0` (`g = 0`) is contained in a homogeneous cone `Q` (`b = 0`),
the slack shift `c` vanishes identically (`0 + c = 0`), yielding a rank-`r` (not `r + 1`)
nonnegative factorization of `slackMat P Q`. -/
theorem hasNonnegRank_of_homog_EF {d n k m r : Nat} (hn : 0 < n)
    {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (hb0 : ∀ i : Fin m, Q.b i = 0)
    (K : ExtendedFormulation d r) (hg0 : ∀ s : Fin K.q, K.g s = 0)
    (hPK : ∀ x, InInnerPolyhedron P x → EFProj K x)
    (hKQ : ∀ x, EFProj K x → InOuterPolyhedron Q x) :
    HasNonnegRank (slackMat P Q) r := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hv_mem : ∀ j : Fin n, EFProj K (P.verts j) := fun j => hPK _ (vert_mem_inInner P j)
  choose W hW_nn hW_eq using hv_mem
  have hr_lift : ∀ l : Fin k, ∃ z : Fin r → ℝ, (∀ t, 0 ≤ z t) ∧
      ∀ s : Fin K.q, vecDot (K.E s) (P.rays l) + vecDot (K.F s) z = 0 := fun l =>
    ef_ray_lifting K (P.verts j₀) (P.rays l) fun t ht =>
      hPK _ (vert_add_ray_mem_inInner P j₀ l ht)
  choose Z hZ_nn hZ_eq using hr_lift
  have hfark : ∀ i : Fin m, ∃ u : Fin K.q → ℝ,
      (∀ p : Fin d, ∑ s : Fin K.q, u s * K.E s p = Q.A i p) ∧
      (∀ t : Fin r, 0 ≤ ∑ s : Fin K.q, u s * K.F s t) ∧
      (∑ s : Fin K.q, u s * K.g s) = Q.b i := by
    intro i
    obtain ⟨u, c, _, huE, huF, _⟩ :=
      ef_farkas_derive K (P.verts j₀) ⟨W j₀, hW_nn j₀, hW_eq j₀⟩ (Q.A i) (Q.b i)
        fun x hx => hKQ x hx i
    refine ⟨u, huE, huF, ?_⟩
    simp [hg0, hb0]
  choose T hTE hTF hTg using hfark
  exact hasNonnegRank_of_zero_shift_farkas K W hW_nn hW_eq Z hZ_nn hZ_eq T hTE hTF hTg

/-- **`BFPS15` Theorem 1 (Unconditional Sandwich, `bfps15_theorem1_sandwich`):**
For every nonempty nested pair `P ⊆ Q` (`0 < n`), the nested extension complexity `xc(P, Q)`
satisfies `rank₊(S^{P, Q}) - 1 ≤ xc(P, Q) ≤ rank₊(S^{P, Q})`. -/
theorem bfps15_theorem1_sandwich {d n k m : Nat} (hn : 0 < n)
    {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (hPQ : NestedPolyhedra P Q) :
    nonnegRank (slackMat P Q) - 1 ≤ nestedXC P Q ∧
    nestedXC P Q ≤ nonnegRank (slackMat P Q) := by
  have hspec := nonnegRank_spec (slackMat P Q) (slackMat_nonneg hPQ)
  have hex_ef : ({r : Nat | HasNestedEF P Q r}).Nonempty :=
    ⟨nonnegRank (slackMat P Q), hasNestedEF_of_hasNonnegRank hspec.1⟩
  have hmem : HasNestedEF P Q (nestedXC P Q) := Nat.sInf_mem hex_ef
  have hle_rank : nonnegRank (slackMat P Q) ≤ nestedXC P Q + 1 :=
    nonnegRank_le_of_hasNonnegRank (hasNonnegRank_succ_of_hasNestedEF hn hmem)
  have hub : nestedXC P Q ≤ nonnegRank (slackMat P Q) :=
    Nat.sInf_le (hasNestedEF_of_hasNonnegRank hspec.1)
  exact ⟨by omega, hub⟩

/-- **Degenerate Case of `Theorem 1` (`bfps15_theorem1_zero_iff_aff_subset`):**
For a nonempty nested pair `P ⊆ Q`, `xc(P, Q) = 0` holds if and only if `aff(P) ⊆ Q`, and in
that case `rank₊(S^{P, Q}) ≤ 1`. -/
theorem bfps15_theorem1_zero_iff_aff_subset {d n k m : Nat} (hn : 0 < n)
    {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (hPQ : NestedPolyhedra P Q) :
    (HasNestedEF P Q 0 ↔ ∀ x, InAffineHull P x → InOuterPolyhedron Q x) ∧
    ((∀ x, InAffineHull P x → InOuterPolyhedron Q x) →
      nestedXC P Q = 0 ∧ nonnegRank (slackMat P Q) ≤ 1) := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hiff : HasNestedEF P Q 0 ↔ ∀ x, InAffineHull P x → InOuterPolyhedron Q x := by
    constructor
    · rintro ⟨K, hPK, hKQ⟩ x ⟨α, β, hsum, hx_eq⟩
      apply hKQ
      refine ⟨Fin.elim0, fun t => Fin.elim0 t, fun s => ?_⟩
      have hV : ∀ j : Fin n, vecDot (K.E s) (P.verts j) = K.g s := fun j => by
        obtain ⟨y, _, heq⟩ := hPK _ (vert_mem_inInner P j)
        have h0 : vecDot (K.F s) y = 0 := by simp [vecDot]
        linarith [heq s]
      have hR : ∀ l : Fin k, vecDot (K.E s) (P.rays l) = 0 := fun l => by
        obtain ⟨y, _, heq⟩ := hPK _ (vert_add_ray_mem_inInner P j₀ l (by norm_num : (0 : ℝ) ≤ 1))
        have h0 : vecDot (K.F s) y = 0 := by simp [vecDot]
        have hlin : vecDot (K.E s) (fun p => P.verts j₀ p + 1 * P.rays l p) =
            vecDot (K.E s) (P.verts j₀) + vecDot (K.E s) (P.rays l) := by
          rw [vecDot_add_right, vecDot_smul_right, one_mul]
        linarith [heq s, hV j₀]
      have hxeq : x = fun p => (∑ j : Fin n, α j * P.verts j p) + (∑ l : Fin k, β l * P.rays l p) :=
        funext hx_eq
      have hF0 : vecDot (K.F s) Fin.elim0 = 0 := by simp [vecDot]
      rw [hxeq, vecDot_add_right, vecDot_sum_right, vecDot_sum_right, hF0, add_zero]
      simp_rw [hV, hR, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, hsum, one_mul]
    · intro haff
      have hconst_v : ∀ i : Fin m, ∀ j : Fin n,
          vecDot (Q.A i) (P.verts j) = vecDot (Q.A i) (P.verts j₀) := by
        intro i j
        by_contra hne
        have hjj : j ≠ j₀ := fun h => hne (by rw [h])
        let diff : ℝ := vecDot (Q.A i) (P.verts j) - vecDot (Q.A i) (P.verts j₀)
        have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne
        let t : ℝ := (Q.b i - vecDot (Q.A i) (P.verts j₀) + 1) / diff
        let x : Fin d → ℝ := fun p => (1 - t) * P.verts j₀ p + t * P.verts j p
        have hx_aff : InAffineHull P x := by
          refine ⟨fun u => if u = j₀ then 1 - t else if u = j then t else 0,
            fun _ => 0, ?_, fun p => ?_⟩
          · have hsum1 : (∑ u : Fin n, if u = j₀ then 1 - t else if u = j then t else 0) =
                (1 - t) + ∑ u ∈ Finset.univ.erase j₀, (if u = j then t else 0) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              simp only [↓reduceIte]
              congr 1
              exact Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
            rw [hsum1, Finset.sum_ite_eq']
            simp [Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j⟩]
          · simp only [zero_mul, Finset.sum_const_zero, add_zero]
            have hsum2 : (∑ u : Fin n,
                (if u = j₀ then 1 - t else if u = j then t else 0) * P.verts u p) =
                (1 - t) * P.verts j₀ p +
                ∑ u ∈ Finset.univ.erase j₀, (if u = j then t else 0) * P.verts u p := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              simp only [↓reduceIte]
              congr 1
              exact Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
            rw [hsum2, Finset.sum_eq_single j]
            · simp [x]
            · intro u _ hne'; simp [hne']
            · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j⟩) hnot
        have hle := haff x hx_aff i
        have hdot : vecDot (Q.A i) x = vecDot (Q.A i) (P.verts j₀) + t * diff := by
          dsimp only [x, diff]
          rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right]; ring
        rw [hdot] at hle
        have htd : t * diff = Q.b i - vecDot (Q.A i) (P.verts j₀) + 1 :=
          div_mul_cancel₀ _ hdiff_ne
        linarith
      have hconst_r : ∀ i : Fin m, ∀ l : Fin k, vecDot (Q.A i) (P.rays l) = 0 := by
        intro i l
        by_contra hne
        let t : ℝ := (Q.b i - vecDot (Q.A i) (P.verts j₀) + 1) / vecDot (Q.A i) (P.rays l)
        let x : Fin d → ℝ := fun p => P.verts j₀ p + t * P.rays l p
        have hx_aff : InAffineHull P x := by
          refine ⟨fun u => if u = j₀ then 1 else 0, fun u => if u = l then t else 0, by simp,
            fun p => ?_⟩
          have h1 : (∑ u : Fin n, (if u = j₀ then (1 : ℝ) else 0) * P.verts u p) =
              P.verts j₀ p := by simp
          have h2 : (∑ u : Fin k, (if u = l then t else 0) * P.rays u p) = t * P.rays l p := by
            rw [Finset.sum_eq_single l]
            · simp
            · intro u _ hne'; simp [hne']
            · intro hnot; exact absurd (Finset.mem_univ l) hnot
          rw [h1, h2]
        have hle := haff x hx_aff i
        have hdot : vecDot (Q.A i) x = vecDot (Q.A i) (P.verts j₀) +
            t * vecDot (Q.A i) (P.rays l) := by
          dsimp only [x]; rw [vecDot_add_right, vecDot_smul_right]
        rw [hdot] at hle
        have htd : t * vecDot (Q.A i) (P.rays l) = Q.b i - vecDot (Q.A i) (P.verts j₀) + 1 :=
          div_mul_cancel₀ _ hne
        linarith
      let K : ExtendedFormulation d 0 := ⟨m, Q.A, fun _ => Fin.elim0, fun i => vecDot (Q.A i) (P.verts j₀)⟩
      refine ⟨K, fun x ⟨α, β, _, hsum, _, hx_eq⟩ => ?_, fun x ⟨y, _, heq⟩ i => ?_⟩
      · refine ⟨Fin.elim0, fun t => Fin.elim0 t, fun i => ?_⟩
        have hF0 : vecDot (K.F i) Fin.elim0 = 0 := by simp [vecDot]
        have hxeq : x = fun p => (∑ j : Fin n, α j * P.verts j p) + (∑ l : Fin k, β l * P.rays l p) :=
          funext hx_eq
        rw [hF0, add_zero, show K.E i = Q.A i from rfl, hxeq,
          vecDot_add_right, vecDot_sum_right, vecDot_sum_right]
        simp_rw [hconst_v i, hconst_r i, mul_zero, Finset.sum_const_zero, add_zero,
          ← Finset.sum_mul, hsum, one_mul]
        rfl
      · have hF0 : vecDot (K.F i) y = 0 := by simp [vecDot]
        have hi := heq i
        rw [hF0, add_zero] at hi
        rw [hi]
        exact hPQ.vert_mem j₀ i
  refine ⟨hiff, fun haff => ?_⟩
  have h0 : HasNestedEF P Q 0 := hiff.mpr haff
  exact ⟨Nat.eq_zero_of_le_zero (Nat.sInf_le h0),
    nonnegRank_le_of_hasNonnegRank (hasNonnegRank_succ_of_hasNestedEF hn h0)⟩

/-- **Repaired Sharp Equality of `Theorem 1` (`bfps15_theorem1_bounded_eq`, `[BFPS15-E1]` Repair):**
Whenever `Q` is bounded (`IsBoundedOuter Q`) and `P` has at least two distinct vertices
(`dim(P) ≥ 1`), every size-`r` EF `P ⊆ K ⊆ Q` absorbs the Farkas slack shift `c` into `T`,
yielding exact equality `nestedXC P Q = nonnegRank (slackMat P Q)`. -/
theorem bfps15_theorem1_bounded_eq {d n k m : Nat}
    {P : InnerPolyhedron d n k} {Q : OuterPolyhedron d m}
    (hPQ : NestedPolyhedra P Q) (hQb : IsBoundedOuter Q)
    {j₁ j₂ : Fin n} (hne : P.verts j₁ ≠ P.verts j₂) :
    nestedXC P Q = nonnegRank (slackMat P Q) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ j₁))
  have hsand := bfps15_theorem1_sandwich hn hPQ
  suffices hlb : ∀ r : Nat, HasNestedEF P Q r → HasNonnegRank (slackMat P Q) r by
    have hspec := nonnegRank_spec (slackMat P Q) (slackMat_nonneg hPQ)
    have hex_ef : ({r : Nat | HasNestedEF P Q r}).Nonempty :=
      ⟨nonnegRank (slackMat P Q), hasNestedEF_of_hasNonnegRank hspec.1⟩
    have hmem : HasNestedEF P Q (nestedXC P Q) := Nat.sInf_mem hex_ef
    exact le_antisymm hsand.2 (nonnegRank_le_of_hasNonnegRank (hlb _ hmem))
  intro r ⟨K, hPK, hKQ⟩
  have hv_mem : ∀ j : Fin n, EFProj K (P.verts j) := fun j => hPK _ (vert_mem_inInner P j)
  choose W hW_nn hW_eq using hv_mem
  have hr_lift : ∀ l : Fin k, ∃ z : Fin r → ℝ, (∀ t, 0 ≤ z t) ∧
      ∀ s : Fin K.q, vecDot (K.E s) (P.rays l) + vecDot (K.F s) z = 0 := fun l =>
    ef_ray_lifting K (P.verts j₁) (P.rays l) fun t ht =>
      hPK _ (vert_add_ray_mem_inInner P j₁ l ht)
  choose Z hZ_nn hZ_eq using hr_lift
  have hex_coord : ∃ p₀ : Fin d, P.verts j₁ p₀ ≠ P.verts j₂ p₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨p₀, hp₀⟩ := hex_coord
  let sgn : ℝ := if P.verts j₁ p₀ < P.verts j₂ p₀ then 1 else -1
  let w : Fin d → ℝ := fun p => if p = p₀ then sgn else 0
  have hdot_w : ∀ v : Fin d → ℝ, vecDot w v = sgn * v p₀ := fun v => by
    unfold vecDot w
    rw [Finset.sum_eq_single p₀]
    · simp
    · intro p _ hne'; simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
  have hw_gap : 0 < vecDot w (P.verts j₂) - vecDot w (P.verts j₁) := by
    rw [hdot_w, hdot_w]; dsimp only [sgn]
    rcases lt_or_gt_of_ne hp₀ with hlt | hgt
    · simp only [hlt, ↓reduceIte]; linarith
    · have hnot : ¬ (P.verts j₁ p₀ < P.verts j₂ p₀) := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte]; linarith
  obtain ⟨B, hB⟩ := hQb
  have hvalid_pos : ∀ x, EFProj K x → vecDot w x ≤ B := fun x hx => by
    rw [hdot_w]
    have habs : |x p₀| ≤ B := hB x (hKQ x hx) p₀
    dsimp only [sgn]
    split_ifs <;> [linarith [(abs_le.mp habs).2]; linarith [(abs_le.mp habs).1]]
  have hvalid_neg : ∀ x, EFProj K x → vecDot (fun p => -w p) x ≤ B := fun x hx => by
    rw [vecDot_neg_left, hdot_w]
    have habs : |x p₀| ≤ B := hB x (hKQ x hx) p₀
    dsimp only [sgn]
    split_ifs <;> [linarith [(abs_le.mp habs).1]; linarith [(abs_le.mp habs).2]]
  obtain ⟨uPos, _, _, huPosE, huPosF, _⟩ :=
    ef_farkas_derive K (P.verts j₁) ⟨W j₁, hW_nn j₁, hW_eq j₁⟩ w B hvalid_pos
  obtain ⟨uNeg, _, _, huNegE, huNegF, _⟩ :=
    ef_farkas_derive K (P.verts j₁) ⟨W j₁, hW_nn j₁, hW_eq j₁⟩ (fun p => -w p) B hvalid_neg
  let u₀ : Fin K.q → ℝ := fun s => uPos s + uNeg s
  have hu₀E : ∀ p : Fin d, ∑ s : Fin K.q, u₀ s * K.E s p = 0 := fun p => by
    simp only [u₀, add_mul, Finset.sum_add_distrib, huPosE p, huNegE p]; ring
  have hu₀F : ∀ t : Fin r, 0 ≤ ∑ s : Fin K.q, u₀ s * K.F s t := fun t => by
    simp only [u₀, add_mul, Finset.sum_add_distrib]; exact add_nonneg (huPosF t) (huNegF t)
  have hu₀g_pos : 0 < ∑ s : Fin K.q, u₀ s * K.g s := by
    have hlb_eval : ∀ (u : Fin K.q → ℝ) (v : Fin d → ℝ) (j : Fin n),
        (∀ p, ∑ s : Fin K.q, u s * K.E s p = v p) → (∀ t, 0 ≤ ∑ s : Fin K.q, u s * K.F s t) →
        vecDot v (P.verts j) ≤ ∑ s : Fin K.q, u s * K.g s := by
      intro u v j huE huF
      have hstep : ∑ s : Fin K.q, u s * K.g s =
          (∑ s : Fin K.q, u s * vecDot (K.E s) (P.verts j)) +
          (∑ s : Fin K.q, u s * vecDot (K.F s) (W j)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [← mul_add, hW_eq j s]
      rw [hstep, sum_vecDot_left, sum_vecDot_left]
      have hA : (∑ p : Fin d, (∑ s : Fin K.q, u s * K.E s p) * P.verts j p) = vecDot v (P.verts j) := by
        unfold vecDot; exact Finset.sum_congr rfl fun p _ => by rw [huE p]
      have hnn : 0 ≤ ∑ t : Fin r, (∑ s : Fin K.q, u s * K.F s t) * W j t :=
        Finset.sum_nonneg fun t _ => mul_nonneg (huF t) (hW_nn j t)
      linarith
    have h1 := hlb_eval uPos w j₂ huPosE huPosF
    have h2 := hlb_eval uNeg (fun p => -w p) j₁ huNegE huNegF
    rw [vecDot_neg_left] at h2
    have hsum_u₀ : ∑ s : Fin K.q, u₀ s * K.g s =
        (∑ s : Fin K.q, uPos s * K.g s) + (∑ s : Fin K.q, uNeg s * K.g s) := by
      simp only [u₀, add_mul, Finset.sum_add_distrib]
    linarith
  have hfark : ∀ i : Fin m, ∃ u : Fin K.q → ℝ,
      (∀ p : Fin d, ∑ s : Fin K.q, u s * K.E s p = Q.A i p) ∧
      (∀ t : Fin r, 0 ≤ ∑ s : Fin K.q, u s * K.F s t) ∧
      (∑ s : Fin K.q, u s * K.g s) = Q.b i := by
    intro i
    obtain ⟨u, c, hc, huE, huF, hug⟩ :=
      ef_farkas_derive K (P.verts j₁) ⟨W j₁, hW_nn j₁, hW_eq j₁⟩ (Q.A i) (Q.b i)
        fun x hx => hKQ x hx i
    let mu : ℝ := c / (∑ s : Fin K.q, u₀ s * K.g s)
    have hmu_nn : 0 ≤ mu := div_nonneg hc hu₀g_pos.le
    refine ⟨fun s => u s + mu * u₀ s, fun p => ?_, fun t => ?_, ?_⟩
    · rw [sum_add_scale_mul u u₀ (fun s => K.E s p) mu, huE p, hu₀E p, mul_zero, add_zero]
    · rw [sum_add_scale_mul u u₀ (fun s => K.F s t) mu]
      exact add_nonneg (huF t) (mul_nonneg hmu_nn (hu₀F t))
    · rw [sum_add_scale_mul u u₀ K.g mu,
        show mu * (∑ s : Fin K.q, u₀ s * K.g s) = c from div_mul_cancel₀ c hu₀g_pos.ne']
      linarith
  choose T hTE hTF hTg using hfark
  exact hasNonnegRank_of_zero_shift_farkas K W hW_nn hW_eq Z hZ_nn hZ_eq T hTE hTF hTg

/-- Explicit 2D inner polytope `P = conv({(0, 0), (1, 0)})` for the `[BFPS15-E1]` refutation. -/
def e1InnerP : InnerPolyhedron 2 2 0 where
  verts
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 0
  rays := Fin.elim0

/-- Explicit 2D outer polyhedron `Q = {x₂ ≤ 0, -x₂ ≤ 0, -x₁ ≤ 0, 0·x ≤ 1}` for `[BFPS15-E1]`. -/
def e1OuterQ : OuterPolyhedron 2 4 where
  A
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => -1
    | ⟨2, _⟩, ⟨0, _⟩ => -1
    | ⟨2, _⟩, ⟨1, _⟩ => 0
    | ⟨3, _⟩, _ => 0
  b
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 1

/-- **`[BFPS15-E1]` Refutation of the Paper's Second Clause of `Theorem 1`:**
For `(e1InnerP, e1OuterQ)` in `ℝ²`:
1. `NestedPolyhedra e1InnerP e1OuterQ` (`P ⊆ Q`);
2. `aff(P) ⊄ Q` (witness `(-1, 0) ∈ aff(P) \ Q`);
3. `rec(Q)` is not full-dimensional (every `v ∈ rec(Q)` lies on the hyperplane `v₁ = 0`);
4. yet `nestedXC e1InnerP e1OuterQ = 1 < 2 = nonnegRank (slackMat e1InnerP e1OuterQ)`. -/
theorem bfps15_e1_unbounded_counterexample :
    NestedPolyhedra e1InnerP e1OuterQ ∧
    (∃ x, InAffineHull e1InnerP x ∧ ¬ InOuterPolyhedron e1OuterQ x) ∧
    (∀ v, InRecCone e1OuterQ v → v 1 = 0) ∧
    nestedXC e1InnerP e1OuterQ = 1 ∧
    nonnegRank (slackMat e1InnerP e1OuterQ) = 2 := by
  have hPQ : NestedPolyhedra e1InnerP e1OuterQ := by
    refine ⟨fun j i => ?_, fun l => Fin.elim0 l⟩
    fin_cases j <;> fin_cases i <;>
      simp [e1InnerP, e1OuterQ, vecDot, Fin.sum_univ_two]
  have haff_not : ∃ x, InAffineHull e1InnerP x ∧ ¬ InOuterPolyhedron e1OuterQ x := by
    let x : Fin 2 → ℝ := fun p => if p = 0 then -1 else 0
    refine ⟨x, ⟨fun j => if j = 0 then 2 else -1, Fin.elim0, ?_, fun p => ?_⟩, fun hQ => ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · fin_cases p <;> simp [x, e1InnerP, Fin.sum_univ_two]
    · have h2 := hQ 2
      simp [e1OuterQ, x, vecDot] at h2
      linarith
  have hrec_flat : ∀ v, InRecCone e1OuterQ v → v 1 = 0 := by
    intro v hv
    have h0 := hv 0
    have h1 := hv 1
    simp [e1OuterQ, vecDot, Fin.sum_univ_two] at h0 h1
    linarith
  have hEF1 : HasNestedEF e1InnerP e1OuterQ 1 := by
    let K : ExtendedFormulation 2 1 :=
      { q := 2
        E := fun s p => if s = 0 ∧ p = 1 then 1 else if s = 1 ∧ p = 0 then 1 else 0
        F := fun s _ => if s = 0 then 0 else -1
        g := fun _ => 0 }
    refine ⟨K, fun x ⟨α, _, hα, _, _, hx_eq⟩ => ?_, fun x ⟨y, hy, heq⟩ i => ?_⟩
    · have hx0 : x 0 = α 1 := by
        have h := hx_eq 0
        simp [e1InnerP, Fin.sum_univ_two] at h
        exact h
      have hx1 : x 1 = 0 := by
        have h := hx_eq 1
        simp [e1InnerP, Fin.sum_univ_two] at h
        exact h
      refine ⟨fun _ => x 0, fun _ => by rw [hx0]; exact hα 1, fun s => ?_⟩
      fin_cases s <;> simp [K, vecDot, hx1]
    · have hs0 := heq 0
      have hs1 := heq 1
      simp [K, vecDot] at hs0 hs1
      have hy0 := hy 0
      fin_cases i <;> simp [e1OuterQ, vecDot, Fin.sum_univ_two] <;> linarith
  have hno0 : ¬ HasNestedEF e1InnerP e1OuterQ 0 := by
    intro h0
    have haff := (bfps15_theorem1_zero_iff_aff_subset (by decide) hPQ).1.mp h0
    rcases haff_not with ⟨x, hx, hnx⟩
    exact hnx (haff x hx)
  have hxc1 : nestedXC e1InnerP e1OuterQ = 1 := by
    have hle1 : nestedXC e1InnerP e1OuterQ ≤ 1 := Nat.sInf_le hEF1
    have hne0 : nestedXC e1InnerP e1OuterQ ≠ 0 := by
      intro h0
      have hmem : HasNestedEF e1InnerP e1OuterQ (nestedXC e1InnerP e1OuterQ) :=
        Nat.sInf_mem (s := {r : Nat | HasNestedEF e1InnerP e1OuterQ r}) ⟨1, hEF1⟩
      rw [h0] at hmem
      exact hno0 hmem
    omega
  have hno_rk1 : ¬ HasNonnegRank (slackMat e1InnerP e1OuterQ) 1 := by
    rintro ⟨u, v, _, _, hM⟩
    have h20 := congrFun (congrFun hM 2) (Sum.inl 0)
    have h21 := congrFun (congrFun hM 2) (Sum.inl 1)
    have h30 := congrFun (congrFun hM 3) (Sum.inl 0)
    simp only [slackMat, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_one, e1InnerP, e1OuterQ, vecDot, Fin.sum_univ_two] at h20 h21 h30
    norm_num at h20 h21 h30
    have hu2 : u 0 2 ≠ 0 := fun h => by rw [h, zero_mul] at h21; norm_num at h21
    have hv0 : v 0 (Sum.inl 0) ≠ 0 := fun h => by rw [h, mul_zero] at h30; norm_num at h30
    rcases h20 with h | h
    · exact hu2 h
    · exact hv0 h
  have hrk2 : nonnegRank (slackMat e1InnerP e1OuterQ) = 2 := by
    have hle2 : nonnegRank (slackMat e1InnerP e1OuterQ) ≤ 2 :=
      nonnegRank_le_of_hasNonnegRank (hasNonnegRank_succ_of_hasNestedEF (by decide) hEF1)
    have hgt1 : 1 < nonnegRank (slackMat e1InnerP e1OuterQ) := by
      by_contra hle1
      have hspec := nonnegRank_spec (slackMat e1InnerP e1OuterQ) (slackMat_nonneg hPQ)
      exact hno_rk1 (hasNonnegRank_mono (by omega) hspec.1)
    omega
  exact ⟨hPQ, haff_not, hrec_flat, hxc1, hrk2⟩

end Theorem1AndE1

/-! ## Section 3: `Theorem 2` (Linear Encodings & `ρ`-Approximate Extended Formulations) -/

section Theorem2ApproxEF

/-- Positive dilation `ρ • Q := {x ∈ ℝ^d | ∀ i, ⟨A i, x⟩ ≤ ρ * b i}` of an outer polyhedron. -/
def dilateOuter {d m : Nat} (Q : OuterPolyhedron d m) (ρ : ℝ) : OuterPolyhedron d m where
  A := Q.A
  b := fun i => ρ * Q.b i

/-- Dilation membership equivalence for `ρ > 0`: `x ∈ dilateOuter Q ρ ↔ (ρ⁻¹ • x) ∈ Q`. -/
theorem inOuter_dilateOuter_iff {d m : Nat} (Q : OuterPolyhedron d m) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) :
    InOuterPolyhedron (dilateOuter Q ρ) x ↔ InOuterPolyhedron Q (fun p => ρ⁻¹ * x p) := by
  constructor <;> intro h i
  · have h1 : vecDot (Q.A i) x ≤ ρ * Q.b i := h i
    rw [vecDot_smul_right]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2
  · have h1 := h i
    rw [vecDot_smul_right] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
    rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h2
    exact h2

/-- If `NestedPolyhedra P Q`, `∀ i, 0 ≤ Q.b i`, and `1 ≤ ρ`, then `P ⊆ ρ Q`. -/
theorem nestedPolyhedra_dilate_ge_one {d n k m : Nat} {P : InnerPolyhedron d n k}
    {Q : OuterPolyhedron d m} (hPQ : NestedPolyhedra P Q)
    (hb : ∀ i : Fin m, 0 ≤ Q.b i) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    NestedPolyhedra P (dilateOuter Q ρ) where
  vert_mem j i := by
    dsimp only [dilateOuter]
    have h1 := hPQ.vert_mem j i
    have h2 : Q.b i ≤ ρ * Q.b i := by nlinarith [hb i]
    linarith
  ray_mem l i := hPQ.ray_mem l i

/-- Exact slack-matrix shift identity under dilation (`BFPS15` §2.3):
`S^{P, ρQ}_vertex(i, j) = S^{P, Q}_vertex(i, j) + (ρ - 1) * b_i` and `S^{P, ρQ}_ray = S^{P, Q}_ray`. -/
theorem slackMat_dilateOuter {d n k m : Nat} (P : InnerPolyhedron d n k) (Q : OuterPolyhedron d m)
    (ρ : ℝ) (i : Fin m) (col : Fin n ⊕ Fin k) :
    slackMat P (dilateOuter Q ρ) i col =
      match col with
      | Sum.inl j => slackMat P Q i (Sum.inl j) + (ρ - 1) * Q.b i
      | Sum.inr l => slackMat P Q i (Sum.inr l) := by
  cases col with
  | inl j => simp only [slackMat, dilateOuter, Matrix.of_apply]; ring
  | inr l => rfl

/-- Boundedness is preserved under positive dilation `dilateOuter Q ρ` (`0 < ρ`). -/
theorem isBoundedOuter_dilateOuter {d m : Nat} {Q : OuterPolyhedron d m}
    (hQb : IsBoundedOuter Q) {ρ : ℝ} (hρ : 0 < ρ) :
    IsBoundedOuter (dilateOuter Q ρ) := by
  obtain ⟨B, hB⟩ := hQb
  refine ⟨ρ * B, fun x hx p => ?_⟩
  have habs := hB _ ((inOuter_dilateOuter_iff Q hρ x).mp hx) p
  rw [abs_mul, abs_of_pos (inv_pos.mpr hρ)] at habs
  have hmul := mul_le_mul_of_nonneg_left habs hρ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at hmul

/-- Linear encoding of a maximization problem `(L, O)` in dimension `d` with `n` feasible
solutions `verts` and `m` admissible objective vectors `O`. -/
structure MaxLinearEncoding (d n m : Nat) where
  -- Feasible solutions `v_0, ..., v_{n-1} ∈ ℝ^d`.
  verts : Fin n → Fin d → ℝ
  -- Admissible linear objectives `w_0, ..., w_{m-1} ∈ ℝ^d`.
  objs : Fin m → Fin d → ℝ
  -- Exact maximum objective value `opt i = max_j ⟨w_i, v_j⟩`.
  opt : Fin m → ℝ
  -- Upper bound: every feasible solution achieves at most `opt i`.
  le_opt : ∀ i j, vecDot (objs i) (verts j) ≤ opt i
  -- Attainment: some feasible solution attains `opt i`.
  exists_attains : ∀ i, ∃ j, vecDot (objs i) (verts j) = opt i

/-- Inner polytope `P = conv(L)` associated to a maximization linear encoding. -/
def MaxLinearEncoding.innerP {d n m : Nat} (E : MaxLinearEncoding d n m) :
    InnerPolyhedron d n 0 :=
  ⟨E.verts, Fin.elim0⟩

/-- Outer polyhedron `Q = {x | ∀ i, ⟨w_i, x⟩ ≤ opt_i}` associated to a maximization encoding. -/
def MaxLinearEncoding.outerQ {d n m : Nat} (E : MaxLinearEncoding d n m) :
    OuterPolyhedron d m :=
  ⟨E.objs, E.opt⟩

/-- A size-`r` `ρ`-approximate extended formulation of a maximization encoding `E`:
`E x + F y = g, y ≥ 0` defining `K` with `P ⊆ K` and `⟨w_i, x⟩ ≤ ρ * opt_i` for all `x ∈ K`. -/
def IsMaxApproxEF {d n m : Nat} (E : MaxLinearEncoding d n m) (ρ : ℝ) (r : Nat) : Prop :=
  HasNestedEF E.innerP (dilateOuter E.outerQ ρ) r

/-- **`BFPS15` Theorem 2 (Maximization `ρ`-Approximate EF Factorization):**
For any maximization linear encoding `E` (`0 < n`, `∀ i, 0 ≤ E.opt i`) and `ρ ≥ 1`, the minimum
size of a `ρ`-approximate EF satisfies `rank₊(S^{P, ρQ}) - 1 ≤ xc(P, ρQ) ≤ rank₊(S^{P, ρQ})`,
with exact equality when `Q` is bounded and `E` has two distinct feasible solutions. -/
theorem bfps15_theorem2_approx_ef_max {d n m : Nat} (hn : 0 < n)
    (E : MaxLinearEncoding d n m) (hopt_nn : ∀ i : Fin m, 0 ≤ E.opt i)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (nonnegRank (slackMat E.innerP (dilateOuter E.outerQ ρ)) - 1 ≤
      nestedXC E.innerP (dilateOuter E.outerQ ρ) ∧
    nestedXC E.innerP (dilateOuter E.outerQ ρ) ≤
      nonnegRank (slackMat E.innerP (dilateOuter E.outerQ ρ))) ∧
    (IsBoundedOuter E.outerQ → (∃ j₁ j₂, E.verts j₁ ≠ E.verts j₂) →
      nestedXC E.innerP (dilateOuter E.outerQ ρ) =
        nonnegRank (slackMat E.innerP (dilateOuter E.outerQ ρ))) := by
  have hPQ : NestedPolyhedra E.innerP E.outerQ :=
    ⟨fun j i => E.le_opt i j, fun l => Fin.elim0 l⟩
  have hPρQ : NestedPolyhedra E.innerP (dilateOuter E.outerQ ρ) :=
    nestedPolyhedra_dilate_ge_one hPQ hopt_nn hρ
  refine ⟨bfps15_theorem1_sandwich hn hPρQ, fun hQb ⟨j₁, j₂, hne⟩ => ?_⟩
  exact bfps15_theorem1_bounded_eq hPρQ
    (isBoundedOuter_dilateOuter hQb (by linarith)) hne

/-- Linear encoding of a minimization problem `(L, O)` in dimension `d` with nonnegative optimum
`opt i = min_j ⟨w_i, v_j⟩ ≥ 0`. -/
structure MinLinearEncoding (d n m : Nat) where
  -- Feasible solutions `v_0, ..., v_{n-1} ∈ ℝ^d`.
  verts : Fin n → Fin d → ℝ
  -- Admissible linear objectives `w_0, ..., w_{m-1} ∈ ℝ^d`.
  objs : Fin m → Fin d → ℝ
  -- Exact minimum objective value `opt i = min_j ⟨w_i, v_j⟩`.
  opt : Fin m → ℝ
  -- Lower bound: every feasible solution has cost at least `opt i`.
  opt_le : ∀ i j, opt i ≤ vecDot (objs i) (verts j)
  -- Attainment: some feasible solution attains `opt i`.
  exists_attains : ∀ i, ∃ j, vecDot (objs i) (verts j) = opt i

/-- Outer polyhedron `Q = {x | ∀ i, ⟨-w_i, x⟩ ≤ -opt_i}` associated to a minimization encoding. -/
def MinLinearEncoding.outerQ {d n m : Nat} (E : MinLinearEncoding d n m) :
    OuterPolyhedron d m where
  A := fun i p => -E.objs i p
  b := fun i => -E.opt i

/-- **`BFPS15` Theorem 2 (Minimization `ρ`-Approximate EF Factorization):**
For any minimization linear encoding `E` (`0 < n`, `∀ i, 0 ≤ E.opt i`) and `ρ ≥ 1`, `P ⊆ ρ⁻¹ Q`
and the minimum size of a `ρ`-approximate EF satisfies
`rank₊(S^{P, ρ⁻¹ Q}) - 1 ≤ xc(P, ρ⁻¹ Q) ≤ rank₊(S^{P, ρ⁻¹ Q})`. -/
theorem bfps15_theorem2_approx_ef_min {d n m : Nat} (hn : 0 < n)
    (E : MinLinearEncoding d n m) (hopt_nn : ∀ i : Fin m, 0 ≤ E.opt i)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    let P : InnerPolyhedron d n 0 := ⟨E.verts, Fin.elim0⟩
    let Qρ : OuterPolyhedron d m := dilateOuter E.outerQ ρ⁻¹
    NestedPolyhedra P Qρ ∧
    nonnegRank (slackMat P Qρ) - 1 ≤ nestedXC P Qρ ∧
    nestedXC P Qρ ≤ nonnegRank (slackMat P Qρ) := by
  intro P Qρ
  have hinv_le : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have hPQ : NestedPolyhedra P Qρ := by
    refine ⟨fun j i => ?_, fun l => Fin.elim0 l⟩
    dsimp only [Qρ, dilateOuter, MinLinearEncoding.outerQ, P]
    rw [vecDot_neg_left]
    have h1 := E.opt_le i j
    have h2 : ρ⁻¹ * E.opt i ≤ E.opt i := by nlinarith [hopt_nn i]
    linarith
  exact ⟨hPQ, bfps15_theorem1_sandwich hn hPQ⟩

end Theorem2ApproxEF

/-! ## Section 4: `Proposition 3` Cut-Cone & Correlation-Cone Reduction (`CUT(n) → UDISJ`) -/

section Prop3CutConeReduction

/-- Canonical equivalence indexing `n × n` matrix coordinates by `Fin (n * n)`. -/
noncomputable def pairEquiv (n : Nat) : Fin n × Fin n ≃ Fin (n * n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Canonical equivalence indexing Boolean assignments `Fin n → Bool` by `Fin (2 ^ n)`. -/
noncomputable def boolVecEquiv (n : Nat) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Real `0`/`1` indicator of a Boolean value. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Cut polytope vertex vector `χ_{δ(X)} ∈ ℝ^{n × n}` cast from `LRSSDP.cutPolytopeVertex`. -/
noncomputable def cutVec (n : Nat) (x : Fin n → Bool) (p : Fin (n * n)) : ℝ :=
  ((cutPolytopeVertex n x ((pairEquiv n).symm p).1 ((pairEquiv n).symm p).2 : ℚ) : ℝ)

/-- Correlation polytope vertex vector `b bᵀ ∈ ℝ^{n × n}` cast from `LRSSDP.corrPolytopeVertex`. -/
noncomputable def corrVec (n : Nat) (x : Fin n → Bool) (p : Fin (n * n)) : ℝ :=
  ((corrPolytopeVertex n x ((pairEquiv n).symm p).1 ((pairEquiv n).symm p).2 : ℚ) : ℝ)

/-- Real `CUT(n)` polytope `conv({cutVec n x | x : Fin n → Bool}) ⊆ ℝ^{n × n}`. -/
noncomputable def cutPolytope (n : Nat) : InnerPolyhedron (n * n) (2 ^ n) 0 where
  verts j := cutVec n ((boolVecEquiv n).symm j)
  rays := Fin.elim0

/-- Membership in the cut cone `CUT-CONE(n) := cone({cutVec n x})`. -/
def InCutCone (n : Nat) (v : Fin (n * n) → ℝ) : Prop :=
  ∃ c : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ c x) ∧
    ∀ p : Fin (n * n), v p = ∑ x : Fin n → Bool, c x * cutVec n x p

/-- Membership in the correlation cone `COR-CONE(n) := cone({corrVec n x})`. -/
def InCorrCone (n : Nat) (v : Fin (n * n) → ℝ) : Prop :=
  ∃ c : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ c x) ∧
    ∀ p : Fin (n * n), v p = ∑ x : Fin n → Bool, c x * corrVec n x p

/-- Membership in the dilated cut polytope `ρ • CUT(n)`. -/
def InDilatedCut (n : Nat) (ρ : ℝ) (v : Fin (n * n) → ℝ) : Prop :=
  ∃ α : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ α x) ∧ (∑ x : Fin n → Bool, α x = 1) ∧
    ∀ p : Fin (n * n), v p = ρ * ∑ x : Fin n → Bool, α x * cutVec n x p

/-- Existence of a size-`r` `ρ`-approximate extended formulation of `CUT(n)`:
an EF `K` satisfying `CUT(n) ⊆ K ⊆ ρ • CUT(n)`. -/
def HasCutApproxEF (n : Nat) (ρ : ℝ) (r : Nat) : Prop :=
  ∃ K : ExtendedFormulation (n * n) r,
    (∀ x, InInnerPolyhedron (cutPolytope n) x → EFProj K x) ∧
    (∀ x, EFProj K x → InDilatedCut n ρ x)

/-- Every coordinate of `cutVec n x` lies in `[0, 1]`. -/
theorem cutVec_bounds (n : Nat) (x : Fin n → Bool) (p : Fin (n * n)) :
    0 ≤ cutVec n x p ∧ cutVec n x p ≤ 1 := by
  unfold cutVec cutPolytopeVertex
  cases xor (x ((pairEquiv n).symm p).1) (x ((pairEquiv n).symm p).2) <;> norm_num

/-- Every vector in `InDilatedCut n ρ` (for `ρ ≥ 0`) has coordinates bounded in `[0, ρ]`. -/
theorem inDilatedCut_bounds {n : Nat} {ρ : ℝ} (hρ : 0 ≤ ρ) {v : Fin (n * n) → ℝ}
    (hv : InDilatedCut n ρ v) (p : Fin (n * n)) :
    0 ≤ v p ∧ v p ≤ ρ := by
  rcases hv with ⟨α, hα, hsum, hv_eq⟩
  rw [hv_eq p]
  have h1 : 0 ≤ ∑ x : Fin n → Bool, α x * cutVec n x p :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hα x) (cutVec_bounds n x p).1
  have h2 : ∑ x : Fin n → Bool, α x * cutVec n x p ≤ 1 := by
    calc ∑ x : Fin n → Bool, α x * cutVec n x p
        ≤ ∑ x : Fin n → Bool, α x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cutVec_bounds n x p).2 (hα x)
      _ = 1 := by simp [hsum]
  exact ⟨mul_nonneg hρ h1, by nlinarith⟩

/-- Zero vector belongs to `CUT(n)` (witnessed by the empty cut `x = fun _ => false`). -/
theorem zero_mem_cutPolytope (n : Nat) : InInnerPolyhedron (cutPolytope n) (fun _ => 0) := by
  have hv := vert_mem_inInner (cutPolytope n) (boolVecEquiv n (fun _ => false))
  have heq : (cutPolytope n).verts (boolVecEquiv n (fun _ => false)) = fun _ => 0 := by
    funext p; simp [cutPolytope, cutVec, cutPolytopeVertex]
  rwa [heq] at hv

/-- **Homogenization Lemma (`BFPS15` Eq. (3) in `Proposition 3`):**
Every size-`r` `ρ`-approximate EF `E x + F y = g, y ≥ 0` of `CUT(n)` (`ρ ≥ 1`) homogenizes to
the size-`(r + 1)` homogeneous EF `E x + F y - λ g = 0, y ≥ 0, λ ≥ 0` whose projection equals
`CUT-CONE(n)` identically. -/
theorem bfps15_prop3_homogenize_cut {n r : Nat} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hEF : HasCutApproxEF n ρ r) :
    ∃ K : ExtendedFormulation (n * n) (r + 1),
      (∀ s : Fin K.q, K.g s = 0) ∧
      (∀ v : Fin (n * n) → ℝ, EFProj K v ↔ InCutCone n v) := by
  rcases hEF with ⟨K₀, hPK, hKQ⟩
  let K : ExtendedFormulation (n * n) (r + 1) :=
    ⟨K₀.q, K₀.E, fun s t => if ht : t.val < r then K₀.F s ⟨t.val, ht⟩ else -K₀.g s, fun _ => 0⟩
  refine ⟨K, fun _ => rfl, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rcases hv with ⟨y, hy, heq⟩
    let y₀ : Fin r → ℝ := fun t => y t.castSucc
    let lam : ℝ := y (Fin.last r)
    have hsplit : ∀ s : Fin K₀.q,
        vecDot (K₀.E s) v + vecDot (K₀.F s) y₀ = lam * K₀.g s := by
      intro s
      have hs := heq s
      have hFsplit : vecDot (K.F s) y = vecDot (K₀.F s) y₀ - lam * K₀.g s := by
        unfold vecDot
        rw [Fin.sum_univ_castSucc]
        have hinit : (∑ t : Fin r, K.F s t.castSucc * y t.castSucc) =
            ∑ t : Fin r, K₀.F s t * y₀ t :=
          Finset.sum_congr rfl fun t _ => by simp [K, y₀, t.isLt]
        have hlast : K.F s (Fin.last r) * y (Fin.last r) = -(lam * K₀.g s) := by
          simp only [K, lam, Fin.val_last, lt_self_iff_false, ↓reduceDIte]; ring
        rw [hinit, hlast]; ring
      rw [show K.E s = K₀.E s from rfl, hFsplit] at hs
      linarith
    have hlam_nn : 0 ≤ lam := hy (Fin.last r)
    rcases hlam_nn.eq_or_lt with hlam0 | hlam_pos
    · obtain ⟨w₀, hw₀_nn, hw₀_eq⟩ := hPK _ (zero_mem_cutPolytope n)
      have hv0 : ∀ p : Fin (n * n), v p = 0 := by
        intro p
        by_contra hne
        let t : ℝ := (ρ + 1) / |v p|
        have ht_nn : 0 ≤ t := by positivity
        have htv_mem : EFProj K₀ (fun q => t * v q) := by
          refine ⟨fun idx => w₀ idx + t * y₀ idx,
            fun idx => add_nonneg (hw₀_nn idx) (mul_nonneg ht_nn (hy idx.castSucc)), fun s => ?_⟩
          rw [vecDot_smul_right, vecDot_add_right, vecDot_smul_right]
          have hE0 : vecDot (K₀.E s) (fun _ => 0) = 0 := by simp [vecDot]
          have hs0 := hsplit s
          rw [← hlam0, zero_mul] at hs0
          nlinarith [hw₀_eq s]
        have hbnd := inDilatedCut_bounds (by linarith : (0 : ℝ) ≤ ρ) (hKQ _ htv_mem) p
        have habs : |t * v p| ≤ ρ := abs_le.mpr ⟨by linarith, hbnd.2⟩
        rw [abs_mul, abs_of_nonneg ht_nn] at habs
        have htv_eq : t * |v p| = ρ + 1 := div_mul_cancel₀ (ρ + 1) (abs_pos.mpr hne).ne'
        linarith
      exact ⟨fun _ => 0, fun _ => le_rfl, fun p => by simp [hv0 p]⟩
    · have hmem : EFProj K₀ (fun p => lam⁻¹ * v p) := by
        refine ⟨fun idx => lam⁻¹ * y₀ idx,
          fun idx => mul_nonneg (inv_nonneg.mpr hlam_pos.le) (hy idx.castSucc), fun s => ?_⟩
        rw [vecDot_smul_right, vecDot_smul_right, ← mul_add, hsplit s]
        field_simp [hlam_pos.ne']
      rcases hKQ _ hmem with ⟨α, hα, _, hscale⟩
      refine ⟨fun x => lam * ρ * α x,
        fun x => mul_nonneg (mul_nonneg hlam_pos.le (by linarith)) (hα x), fun p => ?_⟩
      have hmul := congrArg (lam * ·) (hscale p)
      rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at hmul
      rw [hmul, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
  · rcases hv with ⟨c, hc, hv_eq⟩
    have hv_vert : ∀ x : Fin n → Bool, EFProj K₀ (cutVec n x) := fun x => by
      have hmem := vert_mem_inInner (cutPolytope n) (boolVecEquiv n x)
      have heq : (cutPolytope n).verts (boolVecEquiv n x) = cutVec n x := by simp [cutPolytope]
      rw [heq] at hmem
      exact hPK _ hmem
    choose W hW_nn hW_eq using hv_vert
    let y : Fin (r + 1) → ℝ := fun t =>
      if ht : t.val < r then ∑ x : Fin n → Bool, c x * W x ⟨t.val, ht⟩
      else ∑ x : Fin n → Bool, c x
    refine ⟨y, fun t => ?_, fun s => ?_⟩
    · dsimp only [y]; split_ifs with ht
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (hW_nn x ⟨t.val, ht⟩)
      · exact Finset.sum_nonneg fun x _ => hc x
    · have hveq : v = fun p => ∑ x : Fin n → Bool, c x * cutVec n x p := funext hv_eq
      have hE : vecDot (K.E s) v = ∑ x : Fin n → Bool, c x * vecDot (K₀.E s) (cutVec n x) := by
        rw [show K.E s = K₀.E s from rfl, hveq, vecDot_sum_right]
      have hF : vecDot (K.F s) y =
          (∑ x : Fin n → Bool, c x * vecDot (K₀.F s) (W x)) -
          (∑ x : Fin n → Bool, c x * K₀.g s) := by
        conv_lhs => unfold vecDot
        rw [Fin.sum_univ_castSucc]
        have hinit : (∑ t : Fin r, K.F s t.castSucc * y t.castSucc) =
            ∑ x : Fin n → Bool, c x * vecDot (K₀.F s) (W x) := by
          have h1 : (∑ t : Fin r, K.F s t.castSucc * y t.castSucc) =
              vecDot (K₀.F s) (fun t => ∑ x : Fin n → Bool, c x * W x t) :=
            Finset.sum_congr rfl fun t _ => by simp [K, y, t.isLt]
          rw [h1, vecDot_sum_right]
        have hlast : K.F s (Fin.last r) * y (Fin.last r) = -(∑ x : Fin n → Bool, c x * K₀.g s) := by
          simp only [K, y, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          rw [neg_mul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun x _ => by ring
        rw [hinit, hlast]; ring
      rw [hE, hF]
      change _ = (0 : ℝ)
      have hzero : (∑ x : Fin n → Bool, c x * vecDot (K₀.E s) (cutVec n x)) +
          ((∑ x : Fin n → Bool, c x * vecDot (K₀.F s) (W x)) -
           (∑ x : Fin n → Bool, c x * K₀.g s)) = 0 := by
        have hrew : (∑ x : Fin n → Bool, c x * vecDot (K₀.E s) (cutVec n x)) +
            ((∑ x : Fin n → Bool, c x * vecDot (K₀.F s) (W x)) -
             (∑ x : Fin n → Bool, c x * K₀.g s)) =
            ∑ x : Fin n → Bool, c x * (vecDot (K₀.E s) (cutVec n x) +
              vecDot (K₀.F s) (W x) - K₀.g s) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hrew]
        exact Finset.sum_eq_zero fun x _ => by rw [hW_eq x s]; ring
      exact hzero

/-- Forward covariance map `COR-CONE(k) → CUT-CONE(k + 1)` derived from
`LRSSDP.cut_eq_corr_covariance`: maps `z ∈ ℝ^{k × k}` to `x ∈ ℝ^{(k+1) × (k+1)}`. -/
noncomputable def covFwd (k : Nat) (z : Fin (k * k) → ℝ) (p : Fin ((k + 1) * (k + 1))) : ℝ :=
  match ((pairEquiv (k + 1)).symm p).1, ((pairEquiv (k + 1)).symm p).2 with
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨j + 1, hj⟩ => z (pairEquiv k (⟨j, Nat.lt_of_succ_lt_succ hj⟩, ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
  | ⟨i + 1, hi⟩, ⟨0, _⟩ => z (pairEquiv k (⟨i, Nat.lt_of_succ_lt_succ hi⟩, ⟨i, Nat.lt_of_succ_lt_succ hi⟩))
  | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      let i' : Fin k := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      let j' : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      z (pairEquiv k (i', i')) + z (pairEquiv k (j', j')) - 2 * z (pairEquiv k (i', j'))

/-- Inverse covariance map `CUT-CONE(k + 1) → COR-CONE(k)` derived from
`LRSSDP.corr_eq_cut_anchored`: `z_{ij} = (x_{0,i+1} + x_{0,j+1} - x_{i+1,j+1}) / 2`. -/
noncomputable def covInv (k : Nat) (x : Fin ((k + 1) * (k + 1)) → ℝ) (q : Fin (k * k)) : ℝ :=
  (x (pairEquiv (k + 1) (0, ((pairEquiv k).symm q).1.succ)) +
   x (pairEquiv (k + 1) (0, ((pairEquiv k).symm q).2.succ)) -
   x (pairEquiv (k + 1) (((pairEquiv k).symm q).1.succ, ((pairEquiv k).symm q).2.succ))) / 2

/-- Left inverse identity: `covInv k (covFwd k z) = z` for EVERY `z ∈ ℝ^{k × k}`. -/
theorem covInv_covFwd (k : Nat) (z : Fin (k * k) → ℝ) : covInv k (covFwd k z) = z := by
  funext q
  unfold covInv
  have h1 : covFwd k z (pairEquiv (k + 1) (0, ((pairEquiv k).symm q).1.succ)) =
      z (pairEquiv k (((pairEquiv k).symm q).1, ((pairEquiv k).symm q).1)) := by
    unfold covFwd; simp only [Equiv.symm_apply_apply]; rfl
  have h2 : covFwd k z (pairEquiv (k + 1) (0, ((pairEquiv k).symm q).2.succ)) =
      z (pairEquiv k (((pairEquiv k).symm q).2, ((pairEquiv k).symm q).2)) := by
    unfold covFwd; simp only [Equiv.symm_apply_apply]; rfl
  have h3 : covFwd k z (pairEquiv (k + 1) (((pairEquiv k).symm q).1.succ,
      ((pairEquiv k).symm q).2.succ)) =
      z (pairEquiv k (((pairEquiv k).symm q).1, ((pairEquiv k).symm q).1)) +
      z (pairEquiv k (((pairEquiv k).symm q).2, ((pairEquiv k).symm q).2)) -
      2 * z (pairEquiv k (((pairEquiv k).symm q).1, ((pairEquiv k).symm q).2)) := by
    unfold covFwd; simp only [Equiv.symm_apply_apply]; rfl
  rw [h1, h2, h3]
  have heta : pairEquiv k (((pairEquiv k).symm q).1, ((pairEquiv k).symm q).2) = q := by simp
  rw [heta]; ring

/-- `covFwd k` sends every correlation vertex `corrVec k b` to the anchored cut vertex
`cutVec (k + 1) (anchorAssignment b)` via `LRSSDP.cut_eq_corr_covariance`. -/
theorem covFwd_corrVec (k : Nat) (b : Fin k → Bool) :
    covFwd k (corrVec k b) = cutVec (k + 1) (anchorAssignment b) := by
  funext p
  unfold covFwd corrVec cutVec
  simp only [Equiv.symm_apply_apply]
  rcases ((pairEquiv (k + 1)).symm p).1 with ⟨u, hu⟩
  rcases ((pairEquiv (k + 1)).symm p).2 with ⟨v, hv⟩
  cases u with
  | zero =>
      cases v with
      | zero => simp [cutPolytopeVertex, anchorAssignment]
      | succ j =>
          simp only [cutPolytopeVertex, corrPolytopeVertex, anchorAssignment,
            ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          cases b ⟨j, Nat.lt_of_succ_lt_succ hv⟩ <;> norm_num
  | succ i =>
      cases v with
      | zero =>
          simp only [cutPolytopeVertex, corrPolytopeVertex, anchorAssignment,
            ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          cases b ⟨i, Nat.lt_of_succ_lt_succ hu⟩ <;> norm_num
      | succ j =>
          have hcov := cut_eq_corr_covariance k b
            ⟨i, Nat.lt_of_succ_lt_succ hu⟩ ⟨j, Nat.lt_of_succ_lt_succ hv⟩
          have hcut_eq : cutPolytopeVertex (k + 1) (anchorAssignment b) ⟨i + 1, hu⟩ ⟨j + 1, hv⟩ =
              cutPolytopeVertex k b ⟨i, Nat.lt_of_succ_lt_succ hu⟩
                ⟨j, Nat.lt_of_succ_lt_succ hv⟩ := by
            simp [cutPolytopeVertex, anchorAssignment]
          rw [hcut_eq, hcov]; push_cast; rfl

/-- `covInv k` sends every cut vertex `cutVec (k + 1) w` to the correlation vertex
`corrVec k (fun i => xor (w 0) (w i.succ))` via `LRSSDP.corr_eq_cut_anchored`. -/
theorem covInv_cutVec (k : Nat) (w : Fin (k + 1) → Bool) :
    covInv k (cutVec (k + 1) w) = corrVec k (fun i => xor (w 0) (w i.succ)) := by
  funext q
  unfold covInv cutVec corrVec
  simp only [Equiv.symm_apply_apply]
  let b : Fin k → Bool := fun i => xor (w 0) (w i.succ)
  have hanch : ∀ u v : Fin (k + 1),
      cutPolytopeVertex (k + 1) w u v = cutPolytopeVertex (k + 1) (anchorAssignment b) u v := by
    intro u v
    unfold cutPolytopeVertex anchorAssignment b
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    cases u with
    | zero =>
        cases v with
        | zero => simp [show (⟨0, hu⟩ : Fin (k + 1)) = 0 from rfl]
        | succ j =>
            have hj : (⟨j + 1, hv⟩ : Fin (k + 1)) = (⟨j, Nat.lt_of_succ_lt_succ hv⟩ : Fin k).succ := rfl
            simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
              show (⟨0, hu⟩ : Fin (k + 1)) = 0 from rfl, hj]
            cases w 0 <;> cases w (⟨j, Nat.lt_of_succ_lt_succ hv⟩ : Fin k).succ <;> rfl
    | succ i =>
        cases v with
        | zero =>
            have hi : (⟨i + 1, hu⟩ : Fin (k + 1)) = (⟨i, Nat.lt_of_succ_lt_succ hu⟩ : Fin k).succ := rfl
            simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
              show (⟨0, hv⟩ : Fin (k + 1)) = 0 from rfl, hi]
            cases w 0 <;> cases w (⟨i, Nat.lt_of_succ_lt_succ hu⟩ : Fin k).succ <;> rfl
        | succ j =>
            have hi : (⟨i + 1, hu⟩ : Fin (k + 1)) = (⟨i, Nat.lt_of_succ_lt_succ hu⟩ : Fin k).succ := rfl
            have hj : (⟨j + 1, hv⟩ : Fin (k + 1)) = (⟨j, Nat.lt_of_succ_lt_succ hv⟩ : Fin k).succ := rfl
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
              hi, hj]
            cases w 0 <;> cases w (⟨i, Nat.lt_of_succ_lt_succ hu⟩ : Fin k).succ <;>
              cases w (⟨j, Nat.lt_of_succ_lt_succ hv⟩ : Fin k).succ <;> rfl
  rw [hanch, hanch, hanch]
  rw [corr_eq_cut_anchored k b ((pairEquiv k).symm q).1 ((pairEquiv k).symm q).2]
  push_cast; rfl

/-- Coordinate matrix representation of the linear map `covFwd k`: `covFwd k z p = ⟨row_p, z⟩`. -/
noncomputable def covFwdRow (k : Nat) (p : Fin ((k + 1) * (k + 1))) (q : Fin (k * k)) : ℝ :=
  match ((pairEquiv (k + 1)).symm p).1, ((pairEquiv (k + 1)).symm p).2 with
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨j + 1, hj⟩ =>
      if q = pairEquiv k (⟨j, Nat.lt_of_succ_lt_succ hj⟩, ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
      then 1 else 0
  | ⟨i + 1, hi⟩, ⟨0, _⟩ =>
      if q = pairEquiv k (⟨i, Nat.lt_of_succ_lt_succ hi⟩, ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
      then 1 else 0
  | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      let i' : Fin k := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      let j' : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      (if q = pairEquiv k (i', i') then 1 else 0) +
      (if q = pairEquiv k (j', j') then 1 else 0) -
      (if q = pairEquiv k (i', j') then 2 else 0)

/-- Exact dot-product representation `vecDot (covFwdRow k p) z = covFwd k z p`. -/
theorem vecDot_covFwdRow (k : Nat) (p : Fin ((k + 1) * (k + 1))) (z : Fin (k * k) → ℝ) :
    vecDot (covFwdRow k p) z = covFwd k z p := by
  unfold vecDot covFwdRow covFwd
  rcases ((pairEquiv (k + 1)).symm p).1 with ⟨u, hu⟩
  rcases ((pairEquiv (k + 1)).symm p).2 with ⟨v, hv⟩
  cases u with
  | zero => cases v <;> simp
  | succ i =>
      cases v with
      | zero => simp
      | succ j =>
          simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Covariance Transfer of Homogeneous EFs (`CUT-CONE(k + 1) → COR-CONE(k)`):**
Pulling back a homogeneous EF of `CUT-CONE(k + 1)` along `covFwd k` yields a homogeneous EF of
the exact same size for `COR-CONE(k)`. -/
theorem bfps15_prop3_cutCone_to_corrCone {k r : Nat}
    (K : ExtendedFormulation ((k + 1) * (k + 1)) r)
    (hg0 : ∀ s : Fin K.q, K.g s = 0)
    (hK : ∀ x, EFProj K x ↔ InCutCone (k + 1) x) :
    ∃ K' : ExtendedFormulation (k * k) r,
      (∀ s : Fin K'.q, K'.g s = 0) ∧
      (∀ z : Fin (k * k) → ℝ, EFProj K' z ↔ InCorrCone k z) := by
  let K' : ExtendedFormulation (k * k) r :=
    ⟨K.q, fun s q => ∑ p : Fin ((k + 1) * (k + 1)), K.E s p * covFwdRow k p q, K.F, fun _ => 0⟩
  have hE_eq : ∀ s z, vecDot (K'.E s) z = vecDot (K.E s) (covFwd k z) := fun s z => by
    change ∑ q : Fin (k * k), (∑ p, K.E s p * covFwdRow k p q) * z q = _
    rw [← sum_vecDot_left]
    unfold vecDot
    exact Finset.sum_congr rfl fun p _ => by
      have hp := vecDot_covFwdRow k p z
      unfold vecDot at hp
      rw [hp]
  refine ⟨K', fun _ => rfl, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have hfwd : EFProj K (covFwd k z) := by
      rcases hz with ⟨y, hy, heq⟩
      refine ⟨y, hy, fun s => ?_⟩
      rw [← hE_eq s z, hg0 s]; exact heq s
    rcases (hK (covFwd k z)).mp hfwd with ⟨c, hc, hsum⟩
    refine ⟨fun b => ∑ w : Fin (k + 1) → Bool,
        if (fun i : Fin k => xor (w 0) (w i.succ)) = b then c w else 0,
      fun b => Finset.sum_nonneg fun w _ => by split_ifs; exact hc w; exact le_rfl,
      fun q => ?_⟩
    have hinv : z q = covInv k (covFwd k z) q := by rw [covInv_covFwd]
    rw [hinv]
    have hlin : covInv k (covFwd k z) q =
        ∑ w : Fin (k + 1) → Bool, c w * covInv k (cutVec (k + 1) w) q := by
      unfold covInv
      rw [hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hlin]
    simp_rw [covInv_cutVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (fun i : Fin k => xor (w 0) (w i.succ))]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rcases hz with ⟨c, hc, hz_eq⟩
    have hfwd_cone : InCutCone (k + 1) (covFwd k z) := by
      refine ⟨fun w => if w 0 = false then c (fun i => w i.succ) else 0,
        fun w => by dsimp only; split_ifs; exact hc _; exact le_rfl, fun p => ?_⟩
      have hzeq : z = fun q => ∑ b : Fin k → Bool, c b * corrVec k b q := funext hz_eq
      have hlin : covFwd k z p = ∑ b : Fin k → Bool, c b * covFwd k (corrVec k b) p := by
        rw [← vecDot_covFwdRow k p z, hzeq, vecDot_sum_right]
        exact Finset.sum_congr rfl fun b _ => by rw [vecDot_covFwdRow]
      rw [hlin]
      simp_rw [covFwd_corrVec]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun w : Fin (k + 1) → Bool => w 0 = false)]
      have hzero_part : ∑ w ∈ Finset.univ.filter (fun w : Fin (k + 1) → Bool => ¬ w 0 = false),
          (if w 0 = false then c (fun i => w i.succ) else 0) * cutVec (k + 1) w p = 0 :=
        Finset.sum_eq_zero fun w hw => by simp [(Finset.mem_filter.mp hw).2]
      rw [hzero_part, add_zero]
      refine Finset.sum_bij (fun w _ => fun i : Fin k => w i.succ)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro w₁ hw₁ w₂ hw₂ heq
        funext u; rcases u with ⟨u, hu⟩; cases u with
        | zero => exact (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm
        | succ i => exact congrFun heq ⟨i, Nat.lt_of_succ_lt_succ hu⟩
      · intro b _
        refine ⟨anchorAssignment b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [anchorAssignment]⟩, ?_⟩
        funext i; simp [anchorAssignment]
      · intro w hw
        have hw0 : w 0 = false := (Finset.mem_filter.mp hw).2
        have hanch : anchorAssignment (fun i : Fin k => w i.succ) = w := by
          funext u; rcases u with ⟨u, hu⟩; cases u with
          | zero => simp [anchorAssignment, hw0]
          | succ i => simp [anchorAssignment]
        simp [hw0, hanch]
    rcases (hK (covFwd k z)).mpr hfwd_cone with ⟨y, hy, heq⟩
    refine ⟨y, hy, fun s => ?_⟩
    rw [hE_eq s z]
    change vecDot (K.E s) (covFwd k z) + vecDot (K.F s) y = 0
    rw [heq s, hg0 s]

/-- Rank-1 PSD factor vector `v_a = (-1, a) ∈ ℝ^{m + 1}` (`BFPS15` Eq. (4)). -/
def vecTa {m : Nat} (a : Fin m → Bool) : Fin (m + 1) → ℝ :=
  Fin.cons (-1) (fun i => boolToReal (a i))

/-- Rank-1 PSD factor vector `w_b = (1, b) ∈ ℝ^{m + 1}` (`BFPS15` Eq. (4)). -/
def vecUb {m : Nat} (b : Fin m → Bool) : Fin (m + 1) → ℝ :=
  Fin.cons 1 (fun i => boolToReal (b i))

/-- Inner product `⟨a, b⟩ = ∑_{i : Fin m} a_i * b_i` of Boolean vectors in `ℝ`. -/
def boolDot {m : Nat} (a b : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, boolToReal (a i) * boolToReal (b i)

/-- Squared unique-disjointness slack matrix `M_{a, b} = (1 - aᵀ b)²` (`BFPS15` Eq. (4),
`1`-extension of `UDISJ_m`). -/
def udisjSqMat (m : Nat) : Matrix (Fin m → Bool) (Fin m → Bool) ℝ :=
  Matrix.of fun a b => (1 - boolDot a b) ^ 2

/-- Negated rank-1 inequality vector `-T_a = -v_a v_aᵀ ∈ ℝ^{(m+1) × (m+1)}` valid on
`COR-CONE(m + 1)` (`⟨-T_a, z⟩ ≤ 0`). -/
noncomputable def negTaVec (m : Nat) (a : Fin m → Bool) (q : Fin ((m + 1) * (m + 1))) : ℝ :=
  -(vecTa a ((pairEquiv (m + 1)).symm q).1 * vecTa a ((pairEquiv (m + 1)).symm q).2)

/-- Exact Frobenius pairing `⟨-T_a, corrVec (m + 1) w⟩ = -(⟨vecTa a, w⟩)² ≤ 0`. -/
theorem vecDot_negTa_corrVec (m : Nat) (a : Fin m → Bool) (w : Fin (m + 1) → Bool) :
    vecDot (negTaVec m a) (corrVec (m + 1) w) =
      -(∑ i : Fin (m + 1), vecTa a i * boolToReal (w i)) ^ 2 := by
  unfold vecDot negTaVec corrVec corrPolytopeVertex
  rw [← Equiv.sum_comp (pairEquiv (m + 1))]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold boolToReal
  cases w i <;> cases w j <;> simp

/-- Exact slack on anchored correlation vertices `U_b = corrVec (m + 1) (true :: b)`:
`-⟨-T_a, U_b⟩ = (1 - aᵀ b)²`. -/
theorem neg_vecDot_negTa_Ub (m : Nat) (a b : Fin m → Bool) :
    -vecDot (negTaVec m a) (corrVec (m + 1) (Fin.cons true b)) = udisjSqMat m a b := by
  rw [vecDot_negTa_corrVec, neg_neg]
  unfold udisjSqMat boolDot vecTa
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, boolToReal, ↓reduceIte, mul_one]
  ring

/-- **`Proposition 3` Structural Reduction (`bfps15_prop3_cut_approx_ef_yields_udisjSq_nonnegRank`):**
For EVERY `ρ ≥ 1`, EVERY `m : Nat`, and EVERY size-`r` `ρ`-approximate EF of `CUT(m + 2)`,
the squared unique-disjointness matrix `udisjSqMat m` admits a nonnegative factorization of rank
at most `r + 1`. -/
theorem bfps15_prop3_cut_approx_ef_yields_udisjSq_nonnegRank {m r : Nat} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hEF : HasCutApproxEF (m + 2) ρ r) :
    HasNonnegRank (udisjSqMat m) (r + 1) := by
  obtain ⟨K_cut, hg_cut, hK_cut⟩ := bfps15_prop3_homogenize_cut hρ hEF
  obtain ⟨K_cor, hg_cor, hK_cor⟩ := bfps15_prop3_cutCone_to_corrCone K_cut hg_cut hK_cut
  let P_ub : InnerPolyhedron ((m + 1) * (m + 1)) (2 ^ m) 0 :=
    ⟨fun j => corrVec (m + 1) (Fin.cons true ((boolVecEquiv m).symm j)), Fin.elim0⟩
  let Q_ta : OuterPolyhedron ((m + 1) * (m + 1)) (2 ^ m) :=
    ⟨fun i => negTaVec m ((boolVecEquiv m).symm i), fun _ => 0⟩
  have hPK : ∀ z, InInnerPolyhedron P_ub z → EFProj K_cor z := by
    intro z ⟨α, _, hα, _, _, hz_eq⟩
    rw [hK_cor]
    refine ⟨fun w => ∑ j : Fin (2 ^ m),
        if Fin.cons true ((boolVecEquiv m).symm j) = w then α j else 0,
      fun w => Finset.sum_nonneg fun j _ => by split_ifs; exact hα j; exact le_rfl,
      fun q => ?_⟩
    rw [hz_eq q]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, P_ub, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (Fin.cons true ((boolVecEquiv m).symm j))]
    · simp
    · intro w _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hKQ : ∀ z, EFProj K_cor z → InOuterPolyhedron Q_ta z := by
    intro z hz i
    rcases (hK_cor z).mp hz with ⟨c, hc, hz_eq⟩
    dsimp only [Q_ta]
    have hzeq : z = fun q => ∑ w : Fin (m + 1) → Bool, c w * corrVec (m + 1) w q := funext hz_eq
    rw [hzeq, vecDot_sum_right]
    refine Finset.sum_nonpos fun w _ => ?_
    rw [vecDot_negTa_corrVec]
    exact mul_nonpos_of_nonneg_of_nonpos (hc w) (neg_nonpos.mpr (sq_nonneg _))
  have hfact := hasNonnegRank_of_homog_EF (by positivity : 0 < 2 ^ m)
    (fun _ => rfl) K_cor hg_cor hPK hKQ
  have hsub := hasNonnegRank_submatrix hfact (boolVecEquiv m) (fun b => Sum.inl (boolVecEquiv m b))
  have hmat_eq : (slackMat P_ub Q_ta).submatrix (boolVecEquiv m)
      (fun b => Sum.inl (boolVecEquiv m b)) = udisjSqMat m := by
    ext a b
    simp only [Matrix.submatrix_apply, slackMat, Matrix.of_apply, Q_ta, P_ub,
      Equiv.symm_apply_apply, zero_sub]
    exact neg_vecDot_negTa_Ub m a b
  rwa [hmat_eq] at hsub

end Prop3CutConeReduction

end PNP.BFPS15NestedPolyhedraFactorCore
