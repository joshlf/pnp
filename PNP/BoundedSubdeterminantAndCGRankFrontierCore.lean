/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeymourR10AndRegularMatroidDecompCore
import PNP.ChvatalGomoryRankBounds
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.AHKChowRingAndBrandenIngletonCore

/-!
# Bounded Subdeterminants and the Chvátal–Gomory Rank Frontier

This module places total unimodularity at the bottom of the subdeterminant hierarchy
`Δ(A) = max |det B|` over square submatrices `B`, and relates the hierarchy to Chvátal–Gomory
(`CG`) rank.

1. **`Δ(A)` exactly.** `maxSubdet A` (from `TotalUnimodularityCharacterizationsCore`) is the
   largest absolute subdeterminant, and `HasSubdetBound A Δ ↔ maxSubdet A ≤ Δ`.
2. **Unit rows.** Appending rows with a single `±1` entry preserves every subdeterminant bound
   (`HasSubdetBound.fromRows_unitlike`), so `[A; -I]` has the same bound as `A`.
3. **Denominators of vertices.** If `Δ(M) ≤ Δ`, every basic solution of `{x | M x ≤ c}` has a
   common denominator `1 ≤ d ≤ Δ` (`denominator_le_of_isBasicSolution`). For bimodular systems
   (`Δ ≤ 2`) every vertex of `{x ≥ 0 | A x ≤ b}` is half-integral
   (`half_integral_vertices_of_bimodular`).
4. **The hierarchy on concrete matrices.** `Δ = 1` for both representations of `R₁₀`, `Δ = 2`
   for the odd triangle, the odd `5`-cycle, and the Fano matrix `F` (which contains the odd
   triangle) (`subdet_hierarchy_values`); the `512` signings of `F` split `256 / 256` between
   `Δ = 2` and `Δ = 3` (`SeymourR10AndRegularMatroidDecompCore.fano_signing_census`).
5. **Nearly totally unimodular matrices.** If `T` is TU, then `Δ([T; w]) ≤ max 1 ‖w‖₁`
   (`appendRow_hasSubdetBound`), and the bound is attained (`appendRow_bound_sharp`).
6. **`CG` rank.** The triangle system `x_i + x_j ≤ 1` has the half-integral vertex
   `(1/2, 1/2, 1/2)`, which survives round `0` and is removed in round `1` by the odd-cycle cut
   (`triangle_cg_rank_ge_one`). By contrast, Hoffman–Kruskal gives integral vertices for TU
   systems, so no cut is needed (rank `0`).
7. **Rank `1` versus extension complexity.** Perfect matchings have `CG` rank `1` (every blossom
   inequality is a rank-`1` cut) but every nonnegative factorization of the `K₆` fooling matrix
   has rank at least `10`, and Rothvoß's rectangle inequality gives exponential LP extension
   complexity (`cg_rank_one_vs_extension_complexity`, from `RothvossMatchingPolytopeEFLBCore`).
   So `CG` rank `1` does not imply polynomial-size LP extended formulations.
8. **Non-representable matroids.** The Vámos matroid has no rational representation, hence no
   totally unimodular or bounded-subdeterminant one (`vamos_no_rational_representation`).

## Scope

The algorithmic results that motivate the hierarchy are cited, not formalized. Integer programs
with totally unimodular constraint matrices are solved by linear programming, and Tardos gives a
strongly polynomial algorithm for linear programs with bounded-size constraint matrices.
Artmann, Weismantel, and Zenklusen solve bimodular integer programs (full-rank minors bounded by
`2`) in strongly polynomial time. Fiorini, Joret, Weltge, and Yuditsky solve integer programs with
bounded subdeterminants and at most two nonzeros per row (or column) in polynomial time, and
Aprile, Fiorini, Joret, Kober, Seweryn, Weltge, and Yuditsky handle matrices that become the
transpose of a network matrix after deleting a constant number of rows and columns. Whether
integer programs with all subdeterminants bounded by a fixed `Δ ≥ 3` can be solved in polynomial
time is open, and nothing here bears on that question. Likewise nothing here concerns lower bounds
for bounded-depth Frege, `AC⁰[6]`- or `TC⁰`-Frege, or Extended Frege.

## References

- É. Tardos, *A strongly polynomial algorithm to solve combinatorial linear programs*, Oper. Res.
  34 (1986), 250–256, doi:10.1287/opre.34.2.250.
- S. Artmann, R. Weismantel, and R. Zenklusen, *A strongly polynomial algorithm for bimodular
  integer linear programming*, STOC 2017, doi:10.1145/3055399.3055473.
- S. Fiorini, G. Joret, S. Weltge, and Y. Yuditsky, *Integer programs with bounded subdeterminants
  and two nonzeros per row*, J. ACM 72 (2025), doi:10.1145/3695985, arXiv:2106.05947.
- M. Aprile, S. Fiorini, G. Joret, S. Kober, M. T. Seweryn, S. Weltge, and Y. Yuditsky, *Integer
  programs with nearly totally unimodular matrices: the cographic case*, SODA 2025,
  doi:10.1137/1.9781611978322.76, arXiv:2407.09477.
- V. Chvátal, *Edmonds polytopes and a hierarchy of combinatorial problems*, Discrete Math. 4
  (1973), 305–337, doi:10.1016/0012-365X(73)90167-2.
- T. Rothvoß, *The matching polytope has exponential extension complexity*, J. ACM 64 (2017),
  doi:10.1145/3127497.
-/

set_option linter.unusedSectionVars false

namespace PNP.BoundedSubdeterminantAndCGRankFrontierCore

open Matrix
open PNP.TotalUnimodularityCharacterizationsCore
open PNP.SeymourR10AndRegularMatroidDecompCore
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds

/-! ## Section 1: Appending Unit Rows Preserves Subdeterminant Bounds -/

/-- Appending rows that each have at most one nonzero entry, equal to `±1`, preserves every
subdeterminant bound. This is the `Δ`-version of `Matrix.IsTotallyUnimodular.fromRows_unitlike`. -/
theorem HasSubdetBound.fromRows_unitlike {m m' n : Type*} [DecidableEq n] {A : Matrix m n ℤ}
    {B : Matrix m' n ℤ} {Δ : ℕ} (hA : HasSubdetBound A Δ)
    (hB : Nonempty n → ∀ i : m', ∃ j : n, ∃ s : SignType, B i = Pi.single j s.cast) :
    HasSubdetBound (Matrix.fromRows A B) Δ := by
  have h1 : 1 ≤ Δ := by
    have := hA 0 Fin.elim0 Fin.elim0 (fun a => a.elim0) (fun a => a.elim0)
    simpa [Matrix.det_isEmpty] using this
  intro k f g hf hg
  induction k with
  | zero => simpa [Matrix.det_isEmpty] using h1
  | succ k ih =>
    obtain ⟨i, j, hfi⟩ | ⟨f', rfl⟩ : (∃ i j, f i = .inr j) ∨ (∃ f', f = .inl ∘ f') := by
      simp_rw [← Sum.isRight_iff, or_iff_not_imp_left, not_exists, Bool.not_eq_true,
        Sum.isRight_eq_false, Sum.isLeft_iff]
      intro hfr
      choose f' hf' using hfr
      exact ⟨f', funext hf'⟩
    · have hAB := Matrix.det_succ_row ((Matrix.fromRows A B).submatrix f g) i
      simp only [Matrix.submatrix_apply, hfi, Matrix.fromRows_apply_inr] at hAB
      obtain ⟨j', s, hj'⟩ := hB ⟨g 0⟩ j
      simp only [hj'] at hAB
      by_cases hj'' : ∃ x, g x = j'
      · obtain ⟨x, rfl⟩ := hj''
        rw [Fintype.sum_eq_single x fun y hxy => by
          simp [Pi.single_eq_of_ne, hg.ne_iff.mpr hxy]] at hAB
        rw [hAB, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Pi.single_eq_same]
        have hs : (s.cast : ℤ).natAbs ≤ 1 := by cases s <;> simp
        have hm := ih (f ∘ i.succAbove) (g ∘ x.succAbove)
          (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
        simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
        calc _ ≤ 1 * Δ := Nat.mul_le_mul hs hm
          _ = Δ := one_mul Δ
      · push Not at hj''
        rw [hAB, Finset.sum_eq_zero fun y _ => by simp [Pi.single_eq_of_ne (hj'' y)]]
        simp
    · exact hA (k + 1) f' g (fun a b hab => hf (by simp [hab])) hg

/-- The constraint matrix `[A; -I]` of `{x ≥ 0 | A x ≤ b}` has the same subdeterminant bounds as
`A`. -/
theorem HasSubdetBound.hkSystem {m n : Type*} [DecidableEq n] {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : HasSubdetBound A Δ) : HasSubdetBound (hkSystem A) Δ := by
  refine HasSubdetBound.fromRows_unitlike hA fun _ i => ⟨i, SignType.neg, ?_⟩
  funext j
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  split_ifs <;> simp

/-! ## Section 2: Denominators of Vertices -/

/-- **Denominator bound.** If every square subdeterminant of `M` has absolute value at most `Δ`,
then every basic solution `x` of `{x | M x ≤ c}` with integral `c` has a common denominator
`1 ≤ d ≤ Δ`: the vector `d • x` is integral. For `Δ = 1` this is Cramer integrality. -/
theorem denominator_le_of_isBasicSolution {r n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix r n ℤ} {Δ : ℕ} (hM : HasSubdetBound M Δ) {c : r → ℤ} {x : n → ℚ}
    (hx : IsBasicSolution M c x) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ Δ ∧ ∀ j, ∃ z : ℤ, (d : ℚ) * x j = z := by
  obtain ⟨_, f, hdet, htight⟩ := hx
  set N := M.submatrix f id with hNdef
  have hfinj : f.Injective := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by funext j; simp [hNdef, hab]))
  have hbound : N.det.natAbs ≤ Δ := by
    let e := Fintype.equivFin n
    have h := hM (Fintype.card n) (f ∘ e.symm) e.symm (hfinj.comp e.symm.injective)
      e.symm.injective
    have hre : M.submatrix (f ∘ e.symm) e.symm = N.submatrix e.symm e.symm := rfl
    rwa [hre, Matrix.det_submatrix_equiv_self] at h
  refine ⟨N.det.natAbs, Int.natAbs_pos.mpr hdet, hbound, ?_⟩
  let φ := Int.castRingHom ℚ
  set y := N.cramer (fun j => c (f j)) with hy
  have hNy : N *ᵥ y = N.det • (fun j => c (f j)) := Matrix.mulVec_cramer N _
  have hNx : N.map φ *ᵥ x = fun j => (c (f j) : ℚ) := by
    funext j
    simp [Matrix.mulVec, dotProduct, hNdef, φ, htight j]
  have hdetq : (N.map φ).det ≠ 0 := by
    rw [show (N.map φ).det = φ N.det from (RingHom.map_det φ N).symm]
    simpa [φ] using hdet
  have hdiff : N.map φ *ᵥ ((N.det : ℚ) • x - φ ∘ y) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hNx]
    funext j
    have h1 := RingHom.map_mulVec φ N y j
    rw [hNy] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← h1]
    simp [φ]
  have hxz := Matrix.eq_zero_of_mulVec_eq_zero hdetq hdiff
  intro j
  have hj : (N.det : ℚ) * x j = (y j : ℚ) := by
    have := congrFun hxz j
    simpa [sub_eq_zero, φ] using this
  rcases le_or_gt 0 N.det with h0 | h0
  · refine ⟨y j, ?_⟩
    have h1 : ((N.det.natAbs : ℕ) : ℤ) = N.det := Int.natAbs_of_nonneg h0
    have h2 : ((N.det.natAbs : ℕ) : ℚ) = (N.det : ℚ) := by rw [← Int.cast_natCast, h1]
    rw [h2, hj]
  · refine ⟨-y j, ?_⟩
    have h1 : ((N.det.natAbs : ℕ) : ℤ) = -N.det := Int.ofNat_natAbs_of_nonpos h0.le
    have h2 : ((N.det.natAbs : ℕ) : ℚ) = -(N.det : ℚ) := by
      rw [← Int.cast_natCast, h1, Int.cast_neg]
    rw [h2, Int.cast_neg, ← hj]
    ring

/-- **Bimodular systems have half-integral vertices.** If `A` has all square subdeterminants in
`{0, ±1, ±2}`, then every vertex `x` of `{x ≥ 0 | A x ≤ b}` (with `b` integral) satisfies
`2 x ∈ ℤⁿ`. -/
theorem half_integral_vertices_of_bimodular {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} (hA : HasSubdetBound A 2) (b : m → ℤ) {x : n → ℚ}
    (hx : IsBasicSolution (hkSystem A) (Sum.elim b 0) x) : ∀ j, ∃ z : ℤ, 2 * x j = z := by
  obtain ⟨d, hd1, hd2, hz⟩ := denominator_le_of_isBasicSolution (HasSubdetBound.hkSystem hA) hx
  intro j
  obtain ⟨z, hz⟩ := hz j
  interval_cases d
  · exact ⟨2 * z, by push_cast at hz ⊢; rw [← hz]; ring⟩
  · exact ⟨z, by push_cast at hz ⊢; exact hz⟩

/-! ## Section 3: The Subdeterminant Hierarchy on Concrete Matrices -/

/-- The `5 × 5` odd-cycle matrix `I + P` (with `P` the cyclic shift). -/
def oddCycle5 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => if j = i ∨ j = i + 1 then 1 else 0

/-- **Exact values of `Δ`.** `Δ(A_{R₁₀}) = Δ(A^{01}_{R₁₀}) = 1`, while the odd triangle, the
odd `5`-cycle, and the Fano binary matrix `F` all have `Δ = 2`. The Fano matrix contains the odd
triangle on its first three columns (minor `-2`). -/
theorem subdet_hierarchy_values :
    maxSubdet r10Matrix = 1 ∧ maxSubdet r10Matrix01 = 1 ∧ maxSubdet oddTriangle = 2 ∧
      maxSubdet oddCycle5 = 2 ∧ maxSubdet fanoBinaryRep = 2 ∧
      listDet fanoBinaryRep [0, 1, 2] [0, 1, 2] = -2 := by
  decide +kernel

/-! ## Section 4: Nearly Totally Unimodular Matrices -/

/-- The absolute value of a finite sum is at most the sum of absolute values. -/
theorem natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Append a single integer row `w` to a matrix `T`. -/
def appendRow {m n : Type*} (T : Matrix m n ℤ) (w : n → ℤ) : Matrix (m ⊕ Unit) n ℤ :=
  Matrix.fromRows T (Matrix.of fun _ j => w j)

/-- Square submatrices avoiding the appended row are submatrices of `T`. -/
theorem appendRow_det_le_of_isLeft {m n : Type*} {T : Matrix m n ℤ} {w : n → ℤ}
    (hT : T.IsTotallyUnimodular) {k : ℕ} (f : Fin k → m ⊕ Unit) (g : Fin k → n)
    (hf : f.Injective) (hg : g.Injective) (hl : ∀ i, (f i).isLeft) :
    ((appendRow T w).submatrix f g).det.natAbs ≤ 1 := by
  let f' : Fin k → m := fun i => (f i).getLeft (hl i)
  have hff : ∀ i, f i = Sum.inl (f' i) := fun i => by simp [f']
  have hsub : (appendRow T w).submatrix f g = T.submatrix f' g := by
    ext i j
    simp [appendRow, hff i]
  have hf' : f'.Injective := fun a b hab => hf (by rw [hff a, hff b, hab])
  rw [hsub]
  exact (isTotallyUnimodular_iff_hasSubdetBound_one T).mp hT k f' g hf' hg

/-- **Nearly totally unimodular bound.** If `T` is totally unimodular and `w` is any integer row,
then every square subdeterminant of `[T; w]` has absolute value at most `max 1 ‖w‖₁`. Removing
one row yields a totally unimodular matrix, which is the simplest instance of the nearly totally
unimodular matrices studied by Aprile, Fiorini, Joret, Kober, Seweryn, Weltge, and Yuditsky. -/
theorem appendRow_hasSubdetBound {m n : Type*} [Fintype n] {T : Matrix m n ℤ} (w : n → ℤ)
    (hT : T.IsTotallyUnimodular) :
    HasSubdetBound (appendRow T w) (max 1 (∑ j, (w j).natAbs)) := by
  intro k f g hf hg
  by_cases hl : ∀ i, (f i).isLeft
  · exact (appendRow_det_le_of_isLeft hT f g hf hg hl).trans (le_max_left _ _)
  push Not at hl
  obtain ⟨i₀, hi₀⟩ := hl
  have hfi : f i₀ = Sum.inr () := by
    cases h : f i₀ with
    | inl a => simp [h] at hi₀
    | inr u => cases u; rfl
  cases k with
  | zero => exact i₀.elim0
  | succ k =>
    rw [Matrix.det_succ_row _ i₀]
    have hminor : ∀ x : Fin (k + 1),
        (((appendRow T w).submatrix f g).submatrix i₀.succAbove x.succAbove).det.natAbs ≤ 1 := by
      intro x
      rw [Matrix.submatrix_submatrix]
      refine appendRow_det_le_of_isLeft hT _ _ (hf.comp Fin.succAbove_right_injective)
        (hg.comp Fin.succAbove_right_injective) fun i => ?_
      cases h : f (i₀.succAbove i) with
      | inl a => simp [h]
      | inr u =>
        exfalso
        have : f (i₀.succAbove i) = f i₀ := by rw [h, hfi]
        exact Fin.succAbove_ne i₀ i (hf this)
    have hterm : ∀ x : Fin (k + 1),
        ((-1) ^ ((i₀ : ℕ) + x) * ((appendRow T w).submatrix f g) i₀ x *
          (((appendRow T w).submatrix f g).submatrix i₀.succAbove x.succAbove).det).natAbs ≤
        (w (g x)).natAbs := by
      intro x
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
      simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Matrix.submatrix_apply, hfi,
        appendRow, Matrix.fromRows_apply_inr, Matrix.of_apply]
      calc _ ≤ (w (g x)).natAbs * 1 := Nat.mul_le_mul le_rfl (hminor x)
        _ = _ := mul_one _
    have hsum : ∑ x : Fin (k + 1), (w (g x)).natAbs ≤ ∑ j, (w j).natAbs := by
      classical
      rw [← Finset.sum_image (f := fun j => (w j).natAbs) (fun a _ b _ hab => hg hab)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    calc _ ≤ ∑ x : Fin (k + 1), ((-1) ^ ((i₀ : ℕ) + x) * ((appendRow T w).submatrix f g) i₀ x *
          (((appendRow T w).submatrix f g).submatrix i₀.succAbove x.succAbove).det).natAbs :=
          natAbs_finset_sum_le _ _
      _ ≤ ∑ x : Fin (k + 1), (w (g x)).natAbs := Finset.sum_le_sum fun x _ => hterm x
      _ ≤ ∑ j, (w j).natAbs := hsum
      _ ≤ _ := le_max_right _ _

/-- The bound of `appendRow_hasSubdetBound` is attained: appending the row `(1, 1)` to the
totally unimodular row `(1, -1)` gives determinant `2 = ‖(1, 1)‖₁`. -/
theorem appendRow_bound_sharp :
    listDet (Matrix.of ![![1, -1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℤ) [0, 1] [0, 1] = 2 ∧
      (Matrix.of ![![1, -1]] : Matrix (Fin 1) (Fin 2) ℤ).IsTotallyUnimodular := by
  refine ⟨by decide +kernel, ?_⟩
  rw [isTotallyUnimodular_iff_check]
  decide +kernel

/-! ## Section 5: Chvátal–Gomory Rank of the Odd Triangle -/

/-- The edge inequality `x_i + x_j ≤ 1`, written as `-x_i - x_j ≥ -1`. -/
def edgeIneq (i j : Fin 3) : CPLineq 3 :=
  ⟨fun v => if v = i ∨ v = j then -1 else 0, -1⟩

/-- The fractional stable-set system of the triangle: `x_i + x_j ≤ 1` for its three edges. Its
constraint matrix is `oddTriangle`. -/
def trianglePolySystem : PolySystem 3 :=
  [edgeIneq 0 1, edgeIneq 1 2, edgeIneq 0 2]

/-- The all-halves point. -/
def halfPoint : Fin 3 → ℚ := fun _ => 1 / 2

/-- The odd-cycle inequality `x_0 + x_1 + x_2 ≤ 1`, written as `-x_0 - x_1 - x_2 ≥ -1`. -/
def oddCycleCut : CPLineq 3 :=
  ⟨fun _ => -1, -1⟩

/-- The odd-cycle inequality is a rank-`1` Chvátal–Gomory cut: it is `⌈(sum of the three edge
inequalities) / 2⌉`. -/
theorem oddCycleCut_mem_cgClosure_one : CGClosure 1 trianglePolySystem oddCycleCut := by
  have hsum : CGClosure 0 trianglePolySystem
      (((edgeIneq 0 1).add (edgeIneq 1 2)).add (edgeIneq 0 2)) :=
    .add (.add (.mem (by simp [trianglePolySystem])) (.mem (by simp [trianglePolySystem])))
      (.mem (by simp [trianglePolySystem]))
  have hcut : oddCycleCut = (((edgeIneq 0 1).add (edgeIneq 1 2)).add (edgeIneq 0 2)).div 2 :=
    CPLineq.ext (by decide) (by decide)
  rw [hcut]
  exact ConicClosure.mem (CGStep.div 2 (by norm_num) (by decide) hsum)

/-- **The odd triangle has Chvátal–Gomory rank at least `1`.** The half-integral vertex
`(1/2, 1/2, 1/2)` of the fractional triangle system survives round `0` (it is an LP solution) but
is cut off in round `1` by the odd-cycle inequality, while every integral solution survives every
round. Contrast `hoffman_kruskal_integral_vertices`: for totally unimodular systems every vertex
is integral, so the Chvátal–Gomory closure is not needed at all (rank `0`). -/
theorem triangle_cg_rank_ge_one :
    HalfIntegral halfPoint ∧ CGPolytope 0 trianglePolySystem halfPoint ∧
      ¬ CGPolytope 1 trianglePolySystem halfPoint ∧
      (∀ r (a : Assignment 3), IntSol trianglePolySystem a →
        CGPolytope r trianglePolySystem (assignToRat a)) := by
  refine ⟨fun i => Or.inr (Or.inl rfl), ?_, ?_, fun r a ha => intSol_subset_cgPolytope r ha⟩
  · rw [cgPolytope_zero_iff_fracSol]
    refine ⟨fun i => ⟨by norm_num [halfPoint], by norm_num [halfPoint]⟩, fun l hl => ?_⟩
    simp only [trianglePolySystem, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;>
      simp [cpHoldsQ, cpLhsQ, edgeIneq, halfPoint, ratSum, List.finRange] <;> norm_num
  · intro h
    have := h.2 oddCycleCut oddCycleCut_mem_cgClosure_one
    simp [cpHoldsQ, cpLhsQ, oddCycleCut, halfPoint, ratSum, List.finRange] at this
    norm_num at this

/-! ## Section 6: Rank `1` Does Not Imply Small Linear Extended Formulations -/

/-- **`CG` rank `1` versus extension complexity for perfect matchings.** For every `n`, the rank-`1`
Chvátal–Gomory closure of the fractional perfect-matching system satisfies every Edmonds blossom
inequality; on `K₆` the closure is strictly smaller than the LP (the two-triangle half point
survives round `0` but not round `1`). Nevertheless every nonnegative factorization of the
`K₆` matching slack matrix restricted to its fooling set has rank at least `10`, and, under
Rothvoß's rectangle inequality, every LP extended formulation of `PM(K_{2n})` has size at least
`exp(δ n) / n`. So Chvátal–Gomory rank `1` does not give polynomial-size LP extended
formulations. -/
theorem cg_rank_one_vs_extension_complexity :
    (∀ (n : Nat) (x : Fin (PNP.RothvossMatchingPolytopeEFLBCore.edgeCount2 n) → ℚ),
      CGPolytope 1 (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem n) x →
      ∀ U : Finset (Fin (2 * n)), Odd U.card →
        cpHoldsQ (PNP.RothvossMatchingPolytopeEFLBCore.blossomCutIneq n U) x) ∧
      (CGPolytope 0 (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
          PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf ∧
        ¬ CGPolytope 1 (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
          PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf) ∧
      (∀ k, PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
          PNP.RothvossMatchingPolytopeEFLBCore.k6Slack10 k → 10 ≤ k) ∧
      (∀ {n rCut k r : Nat} {δ : ℝ}, 1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut →
        rCut + k ≤ 2 * n → PNP.RothvossMatchingPolytopeEFLBCore.RothvossRectInequality n rCut k δ →
        ∀ (eU : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)
          (eM : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n),
          PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
            (fun i j => (PNP.RothvossMatchingPolytopeEFLBCore.matchingSlack (eU i).val (eM j) : ℝ))
            r →
          Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) := by
  obtain ⟨h0, _, h1⟩ := PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem_cgRank_eq_one_K6
  exact ⟨fun n _ hx U hU =>
      PNP.RothvossMatchingPolytopeEFLBCore.cgPolytope_one_satisfies_all_blossom_cuts n hx U hU,
    ⟨h0, h1⟩, fun _ F => PNP.RothvossMatchingPolytopeEFLBCore.k6_matching_slack_fooling_ten F,
    fun hn hk hr hk401 hkr hb hR eU eM F =>
      PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb hn hk hr hk401 hkr hb hR
        eU eM F⟩

/-! ## Section 7: Non-Representable Matroids -/

/-- **The Vámos matroid has no rational representation**, so in particular it is not the column
matroid of any totally unimodular or bounded-subdeterminant integer matrix: for every vector
assignment `w : Fin 8 → (Fin r → ℚ)`, the ranks of spans differ from the Vámos rank function on
some set. -/
theorem vamos_no_rational_representation (r : ℕ) (w : Fin 8 → (Fin r → ℚ)) :
    ¬ (∀ S : Finset (Fin 8), Module.finrank ℚ ↥(Submodule.span ℚ (w '' (S : Set (Fin 8)))) =
      PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid.rankOf S) :=
  PNP.AHKChowRingAndBrandenIngletonCore.vamos_not_linear_representable ℚ (Fin r → ℚ) w

end PNP.BoundedSubdeterminantAndCGRankFrontierCore
