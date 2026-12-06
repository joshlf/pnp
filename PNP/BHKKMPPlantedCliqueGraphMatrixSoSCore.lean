/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBvHFreeMatrixConcentrationCore
import PNP.SumOfSquaresCoreAndDuality
import PNP.AtseriasHakoniemiSizeDegree
import PNP.BISIndependentSetCNFCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Graph Matrices, Planted-Clique Pseudo-Moments, and Sum-of-Squares Transfer

This module collects the finite and conditional parts of the sum-of-squares (`SoS`) lower-bound
programme for planted clique of Barak, Hopkins, Kelner, Kothari, Moitra, and Potechin (BHKKMP).

1. **Shapes, graph matrices, and minimum vertex separators.** A shape `α` has vertices
   `0, …, nv - 1`, boundary lists `U_α`, `V_α`, and an edge list `E_α`. `Shape.mvsSize`
   computes the minimum size of a vertex separator between `U_α` and `V_α` by exhaustive search,
   and `Shape.ampTwiceExponent = |V(α)| - |S_min|` is twice the exponent of `n` in the
   Ahn–Medarametla–Potechin norm bound `‖M_α‖ ≤ Õ(n^((|V(α)| - |S_min|) / 2))`. The single-edge
   shape has exponent `1 / 2` (the Wigner `2√n` scale), while the two-edge path has exponent `1`
   and a degree-two chaos as entry (`pathShape_entry_eq`, `pathShape_entry_not_affine`), so it is
   outside the scope of linear matrix concentration.
2. **Degree-two planted-clique pseudo-moments.** For vertex indicators `x_i` and signed adjacency
   `χ`, the Feige–Krauthgamer truncation (`T ⊆ I`) gives `Ẽ[x_i] = p`,
   `Ẽ[x_i x_j] = p² (1 + χ_{ij})` with `p = k / n`. Its moment form satisfies the exact Schur
   identity `fkForm_eq`, is positive semidefinite whenever `p (1 - λ_min(χ)) ≤ 1`
   (`fkForm_nonneg`), and fails to be whenever an eigenvector orthogonal to `1` violates it
   (`fkForm_neg`); hence the critical clique size is `k_crit = n / (1 - λ_min(χ)) ≈ -n / λ_min`.
   On the `4 × 4` rook graph (`n = 16`, `λ_min(χ) = -3`, `ω = 4`) the truncation is positive
   semidefinite for `k ≤ 4` (`rook_fk_psd`) and not for `k = 5` (`rook_fk_not_psd`), whereas the
   naive pseudo-calibration truncated to `|I ∪ V(T)| ≤ 2` already fails at `k = 3` and has
   `Ẽ[1] < 0` at `k = 4` (`rook_naive_not_psd`); `rook_integer_witnesses` repeats these
   witnesses as choice-free integer computations.
3. **A genuine degree-two pseudo-expectation for `cliqueCNF`.** The uniform average over the
   `n` assignments in which every slot selects the same vertex is a degree-`2`
   `SoSPseudoExpectation` for `cliqueCNF G k` for every graph `G` on `n ≥ 2` vertices
   (`cliqueDegreeTwoPseudo`), so every `SoS` refutation of `cliqueCNF G k` has degree at least
   `3` (`clique_sos_degree_ge_three`). The same object exists when `G` contains a `k`-clique, so
   degree-two pseudo-expectations do not certify clique-freeness.
4. **Conditional transfer.** Any degree-`D` pseudo-expectation for `cliqueCNF G k` (the object
   BHKKMP construct by pseudo-calibration for typical `G ~ G(n, 1/2)` and
   `k ≤ n^(1/2 - O(√(D / log n)))`) excludes `SoS` refutations of degree at most `D`
   (`certificate_blocks_degree`) and, through the Atserias–Hakoniemi size–degree trade-off,
   forces monomial size `2^(((D - 2) / 4)² / (2 (k n + D)))` (`certificate_size_lb`). The
   clique-size threshold never exceeds `√n` (`bhkkmpCliqueSize_le_sqrt`).

## Scope

The BHKKMP construction itself (positivity of the pseudo-calibrated moment matrix for random
graphs), the Ahn–Medarametla–Potechin norm bounds, and all probabilistic statements are not
formalized; `BHKKMPPseudocalibrationStatement` names the statement whose hypotheses are needed by
the transfer theorems. Whether planted cliques of size `o(√n)` can be found in polynomial time,
and whether Frege or extended Frege have short refutations of `cliqueCNF` for random graphs,
remain open; nothing here bears on `P` versus `NP` or proves Frege lower bounds.

## References

- Boaz Barak, Samuel B. Hopkins, Jonathan Kelner, Pravesh K. Kothari, Ankur Moitra, and Aaron
  Potechin (2019), *"A nearly tight sum-of-squares lower bound for the planted clique problem"*,
  *SIAM J. Comput.* 48(2):687–735 (`doi:10.1137/17M1138236`; conf. *FOCS 2016*;
  `arXiv:1604.03084`).
- Kwangjun Ahn, Dhruv Medarametla, and Aaron Potechin (2016), *"Graph matrices: norm bounds and
  applications"*, `arXiv:1604.03423`.
- Aaron Potechin and Goutham Rajendran (2020), *"Machinery for proving sum-of-squares lower bounds
  on certification problems"*, `arXiv:2011.04253`.
- Uriel Feige and Robert Krauthgamer (2000), *"Finding and certifying a large hidden clique in a
  semirandom graph"*, *Random Structures Algorithms* 16(2):195–208.
- Albert Atserias and Tuomas Hakoniemi (2019), *"Size-degree trade-offs for sums-of-squares and
  Positivstellensatz proofs"*, *CCC 2019*.
-/

namespace PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BISIndependentSetCNFCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_map)
open PNP.BBvHFreeMatrixConcentrationCore (IsAffineOnSigns degree_two_chaos_not_affine)

/-! ## Section 1: Shapes, Graph Matrices, and Minimum Vertex Separators -/

/-- A shape: vertices `0, …, nv - 1`, left boundary `U`, right boundary `V`, and edges `E`. -/
structure Shape where
  -- Number of vertices.
  nv : ℕ
  -- Left boundary vertices `U_α`.
  U : List ℕ
  -- Right boundary vertices `V_α`.
  V : List ℕ
  -- Undirected edges.
  E : List (ℕ × ℕ)

/-- Neighbours of `x` in the shape. -/
def Shape.nbrs (α : Shape) (x : ℕ) : List ℕ :=
  α.E.filterMap fun e => if e.1 = x then some e.2 else if e.2 = x then some e.1 else none

/-- One breadth-first step from the reached set `R`, never entering `S`. -/
def Shape.reachStep (α : Shape) (S R : List ℕ) : List ℕ :=
  R ++ (R.flatMap α.nbrs).filter fun y => !(S.contains y) && !(R.contains y)

/-- Vertices reachable from `U_α \ S` by paths avoiding `S`. -/
def Shape.reach (α : Shape) (S : List ℕ) : List ℕ :=
  (α.reachStep S)^[α.nv] (α.U.filter fun u => !(S.contains u))

/-- `S` separates `U_α` from `V_α`: every path from `U_α` to `V_α` meets `S`. -/
def Shape.separates (α : Shape) (S : List ℕ) : Bool := (α.reach S).all fun x => !(α.V.contains x)

/-- The minimum size of a vertex separator between `U_α` and `V_α`, by exhaustive search. -/
def Shape.mvsSize (α : Shape) : ℕ :=
  ((List.range α.nv).sublists.filter α.separates).foldl (fun m S => min m S.length) α.nv

/-- Twice the exponent of `n` in the norm bound `‖M_α‖ ≤ Õ(n^((|V(α)| - |S_min|) / 2))` for
shapes without isolated middle vertices. -/
def Shape.ampTwiceExponent (α : Shape) : ℕ := α.nv - α.mvsSize

/-- The single-edge shape `U = {0}`, `V = {1}`: its graph matrix is the signed adjacency matrix. -/
def edgeShape : Shape := ⟨2, [0], [1], [(0, 1)]⟩

/-- The two-edge path shape `0 - 1 - 2` with `U = {0}`, `V = {2}`. -/
def pathShape : Shape := ⟨3, [0], [2], [(0, 1), (1, 2)]⟩

/-- The complete bipartite shape between `U = {0, 1}` and `V = {2, 3}`. -/
def bicliqueShape : Shape := ⟨4, [0, 1], [2, 3], [(0, 2), (0, 3), (1, 2), (1, 3)]⟩

/-- The `Z`-shape `0 - 2 - 1 - 3` with `U = {0, 1}`, `V = {2, 3}`. -/
def zShape : Shape := ⟨4, [0, 1], [2, 3], [(0, 2), (1, 2), (1, 3)]⟩

/-- The trivial shape with `U = V = {0}` and no edges (the identity graph matrix). -/
def trivialShape : Shape := ⟨1, [0], [0], []⟩

/-- **Minimum vertex separators and norm exponents.** Separator sizes `1, 1, 2, 2, 1` and doubled
exponents `1, 2, 2, 2, 0` for the edge, path, biclique, `Z`, and trivial shapes: the edge shape
has norm `Θ(√n)`, the path and biclique shapes `Õ(n)`, and the trivial shape `O(1)`. -/
theorem shape_mvs_values :
    [edgeShape, pathShape, bicliqueShape, zShape, trivialShape].map Shape.mvsSize =
        [1, 1, 2, 2, 1] ∧
      [edgeShape, pathShape, bicliqueShape, zShape, trivialShape].map Shape.ampTwiceExponent =
        [1, 2, 2, 2, 0] := by
  decide

/-- Separation of boundary vertices is necessary: `∅` does not separate the edge shape, while
`{0}` and `{1}` do. -/
theorem edgeShape_separators :
    edgeShape.separates [] = false ∧ edgeShape.separates [0] = true ∧
      edgeShape.separates [1] = true := by
  decide

/-- All injective labelings of `nv` shape vertices by `{0, …, n - 1}`, as lists. -/
def injLabelings (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | nv + 1 => (injLabelings n nv).flatMap fun l =>
      ((List.range n).filter fun x => !(l.contains x)).map fun x => l ++ [x]

/-- The graph-matrix entry `M_α[I, J] = ∑_σ ∏_{e ∈ E_α} χ(σ(e))` over injective labelings `σ`
with `σ(U_α) = I` and `σ(V_α) = J`, for an edge-weight function `χ` with values in a commutative
ring. -/
def graphMatrixEntry {R : Type} [CommRing R] (α : Shape) (n : ℕ) (χ : ℕ → ℕ → R)
    (I J : List ℕ) : R :=
  (((injLabelings n α.nv).filter fun σ =>
      α.U.map (σ.getD · 0) == I && α.V.map (σ.getD · 0) == J).map fun σ =>
    (α.E.map fun e => χ (σ.getD e.1 0) (σ.getD e.2 0)).prod).sum

/-- The two edge signs `s₀ = χ(0, 1)` and `s₁ = χ(1, 2)` on `{0, 1, 2}` (all other pairs `1`). -/
def twoEdgeSigns {R : Type} [CommRing R] (s₀ s₁ : R) (x y : ℕ) : R :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then s₀
  else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then s₁ else 1

/-- The labelings of the path shape on three vertices fixing `0 ↦ 0` and `2 ↦ 2`. -/
theorem pathShape_labelings :
    ((injLabelings 3 pathShape.nv).filter fun σ =>
      pathShape.U.map (σ.getD · 0) == [0] && pathShape.V.map (σ.getD · 0) == [2]) =
        [[0, 1, 2]] := by
  decide

/-- **The path shape has a degree-two chaos entry.** On three vertices,
`M_path[0, 2] = χ(0, 1) χ(1, 2)`. -/
theorem pathShape_entry_eq {R : Type} [CommRing R] (s₀ s₁ : R) :
    graphMatrixEntry pathShape 3 (twoEdgeSigns s₀ s₁) [0] [2] = s₀ * s₁ := by
  unfold graphMatrixEntry
  rw [pathShape_labelings]
  simp [pathShape, twoEdgeSigns]

/-- **Path-shape entries are not linear.** As a function of the two edge signs, the entry
`M_path[0, 2]` is not affine, so the path-shape graph matrix is not a linear matrix model in the
edge variables. -/
theorem pathShape_entry_not_affine :
    ¬ IsAffineOnSigns (fun g : Fin 2 → ℚ =>
      graphMatrixEntry pathShape 3 (twoEdgeSigns (g 0) (g 1)) [0] [2]) := by
  simp only [pathShape_entry_eq]
  exact degree_two_chaos_not_affine

/-- A sign pattern on `{0, 1, 2, 3}` used in the graph-matrix examples. -/
def sampleSigns (x y : ℕ) : ℤ := if (x + y) % 3 = 0 then -1 else 1

/-- **The edge shape is the signed adjacency matrix.** On four vertices, `M_edge[u, v] = χ(u, v)`
for `u ≠ v` and `0` on the diagonal; this is linear in the edge signs. -/
theorem edgeShape_entries :
    (List.range 4).all (fun u => (List.range 4).all fun v =>
      graphMatrixEntry edgeShape 4 sampleSigns [u] [v] ==
        if u = v then 0 else sampleSigns u v) = true := by
  decide

/-- **The path shape squares the signed adjacency.** On four vertices,
`M_path[u, v] = ∑_{w ∉ {u, v}} χ(u, w) χ(w, v)` for `u ≠ v`. -/
theorem pathShape_entries :
    (List.range 4).all (fun u => (List.range 4).all fun v =>
      u == v || graphMatrixEntry pathShape 4 sampleSigns [u] [v] ==
        ((List.range 4).filter fun w => w != u && w != v).foldr
          (fun w acc => sampleSigns u w * sampleSigns w v + acc) 0) = true := by
  decide

/-! ## Section 2: Degree-Two Planted-Clique Pseudo-Moments -/

section PseudoMoments

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The quadratic form `(a, v)ᵀ M (a, v)` of the Feige–Krauthgamer degree-two moment matrix with
`Ẽ[1] = 1`, `Ẽ[x_i] = p`, and `Ẽ[x_i x_j] = p² (1 + χ_{ij})` for `i ≠ j` (`T ⊆ I` truncation). -/
def fkForm (p : ℚ) (χ : ι → ι → ℚ) (a : ℚ) (v : ι → ℚ) : ℚ :=
  a ^ 2 + 2 * a * p * ∑ i, v i + p * ∑ i, v i ^ 2 +
    p ^ 2 * ∑ i, ∑ j, (if i = j then 0 else 1 + χ i j) * v i * v j

/-- The signed-adjacency quadratic form `vᵀ χ v`. -/
def chiForm (χ : ι → ι → ℚ) (v : ι → ℚ) : ℚ := ∑ i, ∑ j, χ i j * v i * v j

/-- **Schur identity.** If `χ` vanishes on the diagonal then
`fkForm = (a + p ∑ v)² + p (1 - p) ∑ v² + p² vᵀ χ v`. -/
theorem fkForm_eq (p : ℚ) (χ : ι → ι → ℚ) (hχ : ∀ i, χ i i = 0) (a : ℚ) (v : ι → ℚ) :
    fkForm p χ a v =
      (a + p * ∑ i, v i) ^ 2 + p * (1 - p) * ∑ i, v i ^ 2 + p ^ 2 * chiForm χ v := by
  have hsplit : ∑ i, ∑ j, (if i = j then 0 else 1 + χ i j) * v i * v j =
      (∑ i, v i) ^ 2 - ∑ i, v i ^ 2 + chiForm χ v := by
    have hterm : ∀ i j, (if i = j then 0 else 1 + χ i j) * v i * v j =
        v i * v j + χ i j * v i * v j - (if i = j then v i * v j else 0) := by
      intro i j
      by_cases h : i = j
      · subst h
        simp [hχ]
      · simp [h]
        ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, chiForm]
    rw [sq, Finset.sum_mul_sum]
    simp only [sq]
    ring
  unfold fkForm
  rw [hsplit]
  ring

/-- **Feige–Krauthgamer positivity.** If `vᵀ χ v ≥ -λ ‖v‖²` for all `v`, `p ≥ 0`, and
`p (1 + λ) ≤ 1`, then the degree-two moment form is nonnegative. -/
theorem fkForm_nonneg {p lam : ℚ} {χ : ι → ι → ℚ} (hχ : ∀ i, χ i i = 0)
    (hmin : ∀ v : ι → ℚ, -lam * ∑ i, v i ^ 2 ≤ chiForm χ v) (hp : 0 ≤ p)
    (hcrit : p * (1 + lam) ≤ 1) (a : ℚ) (v : ι → ℚ) : 0 ≤ fkForm p χ a v := by
  rw [fkForm_eq p χ hχ]
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have h1 : p ^ 2 * (-lam * ∑ i, v i ^ 2) ≤ p ^ 2 * chiForm χ v :=
    mul_le_mul_of_nonneg_left (hmin v) (sq_nonneg p)
  have h2 : 0 ≤ p * (1 - p - p * lam) * ∑ i, v i ^ 2 := by
    apply mul_nonneg _ hs
    apply mul_nonneg hp
    linarith
  nlinarith [sq_nonneg (a + p * ∑ i, v i)]

/-- **Failure above the threshold.** If `v` is orthogonal to the all-ones vector (`∑ v = 0`),
has `‖v‖² > 0`, and attains `vᵀ χ v = -λ ‖v‖²`, then for `p > 0` with `p (1 + λ) > 1` the
moment form is negative at `(0, v)`. -/
theorem fkForm_neg {p lam : ℚ} {χ : ι → ι → ℚ} (hχ : ∀ i, χ i i = 0) {v : ι → ℚ}
    (hsum : ∑ i, v i = 0) (heig : chiForm χ v = -lam * ∑ i, v i ^ 2) (hv : 0 < ∑ i, v i ^ 2)
    (hp : 0 < p) (hcrit : 1 < p * (1 + lam)) : fkForm p χ 0 v < 0 := by
  rw [fkForm_eq p χ hχ, hsum, heig]
  have : p * (1 - p - p * lam) < 0 := mul_neg_of_pos_of_neg hp (by linarith)
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- The FK pseudo-moments respect the clique constraints: `Ẽ[x_i x_j] = 0` on non-edges
(`χ_{ij} = -1`). -/
theorem fk_nonedge_zero (p : ℚ) {χ : ι → ι → ℚ} {i j : ι} (h : χ i j = -1) :
    p ^ 2 * (1 + χ i j) = 0 := by
  rw [h]
  ring

/-- The quadratic form of the naive pseudo-calibrated moment matrix truncated to
`|I ∪ V(T)| ≤ 2`: `Ẽ[1] = 1 + p² ∑_{i<j} χ_{ij}`, `Ẽ[x_i] = p + p² ∑_j χ_{ij}`, and
`Ẽ[x_i x_j] = p² (1 + χ_{ij})`. -/
def naiveForm (p : ℚ) (χ : ι → ι → ℚ) (a : ℚ) (v : ι → ℚ) : ℚ :=
  (1 + p ^ 2 / 2 * ∑ i, ∑ j, χ i j) * a ^ 2 +
    2 * a * ∑ i, (p + p ^ 2 * ∑ j, χ i j) * v i +
    ∑ i, (p + p ^ 2 * ∑ j, χ i j) * v i ^ 2 +
    p ^ 2 * ∑ i, ∑ j, (if i = j then 0 else 1 + χ i j) * v i * v j

end PseudoMoments

/-! ### The `4 × 4` rook graph (`n = 16`) -/

/-- Signed adjacency of the `4 × 4` rook graph: `+1` for distinct cells in a common row or
column, `-1` for other distinct cells, `0` on the diagonal. -/
def rookChi (a b : Fin 4 × Fin 4) : ℚ :=
  if a = b then 0 else if a.1 = b.1 ∨ a.2 = b.2 then 1 else -1

/-- The rook signed adjacency vanishes on the diagonal. -/
theorem rookChi_diag (a : Fin 4 × Fin 4) : rookChi a a = 0 := by simp [rookChi]

/-- **Spectral bound for the rook graph.** `vᵀ χ v + 3 ‖v‖²` is half the sum of squared
differences of row sums plus that of column sums, so `λ_min(χ) ≥ -3`. -/
theorem rookChi_form_bound (v : Fin 4 × Fin 4 → ℚ) :
    -3 * ∑ i, v i ^ 2 ≤ chiForm rookChi v := by
  have key : chiForm rookChi v + 3 * ∑ i, v i ^ 2 =
      (1 / 2) * (((∑ j, v (0, j)) - ∑ j, v (1, j)) ^ 2 + ((∑ j, v (0, j)) - ∑ j, v (2, j)) ^ 2 +
        ((∑ j, v (0, j)) - ∑ j, v (3, j)) ^ 2 + ((∑ j, v (1, j)) - ∑ j, v (2, j)) ^ 2 +
        ((∑ j, v (1, j)) - ∑ j, v (3, j)) ^ 2 + ((∑ j, v (2, j)) - ∑ j, v (3, j)) ^ 2) +
      (1 / 2) * (((∑ i, v (i, 0)) - ∑ i, v (i, 1)) ^ 2 + ((∑ i, v (i, 0)) - ∑ i, v (i, 2)) ^ 2 +
        ((∑ i, v (i, 0)) - ∑ i, v (i, 3)) ^ 2 + ((∑ i, v (i, 1)) - ∑ i, v (i, 2)) ^ 2 +
        ((∑ i, v (i, 1)) - ∑ i, v (i, 3)) ^ 2 + ((∑ i, v (i, 2)) - ∑ i, v (i, 3)) ^ 2) := by
    simp only [chiForm, Fintype.sum_prod_type, Fin.sum_univ_four, rookChi, Prod.mk.injEq]
    norm_num
    ring
  have hnn : 0 ≤ chiForm rookChi v + 3 * ∑ i, v i ^ 2 := by
    rw [key]
    positivity
  linarith

/-- **Rook graph, `k ≤ 4`.** With `n = 16` and `p = k / 16 ≤ 1 / 4`, the Feige–Krauthgamer
degree-two moment matrix is positive semidefinite. -/
theorem rook_fk_psd {p : ℚ} (hp : 0 ≤ p) (hp4 : p ≤ 1 / 4) (a : ℚ) (v : Fin 4 × Fin 4 → ℚ) :
    0 ≤ fkForm p rookChi a v :=
  fkForm_nonneg rookChi_diag rookChi_form_bound hp (by linarith) a v

/-- The rectangle vector `e₀₀ - e₀₁ - e₁₀ + e₁₁`, an eigenvector of the rook signed adjacency
with eigenvalue `-3` orthogonal to the all-ones vector. -/
def rookRect (a : Fin 4 × Fin 4) : ℚ :=
  if a = (0, 0) ∨ a = (1, 1) then 1 else if a = (0, 1) ∨ a = (1, 0) then -1 else 0

/-- The rectangle vector has sum `0`, norm `4`, and Rayleigh quotient `-3`. -/
theorem rookRect_facts :
    ∑ a, rookRect a = 0 ∧ ∑ a, rookRect a ^ 2 = 4 ∧
      chiForm rookChi rookRect = -3 * ∑ a, rookRect a ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [chiForm, Fintype.sum_prod_type, Fin.sum_univ_four, rookChi, rookRect,
      Prod.mk.injEq] <;> norm_num

/-- **Rook graph, `k = 5`.** With `p = 5 / 16 > 1 / 4`, the Feige–Krauthgamer moment matrix is not
positive semidefinite: the rectangle vector is a negative direction. The rook graph has clique
number `4`, so the exact threshold `k_crit = 16 / (1 + 3) = 4` is attained. -/
theorem rook_fk_not_psd : fkForm (5 / 16) rookChi 0 rookRect < 0 :=
  fkForm_neg rookChi_diag rookRect_facts.1 rookRect_facts.2.2 (by rw [rookRect_facts.2.1]; norm_num)
    (by norm_num) (by norm_num)

/-- **Naive truncation fails at `n = 16`.** The pseudo-calibrated moments truncated to
`|I ∪ V(T)| ≤ 2` are not positive semidefinite on the rook graph already at `k = 3`
(`p = 3 / 16`, rectangle direction), while the Feige–Krauthgamer truncation is; at `k = 4` the
naive `Ẽ[1] = 1 - 24 p²` is even negative. The degree-dependent correction `p² ∑_j χ_{ij} = -3p²`
shrinks the diagonal `Ẽ[x_i]` below what positivity needs. -/
theorem rook_naive_not_psd :
    naiveForm (3 / 16) rookChi 0 rookRect < 0 ∧ 0 < fkForm (3 / 16) rookChi 0 rookRect ∧
      naiveForm (1 / 4) rookChi 1 0 < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [naiveForm, fkForm, Fintype.sum_prod_type, Fin.sum_univ_four, rookChi, rookRect,
      Prod.mk.injEq, Pi.zero_apply] <;> norm_num

/-! ### Choice-free integer witnesses on the rook graph

The following list-based integer versions of the two moment forms (scaled by `256` and `512`
to clear the denominators of `p = k / 16`) involve only `List`, `ℕ`, and `ℤ`, so the kernel
checks them by evaluation without any appeal to choice. -/

/-- The sixteen cells of the `4 × 4` grid. -/
def rookCellList : List (ℕ × ℕ) := (List.range 4).flatMap fun i => (List.range 4).map fun j => (i, j)

/-- Integer signed adjacency of the rook graph on `rookCellList`. -/
def rookChiInt (a b : ℕ × ℕ) : ℤ := if a = b then 0 else if a.1 = b.1 ∨ a.2 = b.2 then 1 else -1

/-- The integer rectangle vector `e₀₀ - e₀₁ - e₁₀ + e₁₁`. -/
def rookRectInt (a : ℕ × ℕ) : ℤ :=
  if a = (0, 0) ∨ a = (1, 1) then 1 else if a = (0, 1) ∨ a = (1, 0) then -1 else 0

/-- `∑_{a ∈ cells} f a` over the rook cells. -/
def cellSum (f : ℕ × ℕ → ℤ) : ℤ := (rookCellList.map f).sum

/-- `256 ×` the Feige–Krauthgamer form at `p = k / 16` and `a = 0`:
`16 k ∑ v² + k² ∑_{a ≠ b} (1 + χ_{ab}) v_a v_b`. -/
def fkScaledInt (k : ℤ) (v : ℕ × ℕ → ℤ) : ℤ :=
  16 * k * cellSum (fun a => v a ^ 2) +
    k ^ 2 * cellSum (fun a => cellSum fun b => if a = b then 0 else (1 + rookChiInt a b) * v a * v b)

/-- `512 ×` the naive `|I ∪ V(T)| ≤ 2` form at `p = k / 16`, with `512 Ẽ[1] = 512 + k² ∑∑ χ`,
`512 Ẽ[x_a] = 32 k + 2 k² ∑_b χ_{ab}`, and `512 Ẽ[x_a x_b] = 2 k² (1 + χ_{ab})`. -/
def naiveScaledInt (k a0 : ℤ) (v : ℕ × ℕ → ℤ) : ℤ :=
  (512 + k ^ 2 * cellSum (fun a => cellSum fun b => rookChiInt a b)) * a0 ^ 2 +
    2 * a0 * cellSum (fun a => (32 * k + 2 * k ^ 2 * cellSum fun b => rookChiInt a b) * v a) +
    cellSum (fun a => (32 * k + 2 * k ^ 2 * cellSum fun b => rookChiInt a b) * v a ^ 2) +
    2 * k ^ 2 * cellSum (fun a => cellSum fun b =>
      if a = b then 0 else (1 + rookChiInt a b) * v a * v b)

/-- **Choice-free rook witnesses.** On the rook graph (`n = 16`): the Feige–Krauthgamer form is
positive in the rectangle direction at `k = 3` and negative at `k = 5`; the naive truncation is
negative in the rectangle direction at `k = 3`, and its `Ẽ[1]` is negative at `k = 4`. -/
theorem rook_integer_witnesses :
    0 < fkScaledInt 3 rookRectInt ∧ fkScaledInt 5 rookRectInt < 0 ∧
      naiveScaledInt 3 0 rookRectInt < 0 ∧ naiveScaledInt 4 1 (fun _ => 0) < 0 := by
  decide

/-! ## Section 3: A Degree-Two Pseudo-Expectation for `cliqueCNF` -/

/-- The assignment in which every slot `i` selects vertex `t`: `x_{i, v} = [v = t]`. -/
def diagAssign {k n : ℕ} (t : Fin n) : Assignment (k * n) := fun w => decide ((decodeIndVar w).2 = t)

/-- `diagAssign t` on the variable `x_{i, v}`. -/
theorem diagAssign_indVar {k n : ℕ} (t : Fin n) (i : Fin k) (v : Fin n) :
    diagAssign (k := k) t (indVar n i v) = decide (v = t) := by
  simp [diagAssign]

/-- The pseudo-moments: the uniform average of the monomial over the `n` assignments
`diagAssign t`. -/
def diagMono {k n : ℕ} (m : Monomial (k * n)) : ℚ :=
  (1 / n) * ∑ t : Fin n, monoEvalQ m (diagAssign t)

private theorem ratSum_finsetSum_comm {α : Type} {n : ℕ} (l : List α) (f : α → Fin n → ℚ) :
    ratSum l (fun x => ∑ t, f x t) = ∑ t, ratSum l (fun x => f x t) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [ratSum_cons, ih]
      rw [Finset.sum_add_distrib]

/-- The pseudo-expectation of `p` is the average of `p` over the assignments `diagAssign t`. -/
theorem evalLinearQ_diagMono {k n : ℕ} (p : QMLPoly (k * n)) :
    evalLinearQ diagMono p = (1 / n) * ∑ t : Fin n, p.evalQ (diagAssign t) := by
  unfold evalLinearQ diagMono QMLPoly.evalQ
  have h : ∀ mc : Monomial (k * n) × ℚ,
      mc.2 * ((1 / (n : ℚ)) * ∑ t : Fin n, monoEvalQ mc.1 (diagAssign t)) =
        (1 / n) * ∑ t : Fin n, mc.2 * monoEvalQ mc.1 (diagAssign t) := by
    intro mc
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp only [h]
  rw [ratSum_mul_left, ratSum_finsetSum_comm]

private theorem intSum_indicator_absent {n : ℕ} (t : Fin n) :
    ∀ l : List (Fin n), t ∉ l → intSum l (fun v => if v = t then 1 else 0) = 0
  | [], _ => rfl
  | x :: xs, h => by
      have hx : x ≠ t := fun hx => h (hx ▸ List.mem_cons_self ..)
      rw [intSum_cons, intSum_indicator_absent t xs (fun hm => h (List.mem_cons_of_mem _ hm))]
      simp [hx]

private theorem intSum_indicator_once {n : ℕ} (t : Fin n) :
    ∀ l : List (Fin n), l.Nodup → t ∈ l → intSum l (fun v => if v = t then 1 else 0) = 1
  | [], _, h => absurd h (List.not_mem_nil)
  | x :: xs, hnd, h => by
      rw [intSum_cons]
      have hnd' := List.nodup_cons.1 hnd
      by_cases hx : x = t
      · subst hx
        rw [intSum_indicator_absent x xs hnd'.1]
        simp
      · rw [intSum_indicator_once t xs hnd'.2 ((List.mem_cons.1 h).resolve_left (Ne.symm hx))]
        simp [hx]

/-- Under `diagAssign t`, the clause value of a slot-totality clause is `0`. -/
theorem totality_value {k n : ℕ} (i : Fin k) (t : Fin n) :
    (clausePoly (indTotalityClause n i)).eval (diagAssign t) = 0 := by
  rw [clausePoly_eval_eq]
  unfold indTotalityClause
  rw [intSum_map]
  have h : ∀ v : Fin n, (if (⟨indVar n i v, true⟩ : Lit (k * n)).eval (diagAssign t) then (1 : ℤ)
      else 0) = if v = t then 1 else 0 := by
    intro v
    simp [Lit.eval, diagAssign_indVar]
  simp only [h]
  rw [intSum_indicator_once t _ (List.nodup_finRange n) (List.mem_finRange t)]
  rfl

/-- Under `diagAssign t`, the conflict clause `¬x_{i, u} ∨ ¬x_{j, v}` has value
`[u ≠ t] + [v ≠ t] - 1`. -/
theorem conflict_value {k n : ℕ} (i j : Fin k) (u v t : Fin n) :
    ((clausePoly (indConflictClause n i j u v)).eval (diagAssign t) : ℚ) =
      1 - (if u = t then 1 else 0) - (if v = t then 1 else 0) := by
  rw [clausePoly_eval_eq]
  unfold indConflictClause
  simp only [intSum_cons, intSum_nil, Lit.eval, diagAssign_indVar]
  by_cases hu : u = t <;> by_cases hv : v = t <;> simp [hu, hv]

/-- Every clause of `cliqueCNF G k` is a totality clause or a conflict clause. -/
theorem mem_cliqueCNF {n k : ℕ} {G : SimpleGraphSpec n} {c : Clause (k * n)}
    (hc : c ∈ cliqueCNF G k) :
    (∃ i, c = indTotalityClause n i) ∨ ∃ i j u v, c = indConflictClause n i j u v := by
  unfold cliqueCNF indSetTotalityClauses cliqueConflictClauses at hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨i, rfl⟩
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨i, -, j, -, u, -, v, -, rfl⟩ := h
    exact Or.inr ⟨i, j, u, v, rfl⟩

/-- Clauses of `cliqueCNF` are nonempty when `n ≥ 1`. -/
theorem clauseAxDeg_cliqueCNF {n k : ℕ} (hn : 1 ≤ n) {G : SimpleGraphSpec n} {c : Clause (k * n)}
    (hc : c ∈ cliqueCNF G k) : clauseAxDeg c = 1 := by
  unfold clauseAxDeg
  rcases mem_cliqueCNF hc with ⟨i, rfl⟩ | ⟨i, j, u, v, rfl⟩
  · have : (indTotalityClause (k := k) n i).isEmpty = false := by
      unfold indTotalityClause
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [List.finRange_succ]
    simp [this]
  · simp [indConflictClause]

/-- The average clause value over the assignments `diagAssign t` is nonnegative for `n ≥ 2`. -/
theorem clause_average_nonneg {n k : ℕ} (hn : 2 ≤ n) {G : SimpleGraphSpec n}
    {c : Clause (k * n)} (hc : c ∈ cliqueCNF G k) :
    0 ≤ ∑ t : Fin n, ((clausePoly c).eval (diagAssign t) : ℚ) := by
  rcases mem_cliqueCNF hc with ⟨i, rfl⟩ | ⟨i, j, u, v, rfl⟩
  · simp [totality_value]
  · simp only [conflict_value]
    have hu : ∑ t : Fin n, (if u = t then (1 : ℚ) else 0) = 1 := by simp
    have hv : ∑ t : Fin n, (if v = t then (1 : ℚ) else 0) = 1 := by simp
    have hc : ∑ _t : Fin n, (1 : ℚ) = n := by simp
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu, hv, hc]
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith

/-- A polynomial of degree `0` evaluates to the same value on every assignment. -/
theorem evalQ_const_of_maxDeg_zero {N : ℕ} {r : QMLPoly N} (hr : r.maxDeg = 0)
    (a b : Assignment N) : r.evalQ a = r.evalQ b := by
  unfold QMLPoly.evalQ
  apply ratSum_congr
  intro mc hmc
  by_cases hz : mc.2 = 0
  · simp [hz]
  · have hdeg := QMLPoly.deg_le_maxDeg_of_mem hmc hz
    rw [hr] at hdeg
    have hnil : mc.1.vars = [] :=
      List.eq_nil_of_length_eq_zero (by unfold Monomial.deg at hdeg; omega)
    simp [monoEvalQ, Monomial.eval, hnil]

/-- The pseudo-moments `diagMono` are normalized: `Ẽ[1] = 1` for `n ≥ 1`. -/
theorem diagMono_norm {n : ℕ} (k : ℕ) (hn : 1 ≤ n) :
    evalLinearQ (diagMono (k := k) (n := n)) (QMLPoly.one (k * n)) = 1 := by
  rw [evalLinearQ_diagMono]
  simp only [QMLPoly.evalQ_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- The pseudo-moments `diagMono` give nonnegative values on squares of every degree. -/
theorem diagMono_sq_nonneg {n : ℕ} (k : ℕ) (q : QMLPoly (k * n)) :
    0 ≤ evalLinearQ (diagMono (k := k) (n := n)) (q.mul q) := by
  rw [evalLinearQ_diagMono]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro t _
  rw [QMLPoly.evalQ_mul]
  exact mul_self_nonneg _

/-- The pseudo-moments `diagMono` satisfy the degree-two clause constraints of `cliqueCNF`:
`Ẽ[r² · C] ≥ 0` whenever `2 deg r + clauseAxDeg C ≤ 2`. -/
theorem diagMono_clause_nonneg {n : ℕ} (k : ℕ) (G : SimpleGraphSpec n) (hn : 2 ≤ n)
    (c : Clause (k * n)) (hc : c ∈ cliqueCNF G k) (r : QMLPoly (k * n))
    (hdeg : 2 * r.maxDeg + clauseAxDeg c ≤ 2) :
    0 ≤ evalLinearQ (diagMono (k := k) (n := n)) ((r.mul r).mul (QMLPoly.ofClause c)) := by
  rw [evalLinearQ_diagMono]
  have hcd := clauseAxDeg_cliqueCNF (by omega) hc
  have hr : r.maxDeg = 0 := by omega
  obtain ⟨t₀⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconst : ∀ t : Fin n, r.evalQ (diagAssign t) = r.evalQ (diagAssign (k := k) t₀) :=
    fun t => evalQ_const_of_maxDeg_zero hr _ _
  apply mul_nonneg (by positivity)
  have hsum : ∑ t : Fin n, ((r.mul r).mul (QMLPoly.ofClause c)).evalQ (diagAssign t) =
      r.evalQ (diagAssign (k := k) t₀) ^ 2 *
        ∑ t : Fin n, ((clausePoly c).eval (diagAssign t) : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [QMLPoly.evalQ_mul, QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, hconst t]
    ring
  rw [hsum]
  exact mul_nonneg (sq_nonneg _) (clause_average_nonneg hn hc)

/-- **A degree-two pseudo-expectation for every clique formula.** For every graph `G` on `n ≥ 2`
vertices and every `k`, the uniform average over the assignments in which all slots select the
same vertex is a degree-`2` `SoSPseudoExpectation` for `cliqueCNF G k`. -/
def cliqueDegreeTwoPseudo {n : ℕ} (k : ℕ) (G : SimpleGraphSpec n) (hn : 2 ≤ n) :
    SoSPseudoExpectation 2 (cliqueCNF G k) :=
  ⟨diagMono, diagMono_norm k (by omega), fun q _ => diagMono_sq_nonneg k q,
    fun c hc r hdeg => diagMono_clause_nonneg k G hn c hc r hdeg⟩

/-- **Degree lower bound `3`.** For every graph on `n ≥ 2` vertices, every `SoS` refutation of
`cliqueCNF G k` has degree at least `3`. -/
theorem clique_sos_degree_ge_three {n : ℕ} (k : ℕ) (G : SimpleGraphSpec n) (hn : 2 ≤ n)
    (π : SoSProof (cliqueCNF G k)) : 3 ≤ π.degree := by
  by_contra h
  exact sos_sound_via_pseudoExpectation (cliqueDegreeTwoPseudo k G hn) π (by omega)

/-! ## Section 4: Conditional Transfer from Pseudo-Calibration -/

/-- **Degree transfer.** A degree-`D` pseudo-expectation for `cliqueCNF G k` excludes every `SoS`
refutation of degree at most `D`. -/
theorem certificate_blocks_degree {n k D : ℕ} {G : SimpleGraphSpec n}
    (E : SoSPseudoExpectation D (cliqueCNF G k)) (π : SoSProof (cliqueCNF G k)) :
    D < π.degree := by
  by_contra h
  exact sos_sound_via_pseudoExpectation E π (by omega)

/-- **Size transfer (Atserias–Hakoniemi).** A degree-`D` pseudo-expectation for `cliqueCNF G k`
with `D ≥ 4` and `k n ≥ 1` forces every `SoS` refutation to have monomial size at least
`2^(((D - 2) / 4)² / (2 (k n + D)))`. -/
theorem certificate_size_lb {n k D : ℕ} {G : SimpleGraphSpec n} (hkn : 0 < k * n) (hD : 4 ≤ D)
    (E : SoSPseudoExpectation D (cliqueCNF G k)) (π : SoSProof (cliqueCNF G k)) :
    2 ^ (((D - 2) / 4) ^ 2 / (2 * (k * n + D))) ≤ π.monomialSize :=
  sos_degree_to_monomial_size_lb_quad hkn hD E π

/-- The BHKKMP pseudo-calibration statement for a predicate `good` on graphs (e.g. typical
samples of `G(n, 1/2)`), clique sizes `kOf`, and degrees `DOf`: every good graph admits a
degree-`DOf n` pseudo-expectation for `cliqueCNF G (kOf n)`. This is a hypothesis, not a theorem
of this module. -/
def BHKKMPPseudocalibrationStatement (good : ∀ n, SimpleGraphSpec n → Prop) (kOf DOf : ℕ → ℕ) :
    Prop :=
  ∀ n (G : SimpleGraphSpec n), good n G → Nonempty (SoSPseudoExpectation (DOf n) (cliqueCNF G (kOf n)))

/-- **Conditional size lower bound.** Under the pseudo-calibration statement, every `SoS`
refutation of `cliqueCNF G (kOf n)` for a good graph has degree above `DOf n` and, when
`DOf n ≥ 4`, exponential monomial size. -/
theorem bhkkmp_conditional_lower_bounds {good : ∀ n, SimpleGraphSpec n → Prop} {kOf DOf : ℕ → ℕ}
    (hyp : BHKKMPPseudocalibrationStatement good kOf DOf) {n : ℕ} {G : SimpleGraphSpec n}
    (hG : good n G) (π : SoSProof (cliqueCNF G (kOf n))) :
    DOf n < π.degree ∧ (0 < kOf n * n → 4 ≤ DOf n →
      2 ^ (((DOf n - 2) / 4) ^ 2 / (2 * (kOf n * n + DOf n))) ≤ π.monomialSize) := by
  obtain ⟨E⟩ := hyp n G hG
  exact ⟨certificate_blocks_degree E π, fun hkn hD => certificate_size_lb hkn hD E π⟩

/-- The degree-two level of the pseudo-calibration statement holds unconditionally for all graphs
on at least two vertices. -/
theorem bhkkmp_statement_degree_two (kOf : ℕ → ℕ) :
    BHKKMPPseudocalibrationStatement (fun n _ => 2 ≤ n) kOf (fun _ => 2) :=
  fun _ G hn => ⟨cliqueDegreeTwoPseudo _ G hn⟩

/-- The BHKKMP clique-size threshold `n^(1/2 - c √(D / log n))`. -/
noncomputable def bhkkmpCliqueSize (n D c : ℝ) : ℝ :=
  n ^ ((1 : ℝ) / 2 - c * Real.sqrt (D / Real.log n))

/-- **The threshold is below `√n`.** For `n ≥ 1` and `c ≥ 0`, `n^(1/2 - c √(D / log n)) ≤ √n`, so
the lower bound concerns cliques of size at most `√n`, the regime where spectral algorithms
fail. -/
theorem bhkkmpCliqueSize_le_sqrt {n D c : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ c) :
    bhkkmpCliqueSize n D c ≤ Real.sqrt n := by
  unfold bhkkmpCliqueSize
  have hexp : (1 : ℝ) / 2 - c * Real.sqrt (D / Real.log n) ≤ 1 / 2 := by
    have := mul_nonneg hc (Real.sqrt_nonneg (D / Real.log n))
    linarith
  calc n ^ ((1 : ℝ) / 2 - c * Real.sqrt (D / Real.log n)) ≤ n ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn hexp
    _ = Real.sqrt n := by rw [Real.sqrt_eq_rpow]

/-- **Low-degree resolution upper bound for clique-free graphs.** For contrast with the `SoS`
lower bounds: if `G` has no `k`-clique, `cliqueCNF G k` has a tree-resolution refutation with at
most `2 (n + 1)^k` nodes, polynomial for constant `k`. -/
theorem clique_resolution_upper_bound {n k : ℕ} (G : SimpleGraphSpec n) (hno : ¬ HasClique G k) :
    ∃ t : TreeResProof (cliqueCNF G k), t.tree.size ≤ 2 * (n + 1) ^ k :=
  let ⟨t, _, hs, _⟩ := cliqueCNF_bruteForce_treeRes_ub G hno
  ⟨t, hs⟩

end PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore
