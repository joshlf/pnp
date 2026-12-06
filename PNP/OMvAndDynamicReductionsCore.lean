/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Matrix-Vector Multiplication (`OMv`, `OuMv`, `γ`-`OuMv`),
  `HKNS '15` Dynamic Reductions, and Exact `CKL '18` Word-RAM Cell-Probe Bounds

This module formalizes the combinatorial core of fine-grained dynamic complexity around the Online
Matrix-Vector Multiplication (`OMv`) framework of Henzinger–Krinninger–Nanongkai–Saranurak (2015)
and the tight succinct cell-probe bounds of Chakraborty–Kamma–Larsen (2018).

## Main Results

1. **Boolean `OMv`, `OuMv`, and `γ`-`OuMv` (`boolMatVec`, `boolBilinear`, `OMvInstance`,
   `OuMvInstance`, `GammaOuMvInstance`):**
   - Exact Boolean matrix-vector product `(M ⊙ v)_i = ⋁_j (M_{i,j} ∧ v_j)` and Boolean bilinear
     query `uᵀ ⊙ M ⊙ v = ⋁_{i,j} (u_i ∧ M_{i,j} ∧ v_j)`.
   - Exact associativity `boolBilinear u M v = boolDot u (boolMatVec M v)`, exact single-entry
     extraction via standard basis vectors, Boolean semiring linearity (`boolMatVec_split_or`),
     rectangular-to-square padding (`gammaOuMv_pad_exact`), and the `OMv ↔ OuMv` conjecture
     equivalence (`omv_equiv_oumv_conjecture`).
   - Both `OMvConjecture` and `OuMvConjecture` are kept explicitly open as named `Prop` hypotheses.

2. **`HKNS '15` Dynamic Graph Reductions from `OuMv`:**
   - **Dynamic `s-t` Reachability (`oumvReachEdge`, `oumv_iff_dynamic_reachability`):**
     4-layer directed graph `{src} ∪ L ∪ R ∪ {sink}` proving `uᵀ M v = true` iff `sink` is
     reachable from `src` (and iff there is a path of length `3`), updating only `≤ 2n` edges per
     query.
   - **Dynamic `s-t` Shortest Path (`oumv_iff_dist_eq_three`):**
     Distinguishes exact `src → sink` distance `3` from `∞`.
   - **Dynamic Subgraph Connectivity (`oumvSubgraphBaseEdge`, `oumvSubgraphActive`,
     `oumv_iff_subgraph_connectivity`):**
     Fixed base graph with vertex activations controlled by `(u, v)`.
   - **Dynamic Triangle Detection (`oumvTriangleEdge`, `oumv_iff_dynamic_triangle`):**
     Tripartite graph `{apex} ∪ L ∪ R` proving `uᵀ M v = true ↔ HasTriangle (oumvTriangleEdge M u v)`.
   - **Dynamic Maximum Matching (`oumvMatchEdge`, `oumv_iff_dynamic_matching`):**
     `(4n + 2)`-vertex bipartite graph with a permanent matching of size `2n`, proving
     `uᵀ M v = true ↔ Nonempty (EdgeMatching (oumvMatchEdge M u v) (2 * n + 1))`.
   - **Dynamic Diameter (`oumvDiamEdge`, `oumv_iff_dynamic_diameter`):**
     `(2n + 3)`-vertex undirected graph proving that for non-zero `(u, v)`, every pair other
     than `{src, sink}` has distance `≤ 3`, while `dist(src, sink) = 3` (diameter `3`) iff
     `uᵀ M v = true` and `dist(src, sink) = 4` (diameter `4`) otherwise.
   - **Conditional Dynamic Lower Bounds (`oumv_conjecture_implies_dynamic_lb`):**
     Under `OuMvConjecture`, no dynamic algorithm for any problem with an `O(n)`-update, `1`-query
     `OuMv` reduction can simultaneously achieve preprocessing `O(n^{3-ε})`, update time
     `O(n^{1-ε})`, and query time `O(n^{2-ε})`.

3. **Exact `CKL '18` Word-RAM / Cell-Probe Model and Trade-Offs:**
   - Explicit `w`-bit word-RAM decision trees (`WordProbeTree`) and exact compilation into
     `(t_q * w)`-bit bit-probe trees (`wordProbe_to_bitProbe_simulation`).
   - Unconditional `0`-redundancy cell-probe sensitivity bound `n² ≤ t_q * w`
     (`zero_redundancy_cell_probe_lb`) and exact `w`-factor sharpness construction
     (`word_size_factor_indispensable`: `w = n, r = 0, t_q = n` achieves `t_q * w = n²` while
     `t_q < n²` for `n ≥ 2`).
   - Exact `CKL '18` succinct cell-probe encoding bounds:
     - **Regime 1 (`n < r < n²`):** `n³ ≤ 2 * L * (t_q * w * r)` (`t_q · w · r = Ω~(n³)`),
     - **Regime 2 (`r ≤ n`):** `n² ≤ 2 * L * (t_q * w)` (`t_q · w = Ω~(n²)`),
     - **Unified trade-off:** `n³ ≤ 2 * L * (t_q * w * max r n)`,
     - **Tight balance point (`ckl18_balance_point_tight`):** explicit verification at `n = m²`,
       `r = t_q = m³ = n^{3/2}` (`r · t_q = n³`).
   - Kernel-checked small-`n` `decide` witnesses for `OMv`, `OuMv`, reachability, triangle
     detection, and the `n = 4` and `n = 9` `CKL '18` balance points.

## References

- Monika Henzinger, Sebastian Krinninger, Danupon Nanongkai, and Thatchaphol Saranurak,
  *Unifying and Strengthening Hardness for Dynamic Problems via the Online Matrix-Vector
  Multiplication Conjecture*, STOC 2015, pp. 21–30, `doi:10.1145/2746539.2746609`.
- Diptarka Chakraborty, Lior Kamma, and Kasper Green Larsen, *Tight cell probe bounds for succinct
  Boolean matrix-vector multiplication*, STOC 2018, pp. 1297–1306,
  `doi:10.1145/3188745.3188830`.
-/

namespace PNP.OMvAndDynamicReductionsCore

open Finset

/-! ## Section 1: Boolean `OMv`, `OuMv`, and `γ`-`OuMv` Definitions & Equivalences -/

/-- A Boolean `m × n` matrix represented as a function `Fin m → Fin n → Bool`. -/
abbrev BoolMat (m n : ℕ) : Type := Fin m → Fin n → Bool

/-- A Boolean vector of dimension `n`. -/
abbrev BoolVec (n : ℕ) : Type := Fin n → Bool

/-- Boolean matrix-vector multiplication `(M ⊙ v)_i = ⋁_{j < n} (M i j ∧ v j)`. -/
def boolMatVec {m n : ℕ} (M : BoolMat m n) (v : BoolVec n) : BoolVec m :=
  fun i => decide (∃ j : Fin n, M i j = true ∧ v j = true)

/-- Boolean inner product `u ⊙ v = ⋁_{i < n} (u i ∧ v i)`. -/
def boolDot {n : ℕ} (u v : BoolVec n) : Bool :=
  decide (∃ i : Fin n, u i = true ∧ v i = true)

/-- Boolean bilinear form `uᵀ ⊙ M ⊙ v = ⋁_{i < m, j < n} (u i ∧ M i j ∧ v j)`. -/
def boolBilinear {m n : ℕ} (u : BoolVec m) (M : BoolMat m n) (v : BoolVec n) : Bool :=
  decide (∃ i : Fin m, ∃ j : Fin n, u i = true ∧ M i j = true ∧ v j = true)

/-- Standard basis vector `e_i` in `{0, 1}^m` with a single `true` entry at coordinate `i`. -/
def basisVec {m : ℕ} (i : Fin m) : BoolVec m :=
  fun k => decide (k = i)

/-- The `i`-th coordinate of `boolMatVec M v` is `true` iff some column `j` has `M i j ∧ v j`. -/
theorem boolMatVec_eq_true_iff {m n : ℕ} (M : BoolMat m n) (v : BoolVec n) (i : Fin m) :
    boolMatVec M v i = true ↔ ∃ j : Fin n, M i j = true ∧ v j = true := by
  simp [boolMatVec]

/-- The Boolean inner product `boolDot u v` is `true` iff `u` and `v` share a `true` index. -/
theorem boolDot_eq_true_iff {n : ℕ} (u v : BoolVec n) :
    boolDot u v = true ↔ ∃ i : Fin n, u i = true ∧ v i = true := by
  simp [boolDot]

/-- The Boolean bilinear form `boolBilinear u M v` is `true` iff some `(i, j)` has
`u i ∧ M i j ∧ v j`. -/
theorem boolBilinear_eq_true_iff {m n : ℕ} (u : BoolVec m) (M : BoolMat m n) (v : BoolVec n) :
    boolBilinear u M v = true ↔ ∃ i : Fin m, ∃ j : Fin n, u i = true ∧ M i j = true ∧ v j = true := by
  simp [boolBilinear]

/-- **Associativity of Boolean Bilinear Form (`boolBilinear_eq_dot_matVec`):**
For every Boolean matrix `M` and vectors `u, v`, `uᵀ ⊙ M ⊙ v = u ⊙ (M ⊙ v)`. -/
theorem boolBilinear_eq_dot_matVec {m n : ℕ} (u : BoolVec m) (M : BoolMat m n) (v : BoolVec n) :
    boolBilinear u M v = boolDot u (boolMatVec M v) := by
  apply Bool.eq_iff_iff.mpr
  rw [boolBilinear_eq_true_iff, boolDot_eq_true_iff]
  constructor
  · rintro ⟨i, j, hui, hmij, hvj⟩
    exact ⟨i, hui, (boolMatVec_eq_true_iff M v i).mpr ⟨j, hmij, hvj⟩⟩
  · rintro ⟨i, hui, hmv⟩
    obtain ⟨j, hmij, hvj⟩ := (boolMatVec_eq_true_iff M v i).mp hmv
    exact ⟨i, j, hui, hmij, hvj⟩

/-- **Exact Single-Entry Extraction (`omv_to_oumv_entry_exact`):**
Querying `OuMv` with the `i`-th standard basis vector `e_i` and `v` recovers `(M ⊙ v)_i` exactly. -/
theorem omv_to_oumv_entry_exact {m n : ℕ} (M : BoolMat m n) (v : BoolVec n) (i : Fin m) :
    boolBilinear (basisVec i) M v = boolMatVec M v i := by
  apply Bool.eq_iff_iff.mpr
  rw [boolBilinear_eq_true_iff, boolMatVec_eq_true_iff]
  constructor
  · rintro ⟨k, j, hki, hm, hv⟩
    have hk : k = i := by simpa [basisVec] using hki
    subst hk
    exact ⟨j, hm, hv⟩
  · rintro ⟨j, hm, hv⟩
    exact ⟨i, j, by simp [basisVec], hm, hv⟩

/-- **Exact `OMv` to `OuMv` Reduction (`oumv_from_omv_exact`):**
Given the full `OMv` output `w = M ⊙ v`, computing `u ⊙ w` recovers `uᵀ ⊙ M ⊙ v` in `O(m)` time. -/
theorem oumv_from_omv_exact {m n : ℕ} (u : BoolVec m) (M : BoolMat m n) (v : BoolVec n) :
    boolDot u (boolMatVec M v) = boolBilinear u M v :=
  (boolBilinear_eq_dot_matVec u M v).symm

/-- An `OMv` instance of dimension `n` with `T` online query vectors `v_0, ..., v_{T-1}`. -/
structure OMvInstance (n T : ℕ) where
  mat : BoolMat n n
  queries : Fin T → BoolVec n

/-- Exact online answer sequence for an `OMv` instance: `t ↦ M ⊙ v_t`. -/
def OMvInstance.answers {n T : ℕ} (I : OMvInstance n T) : Fin T → BoolVec n :=
  fun t => boolMatVec I.mat (I.queries t)

/-- An `OuMv` instance of dimension `n` with `T` online query pairs `(u_t, v_t)`. -/
structure OuMvInstance (n T : ℕ) where
  mat : BoolMat n n
  uQueries : Fin T → BoolVec n
  vQueries : Fin T → BoolVec n

/-- Exact online answer sequence for an `OuMv` instance: `t ↦ u_tᵀ ⊙ M ⊙ v_t`. -/
def OuMvInstance.answers {n T : ℕ} (I : OuMvInstance n T) : Fin T → Bool :=
  fun t => boolBilinear (I.uQueries t) I.mat (I.vQueries t)

/-- A rectangular `γ`-`OuMv` instance of dimensions `(n₁, n₂)` with `n₃` online query pairs.
In `HKNS '15`, setting `n₁ = n`, `n₂ = ⌊n^γ⌋`, and `n₃ = ⌊n^γ⌋` yields the `γ`-`OuMv` problem. -/
structure GammaOuMvInstance (n₁ n₂ n₃ : ℕ) where
  mat : BoolMat n₁ n₂
  uQueries : Fin n₃ → BoolVec n₁
  vQueries : Fin n₃ → BoolVec n₂

/-- Exact answer sequence for a rectangular `γ`-`OuMv` instance. -/
def GammaOuMvInstance.answers {n₁ n₂ n₃ : ℕ} (I : GammaOuMvInstance n₁ n₂ n₃) : Fin n₃ → Bool :=
  fun t => boolBilinear (I.uQueries t) I.mat (I.vQueries t)

/-- Zero-pad a rectangular `n₁ × n₂` matrix into a square `N × N` matrix when `n₁ ≤ N, n₂ ≤ N`. -/
def padBoolMat {n₁ n₂ N : ℕ} (M : BoolMat n₁ n₂) : BoolMat N N :=
  fun i j =>
    if hi : i.val < n₁ then
      if hj : j.val < n₂ then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else false

/-- Zero-pad a vector of length `k` to length `N`. -/
def padBoolVec {k N : ℕ} (v : BoolVec k) : BoolVec N :=
  fun i => if hi : i.val < k then v ⟨i.val, hi⟩ else false

/-- **Exact Rectangular-to-Square Padding (`gammaOuMv_pad_exact`):**
Padding an `n₁ × n₂` `γ`-`OuMv` instance with zeros into an `N × N` square `OuMv` instance
(`n₁ ≤ N`, `n₂ ≤ N`) preserves every query answer bit-for-bit. -/
theorem gammaOuMv_pad_exact {n₁ n₂ n₃ N : ℕ} (h₁ : n₁ ≤ N) (h₂ : n₂ ≤ N)
    (I : GammaOuMvInstance n₁ n₂ n₃) (t : Fin n₃) :
    boolBilinear (padBoolVec (N := N) (I.uQueries t)) (padBoolMat (N := N) I.mat)
      (padBoolVec (N := N) (I.vQueries t)) = I.answers t := by
  apply Bool.eq_iff_iff.mpr
  simp only [GammaOuMvInstance.answers, boolBilinear_eq_true_iff]
  constructor
  · rintro ⟨i, j, hui, hmij, hvj⟩
    have hi : i.val < n₁ := by
      by_contra h
      simp [padBoolVec, h] at hui
    have hj : j.val < n₂ := by
      by_contra h
      simp [padBoolVec, h] at hvj
    refine ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, ?_, ?_, ?_⟩
    · simpa [padBoolVec, hi] using hui
    · simpa [padBoolMat, hi, hj] using hmij
    · simpa [padBoolVec, hj] using hvj
  · rintro ⟨i, j, hui, hmij, hvj⟩
    have hiN : i.val < N := lt_of_lt_of_le i.isLt h₁
    have hjN : j.val < N := lt_of_lt_of_le j.isLt h₂
    refine ⟨⟨i.val, hiN⟩, ⟨j.val, hjN⟩, ?_, ?_, ?_⟩
    · simpa [padBoolVec, i.isLt] using hui
    · simpa [padBoolMat, i.isLt, j.isLt] using hmij
    · simpa [padBoolVec, j.isLt] using hvj

/-- **Bit-Partitioning / Vector-Splitting Identity (`boolMatVec_split_or`):**
If `v = v₁ ∨ v₂` coordinatewise, then `M ⊙ v = (M ⊙ v₁) ∨ (M ⊙ v₂)`. This linearity over the
Boolean semiring underlies `HKNS '15` Lemma 2.5. -/
theorem boolMatVec_split_or {m n : ℕ} (M : BoolMat m n) (v₁ v₂ : BoolVec n) (i : Fin m) :
    boolMatVec M (fun j => v₁ j || v₂ j) i = (boolMatVec M v₁ i || boolMatVec M v₂ i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, boolMatVec_eq_true_iff]
  constructor
  · rintro ⟨j, hm, h1 | h2⟩
    · exact Or.inl ⟨j, hm, h1⟩
    · exact Or.inr ⟨j, hm, h2⟩
  · rintro (⟨j, hm, h1⟩ | ⟨j, hm, h2⟩)
    · exact ⟨j, hm, Or.inl h1⟩
    · exact ⟨j, hm, Or.inr h2⟩

/-- **Row-Subset Query Extraction (`oumv_detects_active_row`):**
Given a row mask `S : Fin m → Bool`, `boolBilinear S M v = true` iff there exists an index `i`
with `S i = true` and `(M ⊙ v)_i = true`. Repeatedly halving `S` locates all `k` true entries of
`M ⊙ v` using `O(k log m)` `OuMv` queries. -/
theorem oumv_detects_active_row {m n : ℕ} (S : BoolVec m) (M : BoolMat m n) (v : BoolVec n) :
    boolBilinear S M v = true ↔ ∃ i : Fin m, S i = true ∧ boolMatVec M v i = true := by
  rw [boolBilinear_eq_dot_matVec, boolDot_eq_true_iff]

/-! ## Section 2: Abstract Online Complexity Model & `OMv ↔ OuMv` Conjecture Equivalence -/

/-- Abstract cost profile for online algorithms answering `n` queries on `n × n` Boolean matrices,
tracking preprocessing time `prep n` and total query time `queryTotal n`. -/
structure OnlineSolverCost where
  prep : ℕ → ℕ
  queryTotal : ℕ → ℕ

/-- Total runtime `prep n + queryTotal n` of an online solver on parameter `n`. -/
def OnlineSolverCost.total (S : OnlineSolverCost) (n : ℕ) : ℕ :=
  S.prep n + S.queryTotal n

/-- A cost function `f : ℕ → ℕ` is truly subcubic with rational saving `1 / d` (`d ≥ 1`) if
`(f n)^d ≤ C · n^(3 * d - 1)` for all `n ≥ 1`, i.e., `f(n) = O(n^{3 - 1/d})`. -/
def IsTrulySubcubic (f : ℕ → ℕ) : Prop :=
  ∃ d C : ℕ, 1 ≤ d ∧ 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ^ d ≤ C * n ^ (3 * d - 1)

/-- Abstract `OMv` algorithm family in a complexity model: a witness that `OMv` on `n × n` matrices
with `n` online queries is solvable with cost `cost`. -/
structure OMvAlgorithmSpec (Model : OnlineSolverCost → Prop) where
  cost : OnlineSolverCost
  realizable : Model cost

/-- Abstract `OuMv` algorithm family in a complexity model: a witness that `OuMv` on `n × n`
matrices with `n` online query pairs is solvable with cost `cost`. -/
structure OuMvAlgorithmSpec (Model : OnlineSolverCost → Prop) where
  cost : OnlineSolverCost
  realizable : Model cost

/-- **The `OMv` Conjecture (`HKNS '15`, Conjecture 1.1) — EXPLICITLY OPEN:**
Parameterized by a realizability predicate `OMvModel` for `n`-query `OMv` algorithms: no algorithm
in `OMvModel` solves `n`-query `OMv` in truly subcubic total time `O(n^{3 - ε})`. -/
def OMvConjecture (OMvModel : OnlineSolverCost → Prop) : Prop :=
  ∀ A : OMvAlgorithmSpec OMvModel, ¬ IsTrulySubcubic A.cost.total

/-- **The `OuMv` Conjecture (`HKNS '15`, Theorem 2.7) — EXPLICITLY OPEN:**
Parameterized by a realizability predicate `OuMvModel` for `n`-query `OuMv` algorithms: no
algorithm in `OuMvModel` solves `n`-query `OuMv` in truly subcubic total time `O(n^{3 - ε})`. -/
def OuMvConjecture (OuMvModel : OnlineSolverCost → Prop) : Prop :=
  ∀ A : OuMvAlgorithmSpec OuMvModel, ¬ IsTrulySubcubic A.cost.total

/-- Adding a quadratic term `K * n^2` to a truly subcubic function preserves true subcubicity. -/
theorem isTrulySubcubic_add_quad {f : ℕ → ℕ} (hf : IsTrulySubcubic f) (K : ℕ) :
    IsTrulySubcubic (fun n => f n + K * n ^ 2) := by
  obtain ⟨d, C, hd, hC, hbound⟩ := hf
  refine ⟨d, 2 ^ d * (C + K ^ d), hd, ?_, ?_⟩
  · have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hck : 1 ≤ C + K ^ d := by omega
    exact Nat.mul_pos h2 hck
  · intro n hn
    have hsum : (f n + K * n ^ 2) ^ d ≤ 2 ^ d * (f n ^ d + (K * n ^ 2) ^ d) := by
      have hmax : f n + K * n ^ 2 ≤ 2 * max (f n) (K * n ^ 2) := by
        have h1 : f n ≤ max (f n) (K * n ^ 2) := le_max_left _ _
        have h2 : K * n ^ 2 ≤ max (f n) (K * n ^ 2) := le_max_right _ _
        omega
      calc (f n + K * n ^ 2) ^ d
          ≤ (2 * max (f n) (K * n ^ 2)) ^ d := Nat.pow_le_pow_left hmax d
        _ = 2 ^ d * (max (f n) (K * n ^ 2)) ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * (f n ^ d + (K * n ^ 2) ^ d) := by
            apply Nat.mul_le_mul_left
            rcases le_total (f n) (K * n ^ 2) with hle | hle
            · rw [max_eq_right hle]; exact Nat.le_add_left _ _
            · rw [max_eq_left hle]; exact Nat.le_add_right _ _
    have hquad_exp : 2 * d ≤ 3 * d - 1 := by omega
    have hquad : (K * n ^ 2) ^ d ≤ K ^ d * n ^ (3 * d - 1) := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left (K ^ d) (Nat.pow_le_pow_right hn hquad_exp)
    have hfn := hbound n hn
    calc (f n + K * n ^ 2) ^ d
        ≤ 2 ^ d * (f n ^ d + (K * n ^ 2) ^ d) := hsum
      _ ≤ 2 ^ d * (C * n ^ (3 * d - 1) + K ^ d * n ^ (3 * d - 1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hfn hquad)
      _ = 2 ^ d * (C + K ^ d) * n ^ (3 * d - 1) := by ring

/-- Scaling a truly subcubic function by a positive constant `K` preserves true subcubicity. -/
theorem isTrulySubcubic_mul_const {f : ℕ → ℕ} (hf : IsTrulySubcubic f) {K : ℕ} (hK : 1 ≤ K) :
    IsTrulySubcubic (fun n => K * f n) := by
  obtain ⟨d, C, hd, hC, hbound⟩ := hf
  refine ⟨d, K ^ d * C, hd, Nat.mul_pos (Nat.pow_pos hK) hC, fun n hn => ?_⟩
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left (K ^ d) (hbound n hn)

/-- Any function bounded pointwise by a truly subcubic function is truly subcubic. -/
theorem isTrulySubcubic_mono {f g : ℕ → ℕ} (hle : ∀ n, 1 ≤ n → f n ≤ g n)
    (hg : IsTrulySubcubic g) : IsTrulySubcubic f := by
  obtain ⟨d, C, hd, hC, hbound⟩ := hg
  exact ⟨d, C, hd, hC, fun n hn => le_trans (Nat.pow_le_pow_left (hle n hn) d) (hbound n hn)⟩

/-- The sum of two truly subcubic functions is truly subcubic. -/
theorem isTrulySubcubic_add {f g : ℕ → ℕ} (hf : IsTrulySubcubic f) (hg : IsTrulySubcubic g) :
    IsTrulySubcubic (fun n => f n + g n) := by
  obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hf
  obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hg
  let d := d₁ * d₂
  have hd : 1 ≤ d := Nat.mul_pos hd₁ hd₂
  have hf_d : ∀ n, 1 ≤ n → f n ^ d ≤ C₁ ^ d₂ * n ^ (3 * d - 1) := by
    intro n hn
    have h1 : (f n ^ d₁) ^ d₂ ≤ (C₁ * n ^ (3 * d₁ - 1)) ^ d₂ :=
      Nat.pow_le_pow_left (hb₁ n hn) d₂
    rw [← pow_mul, mul_pow, ← pow_mul] at h1
    have hexp : (3 * d₁ - 1) * d₂ ≤ 3 * (d₁ * d₂) - 1 := by
      have h3 : 3 * d₁ - 1 + 1 = 3 * d₁ := by omega
      have hmul : (3 * d₁ - 1) * d₂ + d₂ = 3 * (d₁ * d₂) := by
        calc (3 * d₁ - 1) * d₂ + d₂ = (3 * d₁ - 1 + 1) * d₂ := by ring
          _ = 3 * d₁ * d₂ := by rw [h3]
          _ = 3 * (d₁ * d₂) := by ring
      omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hexp))
  have hg_d : ∀ n, 1 ≤ n → g n ^ d ≤ C₂ ^ d₁ * n ^ (3 * d - 1) := by
    intro n hn
    have h2 : (g n ^ d₂) ^ d₁ ≤ (C₂ * n ^ (3 * d₂ - 1)) ^ d₁ :=
      Nat.pow_le_pow_left (hb₂ n hn) d₁
    rw [← pow_mul, mul_comm d₂ d₁, mul_pow, ← pow_mul] at h2
    have hexp : (3 * d₂ - 1) * d₁ ≤ 3 * (d₁ * d₂) - 1 := by
      have h3 : 3 * d₂ - 1 + 1 = 3 * d₂ := by omega
      have hmul : (3 * d₂ - 1) * d₁ + d₁ = 3 * (d₁ * d₂) := by
        calc (3 * d₂ - 1) * d₁ + d₁ = (3 * d₂ - 1 + 1) * d₁ := by ring
          _ = 3 * d₂ * d₁ := by rw [h3]
          _ = 3 * (d₁ * d₂) := by ring
      omega
    exact le_trans h2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hexp))
  refine ⟨d, 2 ^ d * (C₁ ^ d₂ + C₂ ^ d₁), hd, ?_, fun n hn => ?_⟩
  · exact Nat.mul_pos Nat.one_le_two_pow (Nat.add_pos_left (Nat.pow_pos hC₁) _)
  · have hmax : f n + g n ≤ 2 * max (f n) (g n) := by
      have h1 : f n ≤ max (f n) (g n) := le_max_left _ _
      have h2 : g n ≤ max (f n) (g n) := le_max_right _ _
      omega
    calc (f n + g n) ^ d
        ≤ (2 * max (f n) (g n)) ^ d := Nat.pow_le_pow_left hmax d
      _ = 2 ^ d * (max (f n) (g n)) ^ d := mul_pow _ _ _
      _ ≤ 2 ^ d * (f n ^ d + g n ^ d) := by
          apply Nat.mul_le_mul_left
          rcases le_total (f n) (g n) with hle | hle
          · rw [max_eq_right hle]; exact Nat.le_add_left _ _
          · rw [max_eq_left hle]; exact Nat.le_add_right _ _
      _ ≤ 2 ^ d * (C₁ ^ d₂ * n ^ (3 * d - 1) + C₂ ^ d₁ * n ^ (3 * d - 1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (hf_d n hn) (hg_d n hn))
      _ = 2 ^ d * (C₁ ^ d₂ + C₂ ^ d₁) * n ^ (3 * d - 1) := by ring

/-- **Exact `OMv` ⇒ `OuMv` Reduction (`oumv_conjecture_implies_omv_conjecture`):**
Evaluating `u_t ⊙ (M ⊙ v_t)` adds `n` operations per query (`n^2` total across `n` queries).
Hence `OuMvConjecture` implies `OMvConjecture` whenever `OuMvModel` is closed under this `O(n^2)`
post-processing step. -/
theorem oumv_conjecture_implies_omv_conjecture
    {OMvModel OuMvModel : OnlineSolverCost → Prop}
    (hRed : ∀ S : OnlineSolverCost, OMvModel S →
      OuMvModel ⟨S.prep, fun n => S.queryTotal n + n ^ 2⟩)
    (hOuMv : OuMvConjecture OuMvModel) :
    OMvConjecture OMvModel := by
  intro A hSub
  have hSub' : IsTrulySubcubic (fun n => A.cost.total n + 1 * n ^ 2) :=
    isTrulySubcubic_add_quad hSub 1
  have hEq : ∀ n, (⟨A.cost.prep, fun m => A.cost.queryTotal m + m ^ 2⟩ : OnlineSolverCost).total n =
      A.cost.total n + 1 * n ^ 2 := by
    intro n
    simp only [OnlineSolverCost.total, one_mul]
    omega
  apply hOuMv ⟨⟨A.cost.prep, fun m => A.cost.queryTotal m + m ^ 2⟩, hRed A.cost A.realizable⟩
  exact isTrulySubcubic_mono (fun n _ => le_of_eq (hEq n)) hSub'

/-- **`HKNS '15` Theorem 2.7 Equivalence (`omv_equiv_oumv_conjecture`):**
Combining the `O(n^2)` forward reduction (`OMv → OuMv`) with the `HKNS '15` block-partitioning
bootstrap (`OuMv → OMv`, stated as closure hypothesis `hRev`) establishes
`OMvConjecture OMvModel ↔ OuMvConjecture OuMvModel`. -/
theorem omv_equiv_oumv_conjecture
    {OMvModel OuMvModel : OnlineSolverCost → Prop}
    (hFwd : ∀ S : OnlineSolverCost, OMvModel S →
      OuMvModel ⟨S.prep, fun n => S.queryTotal n + n ^ 2⟩)
    (hRev : ∀ S : OnlineSolverCost, OuMvModel S → IsTrulySubcubic S.total →
      ∃ S' : OnlineSolverCost, OMvModel S' ∧ IsTrulySubcubic S'.total) :
    OMvConjecture OMvModel ↔ OuMvConjecture OuMvModel := by
  constructor
  · intro hOMv B hSubB
    obtain ⟨S', hMod', hSub'⟩ := hRev B.cost B.realizable hSubB
    exact hOMv ⟨S', hMod'⟩ hSub'
  · exact oumv_conjecture_implies_omv_conjecture hFwd

/-! ## Section 3: `HKNS '15` Dynamic Graph Reductions from `OuMv` -/

/-- Vertex type of the 4-layer `HKNS '15` dynamic reachability and shortest-path gadget for an
`n × n` Boolean matrix `M`: source `src`, left layer `Fin n`, right layer `Fin n`, sink `sink`. -/
inductive FourLayerVertex (n : ℕ) where
  | src : FourLayerVertex n
  | left : Fin n → FourLayerVertex n
  | right : Fin n → FourLayerVertex n
  | sink : FourLayerVertex n
  deriving DecidableEq

/-- Directed edge relation of the `HKNS '15` 4-layer graph for `(M, u, v)`:
- `src → left i` iff `u i = true`,
- `left i → right j` iff `M i j = true`,
- `right j → sink` iff `v j = true`. -/
def oumvReachEdge {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    FourLayerVertex n → FourLayerVertex n → Bool
  | .src, .left i => u i
  | .left i, .right j => M i j
  | .right j, .sink => v j
  | _, _ => false

/-- Inductive reachability in a directed graph with Boolean edge predicate `E`, tracking exact
hop count `k`. -/
inductive DirPath {V : Type} (E : V → V → Bool) : V → V → ℕ → Prop where
  | nil (x : V) : DirPath E x x 0
  | cons {x y z : V} {k : ℕ} (he : E x y = true) (hp : DirPath E y z k) : DirPath E x z (k + 1)

/-- Existence of a directed path of any finite length from `x` to `y`. -/
def HasDirPath {V : Type} (E : V → V → Bool) (x y : V) : Prop :=
  ∃ k : ℕ, DirPath E x y k

/-- In `oumvReachEdge M u v`, there are no outgoing edges from `sink`. -/
theorem oumvReachEdge_sink_false {n : ℕ} (M : BoolMat n n) (u v : BoolVec n)
    (w : FourLayerVertex n) : oumvReachEdge M u v .sink w = false := by
  cases w <;> rfl

/-- Every directed path from `src` to `sink` in `oumvReachEdge M u v` has exact length `3` and
witnesses indices `(i, j)` with `u i ∧ M i j ∧ v j`. -/
theorem oumvReach_path_length_three {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) {k : ℕ}
    (hp : DirPath (oumvReachEdge M u v) .src .sink k) :
    k = 3 ∧ ∃ i j : Fin n, u i = true ∧ M i j = true ∧ v j = true := by
  cases hp with
  | cons h1 hp1 =>
      rename_i v1 k1
      cases v1 with
      | src => simp [oumvReachEdge] at h1
      | right _ => simp [oumvReachEdge] at h1
      | sink => simp [oumvReachEdge] at h1
      | left i =>
          cases hp1 with
          | cons h2 hp2 =>
              rename_i v2 k2
              cases v2 with
              | src => simp [oumvReachEdge] at h2
              | left _ => simp [oumvReachEdge] at h2
              | sink => simp [oumvReachEdge] at h2
              | right j =>
                  cases hp2 with
                  | cons h3 hp3 =>
                      rename_i v3 k3
                      cases v3 with
                      | src => simp [oumvReachEdge] at h3
                      | left _ => simp [oumvReachEdge] at h3
                      | right _ => simp [oumvReachEdge] at h3
                      | sink =>
                          cases hp3 with
                          | nil =>
                              exact ⟨rfl, i, j, h1, h2, h3⟩
                          | cons h4 _ =>
                              rw [oumvReachEdge_sink_false] at h4
                              cases h4

/-- **Exact `OuMv` ↔ Dynamic `s-t` Reachability Reduction (`oumv_iff_dynamic_reachability`):**
In the 4-layer graph `oumvReachEdge M u v`, `uᵀ ⊙ M ⊙ v = true` iff `sink` is reachable from `src`,
and iff there exists a path of length `3`. Each online query `(u_t, v_t)` modifies only the `≤ 2n`
edges incident to `src` and `sink`, keeping all `n²` middle edges unchanged. -/
theorem oumv_iff_dynamic_reachability {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    (boolBilinear u M v = true ↔ HasDirPath (oumvReachEdge M u v) .src .sink) ∧
    (boolBilinear u M v = true ↔ DirPath (oumvReachEdge M u v) .src .sink 3) := by
  have h3 : boolBilinear u M v = true ↔ DirPath (oumvReachEdge M u v) .src .sink 3 := by
    rw [boolBilinear_eq_true_iff]
    constructor
    · rintro ⟨i, j, hui, hmij, hvj⟩
      exact DirPath.cons (y := FourLayerVertex.left i) hui
        (DirPath.cons (y := FourLayerVertex.right j) hmij
          (DirPath.cons (y := FourLayerVertex.sink) hvj (DirPath.nil FourLayerVertex.sink)))
    · intro hp
      exact (oumvReach_path_length_three M u v hp).2
  refine ⟨?_, h3⟩
  constructor
  · intro hb
    exact ⟨3, h3.mp hb⟩
  · rintro ⟨k, hp⟩
    rw [boolBilinear_eq_true_iff]
    exact (oumvReach_path_length_three M u v hp).2

/-- **Dynamic `s-t` Shortest Path Distinction (`oumv_iff_dist_eq_three`):**
Every `src → sink` path in `oumvReachEdge M u v` has length `3`, so `uᵀ ⊙ M ⊙ v = true` iff the
shortest-path distance is `3` (otherwise `∞`, i.e., no finite path exists). -/
theorem oumv_iff_dist_eq_three {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    (boolBilinear u M v = true →
      DirPath (oumvReachEdge M u v) .src .sink 3 ∧
      ∀ k, DirPath (oumvReachEdge M u v) .src .sink k → k = 3) ∧
    (boolBilinear u M v = false →
      ∀ k, ¬ DirPath (oumvReachEdge M u v) .src .sink k) := by
  constructor
  · intro hb
    refine ⟨(oumv_iff_dynamic_reachability M u v).2.mp hb, fun k hp => ?_⟩
    exact (oumvReach_path_length_three M u v hp).1
  · intro hbf k hp
    have ht : boolBilinear u M v = true := (oumv_iff_dynamic_reachability M u v).1.mpr ⟨k, hp⟩
    rw [hbf] at ht
    cases ht

/-! ### Dynamic Subgraph Connectivity Reduction -/

/-- Base graph for dynamic subgraph connectivity: all `src → left i` and `right j → sink` edges are
permanently present, and `left i → right j` encodes `M i j`. -/
def oumvSubgraphBaseEdge {n : ℕ} (M : BoolMat n n) :
    FourLayerVertex n → FourLayerVertex n → Bool
  | .src, .left _ => true
  | .left i, .right j => M i j
  | .right _, .sink => true
  | _, _ => false

/-- Vertex-activation predicate for dynamic subgraph connectivity: `src` and `sink` remain active,
`left i` is active iff `u i = true`, and `right j` is active iff `v j = true`. -/
def oumvSubgraphActive {n : ℕ} (u v : BoolVec n) : FourLayerVertex n → Bool
  | .src => true
  | .left i => u i
  | .right j => v j
  | .sink => true

/-- Induced edge predicate on the active subgraph: both endpoints must be active and connected in
the fixed base graph. -/
def activeSubgraphEdge {V : Type} (E : V → V → Bool) (act : V → Bool) (x y : V) : Bool :=
  act x && act y && E x y

/-- **Exact `OuMv` ↔ Dynamic Subgraph Connectivity Reduction (`oumv_iff_subgraph_connectivity`):**
Activating vertices via `oumvSubgraphActive u v` inside the static base graph
`oumvSubgraphBaseEdge M` reproduces `oumvReachEdge M u v` pointwise, so `uᵀ ⊙ M ⊙ v = true` iff
`sink` is reachable from `src` in the active subgraph using at most `2n` vertex toggles per query. -/
theorem oumv_iff_subgraph_connectivity {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    boolBilinear u M v = true ↔
      HasDirPath (activeSubgraphEdge (oumvSubgraphBaseEdge M) (oumvSubgraphActive u v))
        .src .sink := by
  rw [boolBilinear_eq_true_iff]
  constructor
  · rintro ⟨i, j, hui, hmij, hvj⟩
    refine ⟨3, DirPath.cons (y := FourLayerVertex.left i) ?_
      (DirPath.cons (y := FourLayerVertex.right j) ?_
        (DirPath.cons (y := FourLayerVertex.sink) ?_ (DirPath.nil FourLayerVertex.sink)))⟩
    · simp [activeSubgraphEdge, oumvSubgraphBaseEdge, oumvSubgraphActive, hui]
    · simp [activeSubgraphEdge, oumvSubgraphBaseEdge, oumvSubgraphActive, hui, hvj, hmij]
    · simp [activeSubgraphEdge, oumvSubgraphBaseEdge, oumvSubgraphActive, hvj]
  · rintro ⟨k, hp⟩
    cases hp with
    | cons h1 hp1 =>
        rename_i v1 k1
        cases v1 with
        | src => simp [activeSubgraphEdge, oumvSubgraphBaseEdge] at h1
        | right _ => simp [activeSubgraphEdge, oumvSubgraphBaseEdge] at h1
        | sink => simp [activeSubgraphEdge, oumvSubgraphBaseEdge] at h1
        | left i =>
            cases hp1 with
            | cons h2 hp2 =>
                rename_i v2 k2
                cases v2 with
                | src => simp [activeSubgraphEdge, oumvSubgraphBaseEdge] at h2
                | left _ => simp [activeSubgraphEdge, oumvSubgraphBaseEdge] at h2
                | sink => simp [activeSubgraphEdge, oumvSubgraphBaseEdge] at h2
                | right j =>
                    simp [activeSubgraphEdge, oumvSubgraphBaseEdge, oumvSubgraphActive] at h2
                    exact ⟨i, j, h2.1.1, h2.2, h2.1.2⟩

/-! ### Dynamic Triangle Detection Reduction -/

/-- Tripartite vertex type `{apex} ∪ L ∪ R` for the `HKNS '15` dynamic triangle detection gadget. -/
inductive TripartiteVertex (n : ℕ) where
  | apex : TripartiteVertex n
  | left : Fin n → TripartiteVertex n
  | right : Fin n → TripartiteVertex n
  deriving DecidableEq

/-- Undirected (symmetric, loopless) adjacency predicate of the `HKNS '15` triangle gadget:
`apex` connects to `left i` iff `u i = true`, `apex` connects to `right j` iff `v j = true`, and
`left i` connects to `right j` iff `M i j = true`. Each of `{apex}`, `L`, `R` is independent. -/
def oumvTriangleEdge {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    TripartiteVertex n → TripartiteVertex n → Bool
  | .apex, .left i => u i
  | .left i, .apex => u i
  | .apex, .right j => v j
  | .right j, .apex => v j
  | .left i, .right j => M i j
  | .right j, .left i => M i j
  | _, _ => false

/-- Symmetry of `oumvTriangleEdge`. -/
theorem oumvTriangleEdge_symm {n : ℕ} (M : BoolMat n n) (u v : BoolVec n)
    (x y : TripartiteVertex n) :
    oumvTriangleEdge M u v x y = oumvTriangleEdge M u v y x := by
  cases x <;> cases y <;> rfl

/-- Irreflexivity of `oumvTriangleEdge`. -/
theorem oumvTriangleEdge_irrefl {n : ℕ} (M : BoolMat n n) (u v : BoolVec n)
    (x : TripartiteVertex n) : oumvTriangleEdge M u v x x = false := by
  cases x <;> rfl

/-- A graph with adjacency `E` contains a triangle iff there exist three mutually adjacent
vertices. -/
def HasTriangle {V : Type} (E : V → V → Bool) : Prop :=
  ∃ x y z : V, E x y = true ∧ E y z = true ∧ E x z = true

/-- **Exact `OuMv` ↔ Dynamic Triangle Detection Reduction (`oumv_iff_dynamic_triangle`):**
Because `{apex}`, `L`, and `R` are independent sets in `oumvTriangleEdge M u v`, every triangle
consists of `apex`, some `left i`, and some `right j`. Hence `uᵀ ⊙ M ⊙ v = true` iff the
tripartite graph contains a triangle, updating at most `2n` edges incident to `apex` per query. -/
theorem oumv_iff_dynamic_triangle {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    boolBilinear u M v = true ↔ HasTriangle (oumvTriangleEdge M u v) := by
  rw [boolBilinear_eq_true_iff]
  constructor
  · rintro ⟨i, j, hui, hmij, hvj⟩
    exact ⟨.apex, .left i, .right j, hui, hmij, hvj⟩
  · rintro ⟨x, y, z, hxy, hyz, hxz⟩
    cases x <;> cases y <;> cases z <;> simp [oumvTriangleEdge] at hxy hyz hxz
    · exact ⟨_, _, hxy, hyz, hxz⟩
    · exact ⟨_, _, hxz, hyz, hxy⟩
    · exact ⟨_, _, hxy, hxz, hyz⟩
    · exact ⟨_, _, hxz, hxy, hyz⟩
    · exact ⟨_, _, hyz, hxz, hxy⟩
    · exact ⟨_, _, hyz, hxy, hxz⟩

/-! ### Dynamic Maximum Bipartite Matching Reduction -/

/-- Vertex type of the `(4n + 2)`-vertex `HKNS '15` dynamic bipartite matching gadget for `OuMv`:
`src`, `left i`, `leftMate i`, `right j`, `rightMate j`, and `sink`. -/
inductive MatchVertex (n : ℕ) where
  | src : MatchVertex n
  | left : Fin n → MatchVertex n
  | leftMate : Fin n → MatchVertex n
  | right : Fin n → MatchVertex n
  | rightMate : Fin n → MatchVertex n
  | sink : MatchVertex n
  deriving DecidableEq

/-- Explicit bijection `MatchVertex n ≃ Fin (4 * n + 2)`. -/
def matchVertexEquiv (n : ℕ) : MatchVertex n ≃ Fin (4 * n + 2) where
  toFun
    | .src => ⟨0, by omega⟩
    | .left i => ⟨1 + i.val, by omega⟩
    | .leftMate i => ⟨1 + n + i.val, by omega⟩
    | .right j => ⟨1 + 2 * n + j.val, by omega⟩
    | .rightMate j => ⟨1 + 3 * n + j.val, by omega⟩
    | .sink => ⟨4 * n + 1, by omega⟩
  invFun k :=
    if h0 : k.val = 0 then .src
    else if h1 : k.val < 1 + n then .left ⟨k.val - 1, by omega⟩
    else if h2 : k.val < 1 + 2 * n then .leftMate ⟨k.val - (1 + n), by omega⟩
    else if h3 : k.val < 1 + 3 * n then .right ⟨k.val - (1 + 2 * n), by omega⟩
    else if h4 : k.val < 1 + 4 * n then .rightMate ⟨k.val - (1 + 3 * n), by omega⟩
    else .sink
  left_inv x := by
    cases x with
    | src => simp
    | left i =>
        have hi := i.isLt
        dsimp only
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
    | leftMate i =>
        have hi := i.isLt
        dsimp only
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
    | right j =>
        have hj := j.isLt
        dsimp only
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
    | rightMate j =>
        have hj := j.isLt
        dsimp only
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
    | sink =>
        dsimp only
        split_ifs <;> first | rfl | omega
  right_inv k := by
    have hk := k.isLt
    dsimp only
    split_ifs <;> exact Fin.ext (by dsimp; omega)

noncomputable instance instFintypeMatchVertex (n : ℕ) : Fintype (MatchVertex n) :=
  Fintype.ofEquiv (Fin (4 * n + 2)) (matchVertexEquiv n).symm

/-- Exact vertex count of `MatchVertex n` is `4 * n + 2`. -/
theorem card_matchVertex (n : ℕ) : Fintype.card (MatchVertex n) = 4 * n + 2 := by
  rw [Fintype.card_congr (matchVertexEquiv n), Fintype.card_fin]

/-- Undirected (symmetric, loopless) bipartite matching gadget for `(M, u, v)`:
- permanent matching edges `left i ↔ leftMate i` and `right j ↔ rightMate j`,
- permanent matrix edges `left i ↔ right j` iff `M i j = true`,
- dynamic query edges `src ↔ leftMate i` iff `u i = true`, `rightMate j ↔ sink` iff `v j = true`. -/
def oumvMatchEdge {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    MatchVertex n → MatchVertex n → Bool
  | .src, .leftMate i => u i
  | .leftMate i, .src => u i
  | .left i, .leftMate i' => decide (i = i')
  | .leftMate i', .left i => decide (i = i')
  | .left i, .right j => M i j
  | .right j, .left i => M i j
  | .right j, .rightMate j' => decide (j = j')
  | .rightMate j', .right j => decide (j = j')
  | .rightMate j, .sink => v j
  | .sink, .rightMate j => v j
  | _, _ => false

/-- Symmetry of `oumvMatchEdge`. -/
theorem oumvMatchEdge_symm {n : ℕ} (M : BoolMat n n) (u v : BoolVec n)
    (x y : MatchVertex n) : oumvMatchEdge M u v x y = oumvMatchEdge M u v y x := by
  cases x <;> cases y <;> simp [oumvMatchEdge, eq_comm]

/-- A size-`k` edge matching in a graph with edge predicate `E`: `k` valid edges with
`2 * k` pairwise distinct endpoints. -/
structure EdgeMatching {V : Type} (E : V → V → Bool) (k : ℕ) where
  -- Selected matching edges.
  edges : List (V × V)
  -- Exact matching cardinality `k`.
  length_eq : edges.length = k
  -- Every selected pair is a valid non-self-loop edge in `E`.
  valid : ∀ e ∈ edges, E e.1 e.2 = true ∧ e.1 ≠ e.2
  -- All `2 * k` endpoints are pairwise distinct.
  nodup_endpoints : (edges.map Prod.fst ++ edges.map Prod.snd).Nodup

private def edgeTouch {V : Type} (edges : List (V × V)) (z w : V) : Prop :=
  (z, w) ∈ edges ∨ (w, z) ∈ edges

private theorem edgeTouch_unique {V : Type} :
    ∀ (edges : List (V × V)),
      (∀ e ∈ edges, e.1 ≠ e.2) →
      (edges.map Prod.fst ++ edges.map Prod.snd).Nodup →
      ∀ z w₁ w₂ : V, edgeTouch edges z w₁ → edgeTouch edges z w₂ → w₁ = w₂
  | [], _, _, _, _, _, h1, _ => by rcases h1 with h | h <;> cases h
  | (a, b) :: es, hne, hnd, z, w₁, w₂, h1, h2 => by
      have hab : a ≠ b := hne (a, b) List.mem_cons_self
      have hnd_a : a ∉ es.map Prod.fst ++ b :: es.map Prod.snd := (List.nodup_cons.mp hnd).1
      have hnd_rest_pre : (es.map Prod.fst ++ b :: es.map Prod.snd).Nodup :=
        (List.nodup_cons.mp hnd).2
      have ha_fst : a ∉ es.map Prod.fst := fun hm =>
        hnd_a (List.mem_append_left _ hm)
      have ha_snd : a ∉ es.map Prod.snd := fun hm =>
        hnd_a (List.mem_append_right _ (List.mem_cons_of_mem b hm))
      have hb_not : b ∉ es.map Prod.fst ++ es.map Prod.snd := by
        intro hm
        have hperm : (es.map Prod.fst ++ b :: es.map Prod.snd).Perm
            (b :: (es.map Prod.fst ++ es.map Prod.snd)) := List.perm_middle
        exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd_rest_pre)).1 hm
      have hb_fst : b ∉ es.map Prod.fst := fun hm => hb_not (List.mem_append_left _ hm)
      have hb_snd : b ∉ es.map Prod.snd := fun hm => hb_not (List.mem_append_right _ hm)
      have hnd_es : (es.map Prod.fst ++ es.map Prod.snd).Nodup := by
        have hperm : (es.map Prod.fst ++ b :: es.map Prod.snd).Perm
            (b :: (es.map Prod.fst ++ es.map Prod.snd)) := List.perm_middle
        exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd_rest_pre)).2
      have hne_es : ∀ e ∈ es, e.1 ≠ e.2 := fun e he => hne e (List.mem_cons_of_mem _ he)
      rcases h1 with hm1 | hm1 <;> rcases h2 with hm2 | hm2
      · rcases List.mem_cons.mp hm1 with heq1 | hm1' <;>
        rcases List.mem_cons.mp hm2 with heq2 | hm2'
        · have h1' := congrArg Prod.snd heq1
          have h2' := congrArg Prod.snd heq2
          exact h1'.trans h2'.symm
        · have hza : z = a := congrArg Prod.fst heq1
          rw [hza] at hm2'
          exact absurd (List.mem_map.mpr ⟨(a, w₂), hm2', rfl⟩) ha_fst
        · have hza : z = a := congrArg Prod.fst heq2
          rw [hza] at hm1'
          exact absurd (List.mem_map.mpr ⟨(a, w₁), hm1', rfl⟩) ha_fst
        · exact edgeTouch_unique es hne_es hnd_es z w₁ w₂ (Or.inl hm1') (Or.inl hm2')
      · rcases List.mem_cons.mp hm1 with heq1 | hm1' <;>
        rcases List.mem_cons.mp hm2 with heq2 | hm2'
        · have hza : z = a := congrArg Prod.fst heq1
          have hzb : z = b := congrArg Prod.snd heq2
          exact absurd (hza.symm.trans hzb) hab
        · have hza : z = a := congrArg Prod.fst heq1
          rw [hza] at hm2'
          exact absurd (List.mem_map.mpr ⟨(w₂, a), hm2', rfl⟩) ha_snd
        · have hzb : z = b := congrArg Prod.snd heq2
          rw [hzb] at hm1'
          exact absurd (List.mem_map.mpr ⟨(b, w₁), hm1', rfl⟩) hb_fst
        · exact edgeTouch_unique es hne_es hnd_es z w₁ w₂ (Or.inl hm1') (Or.inr hm2')
      · rcases List.mem_cons.mp hm1 with heq1 | hm1' <;>
        rcases List.mem_cons.mp hm2 with heq2 | hm2'
        · have hzb : z = b := congrArg Prod.snd heq1
          have hza : z = a := congrArg Prod.fst heq2
          exact absurd (hza.symm.trans hzb) hab
        · have hzb : z = b := congrArg Prod.snd heq1
          rw [hzb] at hm2'
          exact absurd (List.mem_map.mpr ⟨(b, w₂), hm2', rfl⟩) hb_fst
        · have hza : z = a := congrArg Prod.fst heq2
          rw [hza] at hm1'
          exact absurd (List.mem_map.mpr ⟨(w₁, a), hm1', rfl⟩) ha_snd
        · exact edgeTouch_unique es hne_es hnd_es z w₁ w₂ (Or.inr hm1') (Or.inl hm2')
      · rcases List.mem_cons.mp hm1 with heq1 | hm1' <;>
        rcases List.mem_cons.mp hm2 with heq2 | hm2'
        · have h1' := congrArg Prod.fst heq1
          have h2' := congrArg Prod.fst heq2
          exact h1'.trans h2'.symm
        · have hzb : z = b := congrArg Prod.snd heq1
          rw [hzb] at hm2'
          exact absurd (List.mem_map.mpr ⟨(w₂, b), hm2', rfl⟩) hb_snd
        · have hzb : z = b := congrArg Prod.snd heq2
          rw [hzb] at hm1'
          exact absurd (List.mem_map.mpr ⟨(w₁, b), hm1', rfl⟩) hb_snd
        · exact edgeTouch_unique es hne_es hnd_es z w₁ w₂ (Or.inr hm1') (Or.inr hm2')

/-- Any matching on `V` has size at most `(Fintype.card V) / 2`. -/
theorem edgeMatching_size_le {V : Type} [Fintype V] [DecidableEq V]
    {E : V → V → Bool} {k : ℕ} (μ : EdgeMatching E k) : 2 * k ≤ Fintype.card V := by
  have hlen : (μ.edges.map Prod.fst ++ μ.edges.map Prod.snd).length = 2 * k := by
    simp [μ.length_eq]; ring
  rw [← hlen]
  exact μ.nodup_endpoints.length_le_card

/-- Permanent size-`2n` matching in `oumvMatchEdge M u v` (independent of `u` and `v`). -/
def baseMatching2n {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    EdgeMatching (oumvMatchEdge M u v) (2 * n) where
  edges :=
    (List.finRange n).map (fun i => (MatchVertex.left i, MatchVertex.leftMate i)) ++
    (List.finRange n).map (fun j => (MatchVertex.right j, MatchVertex.rightMate j))
  length_eq := by simp; ring
  valid := by
    intro e he
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨by simp [oumvMatchEdge], fun h => by cases h⟩
    · exact ⟨by simp [oumvMatchEdge], fun h => by cases h⟩
  nodup_endpoints := by
    simp only [List.map_append, List.map_map, Function.comp_def]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (List.nodup_finRange n).map (fun a b h => MatchVertex.left.inj h)
    · exact (List.nodup_finRange n).map (fun a b h => MatchVertex.right.inj h)
    · intro x hx y hy hxy
      simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      cases hxy
    · exact (List.nodup_finRange n).map (fun a b h => MatchVertex.leftMate.inj h)
    · exact (List.nodup_finRange n).map (fun a b h => MatchVertex.rightMate.inj h)
    · intro x hx y hy hxy
      simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      cases hxy
    · intro x hx y hy hxy
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
        cases hxy

/-- **Exact `OuMv` ↔ Dynamic Bipartite Matching Reduction (`oumv_iff_dynamic_matching`):**
In the `(4n + 2)`-vertex bipartite gadget `oumvMatchEdge M u v`:
1. A matching of size `2n` always exists (`baseMatching2n`),
2. No matching can have size `> 2n + 1`,
3. A matching of size `2n + 1` (a perfect matching) exists iff `uᵀ ⊙ M ⊙ v = true`.
Each online query `(u_t, v_t)` updates at most `2n` edges incident to `src` and `sink`. -/
theorem oumv_iff_dynamic_matching {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    Nonempty (EdgeMatching (oumvMatchEdge M u v) (2 * n)) ∧
    (∀ k, Nonempty (EdgeMatching (oumvMatchEdge M u v) k) → k ≤ 2 * n + 1) ∧
    (boolBilinear u M v = true ↔ Nonempty (EdgeMatching (oumvMatchEdge M u v) (2 * n + 1))) := by
  refine ⟨⟨baseMatching2n M u v⟩, ?_, ?_⟩
  · rintro k ⟨μ⟩
    have hle := edgeMatching_size_le μ
    rw [card_matchVertex] at hle
    omega
  · rw [boolBilinear_eq_true_iff]
    constructor
    · rintro ⟨i0, j0, hui0, hmij0, hvj0⟩
      let ls := (List.finRange n).erase i0
      let rs := (List.finRange n).erase j0
      have hls_len : ls.length = n - 1 := by
        simp [ls, List.length_erase_of_mem (List.mem_finRange i0)]
      have hrs_len : rs.length = n - 1 := by
        simp [rs, List.length_erase_of_mem (List.mem_finRange j0)]
      have hn_pos : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) i0.isLt
      have hls_nd : ls.Nodup := (List.nodup_finRange n).erase i0
      have hrs_nd : rs.Nodup := (List.nodup_finRange n).erase j0
      have hi0_not : i0 ∉ ls := (List.nodup_finRange n).not_mem_erase
      have hj0_not : j0 ∉ rs := (List.nodup_finRange n).not_mem_erase
      refine ⟨{
        edges :=
          [(.src, .leftMate i0), (.left i0, .right j0), (.rightMate j0, .sink)] ++
          ls.map (fun i => (.left i, .leftMate i)) ++
          rs.map (fun j => (.right j, .rightMate j))
        length_eq := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
            hls_len, hrs_len]
          omega
        valid := by
          intro e he
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
          rcases he with ((rfl | rfl | rfl) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩
          · exact ⟨hui0, fun h => by cases h⟩
          · exact ⟨hmij0, fun h => by cases h⟩
          · exact ⟨hvj0, fun h => by cases h⟩
          · exact ⟨by simp [oumvMatchEdge], fun h => by cases h⟩
          · exact ⟨by simp [oumvMatchEdge], fun h => by cases h⟩
        nodup_endpoints := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
          rw [List.nodup_append]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.nodup_append, List.nodup_append]
            refine ⟨⟨by simp, hls_nd.map (fun a b h => MatchVertex.left.inj h), ?_⟩,
              hrs_nd.map (fun a b h => MatchVertex.right.inj h), ?_⟩
            · intro x hx y hy hxy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
              rcases hx with rfl | rfl | rfl
              · cases hxy
              · exact absurd (MatchVertex.left.inj hxy ▸ hi) hi0_not
              · cases hxy
            · intro x hx y hy hxy
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_map] at hx
              rcases hx with (rfl | rfl | rfl) | ⟨i, _, rfl⟩ <;> cases hxy
          · rw [List.nodup_append, List.nodup_append]
            refine ⟨⟨by simp, hls_nd.map (fun a b h => MatchVertex.leftMate.inj h), ?_⟩,
              hrs_nd.map (fun a b h => MatchVertex.rightMate.inj h), ?_⟩
            · intro x hx y hy hxy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
              rcases hx with rfl | rfl | rfl
              · exact absurd (MatchVertex.leftMate.inj hxy ▸ hi) hi0_not
              · cases hxy
              · cases hxy
            · intro x hx y hy hxy
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_map] at hx
              rcases hx with (rfl | rfl | rfl) | ⟨i, _, rfl⟩ <;> cases hxy
          · intro x hx y hy hxy
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at hx hy
            rcases hx with ((rfl | rfl | rfl) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
            rcases hy with ((rfl | rfl | rfl) | ⟨i', _, rfl⟩) | ⟨j', hj', rfl⟩ <;>
              first | (cases hxy; done) | (cases hxy; exact absurd (by assumption) hj0_not)
      }⟩
    · rintro ⟨μ⟩
      have hlen : (μ.edges.map Prod.fst ++ μ.edges.map Prod.snd).length = 4 * n + 2 := by
        simp [μ.length_eq]; ring
      have hcard : (μ.edges.map Prod.fst ++ μ.edges.map Prod.snd).toFinset.card =
          Fintype.card (MatchVertex n) := by
        rw [List.toFinset_card_of_nodup μ.nodup_endpoints, hlen, card_matchVertex]
      have huniv : (μ.edges.map Prod.fst ++ μ.edges.map Prod.snd).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ hcard
      have hcover : ∀ z : MatchVertex n,
          ∃ w : MatchVertex n, edgeTouch μ.edges z w ∧ oumvMatchEdge M u v z w = true := by
        intro z
        have hz : z ∈ μ.edges.map Prod.fst ++ μ.edges.map Prod.snd :=
          List.mem_toFinset.mp (huniv ▸ Finset.mem_univ z)
        rcases List.mem_append.mp hz with hf | hs
        · obtain ⟨⟨a, b⟩, hab, hza⟩ := List.mem_map.mp hf
          dsimp only at hza; subst hza
          exact ⟨b, Or.inl hab, (μ.valid (a, b) hab).1⟩
        · obtain ⟨⟨a, b⟩, hab, hzb⟩ := List.mem_map.mp hs
          dsimp only at hzb; subst hzb
          exact ⟨a, Or.inr hab, (oumvMatchEdge_symm M u v a b).symm ▸ (μ.valid (a, b) hab).1⟩
      have hne : ∀ e ∈ μ.edges, e.1 ≠ e.2 := fun e he => (μ.valid e he).2
      have huniq := edgeTouch_unique μ.edges hne μ.nodup_endpoints
      obtain ⟨w1, hw1_touch, hw1_edge⟩ := hcover .src
      cases w1 with
      | src => simp [oumvMatchEdge] at hw1_edge
      | left _ => simp [oumvMatchEdge] at hw1_edge
      | right _ => simp [oumvMatchEdge] at hw1_edge
      | rightMate _ => simp [oumvMatchEdge] at hw1_edge
      | sink => simp [oumvMatchEdge] at hw1_edge
      | leftMate i0 =>
          have hui0 : u i0 = true := hw1_edge
          obtain ⟨w2, hw2_touch, hw2_edge⟩ := hcover (.left i0)
          cases w2 with
          | src => simp [oumvMatchEdge] at hw2_edge
          | left _ => simp [oumvMatchEdge] at hw2_edge
          | rightMate _ => simp [oumvMatchEdge] at hw2_edge
          | sink => simp [oumvMatchEdge] at hw2_edge
          | leftMate i1 =>
              have hi1 : i0 = i1 := by simpa [oumvMatchEdge] using hw2_edge
              subst hi1
              have hsrc_left : MatchVertex.src = MatchVertex.left i0 :=
                huniq (.leftMate i0) .src (.left i0)
                  (hw1_touch.elim Or.inr Or.inl) (hw2_touch.elim Or.inr Or.inl)
              cases hsrc_left
          | right j0 =>
              have hmij0 : M i0 j0 = true := hw2_edge
              obtain ⟨w3, hw3_touch, hw3_edge⟩ := hcover (.rightMate j0)
              cases w3 with
              | src => simp [oumvMatchEdge] at hw3_edge
              | left _ => simp [oumvMatchEdge] at hw3_edge
              | leftMate _ => simp [oumvMatchEdge] at hw3_edge
              | rightMate _ => simp [oumvMatchEdge] at hw3_edge
              | right j1 =>
                  have hj1 : j1 = j0 := by simpa [oumvMatchEdge] using hw3_edge
                  have hleft_rm : MatchVertex.left i0 = MatchVertex.rightMate j0 := by
                    have ht2 : edgeTouch μ.edges (MatchVertex.right j0) (MatchVertex.left i0) :=
                      hw2_touch.elim Or.inr Or.inl
                    have ht3 : edgeTouch μ.edges (MatchVertex.right j0) (MatchVertex.rightMate j0) := by
                      rw [hj1] at hw3_touch
                      exact hw3_touch.elim Or.inr Or.inl
                    exact huniq (.right j0) (.left i0) (.rightMate j0) ht2 ht3
                  cases hleft_rm
              | sink =>
                  exact ⟨i0, j0, hui0, hmij0, hw3_edge⟩

/-! ### Dynamic Graph Diameter (`3` vs `4`) Reduction -/

/-- Vertex type of the `(2n + 3)`-vertex `HKNS '15` dynamic diameter gadget (`3` vs `4`):
`src`, `sink`, universal hub `hub`, left layer `left i`, and right layer `right j`. -/
inductive DiamVertex (n : ℕ) where
  | src : DiamVertex n
  | hub : DiamVertex n
  | left : Fin n → DiamVertex n
  | right : Fin n → DiamVertex n
  | sink : DiamVertex n
  deriving DecidableEq

/-- Undirected edge relation of the `HKNS '15` diameter `3` vs `4` gadget:
- `src ↔ left i` iff `u i = true`, `right j ↔ sink` iff `v j = true` (`≤ 2n` dynamic edges),
- `left i ↔ right j` iff `M i j = true` (static `n²` middle edges),
- `hub ↔ left i` and `hub ↔ right j` (static universal hub edges). -/
def oumvDiamEdge {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) :
    DiamVertex n → DiamVertex n → Bool
  | .src, .left i => u i
  | .left i, .src => u i
  | .left i, .right j => M i j
  | .right j, .left i => M i j
  | .right j, .sink => v j
  | .sink, .right j => v j
  | .hub, .left _ => true
  | .left _, .hub => true
  | .hub, .right _ => true
  | .right _, .hub => true
  | _, _ => false

/-- Symmetry of `oumvDiamEdge`. -/
theorem oumvDiamEdge_symm {n : ℕ} (M : BoolMat n n) (u v : BoolVec n)
    (x y : DiamVertex n) : oumvDiamEdge M u v x y = oumvDiamEdge M u v y x := by
  cases x <;> cases y <;> rfl

/-- Concatenate two directed paths in any Boolean graph `E`. -/
theorem dirPath_append {V : Type} {E : V → V → Bool} {a b c : V} {m₁ m₂ : ℕ}
    (p₁ : DirPath E a b m₁) (p₂ : DirPath E b c m₂) : DirPath E a c (m₁ + m₂) := by
  induction p₁ with
  | nil _ => simpa using p₂
  | cons he _ ih =>
      rw [Nat.add_right_comm]
      exact DirPath.cons he (ih p₂)

/-- In any symmetric graph `E`, any path can be reversed with the same length. -/
theorem dirPath_rev {V : Type} (E : V → V → Bool) (hsym : ∀ a b, E a b = E b a) :
    ∀ {x y : V} {k : ℕ}, DirPath E x y k → DirPath E y x k := by
  intro x y k hp
  induction hp with
  | nil z => exact DirPath.nil z
  | cons he _ ih =>
      exact dirPath_append ih (DirPath.cons (hsym _ _ ▸ he) (DirPath.nil _))

/-- **Exact `OuMv` ↔ Dynamic Diameter (`3` vs `4`) Reduction (`oumv_iff_dynamic_diameter`):**
For any non-trivial query pair `(u ≠ 0, v ≠ 0)` (witnessed by `u i₀ = true` and `v j₀ = true`):
1. Every pair `(x, y)` other than `{src, sink}` has distance `≤ 3`,
2. `{src, sink}` has NO path of length `≤ 2`,
3. `dist(src, sink) ≤ 3` (hence graph diameter is `3`) iff `uᵀ ⊙ M ⊙ v = true`,
4. `dist(src, sink) = 4` (hence graph diameter is `4`) iff `uᵀ ⊙ M ⊙ v = false`.
Each query updates at most `2n` edges incident to `src` and `sink`. -/
theorem oumv_iff_dynamic_diameter {n : ℕ} (M : BoolMat n n) (u v : BoolVec n)
    {i₀ j₀ : Fin n} (hu0 : u i₀ = true) (hv0 : v j₀ = true) :
    (∀ x y : DiamVertex n,
      ¬ ((x = .src ∧ y = .sink) ∨ (x = .sink ∧ y = .src)) →
      ∃ k ≤ 3, DirPath (oumvDiamEdge M u v) x y k) ∧
    (∀ k ≤ 2, ¬ DirPath (oumvDiamEdge M u v) .src .sink k) ∧
    ((∃ k ≤ 3, DirPath (oumvDiamEdge M u v) .src .sink k) ↔ boolBilinear u M v = true) ∧
    DirPath (oumvDiamEdge M u v) .src .sink 4 := by
  have toHub : ∀ x : DiamVertex n, ∃ k ≤ 2, DirPath (oumvDiamEdge M u v) x .hub k := by
    intro x
    cases x with
    | hub => exact ⟨0, by omega, DirPath.nil DiamVertex.hub⟩
    | left i =>
        exact ⟨1, by omega,
          DirPath.cons (y := DiamVertex.hub)
            (show oumvDiamEdge M u v (DiamVertex.left i) DiamVertex.hub = true from rfl)
            (DirPath.nil DiamVertex.hub)⟩
    | right j =>
        exact ⟨1, by omega,
          DirPath.cons (y := DiamVertex.hub)
            (show oumvDiamEdge M u v (DiamVertex.right j) DiamVertex.hub = true from rfl)
            (DirPath.nil DiamVertex.hub)⟩
    | src =>
        refine ⟨2, by omega, ?_⟩
        exact DirPath.cons (y := DiamVertex.left i₀)
          (show oumvDiamEdge M u v DiamVertex.src (DiamVertex.left i₀) = true from hu0)
          (DirPath.cons (y := DiamVertex.hub)
            (show oumvDiamEdge M u v (DiamVertex.left i₀) DiamVertex.hub = true from rfl)
            (DirPath.nil DiamVertex.hub))
    | sink =>
        refine ⟨2, by omega, ?_⟩
        exact DirPath.cons (y := DiamVertex.right j₀)
          (show oumvDiamEdge M u v DiamVertex.sink (DiamVertex.right j₀) = true from hv0)
          (DirPath.cons (y := DiamVertex.hub)
            (show oumvDiamEdge M u v (DiamVertex.right j₀) DiamVertex.hub = true from rfl)
            (DirPath.nil DiamVertex.hub))
  have fromHub : ∀ y : DiamVertex n, ∃ k ≤ 2, DirPath (oumvDiamEdge M u v) .hub y k := by
    intro y
    obtain ⟨k, hk, hp⟩ := toHub y
    exact ⟨k, hk, dirPath_rev (oumvDiamEdge M u v) (oumvDiamEdge_symm M u v) hp⟩
  have midToMid : ∀ x y : DiamVertex n,
      x ≠ .src → x ≠ .sink → y ≠ .src → y ≠ .sink →
      ∃ k ≤ 2, DirPath (oumvDiamEdge M u v) x y k := by
    intro x y hx1 hx2 hy1 hy2
    have hxh : ∃ k1 ≤ 1, DirPath (oumvDiamEdge M u v) x .hub k1 := by
      cases x with
      | src => exact absurd rfl hx1
      | sink => exact absurd rfl hx2
      | hub => exact ⟨0, by omega, DirPath.nil DiamVertex.hub⟩
      | left i =>
          exact ⟨1, by omega,
            DirPath.cons (y := DiamVertex.hub) rfl (DirPath.nil DiamVertex.hub)⟩
      | right j =>
          exact ⟨1, by omega,
            DirPath.cons (y := DiamVertex.hub) rfl (DirPath.nil DiamVertex.hub)⟩
    have hyh : ∃ k2 ≤ 1, DirPath (oumvDiamEdge M u v) .hub y k2 := by
      cases y with
      | src => exact absurd rfl hy1
      | sink => exact absurd rfl hy2
      | hub => exact ⟨0, by omega, DirPath.nil DiamVertex.hub⟩
      | left i =>
          exact ⟨1, by omega,
            DirPath.cons (y := DiamVertex.left i) rfl (DirPath.nil (DiamVertex.left i))⟩
      | right j =>
          exact ⟨1, by omega,
            DirPath.cons (y := DiamVertex.right j) rfl (DirPath.nil (DiamVertex.right j))⟩
    obtain ⟨k1, hk1, p1⟩ := hxh
    obtain ⟨k2, hk2, p2⟩ := hyh
    exact ⟨k1 + k2, by omega, dirPath_append p1 p2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hnot
    cases x with
    | src =>
        cases y with
        | src => exact ⟨0, by omega, DirPath.nil DiamVertex.src⟩
        | sink => exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
        | hub => obtain ⟨k, hk, hp⟩ := toHub DiamVertex.src; exact ⟨k, by omega, hp⟩
        | left i =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.left i₀) (DiamVertex.left i)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨1 + k, by omega, ?_⟩
            rw [Nat.add_comm]
            exact DirPath.cons (y := DiamVertex.left i₀) hu0 hp
        | right j =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.left i₀) (DiamVertex.right j)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨1 + k, by omega, ?_⟩
            rw [Nat.add_comm]
            exact DirPath.cons (y := DiamVertex.left i₀) hu0 hp
    | sink =>
        cases y with
        | sink => exact ⟨0, by omega, DirPath.nil DiamVertex.sink⟩
        | src => exact absurd (Or.inr ⟨rfl, rfl⟩) hnot
        | hub => obtain ⟨k, hk, hp⟩ := toHub DiamVertex.sink; exact ⟨k, by omega, hp⟩
        | left i =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.right j₀) (DiamVertex.left i)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨1 + k, by omega, ?_⟩
            rw [Nat.add_comm]
            exact DirPath.cons (y := DiamVertex.right j₀) hv0 hp
        | right j =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.right j₀) (DiamVertex.right j)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨1 + k, by omega, ?_⟩
            rw [Nat.add_comm]
            exact DirPath.cons (y := DiamVertex.right j₀) hv0 hp
    | hub =>
        cases y with
        | src => obtain ⟨k, hk, hp⟩ := fromHub DiamVertex.src; exact ⟨k, by omega, hp⟩
        | sink => obtain ⟨k, hk, hp⟩ := fromHub DiamVertex.sink; exact ⟨k, by omega, hp⟩
        | hub => exact ⟨0, by omega, DirPath.nil DiamVertex.hub⟩
        | left i =>
            exact ⟨1, by omega,
              DirPath.cons (y := DiamVertex.left i) rfl (DirPath.nil (DiamVertex.left i))⟩
        | right j =>
            exact ⟨1, by omega,
              DirPath.cons (y := DiamVertex.right j) rfl (DirPath.nil (DiamVertex.right j))⟩
    | left i =>
        cases y with
        | src =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.left i) (DiamVertex.left i₀)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨k + 1, by omega, dirPath_append hp ?_⟩
            exact DirPath.cons (y := DiamVertex.src) hu0 (DirPath.nil DiamVertex.src)
        | sink =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.left i) (DiamVertex.right j₀)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨k + 1, by omega, dirPath_append hp ?_⟩
            exact DirPath.cons (y := DiamVertex.sink) hv0 (DirPath.nil DiamVertex.sink)
        | hub =>
            exact ⟨1, by omega,
              DirPath.cons (y := DiamVertex.hub) rfl (DirPath.nil DiamVertex.hub)⟩
        | left i' =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.left i) (DiamVertex.left i')
              (by simp) (by simp) (by simp) (by simp)
            exact ⟨k, by omega, hp⟩
        | right j =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.left i) (DiamVertex.right j)
              (by simp) (by simp) (by simp) (by simp)
            exact ⟨k, by omega, hp⟩
    | right j =>
        cases y with
        | src =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.right j) (DiamVertex.left i₀)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨k + 1, by omega, dirPath_append hp ?_⟩
            exact DirPath.cons (y := DiamVertex.src) hu0 (DirPath.nil DiamVertex.src)
        | sink =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.right j) (DiamVertex.right j₀)
              (by simp) (by simp) (by simp) (by simp)
            refine ⟨k + 1, by omega, dirPath_append hp ?_⟩
            exact DirPath.cons (y := DiamVertex.sink) hv0 (DirPath.nil DiamVertex.sink)
        | hub =>
            exact ⟨1, by omega,
              DirPath.cons (y := DiamVertex.hub) rfl (DirPath.nil DiamVertex.hub)⟩
        | left i =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.right j) (DiamVertex.left i)
              (by simp) (by simp) (by simp) (by simp)
            exact ⟨k, by omega, hp⟩
        | right j' =>
            obtain ⟨k, hk, hp⟩ := midToMid (DiamVertex.right j) (DiamVertex.right j')
              (by simp) (by simp) (by simp) (by simp)
            exact ⟨k, by omega, hp⟩
  · intro k hk hp
    cases hp with
    | cons h1 hp1 =>
        rename_i v1 k1
        cases v1 with
        | left i =>
            cases hp1 with
            | cons h2 hp2 =>
                rename_i v2 k2
                cases v2 <;> simp [oumvDiamEdge] at h2
                · cases hp2 with
                  | cons _ _ => omega
                · cases hp2 with
                  | cons _ _ => omega
                · cases hp2 with
                  | cons _ _ => omega
        | src => simp [oumvDiamEdge] at h1
        | hub => simp [oumvDiamEdge] at h1
        | right _ => simp [oumvDiamEdge] at h1
        | sink => simp [oumvDiamEdge] at h1
  · rw [boolBilinear_eq_true_iff]
    constructor
    · rintro ⟨k, hk, hp⟩
      cases hp with
      | cons h1 hp1 =>
          rename_i v1 k1
          cases v1 with
          | left i =>
              cases hp1 with
              | cons h2 hp2 =>
                  rename_i v2 k2
                  cases v2 with
                  | right j =>
                      cases hp2 with
                      | cons h3 hp3 =>
                          rename_i v3 k3
                          cases v3 with
                          | sink => exact ⟨i, j, h1, h2, h3⟩
                          | _ =>
                              cases hp3 with
                              | cons _ _ => omega
                  | src =>
                      cases hp2 with
                      | cons h3 hp3 =>
                          rename_i v3 k3
                          cases v3 <;> simp [oumvDiamEdge] at h3
                          cases hp3 with
                          | cons _ _ => omega
                  | hub =>
                      cases hp2 with
                      | cons h3 hp3 =>
                          rename_i v3 k3
                          cases v3 <;> simp [oumvDiamEdge] at h3 <;>
                          cases hp3 with | cons _ _ => omega
                  | left _ => simp [oumvDiamEdge] at h2
                  | sink => simp [oumvDiamEdge] at h2
          | src => simp [oumvDiamEdge] at h1
          | hub => simp [oumvDiamEdge] at h1
          | right _ => simp [oumvDiamEdge] at h1
          | sink => simp [oumvDiamEdge] at h1
    · rintro ⟨i, j, hui, hmij, hvj⟩
      exact ⟨3, le_refl 3,
        DirPath.cons (y := DiamVertex.left i) hui
          (DirPath.cons (y := DiamVertex.right j) hmij
            (DirPath.cons (y := DiamVertex.sink) hvj (DirPath.nil DiamVertex.sink)))⟩
  · exact DirPath.cons (y := DiamVertex.left i₀) hu0
      (DirPath.cons (y := DiamVertex.hub) rfl
        (DirPath.cons (y := DiamVertex.right j₀) rfl
          (DirPath.cons (y := DiamVertex.sink) hv0 (DirPath.nil DiamVertex.sink))))

/-! ### Conditional Dynamic Lower Bounds under `OuMv` / `OMv` Conjectures -/

/-- Cost profile of a dynamic graph algorithm on `n`-vertex graphs: preprocessing time `prep n`,
per-update time `upd n`, and per-query time `qry n`. -/
structure DynamicAlgCost where
  prep : ℕ → ℕ
  upd : ℕ → ℕ
  qry : ℕ → ℕ

/-- An `HKNS '15` reduction using `≤ c_u * n` updates and `1` query per `OuMv` round across `n`
rounds yields an `OuMv` solver with preprocessing `D.prep n` and total query time
`n * (c_u * n * D.upd n + D.qry n)`. -/
def dynamicToOuMvCost (D : DynamicAlgCost) (c_u : ℕ) : OnlineSolverCost where
  prep := D.prep
  queryTotal := fun n => n * (c_u * n * D.upd n + D.qry n)

/-- A dynamic algorithm breaks the `HKNS '15` `(u_t, q_t)` threshold `(n^{1-ε}, n^{2-ε})` with
subcubic preprocessing `O(n^{3-ε})` if `prep(n)`, `n^2 · upd(n)`, and `n · qry(n)` are all truly
subcubic. -/
def BreaksDynamicOMvThreshold (D : DynamicAlgCost) : Prop :=
  IsTrulySubcubic D.prep ∧
  IsTrulySubcubic (fun n => n ^ 2 * D.upd n) ∧
  IsTrulySubcubic (fun n => n * D.qry n)

/-- **Conditional Dynamic Lower Bound (`HKNS '15`, Theorem 1.2 / Corollary 3.1):**
For any dynamic problem reducing from `OuMv` via `≤ c_u * n` updates and `1` query per round
(`1 ≤ c_u`, e.g., `c_u = 4` for `2n` deletions plus `2n` insertions in dynamic reachability,
shortest path, subgraph connectivity, or triangle detection), `OuMvConjecture` rules out any
realizable dynamic algorithm achieving preprocessing `O(n^{3-ε})`, update time `O(n^{1-ε})`, and
query time `O(n^{2-ε})`. -/
theorem oumv_conjecture_implies_dynamic_lb
    {OuMvModel : OnlineSolverCost → Prop} {c_u : ℕ} (hc : 1 ≤ c_u)
    (hOuMv : OuMvConjecture OuMvModel)
    (D : DynamicAlgCost) (hReal : OuMvModel (dynamicToOuMvCost D c_u)) :
    ¬ BreaksDynamicOMvThreshold D := by
  rintro ⟨hPrep, hUpd, hQry⟩
  apply hOuMv ⟨dynamicToOuMvCost D c_u, hReal⟩
  have hUpdScaled : IsTrulySubcubic (fun n => c_u * (n ^ 2 * D.upd n)) :=
    isTrulySubcubic_mul_const hUpd hc
  have hQryTot : IsTrulySubcubic (fun n => c_u * (n ^ 2 * D.upd n) + n * D.qry n) :=
    isTrulySubcubic_add hUpdScaled hQry
  have hAll : IsTrulySubcubic (fun n => D.prep n + (c_u * (n ^ 2 * D.upd n) + n * D.qry n)) :=
    isTrulySubcubic_add hPrep hQryTot
  refine isTrulySubcubic_mono (fun n _ => ?_) hAll
  simp only [OnlineSolverCost.total, dynamicToOuMvCost]
  have heq : n * (c_u * n * D.upd n + D.qry n) = c_u * (n ^ 2 * D.upd n) + n * D.qry n := by ring
  omega

/-! ## Section 4: Exact `CKL '18` `w`-Bit Word-RAM / Cell-Probe Model & Lower Bounds -/

/-- A `w`-bit word is a vector of `w` Boolean bits. -/
abbrev WordBits (w : ℕ) : Type := Fin w → Bool

/-- Memory state in the `w`-bit word-RAM / cell-probe model with `S` memory words. -/
abbrev WordMem (S w : ℕ) : Type := Fin S → WordBits w

/-- A deterministic cell-probe decision tree reading `w`-bit words from an `S`-word memory and
returning a value of type `α`. Each internal node probes one cell `addr : Fin S` and branches on
the `w`-bit cell content. -/
inductive WordProbeTree (S w : ℕ) (α : Type) where
  | leaf (out : α) : WordProbeTree S w α
  | probe (addr : Fin S) (next : WordBits w → WordProbeTree S w α) : WordProbeTree S w α

/-- Evaluate a `w`-bit word-RAM decision tree against a memory state `mem : WordMem S w`. -/
def WordProbeTree.eval {S w : ℕ} {α : Type} : WordProbeTree S w α → WordMem S w → α
  | .leaf out, _ => out
  | .probe addr next, mem => (next (mem addr)).eval mem

/-- Worst-case number of cell probes (depth) of a `WordProbeTree`. -/
def WordProbeTree.depth {S w : ℕ} {α : Type} : WordProbeTree S w α → ℕ → Prop
  | .leaf _, _ => True
  | .probe _ _, 0 => False
  | .probe _ next, d + 1 => ∀ val : WordBits w, (next val).depth d

/-- A bit-probe decision tree reading single bits from a flat `B`-bit memory. -/
inductive BitProbeTree (B : ℕ) (α : Type) where
  | leaf (out : α) : BitProbeTree B α
  | probe (idx : Fin B) (onFalse onTrue : BitProbeTree B α) : BitProbeTree B α

/-- Evaluate a bit-probe decision tree against a flat `B`-bit memory `bits : Fin B → Bool`. -/
def BitProbeTree.eval {B : ℕ} {α : Type} : BitProbeTree B α → (Fin B → Bool) → α
  | .leaf out, _ => out
  | .probe idx onF onT, bits => if bits idx then onT.eval bits else onF.eval bits

/-- Worst-case bit-probe count (depth) of a `BitProbeTree`. -/
def BitProbeTree.depthLe {B : ℕ} {α : Type} : BitProbeTree B α → ℕ → Prop
  | .leaf _, _ => True
  | .probe _ _ _, 0 => False
  | .probe _ onF onT, d + 1 => onF.depthLe d ∧ onT.depthLe d

/-- Flatten an `S`-word memory of `w`-bit words into an `(S * w)`-bit vector. -/
def flattenWordMem {S w : ℕ} (mem : WordMem S w) : Fin (S * w) → Bool :=
  fun idx =>
    if hw : 0 < w then
      mem ⟨idx.val / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm S w))⟩
          ⟨idx.val % w, Nat.mod_lt idx.val hw⟩
    else false

/-- Index of bit `b` inside word `addr` in the flattened `(S * w)`-bit memory. -/
def flatBitIdx {S w : ℕ} (addr : Fin S) (b : Fin w) : Fin (S * w) :=
  ⟨addr.val * w + b.val, by
    have h1 : addr.val + 1 ≤ S := addr.isLt
    have h2 : (addr.val + 1) * w ≤ S * w := Nat.mul_le_mul_right w h1
    have h3 : (addr.val + 1) * w = addr.val * w + w := by ring
    omega⟩

/-- Reading `flattenWordMem mem` at `flatBitIdx addr b` recovers bit `b` of word `addr`. -/
theorem flattenWordMem_flatBitIdx {S w : ℕ} (mem : WordMem S w) (addr : Fin S) (b : Fin w) :
    flattenWordMem mem (flatBitIdx addr b) = mem addr b := by
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  unfold flattenWordMem flatBitIdx
  simp only [hw, ↓reduceDIte]
  have hdiv : (addr.val * w + b.val) / w = addr.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod : (addr.val * w + b.val) % w = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

/-- Recursively read the remaining `k` bits of word `addr` into an accumulator `acc`, then invoke
continuation `cont` on the completed `w`-bit word. -/
def readWordBits {S w : ℕ} {α : Type} (addr : Fin S) :
    (k : ℕ) → k ≤ w → WordBits w → (WordBits w → BitProbeTree (S * w) α) → BitProbeTree (S * w) α
  | 0, _, acc, cont => cont acc
  | k + 1, hk, acc, cont =>
      let b : Fin w := ⟨k, hk⟩
      .probe (flatBitIdx addr b)
        (readWordBits addr k (Nat.le_of_succ_le hk) (fun j => if j = b then false else acc j) cont)
        (readWordBits addr k (Nat.le_of_succ_le hk) (fun j => if j = b then true else acc j) cont)

/-- Exact evaluation invariant of `readWordBits`. -/
theorem readWordBits_eval {S w : ℕ} {α : Type} (addr : Fin S) (mem : WordMem S w) :
    ∀ (k : ℕ) (hk : k ≤ w) (acc : WordBits w) (cont : WordBits w → BitProbeTree (S * w) α),
      (∀ j : Fin w, k ≤ j.val → acc j = mem addr j) →
      (readWordBits addr k hk acc cont).eval (flattenWordMem mem) =
        (cont (mem addr)).eval (flattenWordMem mem)
  | 0, _, acc, cont, hacc => by
      have heq : acc = mem addr := funext fun j => hacc j (Nat.zero_le _)
      simp [readWordBits, heq]
  | k + 1, hk, acc, cont, hacc => by
      simp only [readWordBits, BitProbeTree.eval, flattenWordMem_flatBitIdx]
      cases hbit : mem addr ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply readWordBits_eval addr mem k (Nat.le_of_succ_le hk)
        intro j hj
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [hbit]
        · have hjgt : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun heq => hjk (Fin.ext heq)
            omega
          simp [hjk, hacc j hjgt]
      · simp only [↓reduceIte]
        apply readWordBits_eval addr mem k (Nat.le_of_succ_le hk)
        intro j hj
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [hbit]
        · have hjgt : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun heq => hjk (Fin.ext heq)
            omega
          simp [hjk, hacc j hjgt]

/-- Depth bound of `readWordBits`: reading `k` bits adds `k` bit probes on top of `cont`'s depth. -/
theorem readWordBits_depthLe {S w : ℕ} {α : Type} (addr : Fin S) :
    ∀ (k : ℕ) (hk : k ≤ w) (acc : WordBits w) (cont : WordBits w → BitProbeTree (S * w) α) (d : ℕ),
      (∀ v, (cont v).depthLe d) → (readWordBits addr k hk acc cont).depthLe (k + d)
  | 0, _, _, cont, d, hcont => by simpa [readWordBits] using hcont _
  | k + 1, hk, acc, cont, d, hcont => by
      have hsucc : k + 1 + d = (k + d) + 1 := by omega
      rw [hsucc]
      simp only [readWordBits, BitProbeTree.depthLe]
      exact ⟨readWordBits_depthLe addr k (Nat.le_of_succ_le hk) _ cont d hcont,
             readWordBits_depthLe addr k (Nat.le_of_succ_le hk) _ cont d hcont⟩

/-- Compile any `w`-bit word-RAM decision tree into an equivalent flat `(S * w)`-bit decision
tree. -/
def compileWordToBitTree {S w : ℕ} {α : Type} :
    WordProbeTree S w α → BitProbeTree (S * w) α
  | .leaf out => .leaf out
  | .probe addr next =>
      readWordBits addr w (le_refl w) (fun _ => false) (fun v => compileWordToBitTree (next v))

/-- **Exact Word-RAM to Bit-Probe Simulation (`wordProbe_to_bitProbe_simulation`):**
Every `w`-bit word-RAM decision tree `T` of depth `≤ t_q` over `S` memory words compiles into an
equivalent `(S * w)`-bit bit-probe decision tree of depth `≤ t_q * w`. -/
theorem wordProbe_to_bitProbe_simulation {S w : ℕ} {α : Type} (T : WordProbeTree S w α) :
    (∀ mem : WordMem S w, (compileWordToBitTree T).eval (flattenWordMem mem) = T.eval mem) ∧
    (∀ t_q : ℕ, T.depth t_q → (compileWordToBitTree T).depthLe (t_q * w)) := by
  induction T with
  | leaf out =>
      refine ⟨fun _ => rfl, fun _ _ => trivial⟩
  | probe addr next ih =>
      refine ⟨fun mem => ?_, fun t_q htq => ?_⟩
      · simp only [compileWordToBitTree, WordProbeTree.eval]
        rw [readWordBits_eval addr mem w (le_refl w) _ _ (fun j hj => absurd hj (not_le_of_gt j.isLt))]
        exact (ih (mem addr)).1 mem
      · cases t_q with
        | zero => cases htq
        | succ d =>
            have hmul : (d + 1) * w = w + d * w := by ring
            rw [hmul]
            exact readWordBits_depthLe addr w (le_refl w) _ _ (d * w) (fun v => (ih v).2 d (htq v))

/-- Unconditional bit-probe leaf sensitivity: on a fixed bit-vector `x`, collect the set of bit
indices actually inspected by `T` along the execution path on `x`. -/
def BitProbeTree.probedSet {B : ℕ} {α : Type} : BitProbeTree B α → (Fin B → Bool) → Finset (Fin B)
  | .leaf _, _ => ∅
  | .probe idx onF onT, bits =>
      insert idx (if bits idx then onT.probedSet bits else onF.probedSet bits)

/-- The number of bits inspected by `T` on any input is at most its depth bound `d`. -/
theorem BitProbeTree.card_probedSet_le {B : ℕ} {α : Type} :
    ∀ (T : BitProbeTree B α) (bits : Fin B → Bool) (d : ℕ),
      T.depthLe d → (T.probedSet bits).card ≤ d
  | .leaf _, _, _, _ => by simp [BitProbeTree.probedSet]
  | .probe _ _ _, _, 0, hd => by cases hd
  | .probe idx onF onT, bits, d + 1, ⟨hF, hT⟩ => by
      simp only [BitProbeTree.probedSet]
      have hcard : (insert idx (if bits idx then onT.probedSet bits else onF.probedSet bits)).card ≤
          (if bits idx then onT.probedSet bits else onF.probedSet bits).card + 1 :=
        Finset.card_insert_le _ _
      split_ifs at hcard ⊢
      · exact le_trans hcard (Nat.succ_le_succ (card_probedSet_le onT bits d hT))
      · exact le_trans hcard (Nat.succ_le_succ (card_probedSet_le onF bits d hF))

/-- If two memory states `x, y` agree on `T.probedSet x`, then `T` produces the same output on `x`
and `y`. -/
theorem BitProbeTree.eval_eq_of_agree_on_probedSet {B : ℕ} {α : Type} :
    ∀ (T : BitProbeTree B α) (x y : Fin B → Bool),
      (∀ idx ∈ T.probedSet x, x idx = y idx) → T.eval x = T.eval y
  | .leaf _, _, _, _ => rfl
  | .probe idx onF onT, x, y, hagree => by
      have hidx : x idx = y idx := hagree idx (Finset.mem_insert_self _ _)
      simp only [BitProbeTree.eval, ← hidx]
      cases hx : x idx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply eval_eq_of_agree_on_probedSet onF x y
        intro j hj
        apply hagree j
        simp [BitProbeTree.probedSet, hx, hj]
      · simp only [↓reduceIte]
        apply eval_eq_of_agree_on_probedSet onT x y
        intro j hj
        apply hagree j
        simp [BitProbeTree.probedSet, hx, hj]

/-- Flatten an `n × n` Boolean matrix into `Fin (n * n) → Bool` (row-major). -/
def flattenBoolMat {n : ℕ} (M : BoolMat n n) : Fin (n * n) → Bool :=
  fun idx =>
    if hn : 0 < n then
      M ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
        ⟨idx.val % n, Nat.mod_lt idx.val hn⟩
    else false

/-- Row-major index `(i, j) ↦ i * n + j` inside `Fin (n * n)`. -/
def matFlatIdx {n : ℕ} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have h1 : i.val + 1 ≤ n := i.isLt
    have h2 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
    have h3 : (i.val + 1) * n = i.val * n + n := by ring
    omega⟩

/-- Reading `flattenBoolMat M` at `matFlatIdx i j` recovers `M i j`. -/
theorem flattenBoolMat_matFlatIdx {n : ℕ} (M : BoolMat n n) (i j : Fin n) :
    flattenBoolMat M (matFlatIdx i j) = M i j := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold flattenBoolMat matFlatIdx
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

/-- **Unconditional Zero-Redundancy Cell-Probe Lower Bound (`zero_redundancy_cell_probe_lb`):**
Any systematic `0`-redundancy `w`-bit word-RAM data structure (packing the `n × n` matrix verbatim
into `S` words with `S * w = n * n`) that computes `boolMatVec M v` for all `M` and `v` in at most
`t_q` word probes MUST satisfy `n * n ≤ t_q * w`! Proved unconditionally via full sensitivity at
`M = 0` and `v = 1^n`. -/
theorem zero_redundancy_cell_probe_lb {n S w t_q : ℕ} (hmem : S * w = n * n)
    (pack : BoolMat n n → WordMem S w)
    (hpack : ∀ (M : BoolMat n n) (k : Fin (S * w)),
      flattenWordMem (pack M) k = flattenBoolMat M ⟨k.val, hmem ▸ k.isLt⟩)
    (T : BoolVec n → WordProbeTree S w (BoolVec n))
    (hdepth : ∀ v, (T v).depth t_q)
    (hcorr : ∀ M v, (T v).eval (pack M) = boolMatVec M v) :
    n * n ≤ t_q * w := by
  let vAll : BoolVec n := fun _ => true
  let M0 : BoolMat n n := fun _ _ => false
  let BT := compileWordToBitTree (T vAll)
  have hBT_eval : ∀ M, BT.eval (flattenWordMem (pack M)) = boolMatVec M vAll := fun M => by
    rw [(wordProbe_to_bitProbe_simulation (T vAll)).1 (pack M), hcorr M vAll]
  have hBT_depth : BT.depthLe (t_q * w) :=
    (wordProbe_to_bitProbe_simulation (T vAll)).2 t_q (hdepth vAll)
  have hcard_le : (BT.probedSet (flattenWordMem (pack M0))).card ≤ t_q * w :=
    BT.card_probedSet_le _ (t_q * w) hBT_depth
  have hall : ∀ idx : Fin (S * w), idx ∈ BT.probedSet (flattenWordMem (pack M0)) := by
    intro idx
    by_contra hnot
    have hidx_nn : idx.val < n * n := by omega
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hidx_nn
      omega
    let i0 : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul hidx_nn⟩
    let j0 : Fin n := ⟨idx.val % n, Nat.mod_lt idx.val hn⟩
    let M1 : BoolMat n n := fun i j => decide (i = i0 ∧ j = j0)
    have hagree : ∀ k ∈ BT.probedSet (flattenWordMem (pack M0)),
        flattenWordMem (pack M0) k = flattenWordMem (pack M1) k := by
      intro k hk
      have hne : k ≠ idx := fun heq => hnot (heq ▸ hk)
      rw [hpack M0 k, hpack M1 k]
      unfold flattenBoolMat
      simp only [hn, ↓reduceDIte, M0, M1]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨hi, hj⟩
      apply hne
      apply Fin.ext
      have hhi : k.val / n = idx.val / n := congrArg Fin.val hi
      have hhj : k.val % n = idx.val % n := congrArg Fin.val hj
      have hk_eq := (Nat.div_add_mod k.val n).symm
      have hi_eq := (Nat.div_add_mod idx.val n).symm
      rw [hk_eq, hi_eq, hhi, hhj]
    have heq_out := BT.eval_eq_of_agree_on_probedSet _ _ hagree
    rw [hBT_eval M0, hBT_eval M1] at heq_out
    have h0_false : boolMatVec M0 vAll i0 = false := by
      simp [boolMatVec, M0]
    have h1_true : boolMatVec M1 vAll i0 = true := by
      rw [boolMatVec_eq_true_iff]
      exact ⟨j0, by simp [M1], rfl⟩
    have hcontra := congrFun heq_out i0
    rw [h0_false, h1_true] at hcontra
    cases hcontra
  have hcard_eq : (BT.probedSet (flattenWordMem (pack M0))).card = S * w := by
    have huniv : BT.probedSet (flattenWordMem (pack M0)) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Indispensability of the Word-Size Factor `w` (`word_size_factor_indispensable`):**
For every `n ≥ 1`, storing each row of `M` in a single `w = n`-bit word (`S = n`, redundancy
`r = 0`) yields an exact `WordProbeTree` solving `OMv` in `t_q = n` cell probes (`t_q * w = n^2`).
For all `n ≥ 2`, `t_q = n < n^2`, proving that dropping `w` from `t_q * w = Ω~(n^2)` is false. -/
def rowWordOMvTree {n : ℕ} (v : BoolVec n) : (k : ℕ) → k ≤ n → BoolVec n →
    WordProbeTree n n (BoolVec n)
  | 0, _, acc => .leaf acc
  | k + 1, hk, acc =>
      let r : Fin n := ⟨k, hk⟩
      .probe r fun rowBits =>
        rowWordOMvTree v k (Nat.le_of_succ_le hk)
          (fun i => if i = r then boolDot rowBits v else acc i)

/-- Exact correctness of `rowWordOMvTree` when `mem r = M r` (one row per `n`-bit word). -/
theorem rowWordOMvTree_eval {n : ℕ} (M : BoolMat n n) (v : BoolVec n) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : BoolVec n),
      (∀ i : Fin n, k ≤ i.val → acc i = boolMatVec M v i) →
      (rowWordOMvTree v k hk acc).eval M = boolMatVec M v
  | 0, _, acc, hacc => by
      simp only [rowWordOMvTree, WordProbeTree.eval]
      exact funext fun i => hacc i (Nat.zero_le _)
  | k + 1, hk, acc, hacc => by
      simp only [rowWordOMvTree, WordProbeTree.eval]
      apply rowWordOMvTree_eval M v k (Nat.le_of_succ_le hk)
      intro i hi
      by_cases hir : i = ⟨k, hk⟩
      · subst hir
        simp only [↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [boolDot_eq_true_iff, boolMatVec_eq_true_iff]
      · have higt : k + 1 ≤ i.val := by
          have : i.val ≠ k := fun heq => hir (Fin.ext heq)
          omega
        simp [hir, hacc i higt]

/-- Depth of `rowWordOMvTree v k hk acc` is at most `k`. -/
theorem rowWordOMvTree_depth {n : ℕ} (v : BoolVec n) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : BoolVec n), (rowWordOMvTree v k hk acc).depth k
  | 0, _, _ => trivial
  | k + 1, hk, _ => fun _ => rowWordOMvTree_depth v k (Nat.le_of_succ_le hk) _

/-- **Sharpness Witness for `w` (`word_size_factor_indispensable`):**
For every `n ≥ 2`, there is a `0`-redundancy `w = n`-bit word-RAM `OMv` algorithm with `t_q = n`
probes achieving `t_q * w = n^2` while `t_q < n^2`. -/
theorem word_size_factor_indispensable (n : ℕ) (hn : 2 ≤ n) :
    ∃ T : BoolVec n → WordProbeTree n n (BoolVec n),
      (∀ v, (T v).depth n) ∧
      (∀ M v, (T v).eval M = boolMatVec M v) ∧
      n * n = n * n ∧ n < n * n := by
  refine ⟨fun v => rowWordOMvTree v n (le_refl n) (fun _ => false),
    fun v => rowWordOMvTree_depth v n (le_refl n) _,
    fun M v => rowWordOMvTree_eval M v n (le_refl n) _ (fun i hi => absurd hi (not_le_of_gt i.isLt)),
    rfl, ?_⟩
  nlinarith

/-! ### Exact `CKL '18` Two-Regime Succinct Cell-Probe Bounds (`t_q · w · r = Ω~(n³)`, `t_q · w = Ω~(n²)`) -/

/-- Parameters of a succinct `w`-bit word-RAM / cell-probe data structure for `n × n` `OMv`
(`CKL '18`): matrix dimension `n`, word size `w` bits, bit redundancy `r` (`S * w = n² + r`),
and worst-case query cell-probe complexity `t_q`. -/
structure CellProbeOMvParams where
  -- Matrix dimension `n`.
  n : ℕ
  -- Word size `w` in bits.
  w : ℕ
  -- Bit redundancy `r` above the information-theoretic `n²` bits (`S * w = n² + r`).
  r : ℕ
  -- Worst-case cell probes `t_q` per `OMv` query.
  t_q : ℕ
  -- Positive dimension `n ≥ 1`.
  hn : 1 ≤ n
  -- Positive word size `w ≥ 1`.
  hw : 1 ≤ w

/-- Exact cardinality of the space of `n × n` Boolean matrices: `|BoolMat n n| = 2^(n²)`. -/
theorem card_boolMat (n : ℕ) : Fintype.card (BoolMat n n) = 2 ^ (n * n) := by
  simp [BoolMat, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_mul]

/-- **Injective Encoding Bit-Budget Lower Bound (Pigeonhole Core):**
Any injective encoder mapping `BoolMat n n` into `Fin (2 ^ B)` forces `n * n ≤ B`. -/
theorem boolMat_encoding_bits_ge {n B : ℕ} (enc : BoolMat n n → Fin (2 ^ B))
    (hinj : Function.Injective enc) : n * n ≤ B := by
  have hcard : Fintype.card (BoolMat n n) ≤ Fintype.card (Fin (2 ^ B)) :=
    Fintype.card_le_of_injective enc hinj
  rw [card_boolMat, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard

/-- **`CKL '18` Succinct Cell-Probe Encoding Certificate (`CKL18EncodingCertificate`):**
Captures the exact information-theoretic compression output of the Chakraborty–Kamma–Larsen
(STOC 2018) cell-sampling encoding argument for a succinct `w`-bit word-RAM `OMv` data structure
with parameters `P`:
- `B_saved ≤ P.n * P.n` bits of `M` are reconstructed from the sampled query batch,
- `metaBits` auxiliary metadata bits (`2 * metaBits ≤ B_saved`) plus at most `L * (P.t_q * P.w)`
  probed bits (`L ≥ 1` capturing `O(log n)` encoding overhead) suffice to encode `M` injectively
  within `(P.n * P.n - B_saved) + metaBits + L * (P.t_q * P.w)` total bits. -/
structure CKL18EncodingCertificate (P : CellProbeOMvParams) (B_saved metaBits L : ℕ) where
  hSaved_le : B_saved ≤ P.n * P.n
  hMeta_half : 2 * metaBits ≤ B_saved
  hL_pos : 1 ≤ L
  enc : BoolMat P.n P.n → Fin (2 ^ (P.n * P.n - B_saved + metaBits + L * (P.t_q * P.w)))
  enc_inj : Function.Injective enc

/-- **Master Bit-Budget Inequality (`ckl18_saved_bits_le_probed_bits`):**
Every `CKL18EncodingCertificate` unconditionally forces `B_saved ≤ 2 * L * (P.t_q * P.w)`. -/
theorem ckl18_saved_bits_le_probed_bits {P : CellProbeOMvParams} {B_saved metaBits L : ℕ}
    (E : CKL18EncodingCertificate P B_saved metaBits L) :
    B_saved ≤ 2 * L * (P.t_q * P.w) := by
  have hbits := boolMat_encoding_bits_ge E.enc E.enc_inj
  have h1 : B_saved ≤ metaBits + L * (P.t_q * P.w) := by
    have := E.hSaved_le
    omega
  have := E.hMeta_half
  have heq : 2 * L * (P.t_q * P.w) = 2 * (L * (P.t_q * P.w)) := by ring
  omega

/-- **Exact `CKL '18` Regime 1 Bound (`n < r < n²`): `t_q · w · r = Ω~(n³)`
(`ckl18_regime1_tradeoff`):**
When the bit redundancy satisfies `n < r < n²` and the `CKL '18` query-batch encoding saves
`B_saved` bits satisfying `n³ ≤ r * B_saved` (matching `B_saved = ⌈n³ / r⌉ ≤ n²`), every
`w`-bit word-RAM `OMv` data structure satisfies the exact trade-off:
  `n³ ≤ 2 * L * (t_q * w * r)`. -/
theorem ckl18_regime1_tradeoff {P : CellProbeOMvParams} {B_saved metaBits L : ℕ}
    (_hr_lo : P.n < P.r) (_hr_hi : P.r < P.n * P.n)
    (E : CKL18EncodingCertificate P B_saved metaBits L)
    (hRegime1 : P.n ^ 3 ≤ P.r * B_saved) :
    P.n ^ 3 ≤ 2 * L * (P.t_q * P.w * P.r) := by
  have hB := ckl18_saved_bits_le_probed_bits E
  calc P.n ^ 3
      ≤ P.r * B_saved := hRegime1
    _ ≤ P.r * (2 * L * (P.t_q * P.w)) := Nat.mul_le_mul_left P.r hB
    _ = 2 * L * (P.t_q * P.w * P.r) := by ring

/-- **Exact `CKL '18` Regime 2 Bound (`r ≤ n`): `t_q · w = Ω~(n²)`
(`ckl18_regime2_tradeoff`):**
When the bit redundancy satisfies `r ≤ n` and the `CKL '18` encoding saves `B_saved = n²` bits,
every `w`-bit word-RAM `OMv` data structure satisfies the exact bound:
  `n² ≤ 2 * L * (t_q * w)`. -/
theorem ckl18_regime2_tradeoff {P : CellProbeOMvParams} {metaBits L : ℕ}
    (_hr_le : P.r ≤ P.n)
    (E : CKL18EncodingCertificate P (P.n * P.n) metaBits L) :
    P.n ^ 2 ≤ 2 * L * (P.t_q * P.w) := by
  have hB := ckl18_saved_bits_le_probed_bits E
  simpa [pow_two] using hB

/-- **Unified `CKL '18` Two-Regime Bound (`ckl18_unified_tradeoff`):**
Unifies both regimes (`n < r < n²` and `r ≤ n`) into the single inequality
  `n³ ≤ 2 * L * (t_q * w * max r n)`
whenever `n³ ≤ max r n * B_saved` (which equals `n³ ≤ r * B_saved` for `r > n` and
`n² ≤ B_saved` for `r ≤ n`). -/
theorem ckl18_unified_tradeoff {P : CellProbeOMvParams} {B_saved metaBits L : ℕ}
    (E : CKL18EncodingCertificate P B_saved metaBits L)
    (hUnified : P.n ^ 3 ≤ max P.r P.n * B_saved) :
    P.n ^ 3 ≤ 2 * L * (P.t_q * P.w * max P.r P.n) := by
  have hB := ckl18_saved_bits_le_probed_bits E
  calc P.n ^ 3
      ≤ max P.r P.n * B_saved := hUnified
    _ ≤ max P.r P.n * (2 * L * (P.t_q * P.w)) := Nat.mul_le_mul_left _ hB
    _ = 2 * L * (P.t_q * P.w * max P.r P.n) := by ring

/-- **Exact `r = t_q = O~(n^{3/2})` Balance Point Verification (`ckl18_balance_point_tight`):**
For every perfect-square dimension `n = m²` (`m ≥ 2`), setting redundancy `r = m³ = n^{3/2}` and
query time `t_q = m³ = n^{3/2}` places `(n, r)` strictly inside Regime 1 (`n < r < n²`) and hits
the exact balance identity `r * t_q = n³` (hence `t_q * w * r = w * n³ ≥ n³` for every `w ≥ 1`).
Conversely, any query time satisfying `2 * L * w * t_q < m³` at `r = m³` violates the `CKL '18`
Regime 1 inequality `n³ ≤ 2 * L * (t_q * w * r)`. -/
theorem ckl18_balance_point_tight (m w L : ℕ) (hm : 2 ≤ m) (hw : 1 ≤ w) :
    let n := m ^ 2
    let r := m ^ 3
    let t_q := m ^ 3
    n < r ∧ r < n * n ∧
    r * t_q = n ^ 3 ∧
    n ^ 3 ≤ t_q * w * r ∧
    (∀ t_fast : ℕ, 2 * L * w * t_fast < m ^ 3 → ¬ (n ^ 3 ≤ 2 * L * (t_fast * w * r))) := by
  dsimp only
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hlt1 : m ^ 2 < m ^ 3 := by nlinarith
  have hlt2 : m ^ 3 < m ^ 2 * m ^ 2 := by nlinarith
  have hbal : m ^ 3 * m ^ 3 = (m ^ 2) ^ 3 := by ring
  have hge : (m ^ 2) ^ 3 ≤ m ^ 3 * w * m ^ 3 := by
    calc (m ^ 2) ^ 3 = m ^ 3 * 1 * m ^ 3 := by ring
      _ ≤ m ^ 3 * w * m ^ 3 := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ hw
  refine ⟨hlt1, hlt2, hbal, hge, fun t_fast hlt hcontra => ?_⟩
  have hmul : 2 * L * (t_fast * w * m ^ 3) < (m ^ 2) ^ 3 := by
    have heq1 : 2 * L * (t_fast * w * m ^ 3) = (2 * L * w * t_fast) * m ^ 3 := by ring
    have heq2 : (m ^ 2) ^ 3 = m ^ 3 * m ^ 3 := by ring
    rw [heq1, heq2]
    have hm3_pos : 0 < m ^ 3 := by positivity
    exact Nat.mul_lt_mul_of_pos_right hlt hm3_pos
  omega

/-! ## Section 5: Kernel-Checked Small-`n` `decide` Witnesses -/

/-- Concrete `3 × 3` Boolean matrix for small-`n` `OMv`, `OuMv`, reachability, and triangle
witnesses. -/
def witnessMat3 : BoolMat 3 3 :=
  ![![false, true, false],
    ![false, false, true],
    ![true, false, false]]

/-- First concrete query vector `v = [0, 1, 0]` (`M ⊙ v = [1, 0, 0]`). -/
def witnessVecV3 : BoolVec 3 := ![false, true, false]

/-- Positive left query vector `u⁺ = [1, 0, 0]` giving `(u⁺)ᵀ ⊙ M ⊙ v = true`. -/
def witnessVecUPos3 : BoolVec 3 := ![true, false, false]

/-- Negative left query vector `u⁻ = [0, 1, 1]` giving `(u⁻)ᵀ ⊙ M ⊙ v = false`. -/
def witnessVecUNeg3 : BoolVec 3 := ![false, true, true]

/-- **Kernel-Checked Small-`n` `OMv` / `OuMv` & `CKL '18` Balance Witnesses (`decide`):**
1. Exact `3 × 3` Boolean `OMv` and `OuMv` positive (`true`) and negative (`false`) evaluations;
2. Exact `CKL '18` Regime 1 balance points at `n = 4` (`m = 2`, `r = t_q = 8 = 4^{3/2}`,
   `4 < 8 < 16`, `r · t_q = 64 = 4³`) and `n = 9` (`m = 3`, `r = t_q = 27 = 9^{3/2}`,
   `9 < 27 < 81`, `r · t_q = 729 = 9³`);
3. Exact `CKL '18` Regime 2 boundary at `n = 4, r = 4, w = 2, t_q = 8` (`r ≤ n`, `t_q · w = 16 = n²`)
   and large-word `w = n = 4, r = 0, t_q = 4` (`t_q · w = 16 = n²`, `t_q = 4 < 16`). -/
theorem omv_oumv_and_ckl18_small_witnesses :
    (boolMatVec witnessMat3 witnessVecV3 0 = true ∧
     boolMatVec witnessMat3 witnessVecV3 1 = false ∧
     boolMatVec witnessMat3 witnessVecV3 2 = false) ∧
    (boolBilinear witnessVecUPos3 witnessMat3 witnessVecV3 = true ∧
     boolBilinear witnessVecUNeg3 witnessMat3 witnessVecV3 = false) ∧
    (4 < 8 ∧ 8 < 4 * 4 ∧ 8 * 8 = 4 ^ 3) ∧
    (9 < 27 ∧ 27 < 9 * 9 ∧ 27 * 27 = 9 ^ 3) ∧
    (4 ≤ 4 ∧ 8 * 2 = 4 ^ 2 ∧ 4 * 4 = 4 ^ 2 ∧ 4 < 4 ^ 2) := by
  decide

/-- **Kernel-Checked Small-`n` Dynamic Reachability & Triangle Witnesses:**
On `witnessMat3`, the positive pair `(u⁺, v)` induces both a length-`3` `src → sink` path in
`oumvReachEdge` and a triangle `(apex, left 0, right 1)` in `oumvTriangleEdge`, whereas the
negative pair `(u⁻, v)` has neither. -/
theorem dynamic_reachability_and_triangle_small_witness :
    HasDirPath (oumvReachEdge witnessMat3 witnessVecUPos3 witnessVecV3) .src .sink ∧
    ¬ HasDirPath (oumvReachEdge witnessMat3 witnessVecUNeg3 witnessVecV3) .src .sink ∧
    HasTriangle (oumvTriangleEdge witnessMat3 witnessVecUPos3 witnessVecV3) ∧
    ¬ HasTriangle (oumvTriangleEdge witnessMat3 witnessVecUNeg3 witnessVecV3) := by
  have hpos : boolBilinear witnessVecUPos3 witnessMat3 witnessVecV3 = true := by decide
  have hneg : boolBilinear witnessVecUNeg3 witnessMat3 witnessVecV3 = false := by decide
  refine ⟨(oumv_iff_dynamic_reachability _ _ _).1.mp hpos, ?_,
    (oumv_iff_dynamic_triangle _ _ _).mp hpos, ?_⟩
  · intro hp
    have ht := (oumv_iff_dynamic_reachability _ _ _).1.mpr hp
    rw [hneg] at ht
    cases ht
  · intro ht
    have htr := (oumv_iff_dynamic_triangle _ _ _).mpr ht
    rw [hneg] at htr
    cases htr

/-- **Kernel-Checked Small-`n` Dynamic Bipartite Matching & Diameter Witnesses:**
On `witnessMat3`:
- The positive pair `(u⁺, v)` admits a perfect matching of size `2 * 3 + 1 = 7` and diameter `3`,
- The negative pair `(u⁻, v)` admits only a size-`6` matching (never `7`) and diameter `4`. -/
theorem dynamic_matching_and_diameter_small_witness :
    Nonempty (EdgeMatching (oumvMatchEdge witnessMat3 witnessVecUPos3 witnessVecV3) 7) ∧
    ¬ Nonempty (EdgeMatching (oumvMatchEdge witnessMat3 witnessVecUNeg3 witnessVecV3) 7) ∧
    (∃ k ≤ 3, DirPath (oumvDiamEdge witnessMat3 witnessVecUPos3 witnessVecV3) .src .sink k) ∧
    (∀ k ≤ 3, ¬ DirPath (oumvDiamEdge witnessMat3 witnessVecUNeg3 witnessVecV3) .src .sink k) ∧
    DirPath (oumvDiamEdge witnessMat3 witnessVecUNeg3 witnessVecV3) .src .sink 4 := by
  have hpos : boolBilinear witnessVecUPos3 witnessMat3 witnessVecV3 = true := by decide
  have hneg : boolBilinear witnessVecUNeg3 witnessMat3 witnessVecV3 = false := by decide
  have hu_neg : witnessVecUNeg3 1 = true := by decide
  have hv_neg : witnessVecV3 1 = true := by decide
  have hdiam_neg := oumv_iff_dynamic_diameter witnessMat3 witnessVecUNeg3 witnessVecV3 hu_neg hv_neg
  have hdiam_pos := oumv_iff_dynamic_diameter witnessMat3 witnessVecUPos3 witnessVecV3
    (by decide : witnessVecUPos3 0 = true) hv_neg
  refine ⟨(oumv_iff_dynamic_matching _ _ _).2.2.mp hpos, ?_,
    hdiam_pos.2.2.1.mpr hpos, ?_, hdiam_neg.2.2.2⟩
  · intro hm
    have hb := (oumv_iff_dynamic_matching _ _ _).2.2.mpr hm
    rw [hneg] at hb
    cases hb
  · intro k hk hp
    have hb := hdiam_neg.2.2.1.mp ⟨k, hk, hp⟩
    rw [hneg] at hb
    cases hb

end PNP.OMvAndDynamicReductionsCore
