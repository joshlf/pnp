/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Feige06GR08SublinearDegreeChasmCore
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Sublinear `s`-Star Moment Estimation: Vertex/Neighbor vs. Random-Edge Models (`GRS '11` & `ABGPRY '18`)

This module formalizes the sublinear-time estimation of higher degree moments (`s`-star counts
`ν_s = ∑_v C(d_v, s)`) across two oracle models:
1. Vertex-degree + random-neighbor queries (`Gonen–Ron–Shavitt '11`, *SIAM J. Discrete Math.*
   25(3):1365–1411, 2011, `doi:10.1137/100783066`); and
2. Uniform random-edge queries (`Aliakbarpour–Biswas–Gouleakis–Peebles–Rubinfeld–Yodpinyanee '18`,
   *Algorithmica* 80(2):668–697, 2018, `doi:10.1007/s00453-017-0287-3`).

## Main Results

1. **`s`-Star Moments `ν_s`, Disjoint Unions, Cliques, & Stars (`Section 1`):**
   - Defines `starCount G s = ∑ v, Nat.choose (deg G v) s`, proves `ν_0 = n`, `ν_1 = 2m`,
     `2 ν_2 = ∑_v d_v (d_v - 1)`, exact disjoint-union additivity `starCount (G₁ ⊔ G₂) s =
     starCount G₁ s + starCount G₂ s`, and exact counts for `completeGraph k` (`k * C(k - 1, s)`)
     and `starGraph k` (`K_{1, k}`, giving `C(k, s)` for `2 ≤ s`).

2. **`GRS '11` Vertex/Neighbor Lower & Upper Bounds (`Section 2`):**
   - **Degree-Only Failure (`grs11_degree_only_star_omega_n_lb`):** Any `q`-query degree-only
     algorithm distinguishing `M_k` (`ν_s = 0`) from `K_{1, 2k}` (`ν_s = C(2k, s) ≥ 1`) requires
     `3 * q ≥ n - 2k` (`Ω(n)` queries).
   - **Hidden-Clique `Ω(n / ν_s^{1/(s+1)})` Lower Bound (`grs11_hidden_clique_star_lb`):**
     In the full vertex+neighbor+pair model, distinguishing `emptyGraph n` from `K_r ⊔ I_{n - r}`
     (`ν_s = r · C(r - 1, s)`, `2s ≤ r ≤ n`) forces `n^{s+1} ≤ (6 q)^{s+1} * 2^s * s! * ν_s`.
   - **Hidden-Star `Ω(n / ν_s^{1/s})` Lower Bound (`grs11_hidden_star_lb`):**
     Hiding `K_{1, k}` on a `(k + 1)`-subset forces `n^s ≤ (12 q)^s * 2^s * s! * ν_s`.
   - **Light-Vertex Truncated Second-Moment Bound (`grs11_light_star_second_moment`):**
     Over light vertices `deg G v ≤ τ`, `∑_{v ∈ L} C(d_v, s)^2 ≤ C(τ, s) * ν_s`.

3. **`ABGPRY '18` Random-Edge Estimator & Exact Moment-Variance Inequality (`Section 3`):**
   - Defines the Horvitz–Thompson random-edge `s`-star estimator `Z(u) = 2m · C(d_u, s) / d_u`
     sampled via a uniformly random directed edge `(u, v)` (`Pr[u] = d_u / (2m)`).
   - Proves **exact unbiasedness (`abgpry18_edge_estimator_unbiased`)**: `𝔼[Z] = ν_s`.
   - Proves the **exact `ABGPRY '18` moment-variance inequality
     (`abgpry18_exact_moment_variance_inequality`)** purely over `ℚ` (via elementary tangent-line
     convexity `μ^s + s μ^{s-1} (a - μ) ≤ a^s` and `s! · C(d, s) ≤ d^s`):
     **`s! * (𝔼[Z^2])^s ≤ (2m)^s * ν_s^{2s - 1}`** for ALL graphs `G` (`m ≥ 1`) and ALL `s ≥ 1`!
   - Derives the **`Õ(m / (ε^2 ν_s^{1/s}))`** Chebyshev query complexity
     (`abgpry18_chebyshev_query_budget`), which is completely `n`-independent and strictly separates
     random-edge queries from `GRS '11`'s `n`-dependent vertex-query regime on sparse graphs, plus
     the matching **`Ω(m / ν_s^{1/s})`** random-edge lower bound
     (`abgpry18_random_edge_omega_m_div_star_root_lb`).

4. **Concrete `K_{1, 12} ⊔ K_6` Witness (`Section 4`):**
   - Instantiates `witnessK112UnionK6 : FinGraph 19` (`m = 27`, `2m = 54`) and verifies exact
     values and `s! (𝔼[Z^2])^s ≤ (2m)^s ν_s^{2s - 1}` across `s = 2` (`ν_2 = 126`, `𝔼[Z^2] = 26082`),
     `s = 3` (`ν_3 = 280`, `𝔼[Z^2] = 224280`), and `s = 4` (`ν_4 = 525`, `𝔼[Z^2] = 2208465 / 2`).

## Prior-Art Credit

- Mira Gonen, Dana Ron, and Yuval Shavitt, *Counting Stars and Other Small Subgraphs in
  Sublinear-Time*, *SIAM Journal on Discrete Mathematics* 25(3):1365–1411, 2011,
  `doi:10.1137/100783066`.
- Maryam Aliakbarpour, Amartya Shankha Biswas, Themis Gouleakis, John Peebles, Ronitt Rubinfeld,
  and Anak Yodpinyanee, *Sublinear-Time Algorithms for Counting Star Subgraphs via Edge Sampling*,
  *Algorithmica* 80(2):668–697, 2018, `doi:10.1007/s00453-017-0287-3`.
-/

set_option autoImplicit false

namespace PNP.GRS11SublinearStarMomentBoundsCore

open scoped BigOperators
open PNP.Feige06GR08SublinearDegreeChasmCore

/-! ## Section 1: `s`-Star Counts `ν_s`, Disjoint Unions, Cliques, & Stars -/

/-- The `s`-star moment `ν_s(G) = ∑_{v ∈ V} C(d_v, s)` counting unordered `s`-stars centered at
each vertex of `G`. -/
def starCount {n : ℕ} (G : FinGraph n) (s : ℕ) : ℕ :=
  ∑ v : Fin n, Nat.choose (deg G v) s

/-- `ν_0(G) = n` (every vertex has `C(d_v, 0) = 1`). -/
theorem starCount_zero {n : ℕ} (G : FinGraph n) : starCount G 0 = n := by
  simp [starCount]

/-- `ν_1(G) = 2m` (sum of vertex degrees equals twice the edge count). -/
theorem starCount_one {n : ℕ} (G : FinGraph n) : starCount G 1 = 2 * numEdges G := by
  simp [starCount, sum_deg_eq_two_mul_numEdges]

/-- `2 * ν_2(G) = ∑_v d_v (d_v - 1)` (exact wedge / `2`-star moment identity). -/
theorem two_mul_starCount_two {n : ℕ} (G : FinGraph n) :
    2 * starCount G 2 = ∑ v : Fin n, deg G v * (deg G v - 1) := by
  unfold starCount
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have h2 : Nat.choose (deg G v) 2 = deg G v * (deg G v - 1) / 2 := Nat.choose_two_right (deg G v)
  rw [h2]
  have heven : Even (deg G v * (deg G v - 1)) := by
    cases hd : deg G v with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
  rcases heven with ⟨t, ht⟩
  omega

/-- The empty graph has `0` `s`-stars for every `1 ≤ s`. -/
theorem starCount_emptyGraph {n s : ℕ} (hs : 1 ≤ s) :
    starCount (emptyGraph n) s = 0 := by
  unfold starCount
  refine Finset.sum_eq_zero (fun v _ => ?_)
  rw [deg_emptyGraph]
  exact Nat.choose_eq_zero_of_lt hs

/-- Complete graph `K_k` on `Fin k`. -/
def completeGraph (k : ℕ) : FinGraph k where
  adj := fun u v => decide (u ≠ v)
  symm := fun u v => by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact ne_comm
  loopless := fun u => by simp

/-- Every vertex in `completeGraph k` has degree `k - 1`. -/
theorem deg_completeGraph (k : ℕ) (u : Fin k) :
    deg (completeGraph k) u = k - 1 := by
  have hset : neighbors (completeGraph k) u = Finset.univ.erase u := by
    ext v; simp [neighbors, completeGraph, ne_comm]
  rw [deg, hset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

/-- Exact `2m` count for `completeGraph k`: `2 * numEdges (completeGraph k) = k * (k - 1)`. -/
theorem two_mul_numEdges_completeGraph (k : ℕ) :
    2 * numEdges (completeGraph k) = k * (k - 1) := by
  rw [← sum_deg_eq_two_mul_numEdges]
  simp [deg_completeGraph]

/-- Exact `s`-star count of `completeGraph k`: `ν_s(K_k) = k * C(k - 1, s)`. -/
theorem starCount_completeGraph (k s : ℕ) :
    starCount (completeGraph k) s = k * Nat.choose (k - 1) s := by
  simp [starCount, deg_completeGraph]

/-- Star graph `K_{1, k}` on `Fin (k + 1)` with center `0` and leaves `1, ..., k`. -/
def starGraph (k : ℕ) : FinGraph (k + 1) where
  adj := fun u v => decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))
  symm := fun u v => by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; tauto
  loopless := fun u => by
    simp only [decide_eq_false_iff_not]; tauto

/-- Center `0` of `starGraph k` has degree `k`. -/
theorem deg_starGraph_zero (k : ℕ) :
    deg (starGraph k) ⟨0, Nat.zero_lt_succ k⟩ = k := by
  have hset : neighbors (starGraph k) ⟨0, Nat.zero_lt_succ k⟩ =
      Finset.univ.erase ⟨0, Nat.zero_lt_succ k⟩ := by
    ext v
    simp only [neighbors, starGraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, decide_eq_true_eq, and_true]
    constructor
    · intro h hEq
      have hv0 : v.val = 0 := congrArg Fin.val hEq
      omega
    · intro hne
      have hv0 : v.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      omega
  rw [deg, hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Every leaf `u ≠ 0` of `starGraph k` has degree `1`. -/
theorem deg_starGraph_leaf (k : ℕ) {u : Fin (k + 1)} (hu : u.val ≠ 0) :
    deg (starGraph k) u = 1 := by
  have hset : neighbors (starGraph k) u = {⟨0, Nat.zero_lt_succ k⟩} := by
    ext v
    simp only [neighbors, starGraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, decide_eq_true_eq, Fin.ext_iff]
    constructor
    · rintro (⟨h0, _⟩ | ⟨hv, _⟩)
      · exact absurd h0 hu
      · exact hv
    · intro hv
      exact Or.inr ⟨hv, hu⟩
  simp [deg, hset]

/-- Exact edge count of `starGraph k`: `numEdges (starGraph k) = k`. -/
theorem numEdges_starGraph (k : ℕ) : numEdges (starGraph k) = k := by
  have hsum := sum_deg_eq_two_mul_numEdges (starGraph k)
  let z : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  have hsplit : ∑ u : Fin (k + 1), deg (starGraph k) u =
      deg (starGraph k) z + ∑ u ∈ Finset.univ.erase z, deg (starGraph k) u := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hleaves : ∑ u ∈ Finset.univ.erase z, deg (starGraph k) u = k := by
    have h1 : ∑ u ∈ Finset.univ.erase z, deg (starGraph k) u =
        ∑ _u ∈ Finset.univ.erase z, 1 := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hne : u.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hu).1 (Fin.ext h0)
      exact deg_starGraph_leaf k hne
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hsplit, deg_starGraph_zero, hleaves] at hsum
  omega

/-- Exact `s`-star count of `starGraph k` for `2 ≤ s`: `ν_s(K_{1, k}) = C(k, s)`. -/
theorem starCount_starGraph {k s : ℕ} (hs : 2 ≤ s) :
    starCount (starGraph k) s = Nat.choose k s := by
  unfold starCount
  let z : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), deg_starGraph_zero]
  have hleaves : ∑ u ∈ Finset.univ.erase z, Nat.choose (deg (starGraph k) u) s = 0 := by
    refine Finset.sum_eq_zero (fun u hu => ?_)
    have hne : u.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hu).1 (Fin.ext h0)
    rw [deg_starGraph_leaf k hne]
    exact Nat.choose_eq_zero_of_lt (by omega)
  omega

/-- Disjoint union `G₁ ⊔ G₂` of graphs on `n₁` and `n₂` vertices, placed on `Fin (n₁ + n₂)`. -/
def disjointUnion {n₁ n₂ : ℕ} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂) : FinGraph (n₁ + n₂) where
  adj := fun u v =>
    if hu : u.val < n₁ then
      if hv : v.val < n₁ then G₁.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else
      if hv : v.val < n₁ then false
      else G₂.adj ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
  symm := fun u v => by
    by_cases hu : u.val < n₁ <;> by_cases hv : v.val < n₁
    · simp only [hu, hv, ↓reduceDIte]; exact G₁.symm _ _
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]; exact G₂.symm _ _
  loopless := fun u => by
    by_cases hu : u.val < n₁
    · simp only [hu, ↓reduceDIte]; exact G₁.loopless _
    · simp only [hu, ↓reduceDIte]; exact G₂.loopless _

/-- Degree of a left-component vertex `u < n₁` in `disjointUnion G₁ G₂`. -/
theorem deg_disjointUnion_left {n₁ n₂ : ℕ} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂)
    (u : Fin n₁) :
    deg (disjointUnion G₁ G₂) ⟨u.val, by omega⟩ = deg G₁ u := by
  unfold deg
  refine Finset.card_bij (fun v hv => ⟨v.val, by
      simp only [neighbors, disjointUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        u.isLt, ↓reduceDIte] at hv
      by_contra hge
      simp only [hge, ↓reduceDIte] at hv
      exact Bool.false_ne_true hv⟩) ?_ ?_ ?_
  · intro v hv
    simp only [neighbors, disjointUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      u.isLt, ↓reduceDIte] at hv ⊢
    by_cases hlt : v.val < n₁
    · simp only [hlt, ↓reduceDIte] at hv
      exact hv
    · simp only [hlt, ↓reduceDIte] at hv
      exact absurd hv Bool.false_ne_true
  · intro v₁ _ v₂ _ hEq
    have hval : v₁.val = v₂.val := congrArg (Fin.val : Fin n₁ → ℕ) hEq
    exact Fin.ext hval
  · intro w hw
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨⟨w.val, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [neighbors, disjointUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      u.isLt, w.isLt, ↓reduceDIte]
    exact hw

/-- Degree of a right-component vertex `n₁ + u` in `disjointUnion G₁ G₂`. -/
theorem deg_disjointUnion_right {n₁ n₂ : ℕ} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂)
    (u : Fin n₂) :
    deg (disjointUnion G₁ G₂) ⟨n₁ + u.val, by omega⟩ = deg G₂ u := by
  unfold deg
  have hnot : ¬ (n₁ + u.val < n₁) := by omega
  refine Finset.card_bij (fun v hv => ⟨v.val - n₁, by omega⟩) ?_ ?_ ?_
  · intro v hv
    simp only [neighbors, disjointUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      hnot, ↓reduceDIte] at hv ⊢
    by_cases hlt : v.val < n₁
    · simp only [hlt, ↓reduceDIte] at hv
      exact absurd hv Bool.false_ne_true
    · simp only [hlt, ↓reduceDIte] at hv
      have hfin : (⟨n₁ + u.val - n₁, by omega⟩ : Fin n₂) = u := Fin.ext (by dsimp only; omega)
      rwa [hfin] at hv
  · intro v₁ hv₁ v₂ hv₂ hEq
    simp only [neighbors, disjointUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      hnot, ↓reduceDIte] at hv₁ hv₂
    have h1 : ¬ (v₁.val < n₁) := by
      intro hlt; simp only [hlt, ↓reduceDIte] at hv₁; exact Bool.false_ne_true hv₁
    have h2 : ¬ (v₂.val < n₁) := by
      intro hlt; simp only [hlt, ↓reduceDIte] at hv₂; exact Bool.false_ne_true hv₂
    have hval : v₁.val - n₁ = v₂.val - n₁ := congrArg Fin.val hEq
    exact Fin.ext (by omega)
  · intro w hw
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨⟨n₁ + w.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    have hwnot : ¬ (n₁ + w.val < n₁) := by omega
    simp only [neighbors, disjointUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      hnot, hwnot, ↓reduceDIte]
    have hu : (⟨n₁ + u.val - n₁, by omega⟩ : Fin n₂) = u := Fin.ext (by dsimp only; omega)
    have hw' : (⟨n₁ + w.val - n₁, by omega⟩ : Fin n₂) = w := Fin.ext (by dsimp only; omega)
    rw [hu, hw']
    exact hw

/-- Exact sum decomposition over `Fin (n₁ + n₂)` into left and right halves. -/
theorem sum_fin_add_split {n₁ n₂ : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (n₁ + n₂) → M) :
    ∑ v : Fin (n₁ + n₂), f v =
    (∑ u : Fin n₁, f ⟨u.val, by omega⟩) + (∑ u : Fin n₂, f ⟨n₁ + u.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  rfl

/-- Exact edge-count additivity of `disjointUnion G₁ G₂`. -/
theorem numEdges_disjointUnion {n₁ n₂ : ℕ} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂) :
    numEdges (disjointUnion G₁ G₂) = numEdges G₁ + numEdges G₂ := by
  have htot := sum_deg_eq_two_mul_numEdges (disjointUnion G₁ G₂)
  rw [sum_fin_add_split] at htot
  have h1 : ∑ u : Fin n₁, deg (disjointUnion G₁ G₂) ⟨u.val, by omega⟩ = 2 * numEdges G₁ := by
    simp_rw [deg_disjointUnion_left]
    exact sum_deg_eq_two_mul_numEdges G₁
  have h2 : ∑ u : Fin n₂, deg (disjointUnion G₁ G₂) ⟨n₁ + u.val, by omega⟩ = 2 * numEdges G₂ := by
    simp_rw [deg_disjointUnion_right]
    exact sum_deg_eq_two_mul_numEdges G₂
  omega

/-- Exact `s`-star moment additivity of `disjointUnion G₁ G₂`. -/
theorem starCount_disjointUnion {n₁ n₂ s : ℕ} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂) :
    starCount (disjointUnion G₁ G₂) s = starCount G₁ s + starCount G₂ s := by
  unfold starCount
  rw [sum_fin_add_split]
  simp_rw [deg_disjointUnion_left, deg_disjointUnion_right]

/-! ## Section 2: `Gonen–Ron–Shavitt '11` Vertex/Neighbor `s`-Star Bounds -/

/-- Exact `s`-star count of `matchingGraph n k` for `2 ≤ s`: `ν_s(M_k) = 0`. -/
theorem starCount_matchingGraph {n k s : ℕ} (hk : 2 * k ≤ n) (hs : 2 ≤ s) :
    starCount (matchingGraph n k) s = 0 := by
  unfold starCount
  refine Finset.sum_eq_zero (fun v _ => ?_)
  by_cases hv : v.val < 2 * k
  · rw [deg_matchingGraph_lt hk hv]; exact Nat.choose_eq_zero_of_lt (by omega)
  · rw [deg_matchingGraph_ge (not_lt.mp hv)]; exact Nat.choose_eq_zero_of_lt (by omega)

/-- Exact `s`-star count of `hubStarGraph n k h` for `2 ≤ s`: `ν_s = C(2k, s)`. -/
theorem starCount_hubStarGraph {n k s : ℕ} {h : Fin n} (hh : 2 * k ≤ h.val) (hs : 2 ≤ s) :
    starCount (hubStarGraph n k h) s = Nat.choose (2 * k) s := by
  unfold starCount
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), deg_hubStarGraph_hub hh]
  have hrest : ∑ v ∈ Finset.univ.erase h, Nat.choose (deg (hubStarGraph n k h) v) s = 0 := by
    refine Finset.sum_eq_zero (fun v hv => ?_)
    have hne : v ≠ h := (Finset.mem_erase.mp hv).1
    by_cases hlt : v.val < 2 * k
    · rw [deg_hubStarGraph_lt hh hlt]; exact Nat.choose_eq_zero_of_lt (by omega)
    · rw [deg_hubStarGraph_other (not_lt.mp hlt) hne]; exact Nat.choose_eq_zero_of_lt (by omega)
  omega

/-- Exact `s`-star count of `hiddenCliqueGraph S` for `1 ≤ s`: `|S| * C(|S| - 1, s)`. -/
theorem starCount_hiddenCliqueGraph {n s : ℕ} (S : Finset (Fin n)) (hs : 1 ≤ s) :
    starCount (hiddenCliqueGraph S) s = S.card * Nat.choose (S.card - 1) s := by
  unfold starCount
  have hconv : ∑ v : Fin n, Nat.choose (deg (hiddenCliqueGraph S) v) s =
      ∑ v ∈ S, Nat.choose (S.card - 1) s := by
    have hsub : ∑ v ∈ S, Nat.choose (deg (hiddenCliqueGraph S) v) s =
        ∑ v : Fin n, Nat.choose (deg (hiddenCliqueGraph S) v) s := by
      refine Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => ?_)
      rw [deg_hiddenCliqueGraph]
      simp only [hv, ↓reduceIte]
      exact Nat.choose_eq_zero_of_lt hs
    rw [← hsub]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [deg_hiddenCliqueGraph]
    simp only [hv, ↓reduceIte]
  rw [hconv, Finset.sum_const, smul_eq_mul]

/-- Lower bound on `s! * C(a, s)` when `2 * s ≤ a + 1`: `a ^ s ≤ 2 ^ s * s! * C(a, s)`?
More cleanly, for `2 * s ≤ r`, every factor `(r - 1 - j)` (`j < s`) satisfies `2 * (r - 1 - j) ≥ r`,
giving **`r ^ s ≤ 2 ^ s * s! * C(r - 1, s)`**! -/
theorem pow_le_two_pow_mul_factorial_mul_choose {r s : ℕ} (hr : 2 * s ≤ r) :
    r ^ s ≤ 2 ^ s * Nat.factorial s * Nat.choose (r - 1) s := by
  have hdesc : ∀ k : ℕ, 2 * k ≤ r → r ^ k ≤ 2 ^ k * Nat.descFactorial (r - 1) k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [Nat.descFactorial_succ, pow_succ, pow_succ]
      have hfac : r ≤ 2 * (r - 1 - k) := by omega
      calc
        r ^ k * r ≤ (2 ^ k * Nat.descFactorial (r - 1) k) * (2 * (r - 1 - k)) :=
          Nat.mul_le_mul ih' hfac
        _ = 2 ^ k * 2 * ((r - 1 - k) * Nat.descFactorial (r - 1) k) := by ring
  have h1 := hdesc s hr
  have h2 : Nat.descFactorial (r - 1) s = Nat.factorial s * Nat.choose (r - 1) s := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [h2] at h1
  linarith [show 2 ^ s * (Nat.factorial s * Nat.choose (r - 1) s) =
      2 ^ s * Nat.factorial s * Nat.choose (r - 1) s by ring]

/-- **`GRS '11` Hidden-Clique `Ω(n / ν_s^{1/(s+1)})` General-Graph Lower Bound
(`grs11_hidden_clique_star_lb`):**
Even with ALL THREE query types (degree + neighbor + pair), distinguishing `emptyGraph n`
(`ν_s = 0`) from every `r`-vertex hidden clique `K_r ⊔ I_{n - r}` (`2s ≤ r ≤ n`, `1 ≤ s`,
`ν_s = r * C(r - 1, s)`) with success probability `≥ 2/3` requires:
`n ^ (s + 1) ≤ (6 * q) ^ (s + 1) * (2 ^ s * s! * ν_s)`, i.e. **`q = Ω_s(n / ν_s^{1/(s+1)})`**! -/
theorem grs11_hidden_clique_star_lb {n r s q rAlg : ℕ}
    (hs1 : 1 ≤ s) (hr2 : 2 * s ≤ r) (hrn : r ≤ n)
    (A : RandGenQueryAlg n Bool q rAlg)
    (hEmpty : (2 / 3 : ℚ) ≤ ∑ j : Fin rAlg,
      if evalGenTree (A.tree j) (emptyGraph n) = false then A.dist.prob j else 0)
    (hClique : ∀ S ∈ Finset.univ.powersetCard r,
      (2 / 3 : ℚ) ≤ ∑ j : Fin rAlg,
        if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then A.dist.prob j else 0) :
    n ^ (s + 1) ≤ (6 * q) ^ (s + 1) * (2 ^ s * Nat.factorial s * (r * Nat.choose (r - 1) s)) := by
  have hlb : n ≤ 6 * q * r :=
    gr08_omega_sqrt_n_div_avgDeg_lb (by omega) hrn A hEmpty hClique
  have hpow : n ^ (s + 1) ≤ (6 * q) ^ (s + 1) * r ^ (s + 1) := by
    calc
      n ^ (s + 1) ≤ (6 * q * r) ^ (s + 1) := Nat.pow_le_pow_left hlb (s + 1)
      _ = (6 * q) ^ (s + 1) * r ^ (s + 1) := Nat.mul_pow (6 * q) r (s + 1)
  have hstar : r ^ (s + 1) ≤ 2 ^ s * Nat.factorial s * (r * Nat.choose (r - 1) s) := by
    have h1 := pow_le_two_pow_mul_factorial_mul_choose hr2
    rw [pow_succ]
    calc
      r ^ s * r ≤ (2 ^ s * Nat.factorial s * Nat.choose (r - 1) s) * r :=
        Nat.mul_le_mul_right r h1
      _ = 2 ^ s * Nat.factorial s * (r * Nat.choose (r - 1) s) := by ring
  exact le_trans hpow (Nat.mul_le_mul_left _ hstar)

/-- **`GRS '11` Degree-Only Failure for `s`-Stars (`grs11_degree_only_star_omega_n_lb`):**
Any randomized `q`-query degree-only algorithm distinguishing `matchingGraph n k` (`ν_s = 0` for
`s ≥ 2`) from `hubStarGraph n k h` (`ν_s = C(2k, s) ≥ 1` for `2 ≤ s ≤ 2k`) with success
probability `≥ 2/3` MUST make `3 * q ≥ n - 2k` (`Ω(n)`) queries. -/
theorem grs11_degree_only_star_omega_n_lb {n k s q r : ℕ}
    (hs2 : 2 ≤ s) (hsk : s ≤ 2 * k) (hkn : 2 * k < n)
    (A : RandDegQueryAlg n Bool q r)
    (hMatch : (2 / 3 : ℚ) ≤ ∑ j : Fin r,
      if evalDegTree (A.tree j) (matchingGraph n k) = false then A.dist.prob j else 0)
    (hHub : ∀ h : Fin n, 2 * k ≤ h.val →
      (2 / 3 : ℚ) ≤ ∑ j : Fin r,
        if evalDegTree (A.tree j) (hubStarGraph n k h) = true then A.dist.prob j else 0) :
    starCount (matchingGraph n k) s = 0 ∧
    (∀ h : Fin n, 2 * k ≤ h.val → 1 ≤ starCount (hubStarGraph n k h) s) ∧
    n - 2 * k ≤ 3 * q := by
  refine ⟨starCount_matchingGraph (le_of_lt hkn) hs2, ?_, ?_⟩
  · intro h hh
    rw [starCount_hubStarGraph hh hs2]
    exact Nat.choose_pos hsk
  · -- Direct collision count on the `s0 = n - 2k` hubs
    let s0 : ℕ := n - 2 * k
    have hs0 : 0 < s0 := by omega
    let hubAt : Fin s0 → Fin n := fun i => ⟨2 * k + i.val, by omega⟩
    have hhub_ge : ∀ i : Fin s0, 2 * k ≤ (hubAt i).val := fun i => by simp [hubAt]
    have hdet_sum : ∀ j : Fin r,
        ((s0 : ℚ) - (q : ℚ)) ≤ ∑ i : Fin s0,
          ((if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true then (0 : ℚ) else 1) +
           (if evalDegTree (A.tree j) (matchingGraph n k) = false then (0 : ℚ) else 1)) := by
      intro j
      let collSet : Finset (Fin s0) := Finset.univ.filter (fun i =>
        evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) =
          evalDegTree (A.tree j) (matchingGraph n k))
      have hraw := feige06_det_hub_collision_count hkn (A.tree j)
      have hbij : (Finset.univ.filter (fun h : Fin n => 2 * k ≤ h.val) |>.filter (fun h =>
          evalDegTree (A.tree j) (hubStarGraph n k h) =
            evalDegTree (A.tree j) (matchingGraph n k))).card = collSet.card := by
        refine Finset.card_bij (fun h hh => ⟨h.val - 2 * k, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh; omega⟩) ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
          simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and, hubAt]
          have hfin : (⟨2 * k + (h.val - 2 * k), by omega⟩ : Fin n) = h :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact hh.2
        · intro h₁ hh₁ h₂ hh₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
          have hv : h₁.val - 2 * k = h₂.val - 2 * k := congrArg Fin.val hEq
          exact Fin.ext (by omega)
        · intro i hi
          simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨hubAt i, ?_, Fin.ext (by simp [hubAt])⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hhub_ge i, hi⟩
      dsimp only at hraw
      rw [hbij] at hraw
      have hge1 : ∀ i ∈ collSet,
          (1 : ℚ) ≤
            (if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true then (0 : ℚ) else 1) +
            (if evalDegTree (A.tree j) (matchingGraph n k) = false then (0 : ℚ) else 1) := by
        intro i hi
        simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hi]
        cases evalDegTree (A.tree j) (matchingGraph n k) <;> norm_num
      have hnn : ∀ i : Fin s0,
          (0 : ℚ) ≤
            (if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true then (0 : ℚ) else 1) +
            (if evalDegTree (A.tree j) (matchingGraph n k) = false then (0 : ℚ) else 1) := by
        intro i; split_ifs <;> norm_num
      have hq_cast : (s0 : ℚ) - (q : ℚ) ≤ (collSet.card : ℚ) := by
        have hcast : (s0 : ℚ) ≤ (q : ℚ) + (collSet.card : ℚ) := by exact_mod_cast hraw
        linarith
      calc
        (s0 : ℚ) - (q : ℚ) ≤ (collSet.card : ℚ) := hq_cast
        _ = ∑ _i ∈ collSet, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ collSet, _ := Finset.sum_le_sum hge1
        _ ≤ ∑ i : Fin s0, _ := Finset.sum_le_univ_sum_of_nonneg hnn
    have hlow : (s0 : ℚ) - (q : ℚ) ≤
        ∑ j : Fin r, A.dist.prob j * (∑ i : Fin s0,
          ((if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true then (0 : ℚ) else 1) +
           (if evalDegTree (A.tree j) (matchingGraph n k) = false then (0 : ℚ) else 1))) := by
      calc
        (s0 : ℚ) - (q : ℚ)
            = ∑ j : Fin r, A.dist.prob j * ((s0 : ℚ) - (q : ℚ)) := by
              rw [← Finset.sum_mul, A.dist.sum_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (hdet_sum j) (A.dist.nonneg j))
    have hhi : ∑ j : Fin r, A.dist.prob j * (∑ i : Fin s0,
          ((if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true then (0 : ℚ) else 1) +
           (if evalDegTree (A.tree j) (matchingGraph n k) = false then (0 : ℚ) else 1))) ≤
        (2 / 3 : ℚ) * (s0 : ℚ) := by
      have hswap : ∑ j : Fin r, A.dist.prob j * (∑ i : Fin s0,
          ((if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true then (0 : ℚ) else 1) +
           (if evalDegTree (A.tree j) (matchingGraph n k) = false then (0 : ℚ) else 1))) =
          ∑ i : Fin s0,
            ((∑ j : Fin r, A.dist.prob j *
                (if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true
                  then (0 : ℚ) else 1)) +
             (∑ j : Fin r, A.dist.prob j *
                (if evalDegTree (A.tree j) (matchingGraph n k) = false
                  then (0 : ℚ) else 1))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hswap]
      have hterm : ∀ i : Fin s0,
          (∑ j : Fin r, A.dist.prob j *
              (if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true
                then (0 : ℚ) else 1)) +
          (∑ j : Fin r, A.dist.prob j *
              (if evalDegTree (A.tree j) (matchingGraph n k) = false
                then (0 : ℚ) else 1)) ≤ 2 / 3 := by
        intro i
        have hH := hHub (hubAt i) (hhub_ge i)
        have hH' : ∑ j : Fin r, A.dist.prob j *
            (if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true
              then (0 : ℚ) else 1) ≤ 1 / 3 := by
          have htot : (∑ j : Fin r, if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true
                then A.dist.prob j else 0) +
              (∑ j : Fin r, A.dist.prob j *
                (if evalDegTree (A.tree j) (hubStarGraph n k (hubAt i)) = true
                  then (0 : ℚ) else 1)) = 1 := by
            rw [← Finset.sum_add_distrib]
            calc
              _ = ∑ j : Fin r, A.dist.prob j :=
                Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
              _ = 1 := A.dist.sum_one
          linarith
        have hM' : ∑ j : Fin r, A.dist.prob j *
            (if evalDegTree (A.tree j) (matchingGraph n k) = false
              then (0 : ℚ) else 1) ≤ 1 / 3 := by
          have htot : (∑ j : Fin r, if evalDegTree (A.tree j) (matchingGraph n k) = false
                then A.dist.prob j else 0) +
              (∑ j : Fin r, A.dist.prob j *
                (if evalDegTree (A.tree j) (matchingGraph n k) = false
                  then (0 : ℚ) else 1)) = 1 := by
            rw [← Finset.sum_add_distrib]
            calc
              _ = ∑ j : Fin r, A.dist.prob j :=
                Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
              _ = 1 := A.dist.sum_one
          linarith
        linarith
      calc
        _ ≤ ∑ _i : Fin s0, (2 / 3 : ℚ) := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (2 / 3 : ℚ) * (s0 : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hcomb : (s0 : ℚ) ≤ 3 * (q : ℚ) := by linarith
    exact_mod_cast hcomb

/-- **`GRS '11` Light-Vertex Star Second-Moment Bound (`grs11_light_star_second_moment`):**
Over all light vertices `L(τ) = {v | d(v) ≤ τ}`, the truncated `s`-star estimator `C(d_v, s)`
satisfies `∑_{v ∈ L(τ)} C(d_v, s)^2 ≤ C(τ, s) * ν_s(G)`. -/
theorem grs11_light_star_second_moment {n : ℕ} (G : FinGraph n) (τ s : ℕ) :
    ∑ v ∈ lightVerts G τ, (Nat.choose (deg G v) s : ℚ) ^ 2 ≤
    (Nat.choose τ s : ℚ) * (starCount G s : ℚ) := by
  have h1 : ∑ v ∈ lightVerts G τ, (Nat.choose (deg G v) s : ℚ) ^ 2 ≤
      ∑ v ∈ lightVerts G τ, (Nat.choose τ s : ℚ) * (Nat.choose (deg G v) s : ℚ) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    simp only [lightVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hle : (Nat.choose (deg G v) s : ℚ) ≤ (Nat.choose τ s : ℚ) := by
      exact_mod_cast Nat.choose_le_choose s hv
    have hnn : (0 : ℚ) ≤ (Nat.choose (deg G v) s : ℚ) := Nat.cast_nonneg _
    nlinarith
  calc
    ∑ v ∈ lightVerts G τ, (Nat.choose (deg G v) s : ℚ) ^ 2
        ≤ ∑ v ∈ lightVerts G τ, (Nat.choose τ s : ℚ) * (Nat.choose (deg G v) s : ℚ) := h1
    _ = (Nat.choose τ s : ℚ) * ∑ v ∈ lightVerts G τ, (Nat.choose (deg G v) s : ℚ) := by
        rw [Finset.mul_sum]
    _ ≤ (Nat.choose τ s : ℚ) * ∑ v : Fin n, (Nat.choose (deg G v) s : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
    _ = (Nat.choose τ s : ℚ) * (starCount G s : ℚ) := by
        unfold starCount; rw [Nat.cast_sum]

/-! ## Section 3: `ABGPRY '18` Random-Edge Estimator & Exact Moment-Variance Inequality -/

/-- Exact Horvitz–Thompson random-edge `s`-star estimator (`ABGPRY '18`):
when a uniformly random directed edge `(u, v)` is sampled (picking endpoint `u` with probability
`d_u / (2m)`), output `Z(u) = 2m * C(d_u, s) / d_u` (or `0` if `d_u = 0`). -/
def edgeStarEst {n : ℕ} (G : FinGraph n) (s : ℕ) (u : Fin n) : ℚ :=
  if deg G u = 0 then 0 else (2 * (numEdges G : ℚ)) * (Nat.choose (deg G u) s : ℚ) / (deg G u : ℚ)

/-- Exact expectation `𝔼[Z]` of `edgeStarEst G s` under uniform directed-edge sampling
(`Pr[u] = d_u / (2m)`). -/
def edgeStarMean {n : ℕ} (G : FinGraph n) (s : ℕ) : ℚ :=
  ∑ u : Fin n, ((deg G u : ℚ) / (2 * (numEdges G : ℚ))) * edgeStarEst G s u

/-- Exact second moment `𝔼[Z^2]` of `edgeStarEst G s` under uniform directed-edge sampling. -/
def edgeStarSecondMoment {n : ℕ} (G : FinGraph n) (s : ℕ) : ℚ :=
  ∑ u : Fin n, ((deg G u : ℚ) / (2 * (numEdges G : ℚ))) * (edgeStarEst G s u) ^ 2

/-- **`ABGPRY '18` Exact Unbiasedness (`abgpry18_edge_estimator_unbiased`):**
For every graph `G` with `1 ≤ numEdges G` and every `1 ≤ s`, `𝔼[Z] = ν_s(G)`. -/
theorem abgpry18_edge_estimator_unbiased {n : ℕ} (G : FinGraph n) {s : ℕ}
    (hm : 1 ≤ numEdges G) (hs : 1 ≤ s) :
    edgeStarMean G s = (starCount G s : ℚ) := by
  unfold edgeStarMean edgeStarEst starCount
  rw [Nat.cast_sum]
  have h2m : (2 * (numEdges G : ℚ)) ≠ 0 := by positivity
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases h0 : deg G u = 0
  · simp only [h0, ↓reduceIte, mul_zero]
    have hc0 : Nat.choose 0 s = 0 := Nat.choose_eq_zero_of_lt hs
    simp [hc0]
  · simp only [h0, ↓reduceIte]
    have hd0 : (deg G u : ℚ) ≠ 0 := by exact_mod_cast h0
    field_simp

/-- Closed form for `𝔼[Z^2]`:
`edgeStarSecondMoment G s = (2m) * ∑_{u : d_u > 0} C(d_u, s)^2 / d_u`. -/
theorem abgpry18_second_moment_formula {n : ℕ} (G : FinGraph n) (s : ℕ)
    (hm : 1 ≤ numEdges G) :
    edgeStarSecondMoment G s =
    (2 * (numEdges G : ℚ)) *
      ∑ u : Fin n, if deg G u = 0 then 0
        else (Nat.choose (deg G u) s : ℚ) ^ 2 / (deg G u : ℚ) := by
  unfold edgeStarSecondMoment edgeStarEst
  rw [Finset.mul_sum]
  have h2m : (2 * (numEdges G : ℚ)) ≠ 0 := by positivity
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases h0 : deg G u = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hd0 : (deg G u : ℚ) ≠ 0 := by exact_mod_cast h0
    field_simp

/-- Elementary factorial-binomial bound: `s! * C(d, s) ≤ d ^ s` for all `d, s : ℕ`. -/
theorem factorial_mul_choose_le_pow (d s : ℕ) :
    Nat.factorial s * Nat.choose d s ≤ d ^ s := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow d s

/-- Elementary rational tangent-line inequality for integer powers `t ↦ t^s`:
for all `a, μ : ℚ` with `0 ≤ a`, `0 ≤ μ`, and all `s : ℕ`,
`μ ^ s + (s : ℚ) * μ ^ (s - 1) * (a - μ) ≤ a ^ s` (for `1 ≤ s`). -/
theorem pow_tangent_ineq_rat {a μ : ℚ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) :
    ∀ {s : ℕ}, 1 ≤ s → μ ^ s + (s : ℚ) * μ ^ (s - 1) * (a - μ) ≤ a ^ s := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp
    | succ m =>
      have hm := ih (Nat.succ_le_succ (Nat.zero_le m))
      simp only [Nat.add_sub_cancel] at hm ⊢
      have hmul : a * (μ ^ (m + 1) + ((m + 1 : ℕ) : ℚ) * μ ^ m * (a - μ)) ≤ a * a ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hm ha
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℚ) * μ ^ m * (a - μ) ^ 2 := by positivity
      have hid : a * (μ ^ (m + 1) + ((m + 1 : ℕ) : ℚ) * μ ^ m * (a - μ)) =
          μ ^ (m + 2) + ((m + 2 : ℕ) : ℚ) * μ ^ (m + 1) * (a - μ) +
            ((m + 1 : ℕ) : ℚ) * μ ^ m * (a - μ) ^ 2 := by
        push_cast; ring
      have ha2 : a * a ^ (m + 1) = a ^ (m + 2) := by ring
      linarith

/-- **Pure-`ℚ` Discrete Jensen Inequality for Power Functions (`weighted_sum_pow_le_rat`):**
For any non-negative weights `w_u ≥ 0` summing to `1`, non-negative values `a_u ≥ 0`, and `1 ≤ s`,
`(∑ u, w u * a u) ^ s ≤ ∑ u, w u * (a u) ^ s`. -/
theorem weighted_sum_pow_le_rat {n : ℕ} {w a : Fin n → ℚ}
    (hw : ∀ u, 0 ≤ w u) (hsum : ∑ u : Fin n, w u = 1) (ha : ∀ u, 0 ≤ a u)
    {s : ℕ} (hs : 1 ≤ s) :
    (∑ u : Fin n, w u * a u) ^ s ≤ ∑ u : Fin n, w u * (a u) ^ s := by
  let μ : ℚ := ∑ u : Fin n, w u * a u
  have hμ : 0 ≤ μ := Finset.sum_nonneg (fun u _ => mul_nonneg (hw u) (ha u))
  have hpt : ∀ u : Fin n,
      w u * μ ^ s + (s : ℚ) * μ ^ (s - 1) * (w u * a u - w u * μ) ≤ w u * (a u) ^ s := by
    intro u
    have htan := pow_tangent_ineq_rat (ha u) hμ hs
    have hmul := mul_le_mul_of_nonneg_left htan (hw u)
    linarith [show w u * (μ ^ s + (s : ℚ) * μ ^ (s - 1) * (a u - μ)) =
        w u * μ ^ s + (s : ℚ) * μ ^ (s - 1) * (w u * a u - w u * μ) by ring]
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hpt u)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at htot
  have hzero : (∑ u : Fin n, w u * a u) - μ = 0 := sub_self μ
  rw [hzero, mul_zero, add_zero] at htot
  exact htot

/-- Pure-`ℚ` `ℓ_s ≤ ℓ_1` norm inequality: for `x_u ≥ 0` and `1 ≤ s`,
`∑ u, (x u) ^ s ≤ (∑ u, x u) ^ s`. -/
theorem sum_pow_le_pow_sum_rat {n : ℕ} {x : Fin n → ℚ} (hx : ∀ u, 0 ≤ x u)
    {s : ℕ} (hs : 1 ≤ s) :
    ∑ u : Fin n, (x u) ^ s ≤ (∑ u : Fin n, x u) ^ s := by
  let X : ℚ := ∑ u : Fin n, x u
  have hpt : ∀ u : Fin n, (x u) ^ s ≤ x u * X ^ (s - 1) := by
    intro u
    have hle : x u ≤ X := Finset.single_le_sum (fun v _ => hx v) (Finset.mem_univ u)
    have hpow : (x u) ^ (s - 1) ≤ X ^ (s - 1) := pow_le_pow_left₀ (hx u) hle (s - 1)
    have hmul := mul_le_mul_of_nonneg_left hpow (hx u)
    have hsEq : x u * (x u) ^ (s - 1) = (x u) ^ s := by
      cases s with
      | zero => omega
      | succ k => simp [pow_succ']
    rwa [hsEq] at hmul
  calc
    ∑ u : Fin n, (x u) ^ s
        ≤ ∑ u : Fin n, x u * X ^ (s - 1) := Finset.sum_le_sum (fun u _ => hpt u)
    _ = X * X ^ (s - 1) := by rw [← Finset.sum_mul]
    _ = X ^ s := by
        cases s with
        | zero => omega
        | succ k => simp [pow_succ']

/-- **Flagship `ABGPRY '18` Exact Moment-Variance Inequality
(`abgpry18_exact_moment_variance_inequality`):**
For EVERY finite simple graph `G` with `1 ≤ numEdges G` and EVERY `1 ≤ s`:
**`s! * (𝔼[Z^2])^s ≤ (2m)^s * ν_s^{2s - 1}`**!
Proved completely constructively over `ℚ` via:
1. Weighting `w_u = C(d_u, s) / ν_s` and applying pure-`ℚ` discrete Jensen to `a_u = C(d_u, s) / d_u`;
2. Bounding `s! * a_u^s = (s! * C(d_u, s) / d_u^s) * C(d_u, s)^{s - 1} ≤ C(d_u, s)^{s - 1}`;
3. Applying `∑_u C(d_u, s)^s ≤ ν_s^s` (`ℓ_s ≤ ℓ_1`). -/
theorem abgpry18_exact_moment_variance_inequality {n : ℕ} (G : FinGraph n) {s : ℕ}
    (hm : 1 ≤ numEdges G) (hs : 1 ≤ s) :
    (Nat.factorial s : ℚ) * (edgeStarSecondMoment G s) ^ s ≤
    (2 * (numEdges G : ℚ)) ^ s * (starCount G s : ℚ) ^ (2 * s - 1) := by
  rw [abgpry18_second_moment_formula G s hm, mul_pow]
  have h2m_pow_nn : (0 : ℚ) ≤ (2 * (numEdges G : ℚ)) ^ s := by positivity
  -- Factor out `(2m)^s` on both sides
  suffices hcore :
      (Nat.factorial s : ℚ) *
        (∑ u : Fin n, if deg G u = 0 then (0 : ℚ)
          else (Nat.choose (deg G u) s : ℚ) ^ 2 / (deg G u : ℚ)) ^ s ≤
      (starCount G s : ℚ) ^ (2 * s - 1) by
    calc
      (Nat.factorial s : ℚ) *
          ((2 * (numEdges G : ℚ)) ^ s *
            (∑ u : Fin n, if deg G u = 0 then (0 : ℚ)
              else (Nat.choose (deg G u) s : ℚ) ^ 2 / (deg G u : ℚ)) ^ s)
          = (2 * (numEdges G : ℚ)) ^ s *
            ((Nat.factorial s : ℚ) *
              (∑ u : Fin n, if deg G u = 0 then (0 : ℚ)
                else (Nat.choose (deg G u) s : ℚ) ^ 2 / (deg G u : ℚ)) ^ s) := by ring
      _ ≤ (2 * (numEdges G : ℚ)) ^ s * (starCount G s : ℚ) ^ (2 * s - 1) :=
          mul_le_mul_of_nonneg_left hcore h2m_pow_nn
  let x : Fin n → ℚ := fun u => (Nat.choose (deg G u) s : ℚ)
  let a : Fin n → ℚ := fun u =>
    if deg G u = 0 then 0 else (Nat.choose (deg G u) s : ℚ) / (deg G u : ℚ)
  have hterm_eq : ∀ u : Fin n,
      (if deg G u = 0 then (0 : ℚ) else (Nat.choose (deg G u) s : ℚ) ^ 2 / (deg G u : ℚ)) =
      x u * a u := by
    intro u
    by_cases h0 : deg G u = 0
    · simp [x, a, h0]
    · simp only [x, a, h0, ↓reduceIte]; ring
  simp_rw [hterm_eq]
  have hXeq : ∑ u : Fin n, x u = (starCount G s : ℚ) := by
    unfold starCount x; rw [Nat.cast_sum]
  by_cases hnu0 : starCount G s = 0
  · have hx0 : ∀ u : Fin n, x u = 0 := by
      intro u
      have hnat0 : Nat.choose (deg G u) s = 0 := by
        have hle : Nat.choose (deg G u) s ≤ starCount G s := by
          unfold starCount
          exact Finset.single_le_sum (f := fun v => Nat.choose (deg G v) s)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      simp [x, hnat0]
    have hsum0 : ∑ u : Fin n, x u * a u = 0 :=
      Finset.sum_eq_zero (fun u _ => by simp [hx0 u])
    have hs_ne : s ≠ 0 := by omega
    rw [hsum0, zero_pow hs_ne, mul_zero, hnu0]
    simp only [Nat.cast_zero]
    positivity
  · have hnu_pos : (0 : ℚ) < (starCount G s : ℚ) := by
      have : 0 < starCount G s := Nat.pos_of_ne_zero hnu0
      positivity
    let X : ℚ := (starCount G s : ℚ)
    let w : Fin n → ℚ := fun u => x u / X
    have hw_nn : ∀ u, 0 ≤ w u := fun u => div_nonneg (Nat.cast_nonneg _) (le_of_lt hnu_pos)
    have hw_sum : ∑ u : Fin n, w u = 1 := by
      unfold w
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hXeq, mul_inv_cancel₀ (ne_of_gt hnu_pos)]
    have ha_nn : ∀ u, 0 ≤ a u := fun u => by
      unfold a; split_ifs <;> positivity
    have hsum_wa : ∑ u : Fin n, w u * a u = (∑ u : Fin n, x u * a u) / X := by
      unfold w
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    have hjensen := weighted_sum_pow_le_rat hw_nn hw_sum ha_nn hs
    rw [hsum_wa, div_pow] at hjensen
    -- Bound each term `s! * a_u^s ≤ x_u^{s - 1}`
    have hfac_a : ∀ u : Fin n, (Nat.factorial s : ℚ) * (a u) ^ s ≤ (x u) ^ (s - 1) := by
      intro u
      by_cases h0 : deg G u = 0
      · have hs_ne : s ≠ 0 := by omega
        simp only [a, h0, ↓reduceIte, zero_pow hs_ne, mul_zero]
        exact pow_nonneg (Nat.cast_nonneg _) _
      · simp only [a, x, h0, ↓reduceIte]
        have hd_pos : (0 : ℚ) < (deg G u : ℚ) := by
          have : 0 < deg G u := Nat.pos_of_ne_zero h0
          positivity
        rw [div_pow, mul_div_assoc']
        rw [div_le_iff₀ (pow_pos hd_pos s)]
        have hcb : (Nat.factorial s : ℚ) * (Nat.choose (deg G u) s : ℚ) ≤
            (deg G u : ℚ) ^ s := by
          exact_mod_cast factorial_mul_choose_le_pow (deg G u) s
        have hpow_split : (Nat.choose (deg G u) s : ℚ) ^ s =
            (Nat.choose (deg G u) s : ℚ) * (Nat.choose (deg G u) s : ℚ) ^ (s - 1) := by
          cases s with
          | zero => omega
          | succ k => simp [pow_succ']
        rw [hpow_split]
        have hnn : (0 : ℚ) ≤ (Nat.choose (deg G u) s : ℚ) ^ (s - 1) :=
          pow_nonneg (Nat.cast_nonneg _) _
        calc
          (Nat.factorial s : ℚ) *
              ((Nat.choose (deg G u) s : ℚ) * (Nat.choose (deg G u) s : ℚ) ^ (s - 1))
              = ((Nat.factorial s : ℚ) * (Nat.choose (deg G u) s : ℚ)) *
                  (Nat.choose (deg G u) s : ℚ) ^ (s - 1) := by ring
          _ ≤ (deg G u : ℚ) ^ s * (Nat.choose (deg G u) s : ℚ) ^ (s - 1) :=
              mul_le_mul_of_nonneg_right hcb hnn
          _ = (Nat.choose (deg G u) s : ℚ) ^ (s - 1) * (deg G u : ℚ) ^ s := by ring
    -- Combine Jensen + `hfac_a` + `ℓ_s ≤ ℓ_1`
    have hstep1 : (Nat.factorial s : ℚ) * ((∑ u : Fin n, x u * a u) ^ s / X ^ s) ≤
        (∑ u : Fin n, (x u) ^ s) / X := by
      calc
        (Nat.factorial s : ℚ) * ((∑ u : Fin n, x u * a u) ^ s / X ^ s)
            ≤ (Nat.factorial s : ℚ) * (∑ u : Fin n, w u * (a u) ^ s) :=
              mul_le_mul_of_nonneg_left hjensen (Nat.cast_nonneg _)
        _ = ∑ u : Fin n, w u * ((Nat.factorial s : ℚ) * (a u) ^ s) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun u _ => by ring)
        _ ≤ ∑ u : Fin n, w u * (x u) ^ (s - 1) :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hfac_a u) (hw_nn u))
        _ = (∑ u : Fin n, (x u) ^ s) / X := by
              unfold w
              simp_rw [div_eq_mul_inv]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun u _ => ?_)
              have hsEq : x u * (x u) ^ (s - 1) = (x u) ^ s := by
                cases s with
                | zero => omega
                | succ k => simp [pow_succ']
              calc
                x u * X⁻¹ * (x u) ^ (s - 1) = (x u * (x u) ^ (s - 1)) * X⁻¹ := by ring
                _ = (x u) ^ s * X⁻¹ := by rw [hsEq]
    have hnorm : ∑ u : Fin n, (x u) ^ s ≤ X ^ s := by
      show ∑ u : Fin n, (x u) ^ s ≤ (starCount G s : ℚ) ^ s
      rw [← hXeq]
      exact sum_pow_le_pow_sum_rat (fun _ => Nat.cast_nonneg _) hs
    have hstep2 : (Nat.factorial s : ℚ) * ((∑ u : Fin n, x u * a u) ^ s / X ^ s) ≤
        X ^ s / X := le_trans hstep1 (div_le_div_of_nonneg_right hnorm (le_of_lt hnu_pos))
    have hXpow_pos : 0 < X ^ s := pow_pos hnu_pos s
    have hstep3 : (Nat.factorial s : ℚ) * (∑ u : Fin n, x u * a u) ^ s ≤
        (X ^ s / X) * X ^ s := by
      have hmul := mul_le_mul_of_nonneg_right hstep2 (le_of_lt hXpow_pos)
      have hne : X ^ s ≠ 0 := ne_of_gt hXpow_pos
      have hsimp : (Nat.factorial s : ℚ) * ((∑ u : Fin n, x u * a u) ^ s / X ^ s) * X ^ s =
          (Nat.factorial s : ℚ) * (∑ u : Fin n, x u * a u) ^ s := by
        field_simp
      linarith
    have hpow_id : (X ^ s / X) * X ^ s = X ^ (2 * s - 1) := by
      have hXne : X ≠ 0 := ne_of_gt hnu_pos
      have hsplit : X ^ (2 * s - 1) * X = X ^ s * X ^ s := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      field_simp
      linarith
    rwa [hpow_id] at hstep3

/-- **`ABGPRY '18` `Õ(m / (ε^2 ν_s^{1/s}))` Chebyshev Query Budget
(`abgpry18_chebyshev_query_budget`):**
When `q` i.i.d. random-edge samples satisfy
`(2m)^s ≤ (q * ε^2 * δ)^s * (s! * ν_s)` (i.e. `q ≥ 2m / (ε^2 * δ * (s! * ν_s)^{1/s})`),
the relative Chebyshev variance bound `𝔼[Z^2] / (q * ε^2 * ν_s^2) ≤ δ` holds with ZERO
dependence on `n`! -/
theorem abgpry18_chebyshev_query_budget {n : ℕ} (G : FinGraph n) {s : ℕ}
    {q ε δ : ℚ} (hm : 1 ≤ numEdges G) (hs : 1 ≤ s) (hnu : 1 ≤ starCount G s)
    (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ)
    (hq_lb : (2 * (numEdges G : ℚ)) ^ s ≤
      (q * ε ^ 2 * δ) ^ s * ((Nat.factorial s : ℚ) * (starCount G s : ℚ))) :
    edgeStarSecondMoment G s / (q * ε ^ 2 * (starCount G s : ℚ) ^ 2) ≤ δ := by
  have hnu_pos : (0 : ℚ) < (starCount G s : ℚ) := by positivity
  have hfac_pos : (0 : ℚ) < (Nat.factorial s : ℚ) := by
    have : 0 < Nat.factorial s := Nat.factorial_pos s
    positivity
  have hmom := abgpry18_exact_moment_variance_inequality G hm hs
  have hEz2_nn : 0 ≤ edgeStarSecondMoment G s := by
    unfold edgeStarSecondMoment
    refine Finset.sum_nonneg (fun u _ => ?_)
    have h1 : 0 ≤ (deg G u : ℚ) / (2 * (numEdges G : ℚ)) := by positivity
    exact mul_nonneg h1 (sq_nonneg _)
  have hden_pos : 0 < q * ε ^ 2 * (starCount G s : ℚ) ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  -- Compare `s`-th powers of both non-negative sides
  have hpow_le : (edgeStarSecondMoment G s) ^ s ≤
      (δ * (q * ε ^ 2 * (starCount G s : ℚ) ^ 2)) ^ s := by
    have hmul : (Nat.factorial s : ℚ) * (edgeStarSecondMoment G s) ^ s ≤
        (Nat.factorial s : ℚ) * (δ * (q * ε ^ 2 * (starCount G s : ℚ) ^ 2)) ^ s := by
      have hpow_eq : (starCount G s : ℚ) * (starCount G s : ℚ) ^ (2 * s - 1) =
          ((starCount G s : ℚ) ^ 2) ^ s := by
        rw [← pow_succ', ← pow_mul]
        congr 1
        omega
      calc
        (Nat.factorial s : ℚ) * (edgeStarSecondMoment G s) ^ s
            ≤ (2 * (numEdges G : ℚ)) ^ s * (starCount G s : ℚ) ^ (2 * s - 1) := hmom
        _ ≤ ((q * ε ^ 2 * δ) ^ s * ((Nat.factorial s : ℚ) * (starCount G s : ℚ))) *
              (starCount G s : ℚ) ^ (2 * s - 1) :=
            mul_le_mul_of_nonneg_right hq_lb (pow_nonneg (le_of_lt hnu_pos) _)
        _ = (Nat.factorial s : ℚ) * (q * ε ^ 2 * δ) ^ s *
              ((starCount G s : ℚ) * (starCount G s : ℚ) ^ (2 * s - 1)) := by ring
        _ = (Nat.factorial s : ℚ) * (q * ε ^ 2 * δ) ^ s * ((starCount G s : ℚ) ^ 2) ^ s := by
              rw [hpow_eq]
        _ = (Nat.factorial s : ℚ) * (δ * (q * ε ^ 2 * (starCount G s : ℚ) ^ 2)) ^ s := by
              rw [mul_assoc, ← mul_pow]; congr 2; ring
    exact le_of_mul_le_mul_left hmul hfac_pos
  -- Strict monotonicity of `x ↦ x^s` on `[0, ∞)` for `s ≥ 1`
  by_contra hlt
  push Not at hlt
  have hstrict : (δ * (q * ε ^ 2 * (starCount G s : ℚ) ^ 2)) ^ s <
      (edgeStarSecondMoment G s) ^ s :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  linarith

/-- Adaptive `q`-query random-edge oracle tree on an `m`-edge list where querying edge index
`e : Fin m` returns the unordered degree pair `(deg u, deg v)` of edge `e`'s endpoints. -/
inductive EdgeDegQueryTree (m : ℕ) (Out : Type) : ℕ → Type
  -- Terminal leaf returning `out`.
  | leaf {q : ℕ} (out : Out) : EdgeDegQueryTree m Out q
  -- Query edge index `e` and branch on its endpoint degree pair `(d_u, d_v)`.
  | queryEdge {q : ℕ} (e : Fin m) (next : ℕ × ℕ → EdgeDegQueryTree m Out q) :
      EdgeDegQueryTree m Out (q + 1)

/-- Evaluate an `EdgeDegQueryTree` against an edge-endpoint degree oracle `oracle : Fin m → ℕ × ℕ`. -/
def evalEdgeTree {m : ℕ} {Out : Type} :
    ∀ {q : ℕ}, EdgeDegQueryTree m Out q → (Fin m → ℕ × ℕ) → Out
  | _, .leaf out, _ => out
  | _, .queryEdge e next, oracle => evalEdgeTree (next (oracle e)) oracle

/-- Set of edge indices queried during execution of `T` on `oracle`. -/
def queriedEdges {m : ℕ} {Out : Type} :
    ∀ {q : ℕ}, EdgeDegQueryTree m Out q → (Fin m → ℕ × ℕ) → Finset (Fin m)
  | _, .leaf _, _ => ∅
  | _, .queryEdge e next, oracle => insert e (queriedEdges (next (oracle e)) oracle)

/-- Every `q`-query edge tree queries at most `q` edge indices. -/
theorem queriedEdges_card_le {m : ℕ} {Out : Type} :
    ∀ {q : ℕ} (T : EdgeDegQueryTree m Out q) (oracle : Fin m → ℕ × ℕ),
      (queriedEdges T oracle).card ≤ q
  | _, .leaf _, _ => by simp [queriedEdges]
  | q + 1, .queryEdge e next, oracle => by
      simp only [queriedEdges]
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (queriedEdges_card_le (next (oracle e)) oracle) 1)

/-- If two edge-degree oracles agree on `queriedEdges T o₁`, `T` produces identical outputs. -/
theorem evalEdgeTree_eq_of_eq {m : ℕ} {Out : Type} :
    ∀ {q : ℕ} (T : EdgeDegQueryTree m Out q) (o₁ o₂ : Fin m → ℕ × ℕ),
      (∀ e ∈ queriedEdges T o₁, o₁ e = o₂ e) →
      evalEdgeTree T o₁ = evalEdgeTree T o₂
  | _, .leaf _, _, _, _ => rfl
  | _, .queryEdge e next, o₁, o₂, hagree => by
      have he : o₁ e = o₂ e := hagree e (Finset.mem_insert_self e _)
      simp only [evalEdgeTree, he]
      exact evalEdgeTree_eq_of_eq (next (o₂ e)) o₁ o₂ (fun x hx =>
        hagree x (Finset.mem_insert_of_mem (he ▸ hx)))

/-- Randomized `q`-query edge-degree algorithm. -/
structure RandEdgeQueryAlg (m : ℕ) (Out : Type) (q r : ℕ) where
  -- Distribution over deterministic trees.
  dist : FiniteRatDist r
  -- Deterministic edge tree for each random seed.
  tree : Fin r → EdgeDegQueryTree m Out q

/-- Matching oracle: every edge in `M_m` has endpoint degrees `(1, 1)` (`ν_s = 0` for `s ≥ 2`). -/
def matchingEdgeOracle (m : ℕ) : Fin m → ℕ × ℕ := fun _ => (1, 1)

/-- Hidden `K_{1, k}` star oracle on `k`-subset `E_star ⊆ Fin m`:
edges in `E_star` have endpoint degrees `(1, k)` (`ν_s = C(k, s)`), while the `m - k` background
matching edges have endpoint degrees `(1, 1)`. -/
def hiddenStarEdgeOracle {m : ℕ} (Estar : Finset (Fin m)) : Fin m → ℕ × ℕ :=
  fun e => if e ∈ Estar then (1, Estar.card) else (1, 1)

/-- **Matching `ABGPRY '18` Random-Edge `Ω(m / ν_s^{1/s})` Lower Bound
(`abgpry18_random_edge_omega_m_div_star_root_lb`):**
Distinguishing an `m`-edge matching `M_m` (`ν_s = 0` for `s ≥ 2`) from `M_{m - k} ⊔ K_{1, k}`
(`ν_s = C(k, s)`) placed on any `k`-subset `Estar ⊆ Fin m` (`2 ≤ s`, `2s ≤ k ≤ m`) with success
probability `≥ 2/3` requires **`m ≤ 3 * q * k`**, and hence
`m ^ s ≤ (3 * q) ^ s * 2 ^ s * s! * C(k, s)` (`q = Ω_s(m / ν_s^{1/s})`). -/
theorem abgpry18_random_edge_omega_m_div_star_root_lb {m k s q r : ℕ}
    (hs2 : 2 ≤ s) (hsk : 2 * s ≤ k) (hkm : k ≤ m)
    (A : RandEdgeQueryAlg m Bool q r)
    (hMatch : (2 / 3 : ℚ) ≤ ∑ j : Fin r,
      if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then A.dist.prob j else 0)
    (hStar : ∀ E ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (2 / 3 : ℚ) ≤ ∑ j : Fin r,
        if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then A.dist.prob j else 0) :
    m ≤ 3 * q * k ∧
    m ^ s ≤ (3 * q) ^ s * (2 ^ s * Nat.factorial s * Nat.choose k s) := by
  let sets := (Finset.univ : Finset (Fin m)).powersetCard k
  have hsets_card : sets.card = Nat.choose m k := by simp [sets]
  have hchoose_pos : 0 < Nat.choose m k := Nat.choose_pos hkm
  have hm_pos : (0 : ℚ) < (m : ℚ) := by
    have : 0 < m := by omega
    positivity
  have hdet_sum : ∀ j : Fin r,
      (sets.card : ℚ) * (1 - ((q : ℚ) * (k : ℚ)) / (m : ℚ)) ≤
        ∑ E ∈ sets,
          ((if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1) +
           (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1)) := by
    intro j
    let Q := queriedEdges (A.tree j) (matchingEdgeOracle m)
    let missed := sets.filter (fun E => ¬ (Q ∩ E).Nonempty)
    let hit := sets.filter (fun E => (Q ∩ E).Nonempty)
    have hpart : missed.card + hit.card = sets.card := by
      have hd : Disjoint missed hit := by
        rw [Finset.disjoint_left]
        intro E h1 h2
        simp only [missed, hit, Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      have hu : missed ∪ hit = sets := by
        ext E; simp only [missed, hit, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hhit_le : (hit.card : ℚ) * (m : ℚ) ≤ (q : ℚ) * (k : ℚ) * (sets.card : ℚ) := by
      have h1 := hitting_powersetCard_bound Q (by omega) hkm
      have hQ := queriedEdges_card_le (A.tree j) (matchingEdgeOracle m)
      have h2 : hit.card * m ≤ q * k * sets.card := by
        rw [hsets_card]
        exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ))
      exact_mod_cast h2
    have hmissed_ge : (sets.card : ℚ) * (1 - ((q : ℚ) * (k : ℚ)) / (m : ℚ)) ≤
        (missed.card : ℚ) := by
      have hpartq : (missed.card : ℚ) + (hit.card : ℚ) = (sets.card : ℚ) := by
        exact_mod_cast hpart
      have hhit_div : (hit.card : ℚ) ≤ (sets.card : ℚ) * (((q : ℚ) * (k : ℚ)) / (m : ℚ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hm_pos]
        linarith
      linarith
    have hge1 : ∀ E ∈ missed,
        (1 : ℚ) ≤ (if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1) +
          (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1) := by
      intro E hE
      simp only [missed, Finset.mem_filter] at hE
      have hEq : evalEdgeTree (A.tree j) (matchingEdgeOracle m) =
          evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) := by
        refine evalEdgeTree_eq_of_eq (A.tree j) (matchingEdgeOracle m) (hiddenStarEdgeOracle E) ?_
        intro e he
        have heE : e ∉ E := fun heE => hE.2 ⟨e, Finset.mem_inter.mpr ⟨he, heE⟩⟩
        simp [matchingEdgeOracle, hiddenStarEdgeOracle, heE]
      rw [← hEq]
      cases evalEdgeTree (A.tree j) (matchingEdgeOracle m) <;> norm_num
    have hnn : ∀ E ∈ sets,
        (0 : ℚ) ≤ (if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1) +
          (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1) := by
      intro E _; split_ifs <;> norm_num
    calc
      (sets.card : ℚ) * (1 - ((q : ℚ) * (k : ℚ)) / (m : ℚ))
          ≤ (missed.card : ℚ) := hmissed_ge
      _ = ∑ _E ∈ missed, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ E ∈ missed, _ := Finset.sum_le_sum hge1
      _ ≤ ∑ E ∈ sets, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun E hE _ => hnn E hE)
  have hlower : (sets.card : ℚ) * (1 - ((q : ℚ) * (k : ℚ)) / (m : ℚ)) ≤
      ∑ j : Fin r, A.dist.prob j * (∑ E ∈ sets,
        ((if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1) +
         (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1))) := by
    calc
      (sets.card : ℚ) * (1 - ((q : ℚ) * (k : ℚ)) / (m : ℚ))
          = ∑ j : Fin r, A.dist.prob j *
              ((sets.card : ℚ) * (1 - ((q : ℚ) * (k : ℚ)) / (m : ℚ))) := by
            rw [← Finset.sum_mul, A.dist.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hdet_sum j) (A.dist.nonneg j))
  have hupper : ∑ j : Fin r, A.dist.prob j * (∑ E ∈ sets,
        ((if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1) +
         (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1))) ≤
      (2 / 3 : ℚ) * (sets.card : ℚ) := by
    have hswap : ∑ j : Fin r, A.dist.prob j * (∑ E ∈ sets,
        ((if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1) +
         (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1))) =
        ∑ E ∈ sets,
          ((∑ j : Fin r, A.dist.prob j *
              (if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1)) +
           (∑ j : Fin r, A.dist.prob j *
              (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun E _ => ?_)
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hswap]
    have hterm : ∀ E ∈ sets,
        (∑ j : Fin r, A.dist.prob j *
            (if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1)) +
        (∑ j : Fin r, A.dist.prob j *
            (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1)) ≤
        2 / 3 := by
      intro E hE
      have hS := hStar E hE
      have hS' : ∑ j : Fin r, A.dist.prob j *
          (if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1) ≤
          1 / 3 := by
        have htot : (∑ j : Fin r, if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true
              then A.dist.prob j else 0) +
            (∑ j : Fin r, A.dist.prob j *
              (if evalEdgeTree (A.tree j) (hiddenStarEdgeOracle E) = true then (0 : ℚ) else 1)) =
            1 := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ j : Fin r, A.dist.prob j :=
              Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
            _ = 1 := A.dist.sum_one
        linarith
      have hM' : ∑ j : Fin r, A.dist.prob j *
          (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1) ≤
          1 / 3 := by
        have htot : (∑ j : Fin r, if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false
              then A.dist.prob j else 0) +
            (∑ j : Fin r, A.dist.prob j *
              (if evalEdgeTree (A.tree j) (matchingEdgeOracle m) = false then (0 : ℚ) else 1)) =
            1 := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ j : Fin r, A.dist.prob j :=
              Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
            _ = 1 := A.dist.sum_one
        linarith
      linarith
    calc
      _ ≤ ∑ _E ∈ sets, (2 / 3 : ℚ) := Finset.sum_le_sum hterm
      _ = (2 / 3 : ℚ) * (sets.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hs_pos : (0 : ℚ) < (sets.card : ℚ) := by rw [hsets_card]; positivity
  have h1 : 1 - ((q : ℚ) * (k : ℚ)) / (m : ℚ) ≤ 2 / 3 := by
    have hcomb := le_trans hlower hupper
    nlinarith
  have h2 : (1 / 3 : ℚ) ≤ ((q : ℚ) * (k : ℚ)) / (m : ℚ) := by linarith
  rw [le_div_iff₀ hm_pos] at h2
  have hlb : m ≤ 3 * q * k := by
    have h3 : (m : ℚ) ≤ 3 * (q : ℚ) * (k : ℚ) := by linarith
    exact_mod_cast h3
  refine ⟨hlb, ?_⟩
  have hk_star : k ^ s ≤ 2 ^ s * Nat.factorial s * Nat.choose k s := by
    have h1' := pow_le_two_pow_mul_factorial_mul_choose (r := k) (s := s) hsk
    have hmono : Nat.choose (k - 1) s ≤ Nat.choose k s := Nat.choose_le_choose s (Nat.sub_le k 1)
    exact le_trans h1' (Nat.mul_le_mul_left _ hmono)
  calc
    m ^ s ≤ (3 * q * k) ^ s := Nat.pow_le_pow_left hlb s
    _ = (3 * q) ^ s * k ^ s := Nat.mul_pow (3 * q) k s
    _ ≤ (3 * q) ^ s * (2 ^ s * Nat.factorial s * Nat.choose k s) :=
        Nat.mul_le_mul_left _ hk_star

/-! ## Section 4: Concrete `K_{1, 12} ⊔ K_6` Witness (`s = 2, 3, 4`) -/

/-- Concrete `19`-vertex witness graph `K_{1, 12} ⊔ K_6` (`m = 27`, `2m = 54`):
one star of degree `12` (`13` vertices, `12` edges) disjoint from a `6`-clique (`6` vertices of
degree `5`, `15` edges). -/
def witnessK112UnionK6 : FinGraph 19 :=
  disjointUnion (starGraph 12) (completeGraph 6)

/-- Exact edge count of `witnessK112UnionK6`: `numEdges = 27` (`2m = 54`). -/
theorem numEdges_witnessK112UnionK6 : numEdges witnessK112UnionK6 = 27 := by
  unfold witnessK112UnionK6
  rw [numEdges_disjointUnion, numEdges_starGraph]
  have hc : 2 * numEdges (completeGraph 6) = 30 := by
    simpa using two_mul_numEdges_completeGraph 6
  omega

/-- Exact `s`-star count formula for `witnessK112UnionK6` (`2 ≤ s`):
`ν_s = C(12, s) + 6 * C(5, s)`. -/
theorem starCount_witnessK112UnionK6 {s : ℕ} (hs : 2 ≤ s) :
    starCount witnessK112UnionK6 s = Nat.choose 12 s + 6 * Nat.choose 5 s := by
  unfold witnessK112UnionK6
  rw [starCount_disjointUnion, starCount_starGraph hs, starCount_completeGraph]

/-- Exact `𝔼[Z^2]` formula for `witnessK112UnionK6` (`2 ≤ s`):
`edgeStarSecondMoment = 54 * (C(12, s)^2 / 12 + 6 * C(5, s)^2 / 5)`. -/
theorem secondMoment_witnessK112UnionK6 {s : ℕ} (hs : 2 ≤ s) :
    edgeStarSecondMoment witnessK112UnionK6 s =
    54 * ((Nat.choose 12 s : ℚ) ^ 2 / 12 + 6 * ((Nat.choose 5 s : ℚ) ^ 2 / 5)) := by
  have hm : 1 ≤ numEdges witnessK112UnionK6 := by rw [numEdges_witnessK112UnionK6]; omega
  rw [abgpry18_second_moment_formula _ s hm, numEdges_witnessK112UnionK6]
  unfold witnessK112UnionK6
  rw [sum_fin_add_split (n₁ := 13) (n₂ := 6)]
  have hL : ∑ u : Fin 13,
      (if deg (disjointUnion (starGraph 12) (completeGraph 6)) ⟨u.val, by omega⟩ = 0 then (0 : ℚ)
       else (Nat.choose (deg (disjointUnion (starGraph 12) (completeGraph 6)) ⟨u.val, by omega⟩) s : ℚ) ^ 2 /
         (deg (disjointUnion (starGraph 12) (completeGraph 6)) ⟨u.val, by omega⟩ : ℚ)) =
      (Nat.choose 12 s : ℚ) ^ 2 / 12 := by
    simp_rw [deg_disjointUnion_left]
    let z : Fin 13 := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), deg_starGraph_zero]
    have hrest : ∑ u ∈ Finset.univ.erase z,
        (if deg (starGraph 12) u = 0 then (0 : ℚ)
         else (Nat.choose (deg (starGraph 12) u) s : ℚ) ^ 2 / (deg (starGraph 12) u : ℚ)) = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      have hne : u.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hu).1 (Fin.ext h0)
      rw [deg_starGraph_leaf 12 hne]
      have hc0 : Nat.choose 1 s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc0]
    rw [hrest, add_zero]
    norm_num
  have hR : ∑ u : Fin 6,
      (if deg (disjointUnion (starGraph 12) (completeGraph 6)) ⟨13 + u.val, by omega⟩ = 0 then (0 : ℚ)
       else (Nat.choose (deg (disjointUnion (starGraph 12) (completeGraph 6)) ⟨13 + u.val, by omega⟩) s : ℚ) ^ 2 /
         (deg (disjointUnion (starGraph 12) (completeGraph 6)) ⟨13 + u.val, by omega⟩ : ℚ)) =
      6 * ((Nat.choose 5 s : ℚ) ^ 2 / 5) := by
    simp_rw [deg_disjointUnion_right, deg_completeGraph]
    simp only [Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hL, hR]
  norm_num

/-- **Concrete `ABGPRY '18` `K_{1, 12} ⊔ K_6` Verification (`witness_abgpry18_k112_k6_moments`):**
Verifies exact star counts, exact unbiased expectations, exact rational second moments, and exact
`s! * (𝔼[Z^2])^s ≤ (2m)^s * ν_s^{2s - 1}` on `K_{1, 12} ⊔ K_6` (`n = 19, m = 27, 2m = 54`) for
`s = 2` (`ν_2 = 126`, `𝔼[Z^2] = 26082`), `s = 3` (`ν_3 = 280`, `𝔼[Z^2] = 224280`), and
`s = 4` (`ν_4 = 525`, `𝔼[Z^2] = 2208465 / 2`). -/
theorem witness_abgpry18_k112_k6_moments :
    numEdges witnessK112UnionK6 = 27 ∧
    -- s = 2
    (starCount witnessK112UnionK6 2 = 126 ∧
     edgeStarMean witnessK112UnionK6 2 = 126 ∧
     edgeStarSecondMoment witnessK112UnionK6 2 = 26082 ∧
     (Nat.factorial 2 : ℚ) * (edgeStarSecondMoment witnessK112UnionK6 2) ^ 2 ≤
       (2 * (numEdges witnessK112UnionK6 : ℚ)) ^ 2 * (starCount witnessK112UnionK6 2 : ℚ) ^ 3) ∧
    -- s = 3
    (starCount witnessK112UnionK6 3 = 280 ∧
     edgeStarMean witnessK112UnionK6 3 = 280 ∧
     edgeStarSecondMoment witnessK112UnionK6 3 = 224280 ∧
     (Nat.factorial 3 : ℚ) * (edgeStarSecondMoment witnessK112UnionK6 3) ^ 3 ≤
       (2 * (numEdges witnessK112UnionK6 : ℚ)) ^ 3 * (starCount witnessK112UnionK6 3 : ℚ) ^ 5) ∧
    -- s = 4
    (starCount witnessK112UnionK6 4 = 525 ∧
     edgeStarMean witnessK112UnionK6 4 = 525 ∧
     edgeStarSecondMoment witnessK112UnionK6 4 = 2208465 / 2 ∧
     (Nat.factorial 4 : ℚ) * (edgeStarSecondMoment witnessK112UnionK6 4) ^ 4 ≤
       (2 * (numEdges witnessK112UnionK6 : ℚ)) ^ 4 * (starCount witnessK112UnionK6 4 : ℚ) ^ 7) := by
  have hm_eq := numEdges_witnessK112UnionK6
  have hm : 1 ≤ numEdges witnessK112UnionK6 := by rw [hm_eq]; omega
  refine ⟨hm_eq, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [starCount_witnessK112UnionK6 (by omega)]; decide
  · rw [abgpry18_edge_estimator_unbiased _ hm (by omega),
      starCount_witnessK112UnionK6 (by omega)]
    norm_num [Nat.choose]
  · rw [secondMoment_witnessK112UnionK6 (by omega)]
    norm_num [Nat.choose]
  · exact abgpry18_exact_moment_variance_inequality _ hm (by omega)
  · rw [starCount_witnessK112UnionK6 (by omega)]; decide
  · rw [abgpry18_edge_estimator_unbiased _ hm (by omega),
      starCount_witnessK112UnionK6 (by omega)]
    norm_num [Nat.choose]
  · rw [secondMoment_witnessK112UnionK6 (by omega)]
    norm_num [Nat.choose]
  · exact abgpry18_exact_moment_variance_inequality _ hm (by omega)
  · rw [starCount_witnessK112UnionK6 (by omega)]; decide
  · rw [abgpry18_edge_estimator_unbiased _ hm (by omega),
      starCount_witnessK112UnionK6 (by omega)]
    norm_num [Nat.choose]
  · rw [secondMoment_witnessK112UnionK6 (by omega)]
    norm_num [Nat.choose]
  · exact abgpry18_exact_moment_variance_inequality _ hm (by omega)

end PNP.GRS11SublinearStarMomentBoundsCore
