/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wig83GraphColoringCore

/-!
# Wigderson (1983) `3 ⌈√n⌉`-Coloring Algorithm for `3`-Colorable Graphs

Formalizes Avi Wigderson's exact `O(√n)`-coloring algorithm for `3`-colorable `n`-vertex graphs
(*J. ACM* 30(4):729–735, 1983, doi:10.1145/2157.2158; *STOC '82*, pp. 325–329,
doi:10.1145/800070.802207):

1. **Integer Ceiling Square Root (`Section 1`):**
   - `ceilSqrt n := ⌈√n⌉` with exact bounds `n ≤ ceilSqrt n * ceilSqrt n`,
     `(ceilSqrt n - 1)^2 < n` (`n ≥ 1`), `n / ceilSqrt n ≤ ceilSqrt n`,
     the exact square inequality `(2 * (n / ceilSqrt n) + ceilSqrt n)^2 ≤ 9 * n`, and the
     sharper `t = ceilSqrt (2 * n)` bound `2 * (n / t) + t ≤ 2 * ceilSqrt (2 * n)`.

2. **Parameterized High-Degree Neighborhood Peeling (`Section 2`):**
   - `wigderson3ColorWithThreshold t G`:
     - **Phase 1 (High-Degree Neighborhood Peeling):** While the active vertex set `S` contains a
       vertex `v` with `deg_S(v) ≥ t`, its open neighborhood `N_S(v)` is `2`-colorable whenever
       `G` is `3`-colorable; color `N_S(v)` using `bipartiteTwoColor` with `2` fresh colors, delete
       `N_S(v)` (at least `t` vertices), and repeat.
     - **Phase 2 (Low-Degree Greedy Cleanup):** Once every remaining vertex in `S` has degree
       `< t`, color `G[S]` with `greedyColor` using at most `t` fresh colors.

3. **Unconditional Correctness, Color Bounds, & Polynomial Step Accounting (`Section 3`):**
   - `wigderson3Color_isProper`: valid proper coloring for every `n`-vertex graph (in particular
     every `3`-colorable graph).
   - `wigderson3Color_numColors_le`: at most `2 * (n / ceilSqrt n) + ceilSqrt n ≤ 3 * ceilSqrt n`
     colors (and `(numColors)^2 ≤ 9 * n` for `n ≥ 1`).
   - `wigderson3ColorSharp_numColors_le`: with threshold `t = ceilSqrt (2 * n)`, at most
     `2 * ceilSqrt (2 * n) ≤ 2 * Nat.sqrt (2 * n) + 2` colors (`≈ 2√(2n)`).
   - `wigderson3Color_steps_le`: at most `5 * n^3` elementary adjacency inspections (explicitly
     `(ceilSqrt n + 2) * n^2 + 2 * n^3`).
   - `wigderson3ColorLoop_peels_isolated_blocks`: structural lower-bound lemma showing disjoint
     high-degree components force `≥ 2 * s` colors from Phase 1.
-/

set_option autoImplicit false

namespace PNP.Wig83

/-! ## Section 1: Integer Ceiling Square Root `ceilSqrt` -/

/-- Exact integer ceiling square root `⌈√n⌉`. -/
def ceilSqrt (n : Nat) : Nat :=
  let s := Nat.sqrt n
  if s * s = n then s else s + 1

/-- `ceilSqrt 0 = 0`. -/
@[simp] theorem ceilSqrt_zero : ceilSqrt 0 = 0 := by
  simp [ceilSqrt]

/-- `ceilSqrt 1 = 1`. -/
@[simp] theorem ceilSqrt_one : ceilSqrt 1 = 1 := by
  simp [ceilSqrt]

/-- For every `n ≥ 1`, `1 ≤ ceilSqrt n`. -/
theorem ceilSqrt_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ ceilSqrt n := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · have hs : 0 < Nat.sqrt n := by
      by_contra h0
      have hs0 : Nat.sqrt n = 0 := by omega
      rw [hs0] at h
      omega
    omega
  · omega

/-- Upper square bound `n ≤ ceilSqrt n * ceilSqrt n` for all `n`. -/
theorem le_ceilSqrt_sq (n : Nat) : n ≤ ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · omega
  · have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    omega

/-- Strict lower square bound `(ceilSqrt n - 1) * (ceilSqrt n - 1) < n` for all `n ≥ 1`. -/
theorem ceilSqrt_sub_one_sq_lt {n : Nat} (hn : 1 ≤ n) :
    (ceilSqrt n - 1) * (ceilSqrt n - 1) < n := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · have hs : 1 ≤ Nat.sqrt n := by
      by_contra h0
      have hs0 : Nat.sqrt n = 0 := by omega
      rw [hs0] at h
      omega
    have hmul : (Nat.sqrt n - 1) * (Nat.sqrt n - 1) < Nat.sqrt n * Nat.sqrt n := by
      have h1 : Nat.sqrt n - 1 < Nat.sqrt n := by omega
      have h2 : (Nat.sqrt n - 1) * (Nat.sqrt n - 1) ≤ (Nat.sqrt n - 1) * Nat.sqrt n :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt h1)
      have h3 : (Nat.sqrt n - 1) * Nat.sqrt n < Nat.sqrt n * Nat.sqrt n :=
        Nat.mul_lt_mul_of_pos_right h1 (by omega)
      omega
    omega
  · have hle := Nat.sqrt_le n
    simp only [Nat.add_sub_cancel]
    omega

/-- `ceilSqrt n ≤ Nat.sqrt n + 1` for all `n`. -/
theorem ceilSqrt_le_sqrt_add_one (n : Nat) : ceilSqrt n ≤ Nat.sqrt n + 1 := by
  unfold ceilSqrt
  dsimp only
  split_ifs <;> omega

/-- `ceilSqrt n ≤ n` for all `n`. -/
theorem ceilSqrt_le_self (n : Nat) : ceilSqrt n ≤ n := by
  cases n with
  | zero => simp
  | succ k =>
    have h1 : Nat.sqrt (k + 1) ≤ k + 1 := Nat.sqrt_le_self (k + 1)
    unfold ceilSqrt
    dsimp only
    split_ifs with h
    · exact h1
    · by_cases hk : k = 0
      · subst hk; simp at h
      · have hsq : Nat.sqrt (k + 1) < k + 1 := by
          have h2 : Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≤ k + 1 := Nat.sqrt_le (k + 1)
          by_contra hge
          have heq : Nat.sqrt (k + 1) = k + 1 := by omega
          rw [heq] at h2
          have hmul : 2 * (k + 1) ≤ (k + 1) * (k + 1) :=
            Nat.mul_le_mul_right (k + 1) (by omega)
          omega
        omega

/-- Monotonicity of `ceilSqrt`. -/
theorem ceilSqrt_mono {m n : Nat} (h : m ≤ n) : ceilSqrt m ≤ ceilSqrt n := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : 1 ≤ m := by omega
    by_contra hgt
    have hle : ceilSqrt n ≤ ceilSqrt m - 1 := by omega
    have hsq1 : n ≤ ceilSqrt n * ceilSqrt n := le_ceilSqrt_sq n
    have hsq2 : ceilSqrt n * ceilSqrt n ≤ (ceilSqrt m - 1) * (ceilSqrt m - 1) :=
      Nat.mul_le_mul hle hle
    have hlt := ceilSqrt_sub_one_sq_lt hpos
    omega

/-- `n / ceilSqrt n ≤ ceilSqrt n` for all `n`. -/
theorem div_ceilSqrt_le_ceilSqrt (n : Nat) : n / ceilSqrt n ≤ ceilSqrt n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < ceilSqrt n := ceilSqrt_pos (by omega)
    exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by
      have hsq := le_ceilSqrt_sq n
      omega)

/-- Canonical `3 ⌈√n⌉` arithmetic bound: `2 * (n / ceilSqrt n) + ceilSqrt n ≤ 3 * ceilSqrt n`. -/
theorem two_mul_div_add_ceilSqrt_le (n : Nat) :
    2 * (n / ceilSqrt n) + ceilSqrt n ≤ 3 * ceilSqrt n := by
  have h := div_ceilSqrt_le_ceilSqrt n
  omega

/-- Exact non-ceiling square inequality: for every `n ≥ 1`,
`(2 * (n / ceilSqrt n) + ceilSqrt n)^2 ≤ 9 * n`. -/
theorem two_mul_div_add_ceilSqrt_sq_le {n : Nat} (hn : 1 ≤ n) :
    (2 * (n / ceilSqrt n) + ceilSqrt n) ^ 2 ≤ 9 * n := by
  set t := ceilSqrt n
  set q := n / t
  have ht_pos : 1 ≤ t := ceilSqrt_pos hn
  have hsq : n ≤ t * t := le_ceilSqrt_sq n
  have hlt : (t - 1) * (t - 1) < n := ceilSqrt_sub_one_sq_lt hn
  have hq_le : q ≤ t := div_ceilSqrt_le_ceilSqrt n
  have hq_mul : t * q ≤ n := Nat.mul_div_le n t
  by_cases hqt : q = t
  · have hnt : n = t * t := by rw [hqt] at hq_mul; omega
    rw [hqt, hnt]
    have h1 : (2 * t + t) ^ 2 = 9 * (t * t) := by
      have : 2 * t + t = 3 * t := by omega
      rw [this, sq]
      calc 3 * t * (3 * t) = 3 * (t * (3 * t)) := by rw [Nat.mul_assoc]
        _ = 3 * (3 * (t * t)) := by rw [Nat.mul_left_comm t 3 t]
        _ = 9 * (t * t) := by rw [← Nat.mul_assoc]
    omega
  · by_cases hqt1 : q = t - 1
    · have ht2 : 2 ≤ t := by
        by_contra h1
        have ht1 : t = 1 := by omega
        have hn1 : n = 1 := by rw [ht1] at hsq; omega
        have : q = 1 := by dsimp [q]; rw [hn1, ht1]
        omega
      have hsum : 2 * q + t = 3 * t - 2 := by omega
      have hsq_exp : (3 * t - 2) ^ 2 ≤ 9 * (t * (t - 1)) := by
        have hstep1 : (3 * t - 2) * (3 * t - 2) + 12 * t = 9 * (t * t) + 4 := by
          have : 3 * t - 2 + 2 = 3 * t := by omega
          have hcalc : (3 * t - 2 + 2) * (3 * t - 2 + 2) = 9 * (t * t) := by
            rw [this]
            calc 3 * t * (3 * t) = 3 * (t * (3 * t)) := by rw [Nat.mul_assoc]
              _ = 3 * (3 * (t * t)) := by rw [Nat.mul_left_comm t 3 t]
              _ = 9 * (t * t) := by rw [← Nat.mul_assoc]
          have hexp : (3 * t - 2 + 2) * (3 * t - 2 + 2) =
              (3 * t - 2) * (3 * t - 2) + 4 * (3 * t - 2) + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            omega
          omega
        have hstep2 : 9 * (t * (t - 1)) + 9 * t = 9 * (t * t) := by
          rw [← Nat.mul_add]
          congr 1
          calc t * (t - 1) + t = t * (t - 1) + t * 1 := by rw [Nat.mul_one]
            _ = t * (t - 1 + 1) := by rw [← Nat.mul_add]
            _ = t * t := by congr 1; omega
        rw [sq]
        omega
      rw [hsum]
      have hnt : t * (t - 1) ≤ n := by rw [hqt1] at hq_mul; exact hq_mul
      omega
    · have hq_le2 : q ≤ t - 2 := by omega
      have ht3 : 3 ≤ t := by
        by_contra hlt3
        have ht_le2 : t ≤ 2 := by omega
        have ht_ge1 : 1 ≤ t := ht_pos
        have h1 : t = 1 ∨ t = 2 := by omega
        rcases h1 with ht1 | ht2
        · have hn1 : n = 1 := by rw [ht1] at hsq; omega
          have : q = 1 := by dsimp [q]; rw [hn1, ht1]
          omega
        · have hle4 : n ≤ 4 := by rw [ht2] at hsq; omega
          have hgt1 : 1 < n := by rw [ht2] at hlt; omega
          have : q = 1 ∨ q = 2 := by dsimp [q]; rw [ht2]; omega
          omega
      have hsum : 2 * q + t ≤ 3 * t - 4 := by omega
      have hsq_mono : (2 * q + t) ^ 2 ≤ (3 * t - 4) ^ 2 := Nat.pow_le_pow_left hsum 2
      have hsq_exp : (3 * t - 4) ^ 2 ≤ 9 * ((t - 1) * (t - 1) + 1) := by
        have h1 : (3 * t - 4 + 4) * (3 * t - 4 + 4) = 9 * (t * t) := by
          have : 3 * t - 4 + 4 = 3 * t := by omega
          rw [this]
          calc 3 * t * (3 * t) = 3 * (t * (3 * t)) := by rw [Nat.mul_assoc]
            _ = 3 * (3 * (t * t)) := by rw [Nat.mul_left_comm t 3 t]
            _ = 9 * (t * t) := by rw [← Nat.mul_assoc]
        have h2 : (3 * t - 4 + 4) * (3 * t - 4 + 4) =
            (3 * t - 4) * (3 * t - 4) + 8 * (3 * t - 4) + 16 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have h3 : (t - 1 + 1) * (t - 1 + 1) = (t - 1) * (t - 1) + 2 * (t - 1) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have h4 : (t - 1 + 1) * (t - 1 + 1) = t * t := by
          have : t - 1 + 1 = t := by omega
          rw [this]
        rw [sq]
        omega
      omega

/-- Sharper threshold bound for `t = ceilSqrt (2 * n)`:
`2 * (n / ceilSqrt (2 * n)) + ceilSqrt (2 * n) ≤ 2 * ceilSqrt (2 * n)`. -/
theorem two_mul_div_add_sharp_le (n : Nat) :
    2 * (n / ceilSqrt (2 * n)) + ceilSqrt (2 * n) ≤ 2 * ceilSqrt (2 * n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · set t := ceilSqrt (2 * n)
    have ht_pos : 0 < t := ceilSqrt_pos (by omega)
    have hsq : 2 * n ≤ t * t := le_ceilSqrt_sq (2 * n)
    have hmul : (2 * (n / t)) * t ≤ t * t := by
      have h1 : (n / t) * t ≤ n := Nat.div_mul_le_self n t
      have h2 : (2 * (n / t)) * t = 2 * ((n / t) * t) := Nat.mul_assoc 2 (n / t) t
      omega
    have hle : 2 * (n / t) ≤ t := Nat.le_of_mul_le_mul_right hmul ht_pos
    omega

/-! ## Section 2: Parameterized Wigderson `3`-Coloring Algorithm -/

/-- Bundled output of a Wigderson coloring algorithm on `Fin n`: the vertex coloring, the
certified palette bound `numColors`, and the elementary adjacency-inspection count `steps`. -/
structure WigColoring (n : Nat) where
  -- Color assigned to each vertex.
  color : Fin n → Nat
  -- Upper bound on all colors assigned (`∀ u, color u < numColors`).
  numColors : Nat
  -- Number of elementary adjacency inspections performed.
  steps : Nat

/-- Search an active vertex set `S` for a vertex `v ∈ S` with induced degree `degOn G S v ≥ t`. -/
def findHighDegVertex {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (t : Nat) : Option (Fin n) :=
  (subsetEnum S).find? (fun v => decide (t ≤ degOn G S v))

/-- If `findHighDegVertex G S t = some v`, then `v ∈ S` and `t ≤ degOn G S v`. -/
theorem findHighDegVertex_some {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {t : Nat} {v : Fin n} (h : findHighDegVertex G S t = some v) :
    v ∈ S ∧ t ≤ degOn G S v := by
  unfold findHighDegVertex at h
  have hmem := (mem_subsetEnum_iff S v).mp (List.mem_of_find?_eq_some h)
  have hdeg : t ≤ degOn G S v := by simpa using List.find?_some h
  exact ⟨hmem, hdeg⟩

/-- If `findHighDegVertex G S t = none`, then every vertex in `S` has `degOn G S v < t`. -/
theorem findHighDegVertex_none {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {t : Nat} (h : findHighDegVertex G S t = none) :
    ∀ v ∈ S, degOn G S v < t := by
  intro v hv
  unfold findHighDegVertex at h
  have hbad := List.find?_eq_none.mp h v ((mem_subsetEnum_iff S v).mpr hv)
  simp only [decide_eq_true_eq, not_le] at hbad
  exact hbad

/-- Core peeling loop of Wigderson's `3`-coloring algorithm with threshold `t ≥ 1`.
While `S` has a vertex `v` with `degOn G S v ≥ t`, peels `N = nbhdOn G S v`, `2`-colors
`compressSubgraph G N` via `bipartiteTwoColor` (falling back to `greedyColor` only on
non-`3`-colorable inputs), and recurses on `S \ N` with disjoint fresh colors. Once every
vertex in `S` has degree `< t`, colors `compressSubgraph G S` with `greedyColor`. -/
def wigderson3ColorLoop {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) : WigColoring n :=
  match hfind : findHighDegVertex G S t with
  | none =>
    let H := compressSubgraph G S
    let g := greedyColor H
    let c := if S.card = 0 then 0 else maxDeg H + 1
    { color := liftColoring S g
      numColors := c
      steps := S.card * S.card + greedyColorSteps S.card }
  | some v =>
    let N := nbhdOn G S v
    let H_N := compressSubgraph G N
    let res2 := bipartiteTwoColorWithSteps H_N
    let g_N := match res2.1 with
      | .coloring f => f
      | .oddCycle _ => greedyColor H_N
    let c_N := match res2.1 with
      | .coloring _ => 2
      | .oddCycle _ => if N.card = 0 then 0 else maxDeg H_N + 1
    let rest := wigderson3ColorLoop G t ht (S \ N)
    { color := combineColorings N c_N (liftColoring N g_N) rest.color
      numColors := c_N + rest.numColors
      steps := S.card * S.card + res2.2 + rest.steps }
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- Parameterized Wigderson `3`-coloring algorithm with explicit degree threshold `t`. -/
def wigderson3ColorWithThreshold {n : Nat} (t : Nat) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : WigColoring n :=
  if ht : 1 ≤ t then
    wigderson3ColorLoop G t ht Finset.univ
  else
    { color := greedyColor G
      numColors := if n = 0 then 0 else maxDeg G + 1
      steps := greedyColorSteps n }

/-- **Wigderson's Canonical `3 ⌈√n⌉`-Coloring Algorithm (`wigderson3Color`):**
sets the neighborhood-peeling threshold to `t = ceilSqrt n` (`⌈√n⌉`). -/
def wigderson3Color {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : WigColoring n :=
  wigderson3ColorWithThreshold (ceilSqrt n) G

/-- **Wigderson's Sharper `2 ⌈√(2n)⌉`-Coloring Algorithm (`wigderson3ColorSharp`):**
sets the neighborhood-peeling threshold to `t = ceilSqrt (2 * n)` (`⌈√(2n)⌉`), tightening the
color bound from `3 ⌈√n⌉` to `2 ⌈√(2n)⌉ ≈ 2.828 √n`. -/
def wigderson3ColorSharp {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    WigColoring n :=
  wigderson3ColorWithThreshold (ceilSqrt (2 * n)) G

/-! ## Section 3: Exact Correctness, Color Bounds, & Polynomial Step Bound -/

/-- Unconditional soundness of `wigderson3ColorLoop`: for EVERY graph `G` (even non-`3`-colorable
ones), the output is a valid proper coloring on `S` using `< numColors` colors. -/
theorem wigderson3ColorLoop_isProper {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) :
    IsProperColoringOn G S (wigderson3ColorLoop G t ht S).numColors
      (wigderson3ColorLoop G t ht S).color := by
  unfold wigderson3ColorLoop
  cases hfind : findHighDegVertex G S t with
  | none =>
    dsimp only
    apply isProperColoring_compress_lift
    split_ifs with h0
    · constructor
      · intro i; exact absurd i.isLt (by omega)
      · intro i; exact absurd i.isLt (by omega)
    · exact greedyColor_uses_le_maxDeg_add_one (compressSubgraph G S)
  | some v =>
    dsimp only
    set N := nbhdOn G S v
    set H_N := compressSubgraph G N
    have hsub : N ⊆ S := nbhdOn_subset G S v
    have hunion : N ∪ (S \ N) = S := Finset.union_sdiff_of_subset hsub
    have hN_proper : IsProperColoringOn G N
        (match (bipartiteTwoColorWithSteps H_N).1 with
          | .coloring _ => 2
          | .oddCycle _ => if N.card = 0 then 0 else maxDeg H_N + 1)
        (liftColoring N (match (bipartiteTwoColorWithSteps H_N).1 with
          | .coloring f => f
          | .oddCycle _ => greedyColor H_N)) := by
      apply isProperColoring_compress_lift
      cases hres : (bipartiteTwoColorWithSteps H_N).1 with
      | coloring f =>
        exact (bipartiteTwoColor_correct H_N).1 f hres
      | oddCycle C =>
        split_ifs with h0
        · constructor
          · intro i; exact absurd i.isLt (by omega)
          · intro i; exact absurd i.isLt (by omega)
        · exact greedyColor_uses_le_maxDeg_add_one H_N
    have hrest := wigderson3ColorLoop_isProper G t ht (S \ N)
    have hcomb := isProperColoringOn_combine (Nat.le_refl _) hN_proper hrest
    rwa [hunion] at hcomb
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- Exact color-count bound on `wigderson3ColorLoop`: for every `3`-colorable subset `S` and any
threshold `t ≥ 1`, `numColors ≤ 2 * (S.card / t) + t`. -/
theorem wigderson3ColorLoop_numColors_le {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) (h3 : IsKColorableOn G S 3) :
    (wigderson3ColorLoop G t ht S).numColors ≤ 2 * (S.card / t) + t := by
  unfold wigderson3ColorLoop
  cases hfind : findHighDegVertex G S t with
  | none =>
    dsimp only
    split_ifs with h0
    · omega
    · have hlt := findHighDegVertex_none hfind
      have hmax : maxDeg (compressSubgraph G S) ≤ t - 1 :=
        maxDeg_compressSubgraph_le G S (fun v hv => Nat.le_sub_one_of_lt (hlt v hv))
      omega
  | some v =>
    dsimp only
    obtain ⟨hvS, hdeg⟩ := findHighDegVertex_some hfind
    set N := nbhdOn G S v
    set H_N := compressSubgraph G N
    have hsub : N ⊆ S := nbhdOn_subset G S v
    have h2 : IsKColorable H_N 2 := compressNbhdOn_isKMinusOneColorable hvS h3
    have hcN : (match (bipartiteTwoColorWithSteps H_N).1 with
        | .coloring _ => 2
        | .oddCycle _ => if N.card = 0 then 0 else maxDeg H_N + 1) = 2 := by
      cases hres : (bipartiteTwoColorWithSteps H_N).1 with
      | coloring _ => rfl
      | oddCycle C => exact absurd h2 ((bipartiteTwoColor_correct H_N).2 C hres).2
    rw [hcN]
    have h3_rest : IsKColorableOn G (S \ N) 3 := isKColorableOn_subset Finset.sdiff_subset h3
    have hih := wigderson3ColorLoop_numColors_le t ht (S \ N) h3_rest
    have hcard_sdiff : (S \ N).card = S.card - N.card := Finset.card_sdiff_of_subset hsub
    have hN_le : N.card ≤ S.card := Finset.card_le_card hsub
    have hdiv_step : (S \ N).card / t + 1 ≤ S.card / t := by
      rw [hcard_sdiff]
      have hsub_le : S.card - N.card ≤ S.card - t := Nat.sub_le_sub_left hdeg S.card
      have hdiv_le : (S.card - N.card) / t ≤ (S.card - t) / t := Nat.div_le_div_right hsub_le
      have hdiv_sub : (S.card - t) / t + 1 = S.card / t := by
        have ht_le_S : t ≤ S.card := Nat.le_trans hdeg hN_le
        have heq : S.card = (S.card - t) + t := (Nat.sub_add_cancel ht_le_S).symm
        conv_rhs => rw [heq]
        rw [Nat.add_div_right _ (by omega : 0 < t)]
      omega
    omega
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- Cube superadditivity `a^3 + b^3 ≤ (a + b)^3` for natural numbers. -/
theorem cube_add_le_add_cube (a b : Nat) : a * a * a + b * b * b ≤ (a + b) * (a + b) * (a + b) := by
  have hsq : a * a + b * b ≤ (a + b) * (a + b) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  calc a * a * a + b * b * b
      ≤ a * a * (a + b) + b * b * (a + b) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right a b))
          (Nat.mul_le_mul_left _ (Nat.le_add_left b a))
    _ = (a * a + b * b) * (a + b) := (Nat.add_mul (a * a) (b * b) (a + b)).symm
    _ ≤ (a + b) * (a + b) * (a + b) := Nat.mul_le_mul_right (a + b) hsq

/-- Elementary adjacency-inspection step bound on `wigderson3ColorLoop`:
`steps ≤ (S.card / t + 2) * S.card^2 + 2 * S.card^3`. -/
theorem wigderson3ColorLoop_steps_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) :
    (wigderson3ColorLoop G t ht S).steps ≤
      (S.card / t + 2) * (S.card * S.card) + 2 * (S.card * S.card * S.card) := by
  unfold wigderson3ColorLoop
  cases hfind : findHighDegVertex G S t with
  | none =>
    dsimp only
    have hg : greedyColorSteps S.card ≤ S.card * S.card := greedyColorSteps_le S.card
    have h2 : 2 * (S.card * S.card) ≤ (S.card / t + 2) * (S.card * S.card) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left 2 (S.card / t))
    have h2mul : 2 * (S.card * S.card) = S.card * S.card + S.card * S.card := Nat.two_mul _
    omega
  | some v =>
    dsimp only
    obtain ⟨_, hdeg⟩ := findHighDegVertex_some hfind
    set N := nbhdOn G S v
    set H_N := compressSubgraph G N
    have hsub : N ⊆ S := nbhdOn_subset G S v
    have hcard_sdiff : (S \ N).card = S.card - N.card := Finset.card_sdiff_of_subset hsub
    have hN_le : N.card ≤ S.card := Finset.card_le_card hsub
    have hsum_card : N.card + (S \ N).card = S.card := by omega
    have hbfs : (bipartiteTwoColorWithSteps H_N).2 ≤ 2 * N.card * N.card * N.card :=
      bipartiteTwoColorSteps_le H_N
    have hih := wigderson3ColorLoop_steps_le G t ht (S \ N)
    have hdiv_step : (S \ N).card / t + 1 ≤ S.card / t := by
      rw [hcard_sdiff]
      have hsub_le : S.card - N.card ≤ S.card - t := Nat.sub_le_sub_left hdeg S.card
      have hdiv_le : (S.card - N.card) / t ≤ (S.card - t) / t := Nat.div_le_div_right hsub_le
      have hdiv_sub : (S.card - t) / t + 1 = S.card / t := by
        have ht_le_S : t ≤ S.card := Nat.le_trans hdeg hN_le
        have heq : S.card = (S.card - t) + t := (Nat.sub_add_cancel ht_le_S).symm
        conv_rhs => rw [heq]
        rw [Nat.add_div_right _ (by omega : 0 < t)]
      omega
    have hsq_le : (S \ N).card * (S \ N).card ≤ S.card * S.card :=
      Nat.mul_le_mul (by omega) (by omega)
    have hscan : S.card * S.card + ((S \ N).card / t + 2) * ((S \ N).card * (S \ N).card) ≤
        (S.card / t + 2) * (S.card * S.card) := by
      calc S.card * S.card + ((S \ N).card / t + 2) * ((S \ N).card * (S \ N).card)
          ≤ S.card * S.card + ((S \ N).card / t + 2) * (S.card * S.card) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hsq_le) _
        _ = (((S \ N).card / t + 2) + 1) * (S.card * S.card) := by
            rw [Nat.add_comm (S.card * S.card)]
            exact (Nat.succ_mul ((S \ N).card / t + 2) (S.card * S.card)).symm
        _ ≤ (S.card / t + 2) * (S.card * S.card) :=
            Nat.mul_le_mul_right _ (by omega)
    have hcube : 2 * N.card * N.card * N.card +
        2 * ((S \ N).card * (S \ N).card * (S \ N).card) ≤
        2 * (S.card * S.card * S.card) := by
      have hc := cube_add_le_add_cube N.card (S \ N).card
      rw [hsum_card] at hc
      have hmul2 : 2 * N.card * N.card * N.card = 2 * (N.card * N.card * N.card) := by
        rw [Nat.mul_assoc 2 N.card N.card, Nat.mul_assoc 2 (N.card * N.card) N.card]
      rw [hmul2, ← Nat.mul_add]
      exact Nat.mul_le_mul_left 2 hc
    show S.card * S.card + (bipartiteTwoColorWithSteps H_N).2 +
        (wigderson3ColorLoop G t ht (S \ N)).steps ≤
      (S.card / t + 2) * (S.card * S.card) + 2 * (S.card * S.card * S.card)
    omega
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- **Exact Correctness (`wigderson3ColorWithThreshold_isProper`):**
for every threshold `t` and every graph `G`, `wigderson3ColorWithThreshold t G` outputs a valid
proper coloring. -/
theorem wigderson3ColorWithThreshold_isProper {n : Nat} (t : Nat) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsProperColoring G (wigderson3ColorWithThreshold t G).numColors
      (wigderson3ColorWithThreshold t G).color := by
  unfold wigderson3ColorWithThreshold
  by_cases ht : 1 ≤ t
  · simp only [ht, ↓reduceDIte]
    exact isProperColoringOn_univ_iff.mp (wigderson3ColorLoop_isProper G t ht Finset.univ)
  · simp only [ht, ↓reduceDIte]
    by_cases h0 : n = 0
    · subst h0; simp only [↓reduceIte]; exact greedyColor_zero_verts G
    · simp only [h0, ↓reduceIte]; exact greedyColor_uses_le_maxDeg_add_one G

/-- **Parameterized Color Bound (`wigderson3ColorWithThreshold_numColors_le`):**
for every `3`-colorable `n`-vertex graph `G` and every threshold `t ≥ 1`,
`wigderson3ColorWithThreshold t G` uses at most `2 * (n / t) + t` colors. -/
theorem wigderson3ColorWithThreshold_numColors_le {n : Nat} (t : Nat) (ht : 1 ≤ t)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h3 : IsKColorable G 3) :
    (wigderson3ColorWithThreshold t G).numColors ≤ 2 * (n / t) + t := by
  unfold wigderson3ColorWithThreshold
  simp only [ht, ↓reduceDIte]
  have h := wigderson3ColorLoop_numColors_le t ht Finset.univ (isKColorableOn_univ_iff.mpr h3)
  simpa [Finset.card_univ, Fintype.card_fin] using h

/-- **Exact Correctness (`wigderson3Color_isProper`):**
for every `n`-vertex graph `G` (in particular every `3`-colorable graph), `wigderson3Color G`
outputs a valid proper coloring of `G`. -/
theorem wigderson3Color_isProper {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsProperColoring G (wigderson3Color G).numColors (wigderson3Color G).color :=
  wigderson3ColorWithThreshold_isProper (ceilSqrt n) G

/-- **Exact `3 ⌈√n⌉` Color Bound (`wigderson3Color_numColors_le`):**
for every `3`-colorable `n`-vertex graph `G`, `wigderson3Color G` uses at most
`2 * (n / ceilSqrt n) + ceilSqrt n ≤ 3 * ceilSqrt n` colors. -/
theorem wigderson3Color_numColors_le {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h3 : IsKColorable G 3) :
    (wigderson3Color G).numColors ≤ 2 * (n / ceilSqrt n) + ceilSqrt n ∧
    (wigderson3Color G).numColors ≤ 3 * ceilSqrt n := by
  by_cases hn : n = 0
  · subst hn
    unfold wigderson3Color wigderson3ColorWithThreshold
    simp
  · have ht : 1 ≤ ceilSqrt n := ceilSqrt_pos (by omega)
    have h1 := wigderson3ColorWithThreshold_numColors_le (ceilSqrt n) ht h3
    exact ⟨h1, Nat.le_trans h1 (two_mul_div_add_ceilSqrt_le n)⟩

/-- **Exact Non-Ceiling Square Bound (`wigderson3Color_numColors_sq_le`):**
for every `3`-colorable `n`-vertex graph `G` (`n ≥ 1`), `(wigderson3Color G).numColors ^ 2 ≤ 9 * n`
(i.e. `numColors ≤ 3 √n` with zero additive slack). -/
theorem wigderson3Color_numColors_sq_le {n : Nat} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (h3 : IsKColorable G 3) :
    (wigderson3Color G).numColors ^ 2 ≤ 9 * n := by
  have h1 := (wigderson3Color_numColors_le h3).1
  exact Nat.le_trans (Nat.pow_le_pow_left h1 2) (two_mul_div_add_ceilSqrt_sq_le hn)

/-- **Sharper `2 ⌈√(2n)⌉` Correctness & Color Bound (`wigderson3ColorSharp_spec`):**
with threshold `t = ceilSqrt (2 * n)`, `wigderson3ColorSharp G` produces a proper coloring using
at most `2 * ceilSqrt (2 * n) ≤ 2 * Nat.sqrt (2 * n) + 2` colors (`≈ 2√(2n)`). -/
theorem wigderson3ColorSharp_spec {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h3 : IsKColorable G 3) :
    IsProperColoring G (wigderson3ColorSharp G).numColors (wigderson3ColorSharp G).color ∧
    (wigderson3ColorSharp G).numColors ≤ 2 * ceilSqrt (2 * n) ∧
    (wigderson3ColorSharp G).numColors ≤ 2 * Nat.sqrt (2 * n) + 2 := by
  refine ⟨wigderson3ColorWithThreshold_isProper (ceilSqrt (2 * n)) G, ?_, ?_⟩
  · by_cases hn : n = 0
    · subst hn
      unfold wigderson3ColorSharp wigderson3ColorWithThreshold
      simp
    · have ht : 1 ≤ ceilSqrt (2 * n) := ceilSqrt_pos (by omega)
      have h1 := wigderson3ColorWithThreshold_numColors_le (ceilSqrt (2 * n)) ht h3
      exact Nat.le_trans h1 (two_mul_div_add_sharp_le n)
  · by_cases hn : n = 0
    · subst hn
      unfold wigderson3ColorSharp wigderson3ColorWithThreshold
      simp
    · have ht : 1 ≤ ceilSqrt (2 * n) := ceilSqrt_pos (by omega)
      have h1 := wigderson3ColorWithThreshold_numColors_le (ceilSqrt (2 * n)) ht h3
      have h2 := Nat.le_trans h1 (two_mul_div_add_sharp_le n)
      have h3' := ceilSqrt_le_sqrt_add_one (2 * n)
      dsimp only [wigderson3ColorSharp]
      omega

/-- **Explicit Polynomial Step Bound (`wigderson3Color_steps_le`):**
`wigderson3Color G` performs at most `(ceilSqrt n + 2) * n^2 + 2 * n^3` (hence `≤ 5 * n^3`)
elementary adjacency inspections. -/
theorem wigderson3Color_steps_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (wigderson3Color G).steps ≤ (ceilSqrt n + 2) * (n * n) + 2 * (n * n * n) ∧
    (wigderson3Color G).steps ≤ 5 * (n * n * n) := by
  by_cases hn : n = 0
  · subst hn
    unfold wigderson3Color wigderson3ColorWithThreshold
    simp [greedyColorSteps]
  · have hnpos : 1 ≤ n := by omega
    have ht : 1 ≤ ceilSqrt n := ceilSqrt_pos hnpos
    have h1 : (wigderson3Color G).steps ≤
        (n / ceilSqrt n + 2) * (n * n) + 2 * (n * n * n) := by
      unfold wigderson3Color wigderson3ColorWithThreshold
      simp only [ht, ↓reduceDIte]
      simpa [Finset.card_univ, Fintype.card_fin] using
        wigderson3ColorLoop_steps_le G (ceilSqrt n) ht Finset.univ
    have hdiv : n / ceilSqrt n ≤ ceilSqrt n := div_ceilSqrt_le_ceilSqrt n
    have htight : (wigderson3Color G).steps ≤ (ceilSqrt n + 2) * (n * n) + 2 * (n * n * n) := by
      have hmul : (n / ceilSqrt n + 2) * (n * n) ≤ (ceilSqrt n + 2) * (n * n) :=
        Nat.mul_le_mul_right (n * n) (by omega)
      omega
    have hle_n : ceilSqrt n ≤ n := ceilSqrt_le_self n
    have hnn_le : n * n ≤ n * n * n := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left (n * n) hnpos
    have hcubic : (ceilSqrt n + 2) * (n * n) ≤ 3 * (n * n * n) := by
      calc (ceilSqrt n + 2) * (n * n)
          ≤ (n + 2) * (n * n) := Nat.mul_le_mul_right _ (by omega)
        _ = n * (n * n) + 2 * (n * n) := Nat.add_mul n 2 (n * n)
        _ = n * n * n + 2 * (n * n) := by rw [Nat.mul_assoc]
        _ ≤ n * n * n + 2 * (n * n * n) := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hnn_le) _
        _ = 3 * (n * n * n) := by omega
    exact ⟨htight, by omega⟩

/-- **Structural Lower-Bound Lemma for Phase-1 Peeling (`wigderson3ColorLoop_peels_blocks`):**
if a `3`-colorable graph `G` contains a family of pairwise disjoint isolated components
`B_i` (`i ∈ idx`), each nonempty and having every vertex of internal degree `≥ t`, then
`wigderson3ColorLoop G t ht S` uses at least `2 * (# intact blocks B_i ⊆ S)` colors. -/
theorem wigderson3ColorLoop_peels_blocks {n m : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) (h3 : IsKColorableOn G S 3)
    (B : Fin m → Finset (Fin n))
    (hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j))
    (hisol : ∀ i : Fin m, ∀ u ∈ B i, ∀ v : Fin n, G.Adj u v → v ∈ B i)
    (hnonempty : ∀ i : Fin m, (B i).Nonempty)
    (hdeg : ∀ i : Fin m, ∀ u ∈ B i, t ≤ degOn G (B i) u) :
    2 * (Finset.univ.filter (fun i : Fin m => B i ⊆ S)).card ≤
      (wigderson3ColorLoop G t ht S).numColors := by
  unfold wigderson3ColorLoop
  cases hfind : findHighDegVertex G S t with
  | none =>
    have hlt := findHighDegVertex_none hfind
    have hempty : Finset.univ.filter (fun i : Fin m => B i ⊆ S) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hsub
      rcases hnonempty i with ⟨u, hu⟩
      have hdu1 : t ≤ degOn G (B i) u := hdeg i u hu
      have hdu2 : degOn G (B i) u ≤ degOn G S u := by
        dsimp [degOn]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      have hdu3 : degOn G S u < t := hlt u (hsub hu)
      omega
    rw [hempty, Finset.card_empty]
    omega
  | some v =>
    dsimp only
    obtain ⟨hvS, hdegv⟩ := findHighDegVertex_some hfind
    set N := nbhdOn G S v
    set H_N := compressSubgraph G N
    have hsubN : N ⊆ S := nbhdOn_subset G S v
    have h2 : IsKColorable H_N 2 := compressNbhdOn_isKMinusOneColorable hvS h3
    have hcN : (match (bipartiteTwoColorWithSteps H_N).1 with
        | .coloring _ => 2
        | .oddCycle _ => if N.card = 0 then 0 else maxDeg H_N + 1) = 2 := by
      cases hres : (bipartiteTwoColorWithSteps H_N).1 with
      | coloring _ => rfl
      | oddCycle C => exact absurd h2 ((bipartiteTwoColor_correct H_N).2 C hres).2
    rw [hcN]
    have h3_rest : IsKColorableOn G (S \ N) 3 := isKColorableOn_subset Finset.sdiff_subset h3
    have hih := wigderson3ColorLoop_peels_blocks t ht (S \ N) h3_rest B hdisj hisol hnonempty hdeg
    -- Every intact block B i not containing v remains intact in S \ N!
    have hcard_drop : (Finset.univ.filter (fun i : Fin m => B i ⊆ S)).card ≤
        (Finset.univ.filter (fun i : Fin m => B i ⊆ S \ N)).card + 1 := by
      set A := Finset.univ.filter (fun i : Fin m => B i ⊆ S)
      set A' := Finset.univ.filter (fun i : Fin m => B i ⊆ S \ N)
      by_cases hex : ∃ i₀ : Fin m, v ∈ B i₀
      · rcases hex with ⟨i₀, hi₀⟩
        have hsubA : A ⊆ insert i₀ A' := by
          intro i hi
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases hii₀ : i = i₀
          · subst hii₀; exact Finset.mem_insert_self i _
          · apply Finset.mem_insert_of_mem
            simp only [A', Finset.mem_filter, Finset.mem_univ, true_and]
            intro u hu
            refine Finset.mem_sdiff.mpr ⟨hi hu, ?_⟩
            intro huN
            have hadj : G.Adj v u := ((mem_nbhdOn_iff G S v u).mp huN).2
            have hu_in_i₀ : u ∈ B i₀ := hisol i₀ v hi₀ u hadj
            exact Finset.disjoint_left.mp (hdisj i i₀ hii₀) hu hu_in_i₀
        have hc := Finset.card_le_card hsubA
        have hins := Finset.card_insert_le i₀ A'
        omega
      · push Not at hex
        have hsubA : A ⊆ A' := by
          intro i hi
          simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          intro u hu
          refine Finset.mem_sdiff.mpr ⟨hi hu, ?_⟩
          intro huN
          have hadj : G.Adj v u := ((mem_nbhdOn_iff G S v u).mp huN).2
          have hv_in_i : v ∈ B i := hisol i u hu v (G.symm.symm _ _ hadj)
          exact hex i hv_in_i
        have hc := Finset.card_le_card hsubA
        omega
    omega
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

end PNP.Wig83
