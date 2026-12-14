/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS86Chan96OutputSensitiveHullCore
import PNP.AKS83LogDepthSortingTheorem
import PNP.FRT12YannakakisAndRegularFoldCore
import PNP.FRT12GenericPolygonTranscendenceCore
import PNP.FRT12GridPolygonRoundingTheorem

/-!
# Extended Formulations for Polygons — Complete Paper Atlas (FRT12)

This atlas module unifies the complete `0`-black-box, `0`-`MeasureTheory` formalization of
Samuel Fiorini, Thomas Rothvoß, and Hans Raj Tiwary, *Extended Formulations for Polygons*,
*Discrete & Computational Geometry* 48(3):658–668 (2012),
`https://doi.org/10.1007/s00454-012-9421-9` (`https://arxiv.org/abs/1107.0371`), with **zero**
direct `Mathlib.*` imports.

## Anchors & Bridges
- **`PNP.KS86Chan96OutputSensitiveHullCore`**: supplies planar orientation (`direction`),
  `CyclicConvex` polygons, and cyclic vertex/edge geometry bridged directly to `PolytopeRep`,
  the universal `Ω(log n)` face-counting bound, regular `n`-gons, generic `n`-gons, and
  parabola grid `n`-gons.
- **`PNP.AKS83LogDepthSortingTheorem`**: supplies `CompNet`, `IsSortingNet`, the concrete
  small networks `sortNet4` / `sortNet8`, and the `O(n log n)` sorting network `aksNet`
  (`aksNet_two_mul_size_le`), yielding the paper's true `O(n log n)` permutahedron upper bound
  `xc(Π_n) ≤ aksDepthConst * n * (Nat.log 2 n + 1)`.

## Complete Paper Coverage
1. **Section 1 & Theorem 1 (Yannakakis's Factorization Theorem):**
   - `frt12_thm1_yannakakis`: unconditional `xc(P) = rank_+(S(P))` via zero-column pruning and
     the `0`-`MeasureTheory` Affine Farkas Lemma.
   - `frt12_sec1_polygon_xc_ge_log_faces`: universal face-counting lower bound
     `2 * n + 2 ≤ 2 ^ xc(P)` and `Real.logb 2 (2 * n + 2) ≤ (xc P : ℝ)`.
2. **Section 2 & Theorem 2 (Regular `n`-gons via Reflection Relations):**
   - `frt12_thm2_regular_polygon_xc`: `xc(P_n) ≤ 2 * Nat.clog 2 n` for all `n ≥ 3`, sharpened to
     `2 * Nat.clog 2 n - 1` whenever `n ≤ 3 * 2 ^ (Nat.clog 2 n - 2)`.
   - Concrete witnesses and controls: Figure 1 regular octagon `xc(P_8) ≤ 6`, regular triangle
     unpruned-column unbounded ray & sharp `xc(P_3) ≤ 3`, and floor-vs-ceiling schedule control.
3. **Section 3 (Permutahedron `Π_n` via Sorting Networks):**
   - `frt12_sec3_permutahedron_sorting_net_xc`: `xc(Π_n) ≤ 2 * N.size` for any sorting network `N`.
   - `frt12_sec3_permutahedron_aks_xc`: `xc(Π_n) ≤ aksDepthConst * n * (Nat.log 2 n + 1)`.
   - `frt12_sec3_permutahedron_n4_n8_witnesses`: `xc(Π_4) ≤ 10` and `xc(Π_8) ≤ 38`.
4. **Section 4 & Theorem 3 (Generic Polygons via Transcendence Degree):**
   - `frt12_thm3_generic_polygon_xc_ge_sqrt_2n`: `2 * n ≤ xc(P)^2` and `√(2n) ≤ xc(P)` for every
     generic convex `n`-gon (`0`-`MeasureTheory` `TranscendenceBasis`).
   - `exists_generic_convex_ngon`: unconditional existence of generic convex `n`-gons for all `n ≥ 3`.
5. **Section 5 (Lemmas 4–5, Claims 6–7, and Theorem 8):**
   - `frt12_lemma4_rothvoss_normalization`: `max ‖T‖_∞ ‖U‖_∞ ≤ √(‖S‖_∞)` for normalized pairs.
   - `exists_max_det_row_basis`: `0`-`MeasureTheory` global maximum-determinant Cramer row basis.
   - `frt12_lemma5_rounding`: integral polytope rounding (`X = Y`) via Claims 6 and 7.
   - `parabolaPolytopeRep_sharp_bounds`, `parabolaPolytopeRep_recover_subset`, and
     `frt12_e2_interior_lattice_point_witness`: sharp `4 n^2` bounds, exact parabola locus
     recovery, and the `(2, 5) ∈ (conv(V) ∩ ℤ^2) \ V` witness.
   - `frt12_thm8_grid_polygon_xc_lower_bound`: for every `n ≥ 3`, an `n`-gon on `[2n] × [4n^2]`
     with `n ≤ 27 * (Nat.log 2 n + 1) * xc(P)^2` and `(1/9) * √(n / log n) ≤ xc(P)`.
-/

set_option autoImplicit false

namespace PNP.FRT12PolygonEFAtlas

open PNP.KS86Chan96OutputSensitiveHullCore
open PNP.AKS83ComparatorAndHalverCore
open PNP.AKS83LogDepthSortingTheorem
open PNP.FRT12YannakakisAndRegularFoldCore
open PNP.FRT12GenericPolygonTranscendenceCore
open PNP.FRT12GridPolygonRoundingTheorem

/-! ## Section 1: Cross-Anchor Bridges (`KS86Chan96` & `AKS83`) -/

/-- **Bridge to `KS86Chan96OutputSensitiveHullCore`:** Every `CyclicConvex` planar `n`-gon (`n ≥ 3`)
converts to a tight `PolytopeRep 2 n 0 n` satisfying both Yannakakis's factorization equality
`xc(P) = rank_+(S(P))` and the universal face-counting lower bound `2 * n + 2 ≤ 2 ^ xc(P)`. -/
theorem frt12_bridge_ks86_cyclicConvex_polygon (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]) :
    let P := cyclicConvexToPolytopeRep v hm hcv hs hdir
    xc P = nonnegRank (slackMatrix P) (slackMatrix_nonneg P) ∧
    2 * v.size + 2 ≤ 2 ^ xc P ∧
    Real.logb 2 (2 * (v.size : ℝ) + 2) ≤ (xc P : ℝ) := by
  intro P
  have hy := frt12_thm1_yannakakis P
  have hl := frt12_sec1_polygon_xc_ge_log_faces v hm hcv hs hdir
  exact ⟨hy, hl.2.1, hl.2.2⟩

/-- **Bridge to `AKS83LogDepthSortingTheorem`:** Combines the parametric comparator-network
reflection construction (`xc(Π_n) ≤ 2 * N.size`), the `O(n log n)` AKS sorting network
(`xc(Π_n) ≤ aksDepthConst * n * (Nat.log 2 n + 1)`), and the concrete `sortNet4` / `sortNet8`
witnesses (`xc(Π_4) ≤ 10`, `xc(Π_8) ≤ 38`). -/
theorem frt12_bridge_aks83_permutahedron_sorting_net :
    (∀ (n : ℕ) (hn : 2 ≤ n) (N : CompNet n), IsSortingNet N →
      HasNonnegRankLe (slackMatrix (permutahedronRep n hn)) (2 * N.size) ∧
      xc (permutahedronRep n hn) ≤ 2 * N.size) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      xc (permutahedronRep n hn) ≤ aksDepthConst * n * (Nat.log 2 n + 1)) ∧
    (xc (permutahedronRep 4 (by omega)) ≤ 10 ∧ xc (permutahedronRep 8 (by omega)) ≤ 38) :=
  ⟨fun n hn N hsort => frt12_sec3_permutahedron_sorting_net_xc n hn N hsort,
   fun n hn => frt12_sec3_permutahedron_aks_xc n hn,
   frt12_sec3_permutahedron_n4_n8_witnesses⟩

/-! ## Section 2: Regular Polygons, Sharpness & Folding Controls -/

/-- **Regular `n`-gon Upper Bound & Sharpness Controls:** Packages Theorem 2 (`2 ⌈log₂ n⌉` and
`2 ⌈log₂ n⌉ - 1` sharpening), the Figure 1 regular octagon witness (`xc(P_8) ≤ 6`), the regular
triangle zero-column unbounded ray & sharp `xc(P_3) ≤ 3` witness, and the floor-vs-ceiling
schedule control (`foldSchedule 2 1 = 1` vs ceiling fixed point `2`). -/
theorem frt12_regular_polygon_and_fold_controls :
    (∀ (n : ℕ) (hn : 3 ≤ n),
      xc (regPolytopeRep n hn) ≤ 2 * Nat.clog 2 n ∧
      (n ≤ 3 * 2 ^ (Nat.clog 2 n - 2) → xc (regPolytopeRep n hn) ≤ 2 * Nat.clog 2 n - 1)) ∧
    xc (regPolytopeRep 8 (by omega)) ≤ 6 ∧
    (let P := regPolytopeRep 3 (by omega)
     let F := regPolyNonnegFactorization 3 (by omega)
     let col2 : Fin (2 * Nat.clog 2 3) := ⟨2, by decide⟩
     (∀ i : Fin 3, F.T i col2 = 0) ∧
     (∃ y₀ : Fin (2 * Nat.clog 2 3) → ℝ, ∀ t : ℝ, 0 ≤ t →
       let y := fun l => y₀ l + if l = col2 then t else 0
       (∀ l, 0 ≤ y l) ∧ (∀ i : Fin 3, P.A i ⬝ᵥ P.verts 0 + F.T i ⬝ᵥ y = P.b i)) ∧
     xc P ≤ 3) ∧
    (foldSchedule 2 1 = 1 ∧ (2 + 1 + 1) / 2 = 2) :=
  ⟨fun n hn => frt12_thm2_regular_polygon_xc n hn,
   frt12_fig1_octagon_xc_le_6,
   frt12_e1_triangle_unpruned_unbounded_and_sharp,
   frt12_e4_floor_vs_ceil_control⟩

/-! ## Section 3: Generic Polygon `√(2n)` Bundle & Existence -/

/-- **Generic Polygon Bundle (FRT12 Section 4, Theorem 3):** Combines unconditional existence of
generic convex `n`-gons (`exists_generic_convex_ngon`) with Theorem 3's `√(2n)` lower bound
(`2 * n ≤ xc(P)^2` and `Real.sqrt (2 * n) ≤ (xc P : ℝ)`). -/
theorem frt12_generic_polygon_transcendence_bundle :
    (∀ (n : ℕ), 3 ≤ n → ∃ v : Array (ℝ × ℝ), v.size = n ∧ IsGenericPolygon v) ∧
    (∀ (v : Array (ℝ × ℝ)) (hgen : IsGenericPolygon v)
      {s : ℝ} (hs : s = 1 ∨ s = -1)
      (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]),
      let P := cyclicConvexToPolytopeRep v hgen.1 hgen.2.1.1 hs hdir
      2 * v.size ≤ xc P ^ 2 ∧ Real.sqrt (2 * (v.size : ℝ)) ≤ (xc P : ℝ)) := by
  refine ⟨fun n hn => exists_generic_convex_ngon n hn, fun v hgen s hs hdir => ?_⟩
  have h := frt12_thm3_generic_polygon_xc_ge_sqrt_2n v hgen hs hdir
  exact ⟨h.2.1, h.2.2⟩

/-- **Corollarial Existence of `√(2n)`-Hard Convex `n`-gons:** For every `n ≥ 3`, there exists a
`CyclicConvex` planar `n`-gon `v` (`v.size = n`) whose polytope `P` satisfies `2 * n ≤ xc(P)^2`
and `Real.sqrt (2 * n) ≤ (xc P : ℝ)`. -/
theorem frt12_exists_sqrt_2n_hard_polygon (n : ℕ) (hn : 3 ≤ n) :
    ∃ (v : Array (ℝ × ℝ)) (hv : v.size = n) (hgen : IsGenericPolygon v)
      (s : ℝ) (hs : s = 1 ∨ s = -1)
      (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]),
      let P := cyclicConvexToPolytopeRep v hgen.1 hgen.2.1.1 hs hdir
      2 * n ≤ xc P ^ 2 ∧ Real.sqrt (2 * (n : ℝ)) ≤ (xc P : ℝ) := by
  obtain ⟨v, hv, hgen⟩ := exists_generic_convex_ngon n hn
  obtain ⟨_, s, hs, hdir⟩ := hgen.2.1
  have h := frt12_thm3_generic_polygon_xc_ge_sqrt_2n v hgen hs hdir
  refine ⟨v, hv, hgen, s, hs, hdir, ?_, ?_⟩
  · rw [← hv]; exact h.2.1
  · rw [← hv]; exact h.2.2

/-! ## Section 4: Rounding Lemma, Parabola Controls & Theorem 8 Bundle -/

/-- **Grid Polygon Rounding & Theorem 8 Bundle (FRT12 Section 5):** Packages Rothvoß normalization
(Lemma 4), the `0`-`MeasureTheory` global maximum-determinant Cramer row-basis lemma, the
rounding lemma (Lemma 5), the interior lattice point negative-control witness `(2, 5)`, and
Theorem 8's explicit `Ω(√(n / log n))` lower bound on `[2n] × [4n^2]`. -/
theorem frt12_grid_polygon_rounding_and_thm8_bundle :
    (∀ {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (F : NonnegFactorization S r),
      IsNormalizedFactorization F →
      max (matInfNorm F.T) (matInfNorm F.U) ≤ Real.sqrt (matInfNorm S)) ∧
    (∀ {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ),
      ∃ (k : ℕ) (I : Fin k → Fin m) (J : Fin k → Fin N),
        k ≤ N ∧ k ≤ m ∧ (M.submatrix I J).det ≠ 0 ∧
        ∀ ℓ : Fin m, ∃ lam : Fin k → ℝ,
          (∀ a : Fin k, |lam a| ≤ 1) ∧ M ℓ = ∑ a : Fin k, lam a • M (I a)) ∧
    (∀ {d m n r Δ : ℕ}, 1 ≤ r → 1 ≤ Δ →
      ∀ (P : PolytopeRep d m 0 n) (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ),
        (∀ i c, P.A i c = (A_int i c : ℝ)) → (∀ i, P.b i = (b_int i : ℝ)) →
        (∀ i c, |A_int i c| ≤ (Δ : ℤ)) → (∀ i, |b_int i| ≤ (Δ : ℤ)) →
        (∀ i j, slackMatrix P i j ≤ (Δ : ℝ) ^ 2) → HasXcLe P.set r →
        ∃ code : RoundedExtensionCode d r Δ, polytopeLatticeSet P = roundedLatticeSet code) ∧
    (let xs : Fin 3 → ℕ := ![1, 3, 4]
     have hmono : StrictMono xs := by
       intro a b hab
       fin_cases a <;> fin_cases b <;> simp_all [xs]
     let P := parabolaPolytopeRep (le_refl 3) hmono
     (![(2 : ℤ), 5] : Fin 2 → ℤ) ∈ polytopeLatticeSet P ∧
     (∀ j : Fin 3, (![(2 : ℤ), 5] : Fin 2 → ℤ) ≠ ![(xs j : ℤ), ((xs j ^ 2 : ℕ) : ℤ)]) ∧
     (5 : ℤ) ≠ (2 : ℤ) ^ 2) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (xs : Fin n → ℕ) (hmono : StrictMono xs),
        (∀ j : Fin n, 1 ≤ xs j ∧ xs j ≤ 2 * n) ∧
        let P := parabolaPolytopeRep hn hmono
        n ≤ 27 * (Nat.log 2 n + 1) * (xc P) ^ 2 ∧
        (1 / 9 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (xc P : ℝ)) :=
  ⟨fun F hnorm => (frt12_lemma4_rothvoss_normalization F hnorm).1,
   fun M => exists_max_det_row_basis M,
   fun hr hΔ P A_int b_int hA hb hAbd hbBd hSbd hxc =>
     frt12_lemma5_rounding hr hΔ P A_int b_int hA hb hAbd hbBd hSbd hxc,
   frt12_e2_interior_lattice_point_witness,
   fun n hn => frt12_thm8_grid_polygon_xc_lower_bound n hn⟩

/-! ## Section 5: Master Unified FRT12 Atlas Theorem -/

/-- **Master Unified Atlas Theorem (`frt12_polygon_ef_atlas`):**
Certifies 100% of Samuel Fiorini, Thomas Rothvoß, and Hans Raj Tiwary, *Extended Formulations for
Polygons* (*DCG* 2012, `https://doi.org/10.1007/s00454-012-9421-9`), with `0` black boxes, `0`
`MeasureTheory`, and `0` direct `Mathlib.*` imports in this Atlas:
1. **Theorem 1 (Yannakakis):** `xc(P) = rank_+(S(P))` unconditionally for every `PolytopeRep`.
2. **Section 1 Lower Bound:** `2 * n + 2 ≤ 2 ^ xc(P)` and `logb 2 (2n + 2) ≤ xc(P)` for every
   `CyclicConvex` `n`-gon (`n ≥ 3`).
3. **Theorem 2 (Regular `n`-gons):** `xc(P_n) ≤ 2 ⌈log₂ n⌉`, sharpened to `2 ⌈log₂ n⌉ - 1` on
   `2^(q-1) < n ≤ 3 * 2^(q-2)`, with Figure 1 octagon `xc(P_8) ≤ 6`, triangle ray witness, and
   floor-vs-ceiling schedule control.
4. **Section 3 (Permutahedron `Π_n`):** `xc(Π_n) ≤ aksDepthConst * n * (Nat.log 2 n + 1)` via
   `AKS83LogDepthSortingTheorem.aksNet`, plus `xc(Π_4) ≤ 10` and `xc(Π_8) ≤ 38`.
5. **Theorem 3 (Generic `n`-gons):** For every `n ≥ 3`, existence of a generic convex `n`-gon
   with `2 * n ≤ xc(P)^2` and `√(2n) ≤ xc(P)`.
6. **Lemmas 4–5 & Theorem 8 (Grid `n`-gons):** Rothvoß normalization, global max-`|det|` Cramer
   rounding (`X = Y`), `(2, 5)` interior lattice witness, and for every `n ≥ 3` a convex `n`-gon
   on `{1..2n} × {1..4n^2}` with `n ≤ 27 * (Nat.log 2 n + 1) * xc(P)^2` and
   `(1 / 9) * √(n / log n) ≤ xc(P)`. -/
theorem frt12_polygon_ef_atlas :
    (∀ {d m p n : ℕ} (P : PolytopeRep d m p n),
      xc P = nonnegRank (slackMatrix P) (slackMatrix_nonneg P)) ∧
    (∀ (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size)
      (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
      {s : ℝ} (hs : s = 1 ∨ s = -1)
      (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]),
      let P := cyclicConvexToPolytopeRep v hm hcv hs hdir
      2 * v.size + 2 ≤ 2 ^ xc P ∧ Real.logb 2 (2 * (v.size : ℝ) + 2) ≤ (xc P : ℝ)) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n),
      xc (regPolytopeRep n hn) ≤ 2 * Nat.clog 2 n ∧
      (n ≤ 3 * 2 ^ (Nat.clog 2 n - 2) → xc (regPolytopeRep n hn) ≤ 2 * Nat.clog 2 n - 1)) ∧
    xc (regPolytopeRep 8 (by omega)) ≤ 6 ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      xc (permutahedronRep n hn) ≤ aksDepthConst * n * (Nat.log 2 n + 1)) ∧
    (xc (permutahedronRep 4 (by omega)) ≤ 10 ∧ xc (permutahedronRep 8 (by omega)) ≤ 38) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (v : Array (ℝ × ℝ)) (hv : v.size = n) (hgen : IsGenericPolygon v)
        (s : ℝ) (hs : s = 1 ∨ s = -1)
        (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]),
        let P := cyclicConvexToPolytopeRep v hgen.1 hgen.2.1.1 hs hdir
        2 * n ≤ xc P ^ 2 ∧ Real.sqrt (2 * (n : ℝ)) ≤ (xc P : ℝ)) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (xs : Fin n → ℕ) (hmono : StrictMono xs),
        (∀ j : Fin n, 1 ≤ xs j ∧ xs j ≤ 2 * n) ∧
        let P := parabolaPolytopeRep hn hmono
        n ≤ 27 * (Nat.log 2 n + 1) * (xc P) ^ 2 ∧
        (1 / 9 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (xc P : ℝ)) :=
  ⟨fun P => frt12_thm1_yannakakis P,
   fun v hm hcv {_s} hs hdir =>
     let h := frt12_sec1_polygon_xc_ge_log_faces v hm hcv hs hdir
     ⟨h.2.1, h.2.2⟩,
   fun n hn => frt12_thm2_regular_polygon_xc n hn,
   frt12_fig1_octagon_xc_le_6,
   fun n hn => frt12_sec3_permutahedron_aks_xc n hn,
   frt12_sec3_permutahedron_n4_n8_witnesses,
   fun n hn => frt12_exists_sqrt_2n_hard_polygon n hn,
   fun n hn => frt12_thm8_grid_polygon_xc_lower_bound n hn⟩

end PNP.FRT12PolygonEFAtlas
