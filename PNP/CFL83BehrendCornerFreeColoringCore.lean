/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Combinatorics.Pigeonhole

/-!
# Corner-Free Colorings: Behrend Upper Bound, Corners Lower Bound, and Exact Small Values

This module develops the additive-combinatorial core behind the Chandra–Furst–Lipton analysis of
the three-party number-on-the-forehead problem `Exactly-N`.

A **corner** in `ℕ × ℕ` is a triple `(x, y), (x + d, y), (x, y + d)` with `d ≠ 0`. We use
Mathlib's `IsCorner` / `IsCornerFree`, which records the triple as `(x₁, y₁), (x₁, y₂), (x₂, y₁)`
with `x₁ + y₂ = x₂ + y₁`; this covers both signs of `d`. A coloring of a finite set `S ⊆ ℕ × ℕ`
is **corner-free** when every color class is corner-free. We also track the weaker
**positive-corner** notion (`d > 0` only), which is what the exact small-value search uses.

1. **Colorings and chromatic numbers (Section 1).** `IsCornerFreeColoring`,
   `IsPosCornerFreeColoring`, monotonicity in the ground set and in the palette, the trivial
   injective coloring, and the chromatic numbers `chromaticOn`, `posChromaticOn`,
   `cornerChromatic`, and `triCornerChromatic`.

2. **Behrend sphere coloring (Section 2).** Writing `s = x + 2 * y` in base `2 * d - 1`, every
   digit is either `< d` or, after subtracting `d - 1`, again `< d`. Recording which digits were
   shifted together with the squared length of the shifted digit vector puts every color class
   inside a translate of one of Mathlib's Behrend spheres (`Behrend.threeAPFree_image_sphere`),
   so each class is 3AP-free. A corner of the grid maps to a 3-term progression of `x + 2 * y`,
   giving the corner-free coloring `behrendGridColoring`. With `n = ⌊√(log₂ m)⌋ + 2` digits and
   `d = 2 ^ n` this yields `cornerChromatic m ≤ 2 ^ (4 * ⌊√(log₂ m)⌋ + 8)`
   (`cornerChromatic_le_behrend`), i.e. `log χ(m) = O(√log m)`.

3. **Corners lower bound (Section 3).** By pigeonhole, a `C`-coloring of the `m × m` grid has a
   color class of density at least `1 / C`; Mathlib's `corners_theorem_nat` then forces a
   corner once `m` is large, so `cornerChromatic m → ∞` (`cornerChromatic_unbounded`) and the
   same holds for the triangles `x + y ≤ N` (`triCornerChromatic_unbounded`).

4. **Exact small values (Section 4).** Explicit colorings checked by `decide`, a verified
   decision-tree certificate for the impossibility of a positive-corner-free 2-coloring of the
   `5 × 5` grid, and monotonicity give the exact values `1, 2, 2, 2, 3, 3` of both chromatic
   numbers on the `m × m` grids for `m = 1, …, 6` (`cornerChromatic_small_values`).

## References

- Ashok K. Chandra, Merrick L. Furst, and Richard J. Lipton, *Multi-party protocols*,
  STOC 1983, pp. 94–99, `doi:10.1145/800061.808737`.
- Felix A. Behrend, *On sets of integers which contain no three terms in arithmetical
  progression*, Proc. Natl. Acad. Sci. USA 32(12):331–332, 1946,
  `doi:10.1073/pnas.32.12.331`; formalized in Mathlib as `Behrend.roth_lower_bound`.
- Zander Kelley, Shachar Lovett, and Raghu Meka, *Explicit separations between randomized and
  deterministic number-on-forehead communication*, STOC 2024, `doi:10.1145/3618260.3649721`
  (the corner-free sets of this paper give the current best upper-bound constructions).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`Communication/NOF/ExactlyN.lean`) proves the corners-based lower bound for `Exactly-N`; it
  notes that the converse protocol and the `k`-player version are not formalized there. This
  module re-proves the lower-bound ingredient directly from Mathlib's `corners_theorem_nat` and
  supplies the Behrend-based converse ingredient.
-/

namespace PNP.CFL83BehrendCornerFreeColoringCore

open Finset

/-! ## Section 1: Grids, Triangles, Corner-Free Colorings, and Chromatic Numbers -/

section Colorings

/-- The square grid `{0, …, m - 1} × {0, …, m - 1}`. -/
def grid (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m

/-- The triangle `{(x, y) : x + y ≤ N}` of yes-points of `Exactly-N`. -/
def triangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (range (N + 1) ×ˢ range (N + 1)).filter (fun p => p.1 + p.2 ≤ N)

/-- Membership in the square grid. -/
theorem mem_grid {m : ℕ} {p : ℕ × ℕ} : p ∈ grid m ↔ p.1 < m ∧ p.2 < m := by
  simp [grid]

/-- Membership in the triangle. -/
theorem mem_triangle {N : ℕ} {p : ℕ × ℕ} : p ∈ triangle N ↔ p.1 + p.2 ≤ N := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

/-- The triangle `x + y ≤ N` sits inside the `(N + 1) × (N + 1)` grid. -/
theorem triangle_subset_grid (N : ℕ) : triangle N ⊆ grid (N + 1) := by
  intro p hp
  rw [mem_triangle] at hp
  rw [mem_grid]
  omega

/-- The `(N / 2 + 1) × (N / 2 + 1)` grid sits inside the triangle `x + y ≤ N`. -/
theorem grid_half_subset_triangle (N : ℕ) : grid (N / 2 + 1) ⊆ triangle N := by
  intro p hp
  rw [mem_grid] at hp
  rw [mem_triangle]
  omega

/-- Grids are monotone in the side length. -/
theorem grid_mono {m m' : ℕ} (h : m ≤ m') : grid m ⊆ grid m' := by
  intro p hp
  rw [mem_grid] at hp ⊢
  omega

/-- The color class of color `k` inside the ground set `S`. -/
def colorClass (S : Finset (ℕ × ℕ)) (col : ℕ × ℕ → ℕ) (k : ℕ) : Set (ℕ × ℕ) :=
  {p | p ∈ S ∧ col p = k}

/-- Membership in a color class. -/
theorem mem_colorClass {S : Finset (ℕ × ℕ)} {col : ℕ × ℕ → ℕ} {k : ℕ} {p : ℕ × ℕ} :
    p ∈ colorClass S col k ↔ p ∈ S ∧ col p = k := Iff.rfl

/-- A coloring of `S` with colors `< C` in which every color class is corner-free in Mathlib's
sense (`IsCornerFree`, covering corners of both orientations). -/
def IsCornerFreeColoring (S : Finset (ℕ × ℕ)) (C : ℕ) (col : ℕ × ℕ → ℕ) : Prop :=
  (∀ p ∈ S, col p < C) ∧ ∀ k, IsCornerFree (colorClass S col k)

/-- `col` has a monochromatic positive corner `(x, y), (x + d, y), (x, y + d)` (`d > 0`) in `S`. -/
def HasMonoPosCorner (S : Finset (ℕ × ℕ)) (col : ℕ × ℕ → ℕ) : Prop :=
  ∃ x y d : ℕ, 0 < d ∧ (x, y) ∈ S ∧ (x + d, y) ∈ S ∧ (x, y + d) ∈ S ∧
    col (x, y) = col (x + d, y) ∧ col (x, y) = col (x, y + d)

/-- A coloring of `S` with colors `< C` and no monochromatic positive corner. -/
def IsPosCornerFreeColoring (S : Finset (ℕ × ℕ)) (C : ℕ) (col : ℕ × ℕ → ℕ) : Prop :=
  (∀ p ∈ S, col p < C) ∧ ¬ HasMonoPosCorner S col

/-- A (signed) corner-free coloring has no monochromatic positive corner. -/
theorem IsCornerFreeColoring.toPos {S : Finset (ℕ × ℕ)} {C : ℕ} {col : ℕ × ℕ → ℕ}
    (h : IsCornerFreeColoring S C col) : IsPosCornerFreeColoring S C col := by
  refine ⟨h.1, ?_⟩
  rintro ⟨x, y, d, hd, h₁, h₂, h₃, e₂, e₃⟩
  have hc : IsCorner (colorClass S col (col (x, y))) x y (x + d) (y + d) :=
    ⟨mem_colorClass.2 ⟨h₁, rfl⟩, mem_colorClass.2 ⟨h₃, e₃.symm⟩, mem_colorClass.2 ⟨h₂, e₂.symm⟩,
      by omega⟩
  have := h.2 _ hc
  omega

/-- Corner-free colorings restrict to subsets of the ground set. -/
theorem IsCornerFreeColoring.mono {S T : Finset (ℕ × ℕ)} {C : ℕ} {col : ℕ × ℕ → ℕ}
    (hST : S ⊆ T) (h : IsCornerFreeColoring T C col) : IsCornerFreeColoring S C col :=
  ⟨fun p hp => h.1 p (hST hp), fun k =>
    (h.2 k).mono (fun _ hp => mem_colorClass.2 ⟨hST (mem_colorClass.1 hp).1, (mem_colorClass.1 hp).2⟩)⟩

/-- Positive-corner-free colorings restrict to subsets of the ground set. -/
theorem IsPosCornerFreeColoring.mono {S T : Finset (ℕ × ℕ)} {C : ℕ} {col : ℕ × ℕ → ℕ}
    (hST : S ⊆ T) (h : IsPosCornerFreeColoring T C col) : IsPosCornerFreeColoring S C col := by
  refine ⟨fun p hp => h.1 p (hST hp), ?_⟩
  rintro ⟨x, y, d, hd, h₁, h₂, h₃, e₂, e₃⟩
  exact h.2 ⟨x, y, d, hd, hST h₁, hST h₂, hST h₃, e₂, e₃⟩

/-- Enlarging the palette preserves corner-freeness. -/
theorem IsCornerFreeColoring.mono_colors {S : Finset (ℕ × ℕ)} {C C' : ℕ} {col : ℕ × ℕ → ℕ}
    (hC : C ≤ C') (h : IsCornerFreeColoring S C col) : IsCornerFreeColoring S C' col :=
  ⟨fun p hp => lt_of_lt_of_le (h.1 p hp) hC, h.2⟩

/-- Enlarging the palette preserves positive-corner-freeness. -/
theorem IsPosCornerFreeColoring.mono_colors {S : Finset (ℕ × ℕ)} {C C' : ℕ} {col : ℕ × ℕ → ℕ}
    (hC : C ≤ C') (h : IsPosCornerFreeColoring S C col) : IsPosCornerFreeColoring S C' col :=
  ⟨fun p hp => lt_of_lt_of_le (h.1 p hp) hC, h.2⟩

/-- The injective coloring `(x, y) ↦ x * m + y` of the `m × m` grid. -/
def injColoring (m : ℕ) : ℕ × ℕ → ℕ := fun p => p.1 * m + p.2

/-- The injective coloring is corner-free with `m * m` colors: every class is a singleton. -/
theorem injColoring_isCornerFree (m : ℕ) : IsCornerFreeColoring (grid m) (m * m) (injColoring m) := by
  refine ⟨fun p hp => ?_, fun k => ?_⟩
  · rw [mem_grid] at hp
    simp only [injColoring]
    have : p.1 * m + p.2 < (p.1 + 1) * m := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hp.1)
  · apply Set.Subsingleton.isCornerFree
    rintro ⟨a, b⟩ ⟨ha, hka⟩ ⟨c, e⟩ ⟨hc, hkc⟩
    rw [mem_grid] at ha hc
    simp only [injColoring] at hka hkc
    have hab : (a * m + b) % m = (c * m + e) % m := by rw [hka, hkc]
    rw [Nat.mul_comm a, Nat.mul_comm c, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hc.2] at hab
    subst hab
    have : a * m = c * m := by omega
    have hm : 0 < m := by omega
    rw [Prod.mk.injEq]
    exact ⟨Nat.eq_of_mul_eq_mul_right hm this, rfl⟩

/-- Every subset of a grid has some corner-free coloring. -/
theorem exists_coloring_of_subset_grid {S : Finset (ℕ × ℕ)} {M : ℕ} (h : S ⊆ grid M) :
    ∃ C col, IsCornerFreeColoring S C col :=
  ⟨M * M, injColoring M, (injColoring_isCornerFree M).mono h⟩

/-- The corner chromatic number of `S`: the least `C` for which a corner-free coloring exists. -/
noncomputable def chromaticOn (S : Finset (ℕ × ℕ)) : ℕ :=
  sInf {C | ∃ col, IsCornerFreeColoring S C col}

/-- The positive-corner chromatic number of `S`. -/
noncomputable def posChromaticOn (S : Finset (ℕ × ℕ)) : ℕ :=
  sInf {C | ∃ col, IsPosCornerFreeColoring S C col}

/-- Corner chromatic number of the `m × m` grid. -/
noncomputable def cornerChromatic (m : ℕ) : ℕ := chromaticOn (grid m)

/-- Positive-corner chromatic number of the `m × m` grid. -/
noncomputable def posCornerChromatic (m : ℕ) : ℕ := posChromaticOn (grid m)

/-- Corner chromatic number of the triangle `x + y ≤ N`. -/
noncomputable def triCornerChromatic (N : ℕ) : ℕ := chromaticOn (triangle N)

/-- Any corner-free coloring bounds the chromatic number. -/
theorem chromaticOn_le {S : Finset (ℕ × ℕ)} {C : ℕ} {col : ℕ × ℕ → ℕ}
    (h : IsCornerFreeColoring S C col) : chromaticOn S ≤ C :=
  Nat.sInf_le (show ∃ c, IsCornerFreeColoring S C c from ⟨col, h⟩)

/-- Any positive-corner-free coloring bounds the positive chromatic number. -/
theorem posChromaticOn_le {S : Finset (ℕ × ℕ)} {C : ℕ} {col : ℕ × ℕ → ℕ}
    (h : IsPosCornerFreeColoring S C col) : posChromaticOn S ≤ C :=
  Nat.sInf_le (show ∃ c, IsPosCornerFreeColoring S C c from ⟨col, h⟩)

/-- On a subset of a grid the chromatic number is attained. -/
theorem chromaticOn_spec {S : Finset (ℕ × ℕ)} {M : ℕ} (h : S ⊆ grid M) :
    ∃ col, IsCornerFreeColoring S (chromaticOn S) col :=
  Nat.sInf_mem (exists_coloring_of_subset_grid h)

/-- On a subset of a grid the positive chromatic number is attained. -/
theorem posChromaticOn_spec {S : Finset (ℕ × ℕ)} {M : ℕ} (h : S ⊆ grid M) :
    ∃ col, IsPosCornerFreeColoring S (posChromaticOn S) col := by
  obtain ⟨C, col, hc⟩ := exists_coloring_of_subset_grid h
  exact Nat.sInf_mem (show ∃ C, ∃ col, IsPosCornerFreeColoring S C col from ⟨C, col, hc.toPos⟩)

/-- If no coloring with `C` colors exists, the chromatic number exceeds `C`. -/
theorem lt_chromaticOn {S : Finset (ℕ × ℕ)} {M C : ℕ} (hS : S ⊆ grid M)
    (h : ∀ col, ¬ IsCornerFreeColoring S C col) : C < chromaticOn S := by
  by_contra hle
  obtain ⟨col, hcol⟩ := chromaticOn_spec hS
  exact h col (hcol.mono_colors (by omega))

/-- If no positive coloring with `C` colors exists, the positive chromatic number exceeds `C`. -/
theorem lt_posChromaticOn {S : Finset (ℕ × ℕ)} {M C : ℕ} (hS : S ⊆ grid M)
    (h : ∀ col, ¬ IsPosCornerFreeColoring S C col) : C < posChromaticOn S := by
  by_contra hle
  obtain ⟨col, hcol⟩ := posChromaticOn_spec hS
  exact h col (hcol.mono_colors (by omega))

/-- The positive chromatic number never exceeds the corner chromatic number. -/
theorem posChromaticOn_le_chromaticOn {S : Finset (ℕ × ℕ)} {M : ℕ} (hS : S ⊆ grid M) :
    posChromaticOn S ≤ chromaticOn S := by
  obtain ⟨col, hcol⟩ := chromaticOn_spec hS
  exact posChromaticOn_le hcol.toPos

/-- The chromatic number is monotone in the ground set. -/
theorem chromaticOn_mono {S T : Finset (ℕ × ℕ)} {M : ℕ} (hST : S ⊆ T) (hT : T ⊆ grid M) :
    chromaticOn S ≤ chromaticOn T := by
  obtain ⟨col, hcol⟩ := chromaticOn_spec hT
  exact chromaticOn_le (hcol.mono hST)

/-- The positive chromatic number is monotone in the ground set. -/
theorem posChromaticOn_mono {S T : Finset (ℕ × ℕ)} {M : ℕ} (hST : S ⊆ T) (hT : T ⊆ grid M) :
    posChromaticOn S ≤ posChromaticOn T := by
  obtain ⟨col, hcol⟩ := posChromaticOn_spec hT
  exact posChromaticOn_le (hcol.mono hST)

/-- The triangle `x + y ≤ N` needs at most as many colors as the `(N + 1) × (N + 1)` grid. -/
theorem triCornerChromatic_le_cornerChromatic (N : ℕ) :
    triCornerChromatic N ≤ cornerChromatic (N + 1) :=
  chromaticOn_mono (triangle_subset_grid N) (subset_refl _)

end Colorings

/-! ## Section 2: The Behrend Sphere Coloring -/

section Behrend

/-- The `i`-th base-`b` digit of `s`. -/
def digit (b s i : ℕ) : ℕ := s / b ^ i % b

/-- The vector of the first `n` base-`b` digits of `s`. -/
def digitVec (b n s : ℕ) : Fin n → ℕ := fun i => digit b s i

/-- Base-`b` digits are `< b`. -/
theorem digit_lt {b : ℕ} (hb : 0 < b) (s i : ℕ) : digit b s i < b := Nat.mod_lt _ hb

/-- Reassembling the first `n` base-`b` digits of `s < b ^ n` with `Behrend.map b` returns `s`. -/
theorem map_digitVec (b : ℕ) : ∀ (n s : ℕ), s < b ^ n → Behrend.map b (digitVec b n s) = s
  | 0, s, hs => by
      rw [Behrend.map_zero]
      simp only [pow_zero] at hs
      omega
  | n + 1, s, hs => by
      have hb : 0 < b := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp at hs
        · exact hb
      have htail : (digitVec b (n + 1) s ∘ Fin.succ) = digitVec b n (s / b) := by
        funext i
        simp only [Function.comp_apply, digitVec, digit, Fin.val_succ, Nat.div_div_eq_div_mul,
          pow_succ, Nat.mul_comm]
      have hlt : s / b < b ^ n := by
        rw [Nat.div_lt_iff_lt_mul hb]
        rwa [← pow_succ]
      rw [Behrend.map_succ', htail, map_digitVec b n (s / b) hlt]
      simp only [digitVec, digit, Fin.val_zero, pow_zero, Nat.div_one]
      exact Nat.mod_add_div' s b

/-- Whether the `i`-th base-`(2d - 1)` digit of `s` is at least `d` (and must be shifted). -/
def highBits (n d s : ℕ) : Fin n → Bool := fun i => decide (d ≤ digit (2 * d - 1) s i)

/-- The shift vector: `d - 1` on high digits and `0` elsewhere. -/
def shiftVec (n d : ℕ) (h : Fin n → Bool) : Fin n → ℕ := fun i => if h i then d - 1 else 0

/-- The shifted digit vector of `s`: every entry is `< d`. -/
def lowVec (n d s : ℕ) : Fin n → ℕ :=
  fun i => digit (2 * d - 1) s i - shiftVec n d (highBits n d s) i

/-- Every shifted digit is `< d`. -/
theorem lowVec_lt {n d : ℕ} (hd : 1 ≤ d) (s : ℕ) (i : Fin n) : lowVec n d s i < d := by
  have h := digit_lt (b := 2 * d - 1) (by omega) s i
  simp only [lowVec, shiftVec, highBits]
  by_cases hi : d ≤ digit (2 * d - 1) s i
  · simp only [hi, decide_true, ↓reduceIte]
    omega
  · simp only [hi, decide_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- The shifted digit vector lies in Behrend's box `{0, …, d - 1}^n`. -/
theorem lowVec_mem_box {n d : ℕ} (hd : 1 ≤ d) (s : ℕ) : lowVec n d s ∈ Behrend.box n d :=
  Behrend.mem_box.2 (lowVec_lt hd s)

/-- Digits split as shifted digits plus the shift. -/
theorem digitVec_eq_lowVec_add {n d : ℕ} (s : ℕ) :
    digitVec (2 * d - 1) n s = lowVec n d s + shiftVec n d (highBits n d s) := by
  funext i
  simp only [Pi.add_apply, lowVec, digitVec, shiftVec, highBits]
  by_cases hi : d ≤ digit (2 * d - 1) s i
  · simp only [hi, decide_true, ↓reduceIte]
    omega
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- The squared length of the shifted digit vector. -/
def lowNormSq (n d s : ℕ) : ℕ := ∑ i, lowVec n d s i ^ 2

/-- The number of squared-length values, `n * (d - 1) ^ 2 + 1`. -/
def normCount (n d : ℕ) : ℕ := n * (d - 1) ^ 2 + 1

/-- The squared length is `< normCount n d`. -/
theorem lowNormSq_lt {n d : ℕ} (hd : 1 ≤ d) (s : ℕ) : lowNormSq n d s < normCount n d :=
  Nat.lt_succ_of_le (Behrend.sum_sq_le_of_mem_box (lowVec_mem_box hd s))

/-- The palette size `2 ^ n * (n * (d - 1) ^ 2 + 1)` of the Behrend coloring. -/
def behrendPalette (n d : ℕ) : ℕ := 2 ^ n * normCount n d

/-- An enumeration of the color pairs (shift pattern, squared length). -/
noncomputable def behrendColorEquiv (n d : ℕ) :
    (Fin n → Bool) × Fin (normCount n d) ≃ Fin (behrendPalette n d) :=
  Fintype.equivFinOfCardEq (by simp [behrendPalette])

/-- The Behrend color of `s`: its shift pattern and the squared length of its shifted digits. -/
noncomputable def behrendColor (n d s : ℕ) : ℕ :=
  (behrendColorEquiv n d
    (highBits n d s, ⟨lowNormSq n d s % normCount n d, Nat.mod_lt _ (Nat.succ_pos _)⟩)).val

/-- Behrend colors are `< behrendPalette n d`. -/
theorem behrendColor_lt (n d s : ℕ) : behrendColor n d s < behrendPalette n d :=
  (behrendColorEquiv n d _).isLt

/-- Equal Behrend colors force equal shift patterns and equal squared lengths. -/
theorem behrendColor_eq {n d : ℕ} (hd : 1 ≤ d) {s t : ℕ}
    (h : behrendColor n d s = behrendColor n d t) :
    highBits n d s = highBits n d t ∧ lowNormSq n d s = lowNormSq n d t := by
  have h' := (behrendColorEquiv n d).injective (Fin.ext h)
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
  refine ⟨h'.1, ?_⟩
  have h2 := h'.2
  rwa [Nat.mod_eq_of_lt (lowNormSq_lt hd s), Nat.mod_eq_of_lt (lowNormSq_lt hd t)] at h2

/-- Below `(2d - 1)^n`, a number is its shifted digits plus the shift, read in base `2d - 1`. -/
theorem eq_map_lowVec_add {n d s : ℕ} (hs : s < (2 * d - 1) ^ n) :
    s = Behrend.map (2 * d - 1) (lowVec n d s) +
      Behrend.map (2 * d - 1) (shiftVec n d (highBits n d s)) := by
  rw [← map_add, ← digitVec_eq_lowVec_add, map_digitVec _ _ _ hs]

/-- **Behrend classes are 3AP-free.** Below `(2d - 1)^n`, three numbers of the same Behrend
color forming a progression `a + c = b + b` coincide. -/
theorem behrendColor_threeAPFree {n d : ℕ} (hd : 1 ≤ d) {a b c : ℕ}
    (ha : a < (2 * d - 1) ^ n) (hb : b < (2 * d - 1) ^ n) (hc : c < (2 * d - 1) ^ n)
    (hab : behrendColor n d a = behrendColor n d b) (hcb : behrendColor n d c = behrendColor n d b)
    (h : a + c = b + b) : a = b := by
  obtain ⟨hha, hna⟩ := behrendColor_eq hd hab
  obtain ⟨hhc, hnc⟩ := behrendColor_eq hd hcb
  have ea := eq_map_lowVec_add ha
  have eb := eq_map_lowVec_add hb
  have ec := eq_map_lowVec_add hc
  rw [hha] at ea
  rw [hhc] at ec
  set T := Behrend.map (2 * d - 1) (shiftVec n d (highBits n d b))
  have hmem : ∀ s, lowNormSq n d s = lowNormSq n d b →
      Behrend.map (2 * d - 1) (lowVec n d s) ∈
        ((Behrend.sphere n d (lowNormSq n d b)).image (Behrend.map (2 * d - 1)) : Set ℕ) := by
    intro s hs
    rw [coe_image]
    refine ⟨lowVec n d s, ?_, rfl⟩
    simp only [mem_coe, Behrend.sphere, mem_filter]
    exact ⟨lowVec_mem_box hd s, hs⟩
  have key := Behrend.threeAPFree_image_sphere (hmem a hna) (hmem b rfl) (hmem c hnc)
    (by omega)
  omega

/-- The Behrend coloring of the grid: color `(x, y)` by the Behrend color of `x + 2 * y`. -/
noncomputable def behrendGridColoring (n d : ℕ) : ℕ × ℕ → ℕ :=
  fun p => behrendColor n d (p.1 + 2 * p.2)

/-- **Behrend corner-free coloring.** If `3 * m ≤ (2d - 1)^n`, the Behrend coloring of the
`m × m` grid is corner-free with `behrendPalette n d` colors. -/
theorem behrendGridColoring_isCornerFree {n d m : ℕ} (hd : 1 ≤ d) (hm : 3 * m ≤ (2 * d - 1) ^ n) :
    IsCornerFreeColoring (grid m) (behrendPalette n d) (behrendGridColoring n d) := by
  refine ⟨fun p _ => behrendColor_lt _ _ _, fun k => ?_⟩
  intro x₁ y₁ x₂ y₂ hc
  obtain ⟨⟨h₁, e₁⟩, ⟨h₂, e₂⟩, ⟨h₃, e₃⟩, hs⟩ := hc
  rw [mem_grid] at h₁ h₂ h₃
  simp only [behrendGridColoring] at e₁ e₂ e₃
  have key := behrendColor_threeAPFree (n := n) (a := x₁ + 2 * y₁) (b := x₂ + 2 * y₁)
    (c := x₁ + 2 * y₂) hd (by omega) (by omega) (by omega) (by rw [e₁, e₃]) (by rw [e₂, e₃])
    (by omega)
  omega

/-- The digit count `⌊√(log₂ m)⌋ + 2` used for the `m × m` grid. -/
def behrendDigits (m : ℕ) : ℕ := Nat.sqrt (Nat.log 2 m) + 2

/-- The digit bound `2 ^ behrendDigits m` used for the `m × m` grid. -/
def behrendBase (m : ℕ) : ℕ := 2 ^ behrendDigits m

/-- The chosen parameters cover all values `x + 2 * y < 3 * m`. -/
theorem three_mul_le_behrend (m : ℕ) :
    3 * m ≤ (2 * behrendBase m - 1) ^ behrendDigits m := by
  set L := Nat.log 2 m
  set s := Nat.sqrt L
  have hL : L < (s + 1) * (s + 1) := Nat.lt_succ_sqrt L
  have hm : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hd : 1 ≤ behrendBase m := Nat.one_le_two_pow
  have hsq : L + 3 ≤ behrendDigits m * behrendDigits m := by
    simp only [behrendDigits]
    nlinarith
  calc 3 * m ≤ 2 ^ (L + 3) := by rw [pow_add]; omega
    _ ≤ 2 ^ (behrendDigits m * behrendDigits m) := Nat.pow_le_pow_right (by norm_num) hsq
    _ = behrendBase m ^ behrendDigits m := by rw [behrendBase, ← pow_mul]
    _ ≤ (2 * behrendBase m - 1) ^ behrendDigits m := Nat.pow_le_pow_left (by omega) _

/-- The palette of the chosen parameters has at most `2 ^ (4 * ⌊√(log₂ m)⌋ + 8)` colors. -/
theorem behrendPalette_le (m : ℕ) :
    behrendPalette (behrendDigits m) (behrendBase m) ≤ 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8) := by
  set n := behrendDigits m
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hd2 : (behrendBase m - 1) ^ 2 ≤ 2 ^ (2 * n) := by
    calc (behrendBase m - 1) ^ 2 ≤ behrendBase m ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = 2 ^ (2 * n) := by rw [behrendBase, ← pow_mul, Nat.mul_comm]
  have hpos : 0 < 2 ^ (2 * n) := Nat.two_pow_pos _
  have hnorm : normCount n (behrendBase m) ≤ 2 ^ (3 * n) := by
    simp only [normCount]
    have : n * (behrendBase m - 1) ^ 2 < 2 ^ n * 2 ^ (2 * n) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hd2) (Nat.mul_lt_mul_of_pos_right hn hpos)
    rw [← pow_add] at this
    have h3 : n + 2 * n = 3 * n := by ring
    rw [h3] at this
    omega
  calc behrendPalette n (behrendBase m) = 2 ^ n * normCount n (behrendBase m) := rfl
    _ ≤ 2 ^ n * 2 ^ (3 * n) := Nat.mul_le_mul_left _ hnorm
    _ = 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8) := by
      rw [← pow_add]
      congr 1
      simp only [n, behrendDigits]
      ring

/-- **Behrend upper bound.** The `m × m` grid has a corner-free coloring with at most
`2 ^ (4 * ⌊√(log₂ m)⌋ + 8)` colors, i.e. `log₂ χ(m) = O(√log m)`. -/
theorem cornerChromatic_le_behrend (m : ℕ) :
    cornerChromatic m ≤ 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8) :=
  le_trans (chromaticOn_le (behrendGridColoring_isCornerFree Nat.one_le_two_pow
    (three_mul_le_behrend m))) (behrendPalette_le m)

/-- **Behrend upper bound for triangles.** The triangle `x + y ≤ N` has a corner-free coloring
with at most `2 ^ (4 * ⌊√(log₂ (N + 1))⌋ + 8)` colors. -/
theorem triCornerChromatic_le_behrend (N : ℕ) :
    triCornerChromatic N ≤ 2 ^ (4 * Nat.sqrt (Nat.log 2 (N + 1)) + 8) :=
  le_trans (triCornerChromatic_le_cornerChromatic N) (cornerChromatic_le_behrend (N + 1))

/-- Logarithmic form of the Behrend bound: `log₂ χ(m) ≤ 4 * ⌊√(log₂ m)⌋ + 8`. -/
theorem log_cornerChromatic_le (m : ℕ) :
    Nat.log 2 (cornerChromatic m) ≤ 4 * Nat.sqrt (Nat.log 2 m) + 8 := by
  have h := Nat.log_mono_right (b := 2) (cornerChromatic_le_behrend m)
  rwa [Nat.log_pow (by norm_num)] at h

/-- Mathlib's Behrend bound on Roth numbers, restated for reference: there is a 3AP-free subset
of `{0, …, N - 1}` of size at least `N * exp (-4 * √(log N))`. -/
theorem behrend_roth_lower_bound (N : ℕ) :
    (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ rothNumberNat N :=
  Behrend.roth_lower_bound

end Behrend

/-! ## Section 3: The Corners Lower Bound -/

section CornersLowerBound

/-- **Local corners lower bound.** For every palette size `C`, once
`m ≥ cornersTheoremBound ((1 / (C + 1)) / 9)` no coloring of the `m × m` grid with `C` colors is
corner-free. This is the density-to-coloring step of the Chandra–Furst–Lipton lower bound,
derived from Mathlib's `corners_theorem_nat` by pigeonhole. -/
theorem not_isCornerFreeColoring_of_large (C m : ℕ)
    (hm : cornersTheoremBound ((1 / ((C : ℝ) + 1)) / 9) ≤ m) (col : ℕ × ℕ → ℕ) :
    ¬ IsCornerFreeColoring (grid m) C col := by
  intro hcol
  have hcol' := hcol.mono_colors (Nat.le_succ C)
  have hmaps : ∀ p ∈ grid m, col p ∈ range (C + 1) := fun p hp => mem_range.2 (hcol'.1 p hp)
  have hne : (range (C + 1)).Nonempty := ⟨0, mem_range.2 (Nat.succ_pos C)⟩
  have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hcard : #(range (C + 1)) • ((1 / ((C : ℝ) + 1)) * (m : ℝ) ^ 2) ≤ (#(grid m) : ℝ) := by
    rw [card_range, nsmul_eq_mul, grid, card_product, card_range]
    push_cast
    field_simp
    rfl
  obtain ⟨k, -, hk⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hcard
  have hsub : (grid m).filter (fun p => col p = k) ⊆ range m ×ˢ range m := filter_subset _ _
  refine corners_theorem_nat (by positivity) hm _ hsub hk ?_
  have : (((grid m).filter (fun p => col p = k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) =
      colorClass (grid m) col k := by
    ext p
    simp [colorClass]
  rw [this]
  exact hcol.2 k

/-- For every `C`, all sufficiently large grids have no corner-free `C`-coloring. -/
theorem eventually_no_coloring (C : ℕ) :
    ∃ M, ∀ m ≥ M, ∀ col, ¬ IsCornerFreeColoring (grid m) C col :=
  ⟨_, fun m hm col => not_isCornerFreeColoring_of_large C m hm col⟩

/-- **`cornerChromatic` is unbounded**: for every `C`, eventually `C < cornerChromatic m`. -/
theorem cornerChromatic_unbounded (C : ℕ) : ∃ M, ∀ m ≥ M, C < cornerChromatic m := by
  obtain ⟨M, hM⟩ := eventually_no_coloring C
  exact ⟨M, fun m hm => lt_chromaticOn (subset_refl _) (hM m hm)⟩

/-- For every `C`, all sufficiently large triangles have no corner-free `C`-coloring. -/
theorem eventually_no_triangle_coloring (C : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ col, ¬ IsCornerFreeColoring (triangle N) C col := by
  obtain ⟨M, hM⟩ := eventually_no_coloring C
  refine ⟨2 * M, fun N hN col hcol => ?_⟩
  exact hM (N / 2 + 1) (by omega) col (hcol.mono (grid_half_subset_triangle N))

/-- **`triCornerChromatic` is unbounded**: for every `C`, eventually `C < triCornerChromatic N`. -/
theorem triCornerChromatic_unbounded (C : ℕ) : ∃ N₀, ∀ N ≥ N₀, C < triCornerChromatic N := by
  obtain ⟨N₀, hN₀⟩ := eventually_no_triangle_coloring C
  exact ⟨N₀, fun N hN => lt_chromaticOn (triangle_subset_grid N) (hN₀ N hN)⟩

end CornersLowerBound

/-! ## Section 4: Exact Small Values by `decide` -/

section SmallValues

/-- The coloring of the `m × m` grid read off a row-major table. -/
def tableColoring (m : ℕ) (t : List ℕ) : ℕ × ℕ → ℕ := fun p => t.getD (p.1 * m + p.2) 0

/-- `p x = true` for every `x < m`. -/
def allBelow (m : ℕ) (p : ℕ → Bool) : Bool := (List.range m).all p

/-- Specification of `allBelow`. -/
theorem allBelow_spec {m : ℕ} {p : ℕ → Bool} (h : allBelow m p = true) : ∀ x < m, p x = true := by
  intro x hx
  simp only [allBelow, List.all_eq_true, List.mem_range] at h
  exact h x hx

/-- A bounded Boolean check of corner-freeness of a grid coloring, evaluated by `decide`. -/
def gridCheck (m C : ℕ) (col : ℕ × ℕ → ℕ) : Bool :=
  allBelow m fun x₁ => allBelow m fun y₁ => decide (col (x₁, y₁) < C) &&
    allBelow m fun x₂ => allBelow m fun y₂ =>
      !(decide (x₁ + y₂ = x₂ + y₁) && decide (col (x₁, y₁) = col (x₁, y₂)) &&
        decide (col (x₁, y₁) = col (x₂, y₁))) || decide (x₁ = x₂)

/-- The bounded check implies corner-freeness on the grid. -/
theorem isCornerFreeColoring_of_gridCheck {m C : ℕ} {col : ℕ × ℕ → ℕ}
    (h : gridCheck m C col = true) : IsCornerFreeColoring (grid m) C col := by
  have h' : ∀ x₁ < m, ∀ y₁ < m, col (x₁, y₁) < C ∧ ∀ x₂ < m, ∀ y₂ < m,
      x₁ + y₂ = x₂ + y₁ → col (x₁, y₁) = col (x₁, y₂) → col (x₁, y₁) = col (x₂, y₁) → x₁ = x₂ := by
    intro x₁ hx₁ y₁ hy₁
    have h1 := allBelow_spec (allBelow_spec h x₁ hx₁) y₁ hy₁
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, fun x₂ hx₂ y₂ hy₂ hs e₂ e₃ => ?_⟩
    have h2 := allBelow_spec (allBelow_spec h1.2 x₂ hx₂) y₂ hy₂
    have h3 : (decide (x₁ + y₂ = x₂ + y₁) && decide (col (x₁, y₁) = col (x₁, y₂)) &&
        decide (col (x₁, y₁) = col (x₂, y₁))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hs, e₂⟩, e₃⟩
    rw [h3] at h2
    simpa using h2
  refine ⟨fun p hp => ?_, fun k => ?_⟩
  · rw [mem_grid] at hp
    exact (h' p.1 hp.1 p.2 hp.2).1
  · rintro x₁ y₁ x₂ y₂ ⟨⟨h₁, e₁⟩, ⟨h₂, e₂⟩, ⟨h₃, e₃⟩, hs⟩
    rw [mem_grid] at h₁ h₂ h₃
    exact (h' x₁ h₁.1 y₁ h₁.2).2 x₂ h₃.1 y₂ h₂.2 hs (by rw [e₁, e₂]) (by rw [e₁, e₃])

/-- Corner-free coloring table of the `1 × 1` grid with one color. -/
def table1 : List ℕ := [0]

/-- Corner-free coloring table of the `2 × 2` grid with two colors. -/
def table2 : List ℕ := [0, 0, 1, 0]

/-- Corner-free coloring table of the `3 × 3` grid with two colors. -/
def table3 : List ℕ := [0, 0, 1, 1, 0, 0, 0, 1, 0]

/-- Corner-free coloring table of the `4 × 4` grid with two colors. -/
def table4 : List ℕ := [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0]

/-- Corner-free coloring table of the `5 × 5` grid with three colors. -/
def table5 : List ℕ :=
  [0, 0, 0, 0, 0, 1, 1, 2, 1, 0, 2, 1, 1, 0, 1, 1, 2, 0, 1, 2, 2, 0, 2, 1, 1]

/-- Corner-free coloring table of the `6 × 6` grid with three colors. -/
def table6 : List ℕ :=
  [0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 2, 1, 1, 0, 1, 0,
   1, 2, 0, 1, 2, 0, 2, 0, 2, 1, 1, 0, 0, 2, 1, 2, 1, 0]

/-- The explicit tables pass the bounded corner-freeness check (`decide`). -/
theorem tables_gridCheck :
    gridCheck 1 1 (tableColoring 1 table1) = true ∧ gridCheck 2 2 (tableColoring 2 table2) = true ∧
      gridCheck 3 2 (tableColoring 3 table3) = true ∧ gridCheck 4 2 (tableColoring 4 table4) = true ∧
      gridCheck 5 3 (tableColoring 5 table5) = true ∧ gridCheck 6 3 (tableColoring 6 table6) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A decision-tree certificate that every Boolean assignment to the cells of a grid has a
monochromatic positive corner. Cells are indexed `x * m + y`. A `leaf x y d` names a positive
corner at `(x, y)` with side `d` that is monochromatic under the current partial assignment; a
`node i l r` branches on the Boolean value of cell `i` (`l` for `false`, `r` for `true`). -/
inductive CornerCert where
  | leaf (x y d : ℕ)
  | node (i : ℕ) (l r : CornerCert)

/-- Checks that the three cells of the corner `(x, y, d)` are assigned and equal in `ρ`. -/
def leafOk (m : ℕ) (ρ : List (ℕ × Bool)) (x y d : ℕ) : Bool :=
  decide (0 < d) && decide (x + d < m) && decide (y + d < m) && (ρ.lookup (x * m + y)).isSome &&
    ρ.lookup (x * m + y) == ρ.lookup ((x + d) * m + y) &&
    ρ.lookup (x * m + y) == ρ.lookup (x * m + (y + d))

/-- Checks a certificate against a partial assignment `ρ`. -/
def CornerCert.check (m : ℕ) : CornerCert → List (ℕ × Bool) → Bool
  | .leaf x y d, ρ => leafOk m ρ x y d
  | .node i l r, ρ => l.check m ((i, false) :: ρ) && r.check m ((i, true) :: ρ)

/-- A Boolean assignment `f` agrees with the partial assignment `ρ`. -/
def Agrees (f : ℕ → Bool) (ρ : List (ℕ × Bool)) : Prop := ∀ i v, ρ.lookup i = some v → f i = v

/-- Extending an agreeing partial assignment by the true value of a cell preserves agreement. -/
theorem Agrees.cons {f : ℕ → Bool} {ρ : List (ℕ × Bool)} (h : Agrees f ρ) (i : ℕ) :
    Agrees f ((i, f i) :: ρ) := by
  intro j v hj
  simp only [List.lookup] at hj
  by_cases hji : j = i
  · subst hji
    simp only [beq_self_eq_true, Option.some.injEq] at hj
    exact hj
  · have : (j == i) = false := by simpa using hji
    rw [this] at hj
    exact h j v hj

/-- Every assignment agrees with the empty partial assignment. -/
theorem agrees_nil (f : ℕ → Bool) : Agrees f [] := fun _ _ h => by simp at h

/-- A singleton partial assignment recording the true value of a cell. -/
theorem agrees_single {f : ℕ → Bool} {i : ℕ} {v : Bool} (h : f i = v) : Agrees f [(i, v)] := by
  subst h
  exact (agrees_nil f).cons i

/-- `f` has a monochromatic positive corner on the `m × m` grid (cells indexed `x * m + y`). -/
def HasMonoBoolCorner (m : ℕ) (f : ℕ → Bool) : Prop :=
  ∃ x y d : ℕ, 0 < d ∧ x + d < m ∧ y + d < m ∧
    f (x * m + y) = f ((x + d) * m + y) ∧ f (x * m + y) = f (x * m + (y + d))

/-- **Soundness of certificates.** -/
theorem CornerCert.check_sound (m : ℕ) :
    ∀ (t : CornerCert) (ρ : List (ℕ × Bool)) (f : ℕ → Bool),
      t.check m ρ = true → Agrees f ρ → HasMonoBoolCorner m f
  | .leaf x y d, ρ, f, ht, hf => by
      simp only [CornerCert.check, leafOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      obtain ⟨⟨⟨⟨⟨hd, hx⟩, hy⟩, hs⟩, h₂⟩, h₃⟩ := ht
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
      rw [ha] at h₂ h₃
      refine ⟨x, y, d, hd, hx, hy, ?_⟩
      rw [hf _ _ ha, hf _ _ h₂.symm, hf _ _ h₃.symm]
      exact ⟨rfl, rfl⟩
  | .node i l r, ρ, f, ht, hf => by
      simp only [CornerCert.check, Bool.and_eq_true] at ht
      cases hfi : f i
      · exact CornerCert.check_sound m l _ f ht.1 (hfi ▸ hf.cons i)
      · exact CornerCert.check_sound m r _ f ht.2 (hfi ▸ hf.cons i)

/-- The certificate for the `5 × 5` grid under the normalization `cell 1 = false`. -/
def cert5 : CornerCert :=
    .node 12 (.node 6 (.node 2 (.leaf 0 1 1) (.node 11 (.node 3 (.leaf 0 1 2) (.node 7 (.leaf 1 1 1)
    (.leaf 0 2 1))) (.node 8 (.node 16 (.leaf 1 1 2) (.node 7 (.leaf 1 2 1) (.node 3 (.node 4 (.leaf
    0 3 1) (.node 0 (.node 5 (.leaf 0 0 1) (.node 15 (.leaf 0 0 3) (.leaf 1 0 2))) (.node 10 (.node
    20 (.leaf 2 0 2) (.leaf 0 0 4)) (.leaf 0 0 2)))) (.leaf 0 2 1)))) (.node 0 (.node 5 (.leaf 0 0
    1) (.node 20 (.node 4 (.leaf 0 0 4) (.node 3 (.node 15 (.leaf 0 0 3) (.node 7 (.node 10 (.leaf 2
    0 2) (.leaf 2 0 1)) (.leaf 1 0 2))) (.leaf 0 3 1))) (.leaf 1 0 3))) (.node 10 (.node 5 (.leaf 1
    0 1) (.node 20 (.leaf 2 0 2) (.leaf 1 0 3))) (.leaf 0 0 2)))))) (.node 11 (.node 3 (.leaf 0 1 2)
    (.node 16 (.leaf 2 1 1) (.node 8 (.node 7 (.leaf 1 2 1) (.node 2 (.node 4 (.leaf 0 2 2) (.node 0
    (.node 5 (.leaf 0 0 1) (.node 10 (.leaf 0 0 2) (.leaf 1 0 1))) (.node 15 (.node 20 (.node 5
    (.leaf 1 0 3) (.node 10 (.leaf 2 0 1) (.leaf 1 0 1))) (.leaf 0 0 4)) (.leaf 0 0 3)))) (.leaf 0 2
    1))) (.leaf 1 1 2)))) (.node 7 (.node 8 (.leaf 1 2 1) (.node 16 (.node 4 (.leaf 0 1 3) (.node 3
    (.node 2 (.leaf 0 2 1) (.node 0 (.node 5 (.leaf 0 0 1) (.node 15 (.leaf 0 0 3) (.node 10 (.node
    20 (.leaf 2 0 2) (.leaf 1 0 3)) (.leaf 1 0 1)))) (.node 10 (.node 20 (.leaf 2 0 2) (.leaf 0 0
    4)) (.leaf 0 0 2)))) (.leaf 0 3 1))) (.leaf 1 1 2))) (.leaf 1 1 1)))) (.node 6 (.node 2 (.leaf 0
    1 1) (.node 4 (.node 16 (.leaf 0 1 3) (.node 11 (.node 3 (.leaf 0 1 2) (.node 7 (.leaf 1 1 1)
    (.leaf 0 2 1))) (.leaf 2 1 1))) (.leaf 0 2 2))) (.node 11 (.node 3 (.leaf 0 1 2) (.node 8 (.node
    0 (.node 5 (.leaf 0 0 1) (.node 10 (.node 2 (.leaf 0 0 2) (.node 7 (.node 4 (.node 20 (.leaf 0 0
    4) (.node 16 (.leaf 0 1 3) (.node 15 (.leaf 2 0 1) (.leaf 3 0 1)))) (.leaf 0 2 2)) (.leaf 0 2
    1))) (.leaf 1 0 1))) (.node 15 (.node 10 (.leaf 2 0 1) (.node 2 (.node 5 (.node 7 (.leaf 1 0 2)
    (.node 20 (.leaf 1 0 3) (.leaf 2 0 2))) (.leaf 1 0 1)) (.leaf 0 0 2))) (.leaf 0 0 3))) (.node 4
    (.node 16 (.leaf 0 1 3) (.leaf 1 1 2)) (.leaf 0 3 1)))) (.node 7 (.node 16 (.node 4 (.leaf 0 1
    3) (.node 2 (.node 3 (.leaf 0 2 1) (.node 8 (.node 0 (.node 5 (.leaf 0 0 1) (.node 10 (.leaf 0 0
    2) (.leaf 1 0 1))) (.node 15 (.node 20 (.leaf 3 0 1) (.leaf 0 0 4)) (.leaf 0 0 3))) (.leaf 0 3
    1))) (.leaf 0 2 2))) (.leaf 2 1 1)) (.leaf 1 1 1))))

/-- The `5 × 5` certificate checks (`decide`). -/
theorem cert5_check : cert5.check 5 [(1, false)] = true := by decide

/-- Every Boolean assignment of the `5 × 5` grid has a monochromatic positive corner. -/
theorem hasMonoBoolCorner_five (f : ℕ → Bool) : HasMonoBoolCorner 5 f := by
  cases hf : f 1
  · exact cert5.check_sound 5 [(1, false)] f cert5_check (agrees_single hf)
  · have hg : (fun j => !f j) 1 = false := by simp [hf]
    obtain ⟨x, y, d, hd, hx, hy, h₁, h₂⟩ :=
      cert5.check_sound 5 [(1, false)] (fun j => !f j) cert5_check (agrees_single hg)
    exact ⟨x, y, d, hd, hx, hy, Bool.not_inj h₁, Bool.not_inj h₂⟩

/-- **No positive-corner-free 2-coloring of the `5 × 5` grid.** -/
theorem no_posCornerFree_two_coloring_five (col : ℕ × ℕ → ℕ) :
    ¬ IsPosCornerFreeColoring (grid 5) 2 col := by
  rintro ⟨hlt, hno⟩
  obtain ⟨x, y, d, hd, hx, hy, h₁, h₂⟩ :=
    hasMonoBoolCorner_five (fun j => decide (col (j / 5, j % 5) = 0))
  have e₁ : (x * 5 + y) / 5 = x ∧ (x * 5 + y) % 5 = y := by omega
  have e₂ : ((x + d) * 5 + y) / 5 = x + d ∧ ((x + d) * 5 + y) % 5 = y := by omega
  have e₃ : (x * 5 + (y + d)) / 5 = x ∧ (x * 5 + (y + d)) % 5 = y + d := by omega
  dsimp only at h₁ h₂
  rw [e₁.1, e₁.2, e₂.1, e₂.2] at h₁
  rw [e₁.1, e₁.2, e₃.1, e₃.2] at h₂
  have c₁ := hlt (x, y) (mem_grid.2 ⟨by omega, by omega⟩)
  have c₂ := hlt (x + d, y) (mem_grid.2 ⟨by omega, by omega⟩)
  have c₃ := hlt (x, y + d) (mem_grid.2 ⟨by omega, by omega⟩)
  simp only [decide_eq_decide] at h₁ h₂
  refine hno ⟨x, y, d, hd, mem_grid.2 ⟨by omega, by omega⟩, mem_grid.2 ⟨by omega, by omega⟩,
    mem_grid.2 ⟨by omega, by omega⟩, by omega, by omega⟩

/-- **No positive-corner-free 1-coloring of the `2 × 2` grid.** -/
theorem no_posCornerFree_one_coloring_two (col : ℕ × ℕ → ℕ) :
    ¬ IsPosCornerFreeColoring (grid 2) 1 col := by
  rintro ⟨hlt, hno⟩
  have c₁ := hlt (0, 0) (by decide)
  have c₂ := hlt (0 + 1, 0) (by decide)
  have c₃ := hlt (0, 0 + 1) (by decide)
  exact hno ⟨0, 0, 1, by norm_num, by decide, by decide, by decide, by omega, by omega⟩

/-- No coloring of a nonempty grid uses zero colors. -/
theorem no_posCornerFree_zero_coloring {m : ℕ} (hm : 1 ≤ m) (col : ℕ × ℕ → ℕ) :
    ¬ IsPosCornerFreeColoring (grid m) 0 col := fun h =>
  Nat.not_lt_zero _ (h.1 (0, 0) (mem_grid.2 ⟨by omega, by omega⟩))

/-- Upper bounds from the explicit tables. -/
theorem cornerChromatic_le_tables :
    cornerChromatic 1 ≤ 1 ∧ cornerChromatic 2 ≤ 2 ∧ cornerChromatic 3 ≤ 2 ∧
      cornerChromatic 4 ≤ 2 ∧ cornerChromatic 5 ≤ 3 ∧ cornerChromatic 6 ≤ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tables_gridCheck
  exact ⟨chromaticOn_le (isCornerFreeColoring_of_gridCheck h1),
    chromaticOn_le (isCornerFreeColoring_of_gridCheck h2),
    chromaticOn_le (isCornerFreeColoring_of_gridCheck h3),
    chromaticOn_le (isCornerFreeColoring_of_gridCheck h4),
    chromaticOn_le (isCornerFreeColoring_of_gridCheck h5),
    chromaticOn_le (isCornerFreeColoring_of_gridCheck h6)⟩

/-- Lower bounds `1 ≤ χ⁺(m)` for `m ≥ 1`, `2 ≤ χ⁺(m)` for `m ≥ 2`, `3 ≤ χ⁺(m)` for `m ≥ 5`. -/
theorem posCornerChromatic_lower {m : ℕ} :
    (1 ≤ m → 1 ≤ posCornerChromatic m) ∧ (2 ≤ m → 2 ≤ posCornerChromatic m) ∧
      (5 ≤ m → 3 ≤ posCornerChromatic m) := by
  refine ⟨fun hm => lt_posChromaticOn (subset_refl _) (no_posCornerFree_zero_coloring hm),
    fun hm => lt_posChromaticOn (subset_refl _) (fun col h =>
      no_posCornerFree_one_coloring_two col (h.mono (grid_mono hm))),
    fun hm => lt_posChromaticOn (subset_refl _) (fun col h =>
      no_posCornerFree_two_coloring_five col (h.mono (grid_mono hm)))⟩

/-- The positive chromatic number of the grid is at most the corner chromatic number. -/
theorem posCornerChromatic_le_cornerChromatic (m : ℕ) : posCornerChromatic m ≤ cornerChromatic m :=
  posChromaticOn_le_chromaticOn (subset_refl _)

/-- **Exact small corner chromatic numbers.** For `m = 1, …, 6` the `m × m` grid has corner
chromatic number `1, 2, 2, 2, 3, 3`, for both the signed and the positive notion of corner. -/
theorem cornerChromatic_small_values :
    (cornerChromatic 1 = 1 ∧ cornerChromatic 2 = 2 ∧ cornerChromatic 3 = 2 ∧
      cornerChromatic 4 = 2 ∧ cornerChromatic 5 = 3 ∧ cornerChromatic 6 = 3) ∧
    (posCornerChromatic 1 = 1 ∧ posCornerChromatic 2 = 2 ∧ posCornerChromatic 3 = 2 ∧
      posCornerChromatic 4 = 2 ∧ posCornerChromatic 5 = 3 ∧ posCornerChromatic 6 = 3) := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := cornerChromatic_le_tables
  have p1 := posCornerChromatic_le_cornerChromatic 1
  have p2 := posCornerChromatic_le_cornerChromatic 2
  have p3 := posCornerChromatic_le_cornerChromatic 3
  have p4 := posCornerChromatic_le_cornerChromatic 4
  have p5 := posCornerChromatic_le_cornerChromatic 5
  have p6 := posCornerChromatic_le_cornerChromatic 6
  have l1 := (posCornerChromatic_lower (m := 1)).1 le_rfl
  have l2 := (posCornerChromatic_lower (m := 2)).2.1 le_rfl
  have l3 := (posCornerChromatic_lower (m := 3)).2.1 (by norm_num)
  have l4 := (posCornerChromatic_lower (m := 4)).2.1 (by norm_num)
  have l5 := (posCornerChromatic_lower (m := 5)).2.2 le_rfl
  have l6 := (posCornerChromatic_lower (m := 6)).2.2 (by norm_num)
  omega

end SmallValues

end PNP.CFL83BehrendCornerFreeColoringCore
