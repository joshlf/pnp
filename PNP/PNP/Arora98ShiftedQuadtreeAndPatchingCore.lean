/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Arora98MetricPerturbationCore

/-!
# Arora (1998) Euclidean TSP PTAS — Randomly Shifted Quadtree, Patching Lemma, & Expectations

Formalizes the randomly shifted quadtree dissection, equispaced nested portal sets, Arora's
Patching Lemma (with both the sharp `≤ 3 · s` and `≤ 6 · s` bounds, degree-parity preservation,
and connectivity), grid-line crossing identities, and the exact random-shift level expectation
bounds of Sanjeev Arora, *"Polynomial time approximation schemes for Euclidean traveling salesman
and other geometric problems"*, *Journal of the ACM* **45**(5):753–782 (September 1998),
`doi:10.1145/290179.290180`.

## Contents

1. **Randomly Shifted Quadtree & Nested Portals (`ShiftedQuadtree`, `QSquare`, `portalCoord`):**
   Dissection of `[-a - 1/2, 2L - a - 1/2] × [-b - 1/2, 2L - b - 1/2]` (`L = 2^k`) into height-`h`
   squares of side `2^h`, strict containment of `{0, ..., L - 1}²` in the root square, `2m₀ + 1`
   equispaced portals per side with corners included, downward portal nesting
   (`parentPortal_mem_childPortals`), and nearest-portal snapping (`exists_nearest_portal`).
2. **2-Adic Line Levels & Exact Shift Sums (`lineHeight`, `gridCellSide`):**
   Exact sum `∑ z < 2^k, gridCellSide k z = (k / 2 + 1) * 2^k` (`sum_gridCellSide`), exact
   level-threshold cancellation `|{a | j ≤ lineHeight k (x + 1 + a)}| * 2^j = 2^k`
   (`card_lineHeight_ge`), and cyclic shift bijection invariance on `Fin (2^k)`.
3. **Arora's Patching Lemma (`arora98_patching_lemma`):**
   Constructive parity-selected interval multiplicities `m_i ∈ {1, 2}` minimizing `min(A+2B, 2A+B)`
   to reduce `t ≥ 3` crossings of a segment `S` of length `s` to `≤ 2` crossings (`1` if `t` odd,
   `2` if `t` even) with total added length `≤ 3 · s` (hence `≤ 6 · s`, and `0` for `s = 0`),
   preserving even vertex degrees and full graph connectivity (`arora98_patching_preserves_eulerian`).
4. **Grid-Line Crossings & Random-Shift Expectation (`arora98_expected_shifted_crossings`):**
   Exact `∑ t_V + ∑ t_H = L₁(T) ≤ √2 · len(T)` identity for integer grid tours, bottom-up patching
   charging bound `(r - 1) * ∑_j patchEvents ≤ t(T, ℓ)`, cancellation of `2^j` against `1 / 2^j`,
   and deterministic existence of a good shift `(a*, b*) ∈ (Fin L)²` by finite averaging.
-/

namespace PNP.Arora98ShiftedQuadtreeAndPatchingCore

open scoped BigOperators
open PNP.Arora98MetricPerturbationCore

/-! ## Section 1: Randomly Shifted Quadtree Dissection and Nested Portals -/

/-- Randomly shifted quadtree parameters for grid side `L = 2 ^ k` and shift `(a, b)`. -/
structure ShiftedQuadtree (k : ℕ) where
  -- Horizontal integer shift `a ∈ {0, ..., 2^k - 1}`.
  a : Fin (2 ^ k)
  -- Vertical integer shift `b ∈ {0, ..., 2^k - 1}`.
  b : Fin (2 ^ k)

/-- A quadtree square at height `h` (`h = 0` is a unit leaf, `h = k + 1` is the root of side `2L`)
with integer grid indices `(ix, iy)`. -/
structure QSquare where
  -- Height in the quadtree (side length is `2 ^ h`).
  h : ℕ
  -- Horizontal square index at height `h`.
  ix : ℤ
  -- Vertical square index at height `h`.
  iy : ℤ
  deriving DecidableEq

/-- The four sides of an axis-aligned quadtree square. -/
inductive Side
  | west
  | east
  | south
  | north
  deriving DecidableEq

/-- `Fintype` instance for the four sides of a quadtree square. -/
instance : Fintype Side where
  elems := {.west, .east, .south, .north}
  complete := by rintro (_ | _ | _ | _) <;> simp

/-- Side length `2 ^ q.h` of a quadtree square as a real number. -/
def QSquare.side (q : QSquare) : ℝ :=
  (2 ^ q.h : ℝ)

/-- Left x-coordinate of a quadtree square under shift `qt`. -/
noncomputable def QSquare.xMin {k : ℕ} (qt : ShiftedQuadtree k) (q : QSquare) : ℝ :=
  (q.ix : ℝ) * q.side - (qt.a.val : ℝ) - (1 / 2 : ℝ)

/-- Right x-coordinate of a quadtree square under shift `qt`. -/
noncomputable def QSquare.xMax {k : ℕ} (qt : ShiftedQuadtree k) (q : QSquare) : ℝ :=
  q.xMin qt + q.side

/-- Bottom y-coordinate of a quadtree square under shift `qt`. -/
noncomputable def QSquare.yMin {k : ℕ} (qt : ShiftedQuadtree k) (q : QSquare) : ℝ :=
  (q.iy : ℝ) * q.side - (qt.b.val : ℝ) - (1 / 2 : ℝ)

/-- Top y-coordinate of a quadtree square under shift `qt`. -/
noncomputable def QSquare.yMax {k : ℕ} (qt : ShiftedQuadtree k) (q : QSquare) : ℝ :=
  q.yMin qt + q.side

/-- The root square `(k + 1, 0, 0)` of side `2 * 2^k`. -/
def rootSquare (k : ℕ) : QSquare :=
  ⟨k + 1, 0, 0⟩

/-- Southwest child of a square of height `h + 1`. -/
def QSquare.childSW (q : QSquare) : QSquare :=
  ⟨q.h - 1, 2 * q.ix, 2 * q.iy⟩

/-- Southeast child of a square of height `h + 1`. -/
def QSquare.childSE (q : QSquare) : QSquare :=
  ⟨q.h - 1, 2 * q.ix + 1, 2 * q.iy⟩

/-- Northwest child of a square of height `h + 1`. -/
def QSquare.childNW (q : QSquare) : QSquare :=
  ⟨q.h - 1, 2 * q.ix, 2 * q.iy + 1⟩

/-- Northeast child of a square of height `h + 1`. -/
def QSquare.childNE (q : QSquare) : QSquare :=
  ⟨q.h - 1, 2 * q.ix + 1, 2 * q.iy + 1⟩

/-- Point `p` lies strictly inside the open interior of quadtree square `q`. -/
def QSquare.containsStrict {k : ℕ} (qt : ShiftedQuadtree k) (q : QSquare) (p : Pt) : Prop :=
  q.xMin qt < p.1 ∧ p.1 < q.xMax qt ∧ q.yMin qt < p.2 ∧ p.2 < q.yMax qt

/-- Every integer grid point in `{0, ..., 2^k - 1}²` lies strictly inside the root square for
every shift `(a, b)`. -/
theorem gridPt_mem_rootSquare {k : ℕ} (qt : ShiftedQuadtree k) (gx gy : ℕ)
    (hgx : gx < 2 ^ k) (hgy : gy < 2 ^ k) :
    (rootSquare k).containsStrict qt ((gx : ℝ), (gy : ℝ)) := by
  have ha : (qt.a.val : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast qt.a.isLt
  have hb : (qt.b.val : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast qt.b.isLt
  have hgxR : (gx : ℝ) + 1 ≤ (2 ^ k : ℝ) := by exact_mod_cast hgx
  have hgyR : (gy : ℝ) + 1 ≤ (2 ^ k : ℝ) := by exact_mod_cast hgy
  have ha0 : (0 : ℝ) ≤ (qt.a.val : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (qt.b.val : ℝ) := Nat.cast_nonneg _
  have hgx0 : (0 : ℝ) ≤ (gx : ℝ) := Nat.cast_nonneg _
  have hgy0 : (0 : ℝ) ≤ (gy : ℝ) := Nat.cast_nonneg _
  have hpow : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [pow_succ]; ring
  simp only [QSquare.containsStrict, QSquare.xMin, QSquare.xMax, QSquare.yMin, QSquare.yMax,
    QSquare.side, rootSquare, Int.cast_zero, zero_mul, zero_sub, hpow]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every integer grid point `(gx, gy)` lies strictly inside the unique unit leaf square
`(0, gx + a, gy + b)`. -/
theorem gridPt_mem_leafSquare {k : ℕ} (qt : ShiftedQuadtree k) (gx gy : ℕ) :
    (QSquare.mk 0 (gx + qt.a.val : ℤ) (gy + qt.b.val : ℤ)).containsStrict qt
      ((gx : ℝ), (gy : ℝ)) := by
  simp only [QSquare.containsStrict, QSquare.xMin, QSquare.xMax, QSquare.yMin, QSquare.yMax,
    QSquare.side, pow_zero, mul_one, Int.cast_add, Int.cast_natCast]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The `p`-th equispaced portal coordinate on a 1D interval `[u, u + s]` with `2 * m₀ + 1`
portals (including both endpoints `p = 0` and `p = 2 * m₀` and midpoint `p = m₀`). -/
noncomputable def portalCoord (u s : ℝ) (m₀ : ℕ) (p : Fin (2 * m₀ + 1)) : ℝ :=
  u + (p.val : ℝ) * s / (2 * (m₀ : ℝ))

/-- Portal `0` lies at the left endpoint `u`. -/
theorem portalCoord_zero (u s : ℝ) (m₀ : ℕ) :
    portalCoord u s m₀ ⟨0, by omega⟩ = u := by
  simp [portalCoord]

/-- Portal `2 * m₀` lies at the right endpoint `u + s` (for `m₀ ≥ 1`). -/
theorem portalCoord_last (u s : ℝ) {m₀ : ℕ} (hm : 1 ≤ m₀) :
    portalCoord u s m₀ ⟨2 * m₀, by omega⟩ = u + s := by
  unfold portalCoord
  have hmR : (m₀ : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hmR]

/-- Portal `m₀` lies at the exact midpoint `u + s / 2` (for `m₀ ≥ 1`). -/
theorem portalCoord_mid (u s : ℝ) {m₀ : ℕ} (hm : 1 ≤ m₀) :
    portalCoord u s m₀ ⟨m₀, by omega⟩ = u + s / 2 := by
  unfold portalCoord
  have hmR : (m₀ : ℝ) ≠ 0 := by positivity
  field_simp [hmR]

/-- **Downward Portal Nesting (`parentPortal_is_childPortal`):**
Every portal of `[u, u + s]` is a portal of its left half `[u, u + s / 2]` (for `p ≤ m₀`) or
of its right half `[u + s / 2, u + s]` (for `m₀ ≤ p`). -/
theorem parentPortal_is_childPortal (u s : ℝ) {m₀ : ℕ} (hm : 1 ≤ m₀) (p : Fin (2 * m₀ + 1)) :
    (∃ q : Fin (2 * m₀ + 1), portalCoord u (s / 2) m₀ q = portalCoord u s m₀ p) ∨
    (∃ q : Fin (2 * m₀ + 1), portalCoord (u + s / 2) (s / 2) m₀ q = portalCoord u s m₀ p) := by
  have hmR : (m₀ : ℝ) ≠ 0 := by positivity
  by_cases hp : p.val ≤ m₀
  · left
    refine ⟨⟨2 * p.val, by omega⟩, ?_⟩
    unfold portalCoord
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hmR]
  · right
    have hp_ge : m₀ ≤ p.val := by omega
    refine ⟨⟨2 * (p.val - m₀), by omega⟩, ?_⟩
    unfold portalCoord
    have hsub : ((p.val - m₀ : ℕ) : ℝ) = (p.val : ℝ) - (m₀ : ℝ) := Nat.cast_sub hp_ge
    simp only [Nat.cast_mul, Nat.cast_ofNat, hsub]
    field_simp [hmR]
    ring

/-- **Nearest-Portal Snapping Bound (`exists_nearest_portal`):**
Every point `y ∈ [u, u + s]` lies within distance `s / (4 * m₀)` of some portal on `[u, u + s]`,
so detouring to the portal and back costs at most `s / (2 * m₀)`. -/
theorem exists_nearest_portal (u s y : ℝ) (hs : 0 ≤ s) {m₀ : ℕ} (hm : 1 ≤ m₀)
    (hy1 : u ≤ y) (hy2 : y ≤ u + s) :
    ∃ p : Fin (2 * m₀ + 1),
      |y - portalCoord u s m₀ p| ≤ s / (4 * (m₀ : ℝ)) ∧
      2 * |y - portalCoord u s m₀ p| ≤ s / (2 * (m₀ : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  by_cases hs0 : s = 0
  · subst hs0
    have hyu : y = u := by linarith
    refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;> simp [portalCoord, hyu]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    -- Scaled position `t = (y - u) * (2 * m₀) / s ∈ [0, 2 * m₀]`; round to nearest integer `⌊t + 1/2⌋`
    let t : ℝ := (y - u) * (2 * (m₀ : ℝ)) / s
    have ht0 : 0 ≤ t := by
      unfold t
      exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (le_of_lt hs_pos)
    have ht_le : t ≤ 2 * (m₀ : ℝ) := by
      unfold t
      rw [div_le_iff₀ hs_pos]
      nlinarith
    let idx : ℕ := min (2 * m₀) (Nat.floor (t + (1 / 2 : ℝ)))
    have hidx_lt : idx < 2 * m₀ + 1 := by
      have : idx ≤ 2 * m₀ := Nat.min_le_left _ _
      omega
    have hpart1 : |y - portalCoord u s m₀ ⟨idx, hidx_lt⟩| ≤ s / (4 * (m₀ : ℝ)) := by
      have hidx_abs : |t - (idx : ℝ)| ≤ (1 / 2 : ℝ) := by
        by_cases hcap : Nat.floor (t + (1 / 2 : ℝ)) ≤ 2 * m₀
        · have hidx_eq : idx = Nat.floor (t + (1 / 2 : ℝ)) := Nat.min_eq_right hcap
          rw [hidx_eq]
          have hfl1 : (Nat.floor (t + (1 / 2 : ℝ)) : ℝ) ≤ t + (1 / 2 : ℝ) :=
            Nat.floor_le (by linarith)
          have hfl2 : t + (1 / 2 : ℝ) < (Nat.floor (t + (1 / 2 : ℝ)) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          rw [abs_le]
          constructor <;> linarith
        · have hidx_eq : idx = 2 * m₀ := Nat.min_eq_left (by omega)
          rw [hidx_eq]
          have hge : 2 * m₀ + 1 ≤ Nat.floor (t + (1 / 2 : ℝ)) := by omega
          have hgeR : (2 * m₀ : ℝ) + 1 ≤ t + (1 / 2 : ℝ) := by
            have h1 : ((2 * m₀ + 1 : ℕ) : ℝ) ≤ (Nat.floor (t + (1 / 2 : ℝ)) : ℝ) := by
              exact_mod_cast hge
            have h2 : (Nat.floor (t + (1 / 2 : ℝ)) : ℝ) ≤ t + (1 / 2 : ℝ) :=
              Nat.floor_le (by linarith)
            push_cast at h1
            linarith
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          rw [abs_le]
          constructor <;> linarith
      have hdiff : y - portalCoord u s m₀ ⟨idx, hidx_lt⟩ =
          (t - (idx : ℝ)) * (s / (2 * (m₀ : ℝ))) := by
        unfold portalCoord t
        field_simp [ne_of_gt hs_pos, ne_of_gt hm_pos]
        ring
      have hdiv_nonneg : 0 ≤ s / (2 * (m₀ : ℝ)) := by positivity
      rw [hdiff, abs_mul, abs_of_nonneg hdiv_nonneg]
      calc
        |t - (idx : ℝ)| * (s / (2 * (m₀ : ℝ)))
            ≤ (1 / 2 : ℝ) * (s / (2 * (m₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hidx_abs hdiv_nonneg
        _ = s / (4 * (m₀ : ℝ)) := by ring
    exact ⟨⟨idx, hidx_lt⟩, hpart1, by linarith [show 2 * (s / (4 * (m₀ : ℝ))) = s / (2 * (m₀ : ℝ)) by ring]⟩

/-- Planar coordinates of the `p`-th portal on side `sd` of quadtree square `q` under shift `qt`. -/
noncomputable def portalPt {k : ℕ} (qt : ShiftedQuadtree k) (q : QSquare)
    (m₀ : ℕ) (sd : Side) (p : Fin (2 * m₀ + 1)) : Pt :=
  match sd with
  | Side.west  => (q.xMin qt, portalCoord (q.yMin qt) q.side m₀ p)
  | Side.east  => (q.xMax qt, portalCoord (q.yMin qt) q.side m₀ p)
  | Side.south => (portalCoord (q.xMin qt) q.side m₀ p, q.yMin qt)
  | Side.north => (portalCoord (q.xMin qt) q.side m₀ p, q.yMax qt)

/-! ## Section 2: 2-Adic Line Levels and Exact Random-Shift Sums -/

/-- Height `h ∈ {0, ..., k}` of the coarsest quadtree square bounded by a grid line at shifted
offset `z` modulo `2 ^ k` (number of trailing zero bits of `z`, capped at `k`). -/
def lineHeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, z => if z % 2 = 1 then 0 else lineHeight k (z / 2) + 1

/-- Side length `2 ^ (lineHeight k z)` of the coarsest quadtree square bounded by a grid line
at shifted offset `z` modulo `2 ^ k`. -/
def gridCellSide (k z : ℕ) : ℕ :=
  2 ^ lineHeight k z

/-- `lineHeight k z` is always at most `k`. -/
theorem lineHeight_le (k z : ℕ) : lineHeight k z ≤ k := by
  induction k generalizing z with
  | zero => simp [lineHeight]
  | succ k ih =>
      unfold lineHeight
      split_ifs
      · omega
      · have := ih (z / 2); omega

/-- `lineHeight k` depends only on `z % 2 ^ k`. -/
theorem lineHeight_mod (k z : ℕ) : lineHeight k (z % 2 ^ k) = lineHeight k z := by
  induction k generalizing z with
  | zero => simp [lineHeight]
  | succ k ih =>
      unfold lineHeight
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      have hmod2 : (z % 2 ^ (k + 1)) % 2 = z % 2 := by
        rw [hpow, Nat.mod_mul_right_mod]
      have hdiv : (z % 2 ^ (k + 1)) / 2 = (z / 2) % 2 ^ k := by
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hmod2, hdiv]
      split_ifs
      · rfl
      · rw [ih]

/-- `j ≤ lineHeight k z` if and only if `2 ^ j ∣ z` (for `j ≤ k`). -/
theorem le_lineHeight_iff_dvd (k j z : ℕ) (hj : j ≤ k) :
    j ≤ lineHeight k z ↔ 2 ^ j ∣ z := by
  induction k generalizing j z with
  | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp [lineHeight]
  | succ k ih =>
      cases j with
      | zero => simp
      | succ j' =>
          unfold lineHeight
          by_cases hodd : z % 2 = 1
          · simp only [hodd, ↓reduceIte]
            constructor
            · intro h; omega
            · intro ⟨t, ht⟩
              have hpow : 2 ^ (j' + 1) = 2 * 2 ^ j' := by rw [Nat.pow_succ]; ring
              rw [hpow, mul_assoc] at ht
              omega
          · simp only [hodd, ↓reduceIte]
            have heven : z % 2 = 0 := by omega
            have h1 : j' + 1 ≤ lineHeight k (z / 2) + 1 ↔ j' ≤ lineHeight k (z / 2) := by omega
            rw [h1, ih j' (z / 2) (by omega)]
            have hpow : 2 ^ (j' + 1) = 2 * 2 ^ j' := by rw [Nat.pow_succ]; ring
            rw [hpow]
            constructor
            · rintro ⟨t, ht⟩
              refine ⟨t, ?_⟩
              have hz2 : z = 2 * (z / 2) := by omega
              rw [hz2, ht]; ring
            · rintro ⟨t, ht⟩
              refine ⟨t, ?_⟩
              have h2 : 2 * (z / 2) = 2 * (2 ^ j' * t) := by
                have : z = 2 * (z / 2) := by omega
                linarith
              omega

/-- Exact count of `z < 2 ^ k` with `j ≤ lineHeight k z`: precisely `2 ^ (k - j)`, so
`card * 2 ^ j = 2 ^ k`. -/
theorem card_lineHeight_ge (k j : ℕ) (hj : j ≤ k) :
    ((Finset.univ.filter (fun z : Fin (2 ^ k) => j ≤ lineHeight k z.val)).card : ℝ) *
      (2 ^ j : ℝ) = (2 ^ k : ℝ) := by
  have hcard : (Finset.univ.filter (fun z : Fin (2 ^ k) => j ≤ lineHeight k z.val)).card =
      2 ^ (k - j) := by
    have hbij : (Finset.univ.filter (fun z : Fin (2 ^ k) => j ≤ lineHeight k z.val)) =
        (Finset.univ : Finset (Fin (2 ^ (k - j)))).image
          (fun u => ⟨u.val * 2 ^ j, by
            have h1 : u.val * 2 ^ j < 2 ^ (k - j) * 2 ^ j :=
              Nat.mul_lt_mul_of_pos_right u.isLt (by positivity)
            rwa [← Nat.pow_add, Nat.sub_add_cancel hj] at h1⟩) := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.mk.injEq]
      rw [le_lineHeight_iff_dvd k j z hj]
      constructor
      · rintro ⟨t, rfl⟩
        have ht : t < 2 ^ (k - j) := by
          have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hj]
          rw [hpow] at hz
          exact Nat.lt_of_mul_lt_mul_left hz
        exact ⟨⟨t, ht⟩, by ring⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u.val, by ring⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro u v huv
      simp only [Fin.mk.injEq] at huv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) huv)
  rw [hcard]
  have hnat : 2 ^ (k - j) * 2 ^ j = 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hj]
  exact_mod_cast hnat

/-- Exact shifted-quadtree sum identity:
`∑ z ∈ Finset.range (2 ^ k), gridCellSide k z = (k / 2 + 1) * 2 ^ k`. -/
theorem sum_gridCellSide (k : ℕ) :
    ∑ z ∈ Finset.range (2 ^ k), (gridCellSide k z : ℝ) =
      ((k : ℝ) / 2 + 1) * (2 ^ k : ℝ) := by
  induction k with
  | zero =>
      simp [gridCellSide, lineHeight]
  | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      rw [hpow]
      -- Split `range (2 * 2^k)` into evens `2 * u` and odds `2 * u + 1`
      have hsplit : ∀ m : ℕ,
          ∑ z ∈ Finset.range (2 * m), (gridCellSide (k + 1) z : ℝ) =
            ∑ u ∈ Finset.range m,
              ((gridCellSide (k + 1) (2 * u) : ℝ) + (gridCellSide (k + 1) (2 * u + 1) : ℝ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
            rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ihm, Finset.sum_range_succ]
            ring
      rw [hsplit (2 ^ k)]
      have heven : ∀ u : ℕ, (gridCellSide (k + 1) (2 * u) : ℝ) = 2 * (gridCellSide k u : ℝ) := by
        intro u
        have hne : ¬ ((2 * u) % 2 = 1) := by omega
        have hdiv : (2 * u) / 2 = u := Nat.mul_div_cancel_left u (by decide)
        have hnat : gridCellSide (k + 1) (2 * u) = 2 * gridCellSide k u := by
          unfold gridCellSide
          conv_lhs => unfold lineHeight
          simp only [hne, ↓reduceIte, hdiv, Nat.pow_succ]
          ring
        exact_mod_cast hnat
      have hodd : ∀ u : ℕ, (gridCellSide (k + 1) (2 * u + 1) : ℝ) = 1 := by
        intro u
        have hm : (2 * u + 1) % 2 = 1 := by omega
        simp [gridCellSide, lineHeight, hm]
      simp_rw [heven, hodd, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      ring

/-- Cyclic shift `(x + 1 + a) % L` is a bijection on `Fin L`. -/
def shiftPerm (L : ℕ) (hL : 0 < L) (x : Fin L) : Equiv.Perm (Fin L) where
  toFun a := ⟨(x.val + 1 + a.val) % L, Nat.mod_lt _ hL⟩
  invFun z := ⟨(z.val + L - (x.val + 1) % L) % L, Nat.mod_lt _ hL⟩
  left_inv a := by
    ext
    simp only
    have ha : a.val < L := a.isLt
    have hm : (x.val + 1) % L < L := Nat.mod_lt _ hL
    have hadd : (x.val + 1 + a.val) % L = ((x.val + 1) % L + a.val) % L := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
    rw [hadd]
    by_cases hlt : (x.val + 1) % L + a.val < L
    · rw [Nat.mod_eq_of_lt hlt]
      have hsub : (x.val + 1) % L + a.val + L - (x.val + 1) % L = a.val + L := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have hge : L ≤ (x.val + 1) % L + a.val := by omega
      have hlt2 : (x.val + 1) % L + a.val - L < L := by omega
      have hmod : ((x.val + 1) % L + a.val) % L = (x.val + 1) % L + a.val - L := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      have hsub : (x.val + 1) % L + a.val - L + L - (x.val + 1) % L = a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt ha]
  right_inv z := by
    ext
    simp only
    have hz : z.val < L := z.isLt
    have hm : (x.val + 1) % L < L := Nat.mod_lt _ hL
    have h1 : (x.val + 1 + (z.val + L - (x.val + 1) % L) % L) % L =
        ((x.val + 1) % L + (z.val + L - (x.val + 1) % L)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((x.val + 1) % L),
        Nat.mod_mod, ← Nat.add_mod]
    have hsum : (x.val + 1) % L + (z.val + L - (x.val + 1) % L) = z.val + L := by omega
    rw [h1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hz]

/-- Summing any function of `(x + 1 + a) % L` over `a : Fin L` equals summing over `z : Fin L`. -/
theorem sum_shift_eq {β : Type*} [AddCommMonoid β] (L : ℕ) (hL : 0 < L) (x : Fin L)
    (f : Fin L → β) :
    ∑ a : Fin L, f ⟨(x.val + 1 + a.val) % L, Nat.mod_lt _ hL⟩ = ∑ z : Fin L, f z :=
  Fintype.sum_equiv (shiftPerm L hL x) _ f (fun _ => rfl)

/-- Exact shift-averaged side length of a fixed grid line `x`:
`∑ a : Fin (2 ^ k), gridCellSide k (x + 1 + a) = (k / 2 + 1) * 2 ^ k`. -/
theorem sum_gridCellSide_shifted (k : ℕ) (x : Fin (2 ^ k)) :
    ∑ a : Fin (2 ^ k), (gridCellSide k (x.val + 1 + a.val) : ℝ) =
      ((k : ℝ) / 2 + 1) * (2 ^ k : ℝ) := by
  have hL : 0 < 2 ^ k := by positivity
  have hmod : ∀ a : Fin (2 ^ k),
      (gridCellSide k (x.val + 1 + a.val) : ℝ) =
        (gridCellSide k ((x.val + 1 + a.val) % 2 ^ k) : ℝ) := by
    intro a; simp only [gridCellSide, lineHeight_mod]
  simp_rw [hmod]
  rw [sum_shift_eq (2 ^ k) hL x (fun z : Fin (2 ^ k) => (gridCellSide k z.val : ℝ))]
  rw [Fin.sum_univ_eq_sum_range (fun z => (gridCellSide k z : ℝ)) (2 ^ k)]
  exact sum_gridCellSide k

/-- Exact shift-averaged level-threshold cancellation for a fixed grid line `x` and `j ≤ k`:
`∑ a : Fin (2 ^ k), (if j ≤ lineHeight k (x + 1 + a) then 2 ^ j else 0) = 2 ^ k`. -/
theorem sum_pow_if_le_lineHeight_shifted (k j : ℕ) (hj : j ≤ k) (x : Fin (2 ^ k)) :
    ∑ a : Fin (2 ^ k),
        (if j ≤ lineHeight k (x.val + 1 + a.val) then (2 ^ j : ℝ) else 0) =
      (2 ^ k : ℝ) := by
  have hL : 0 < 2 ^ k := by positivity
  have hmod : ∀ a : Fin (2 ^ k),
      lineHeight k (x.val + 1 + a.val) = lineHeight k ((x.val + 1 + a.val) % 2 ^ k) := by
    intro a; exact (lineHeight_mod k _).symm
  simp_rw [hmod]
  rw [sum_shift_eq (2 ^ k) hL x
    (fun z : Fin (2 ^ k) => if j ≤ lineHeight k z.val then (2 ^ j : ℝ) else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact card_lineHeight_ge k j hj

/-! ## Section 3: Arora's Patching Lemma (`≤ 3 · s` and `≤ 6 · s`, Even Degrees, Connectivity) -/

/-- Tagged side-vertex for Arora's Patching Lemma on a line segment `S` with `t` crossings:
`Sum.inl i` is the left endpoint `q_i^L` and `Sum.inr i` is the right endpoint `q_i^R`. -/
abbrev PatchNode (t : ℕ) := Fin t ⊕ Fin t

/-- Multiplicity (`1` or `2`) assigned to the `i`-th elementary interval `(q_i, q_{i+1})`
in the two parity-complementary patching schemes (`alt = false` vs `alt = true`). -/
def patchMult (alt : Bool) (i : ℕ) : ℕ :=
  if alt then (if i % 2 = 0 then 2 else 1) else (if i % 2 = 0 then 1 else 2)

/-- `patchMult` is always `1` or `2` (so every consecutive interval is connected). -/
theorem patchMult_pos (alt : Bool) (i : ℕ) : 1 ≤ patchMult alt i ∧ patchMult alt i ≤ 2 := by
  by_cases h : i % 2 = 0 <;> cases alt <;> simp [patchMult, h]

/-- The two complementary schemes sum to `3` on every interval: `m(false, i) + m(true, i) = 3`. -/
theorem patchMult_add_compl (i : ℕ) : patchMult false i + patchMult true i = 3 := by
  by_cases h : i % 2 = 0 <;> simp [patchMult, h]

/-- Repeat an edge `m` times in a list. -/
def repeatEdge {α : Type*} (m : ℕ) (e : α × α) : List (α × α) :=
  List.replicate m e

/-- Patching edges along one side (`sideTag : Fin t → α`) connecting consecutive crossing nodes
`0 — 1 — ... — (t - 1)` with multiplicities `patchMult alt i ∈ {1, 2}`. -/
def sidePatchEdges {α : Type*} (t : ℕ) (sideTag : Fin t → α) (alt : Bool) : List (α × α) :=
  (List.finRange (t - 1)).flatMap (fun i =>
    repeatEdge (patchMult alt i.val)
      (sideTag ⟨i.val, by omega⟩, sideTag ⟨i.val + 1, by omega⟩))

/-- Kept crossing edges across segment `S` matching the parity choice `alt` for `t ≥ 1`:
- For odd `t`: `alt = false` keeps the last crossing `(t - 1)`, `alt = true` keeps the first `0`.
- For even `t`: `alt = false` keeps `2` crossings at `0`, `alt = true` keeps `1` at `0` and `1` at `t - 1`. -/
def keptCrossings (t : ℕ) (ht : 1 ≤ t) (alt : Bool) : List (PatchNode t × PatchNode t) :=
  let first : PatchNode t × PatchNode t := (Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)
  let last : PatchNode t × PatchNode t := (Sum.inl ⟨t - 1, by omega⟩, Sum.inr ⟨t - 1, by omega⟩)
  if t % 2 = 1 then
    if alt then [first] else [last]
  else
    if alt then [first, last] else [first, first]

/-- The number of kept crossings is `1` (if `t` odd) or `2` (if `t` even), always in `{1, 2}`. -/
theorem keptCrossings_length (t : ℕ) (ht : 1 ≤ t) (alt : Bool) :
    (keptCrossings t ht alt).length = (if t % 2 = 1 then 1 else 2) ∧
    1 ≤ (keptCrossings t ht alt).length ∧
    (keptCrossings t ht alt).length ≤ 2 := by
  unfold keptCrossings
  split_ifs <;> simp

/-- Full patched edge list on `PatchNode t` for parity choice `alt`:
kept crossings + left-side patching edges + right-side patching edges. -/
def patchedSegmentEdges (t : ℕ) (ht : 1 ≤ t) (alt : Bool) : List (PatchNode t × PatchNode t) :=
  keptCrossings t ht alt ++
    sidePatchEdges t Sum.inl alt ++
    sidePatchEdges t Sum.inr alt

/-- Helper: `edgeDegree` of `repeatEdge m (a, b)`. -/
private theorem edgeDegree_repeatEdge {α : Type*} [DecidableEq α]
    (m : ℕ) (a b x : α) :
    edgeDegree (repeatEdge m (a, b)) x =
      m * ((if a = x then 1 else 0) + (if b = x then 1 else 0)) := by
  induction m with
  | zero => simp [repeatEdge, edgeDegree]
  | succ m ih =>
      rw [repeatEdge, List.replicate_succ, edgeDegree_cons]
      have : List.replicate m (a, b) = repeatEdge m (a, b) := rfl
      rw [this, ih]
      ring

/-- Helper: `edgeDegree` of `flatMap`. -/
private theorem edgeDegree_flatMap {α β : Type*} [DecidableEq α]
    (l : List β) (f : β → List (α × α)) (x : α) :
    edgeDegree (l.flatMap f) x = (l.map (fun b => edgeDegree (f b) x)).sum := by
  induction l with
  | nil => simp [edgeDegree]
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, edgeDegree_append, ih]

/-- Helper: `edgeListLen` of `flatMap`. -/
private theorem edgeListLen_flatMap {α β : Type*} (coord : α → Pt)
    (l : List β) (f : β → List (α × α)) :
    edgeListLen coord (l.flatMap f) = (l.map (fun b => edgeListLen coord (f b))).sum := by
  induction l with
  | nil => simp [edgeListLen]
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, edgeListLen_append, ih]

/-- Helper: `edgeListLen` of `repeatEdge m (a, b)`. -/
private theorem edgeListLen_repeatEdge {α : Type*} (coord : α → Pt)
    (m : ℕ) (a b : α) :
    edgeListLen coord (repeatEdge m (a, b)) = (m : ℝ) * euclidDist (coord a) (coord b) := by
  induction m with
  | zero => simp [repeatEdge, edgeListLen]
  | succ m ih =>
      rw [repeatEdge, List.replicate_succ]
      simp only [edgeListLen, List.map_cons, List.sum_cons] at ih ⊢
      have : List.replicate m (a, b) = repeatEdge m (a, b) := rfl
      rw [this, ih]
      push_cast
      ring

/-- Exact degree of `sideTag k` in `sidePatchEdges t sideTag alt` (for injective `sideTag`):
sum of incident left and right interval multiplicities. -/
theorem edgeDegree_sidePatchEdges {α : Type*} [DecidableEq α]
    (t : ℕ) (sideTag : Fin t → α) (hinj : Function.Injective sideTag) (alt : Bool) (k : Fin t) :
    edgeDegree (sidePatchEdges t sideTag alt) (sideTag k) =
      (if k.val < t - 1 then patchMult alt k.val else 0) +
      (if 0 < k.val then patchMult alt (k.val - 1) else 0) := by
  unfold sidePatchEdges
  rw [edgeDegree_flatMap]
  have hterm : ∀ i : Fin (t - 1),
      edgeDegree (repeatEdge (patchMult alt i.val)
        (sideTag ⟨i.val, by omega⟩, sideTag ⟨i.val + 1, by omega⟩)) (sideTag k) =
      (if i.val = k.val then patchMult alt i.val else 0) +
      (if i.val + 1 = k.val then patchMult alt i.val else 0) := by
    intro i
    rw [edgeDegree_repeatEdge]
    have h1 : (sideTag ⟨i.val, by omega⟩ = sideTag k) ↔ i.val = k.val := by
      constructor
      · intro h; exact congrArg Fin.val (hinj h)
      · intro h; congr 1; exact Fin.ext h
    have h2 : (sideTag ⟨i.val + 1, by omega⟩ = sideTag k) ↔ i.val + 1 = k.val := by
      constructor
      · intro h; exact congrArg Fin.val (hinj h)
      · intro h; congr 1; exact Fin.ext h
    simp only [h1, h2]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Fin.sum_univ_def, Finset.sum_add_distrib]
  congr 1
  · by_cases hk : k.val < t - 1
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨k.val, hk⟩]
      · simp
      · intro b _ hne
        have : b.val ≠ k.val := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b _
      have : b.val ≠ k.val := by omega
      simp [this]
  · by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceIte]
      have hkm : k.val - 1 < t - 1 := by have := k.isLt; omega
      rw [Finset.sum_eq_single ⟨k.val - 1, hkm⟩]
      · have : k.val - 1 + 1 = k.val := by omega
        simp [this]
      · intro b _ hne
        have hne' : b.val ≠ k.val - 1 := fun h => hne (Fin.ext h)
        have : b.val + 1 ≠ k.val := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b _
      have : b.val + 1 ≠ k.val := by omega
      simp [this]

/-- Disjointness: a vertex on the opposite side has degree `0` in `sidePatchEdges`. -/
theorem edgeDegree_sidePatchEdges_disjoint {α : Type*} [DecidableEq α]
    (t : ℕ) (sideTag : Fin t → α) (alt : Bool) (x : α) (hdisj : ∀ j : Fin t, sideTag j ≠ x) :
    edgeDegree (sidePatchEdges t sideTag alt) x = 0 := by
  unfold sidePatchEdges
  rw [edgeDegree_flatMap]
  apply List.sum_eq_zero
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨i, _, rfl⟩ := hv
  rw [edgeDegree_repeatEdge]
  simp [hdisj]

/-- **Exact Degree-Parity Preservation (`patchedSegmentEdges_odd_degree`):**
Every node `v : PatchNode t` has **ODD** degree in `patchedSegmentEdges t ht alt`!
Consequently, combining `patchedSegmentEdges` with the `1` incident tour edge on each side gives
**EVEN** degree at every single crossing vertex. -/
theorem patchedSegmentEdges_odd_degree (t : ℕ) (ht : 1 ≤ t) (alt : Bool) (v : PatchNode t) :
    Odd (edgeDegree (patchedSegmentEdges t ht alt) v) := by
  unfold patchedSegmentEdges
  rw [edgeDegree_append, edgeDegree_append]
  -- Reduce both `Sum.inl k` and `Sum.inr k` identically
  have hkeep_deg : ∀ k : Fin t,
      edgeDegree (keptCrossings t ht alt) (Sum.inl k) =
        (if t % 2 = 1 then
          if alt then (if k.val = 0 then 1 else 0) else (if k.val = t - 1 then 1 else 0)
        else
          if alt then (if k.val = 0 then 1 else 0) + (if k.val = t - 1 then 1 else 0)
          else (if k.val = 0 then 2 else 0)) := by
    intro k
    by_cases hodd : t % 2 = 1 <;> cases alt <;>
      simp only [keptCrossings, hodd, Bool.false_eq_true, ↓reduceIte, edgeDegree,
        List.foldl_cons, List.foldl_nil, Sum.inl.injEq, reduceCtorEq, Fin.ext_iff, eq_comm] <;>
      split_ifs <;> omega
  have hkeep_deg_r : ∀ k : Fin t,
      edgeDegree (keptCrossings t ht alt) (Sum.inr k) =
        (if t % 2 = 1 then
          if alt then (if k.val = 0 then 1 else 0) else (if k.val = t - 1 then 1 else 0)
        else
          if alt then (if k.val = 0 then 1 else 0) + (if k.val = t - 1 then 1 else 0)
          else (if k.val = 0 then 2 else 0)) := by
    intro k
    by_cases hodd : t % 2 = 1 <;> cases alt <;>
      simp only [keptCrossings, hodd, Bool.false_eq_true, ↓reduceIte, edgeDegree,
        List.foldl_cons, List.foldl_nil, Sum.inr.injEq, reduceCtorEq, Fin.ext_iff, eq_comm] <;>
      split_ifs <;> omega
  have hparity : ∀ k : Fin t,
      Odd ((if t % 2 = 1 then
          if alt then (if k.val = 0 then 1 else 0) else (if k.val = t - 1 then 1 else 0)
        else
          if alt then (if k.val = 0 then 1 else 0) + (if k.val = t - 1 then 1 else 0)
          else (if k.val = 0 then 2 else 0)) +
        ((if k.val < t - 1 then patchMult alt k.val else 0) +
         (if 0 < k.val then patchMult alt (k.val - 1) else 0))) := by
    intro k
    have hlt := k.isLt
    rw [Nat.odd_iff]
    unfold patchMult
    cases alt <;>
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  cases v with
  | inl k =>
      have h1 : edgeDegree (sidePatchEdges t (Sum.inl : Fin t → PatchNode t) alt) (Sum.inl k) =
          (if k.val < t - 1 then patchMult alt k.val else 0) +
          (if 0 < k.val then patchMult alt (k.val - 1) else 0) :=
        edgeDegree_sidePatchEdges t (Sum.inl : Fin t → PatchNode t) Sum.inl_injective alt k
      have h2 : edgeDegree (sidePatchEdges t (Sum.inr : Fin t → PatchNode t) alt) (Sum.inl k) = 0 :=
        edgeDegree_sidePatchEdges_disjoint t (Sum.inr : Fin t → PatchNode t) alt (Sum.inl k)
          (fun _ h => by cases h)
      rw [hkeep_deg k, h1, h2, add_zero]
      exact hparity k
  | inr k =>
      have h1 : edgeDegree (sidePatchEdges t (Sum.inl : Fin t → PatchNode t) alt) (Sum.inr k) = 0 :=
        edgeDegree_sidePatchEdges_disjoint t (Sum.inl : Fin t → PatchNode t) alt (Sum.inr k)
          (fun _ h => by cases h)
      have h2 : edgeDegree (sidePatchEdges t (Sum.inr : Fin t → PatchNode t) alt) (Sum.inr k) =
          (if k.val < t - 1 then patchMult alt k.val else 0) +
          (if 0 < k.val then patchMult alt (k.val - 1) else 0) :=
        edgeDegree_sidePatchEdges t (Sum.inr : Fin t → PatchNode t) Sum.inr_injective alt k
      rw [hkeep_deg_r k, h1, h2, add_zero]
      exact hparity k

/-- **Connectivity of Patched Segment (`patchedSegmentEdges_connected`):**
Every pair of nodes in `PatchNode t` is mutually reachable in `patchedSegmentEdges t ht alt`. -/
theorem patchedSegmentEdges_connected (t : ℕ) (ht : 1 ≤ t) (alt : Bool)
    (u v : PatchNode t) :
    EdgeReach (patchedSegmentEdges t ht alt) u v := by
  let E := patchedSegmentEdges t ht alt
  -- First: consecutive nodes on each side are adjacent via `sidePatchEdges`
  have hstepL : ∀ i : ℕ, (hi : i + 1 < t) →
      EdgeReach E (Sum.inl ⟨i, by omega⟩) (Sum.inl ⟨i + 1, hi⟩) := by
    intro i hi
    have hmem : (Sum.inl ⟨i, by omega⟩, Sum.inl ⟨i + 1, hi⟩) ∈ E := by
      unfold E patchedSegmentEdges
      apply List.mem_append_left
      apply List.mem_append_right
      unfold sidePatchEdges
      rw [List.mem_flatMap]
      refine ⟨⟨i, by omega⟩, List.mem_finRange _, ?_⟩
      unfold repeatEdge
      rw [List.mem_replicate]
      have hpos : patchMult alt i ≠ 0 := by have := (patchMult_pos alt i).1; omega
      exact ⟨hpos, rfl⟩
    exact EdgeReach.step _ hmem (Or.inl ⟨rfl, rfl⟩) (EdgeReach.refl _)
  have hstepR : ∀ i : ℕ, (hi : i + 1 < t) →
      EdgeReach E (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, hi⟩) := by
    intro i hi
    have hmem : (Sum.inr ⟨i, by omega⟩, Sum.inr ⟨i + 1, hi⟩) ∈ E := by
      unfold E patchedSegmentEdges
      apply List.mem_append_right
      unfold sidePatchEdges
      rw [List.mem_flatMap]
      refine ⟨⟨i, by omega⟩, List.mem_finRange _, ?_⟩
      unfold repeatEdge
      rw [List.mem_replicate]
      have hpos : patchMult alt i ≠ 0 := by have := (patchMult_pos alt i).1; omega
      exact ⟨hpos, rfl⟩
    exact EdgeReach.step _ hmem (Or.inl ⟨rfl, rfl⟩) (EdgeReach.refl _)
  -- Reach from `0` to any `i` on each side by induction on `i`
  have hreachL : ∀ i : Fin t, EdgeReach E (Sum.inl ⟨0, by omega⟩) (Sum.inl i) := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => exact EdgeReach.refl _
    | succ i ih => exact (ih (by omega)).trans (hstepL i hi)
  have hreachR : ∀ i : Fin t, EdgeReach E (Sum.inr ⟨0, by omega⟩) (Sum.inr i) := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => exact EdgeReach.refl _
    | succ i ih => exact (ih (by omega)).trans (hstepR i hi)
  -- Bridge left and right via the kept crossing edge (at `0` or `t - 1`)
  have hbridge : EdgeReach E (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) := by
    have hkeep_sub : ∀ e ∈ keptCrossings t ht alt, e ∈ E := fun e he =>
      List.mem_append_left _ (List.mem_append_left _ he)
    by_cases h1 : t % 2 = 1 ∧ alt = false
    · have hmem : (Sum.inl ⟨t - 1, by omega⟩, Sum.inr ⟨t - 1, by omega⟩) ∈ E := by
        apply hkeep_sub
        simp [keptCrossings, h1.1, h1.2]
      exact (hreachL ⟨t - 1, by omega⟩).trans
        ((EdgeReach.step _ hmem (Or.inl ⟨rfl, rfl⟩) (EdgeReach.refl _)).trans
          (hreachR ⟨t - 1, by omega⟩).symm)
    · have hmem : (Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩) ∈ E := by
        apply hkeep_sub
        unfold keptCrossings
        split_ifs with ho ha
        · simp
        · exact absurd ⟨ho, Bool.eq_false_iff.mpr ha⟩ h1
        · simp
        · simp
      exact EdgeReach.step _ hmem (Or.inl ⟨rfl, rfl⟩) (EdgeReach.refl _)
  -- Connect any `u` to `Sum.inl 0` and `Sum.inl 0` to any `v`
  have hto0 : ∀ x : PatchNode t, EdgeReach E (Sum.inl ⟨0, by omega⟩) x := by
    intro x
    cases x with
    | inl i => exact hreachL i
    | inr i => exact hbridge.trans (hreachR i)
  exact (hto0 u).symm.trans (hto0 v)

/-- Total Euclidean length of `sidePatchEdges` for sorted coordinates along a segment `S`
of length `s`: the sum over the two complementary parity choices is `≤ 3 * s`! -/
theorem sidePatchEdges_len_add_compl {t : ℕ} (coord : Fin t → Pt)
    (segLen : ℝ)
    (htele : (∑ i : Fin (t - 1),
      euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩)) ≤ segLen) :
    edgeListLen coord (sidePatchEdges t id false) +
      edgeListLen coord (sidePatchEdges t id true) ≤ 3 * segLen := by
  have hlen : ∀ alt : Bool,
      edgeListLen coord (sidePatchEdges t id alt) =
        ∑ i : Fin (t - 1),
          (patchMult alt i.val : ℝ) *
            euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩) := by
    intro alt
    unfold sidePatchEdges
    rw [edgeListLen_flatMap]
    simp_rw [edgeListLen_repeatEdge]
    rw [← Fin.sum_univ_def]
    rfl
  rw [hlen false, hlen true, ← Finset.sum_add_distrib]
  have hsum3 : ∀ i : Fin (t - 1),
      (patchMult false i.val : ℝ) *
          euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩) +
        (patchMult true i.val : ℝ) *
          euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩) =
      3 * euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩) := by
    intro i
    have h3 : (patchMult false i.val : ℝ) + (patchMult true i.val : ℝ) = 3 := by
      exact_mod_cast patchMult_add_compl i.val
    calc
      _ = ((patchMult false i.val : ℝ) + (patchMult true i.val : ℝ)) *
            euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩) := by ring
      _ = 3 * euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩) := by rw [h3]
  simp_rw [hsum3, ← Finset.mul_sum]
  linarith

/-- Telescoping bound for sorted points on a vertical or horizontal segment of length `s`. -/
theorem sorted_segment_telescoping {t : ℕ} (y : Fin t → ℝ) (u s : ℝ) (hs : 0 ≤ s)
    (hlo : ∀ i : Fin t, u ≤ y i) (hhi : ∀ i : Fin t, y i ≤ u + s)
    (hmono : Monotone y) :
    (∑ i : Fin (t - 1), |y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩|) ≤ s := by
  cases t with
  | zero => simp [hs]
  | succ m =>
      have habs : ∀ i : Fin m,
          |y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩| =
            y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩ := by
        intro i
        apply abs_of_nonneg
        have : y ⟨i.val, by omega⟩ ≤ y ⟨i.val + 1, by omega⟩ :=
          hmono (Fin.mk_le_mk.mpr (by omega))
        linarith
      simp_rw [habs]
      have hstep : ∀ (k : ℕ) (hk : k ≤ m),
          (∑ i : Fin k, (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩)) =
            y ⟨k, by omega⟩ - y ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (by omega)]
            ring
      have htele2 : (∑ x : Fin (m + 1 - 1), (y ⟨x.val + 1, by omega⟩ - y ⟨x.val, by omega⟩)) =
          y ⟨m, by omega⟩ - y ⟨0, by omega⟩ := hstep m (le_refl m)
      rw [htele2]
      linarith [hlo ⟨0, by omega⟩, hhi ⟨m, by omega⟩]

/-- **Arora's Patching Lemma (`arora98_patching_lemma` — Heart of Arora 1998!):**
Given ANY segment `S` of length `s ≥ 0` (vertical or horizontal) with `t ≥ 1` sorted crossing
points `q_0, ..., q_{t-1} ∈ S` (modeled by left/right half-vertices `PatchNode t` with shared
coordinates `coord : Fin t → Pt`), there exists a parity choice `alt : Bool` such that
`patchedSegmentEdges t ht alt`:
1. crosses `S` at most `2` times (`1` if `t` odd, `2` if `t` even);
2. has total Euclidean length **`≤ 3 · s`** (hence also **`≤ 6 · s`**, and `= 0` when `s = 0`!);
3. gives **odd degree** at every `PatchNode t` (preserving even degrees of any ambient Eulerian tour);
4. makes all `2t` crossing half-vertices mutually reachable (preserving global connectivity!). -/
theorem arora98_patching_lemma {t : ℕ} (ht : 1 ≤ t) (coord : Fin t → Pt) (s : ℝ) (hs : 0 ≤ s)
    (htele : (∑ i : Fin (t - 1),
      euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩)) ≤ s) :
    let nodeCoord : PatchNode t → Pt := Sum.elim coord coord
    ∃ alt : Bool,
      (keptCrossings t ht alt).length = (if t % 2 = 1 then 1 else 2) ∧
      (keptCrossings t ht alt).length ≤ 2 ∧
      edgeListLen nodeCoord (patchedSegmentEdges t ht alt) ≤ 3 * s ∧
      edgeListLen nodeCoord (patchedSegmentEdges t ht alt) ≤ 6 * s ∧
      (∀ v : PatchNode t, Odd (edgeDegree (patchedSegmentEdges t ht alt) v)) ∧
      (∀ u v : PatchNode t, EdgeReach (patchedSegmentEdges t ht alt) u v) := by
  intro nodeCoord
  have hkeep0 : ∀ alt : Bool, edgeListLen nodeCoord (keptCrossings t ht alt) = 0 := by
    intro alt
    unfold keptCrossings
    split_ifs <;> simp [edgeListLen, nodeCoord, euclidDist_self]
  have hside_eq : ∀ alt : Bool,
      edgeListLen nodeCoord (sidePatchEdges t Sum.inl alt) =
        edgeListLen coord (sidePatchEdges t id alt) ∧
      edgeListLen nodeCoord (sidePatchEdges t Sum.inr alt) =
        edgeListLen coord (sidePatchEdges t id alt) := by
    intro alt
    constructor <;>
    · unfold sidePatchEdges
      rw [edgeListLen_flatMap, edgeListLen_flatMap]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [edgeListLen_repeatEdge, nodeCoord]
  have hsum := sidePatchEdges_len_add_compl coord s htele
  -- Pick whichever `alt ∈ {false, true}` has smaller side length (≤ (3 / 2) * s)
  have hex : ∃ alt : Bool, edgeListLen coord (sidePatchEdges t id alt) ≤ (3 / 2 : ℝ) * s := by
    by_cases hle : edgeListLen coord (sidePatchEdges t id false) ≤
        edgeListLen coord (sidePatchEdges t id true)
    · exact ⟨false, by linarith⟩
    · exact ⟨true, by linarith⟩
  obtain ⟨alt, halt⟩ := hex
  refine ⟨alt, (keptCrossings_length t ht alt).1, (keptCrossings_length t ht alt).2.2,
    ?_, ?_, patchedSegmentEdges_odd_degree t ht alt, patchedSegmentEdges_connected t ht alt⟩
  · unfold patchedSegmentEdges
    rw [edgeListLen_append, edgeListLen_append, hkeep0 alt, (hside_eq alt).1, (hside_eq alt).2]
    linarith
  · unfold patchedSegmentEdges
    rw [edgeListLen_append, edgeListLen_append, hkeep0 alt, (hside_eq alt).1, (hside_eq alt).2]
    linarith

/-- **Full Eulerian-Tour Integration of Arora's Patching Lemma (`arora98_patching_preserves_eulerian`):**
Replacing `t ≥ 1` zero-length crossing edges `(embed (inl i), embed (inr i))` in ANY connected
Eulerian multigraph `E_rest ++ crossings` by `patchedSegmentEdges` produces a connected Eulerian
multigraph `E_patched` with the exact same incident vertices, at most `2` crossings of `S`, and
total Euclidean length `≤ edgeListLen coord (E_rest ++ crossings) + 3 * s` (hence shortcutting
via Hierholzer to a simple tour of length `≤ original + 3 * s`)! -/
theorem arora98_patching_preserves_eulerian {α : Type*} [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    (coord : α → Pt) (embed : PatchNode t → α) (hinj : Function.Injective embed)
    (hcoord_eq : ∀ i : Fin t, coord (embed (Sum.inl i)) = coord (embed (Sum.inr i)))
    (E_rest : List (α × α)) (s : ℝ) (hs : 0 ≤ s)
    (htele : (∑ i : Fin (t - 1),
      euclidDist (coord (embed (Sum.inl ⟨i.val, by omega⟩)))
                 (coord (embed (Sum.inl ⟨i.val + 1, by omega⟩)))) ≤ s)
    (hE_orig : IsEulerian (E_rest ++
      (List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))))
    (hconn_orig : IsConnectedEdges (E_rest ++
      (List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i))))) :
    ∃ (alt : Bool),
      let E_patch := (patchedSegmentEdges t ht alt).map (fun e => (embed e.1, embed e.2))
      let E_new := E_rest ++ E_patch
      E_new ≠ [] ∧
      IsEulerian E_new ∧
      IsConnectedEdges E_new ∧
      (∀ x, Incident (E_rest ++
        (List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))) x →
        Incident E_new x) ∧
      edgeListLen coord E_new ≤
        edgeListLen coord (E_rest ++
          (List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))) + 3 * s := by
  let ptCoord : Fin t → Pt := fun i => coord (embed (Sum.inl i))
  obtain ⟨alt, _, _, hlen3, _, hodd, hconn_p⟩ := arora98_patching_lemma ht ptCoord s hs htele
  refine ⟨alt, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonempty because `keptCrossings` has length `≥ 1`
    intro hnil
    have h0 := congrArg List.length hnil
    simp only [List.length_append, List.length_map, patchedSegmentEdges, List.length_nil] at h0
    have hpos := (keptCrossings_length t ht alt).2.1
    omega
  · -- Even degrees everywhere!
    intro x
    have hcross_deg : ∀ z : α,
        edgeDegree ((List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))) z =
          if ∃ v : PatchNode t, embed v = z then 1 else 0 := by
      intro z
      have haux : ∀ l : List (Fin t), l.Nodup →
          edgeDegree (l.map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))) z =
            if ∃ i ∈ l, embed (Sum.inl i) = z ∨ embed (Sum.inr i) = z then 1 else 0 := by
        intro l hnd
        induction l with
        | nil => simp [edgeDegree]
        | cons a as iha =>
            obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, edgeDegree_cons, iha hnd']
            by_cases h1 : embed (Sum.inl a) = z
            · have h2 : ¬ (embed (Sum.inr a) = z) := fun h => by
                have := hinj (h1.trans h.symm); cases this
              have h3 : ¬ ∃ i ∈ as, embed (Sum.inl i) = z ∨ embed (Sum.inr i) = z := by
                rintro ⟨i, hi, h | h⟩
                · have hai : a = i := Sum.inl.inj (hinj (h1.trans h.symm))
                  exact hanot (hai ▸ hi)
                · have := hinj (h1.trans h.symm); cases this
              simp [h1, h2, h3]
            · by_cases h2 : embed (Sum.inr a) = z
              · have h3 : ¬ ∃ i ∈ as, embed (Sum.inl i) = z ∨ embed (Sum.inr i) = z := by
                  rintro ⟨i, hi, h | h⟩
                  · have := hinj (h.trans h2.symm); cases this
                  · have hai : a = i := Sum.inr.inj (hinj (h2.trans h.symm))
                    exact hanot (hai ▸ hi)
                simp [h1, h2, h3]
              · simp [h1, h2]
      rw [haux (List.finRange t) (List.nodup_finRange t)]
      congr 1
      apply propext
      constructor
      · rintro ⟨i, _, h | h⟩
        · exact ⟨Sum.inl i, h⟩
        · exact ⟨Sum.inr i, h⟩
      · rintro ⟨v, hv⟩
        cases v with
        | inl i => exact ⟨i, List.mem_finRange _, Or.inl hv⟩
        | inr i => exact ⟨i, List.mem_finRange _, Or.inr hv⟩
    have hmap_deg : ∀ (E' : List (PatchNode t × PatchNode t)) (z : α),
        edgeDegree (E'.map (fun e => (embed e.1, embed e.2))) z =
          if h : ∃ v : PatchNode t, embed v = z then
            edgeDegree E' (Classical.choose h)
          else 0 := by
      intro E' z
      induction E' with
      | nil => simp [edgeDegree]
      | cons e es ihe =>
          simp only [List.map_cons, edgeDegree_cons, ihe]
          by_cases h : ∃ v : PatchNode t, embed v = z
          · simp only [h, ↓reduceDIte]
            have hv : embed (Classical.choose h) = z := Classical.choose_spec h
            have h1 : (embed e.1 = z) ↔ (e.1 = Classical.choose h) := by
              constructor
              · intro he1; exact hinj (he1.trans hv.symm)
              · intro he1; rw [he1, hv]
            have h2 : (embed e.2 = z) ↔ (e.2 = Classical.choose h) := by
              constructor
              · intro he2; exact hinj (he2.trans hv.symm)
              · intro he2; rw [he2, hv]
            simp only [h1, h2]
          · simp only [h, ↓reduceDIte]
            have h1 : embed e.1 ≠ z := fun he1 => h ⟨e.1, he1⟩
            have h2 : embed e.2 ≠ z := fun he2 => h ⟨e.2, he2⟩
            simp [h1, h2]
    have horig := hE_orig x
    rw [edgeDegree_append, hcross_deg x] at horig
    rw [edgeDegree_append, hmap_deg _ x]
    split_ifs at horig ⊢ with h
    · have hodd_v := hodd (Classical.choose h)
      obtain ⟨k1, hk1⟩ := horig
      obtain ⟨k2, hk2⟩ := hodd_v
      exact ⟨k1 + k2, by omega⟩
    · exact horig
  · -- Connectivity preserved!
    have hreach_map : ∀ {u v : PatchNode t},
        EdgeReach (patchedSegmentEdges t ht alt) u v →
        EdgeReach (E_rest ++ (patchedSegmentEdges t ht alt).map (fun e => (embed e.1, embed e.2)))
          (embed u) (embed v) := by
      intro u v hr
      induction hr with
      | refl => exact EdgeReach.refl _
      | step e he hxy _ ihr =>
          refine EdgeReach.step (embed e.1, embed e.2)
            (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)) ?_ ihr
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
    have hreach_orig_to_new : ∀ {u v : α},
        EdgeReach (E_rest ++ (List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))) u v →
        EdgeReach (E_rest ++ (patchedSegmentEdges t ht alt).map (fun e => (embed e.1, embed e.2))) u v := by
      intro u v hr
      induction hr with
      | refl => exact EdgeReach.refl _
      | step e he hxy _ ihr =>
          rcases List.mem_append.mp he with heR | heC
          · exact EdgeReach.step e (List.mem_append_left _ heR) hxy ihr
          · rw [List.mem_map] at heC
            obtain ⟨i, _, rfl⟩ := heC
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hreach_map (hconn_p (Sum.inl i) (Sum.inr i))).trans ihr
            · exact (hreach_map (hconn_p (Sum.inr i) (Sum.inl i))).trans ihr
    have hinc_new_to_orig : ∀ x,
        Incident (E_rest ++ (patchedSegmentEdges t ht alt).map (fun e => (embed e.1, embed e.2))) x →
        Incident (E_rest ++ (List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))) x := by
      rintro x ⟨e, he, hx⟩
      rcases List.mem_append.mp he with heR | heP
      · exact ⟨e, List.mem_append_left _ heR, hx⟩
      · rw [List.mem_map] at heP
        obtain ⟨⟨u, v⟩, _, rfl⟩ := heP
        rcases hx with rfl | rfl
        · cases u with
          | inl i =>
              exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩),
                Or.inl rfl⟩
          | inr i =>
              exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩),
                Or.inr rfl⟩
        · cases v with
          | inl i =>
              exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩),
                Or.inl rfl⟩
          | inr i =>
              exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩),
                Or.inr rfl⟩
    intro x y hx hy
    exact hreach_orig_to_new (hconn_orig x y (hinc_new_to_orig x hx) (hinc_new_to_orig y hy))
  · -- Incident vertex preservation!
    rintro x ⟨e, he, hx⟩
    rcases List.mem_append.mp he with heR | heC
    · exact ⟨e, List.mem_append_left _ heR, hx⟩
    · rw [List.mem_map] at heC
      obtain ⟨i, _, rfl⟩ := heC
      have hv : ∃ v : PatchNode t, embed v = x := by
        rcases hx with rfl | rfl
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr i, rfl⟩
      obtain ⟨v, rfl⟩ := hv
      have hpos : 0 < edgeDegree (patchedSegmentEdges t ht alt) v := by
        obtain ⟨k, hk⟩ := hodd v
        omega
      obtain ⟨e', he', hv'⟩ := (edgeDegree_pos_iff_incident _ v).mp hpos
      refine ⟨(embed e'.1, embed e'.2),
        List.mem_append_right _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_⟩
      rcases hv' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · -- Total Euclidean length bound `≤ original + 3 * s`!
    rw [edgeListLen_append, edgeListLen_append]
    have hcross0 : edgeListLen coord
        ((List.finRange t).map (fun i => (embed (Sum.inl i), embed (Sum.inr i)))) = 0 := by
      unfold edgeListLen
      apply List.sum_eq_zero
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨e, he, rfl⟩ := hv
      rw [List.mem_map] at he
      obtain ⟨i, _, rfl⟩ := he
      simp [hcoord_eq i]
    have hpatch_len :
        edgeListLen coord ((patchedSegmentEdges t ht alt).map (fun e => (embed e.1, embed e.2))) =
          edgeListLen (Sum.elim ptCoord ptCoord) (patchedSegmentEdges t ht alt) := by
      unfold edgeListLen
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro e _
      have hce : ∀ v : PatchNode t, coord (embed v) = Sum.elim ptCoord ptCoord v := by
        intro v
        cases v with
        | inl i => rfl
        | inr i => exact (hcoord_eq i).symm
      simp [hce]
    rw [hcross0, hpatch_len]
    linarith

/-! ## Section 4: Grid-Line Crossing Identities and Random-Shift Expectations -/

/-- Exact vertical half-integer line crossing indicator: `1` if the segment from integer x₁ to x₂
crosses the vertical line `x = c + 1/2`, else `0`. -/
def crossesLine (x₁ x₂ c : ℕ) : ℕ :=
  if min x₁ x₂ ≤ c ∧ c < max x₁ x₂ then 1 else 0

/-- Exact crossing-sum identity on a single segment:
`∑ c : Fin L, crossesLine x₁ x₂ c = |x₁ - x₂|` for `x₁, x₂ < L`. -/
theorem sum_crossesLine_eq {L : ℕ} (x₁ x₂ : ℕ) (hx₁ : x₁ < L) (hx₂ : x₂ < L) :
    (∑ c : Fin L, (crossesLine x₁ x₂ c.val : ℝ)) = |(x₁ : ℝ) - (x₂ : ℝ)| := by
  have hnat : ∑ c : Fin L, crossesLine x₁ x₂ c.val = max x₁ x₂ - min x₁ x₂ := by
    rw [Fin.sum_univ_eq_sum_range (fun c => crossesLine x₁ x₂ c) L]
    unfold crossesLine
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have heq : (Finset.range L).filter (fun c => min x₁ x₂ ≤ c ∧ c < max x₁ x₂) =
        Finset.Ico (min x₁ x₂) (max x₁ x₂) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    rw [heq, Nat.card_Ico]
  have hcast : (∑ c : Fin L, (crossesLine x₁ x₂ c.val : ℝ)) =
      ((max x₁ x₂ - min x₁ x₂ : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, Nat.cast_sub (min_le_max)]
  by_cases hle : x₁ ≤ x₂
  · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (by exact_mod_cast (show (x₁ : ℤ) - x₂ ≤ 0 by omega))]
    ring
  · have hge : x₂ ≤ x₁ := by omega
    rw [max_eq_left hge, min_eq_right hge, abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ x₁ - x₂ by omega))]

/-- Clean cyclic edge-list representation of a tour's consecutive index pairs `(σ i, σ (i + 1))`. -/
def tourEdges (n : ℕ) (σ : Tour n) : List (Fin n × Fin n) :=
  match List.finRange n with
  | [] => []
  | i₀ :: rest =>
      let cyc := i₀ :: rest ++ [i₀]
      (cyc.zip cyc.tail).map (fun p => (σ p.1, σ p.2))

/-- Total vertical crossings of `tourEdges n σ` on line `x = c + 1/2`. -/
def tourEdgeVCrossings {n : ℕ} (gx : Fin n → ℕ) (σ : Tour n) (c : ℕ) : ℕ :=
  ((tourEdges n σ).map (fun e => crossesLine (gx e.1) (gx e.2) c)).sum

/-- Total horizontal crossings of `tourEdges n σ` on line `y = d + 1/2`. -/
def tourEdgeHCrossings {n : ℕ} (gy : Fin n → ℕ) (σ : Tour n) (d : ℕ) : ℕ :=
  ((tourEdges n σ).map (fun e => crossesLine (gy e.1) (gy e.2) d)).sum

/-- Helper: `pathL1Len` equals the sum of `l1Dist` over zipped consecutive pairs. -/
private theorem pathL1Len_eq_zip_sum : ∀ w : List Pt,
    pathL1Len w = ((w.zip w.tail).map (fun e => l1Dist e.1 e.2)).sum
  | [] => by simp [pathL1Len]
  | [_] => by simp [pathL1Len]
  | p :: q :: rest => by
      simp only [pathL1Len, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      have ih := pathL1Len_eq_zip_sum (q :: rest)
      simpa only [List.tail_cons] using congrArg (l1Dist p q + ·) ih

/-- **Exact Crossing-Sum Identity (`tour_crossings_sum_eq_l1`):**
For any integer grid instance `P i = (gx i, gy i) ∈ {0, ..., L - 1}²` and any tour `σ`:
`∑ c : Fin L, t_V(σ, c) + ∑ d : Fin L, t_H(σ, d) = tourL1Len P σ ≤ √2 · tourLen P σ`! -/
theorem tour_crossings_sum_eq_l1 {n L : ℕ} (P : Fin n → Pt) (gx gy : Fin n → ℕ)
    (hP : ∀ i : Fin n, gx i < L ∧ gy i < L ∧ P i = ((gx i : ℝ), (gy i : ℝ)))
    (σ : Tour n) :
    (∑ c : Fin L, (tourEdgeVCrossings gx σ c.val : ℝ)) +
      (∑ d : Fin L, (tourEdgeHCrossings gy σ d.val : ℝ)) = tourL1Len P σ ∧
    (∑ c : Fin L, (tourEdgeVCrossings gx σ c.val : ℝ)) +
      (∑ d : Fin L, (tourEdgeHCrossings gy σ d.val : ℝ)) ≤ Real.sqrt 2 * tourLen P σ := by
  have hsum_eq :
      (∑ c : Fin L, (tourEdgeVCrossings gx σ c.val : ℝ)) +
        (∑ d : Fin L, (tourEdgeHCrossings gy σ d.val : ℝ)) =
      ((tourEdges n σ).map (fun e => l1Dist (P e.1) (P e.2))).sum := by
    unfold tourEdgeVCrossings tourEdgeHCrossings
    have hV : ∀ es : List (Fin n × Fin n),
        (∑ c : Fin L, ((es.map (fun e => crossesLine (gx e.1) (gx e.2) c.val)).sum : ℝ)) =
          (es.map (fun e => |(P e.1).1 - (P e.2).1|)).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_add_distrib, ih]
          congr 1
          rw [sum_crossesLine_eq (gx e.1) (gx e.2) (hP e.1).1 (hP e.2).1,
              (hP e.1).2.2, (hP e.2).2.2]
    have hH : ∀ es : List (Fin n × Fin n),
        (∑ d : Fin L, ((es.map (fun e => crossesLine (gy e.1) (gy e.2) d.val)).sum : ℝ)) =
          (es.map (fun e => |(P e.1).2 - (P e.2).2|)).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_add_distrib, ih]
          congr 1
          rw [sum_crossesLine_eq (gy e.1) (gy e.2) (hP e.1).2.1 (hP e.2).2.1,
              (hP e.1).2.2, (hP e.2).2.2]
    rw [hV, hH]
    have hadd : ∀ es : List (Fin n × Fin n),
        (es.map (fun e => |(P e.1).1 - (P e.2).1|)).sum +
          (es.map (fun e => |(P e.1).2 - (P e.2).2|)).sum =
        (es.map (fun e => l1Dist (P e.1) (P e.2))).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, l1Dist] at ih ⊢
          linarith
    exact hadd (tourEdges n σ)
  have hl1_eq : ((tourEdges n σ).map (fun e => l1Dist (P e.1) (P e.2))).sum = tourL1Len P σ := by
    unfold tourEdges tourL1Len tourPts
    cases hfr : List.finRange n with
    | nil => simp [closedWalkL1Len]
    | cons i₀ rest =>
        simp only [List.map_cons, closedWalkL1Len, pathL1Len_eq_zip_sum]
        have hzip : ∀ l : List (Fin n),
            ((l.map (fun i => P (σ i))).zip (l.map (fun i => P (σ i))).tail).map
              (fun e => l1Dist e.1 e.2) =
            ((l.zip l.tail).map (fun p => (σ p.1, σ p.2))).map
              (fun e => l1Dist (P e.1) (P e.2)) := by
          intro l
          induction l with
          | nil => rfl
          | cons a as ihl =>
              cases as with
              | nil => rfl
              | cons b bs =>
                  simp only [List.map_cons, List.tail_cons, List.zip_cons_cons] at ihl ⊢
                  exact congrArg (l1Dist (P (σ a)) (P (σ b)) :: ·) ihl
        have heq1 : P (σ i₀) :: rest.map (fun i => P (σ i)) ++ [P (σ i₀)] =
            (i₀ :: rest ++ [i₀]).map (fun i => P (σ i)) := by simp
        rw [heq1, hzip (i₀ :: rest ++ [i₀])]
  have heq : (∑ c : Fin L, (tourEdgeVCrossings gx σ c.val : ℝ)) +
      (∑ d : Fin L, (tourEdgeHCrossings gy σ d.val : ℝ)) = tourL1Len P σ :=
    hsum_eq.trans hl1_eq
  exact ⟨heq, heq ▸ tourL1Len_le_sqrt_two_mul_tourLen P σ⟩

/-- Bottom-up patching reduction on a list of segment crossing counts at one level:
every segment with `> r` crossings is patched down to `if cnt % 2 = 1 then 1 else 2`
(strictly reducing its count by `≥ r - 1` whenever `r ≥ 3`). -/
def patchLevelCounts (r : ℕ) (counts : List ℕ) : List ℕ × ℕ :=
  counts.foldr
    (fun cnt acc =>
      if r < cnt then
        ((if cnt % 2 = 1 then 1 else 2) :: acc.1, acc.2 + 1)
      else
        (cnt :: acc.1, acc.2))
    ([], 0)

/-- Pair up adjacent segments at height `j` into parent segments at height `j + 1`. -/
def pairSumCounts : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + b) :: pairSumCounts rest

/-- Pairing adjacent segment counts preserves the total sum of crossings. -/
theorem pairSumCounts_sum (l : List ℕ) : (pairSumCounts l).sum = l.sum := by
  match l with
  | [] => simp [pairSumCounts]
  | [a] => simp [pairSumCounts]
  | a :: b :: rest =>
      simp only [pairSumCounts, List.sum_cons]
      have ih := pairSumCounts_sum rest
      omega

/-- One level of patching satisfies the exact charging inequality:
`remaining_sum + (r - 1) * patches ≤ input_sum` (for `r ≥ 3`). -/
theorem patchLevelCounts_charging {r : ℕ} (hr : 3 ≤ r) (counts : List ℕ) :
    (patchLevelCounts r counts).1.sum + (r - 1) * (patchLevelCounts r counts).2 ≤ counts.sum := by
  induction counts with
  | nil => simp [patchLevelCounts]
  | cons cnt rest ih =>
      simp only [patchLevelCounts, List.foldr_cons] at ih ⊢
      split_ifs with hgt hodd
      · simp only [List.sum_cons]
        have : 1 + (r - 1) ≤ cnt := by omega
        linarith
      · simp only [List.sum_cons]
        have : 2 + (r - 1) ≤ cnt := by omega
        linarith
      · simp only [List.sum_cons]
        omega

/-- Bottom-up recursive patching schedule over `j = 0, ..., k` starting from leaf segment counts:
returns `(remaining_counts_after_j, patch_events_at_level_j)`. -/
def runPatchSchedule (r : ℕ) (leafCounts : List ℕ) : ℕ → List ℕ × ℕ
  | 0 => patchLevelCounts r leafCounts
  | j + 1 => patchLevelCounts r (pairSumCounts (runPatchSchedule r leafCounts j).1)

/-- Number of patched segments at height `j` in the bottom-up schedule. -/
def patchEventsAt (r : ℕ) (leafCounts : List ℕ) (j : ℕ) : ℕ :=
  (runPatchSchedule r leafCounts j).2

/-- **Bottom-Up Charging Bound (`sum_patchEventsAt_le`):**
For `r ≥ 3` and any `K`, the total number of patching events across heights `0, ..., K` satisfies
`(r - 1) * ∑_{j=0}^K patchEventsAt r leafCounts j ≤ leafCounts.sum`. -/
theorem sum_patchEventsAt_le {r : ℕ} (hr : 3 ≤ r) (leafCounts : List ℕ) (K : ℕ) :
    (runPatchSchedule r leafCounts K).1.sum +
      (r - 1) * (∑ j ∈ Finset.range (K + 1), patchEventsAt r leafCounts j) ≤
    leafCounts.sum := by
  induction K with
  | zero =>
      simp only [patchEventsAt, runPatchSchedule]
      exact patchLevelCounts_charging hr leafCounts
  | succ K ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep := patchLevelCounts_charging hr
        (pairSumCounts (runPatchSchedule r leafCounts K).1)
      rw [pairSumCounts_sum] at hstep
      simp only [runPatchSchedule, patchEventsAt] at hstep ih ⊢
      linarith

/-- **Exact Level-Cancellation Expected Patching Cost on One Line (`expected_line_patch_cost_le`):**
For any fixed grid line `x : Fin (2 ^ k)`, any leaf crossing profile `leafCounts` (which depends
only on the perpendicular shift `b`, NOT on `a`!), and `r ≥ 3`:
`∑ a : Fin (2 ^ k), ∑_{j ≤ lineHeight k (x + 1 + a)} 3 * 2^j * patchEvents(j)`
`≤ (3 / (r - 1)) * 2^k * leafCounts.sum`!
Notice the `2 ^ j` cancels `1 / 2 ^ j` identically — **ZERO `log L` factor!** -/
theorem expected_line_patch_cost_le (k : ℕ) {r : ℕ} (hr : 3 ≤ r) (x : Fin (2 ^ k))
    (leafCounts : List ℕ) :
    ∑ a : Fin (2 ^ k),
        ∑ j ∈ Finset.range (lineHeight k (x.val + 1 + a.val) + 1),
          3 * (2 ^ j : ℝ) * (patchEventsAt r leafCounts j : ℝ) ≤
      (3 / ((r - 1 : ℕ) : ℝ)) * (2 ^ k : ℝ) * (leafCounts.sum : ℝ) := by
  have hrewrite' : ∀ a : Fin (2 ^ k),
      ∑ j ∈ Finset.range (lineHeight k (x.val + 1 + a.val) + 1),
          3 * (2 ^ j : ℝ) * (patchEventsAt r leafCounts j : ℝ) =
      ∑ j ∈ Finset.range (k + 1),
          (if j ≤ lineHeight k (x.val + 1 + a.val) then (2 ^ j : ℝ) else 0) *
            (3 * (patchEventsAt r leafCounts j : ℝ)) := by
    intro a
    have hle : lineHeight k (x.val + 1 + a.val) ≤ k := lineHeight_le k _
    have hflt : (Finset.range (k + 1)).filter (fun j => j ≤ lineHeight k (x.val + 1 + a.val)) =
        Finset.range (lineHeight k (x.val + 1 + a.val) + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> ring
  simp_rw [hrewrite']
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (∑ a : Fin (2 ^ k),
        (if j ≤ lineHeight k (x.val + 1 + a.val) then (2 ^ j : ℝ) else 0) *
          (3 * (patchEventsAt r leafCounts j : ℝ))) =
      (2 ^ k : ℝ) * (3 * (patchEventsAt r leafCounts j : ℝ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_mul, sum_pow_if_le_lineHeight_shifted k j (by omega) x]
  rw [Finset.sum_congr rfl hterm]
  have hcharge : ((r - 1 : ℕ) : ℝ) *
      (∑ j ∈ Finset.range (k + 1), (patchEventsAt r leafCounts j : ℝ)) ≤
      (leafCounts.sum : ℝ) := by
    have hnat := sum_patchEventsAt_le hr leafCounts k
    have h1 : (r - 1) * (∑ j ∈ Finset.range (k + 1), patchEventsAt r leafCounts j) ≤
        leafCounts.sum := by omega
    exact_mod_cast h1
  have hr_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    have : 0 < r - 1 := by omega
    exact_mod_cast this
  have hsum_ev :
      (∑ j ∈ Finset.range (k + 1), (patchEventsAt r leafCounts j : ℝ)) ≤
        (leafCounts.sum : ℝ) / ((r - 1 : ℕ) : ℝ) := by
    rwa [le_div_iff₀ hr_pos, mul_comm]
  have hpull :
      ∑ j ∈ Finset.range (k + 1), (2 ^ k : ℝ) * (3 * (patchEventsAt r leafCounts j : ℝ)) =
      3 * (2 ^ k : ℝ) * (∑ j ∈ Finset.range (k + 1), (patchEventsAt r leafCounts j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hpull]
  have h2k_nonneg : (0 : ℝ) ≤ 3 * (2 ^ k : ℝ) := by positivity
  calc
    3 * (2 ^ k : ℝ) * (∑ j ∈ Finset.range (k + 1), (patchEventsAt r leafCounts j : ℝ))
        ≤ 3 * (2 ^ k : ℝ) * ((leafCounts.sum : ℝ) / ((r - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ev h2k_nonneg
    _ = (3 / ((r - 1 : ℕ) : ℝ)) * (2 ^ k : ℝ) * (leafCounts.sum : ℝ) := by ring

/-- **Exact Expected Portal-Detour Cost on One Line (`expected_line_portal_cost_le`):**
For any fixed grid line `x : Fin (2 ^ k)` with `t` crossings and `2 * m₀ + 1` portals (`m₀ ≥ 1`):
`∑ a : Fin (2 ^ k), (gridCellSide k (x + 1 + a) / (2 * m₀)) * t = ((k + 2) / (4 * m₀)) * 2^k * t`. -/
theorem expected_line_portal_cost_eq (k : ℕ) {m₀ : ℕ} (hm : 1 ≤ m₀) (x : Fin (2 ^ k)) (t : ℝ) :
    ∑ a : Fin (2 ^ k), ((gridCellSide k (x.val + 1 + a.val) : ℝ) / (2 * (m₀ : ℝ))) * t =
      (((k : ℝ) + 2) / (4 * (m₀ : ℝ))) * (2 ^ k : ℝ) * t := by
  have hm_ne : (m₀ : ℝ) ≠ 0 := by positivity
  have hfactor : ∀ a : Fin (2 ^ k),
      ((gridCellSide k (x.val + 1 + a.val) : ℝ) / (2 * (m₀ : ℝ))) * t =
        (gridCellSide k (x.val + 1 + a.val) : ℝ) * (t / (2 * (m₀ : ℝ))) := fun a => by ring
  simp_rw [hfactor, ← Finset.sum_mul, sum_gridCellSide_shifted k x]
  field_simp [hm_ne]
  ring

/-- Finite averaging / pigeonhole principle: on any nonempty `Finset`, some element achieves at
most the average value. -/
theorem exists_le_avg_finset {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (B : ℝ) (hsum : ∑ i ∈ s, f i ≤ (s.card : ℝ) * B) :
    ∃ i ∈ s, f i ≤ B := by
  by_contra h
  push Not at h
  have hlt : (s.card : ℝ) * B < ∑ i ∈ s, f i := by
    calc
      (s.card : ℝ) * B = ∑ _i ∈ s, B := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ i ∈ s, f i := Finset.sum_lt_sum_of_nonempty hs h
  linarith

/-- Total shifted patching + portal-detour cost of a grid tour `σ` under shift `(a, b)` for
crossing profiles `vLeaf b x` (vertical lines) and `hLeaf a y` (horizontal lines). -/
noncomputable def shiftedTourCost {k : ℕ} (r m₀ : ℕ)
    (vLeaf : Fin (2 ^ k) → Fin (2 ^ k) → List ℕ)
    (hLeaf : Fin (2 ^ k) → Fin (2 ^ k) → List ℕ)
    (a b : Fin (2 ^ k)) : ℝ :=
  (∑ x : Fin (2 ^ k),
    ((∑ j ∈ Finset.range (lineHeight k (x.val + 1 + a.val) + 1),
      3 * (2 ^ j : ℝ) * (patchEventsAt r (vLeaf b x) j : ℝ)) +
    ((gridCellSide k (x.val + 1 + a.val) : ℝ) / (2 * (m₀ : ℝ))) * ((vLeaf b x).sum : ℝ))) +
  (∑ y : Fin (2 ^ k),
    ((∑ j ∈ Finset.range (lineHeight k (y.val + 1 + b.val) + 1),
      3 * (2 ^ j : ℝ) * (patchEventsAt r (hLeaf a y) j : ℝ)) +
    ((gridCellSide k (y.val + 1 + b.val) : ℝ) / (2 * (m₀ : ℝ))) * ((hLeaf a y).sum : ℝ)))

/-- **Random-Shift Level Expectation & Deterministic Good Shift (`arora98_expected_shifted_crossings`):**
Averaging `shiftedTourCost` over all `L² = (2 ^ k)²` integer shifts `(a, b)` yields an expected
cost of at most `((3 / (r - 1)) + (k + 2) / (4 * m₀)) * √2 · tourLen P σ`; hence by finite
averaging there exists a deterministic shift `(a*, b*) ∈ (Fin (2 ^ k))²` achieving at most this
bound! -/
theorem arora98_expected_shifted_crossings {n k : ℕ} {r m₀ : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m₀)
    (P : Fin n → Pt) (gx gy : Fin n → ℕ)
    (hP : ∀ i : Fin n, gx i < 2 ^ k ∧ gy i < 2 ^ k ∧ P i = ((gx i : ℝ), (gy i : ℝ)))
    (σ : Tour n)
    (vLeaf : Fin (2 ^ k) → Fin (2 ^ k) → List ℕ)
    (hLeaf : Fin (2 ^ k) → Fin (2 ^ k) → List ℕ)
    (hvSum : ∀ b x, (vLeaf b x).sum = tourEdgeVCrossings gx σ x.val)
    (hhSum : ∀ a y, (hLeaf a y).sum = tourEdgeHCrossings gy σ y.val) :
    let bound : ℝ :=
      (3 / ((r - 1 : ℕ) : ℝ) + ((k : ℝ) + 2) / (4 * (m₀ : ℝ))) * Real.sqrt 2 * tourLen P σ
    (∑ ab : Fin (2 ^ k) × Fin (2 ^ k), shiftedTourCost r m₀ vLeaf hLeaf ab.1 ab.2) ≤
      ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * bound ∧
    ∃ a b : Fin (2 ^ k), shiftedTourCost r m₀ vLeaf hLeaf a b ≤ bound := by
  intro bound
  set C : ℝ := 3 / ((r - 1 : ℕ) : ℝ) + ((k : ℝ) + 2) / (4 * (m₀ : ℝ))
  have hC_nonneg : 0 ≤ C := by
    have : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
      have : 0 < r - 1 := by omega
      exact_mod_cast this
    have : (0 : ℝ) < (m₀ : ℝ) := by positivity
    positivity
  -- Sum over vertical part: fix `b`, sum over `a` first!
  have hV_sum :
      ∑ ab : Fin (2 ^ k) × Fin (2 ^ k),
        (∑ x : Fin (2 ^ k),
          ((∑ j ∈ Finset.range (lineHeight k (x.val + 1 + ab.1.val) + 1),
            3 * (2 ^ j : ℝ) * (patchEventsAt r (vLeaf ab.2 x) j : ℝ)) +
          ((gridCellSide k (x.val + 1 + ab.1.val) : ℝ) / (2 * (m₀ : ℝ))) *
            ((vLeaf ab.2 x).sum : ℝ))) ≤
      ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C *
        (∑ x : Fin (2 ^ k), (tourEdgeVCrossings gx σ x.val : ℝ)) := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ b : Fin (2 ^ k),
        ∑ a : Fin (2 ^ k),
          (∑ x : Fin (2 ^ k),
            ((∑ j ∈ Finset.range (lineHeight k (x.val + 1 + a.val) + 1),
              3 * (2 ^ j : ℝ) * (patchEventsAt r (vLeaf b x) j : ℝ)) +
            ((gridCellSide k (x.val + 1 + a.val) : ℝ) / (2 * (m₀ : ℝ))) *
              ((vLeaf b x).sum : ℝ))) ≤
        (2 ^ k : ℝ) * C * (∑ x : Fin (2 ^ k), (tourEdgeVCrossings gx σ x.val : ℝ)) := by
      intro b
      rw [Finset.sum_comm]
      have hx_bound : ∀ x : Fin (2 ^ k),
          ∑ a : Fin (2 ^ k),
            ((∑ j ∈ Finset.range (lineHeight k (x.val + 1 + a.val) + 1),
                3 * (2 ^ j : ℝ) * (patchEventsAt r (vLeaf b x) j : ℝ)) +
              ((gridCellSide k (x.val + 1 + a.val) : ℝ) / (2 * (m₀ : ℝ))) *
                ((vLeaf b x).sum : ℝ)) ≤
          (2 ^ k : ℝ) * C * (tourEdgeVCrossings gx σ x.val : ℝ) := by
        intro x
        rw [Finset.sum_add_distrib]
        have hp := expected_line_patch_cost_le k hr x (vLeaf b x)
        have hpt := expected_line_portal_cost_eq k hm x ((vLeaf b x).sum : ℝ)
        rw [hvSum b x] at hp hpt ⊢
        linarith [show (3 / ((r - 1 : ℕ) : ℝ)) * (2 ^ k : ℝ) * (tourEdgeVCrossings gx σ x.val : ℝ) +
            (((k : ℝ) + 2) / (4 * (m₀ : ℝ))) * (2 ^ k : ℝ) * (tourEdgeVCrossings gx σ x.val : ℝ) =
            (2 ^ k : ℝ) * C * (tourEdgeVCrossings gx σ x.val : ℝ) by simp only [C]; ring]
      calc
        ∑ x : Fin (2 ^ k), ∑ a : Fin (2 ^ k), _
            ≤ ∑ x : Fin (2 ^ k), (2 ^ k : ℝ) * C * (tourEdgeVCrossings gx σ x.val : ℝ) :=
              Finset.sum_le_sum (fun x _ => hx_bound x)
        _ = (2 ^ k : ℝ) * C * (∑ x : Fin (2 ^ k), (tourEdgeVCrossings gx σ x.val : ℝ)) := by
              rw [← Finset.mul_sum]
    calc
      ∑ b : Fin (2 ^ k), _
          ≤ ∑ _b : Fin (2 ^ k),
              (2 ^ k : ℝ) * C * (∑ x : Fin (2 ^ k), (tourEdgeVCrossings gx σ x.val : ℝ)) :=
            Finset.sum_le_sum (fun b _ => hinner b)
      _ = ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C *
            (∑ x : Fin (2 ^ k), (tourEdgeVCrossings gx σ x.val : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
            ring
  -- Sum over horizontal part: fix `a`, sum over `b` first!
  have hH_sum :
      ∑ ab : Fin (2 ^ k) × Fin (2 ^ k),
        (∑ y : Fin (2 ^ k),
          ((∑ j ∈ Finset.range (lineHeight k (y.val + 1 + ab.2.val) + 1),
            3 * (2 ^ j : ℝ) * (patchEventsAt r (hLeaf ab.1 y) j : ℝ)) +
          ((gridCellSide k (y.val + 1 + ab.2.val) : ℝ) / (2 * (m₀ : ℝ))) *
            ((hLeaf ab.1 y).sum : ℝ))) ≤
      ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C *
        (∑ y : Fin (2 ^ k), (tourEdgeHCrossings gy σ y.val : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (2 ^ k),
        ∑ b : Fin (2 ^ k),
          (∑ y : Fin (2 ^ k),
            ((∑ j ∈ Finset.range (lineHeight k (y.val + 1 + b.val) + 1),
              3 * (2 ^ j : ℝ) * (patchEventsAt r (hLeaf a y) j : ℝ)) +
            ((gridCellSide k (y.val + 1 + b.val) : ℝ) / (2 * (m₀ : ℝ))) *
              ((hLeaf a y).sum : ℝ))) ≤
        (2 ^ k : ℝ) * C * (∑ y : Fin (2 ^ k), (tourEdgeHCrossings gy σ y.val : ℝ)) := by
      intro a
      rw [Finset.sum_comm]
      have hy_bound : ∀ y : Fin (2 ^ k),
          ∑ b : Fin (2 ^ k),
            ((∑ j ∈ Finset.range (lineHeight k (y.val + 1 + b.val) + 1),
                3 * (2 ^ j : ℝ) * (patchEventsAt r (hLeaf a y) j : ℝ)) +
              ((gridCellSide k (y.val + 1 + b.val) : ℝ) / (2 * (m₀ : ℝ))) *
                ((hLeaf a y).sum : ℝ)) ≤
          (2 ^ k : ℝ) * C * (tourEdgeHCrossings gy σ y.val : ℝ) := by
        intro y
        rw [Finset.sum_add_distrib]
        have hp := expected_line_patch_cost_le k hr y (hLeaf a y)
        have hpt := expected_line_portal_cost_eq k hm y ((hLeaf a y).sum : ℝ)
        rw [hhSum a y] at hp hpt ⊢
        linarith [show (3 / ((r - 1 : ℕ) : ℝ)) * (2 ^ k : ℝ) * (tourEdgeHCrossings gy σ y.val : ℝ) +
            (((k : ℝ) + 2) / (4 * (m₀ : ℝ))) * (2 ^ k : ℝ) * (tourEdgeHCrossings gy σ y.val : ℝ) =
            (2 ^ k : ℝ) * C * (tourEdgeHCrossings gy σ y.val : ℝ) by simp only [C]; ring]
      calc
        ∑ y : Fin (2 ^ k), ∑ b : Fin (2 ^ k), _
            ≤ ∑ y : Fin (2 ^ k), (2 ^ k : ℝ) * C * (tourEdgeHCrossings gy σ y.val : ℝ) :=
              Finset.sum_le_sum (fun y _ => hy_bound y)
        _ = (2 ^ k : ℝ) * C * (∑ y : Fin (2 ^ k), (tourEdgeHCrossings gy σ y.val : ℝ)) := by
              rw [← Finset.mul_sum]
    calc
      ∑ a : Fin (2 ^ k), _
          ≤ ∑ _a : Fin (2 ^ k),
              (2 ^ k : ℝ) * C * (∑ y : Fin (2 ^ k), (tourEdgeHCrossings gy σ y.val : ℝ)) :=
            Finset.sum_le_sum (fun a _ => hinner a)
      _ = ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C *
            (∑ y : Fin (2 ^ k), (tourEdgeHCrossings gy σ y.val : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
            ring
  have htotal :
      (∑ ab : Fin (2 ^ k) × Fin (2 ^ k), shiftedTourCost r m₀ vLeaf hLeaf ab.1 ab.2) ≤
        ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * bound := by
    have hsplit :
        (∑ ab : Fin (2 ^ k) × Fin (2 ^ k), shiftedTourCost r m₀ vLeaf hLeaf ab.1 ab.2) =
        (∑ ab : Fin (2 ^ k) × Fin (2 ^ k),
          ∑ x : Fin (2 ^ k),
            ((∑ j ∈ Finset.range (lineHeight k (x.val + 1 + ab.1.val) + 1),
              3 * (2 ^ j : ℝ) * (patchEventsAt r (vLeaf ab.2 x) j : ℝ)) +
            ((gridCellSide k (x.val + 1 + ab.1.val) : ℝ) / (2 * (m₀ : ℝ))) *
              ((vLeaf ab.2 x).sum : ℝ))) +
        (∑ ab : Fin (2 ^ k) × Fin (2 ^ k),
          ∑ y : Fin (2 ^ k),
            ((∑ j ∈ Finset.range (lineHeight k (y.val + 1 + ab.2.val) + 1),
              3 * (2 ^ j : ℝ) * (patchEventsAt r (hLeaf ab.1 y) j : ℝ)) +
            ((gridCellSide k (y.val + 1 + ab.2.val) : ℝ) / (2 * (m₀ : ℝ))) *
              ((hLeaf ab.1 y).sum : ℝ))) := by
      unfold shiftedTourCost
      exact Finset.sum_add_distrib
    rw [hsplit]
    have hl1 := (tour_crossings_sum_eq_l1 P gx gy hP σ).2
    have hcoeff : 0 ≤ ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C := by positivity
    calc
      _ ≤ ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C *
            (∑ x : Fin (2 ^ k), (tourEdgeVCrossings gx σ x.val : ℝ)) +
          ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C *
            (∑ y : Fin (2 ^ k), (tourEdgeHCrossings gy σ y.val : ℝ)) := add_le_add hV_sum hH_sum
      _ = ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C *
            ((∑ x : Fin (2 ^ k), (tourEdgeVCrossings gx σ x.val : ℝ)) +
             (∑ y : Fin (2 ^ k), (tourEdgeHCrossings gy σ y.val : ℝ))) := by ring
      _ ≤ ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * C * (Real.sqrt 2 * tourLen P σ) :=
            mul_le_mul_of_nonneg_left hl1 hcoeff
      _ = ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * bound := by simp only [bound, C]; ring
  refine ⟨htotal, ?_⟩
  have hne : (Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))).Nonempty :=
    ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩), Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))).card : ℝ) =
      (2 ^ k : ℝ) * (2 ^ k : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨⟨a, b⟩, _, hab⟩ := exists_le_avg_finset Finset.univ hne
    (fun ab : Fin (2 ^ k) × Fin (2 ^ k) => shiftedTourCost r m₀ vLeaf hLeaf ab.1 ab.2)
    bound (by rwa [hcard])
  exact ⟨a, b, hab⟩

end PNP.Arora98ShiftedQuadtreeAndPatchingCore
